// An oracle for rules with negation that shares no code with the reasoner:
// each rule, and the few OWL 2 RL rules the generator uses, is a SPARQL
// CONSTRUCT with FILTER NOT EXISTS, run stratum by stratum until nothing new.
import type { Quad } from "@rdfjs/types";
import { MemoryStore, WazooSparqlEngine } from "@wazootech/sparql-engine";
import { dataFactory as df } from "@wazootech/sparql-engine/term";

export const E = "http://n.example/";
export const RDF_TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
export const SAME_AS = "http://www.w3.org/2002/07/owl#sameAs";
export const SUB_PROPERTY =
  "http://www.w3.org/2000/01/rdf-schema#subPropertyOf";
export const SUB_CLASS = "http://www.w3.org/2000/01/rdf-schema#subClassOf";
export const SYMMETRIC = "http://www.w3.org/2002/07/owl#SymmetricProperty";
export const TRANSITIVE = "http://www.w3.org/2002/07/owl#TransitiveProperty";
const JUDGE = df.namedNode("urn:judge");

interface Answer {
  quads?: Quad[];
  results?: { bindings: Record<string, { value: string }>[] };
}

/** Pattern is `[s, p, o]`; a name starting with `?` is a variable. */
export type Pattern = readonly [string, string, string];

export interface Spec {
  name: string;
  stratum: number;
  positive: Pattern[];
  negated: Pattern[];
  head?: Pattern;
  inconsistent?: string[];
}

const text = (name: string) => (name.startsWith("?") ? name : `<${name}>`);
const where = (patterns: readonly Pattern[]) =>
  patterns.map((p) => `${p.map(text).join(" ")} .`).join(" ");

const OWL_RULES = [
  [`?q <${SUB_PROPERTY}> ?r . ?s ?q ?o`, "?s ?r ?o"],
  [`?c <${SUB_CLASS}> ?d . ?s a ?c`, "?s a ?d"],
  [`?p a <${SYMMETRIC}> . ?s ?p ?o`, "?o ?p ?s"],
  [`?p a <${TRANSITIVE}> . ?s ?p ?m . ?m ?p ?o`, "?s ?p ?o"],
  [`?a <${SAME_AS}> ?b`, `?b <${SAME_AS}> ?a`],
  [`?a <${SAME_AS}> ?b . ?b <${SAME_AS}> ?c`, `?a <${SAME_AS}> ?c`],
  [`?s <${SAME_AS}> ?t . ?s ?p ?o`, "?t ?p ?o"],
  [`?o <${SAME_AS}> ?t . ?s ?p ?o`, "?s ?p ?t"],
].map(([body, head]) => `CONSTRUCT { ${head} } WHERE { ${body} }`);

/**
 * A negated pattern may be judged in another closure, held in a named graph.
 * A term is the same as itself, which no triple states.
 */
function absent([s, p, o]: Pattern, judged: boolean): string {
  const inside = judged ? `GRAPH <${JUDGE.value}>` : "";
  const exists = `FILTER NOT EXISTS { ${inside} { ${where([[s, p, o]])} } }`;
  if (p !== SAME_AS || s.startsWith("?_") || o.startsWith("?_")) {
    return exists;
  }
  return `FILTER (${text(s)} != ${text(o)}) ${exists}`;
}

export const tripleKey = (q: Pick<Quad, "subject" | "predicate" | "object">) =>
  `${q.subject.value} ${q.predicate.value} ${q.object.value}`;

/**
 * solve returns the closure of `asserted`, and the inconsistencies as
 * `rule terms...`. With `judge`, absence is judged in that closure instead.
 */
export async function solve(
  asserted: readonly Quad[],
  rules: readonly Spec[],
  judge?: readonly Quad[],
): Promise<{ facts: Map<string, Quad>; inconsistent: Set<string> }> {
  const store = new MemoryStore();
  const engine = new WazooSparqlEngine({ store });
  const facts = new Map<string, Quad>();
  const add = (q: Quad) => {
    const key = tripleKey(q);
    if (facts.has(key)) return false;
    const copy = df.quad(q.subject, q.predicate, q.object);
    facts.set(key, copy);
    store.addQuad(copy);
    return true;
  };
  for (const q of asserted) add(q);
  for (const q of judge ?? []) {
    store.addQuad(df.quad(q.subject, q.predicate, q.object, JUDGE));
  }
  // CONSTRUCT and SELECT answers, as the engine wraps them.
  const ask = async (query: string) =>
    ((await engine.execute({ query })) as unknown as { data: Answer }).data;
  const whereOf = (rule: Spec) =>
    `${where(rule.positive)} ${rule.negated
      .map((n) => absent(n, judge !== undefined))
      .join(" ")}`;
  const highest = Math.max(0, ...rules.map((r) => r.stratum));
  for (let stratum = 0; stratum <= highest; stratum++) {
    const queries = [
      ...OWL_RULES,
      ...rules
        .filter((r) => r.head && r.stratum <= stratum)
        .map(
          (r) => `CONSTRUCT { ${where([r.head!])} } WHERE { ${whereOf(r)} }`,
        ),
    ];
    let changed = true;
    while (changed) {
      changed = false;
      for (const query of queries) {
        for (const q of (await ask(query)).quads!) {
          if (add(q)) changed = true;
        }
      }
    }
  }
  const inconsistent = new Set<string>();
  for (const rule of rules) {
    if (!rule.inconsistent) continue;
    const names = rule.inconsistent;
    const { results } = await ask(
      `SELECT ${names.join(" ")} WHERE { ${whereOf(rule)} }`,
    );
    for (const row of results!.bindings) {
      const terms = names.map((n) => row[n.slice(1)]!.value);
      inconsistent.add([rule.name, ...terms].join(" "));
    }
  }
  return { facts, inconsistent };
}
