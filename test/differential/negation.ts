// Differential test for rules with negation: random layered rules and graphs,
// changed step by step with extend, retract, update and add. After every step
// the closure and inconsistencies must equal the SPARQL NOT EXISTS oracle's,
// and what the call returned must equal the difference. Every third seed
// spreads the triples over named graphs and checks each listed quad.
//
// The layers make every rule set stratifiable. OWL axioms only lead from a
// layer to the same or a higher one, so the oracle's layer order is right even
// where the reasoner, which orders by the rules alone, has to give up: those
// seeds are counted as rejected.
import type { Quad } from "@rdfjs/types";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import {
  type CustomRule,
  DERIVED_GRAPH,
  Reasoner,
  ReasonerStratificationError,
  Variable,
} from "@/mod.ts";
import {
  E,
  type Pattern,
  RDF_TYPE,
  SAME_AS,
  solve,
  type Spec,
  SUB_CLASS,
  SUB_PROPERTY,
  SYMMETRIC,
  TRANSITIVE,
  tripleKey,
} from "./negation-oracle.ts";

const NODES = ["i0", "i1", "i2", "i3"].map((n) => E + n);
/** Predicates and classes by layer; layer 0 is only asserted. */
const PREDICATES = [["e0", "e1"], ["d1"], ["d2"]].map((l) =>
  l.map((n) => E + n),
);
const CLASSES = [["B"], ["C1"], ["C2"]].map((l) => l.map((n) => E + n));
const VOCABULARY = new Set([...PREDICATES.flat(), RDF_TYPE, SAME_AS]);

type Random = (n: number) => number;
export function random(seed: number): Random {
  let state = seed * 2654435761;
  return (n) => {
    state = (Math.imul(state, 1664525) + 1013904223) | 0;
    return (state >>> 8) % n;
  };
}
const pick = <T>(r: Random, list: readonly T[]) => list[r(list.length)]!;
const upTo = <T>(lists: readonly T[][], layer: number) =>
  lists.slice(0, layer + 1).flat();

export function rules(r: Random): Spec[] {
  const out: Spec[] = [];
  for (let layer = 1; layer <= 2; layer++) {
    for (let index = r(2) + 1; index > 0; index--) {
      const term = () => (r(5) ? pick(r, ["?x", "?y"]) : pick(r, NODES));
      const first: Pattern = r(4)
        ? ["?x", pick(r, upTo(PREDICATES, layer)), "?y"]
        : ["?x", pick(r, upTo(PREDICATES, layer)), "?x"];
      const positive = [first];
      const hasY = first[2] === "?y";
      if (!hasY) positive.push(["?y", pick(r, PREDICATES[0]!), "?x"]);
      if (r(2)) {
        positive.push(
          r(3)
            ? [term(), pick(r, upTo(PREDICATES, layer)), "?z"]
            : [term(), RDF_TYPE, pick(r, upTo(CLASSES, layer))],
        );
      }
      const negated: Pattern[] = [];
      for (let n = r(3); n > 0; n--) {
        const wild = `?_w${n}`;
        const argument = (end = "") => (r(3) ? term() : wild + end);
        const kind = r(8);
        if (kind === 0) {
          // The same term twice never holds, which the reasoner refuses.
          const subject = term();
          let object = term();
          while (object === subject) object = term();
          negated.push([subject, SAME_AS, object]);
        } else if (kind <= 2) {
          negated.push([
            argument(),
            RDF_TYPE,
            pick(r, upTo(CLASSES, layer - 1)),
          ]);
        } else if (kind === 3) {
          negated.push([wild, pick(r, upTo(PREDICATES, layer - 1)), wild]);
        } else {
          negated.push([
            argument("s"),
            pick(r, upTo(PREDICATES, layer - 1)),
            argument("o"),
          ]);
        }
      }
      const spec: Spec = {
        name: `r${layer}-${index}`,
        stratum: layer,
        positive,
        negated,
      };
      if (r(5) === 0) spec.inconsistent = ["?x", "?y"];
      else {
        spec.head = r(3)
          ? [pick(r, ["?x", "?y"]), pick(r, PREDICATES[layer]!), term()]
          : [term(), RDF_TYPE, pick(r, CLASSES[layer]!)];
      }
      out.push(spec);
    }
  }
  return out;
}

const iri = (value: string) => df.namedNode(value);
const fact = (s: string, p: string, o: string) =>
  df.quad(iri(s), iri(p), iri(o));

export function triple(r: Random, axioms: boolean): Quad {
  const kind = r(axioms ? 14 : 11);
  if (kind < 6) {
    return fact(pick(r, NODES), pick(r, PREDICATES[0]!), pick(r, NODES));
  }
  if (kind < 8) return fact(pick(r, NODES), RDF_TYPE, CLASSES[0]![0]!);
  if (kind === 8) return fact(pick(r, NODES), SAME_AS, pick(r, NODES));
  // Asserted facts of a derived predicate, which negation must see too.
  if (kind < 11) {
    return fact(pick(r, NODES), pick(r, PREDICATES.flat()), pick(r, NODES));
  }
  const from = r(3);
  const to = from + r(3 - from);
  if (kind === 11) {
    return fact(
      pick(r, PREDICATES[from]!),
      SUB_PROPERTY,
      pick(r, PREDICATES[to]!),
    );
  }
  if (kind === 12) {
    return fact(pick(r, CLASSES[from]!), SUB_CLASS, pick(r, CLASSES[to]!));
  }
  return fact(
    pick(r, PREDICATES.flat()),
    RDF_TYPE,
    pick(r, [SYMMETRIC, TRANSITIVE]),
  );
}

export function compile(spec: Spec): CustomRule {
  const variables = new Map<string, Variable>();
  const term = (name: string) => {
    if (!name.startsWith("?")) return iri(name);
    let v = variables.get(name);
    if (!v) variables.set(name, (v = new Variable(name.slice(1))));
    return v;
  };
  const lower = ([s, p, o]: Pattern) => [term(s), term(p), term(o)] as const;
  return {
    name: spec.name,
    body: [
      ...spec.positive.map(lower),
      ...spec.negated.map((n) => ({ not: lower(n) })),
    ],
    ...(spec.head && { head: [lower(spec.head)] }),
    ...(spec.inconsistent && { inconsistent: spec.inconsistent.map(term) }),
  };
}

const compared = (key: string) => {
  const [s, p, o] = key.split(" ") as [string, string, string];
  if (!VOCABULARY.has(p) || !s.startsWith(E) || !o.startsWith(E)) return false;
  return p !== SAME_AS || s !== o;
};
const sorted = (keys: Iterable<string>) =>
  [...new Set(keys)].filter(compared).sort().join("\n");
const quadKey = (q: Quad) => `${tripleKey(q)} ${q.graph.value}`;
const listing = (reasoner: Reasoner) => [...reasoner.closure()].map(quadKey);

/** expected lists every quad the closure should hold, and inconsistencies. */
async function expected(asserted: readonly Quad[], specs: readonly Spec[]) {
  const union = await solve(asserted, specs);
  const graphs = new Set(asserted.map((q) => q.graph.value));
  const same = new Map<string, string>();
  for (const q of union.facts.values()) {
    if (q.predicate.value !== SAME_AS) continue;
    const { value } = q.subject;
    const least = same.get(value) ?? value;
    if (q.object.value < least) same.set(value, q.object.value);
  }
  /** canonical names each term by the least one it is the same as. */
  const canonical = (list: Iterable<string>) =>
    [
      ...new Set(
        [...list].map((report) =>
          report
            .split(" ")
            .map((part) => same.get(part) ?? part)
            .join(" "),
        ),
      ),
    ].sort();
  const quads = new Set<string>();
  const named = graphs.size > 1 || (graphs.size === 1 && !graphs.has(""));
  if (!named) {
    for (const key of union.facts.keys()) quads.add(`${key} `);
  } else {
    const listed = new Set<string>();
    for (const graph of graphs) {
      const mine = asserted.filter((q) => q.graph.value === graph);
      const alone =
        graphs.size === 1
          ? union
          : await solve(mine, specs, [...union.facts.values()]);
      for (const key of alone.facts.keys()) {
        listed.add(key);
        quads.add(`${key} ${graph}`);
      }
    }
    for (const key of union.facts.keys()) {
      if (!listed.has(key)) quads.add(`${key} ${DERIVED_GRAPH.value}`);
    }
  }
  return { quads: sorted(quads), inconsistent: union.inconsistent, canonical };
}

const reports = (reasoner: Reasoner) =>
  reasoner
    .inconsistencies()
    .map((i) => [i.rule, ...i.terms.map((t) => t.value)].join(" "));

/** runNegationSeed returns what failed, `"rejected"`, or `null`. */
export async function runNegationSeed(seed: number): Promise<string | null> {
  const r = random(seed);
  const specs = rules(r);
  const graphs = seed % 3 === 0;
  const axioms = seed % 2 === 0;
  const fresh = () => {
    const q = triple(r, axioms);
    if (!graphs) return q;
    const graph = iri(`${E}g${r(3)}`);
    return df.quad(q.subject, q.predicate, q.object, graph);
  };
  let asserted = new Map<string, Quad>();
  for (let n = r(10) + 2; n > 0; n--) {
    const q = fresh();
    asserted.set(quadKey(q), q);
  }
  const reasoner = new Reasoner({ rules: specs.map(compile) });
  const fail = (step: string, what: string, got: unknown, want: unknown) =>
    `seed ${seed} ${step} ${what}\nrules ${JSON.stringify(specs)}\n` +
    `asserted ${[...asserted.keys()].join("\n")}\n` +
    `got ${JSON.stringify(got)}\nwant ${JSON.stringify(want)}`;
  try {
    reasoner.add(asserted.values());
    let before = listing(reasoner);
    for (let step = 0; step < 6; step++) {
      const op =
        step === 0 ? "run" : pick(r, ["add", "extend", "retract", "update"]);
      const gone =
        op === "retract" || op === "update"
          ? [...asserted.values()].filter(() => r(3) === 0)
          : [];
      const added =
        op === "add" || op === "extend" || op === "update"
          ? Array.from({ length: r(4) + 1 }, fresh)
          : [];
      const next = new Map(asserted);
      for (const q of gone) next.delete(quadKey(q));
      for (const q of added) next.set(quadKey(q), q);
      asserted = next;
      let got: { added?: Quad[]; removed?: Quad[] } = {};
      if (op === "add") {
        reasoner.add(added);
        reasoner.run();
      } else if (op === "extend") got = { added: reasoner.extend(added) };
      else if (op === "retract") got = { removed: reasoner.retract(gone) };
      else if (op === "update") got = reasoner.update(gone, added);
      const after = listing(reasoner);
      const want = await expected([...asserted.values()], specs);
      if (sorted(after) !== want.quads) {
        const mine = new Set(sorted(after).split("\n"));
        const theirs = new Set(want.quads.split("\n"));
        return fail(
          `${step} ${op}`,
          "closure (extra, missing)",
          [...mine].filter((k) => !theirs.has(k)),
          [...theirs].filter((k) => !mine.has(k)),
        );
      }
      // A graph names its own terms in a report, so compare rule names there.
      const shape = (list: Iterable<string>) =>
        String(
          graphs
            ? [...new Set([...list].map((l) => l.split(" ")[0]))].sort()
            : want.canonical(list),
        );
      const found = shape(reports(reasoner));
      if (found !== shape(want.inconsistent)) {
        return fail(
          `${step} ${op}`,
          "inconsistencies",
          found,
          want.inconsistent,
        );
      }
      // Without negation, update is retract then extend, so a quad may be in
      // both lists. What counts is the difference they make.
      const both = new Set((got.removed ?? []).map(quadKey));
      for (const [side, mine, other] of [
        ["added", after, before],
        ["removed", before, after],
      ] as const) {
        const reported = got[side];
        // Only update lists a quad that moves between graphs.
        if (!reported || (graphs && op !== "update")) continue;
        const had = new Set(other);
        const difference = sorted(mine.filter((k) => !had.has(k)));
        const unmoved = new Set(
          side === "added"
            ? reported.map(quadKey).filter((k) => both.has(k) && had.has(k))
            : (got.added ?? []).map(quadKey).filter((k) => had.has(k)),
        );
        const said = sorted(
          reported.map(quadKey).filter((k) => !unmoved.has(k)),
        );
        if (difference !== said) {
          return fail(`${step} ${op}`, side, said, difference);
        }
      }
      before = after;
    }
  } catch (error) {
    if (error instanceof ReasonerStratificationError) {
      if (axioms) return "rejected";
      return fail("?", "rejected without axioms", error.message, null);
    }
    throw error;
  }
  return null;
}
