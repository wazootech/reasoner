import type { Quad, Term } from "@rdfjs/types";
import { dataFactory, termKey } from "@wazootech/sparql-engine/term";
import type { TripleKeys } from "@/closure-view.ts";
import type { Equality } from "@/equality.ts";
import { generalizedQuad } from "@/generalized-quad.ts";
import type { Meter } from "@/limits.ts";
import { NONE } from "@/owl2rl/rules.ts";
import type { TermDictionary } from "@/term-dictionary.ts";
import { quadSize, textWork } from "@/term-size.ts";
import { DEFAULT_KEY } from "@/graph-keys.ts";
import type { GraphsAlone } from "@/graphs-alone.ts";
import {
  type Asserted,
  type CoreInconsistency,
  DERIVED_GRAPH,
  type Inconsistency,
} from "@/reasoner-types.ts";

/**
 * graphReports names the graph each inconsistency is in: each graph whose own
 * closure has it, else the derived graph.
 */
export function graphReports(
  all: readonly CoreInconsistency[],
  graphs: ReadonlyMap<string, Asserted>,
  alone: GraphsAlone<Asserted>,
  key: (report: CoreInconsistency) => string,
): Inconsistency[] {
  const reports: Inconsistency[] = [];
  const known = new Set<string>();
  alone.listing(graphs);
  for (const [name, { graph }] of graphs) {
    for (const report of alone.of(name, graphs).inconsistencies) {
      known.add(key(report));
      reports.push({ ...report, graph });
    }
  }
  for (const report of all) {
    if (!known.has(key(report))) {
      reports.push({ ...report, graph: DERIVED_GRAPH });
    }
  }
  return reports;
}

const DERIVED_KEY = termKey(DERIVED_GRAPH);

/**
 * labelsOf returns the keys of the graphs that list an entailed triple: the
 * default graph for an axiom, each graph that asserts it or entails it alone
 * (`alone` is given when there is more than one), else the derived graph.
 */
export function labelsOf(
  key: string,
  axiom: boolean,
  graphs: ReadonlyMap<string, Asserted>,
  alone: GraphsAlone<Asserted> | undefined,
): string[] {
  const labels = new Set<string>(axiom ? [DEFAULT_KEY] : []);
  if (alone !== undefined) {
    for (const graph of alone.listing(graphs).get(key) ?? []) labels.add(graph);
  } else {
    for (const [graph, { triples }] of graphs) {
      if (!axiom || triples.has(key)) labels.add(graph);
    }
  }
  if (labels.size === 0) labels.add(DERIVED_KEY);
  return [...labels];
}

/** reportKey is what two reports of one violation share. */
export function reportKey(
  { rule, terms }: CoreInconsistency,
  known: TermDictionary,
  equality: Equality,
): string {
  const ids = terms.map((term) => equality.find(known.id(term)));
  return `${rule} ${ids.join(" ")}`;
}

/** reportRow is the row the engine stores for one reported violation. */
export function reportRow(rule: string, terms: readonly Term[]): Term[] {
  const padded = [...terms];
  while (padded.length < 5) padded.push(NONE);
  return [dataFactory.literal(rule), ...padded];
}

/** labelQuads copies each quad into the graphs `graphsOf` names for it. */
export function labelQuads(
  quads: readonly Quad[],
  keys: TripleKeys,
  meter: Meter,
  graphsOf: (key: string) => readonly Term[],
): Quad[] {
  const out: Quad[] = [];
  for (const { subject, predicate, object } of quads) {
    const key = keys.of(subject, predicate, object);
    meter.work(textWork(quadSize({ subject, predicate, object })));
    for (const graph of graphsOf(key)) {
      out.push(generalizedQuad(subject, predicate, object, graph));
    }
  }
  return out;
}

/** graphTerm is the term of the graph called `key`. */
export function graphTerm(
  key: string,
  graphs: ReadonlyMap<string, Asserted>,
): Term {
  if (key === DEFAULT_KEY) return dataFactory.defaultGraph();
  if (key === DERIVED_KEY) return DERIVED_GRAPH;
  return graphs.get(key)!.graph;
}
