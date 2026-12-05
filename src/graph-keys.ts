import type { Term } from "@rdfjs/types";
import { dataFactory, termKey } from "@wazootech/sparql-engine/term";
import type { TripleKeys } from "@/closure-view.ts";
import type { Triple } from "@/reasoner.ts";

/** DEFAULT_KEY is the key of the default graph. */
export const DEFAULT_KEY = termKey(dataFactory.defaultGraph());

/** graphKey is the key of a graph; an absent graph is the default graph. */
export const graphKey = (graph: Term | undefined): string =>
  graph === undefined ? DEFAULT_KEY : termKey(graph);

/**
 * namesAxiom is `true` when one of `quads` puts an axiomatic triple, whose key
 * is in `axioms`, in a named graph. That graph lists the triple beside the
 * default graph, which lists every axiom, so the union closure cannot tell
 * when the named graph starts or stops listing it.
 */
export function namesAxiom(
  quads: Iterable<Triple>,
  axioms: ReadonlySet<string>,
  keys: TripleKeys,
): boolean {
  for (const q of quads) {
    if (graphKey(q.graph) === DEFAULT_KEY) continue;
    if (axioms.has(keys.of(q.subject, q.predicate, q.object))) return true;
  }
  return false;
}
