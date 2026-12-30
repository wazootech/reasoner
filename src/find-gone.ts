import type { TripleKeys } from "@/closure-view.ts";
import { graphKey } from "@/graph-keys.ts";
import type { Asserted, Triple } from "@/reasoner-types.ts";

/** findGone finds the asserted `quads`, and those no other graph asserts. */
export function findGone(
  quads: readonly Triple[],
  graphs: ReadonlyMap<string, Asserted>,
  refs: ReadonlyMap<string, number>,
  keys: TripleKeys,
): { gone: Triple[]; lost: Triple[] } {
  const gone = new Map<string, Triple>();
  const counts = new Map<string, number>();
  for (const quad of quads) {
    const key = keys.of(quad.subject, quad.predicate, quad.object);
    const id = `${graphKey(quad.graph)}\0${key}`;
    if (gone.has(id)) continue;
    if (graphs.get(graphKey(quad.graph))?.triples.has(key)) {
      gone.set(id, quad);
      counts.set(key, (counts.get(key) ?? 0) + 1);
    }
  }
  const lost = [...gone.values()].filter((quad) => {
    const key = keys.of(quad.subject, quad.predicate, quad.object);
    return refs.get(key) === counts.get(key);
  });
  return { gone: [...gone.values()], lost };
}
