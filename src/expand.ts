import type { NamedNode, Quad } from "@rdfjs/types";
import { type ClosureView, shown, type TripleKeys } from "@/closure-view.ts";
import type { Equality } from "@/equality.ts";
import { generalizedQuad } from "@/generalized-quad.ts";
import type { TermDictionary } from "@/term-dictionary.ts";
import type { Meter } from "@/limits.ts";
import type { Fact } from "@/relation.ts";

/** expand yields `fact`'s triple for every member of each term's class. */
export function* expand(
  fact: Fact,
  equality: Equality,
  meter: Meter,
): Generator<[number, number, number]> {
  const [s, p, o] = fact.args as [number, number, number];
  for (const subject of equality.members(s)) {
    for (const predicate of equality.members(p)) {
      for (const object of equality.members(o)) {
        meter.work(1);
        yield [subject, predicate, object];
      }
    }
  }
}

/** quadOf is the quad of three term ids, if `view` lists it. */
export function quadOf(
  terms: TermDictionary,
  s: number,
  p: number,
  o: number,
  view: ClosureView,
): Quad | undefined {
  const predicate = terms.term(p);
  const subject = terms.term(s);
  const object = terms.term(o);
  if (!shown(subject, predicate, object, view)) return undefined;
  return generalizedQuad(subject, predicate as NamedNode, object);
}

/** quadKey is the key that two equal quads share, and no other quad has. */
export function quadKey(keys: TripleKeys, q: Quad): string {
  return `${keys.id(q.graph)}\0${keys.of(q.subject, q.predicate, q.object)}`;
}
