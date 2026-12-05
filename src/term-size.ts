import type { Term } from "@rdfjs/types";
import { datatypeFamily } from "@/owl2rl/datatypes.ts";

const XSD_DATETIME = "http://www.w3.org/2001/XMLSchema#dateTime";
const STRINGS = new Set([
  "http://www.w3.org/2001/XMLSchema#string",
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString",
]);

/** quadSize is how many characters the terms of a quad have. */
export function quadSize(quad: {
  readonly subject: Term;
  readonly predicate: Term;
  readonly object: Term;
  readonly graph?: Term;
}): number {
  const { subject, predicate, object, graph } = quad;
  return (
    termSize(subject) +
    termSize(predicate) +
    termSize(object) +
    (graph === undefined ? 0 : termSize(graph))
  );
}

/** termSize is how many characters the text of `term` has. */
export function termSize(term: Term): number {
  if (term.termType === "Literal") {
    return (
      term.value.length +
      (term.language?.length ?? 0) +
      (term.datatype?.value.length ?? 0)
    );
  }
  if (term.termType === "Quad") return quadSize(term);
  return term.value.length;
}

/** textWork is the steps it takes to copy or compare `size` characters. */
export function textWork(size: number): number {
  return size >>> 6;
}

/**
 * readWork is the steps it takes to read `term` in a rule. The rules parse a
 * literal of a datatype they support, and long numbers and times take more than
 * linear time.
 */
export function readWork(term: Term): number {
  const { length } = term.value;
  if (term.termType !== "Literal" || STRINGS.has(term.datatype?.value)) {
    return 1 + textWork(length);
  }
  const family = datatypeFamily(term.datatype.value);
  if (family === undefined) return 1 + textWork(length);
  if (family !== "decimal" && family !== XSD_DATETIME)
    return 1 + (length >>> 5);
  return 1 + (length >>> 2) + Math.floor((length / 1000) ** 2);
}
