import type { Literal } from "@rdfjs/types";
import {
  type DatatypeValue,
  differentValues,
  literalDatatype,
  literalValue,
} from "@/owl2rl/datatypes.ts";
import { RDF, XSD } from "@/owl2rl/vocabulary.ts";
import type { BuiltinContext } from "@/rule.ts";
import { textWork } from "@/term-size.ts";

/** literalsOf yields the members of `id`'s class that are literals. */
export function* literalsOf(
  id: number,
  context: BuiltinContext,
): Generator<[number, Literal]> {
  for (const member of context.members(context.find(id))) {
    const term = context.term(member);
    if (term.termType === "Literal") yield [member, term];
  }
}

/**
 * isPlainString is `true` for the datatypes the old ruleset typed directly
 * instead of indexing them for value comparison.
 */
export function isPlainString(literal: Literal): boolean {
  const datatype = literalDatatype(literal);
  return datatype === XSD.string.value || datatype === RDF.langString.value;
}

/**
 * someValuesDiffer: some non-string (or, with `strings`, `xsd:string`)
 * literals of the two classes differ. It parses each literal once, and counts
 * each comparison as work.
 */
export function someValuesDiffer(
  left: number,
  right: number,
  context: BuiltinContext,
  strings: boolean,
): boolean {
  const a = valuesOf(left, context, strings);
  const b = left === right ? a : valuesOf(right, context, strings);
  for (const [x, xSize] of a) {
    for (const [y, ySize] of b) {
      context.work(1 + textWork(Math.min(xSize, ySize)));
      if (differentValues(x, y)) return true;
    }
  }
  return false;
}

/** valuesOf parses the literals of a class that {@link someValuesDiffer} compares. */
function valuesOf(
  id: number,
  context: BuiltinContext,
  strings: boolean,
): [DatatypeValue | null, number][] {
  const values: [DatatypeValue | null, number][] = [];
  for (const [, literal] of literalsOf(id, context)) {
    if (isPlainString(literal) !== strings) continue;
    if (strings && literalDatatype(literal) !== XSD.string.value) continue;
    values.push([literalValue(literal), literal.value.length]);
  }
  return values;
}
