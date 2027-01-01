import type { NegatedPattern, TriplePattern } from "@/custom-rule.ts";
import { OWL } from "@/owl2rl/vocabulary.ts";
import { Variable } from "@/rule.ts";

/**
 * splitBody checks a custom rule's premises and parts them into the positive
 * ones and the negated ones. A variable only negated patterns use must be
 * marked a wildcard with `_` and stay within one of them. A negated pattern that
 * can never hold is refused too, because its rule would silently never fire.
 */
export function splitBody(
  body: readonly (TriplePattern | NegatedPattern)[],
  check: (pattern: TriplePattern, part: string, index: number) => void,
  fail: (message: string) => never,
): {
  positive: TriplePattern[];
  negated: TriplePattern[];
  bound: ReadonlySet<Variable>;
} {
  const bound = new Set<Variable>();
  const positive: TriplePattern[] = [];
  const negatedAt: [TriplePattern, number][] = [];
  for (const [index, premise] of body.entries()) {
    const not = (premise as Partial<NegatedPattern> | null)?.not;
    const pattern = not ?? (premise as TriplePattern);
    check(pattern, "body", index);
    if (not !== undefined) {
      negatedAt.push([pattern, index]);
      continue;
    }
    positive.push(pattern);
    for (const arg of pattern) if (arg instanceof Variable) bound.add(arg);
  }
  if (positive.length === 0) {
    fail("body needs at least one pattern that is not negated");
  }
  const wildcards = new Map<Variable, number>();
  for (const [pattern, index] of negatedAt) {
    for (const arg of pattern) {
      if (!(arg instanceof Variable) || bound.has(arg)) continue;
      const where = `body pattern ${index + 1}`;
      if (!arg.name.startsWith("_")) {
        fail(
          `unbound variable ?${arg.name} in negated ${where} ` +
            `(name it ?_${arg.name} to mean any term)`,
        );
      }
      if ((wildcards.get(arg) ?? index) !== index) {
        fail(`?${arg.name} is shared by two negated patterns but never bound`);
      }
      wildcards.set(arg, index);
    }
    const [s, p, o] = pattern;
    const open = [s, o].some((arg) => wildcards.has(arg as Variable));
    const same =
      s === o ||
      !(s instanceof Variable || o instanceof Variable || !s.equals(o));
    if (!(p instanceof Variable) && OWL.sameAs.equals(p) && (open || same)) {
      fail(
        `negated body pattern ${index + 1} never holds, ` +
          `because every term is owl:sameAs itself`,
      );
    }
  }
  return { positive, negated: negatedAt.map(([pattern]) => pattern), bound };
}
