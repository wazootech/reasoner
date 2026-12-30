import type { Term } from "@rdfjs/types";
import { type AtomPattern, type Rule, Variable } from "@/rule.ts";

/**
 * mayProduce is `true` when a fact `head` derives can match `pattern`. A head
 * that may derive `sameAs` can make any pattern match, by merging terms.
 */
function mayProduce(
  head: AtomPattern,
  pattern: AtomPattern,
  sameAs: Term,
): boolean {
  if (head.relation !== pattern.relation) return false;
  const predicate = head.args[1];
  if (predicate instanceof Variable || sameAs.equals(predicate)) return true;
  return head.args.every((arg, column) => {
    const other = pattern.args[column]!;
    return (
      arg instanceof Variable || other instanceof Variable || arg.equals(other)
    );
  });
}

/**
 * stratify numbers the order in which rules with `negated` patterns may run: a
 * rule runs after every rule that can produce what it requires to be absent. A
 * rule without negation is in stratum 0 unless it reads what a negation rule
 * produces. It throws when a rule's negation depends on its own result.
 *
 * It reads only the rules. OWL axioms in the data can link predicates the
 * rules don't, which the engine checks after evaluation instead.
 */
export function stratify(
  rules: readonly Rule[],
  sameAs: Term,
): Map<Rule, number> {
  const negating = rules.filter((rule) => rule.negated?.length).length;
  const strata = new Map<Rule, number>(
    rules.map((rule) => [rule, rule.negated?.length ? 1 : 0]),
  );
  if (negating === 0) return strata;
  let changed = true;
  while (changed) {
    changed = false;
    for (const rule of rules) {
      for (const source of rules) {
        const feeds = (pattern: AtomPattern) =>
          source.head.some((head) => mayProduce(head, pattern, sameAs));
        let least = 0;
        if (rule.body.some((p) => p.kind === "atom" && feeds(p))) {
          least = strata.get(source)!;
        }
        if (rule.negated?.some(feeds)) least = strata.get(source)! + 1;
        if (least <= strata.get(rule)!) continue;
        if (least > negating) {
          throw new Error(
            `Invalid rule ${JSON.stringify(rule.name)}: it cannot be stratified, ` +
              `because what it requires to be absent depends on what it derives ` +
              `(through ${JSON.stringify(source.name)})`,
          );
        }
        strata.set(rule, least);
        changed = true;
      }
    }
  }
  return strata;
}
