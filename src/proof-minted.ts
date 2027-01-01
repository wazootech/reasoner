import type { Term } from "@rdfjs/types";
import { termKey } from "@wazootech/sparql-engine/term";
import { isSkolemTerm } from "@/owl2rl/rules.ts";
import type { ProofFact } from "@/proof.ts";
import type { Sameness } from "@/proof-sameness.ts";

/**
 * renamable is `true` when a rule made up a term and could have named it after
 * another term. The engine uses one name of a sameAs class and a proof can't
 * show which, so only the closure can.
 */
export function renamable(
  conclusion: ProofFact,
  premises: readonly ProofFact[],
  sameness: Sameness,
): boolean {
  const given = premises.flatMap((premise) => premise.terms);
  const names = new Set(given.map(termKey));
  return (
    conclusion.relation === "triple" &&
    conclusion.terms.some((t) => isSkolemTerm(t) && !names.has(termKey(t))) &&
    given.some((t: Term) => sameness.members(sameness.id(t)).length > 1)
  );
}
