import type { Term } from "@rdfjs/types";
import { termKey } from "@wazootech/sparql-engine/term";
import type { Proof, ProofStep } from "@/proof.ts";
import { Variable } from "@/rule.ts";

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null;

/** isTerm says whether `value` has what the checker reads of a term. */
function isTerm(value: unknown): value is Term {
  try {
    return isRecord(value) && termKey(value as unknown as Term) !== "";
  } catch {
    return false;
  }
}

/**
 * readStep returns a step the checker can use, or `undefined` if it is
 * malformed. JSON keeps only the name of a wildcard, so wildcards that were
 * saved are told apart by name.
 */
function readStep(
  step: unknown,
  saved: Map<string, Variable>,
): ProofStep | undefined {
  if (!isRecord(step) || typeof step.rule !== "string") return undefined;
  const { rule, premises, conclusion, absent } = step;
  if (!Array.isArray(premises) || !Array.isArray(absent)) return undefined;
  if (!isRecord(conclusion) || typeof conclusion.relation !== "string") {
    return undefined;
  }
  const { relation, terms } = conclusion;
  if (!Array.isArray(terms) || !terms.every(isTerm)) return undefined;
  const patterns: (Term | Variable)[][] = [];
  for (const pattern of absent) {
    if (!Array.isArray(pattern)) return undefined;
    const read: (Term | Variable)[] = [];
    for (const arg of pattern) {
      if (arg instanceof Variable || isTerm(arg)) read.push(arg);
      else if (isRecord(arg) && typeof arg.name === "string") {
        const wildcard = saved.get(arg.name) ?? new Variable(arg.name);
        saved.set(arg.name, wildcard);
        read.push(wildcard);
      } else return undefined;
    }
    patterns.push(read);
  }
  return {
    rule,
    premises: [...premises],
    conclusion: { relation, terms: [...terms] },
    absent: patterns,
  };
}

/**
 * readProof returns the steps of a proof, which may come from JSON, or the
 * index of the first malformed one.
 */
export function readProof(proof: Proof): readonly ProofStep[] | number {
  const given: unknown = isRecord(proof) ? proof.steps : undefined;
  if (!Array.isArray(given)) return 0;
  const saved = new Map<string, Variable>();
  const steps: ProofStep[] = [];
  for (const [index, step] of given.entries()) {
    const read = readStep(step, saved);
    if (read === undefined) return index;
    steps.push(read);
  }
  return steps;
}
