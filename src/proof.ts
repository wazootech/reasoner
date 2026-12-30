import type { Term } from "@rdfjs/types";
import { Variable } from "@/rule.ts";
import type { Grounded, Step, Tracer } from "@/tracer.ts";
import { factKey, type Relation } from "@/relation.ts";
import type { TermDictionary } from "@/term-dictionary.ts";

/** ProofFact is a triple, or a row of one of the reasoner's own relations. */
export interface ProofFact {
  /** relation is `"triple"`, `"inconsistency"`, or one the list rules use. */
  readonly relation: string;
  readonly terms: readonly Term[];
}

/** ProofStep is one inference. */
export interface ProofStep {
  /**
   * rule is an OWL 2 RL or custom rule name, `"asserted"` for a given triple
   * or an axiom, or `"same-as"` for the premise under other names.
   */
  readonly rule: string;
  /** premises are indexes of earlier steps, in the order of the rule's body. */
  readonly premises: readonly number[];
  readonly conclusion: ProofFact;
  /** absent are the patterns that had to match nothing. */
  readonly absent: readonly (readonly (Term | Variable)[])[];
}

/** Proof shows why its last step's conclusion holds. */
export interface Proof {
  readonly steps: readonly ProofStep[];
}

/** renderProof turns the engine's steps into a proof over terms. */
export function renderProof(
  steps: readonly Step[],
  terms: TermDictionary,
): Proof {
  const index = new Map(steps.map((step, i) => [step, i]));
  const wildcards = new Map<number, Variable>();
  const term = (id: number) => {
    if (id >= 0) return terms.term(id);
    let found = wildcards.get(id);
    if (found === undefined) {
      wildcards.set(id, (found = new Variable(`_${wildcards.size}`)));
    }
    return found;
  };
  const fact = ({ relation, args }: Grounded): ProofFact => ({
    relation: relation.name,
    terms: args.map((id) => terms.term(id)),
  });
  return {
    steps: steps.map((step) => ({
      rule: step.rule,
      premises: step.premises.map((premise) => index.get(premise)!),
      conclusion: fact(step),
      absent: step.absent.map(({ args }) => args.map(term)),
    })),
  };
}

/**
 * explainFact proves `args`, a fact stored as `canonical`, or returns
 * `undefined` when no live fact has them.
 */
export function explainFact(
  tracer: Tracer,
  relation: Relation,
  args: readonly number[],
  canonical: readonly number[],
  terms: TermDictionary,
): Proof | undefined {
  const fact = relation.get(factKey(canonical));
  if (fact?.diedAt !== Infinity) return undefined;
  let root = tracer.step(fact);
  if (args.some((id, column) => id !== root.args[column])) {
    // The same fact under the names asked for.
    const involved = [...args, ...root.args];
    const because = { rule: "same-as", premises: [root], absent: [], involved };
    root = tracer.note({ relation, args }, because);
  }
  return renderProof(tracer.proof(root), terms);
}
