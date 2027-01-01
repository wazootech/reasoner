/**
 * checkProof verifies a {@link Proof} on its own: it shares the rule table with
 * the engine, but none of its joins, indexes, equality or evaluation order.
 */
import type { Quad, Term } from "@rdfjs/types";
import { compileCustomRule, type CustomRule } from "@/custom-rule.ts";
import { AXIOMS, OWL2RL_RULES, TRIPLE } from "@/owl2rl/rules.ts";
import type { Proof, ProofFact } from "@/proof.ts";
import { presence } from "@/proof-absence.ts";
import { matchRule } from "@/proof-match.ts";
import { readProof } from "@/proof-read.ts";
import { renamable } from "@/proof-minted.ts";
import { Sameness } from "@/proof-sameness.ts";
import type { Rule, Variable } from "@/rule.ts";

type Given = Pick<Quad, "subject" | "predicate" | "object">;

/** CheckOptions say what a proof is checked against. */
export interface CheckOptions {
  /** asserted are the triples taken as given. */
  readonly asserted: Iterable<Given>;
  /** rules are the custom rules the proof may use. */
  readonly rules?: readonly CustomRule[];
  /**
   * closure is what absence is judged against, beside `asserted` and the
   * proof's own conclusions. The checker can't tell whether it is complete, so
   * a proof with absent patterns is invalid without it.
   */
  readonly closure?: Iterable<Given>;
}

/** CheckResult says whether a proof holds, and if not, which step fails. */
export type CheckResult =
  | { readonly valid: true; readonly conclusion: ProofFact }
  | { readonly valid: false; readonly step: number; readonly reason: string };

export function checkProof(proof: Proof, options: CheckOptions): CheckResult {
  const steps = readProof(proof);
  if (typeof steps === "number") {
    return { valid: false, step: steps, reason: "malformed step" };
  }
  const sameness = new Sameness();
  const key = (terms: readonly Term[]) =>
    terms.map((t) => sameness.id(t)).join(" ");
  const triples = (list: Iterable<Given>) =>
    Array.from(list, (t) => [t.subject, t.predicate, t.object]);
  const asserted = triples(options.asserted);
  const given = new Set([...asserted, ...AXIOMS.map((a) => [...a])].map(key));
  const closure = options.closure && triples(options.closure);
  const rules = new Map<string, Rule>(OWL2RL_RULES.map((r) => [r.name, r]));
  for (const rule of options.rules ?? []) {
    rules.set(rule.name, compileCustomRule(rule, new Set()));
  }
  const absences: { step: number; pattern: readonly (Term | Variable)[] }[] =
    [];
  const minted: { step: number; terms: readonly Term[] }[] = [];
  for (const [index, step] of steps.entries()) {
    const invalid = (reason: string): CheckResult => ({
      valid: false,
      step: index,
      reason,
    });
    const premises = step.premises.map((p) =>
      Number.isInteger(p) && p >= 0 && p < index
        ? steps[p]!.conclusion
        : undefined,
    );
    if (premises.includes(undefined)) return invalid("premise is not earlier");
    const { conclusion } = step;
    if (step.rule === "asserted") {
      if (conclusion.relation !== TRIPLE || !given.has(key(conclusion.terms))) {
        return invalid("not an asserted triple or an axiom");
      }
    } else if (step.rule === "same-as") {
      const [from] = premises;
      if (
        premises.length !== 1 ||
        from!.relation !== conclusion.relation ||
        !sameness.alike(from!.terms, conclusion.terms)
      ) {
        return invalid("conclusion is not the premise under other names");
      }
    } else {
      const rule = rules.get(step.rule);
      if (rule === undefined) return invalid(`unknown rule ${step.rule}`);
      const reason = matchRule(rule, premises as ProofFact[], step, sameness);
      if (reason !== undefined) return invalid(reason);
      if (renamable(conclusion, premises as ProofFact[], sameness)) {
        minted.push({ step: index, terms: conclusion.terms });
      }
      for (const pattern of step.absent) {
        absences.push({ step: index, pattern });
      }
    }
    sameness.learn(conclusion);
  }
  const last = steps.at(-1);
  if (last === undefined) return { valid: false, step: 0, reason: "empty" };
  if (minted.length > 0) {
    if (closure === undefined) {
      const reason = "needs a closure to check a generated term";
      return { valid: false, step: minted[0]!.step, reason };
    }
    const listed = new Set(closure.map(key));
    const unlisted = minted.find(({ terms }) => !listed.has(key(terms)));
    if (unlisted !== undefined) {
      const reason = "a generated term is not in the closure";
      return { valid: false, step: unlisted.step, reason };
    }
  }
  const [first] = absences;
  if (first === undefined) {
    return { valid: true, conclusion: last.conclusion };
  }
  if (closure === undefined) {
    const reason = "needs a closure to check absence";
    return { valid: false, step: first.step, reason };
  }
  // Judged last, against everything the checker holds and every sameAs in it.
  const facts = [
    ...asserted,
    ...AXIOMS,
    ...closure,
    ...steps
      .filter((s) => s.conclusion.relation === TRIPLE)
      .map((s) => s.conclusion.terms),
  ];
  for (const terms of facts) sameness.learn({ relation: TRIPLE, terms });
  const present = presence(facts, sameness);
  const broken = absences.find(({ pattern }) => present(pattern));
  if (broken !== undefined) {
    const reason = "an absent pattern is present";
    return { valid: false, step: broken.step, reason };
  }
  return { valid: true, conclusion: last.conclusion };
}
