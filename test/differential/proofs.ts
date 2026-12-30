// Every triple and inconsistency of a traced reasoner must have a proof that
// checkProof accepts, with the asked-for conclusion, on random OWL graphs:
// after a first run, after extend, and after retract.
import type { Quad } from "@rdfjs/types";
import { termKey } from "@wazootech/sparql-engine/term";
import {
  checkProof,
  type Proof,
  type ProofFact,
  Reasoner,
  ReasonerStratificationError,
} from "@/mod.ts";
import { generate, prng, quadIn } from "./differential.ts";
import { compile, random, rules, triple } from "./negation.ts";

const key = (terms: ProofFact["terms"]) => terms.map(termKey).join(" ");

/** check returns why `proof` does not prove `terms` from `asserted`. */
function check(
  proof: Proof | undefined,
  asserted: readonly Quad[],
  terms: ProofFact["terms"],
  closure: readonly Quad[],
): string | undefined {
  if (proof === undefined) return "no proof";
  const result = checkProof(proof, { asserted, closure });
  if (!result.valid) {
    const step = proof.steps[result.step]!;
    return (
      `${result.reason} at ${step.rule}: ${key(step.conclusion.terms)} from ` +
      step.premises.map((p) => key(proof.steps[p]!.conclusion.terms)).join(", ")
    );
  }
  const got = result.conclusion.terms.slice(0, terms.length);
  return key(got) === key(terms) ? undefined : "proves something else";
}

/** runProofSeed returns how many proofs were checked, and the first failure. */
export function runProofSeed(seed: number): {
  checked: number;
  failure?: string;
} {
  const random = prng(seed);
  const all = generate(seed).map((t) => quadIn(t));
  const later = all.filter(() => random() < 0.25);
  let asserted = all.filter((q) => !later.includes(q));
  const reasoner = new Reasoner({ trace: true });
  reasoner.add(asserted);
  let checked = 0;
  const verify = (step: string) => {
    const closure = [...reasoner.closure("complete")];
    for (const q of closure) {
      const terms = [q.subject, q.predicate, q.object];
      const proof = reasoner.explain(q.subject, q.predicate, q.object);
      const failure = check(proof, asserted, terms, closure);
      checked++;
      if (failure) return `seed ${seed} ${step} ${key(terms)}: ${failure}`;
    }
    for (const report of reasoner.inconsistencies()) {
      const proof = reasoner.explainInconsistency(report);
      const result = proof && checkProof(proof, { asserted, closure });
      checked++;
      if (!result?.valid) {
        const why = check(proof, asserted, [], closure);
        return `seed ${seed} ${step} inconsistency ${report.rule}: ${why}`;
      }
    }
    return undefined;
  };
  let failure = verify("run");
  if (!failure) {
    reasoner.extend(later);
    asserted = all;
    failure = verify("extend");
  }
  if (!failure) {
    const gone = all.filter(() => random() < 0.25);
    reasoner.retract(gone);
    asserted = all.filter((q) => !gone.includes(q));
    failure = verify("retract");
  }
  return { checked, failure };
}

/**
 * runNegationProofSeed does the same with rules that have negation, where the
 * checker is given the closure to judge absence against.
 */
export function runNegationProofSeed(seed: number): {
  checked: number;
  failure?: string;
} {
  const r = random(seed);
  const custom = rules(r).map(compile);
  const axioms = seed % 2 === 0;
  const asserted = Array.from({ length: r(10) + 2 }, () => triple(r, axioms));
  const reasoner = new Reasoner({ rules: custom, trace: true });
  reasoner.add(asserted);
  let checked = 0;
  try {
    const closure = [...reasoner.closure("complete")];
    const options = { asserted, rules: custom, closure };
    for (const q of closure) {
      const terms = [q.subject, q.predicate, q.object];
      const proof = reasoner.explain(q.subject, q.predicate, q.object);
      const result = proof && checkProof(proof, options);
      checked++;
      if (!result?.valid || key(result.conclusion.terms) !== key(terms)) {
        const why = result && !result.valid ? result.reason : "wrong proof";
        return { checked, failure: `seed ${seed} ${key(terms)}: ${why}` };
      }
    }
    for (const report of reasoner.inconsistencies()) {
      const proof = reasoner.explainInconsistency(report);
      const result = proof && checkProof(proof, options);
      checked++;
      if (!result?.valid) {
        const failure = `seed ${seed} inconsistency ${report.rule}`;
        return { checked, failure };
      }
    }
  } catch (error) {
    if (!(error instanceof ReasonerStratificationError)) throw error;
  }
  return { checked };
}
