// Proofs that come back from JSON, and malformed ones.
import { assert, assertEquals } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import {
  checkProof,
  type CustomRule,
  type Proof,
  type ProofStep,
  Reasoner,
  Variable,
  variables,
} from "@/mod.ts";

const ex = (name: string) => df.namedNode("https://rules.example/" + name);
const RDF_TYPE = df.namedNode(
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
);
const { a, _ap, _bp } = variables() as Record<string, Variable>;
const asserted = [df.quad(ex("pay"), RDF_TYPE, ex("Action"))];
const approval = df.quad(ex("ann"), ex("approves"), ex("pay"));

/** blockedBy explains why `pay` is blocked when nothing matches `not`. */
function blockedBy(not: readonly [Variable, ReturnType<typeof ex>, Variable]) {
  const rule: CustomRule = {
    name: "unapproved",
    body: [[a!, RDF_TYPE, ex("Action")], { not }],
    head: [[a!, RDF_TYPE, ex("Blocked")]],
  };
  const reasoner = new Reasoner({ rules: [rule], trace: true });
  reasoner.add(asserted);
  const proof = reasoner.explain(ex("pay"), RDF_TYPE, ex("Blocked"))!;
  const closure = [...reasoner.closure()];
  return { proof, options: { asserted, rules: [rule], closure } };
}
const saved = (proof: Proof) => JSON.parse(JSON.stringify(proof)) as Proof;
/** changed replaces parts of the last step of `proof`. */
const changed = (proof: Proof, change: Partial<ProofStep>): Proof => ({
  steps: [...proof.steps.slice(0, -1), { ...proof.steps.at(-1)!, ...change }],
});
const reason = (result: ReturnType<typeof checkProof>) =>
  result.valid ? "valid" : result.reason;

test("a proof saved as JSON is checked like the original", () => {
  const { proof, options } = blockedBy([_ap!, ex("approves"), a!]);
  assert(checkProof(saved(proof), options).valid);
  assertEquals(
    reason(checkProof(saved(proof), { ...options, closure: [approval] })),
    "an absent pattern is present",
  );
});

test("wildcards saved as JSON stay apart", () => {
  const { proof, options } = blockedBy([_ap!, ex("approves"), _bp!]);
  const two = saved(proof);
  assert(checkProof(two, options).valid);
  // One name for both wildcards would check less than the rule asks.
  const [subject, predicate] = two.steps.at(-1)!.absent[0]!;
  const narrowed = changed(two, {
    absent: [[subject!, predicate!, subject!]],
  });
  assertEquals(
    reason(checkProof(narrowed, options)),
    "conclusion does not follow from the premises",
  );
});

test("a malformed proof is invalid, and does not throw", () => {
  const { proof, options } = blockedBy([_ap!, ex("approves"), a!]);
  const check = (value: unknown) => checkProof(value as Proof, options);
  const malformed = (step: number) => ({
    valid: false as const,
    step,
    reason: "malformed step",
  });
  for (const value of [undefined, null, {}, { steps: "x" }]) {
    assertEquals(check(value), malformed(0));
  }
  const { conclusion } = proof.steps.at(-1)!;
  for (const change of [
    { rule: undefined },
    { premises: undefined },
    { absent: undefined },
    { absent: [undefined] },
    { absent: [[{}]] },
    { absent: [[null]] },
    { conclusion: undefined },
    { conclusion: { ...conclusion, relation: undefined } },
    { conclusion: { ...conclusion, terms: undefined } },
    { conclusion: { ...conclusion, terms: [{ termType: "Nope" }] } },
    { conclusion: { ...conclusion, terms: [null] } },
  ]) {
    assertEquals(check(changed(proof, change as never)), malformed(1));
  }
  assertEquals(check({ steps: [null] }), malformed(0));
});
