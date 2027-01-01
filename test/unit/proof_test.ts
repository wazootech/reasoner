import { assert, assertEquals, assertThrows } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import type { Term } from "@rdfjs/types";
import {
  checkProof,
  type CustomRule,
  type Proof,
  type ProofStep,
  Reasoner,
  Variable,
  variables,
} from "@/mod.ts";

const EX = "https://rules.example/";
const RDF_TYPE = df.namedNode(
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
);
const SUB_CLASS = df.namedNode(
  "http://www.w3.org/2000/01/rdf-schema#subClassOf",
);
const DISJOINT = df.namedNode("http://www.w3.org/2002/07/owl#disjointWith");
const SAME_AS = df.namedNode("http://www.w3.org/2002/07/owl#sameAs");
const ex = (name: string) => df.namedNode(EX + name);
const t = (s: string, p: Term, o: string) =>
  df.quad(ex(s), p as ReturnType<typeof ex>, ex(o));
const { a, _ap } = variables() as Record<string, Variable>;

const block: CustomRule = {
  name: "unapproved",
  body: [[a!, RDF_TYPE, ex("Action")], { not: [_ap!, ex("approves"), a!] }],
  head: [[a!, RDF_TYPE, ex("Blocked")]],
};
const asserted = [
  t("Payment", SUB_CLASS, "Action"),
  t("pay", RDF_TYPE, "Payment"),
];
const approval = t("ann", ex("approves"), "pay");

function blockedProof() {
  const reasoner = new Reasoner({ rules: [block], trace: true });
  reasoner.add(asserted);
  const proof = reasoner.explain(ex("pay"), RDF_TYPE, ex("Blocked"))!;
  const options = {
    asserted,
    rules: [block],
    closure: [...reasoner.closure()],
  };
  return { reasoner, proof, options };
}
const last = (proof: Proof) => proof.steps.at(-1)!;
/** tampered replaces one step of `proof`. */
const tampered = (
  proof: Proof,
  index: number,
  change: Partial<ProofStep>,
): Proof => ({
  steps: proof.steps.map((step, i) =>
    i === index ? { ...step, ...change } : step,
  ),
});
const reason = (result: ReturnType<typeof checkProof>) =>
  result.valid ? "valid" : result.reason;

test("a proof names the rules, the premises and what was absent", () => {
  const { proof, options } = blockedProof();
  assertEquals(
    proof.steps.map((step) => step.rule),
    ["asserted", "asserted", "cax-sco", "unapproved"],
  );
  assertEquals(last(proof).premises, [2]);
  const [pattern] = last(proof).absent;
  assert(pattern![0] instanceof Variable);
  assertEquals(pattern![2]!.constructor, ex("pay").constructor);
  assert(checkProof(proof, options).valid);
});

test("a false conclusion is rejected at its step", () => {
  const { proof, options } = blockedProof();
  const forged = tampered(proof, 3, {
    conclusion: {
      relation: "triple",
      terms: [ex("pay"), RDF_TYPE, ex("Paid")],
    },
  });
  const result = checkProof(forged, options);
  assertEquals(result.valid, false);
  assertEquals(!result.valid && result.step, 3);
});

test("forged steps are rejected for the right reason", () => {
  const { proof, options } = blockedProof();
  const check = (change: Partial<ProofStep>, index = 3) =>
    reason(checkProof(tampered(proof, index, change), options));
  assertEquals(check({ rule: "nope" }), "unknown rule nope");
  assertEquals(check({ rule: "cax-sco" }), "wrong number of premises");
  assertEquals(check({ premises: [3] }), "premise is not earlier");
  assertEquals(check({ premises: [-1] }), "premise is not earlier");
  assertEquals(check({ premises: [0] }), "premise 1 does not match the rule");
  assertEquals(
    check({ rule: "asserted", premises: [] }),
    "not an asserted triple or an axiom",
  );
  assertEquals(
    check({ rule: "same-as", premises: [2] }),
    "conclusion is not the premise under other names",
  );
  // Leaving out, or changing, what had to be absent.
  assertEquals(
    check({ absent: [] }),
    "conclusion does not follow from the premises",
  );
  assertEquals(
    check({ absent: [[_ap!, ex("approves"), ex("other")]] }),
    "conclusion does not follow from the premises",
  );
  // Nor may a wildcard be narrowed to one term that happens to be absent.
  assertEquals(
    check({ absent: [[ex("bob"), ex("approves"), ex("pay")]] }),
    "conclusion does not follow from the premises",
  );
  assertEquals(reason(checkProof({ steps: [] }, options)), "empty");
});

test("a proof saved as JSON is checked like the original", () => {
  const { proof, options } = blockedProof();
  const saved = JSON.parse(JSON.stringify(proof)) as Proof;
  assert(checkProof(saved, options).valid);
  assertEquals(
    reason(checkProof(saved, { ...options, closure: [approval] })),
    "an absent pattern is present",
  );
  const { b, _bp } = variables() as Record<string, Variable>;
  const rule: CustomRule = {
    name: "two-wildcards",
    body: [[b!, RDF_TYPE, ex("Action")], { not: [_ap!, ex("approves"), _bp!] }],
    head: [[b!, RDF_TYPE, ex("Blocked")]],
  };
  const reasoner = new Reasoner({ rules: [rule], trace: true });
  reasoner.add(asserted);
  const two = JSON.parse(
    JSON.stringify(reasoner.explain(ex("pay"), RDF_TYPE, ex("Blocked"))),
  ) as Proof;
  const given = { asserted, rules: [rule], closure: [...reasoner.closure()] };
  assert(checkProof(two, given).valid);
  // One name for both wildcards would check less than the rule asks.
  const [subject, predicate] = last(two).absent[0]!;
  const narrowed = tampered(two, two.steps.length - 1, {
    absent: [[subject!, predicate!, subject!]],
  });
  assertEquals(
    reason(checkProof(narrowed, given)),
    "conclusion does not follow from the premises",
  );
});

test("a malformed proof is invalid, and does not throw", () => {
  const { proof, options } = blockedProof();
  const check = (value: unknown) => checkProof(value as Proof, options);
  const malformed = (step: number) => ({
    valid: false as const,
    step,
    reason: "malformed step",
  });
  for (const value of [undefined, null, {}, { steps: "x" }]) {
    assertEquals(check(value), malformed(0));
  }
  const { conclusion } = last(proof);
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
    assertEquals(check(tampered(proof, 3, change as never)), malformed(3));
  }
  assertEquals(check({ steps: [null] }), malformed(0));
});

test("a proof that relies on absence is rejected once it is present", () => {
  const { proof, options } = blockedProof();
  const now = [...asserted, approval];
  assertEquals(
    reason(checkProof(proof, { ...options, asserted: now })),
    "an absent pattern is present",
  );
  assertEquals(
    reason(checkProof(proof, { ...options, closure: [approval] })),
    "an absent pattern is present",
  );
  const { closure: _, ...open } = options;
  assertEquals(
    reason(checkProof(proof, open)),
    "needs a closure to check absence",
  );
});

test("a proof is rejected when a triple it takes as given is not", () => {
  const { proof, options } = blockedProof();
  const result = checkProof(proof, { ...options, asserted: [asserted[0]!] });
  assertEquals(reason(result), "not an asserted triple or an axiom");
});

test("an inconsistency is proved through sameAs, and after changes", () => {
  const reasoner = new Reasoner({ trace: true });
  const data = [
    t("Cat", DISJOINT, "Dog"),
    t("tom", RDF_TYPE, "Cat"),
    t("thomas", RDF_TYPE, "Dog"),
  ];
  reasoner.add(data);
  assertEquals(reasoner.inconsistencies(), []);
  const same = t("tom", SAME_AS, "thomas");
  reasoner.extend([same]);
  const [report] = reasoner.inconsistencies();
  const proof = reasoner.explainInconsistency(report!)!;
  assert(checkProof(proof, { asserted: [...data, same] }).valid);
  assertEquals(checkProof(proof, { asserted: data }).valid, false);
  reasoner.retract([same]);
  assertEquals(reasoner.explainInconsistency(report!), undefined);
  const left = reasoner.explain(ex("tom"), RDF_TYPE, ex("Cat"))!;
  assert(checkProof(left, { asserted: data }).valid);
});

test("retract drops the proofs of what it takes away", () => {
  const reasoner = new Reasoner({ trace: true });
  reasoner.add([
    t("tom", ex("knows"), "ann"),
    t("ann", ex("knows"), "bob"),
    t("knows", RDF_TYPE, "x"),
  ]);
  reasoner.run();
  reasoner.retract([t("tom", ex("knows"), "ann")]);
  assertEquals(reasoner.explain(ex("tom"), ex("knows"), ex("ann")), undefined);
});

test("without trace, and for what is not entailed, there is no proof", () => {
  const plain = new Reasoner();
  plain.add(asserted);
  assertEquals(plain.explain(ex("pay"), RDF_TYPE, ex("Action")), undefined);
  const traced = new Reasoner({ trace: true });
  traced.add(asserted);
  assert(traced.explain(ex("pay"), RDF_TYPE, ex("Action")));
  assertEquals(traced.explain(ex("pay"), RDF_TYPE, ex("Dog")), undefined);
  assertEquals(traced.explain(ex("pay"), RDF_TYPE, ex("Payment"))!.steps, [
    {
      rule: "asserted",
      premises: [],
      conclusion: {
        relation: "triple",
        terms: [ex("pay"), RDF_TYPE, ex("Payment")],
      },
      absent: [],
    },
  ]);
});

// Forgeries an adversarial review built.
const x = variables() as Record<string, Variable>;
const w = new Variable("w");
const forge = (rule: CustomRule, given: typeof asserted, extra: ProofStep) =>
  checkProof(
    {
      steps: [
        {
          rule: "asserted",
          premises: [],
          conclusion: {
            relation: "triple",
            terms: [given[0]!.subject, given[0]!.predicate, given[0]!.object],
          },
          absent: [],
        },
        extra,
      ],
    },
    { asserted: given, rules: [rule], closure: [] },
  );
const step = (
  rule: string,
  to: string,
  absent: ProofStep["absent"],
  premises = [0],
): ProofStep => ({
  rule,
  premises,
  conclusion: { relation: "triple", terms: [ex("p"), RDF_TYPE, ex(to)] },
  absent,
});

test("one wildcard may not stand for two of the rule's", () => {
  const quiet: CustomRule = {
    name: "quiet",
    body: [[x.x!, RDF_TYPE, ex("P")], { not: [x._a!, ex("knows"), x._b!] }],
    head: [[x.x!, RDF_TYPE, ex("Lonely")]],
  };
  const given = [t("p", RDF_TYPE, "P"), t("ann", ex("knows"), "bob")];
  const forged = step("quiet", "Lonely", [[w, ex("knows"), w]]);
  assertEquals(forge(quiet, given, forged).valid, false);
});

test("absence counts what is asserted, under any of its names", () => {
  const allow: CustomRule = {
    name: "allow",
    body: [
      [x.x!, RDF_TYPE, ex("Action")],
      { not: [x.x!, ex("blocked"), ex("yes")] },
    ],
    head: [[x.x!, RDF_TYPE, ex("Allowed")]],
  };
  const given = [
    t("p", RDF_TYPE, "Action"),
    t("p2", ex("blocked"), "yes"),
    t("p", SAME_AS, "p2"),
  ];
  const absent = [[ex("p"), ex("blocked"), ex("yes")]];
  const forged = step("allow", "Allowed", absent);
  assertEquals(
    reason(forge(allow, given, forged)),
    "an absent pattern is present",
  );
});

test("a malformed proof is invalid rather than an error", () => {
  const given = [t("p", RDF_TYPE, "Action")];
  const short = step("unapproved", "Blocked", [[w, ex("approves")]]);
  assertEquals(forge(block, given, short).valid, false);
  const half = step("unapproved", "Blocked", [], [0.5]);
  assertEquals(reason(forge(block, given, half)), "premise is not earlier");
});

test("proof step names are not rule names", () => {
  for (const name of ["asserted", "same-as"]) {
    assertThrows(
      () => new Reasoner({ rules: [{ ...block, name }] }),
      Error,
      "reserved",
    );
  }
});
