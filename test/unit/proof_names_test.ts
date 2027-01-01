// Proofs where which sameAs name is used matters.
import { assert, assertEquals } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import { checkProof, type ProofStep, Reasoner, Variable } from "@/mod.ts";

const OWL = "http://www.w3.org/2002/07/owl#";
const XSD = "http://www.w3.org/2001/XMLSchema#";
const ex = (name: string) => df.namedNode("https://rules.example/" + name);
const TYPE = df.namedNode("http://www.w3.org/1999/02/22-rdf-syntax-ns#type");
const SAME_AS = df.namedNode(OWL + "sameAs");

test("the engine's proof holds when a premise keeps another datatype name", () => {
  const text = df.literal("abc") as unknown as ReturnType<typeof ex>;
  const same = df.quad(ex("dt"), SAME_AS, df.namedNode(XSD + "boolean"));
  const data = [
    same,
    { ...df.quad(ex("x"), TYPE, ex("dt")), subject: text } as typeof same,
  ];
  const reasoner = new Reasoner({ trace: true });
  reasoner.add(data);
  for (const report of reasoner.inconsistencies()) {
    const proof = reasoner.explainInconsistency(report)!;
    assert(checkProof(proof, { asserted: data }).valid);
  }
});

test("a generated term can't be named after another name unnoticed", () => {
  const trans = df.namedNode(OWL + "TransitiveProperty");
  const data = [
    df.quad(ex("p"), TYPE, trans),
    df.quad(ex("p"), SAME_AS, ex("q")),
  ];
  const reasoner = new Reasoner({ trace: true });
  reasoner.add(data);
  const closure = [...reasoner.closure()];
  let checked = 0;
  for (const q of closure) {
    const proof = reasoner.explain(q.subject, q.predicate, q.object)!;
    const result = checkProof(proof, { asserted: data, closure });
    assert(result.valid, q.object.value);
    const last = proof.steps.at(-1)!;
    if (last.rule !== "prp-trp-chain") continue;
    if (!q.object.value.includes("chain")) continue;
    // The same step, naming the list node after the other name of p.
    const [s, p, o] = last.conclusion.terms;
    const [from, to] = o!.value.includes("%2Fp")
      ? ["%2Fp", "%2Fq"]
      : ["%2Fq", "%2Fp"];
    const forged: ProofStep = {
      ...last,
      conclusion: {
        relation: "triple",
        terms: [s!, p!, df.namedNode(o!.value.replace(from!, to!))],
      },
    };
    const steps = [...proof.steps.slice(0, -1), forged];
    assertEquals(
      checkProof({ steps }, { asserted: data, closure }).valid,
      false,
    );
    assertEquals(checkProof({ steps }, { asserted: data }).valid, false);
    checked++;
  }
  assert(checked > 0);
});

test("absence under a blank-node predicate can't be checked", () => {
  const bp = df.blankNode("bp") as unknown as ReturnType<typeof ex>;
  const x = new Variable("x");
  const w = new Variable("w0");
  const v = new Variable("w1");
  const rules = [
    {
      name: "open",
      body: [
        [x, TYPE, ex("Action")],
        { not: [new Variable("_s"), bp, new Variable("_o")] },
      ] as const,
      head: [[x, TYPE, ex("Blocked")]] as const,
    },
  ];
  const asserted = [df.quad(ex("a"), TYPE, ex("Action"))];
  const step = (rule: string, to: string, absent: ProofStep["absent"]) => ({
    rule,
    premises: absent.length > 0 ? [0] : [],
    conclusion: { relation: "triple", terms: [ex("a"), TYPE, ex(to)] },
    absent,
  });
  const steps = [
    step("asserted", "Action", []),
    step("open", "Blocked", [[w, bp, v]]),
  ];
  assertEquals(
    checkProof({ steps }, { asserted, rules, closure: [] }).valid,
    false,
  );
});
