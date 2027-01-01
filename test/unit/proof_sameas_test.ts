// Proofs through owl:sameAs, and forgeries of them.
import { assert, assertEquals } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import { checkProof, type ProofStep, Reasoner } from "@/mod.ts";

const EX = "https://rules.example/";
const RDF_TYPE = df.namedNode(
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
);
const SAME_AS = df.namedNode("http://www.w3.org/2002/07/owl#sameAs");
const SUB_CLASS = df.namedNode(
  "http://www.w3.org/2000/01/rdf-schema#subClassOf",
);
const ex = (name: string) => df.namedNode(EX + name);
const t = (s: string, p: ReturnType<typeof ex>, o: string) =>
  df.quad(ex(s), p, ex(o));

test("every triple of merged terms has a proof", () => {
  const data = [
    t("tom", RDF_TYPE, "Cat"),
    t("thomas", ex("likes"), "milk"),
    t("Cat", SUB_CLASS, "Animal"),
    t("tommy", SAME_AS, "thomas"),
    t("thomas", SAME_AS, "tom"),
    t("milk", SAME_AS, "lait"),
  ];
  // Added one at a time, so that facts are renamed after they are derived.
  const reasoner = new Reasoner({ trace: true });
  for (const quad of data) reasoner.extend([quad]);
  let checked = 0;
  for (const q of reasoner.closure()) {
    const proof = reasoner.explain(q.subject, q.predicate, q.object)!;
    const result = checkProof(proof, { asserted: data });
    assert(result.valid, `${q.subject.value} ${q.object.value}`);
    assertEquals(result.conclusion.terms, [q.subject, q.predicate, q.object]);
    checked++;
  }
  assert(checked > 20);
  const proof = reasoner.explain(ex("tommy"), RDF_TYPE, ex("Animal"))!;
  assert(proof.steps.some((step) => step.rule === "same-as"));
});

const given = [
  t("a", ex("likes"), "b"),
  t("a", RDF_TYPE, "P"),
  t("b", RDF_TYPE, "Q"),
];
const step = (
  rule: string,
  quad: (typeof given)[number],
  premises: number[] = [],
  relation = "triple",
): ProofStep => ({
  rule,
  premises,
  conclusion: {
    relation,
    terms: [quad.subject, quad.predicate, quad.object],
  },
  absent: [],
});
const check = (...steps: ProofStep[]) =>
  checkProof({ steps }, { asserted: given }).valid;

test("only a sameAs conclusion makes two terms the same", () => {
  const forged = t("b", RDF_TYPE, "P");
  assertEquals(
    check(
      step("asserted", given[0]!),
      step("asserted", given[1]!),
      step("same-as", forged, [1]),
    ),
    false,
  );
});

test("a same-as step takes one premise of its own relation", () => {
  const [, a] = given;
  assert(check(step("asserted", a!), step("same-as", a!, [0])));
  assert(!check(step("asserted", a!), step("same-as", a!, [0, 0])));
  assert(!check(step("asserted", a!), step("same-as", a!, [])));
  assert(!check(step("asserted", a!), step("same-as", a!, [0], "list")));
  assert(!check(step("asserted", a!, [], "list")));
});

test("a proof follows a long chain of sameAs", () => {
  const data = [t("n0", ex("likes"), "milk")];
  for (let i = 0; i < 6; i++) data.push(t(`n${i}`, SAME_AS, `n${i + 1}`));
  const reasoner = new Reasoner({ trace: true });
  reasoner.add(data);
  for (let i = 0; i <= 6; i++) {
    const proof = reasoner.explain(ex(`n${i}`), ex("likes"), ex("milk"))!;
    assert(checkProof(proof, { asserted: data }).valid, `n${i}`);
  }
});
