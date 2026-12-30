// Failures an adversarial review reproduced.
import { assert, assertEquals, assertThrows } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import {
  atom,
  type CustomRule,
  Engine,
  Reasoner,
  type Triple,
  Variable,
  variables,
} from "@/mod.ts";

const EX = "https://rules.example/";
const RDF_TYPE = df.namedNode(
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
);
const SAME_AS = df.namedNode("http://www.w3.org/2002/07/owl#sameAs");
const ex = (name: string) => df.namedNode(EX + name);
const t = (s: string, p: string, o: string, g?: string) =>
  df.quad(ex(s), ex(p), ex(o), g === undefined ? undefined : ex(g));
const isA = (s: string, o: string, g?: string) =>
  df.quad(ex(s), RDF_TYPE, ex(o), g === undefined ? undefined : ex(g));
const { a, _ap, _x } = variables() as Record<string, Variable>;

const block: CustomRule = {
  name: "unapproved",
  body: [[a!, RDF_TYPE, ex("Action")], { not: [_ap!, ex("approves"), a!] }],
  head: [[a!, RDF_TYPE, ex("Blocked")]],
};

test("an update that throws takes no approval away, and hides none", () => {
  const r = new Reasoner({ rules: [block] });
  const approval = t("ann", "approves", "pay");
  r.add([isA("pay", "Action"), approval]);
  r.run();
  const broken = { subject: ex("a"), predicate: ex("b") } as Triple;
  assertThrows(() => r.update([approval], [broken]), Error);
  assert(r.has(approval.subject, approval.predicate, approval.object));
  r.retract([approval]);
  assert(r.has(ex("pay"), RDF_TYPE, ex("Blocked")));
});

test("an engine runs a negation rule its strata leave out", () => {
  const engine = new Engine(
    [
      {
        name: "lonely",
        body: [atom("t", a!, ex("is"), ex("in"))],
        negated: [atom("t", a!, ex("has"), _x!)],
        head: [atom("t", a!, ex("is"), ex("alone"))],
      },
    ],
    {
      equalityRelation: "t",
      sameAs: SAME_AS,
      relations: { t: 3 },
      strata: new Map(),
    },
  );
  const ids = [ex("a"), ex("is"), ex("in")].map((x) => engine.terms.id(x));
  engine.add("t", ids);
  engine.run();
  assertEquals(engine.relation("t").size, 2);
});

test("a graph's violation does not hide another one across graphs", () => {
  const flag: CustomRule = {
    name: "risky",
    body: [
      [a!, RDF_TYPE, ex("Action")],
      [a!, ex("risk"), ex("high")],
      { not: [_ap!, ex("approves"), a!] },
    ],
    inconsistent: [a!],
  };
  const r = new Reasoner({ rules: [flag] });
  r.add([
    isA("a1", "Action", "g1"),
    t("a1", "risk", "high", "g1"),
    isA("a2", "Action", "g1"),
    t("a2", "risk", "high", "g2"),
  ]);
  assertEquals(
    r
      .inconsistencies()
      .map((i) => [i.terms[0]!.value, i.graph.value])
      .sort(),
    [
      [EX + "a1", EX + "g1"],
      [EX + "a2", "https://schema.wazoo.dev/DerivedGraph"],
    ],
  );
});

test("a change while the closure is read throws", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action")]);
  assertThrows(
    () => {
      for (const _quad of r.closure()) r.add([isA("new", "Action")]);
    },
    Error,
    "changed while",
  );
});

test("firings that derive the same thing are queued once", () => {
  const r = new Reasoner({
    rules: [
      {
        name: "any-pair",
        body: [
          [a!, ex("in"), ex("A")],
          [_x!, ex("in"), ex("B")],
          { not: [_ap!, ex("approves"), ex("policy")] },
        ],
        head: [[ex("policy"), ex("is"), ex("unapproved")]],
      },
    ],
    limits: { maxDerivedFacts: 1000 },
  });
  for (let i = 0; i < 300; i++) r.add([t(`a${i}`, "in", "A")]);
  for (let i = 0; i < 300; i++) r.add([t(`b${i}`, "in", "B")]);
  assert(r.has(ex("policy"), ex("is"), ex("unapproved")));
});
