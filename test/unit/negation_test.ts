import { assert, assertEquals, assertFalse } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import type { Quad } from "@rdfjs/types";
import {
  type CustomRule,
  DERIVED_GRAPH,
  Reasoner,
  Variable,
  variables,
} from "@/mod.ts";

const EX = "https://rules.example/";
const RDF_TYPE = df.namedNode(
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
);
const SAME_AS = df.namedNode("http://www.w3.org/2002/07/owl#sameAs");
const SUB_PROPERTY = df.namedNode(
  "http://www.w3.org/2000/01/rdf-schema#subPropertyOf",
);
const ex = (name: string) => df.namedNode(EX + name);
const t = (s: string, p: string, o: string, g?: string): Quad =>
  df.quad(ex(s), ex(p), ex(o), g === undefined ? undefined : ex(g));
const isA = (s: string, o: string) => df.quad(ex(s), RDF_TYPE, ex(o));
const { a, x, y, _ap, _x } = variables() as Record<string, Variable>;

const block: CustomRule = {
  name: "unapproved",
  body: [[a!, RDF_TYPE, ex("Action")], { not: [_ap!, ex("approves"), a!] }],
  head: [[a!, RDF_TYPE, ex("Blocked")]],
};
const blocked = (r: Reasoner, name: string) =>
  r.has(ex(name), RDF_TYPE, ex("Blocked"));
const keys = (quads: Iterable<Quad>) =>
  [...quads]
    .map(
      (q) =>
        `${q.subject.value} ${q.predicate.value} ${q.object.value} ${q.graph.value}`,
    )
    .sort();

test("an action with no approval is blocked, an approved one is not", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action"), isA("read", "Action")]);
  r.add([t("ann", "approves", "read")]);
  assert(blocked(r, "pay"));
  assertFalse(blocked(r, "read"));
});

test("adding an approval withdraws the block and removing it restores it", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action")]);
  assert(blocked(r, "pay"));
  const approval = t("ann", "approves", "pay");
  const change = r.update([], [approval]);
  assert(!blocked(r, "pay"));
  assertEquals(keys(change.removed), keys([isA("pay", "Blocked")]));
  assertEquals(
    keys(r.retract([approval])).filter((k) => k.includes("approves")),
    keys([approval]),
  );
  assert(blocked(r, "pay"));
});

test("extend and retract report what they add and remove", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action")]);
  const approval = t("ann", "approves", "pay");
  const added = keys(r.extend([approval]));
  assert(added.includes(keys([approval])[0]!));
  assertFalse(added.includes(keys([isA("pay", "Blocked")])[0]!));
  const removed = keys(r.retract([approval]));
  assert(removed.includes(keys([approval])[0]!));
  assertFalse(blocked(new Reasoner(), "pay"));
});

test("add after a run is judged again", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action")]);
  r.run();
  r.add([t("ann", "approves", "pay")]);
  assertFalse(blocked(r, "pay"));
});

test("negation waits for derived approvals, through OWL and custom rules", () => {
  const r = new Reasoner({
    rules: [
      block,
      {
        name: "manager-approves",
        body: [[x!, ex("manages"), y!]],
        head: [[x!, ex("signs"), y!]],
      },
    ],
  });
  r.add([
    df.quad(ex("signs"), SUB_PROPERTY, ex("approves")),
    isA("pay", "Action"),
    t("ann", "manages", "pay"),
  ]);
  assertFalse(blocked(r, "pay"));
});

test("an approval of a sameAs name counts", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([isA("pay", "Action"), t("ann", "approves", "payment")]);
  assert(blocked(r, "pay"));
  r.extend([df.quad(ex("pay"), SAME_AS, ex("payment"))]);
  assertFalse(blocked(r, "pay"));
});

test("two strata run in order", () => {
  const r = new Reasoner({
    rules: [
      {
        name: "alert",
        body: [
          [a!, RDF_TYPE, ex("Action")],
          { not: [a!, RDF_TYPE, ex("Blocked")] },
        ],
        head: [[a!, RDF_TYPE, ex("Allowed")]],
      },
      block,
    ],
  });
  r.add([isA("pay", "Action"), isA("read", "Action")]);
  r.add([t("ann", "approves", "read")]);
  assert(r.has(ex("read"), RDF_TYPE, ex("Allowed")));
  assertFalse(r.has(ex("pay"), RDF_TYPE, ex("Allowed")));
});

test("a recursive rule with negation stops at obstacles", () => {
  const reach: CustomRule[] = [
    {
      name: "first",
      body: [[x!, ex("adjacent"), y!], { not: [_x!, ex("at"), y!] }],
      head: [[x!, ex("reach"), y!]],
    },
    {
      name: "further",
      body: [
        [x!, ex("reach"), a!],
        [a!, ex("adjacent"), y!],
        { not: [_x!, ex("at"), y!] },
      ],
      head: [[x!, ex("reach"), y!]],
    },
  ];
  const r = new Reasoner({ rules: reach });
  r.add([
    t("s1", "adjacent", "s2"),
    t("s2", "adjacent", "s3"),
    t("s3", "adjacent", "s4"),
  ]);
  assert(r.has(ex("s1"), ex("reach"), ex("s4")));
  r.extend([t("piece", "at", "s3")]);
  assert(r.has(ex("s1"), ex("reach"), ex("s2")));
  assertFalse(r.has(ex("s1"), ex("reach"), ex("s3")));
  assertFalse(r.has(ex("s1"), ex("reach"), ex("s4")));
});

test("a wildcard used twice in one pattern matches equal terms only", () => {
  const r = new Reasoner({
    rules: [
      {
        name: "no-self-loop-anywhere",
        body: [[x!, RDF_TYPE, ex("Action")], { not: [_x!, ex("p"), _x!] }],
        head: [[x!, RDF_TYPE, ex("Ok")]],
      },
    ],
  });
  r.add([isA("pay", "Action"), t("m", "p", "n")]);
  assert(r.has(ex("pay"), RDF_TYPE, ex("Ok")));
  r.extend([t("m", "p", "m")]);
  assertFalse(r.has(ex("pay"), RDF_TYPE, ex("Ok")));
});

test("negated sameAs keeps variables apart", () => {
  const r = new Reasoner({
    rules: [
      {
        name: "double",
        body: [
          [x!, ex("at"), a!],
          [y!, ex("at"), a!],
          { not: [x!, SAME_AS, y!] },
        ],
        inconsistent: [x!, y!],
      },
    ],
  });
  r.add([t("p1", "at", "s"), t("p1", "at", "s2")]);
  assertEquals(r.inconsistencies(), []);
  r.extend([t("p2", "at", "s")]);
  assertEquals(r.inconsistencies().length, 2);
});

test("an inconsistency rule with negation reports and withdraws", () => {
  const r = new Reasoner({
    rules: [
      {
        name: "unapproved-action",
        body: [
          [a!, RDF_TYPE, ex("Action")],
          { not: [_ap!, ex("approves"), a!] },
        ],
        inconsistent: [a!],
      },
    ],
  });
  r.add([isA("pay", "Action")]);
  assertEquals(
    r.inconsistencies().map((i) => [i.rule, i.terms[0]!.value]),
    [["unapproved-action", EX + "pay"]],
  );
  r.extend([t("ann", "approves", "pay")]);
  assertEquals(r.inconsistencies(), []);
});

test("an approval in any graph counts, in both graph modes", () => {
  for (const graphs of ["per-graph", "union"] as const) {
    const r = new Reasoner({ rules: [block], graphs });
    r.add([df.quad(ex("pay"), RDF_TYPE, ex("Action"), ex("g1"))]);
    assert(blocked(r, "pay"), graphs);
    const approval = t("ann", "approves", "pay", "g2");
    const change = r.update([], [approval]);
    assertFalse(blocked(r, "pay"), graphs);
    assert(
      change.removed.some((q) => q.object.value === EX + "Blocked"),
      graphs,
    );
    r.retract([approval]);
    assert(blocked(r, "pay"), graphs);
  }
});

test("a graph does not report what another graph's approval prevents", () => {
  const r = new Reasoner({
    rules: [
      block,
      {
        name: "flag",
        body: [
          [a!, RDF_TYPE, ex("Action")],
          { not: [_ap!, ex("approves"), a!] },
        ],
        inconsistent: [a!],
      },
    ],
  });
  r.add([
    df.quad(ex("pay"), RDF_TYPE, ex("Action"), ex("g1")),
    t("ann", "approves", "pay", "g2"),
    df.quad(ex("wire"), RDF_TYPE, ex("Action"), ex("g1")),
  ]);
  assertEquals(
    r.inconsistencies().map((i) => [i.terms[0]!.value, i.graph.value]),
    [[EX + "wire", EX + "g1"]],
  );
  assert(r.has(ex("wire"), RDF_TYPE, ex("Blocked"), ex("g1")));
  assertFalse(r.has(ex("wire"), RDF_TYPE, ex("Blocked"), DERIVED_GRAPH));
});

test("addRule with negation applies to what is already there", () => {
  const r = new Reasoner();
  r.add([isA("pay", "Action")]);
  r.run();
  r.addRule(block);
  assert(blocked(r, "pay"));
});
