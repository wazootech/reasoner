// Cases mutation testing showed no other test notices.
import { assert, assertFalse, assertThrows } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import { type CustomRule, Reasoner, variables, type Variable } from "@/mod.ts";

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
const { a, x, y, z, _s, _o } = variables() as Record<string, Variable>;

const block = (...not: CustomRule["body"]): CustomRule => ({
  name: "block",
  body: [[a!, RDF_TYPE, ex("Action")], ...not],
  head: [[a!, RDF_TYPE, ex("Blocked")]],
});
const blocked = (r: Reasoner, name: string, graph?: string) =>
  r.has(
    ex(name),
    RDF_TYPE,
    ex("Blocked"),
    graph === undefined ? undefined : ex(graph),
  );

test("two wildcards in one pattern may match different terms", () => {
  const r = new Reasoner({
    rules: [block({ not: [_s!, ex("approves"), _o!] })],
  });
  r.add([isA("pay", "Action")]);
  assert(blocked(r, "pay"));
  r.extend([t("ann", "approves", "anything")]);
  assertFalse(blocked(r, "pay"));
});

test("any one of two negated patterns lifts the block", () => {
  const rule = block(
    { not: [_s!, ex("approves"), a!] },
    { not: [_o!, ex("waives"), a!] },
  );
  for (const predicate of ["approves", "waives"]) {
    const r = new Reasoner({ rules: [rule] });
    r.add([isA("pay", "Action")]);
    assert(blocked(r, "pay"));
    r.extend([t("ann", predicate, "pay")]);
    assertFalse(blocked(r, "pay"), predicate);
  }
});

test("one graph's blocks are judged with wildcards and sameAs", () => {
  const r = new Reasoner({
    rules: [
      block({ not: [_s!, ex("freeze"), _o!] }),
      {
        name: "two-people",
        body: [
          [x!, ex("signed"), a!],
          [y!, ex("signed"), a!],
          { not: [x!, SAME_AS, y!] },
        ],
        head: [[a!, RDF_TYPE, ex("Twice")]],
      },
    ],
  });
  r.add([
    isA("pay", "Action", "g1"),
    t("ann", "signed", "pay", "g1"),
    t("bob", "signed", "pay", "g1"),
    t("m", "other", "n", "g2"),
  ]);
  assert(blocked(r, "pay", "g1"));
  assert(r.has(ex("pay"), RDF_TYPE, ex("Twice"), ex("g1")));
  r.extend([df.quad(ex("ann"), SAME_AS, ex("bob"), ex("g2"))]);
  assertFalse(r.has(ex("pay"), RDF_TYPE, ex("Twice")));
  r.extend([t("ops", "freeze", "all", "g2")]);
  assertFalse(blocked(r, "pay"));
});

test("a rule depending on itself through one of many patterns is refused", () => {
  const refused = (body: CustomRule["body"], head: CustomRule["head"]) =>
    assertThrows(
      () => new Reasoner({ rules: [{ name: "r", body, head: head! }] }),
      Error,
      "stratified",
    );
  const [p, q, s, u] = ["p", "q", "s", "u"].map(ex);
  refused(
    [[x!, p!, y!], { not: [x!, s!, y!] }, { not: [x!, q!, y!] }],
    [[x!, q!, y!]],
  );
  refused(
    [[x!, p!, y!], { not: [x!, q!, y!] }],
    [
      [x!, u!, y!],
      [x!, q!, y!],
    ],
  );
  // The cycle runs through the second premise of the other rule.
  assertThrows(
    () =>
      new Reasoner({
        rules: [
          {
            name: "first",
            body: [[x!, p!, y!], { not: [x!, q!, y!] }],
            head: [[x!, u!, y!]],
          },
          {
            name: "second",
            body: [
              [x!, s!, y!],
              [y!, u!, z!],
            ],
            head: [[y!, q!, z!]],
          },
        ],
      }),
    Error,
    "stratified",
  );
});

test("everything is the same as something, so this never fires", () => {
  const r = new Reasoner({
    rules: [block({ not: [a!, SAME_AS, _o!] })],
  });
  r.add([isA("pay", "Action")]);
  assertFalse(blocked(r, "pay"));
});
