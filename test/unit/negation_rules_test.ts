// Which rules with negation are refused, and when.
import { assert, assertEquals, assertThrows } from "../asserts.ts";
import { test } from "node:test";
import { dataFactory as df } from "@wazootech/sparql-engine/term";
import type { Term } from "@rdfjs/types";
import {
  atom,
  type CustomRule,
  Engine,
  Reasoner,
  ReasonerStratificationError,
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
const t = (s: string, p: string, o: string) => df.quad(ex(s), ex(p), ex(o));
const isA = (s: string, o: string) => df.quad(ex(s), RDF_TYPE, ex(o));
const { a, x, y, _ap, _x } = variables() as Record<string, Variable>;

const block: CustomRule = {
  name: "unapproved",
  body: [[a!, RDF_TYPE, ex("Action")], { not: [_ap!, ex("approves"), a!] }],
  head: [[a!, RDF_TYPE, ex("Blocked")]],
};
const blocked = (r: Reasoner, name: string) =>
  r.has(ex(name), RDF_TYPE, ex("Blocked"));

const rule = (
  name: string,
  body: CustomRule["body"],
  head: CustomRule["head"],
): CustomRule => ({ name, body, head: head! });

test("unsafe negation is rejected", () => {
  const reject = (body: CustomRule["body"], message: string) =>
    assertThrows(
      () => new Reasoner({ rules: [rule("r", body, [[x!, ex("q"), x!]])] }),
      Error,
      message,
    );
  reject([{ not: [x!, ex("p"), x!] }], "at least one pattern that is not");
  reject(
    [[x!, ex("p"), x!], { not: [x!, ex("p"), y!] }],
    "unbound variable ?y in negated body pattern 2 (name it ?_y",
  );
  reject(
    [
      [x!, ex("p"), x!],
      { not: [_x!, ex("p"), x!] },
      { not: [_x!, ex("r"), x!] },
    ],
    "?_x is shared by two negated patterns",
  );
  assertThrows(
    () =>
      new Reasoner({
        rules: [
          rule(
            "r",
            [[x!, ex("p"), x!], { not: [x!, ex("q"), x!] }],
            [[x!, ex("p"), _x!]],
          ),
        ],
      }),
    Error,
    "unbound head variable ?_x",
  );
});

test("a negated sameAs that never holds is rejected", () => {
  const isAction = [x!, RDF_TYPE, ex("Action")] as const;
  const head = [[x!, RDF_TYPE, ex("Blocked")]] as const;
  for (const not of [
    [x!, SAME_AS, _x!],
    [_x!, SAME_AS, x!],
    [x!, SAME_AS, x!],
    [ex("a"), SAME_AS, ex("a")],
  ] as const) {
    assertThrows(
      () => new Reasoner({ rules: [rule("dead", [isAction, { not }], head)] }),
      Error,
      "never holds",
    );
  }
  const other = { not: [x!, SAME_AS, ex("a")] } as const;
  const reasoner = new Reasoner({
    rules: [rule("others", [isAction, other], head)],
  });
  reasoner.add([isA("a", "Action"), isA("b", "Action")]);
  assertEquals([blocked(reasoner, "a"), blocked(reasoner, "b")], [false, true]);
});

test("unstratifiable rules are rejected and leave the reasoner usable", () => {
  const self = rule(
    "self",
    [[x!, ex("p"), y!], { not: [x!, ex("q"), y!] }],
    [[x!, ex("q"), y!]],
  );
  assertThrows(() => new Reasoner({ rules: [self] }), Error, "stratified");
  const first = rule(
    "first",
    [[x!, ex("p"), y!], { not: [x!, ex("r"), y!] }],
    [[x!, ex("q"), y!]],
  );
  const second = rule("second", [[x!, ex("q"), y!]], [[x!, ex("r"), y!]]);
  const r = new Reasoner({ rules: [first] });
  assertThrows(() => r.addRule(second), Error, 'through "second"');
  assertEquals(r.rules.length, 1);
  r.add([t("m", "p", "n")]);
  assert(r.has(ex("m"), ex("q"), ex("n")));
});

test("a negation rule may not derive sameAs", () => {
  const merge = rule(
    "merge",
    [[x!, ex("p"), y!], { not: [x!, ex("q"), y!] }],
    [[x!, SAME_AS, y!]],
  );
  assertThrows(() => new Reasoner({ rules: [merge] }), Error, "stratified");
});

test("data that closes a negation cycle throws, and keeps throwing", () => {
  const r = new Reasoner({ rules: [block] });
  r.add([
    df.quad(RDF_TYPE, SUB_PROPERTY, ex("noop")),
    df.quad(ex("Blocked"), ex("noop"), ex("noop")),
    isA("pay", "Action"),
  ]);
  assert(blocked(r, "pay"));
  const cyclic = new Reasoner({
    rules: [
      rule(
        "cycle",
        [[x!, ex("p"), y!], { not: [x!, ex("approved"), y!] }],
        [[x!, ex("flag"), y!]],
      ),
    ],
  });
  cyclic.add([
    df.quad(ex("flag"), SUB_PROPERTY, ex("approved")),
    t("m", "p", "n"),
  ]);
  assertThrows(() => cyclic.run(), ReasonerStratificationError, '"cycle"');
  assertThrows(
    () => cyclic.has(ex("m"), ex("flag"), ex("n")),
    ReasonerStratificationError,
  );
});

test("the answer does not depend on the order facts are given", () => {
  const rules = [
    rule(
      "left",
      [[x!, ex("p"), y!], { not: [x!, ex("m1"), y!] }],
      [[x!, ex("h1"), y!]],
    ),
    rule(
      "right",
      [[x!, ex("p"), y!], { not: [x!, ex("m2"), y!] }],
      [[x!, ex("h2"), y!]],
    ),
  ];
  // OWL makes each head the other's negated pattern, which has no one answer.
  const data = [
    df.quad(ex("h1"), SUB_PROPERTY, ex("m2")),
    df.quad(ex("h2"), SUB_PROPERTY, ex("m1")),
    t("m", "p", "n"),
  ];
  for (const order of [data, data.slice().reverse()]) {
    const r = new Reasoner({ rules });
    r.add(order);
    assertThrows(() => r.run(), ReasonerStratificationError);
  }
});

test("an engine with negation takes no facts after its run", () => {
  const engine = new Engine(
    [
      {
        name: "lonely",
        body: [atom("t", x!, ex("is"), ex("in"))],
        negated: [atom("t", x!, ex("has"), _x!)],
        head: [atom("t", x!, ex("is"), ex("alone"))],
      },
    ],
    { equalityRelation: "t", sameAs: SAME_AS, relations: { t: 3 } },
  );
  const ids = (...terms: Term[]) => terms.map((term) => engine.terms.id(term));
  engine.add("t", ids(ex("a"), ex("is"), ex("in")));
  engine.run();
  assert(engine.relation("t").has(ids(ex("a"), ex("is"), ex("alone"))));
  assertThrows(
    () => engine.add("t", ids(ex("a"), ex("has"), ex("b"))),
    Error,
    "need a new engine",
  );
});
