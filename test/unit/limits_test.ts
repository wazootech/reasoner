import { test } from "node:test";
import type { Quad } from "@rdfjs/types";
import { parseTurtleQuads } from "@wazootech/sparql-engine/parser";
import { dataFactory } from "@wazootech/sparql-engine/term";
import {
  atom,
  Engine,
  Reasoner,
  ReasonerLimitError,
  type ReasonerLimits,
  type Rule,
  variables,
} from "@/mod.ts";
import { assert, assertEquals, assertThrows } from "../asserts.ts";

const PREFIXES = `@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix ex: <https://reasoner.example/> .
`;
const ex = (name: string) =>
  dataFactory.namedNode(`https://reasoner.example/${name}`);
const quads = (trig: string): Quad[] => parseTurtleQuads(PREFIXES + trig);
const times = (count: number, line: (index: number) => string) =>
  Array.from({ length: count }, (_, index) => line(index)).join("\n");

/** chain derives about length² / 2 facts. */
const chain = (length: number) =>
  quads(
    "ex:next a owl:TransitiveProperty ." +
      times(length, (i) => `ex:c${i} ex:next ex:c${i + 1} .`),
  );

/** limitOf returns which limit `run` reached. */
function limitOf(run: () => unknown): string {
  try {
    run();
  } catch (error) {
    if (error instanceof ReasonerLimitError) return error.limit;
    throw error;
  }
  return "none";
}

function extendWith(limits: ReasonerLimits, added: Quad[]): Reasoner {
  const reasoner = new Reasoner({ limits });
  reasoner.extend(added);
  return reasoner;
}

test("run, extend and retract stop at maxDerivedFacts", () => {
  const limits = { maxDerivedFacts: 400 };
  const added = new Reasoner({ limits });
  added.add(chain(40));
  assertEquals(
    limitOf(() => added.run()),
    "maxDerivedFacts",
  );
  assertEquals(
    limitOf(() => extendWith(limits, chain(40))),
    "maxDerivedFacts",
  );

  // Both halves fit, and so does what the retraction lists.
  const small = extendWith(limits, chain(20));
  const [, first] = chain(20);
  assertEquals(small.retract([first!]).length, 20);
  assertEquals(
    small.size,
    extendWith(
      {},
      chain(20).filter((_, i) => i !== 1),
    ).size,
  );
});

test("maxWork stops joins that derive nothing", () => {
  // Every pair of subjects is compared, and none share both key values.
  const keyed = quads(
    "ex:C owl:hasKey ( ex:k ex:j ) ." +
      times(
        60,
        (i) =>
          `ex:x${i} a ex:C ; ex:j ex:v . ex:x${i} ex:k ex:w${i} . ex:y${i} ex:k ex:w${i} .`,
      ),
  );
  assertEquals(
    limitOf(() => extendWith({ maxWork: 10_000 }, keyed)),
    "maxWork",
  );
  assertEquals(
    limitOf(() => extendWith({ maxWork: 1_000_000 }, keyed)),
    "none",
  );
});

test("maxWork is for every call together", () => {
  const reasoner = new Reasoner({ limits: { maxWork: 20_000 } });
  let calls = 0;
  const limit = limitOf(() => {
    for (; calls < 100; calls++) {
      reasoner.extend(quads(`ex:a${calls} ex:p ex:b${calls} .`));
    }
  });
  assertEquals(limit, "maxWork");
  assert(reasoner.statistics.work > 20_000);
  assert(calls > 5, `${calls} calls`);
});

test("a class of equal terms counts every quad it lists", () => {
  // One stored fact, and 40 times 40 quads.
  const equal = quads(
    times(39, (i) => `ex:a${i} owl:sameAs ex:a${i + 1} .`) +
      "ex:a0 ex:p ex:a0 .",
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedFacts: 1000 }, equal)),
    "maxDerivedFacts",
  );

  const reasoner = new Reasoner({ limits: { maxDerivedFacts: 1000 } });
  reasoner.add(equal);
  reasoner.run();
  let listed = 0;
  assertEquals(
    limitOf(() => {
      for (const _ of reasoner.closure()) listed++;
    }),
    "maxDerivedFacts",
  );
  assertEquals(listed, 1000 + equal.length);
});

test("facts of the caller's own don't count as derived", () => {
  const plain = quads(times(500, (i) => `ex:s${i} ex:p ex:o${i} .`));
  const reasoner = extendWith(
    { maxDerivedFacts: 200, maxDerivedSize: 20_000 },
    plain,
  );
  assertEquals([...reasoner.closure("application")].length > 500, true);
  assertEquals(reasoner.retract(plain).length, 500);
});

test("maxDerivedSize counts repeated text and terms the rules make up", () => {
  const text = "x".repeat(5000);
  const copied = quads(
    times(20, (i) => `ex:p rdfs:subPropertyOf ex:p${i} .`) +
      `ex:s ex:p "${text}" .`,
  );
  const limits = { maxDerivedSize: 60_000 };
  assertEquals(
    limitOf(() => extendWith(limits, copied)),
    "maxDerivedSize",
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedSize: 150_000 }, copied)),
    "none",
  );
  // The name of the complement class has the whole text in it, escaped.
  const long = quads(
    `<https://reasoner.example/${"é".repeat(12_000)}> owl:disjointWith ex:B .`,
  );
  assertEquals(
    limitOf(() => extendWith(limits, long)),
    "maxDerivedSize",
  );
});

test("a vocabulary that never stops deriving is stopped", () => {
  const endless = quads(
    "owl:complementOf rdfs:subPropertyOf owl:disjointWith . ex:A owl:disjointWith ex:B .",
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedFacts: 5000 }, endless)),
    "maxDerivedFacts",
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedSize: 100_000 }, endless)),
    "maxDerivedSize",
  );
  assertEquals(
    limitOf(() => extendWith({ maxWork: 100_000 }, endless)),
    "maxWork",
  );
});

test("literals with a datatype cost work by their length", () => {
  for (const literal of [
    `1.${"0".repeat(200_000)}1`,
    `"2026-01-01T00:00:00.${"0".repeat(200_000)}1Z"^^xsd:dateTime`,
  ]) {
    const long = quads(`ex:s ex:p ${literal} .`);
    const started = performance.now();
    assertEquals(
      limitOf(() => extendWith({}, long)),
      "none",
    );
    assert(performance.now() - started < 10_000);
    assertEquals(
      limitOf(() => extendWith({ maxWork: 200_000 }, long)),
      "maxWork",
    );
  }
});

test("each graph's own closure counts", () => {
  const graphs = quads(
    times(
      4,
      (g) =>
        `ex:g${g} { ex:next a owl:TransitiveProperty .` +
        times(10, (i) => `ex:c${i} ex:next ex:c${i + 1} .`) +
        "}",
    ),
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedFacts: 180 }, graphs)),
    "maxDerivedFacts",
  );
  assertEquals(
    limitOf(() => extendWith({ maxDerivedFacts: 400 }, graphs)),
    "none",
  );
  const union = new Reasoner({
    graphs: "union",
    limits: { maxDerivedFacts: 180 },
  });
  assertEquals(
    limitOf(() => union.extend(graphs)),
    "none",
  );
});

test("every graph costs work, however small", () => {
  const graphs = quads(times(60, (g) => `ex:g${g} { ex:a ex:p ex:b${g} }`));
  const limits = { maxWork: 200_000 };
  assertEquals(
    limitOf(() => extendWith(limits, graphs.slice(0, 5))),
    "none",
  );
  assertEquals(
    limitOf(() => extendWith(limits, graphs)),
    "maxWork",
  );
});

test("the name of a graph counts each time a quad repeats it", () => {
  const named = (name: string) =>
    quads(
      `<https://reasoner.example/${name}> { ex:next a owl:TransitiveProperty .` +
        times(10, (i) => `ex:c${i} ex:next ex:c${i + 1} .`) +
        "} ex:g { ex:a ex:b ex:c . }",
    );
  const limits = { maxDerivedSize: 60_000 };
  assertEquals(
    limitOf(() => extendWith(limits, named("short"))),
    "none",
  );
  assertEquals(
    limitOf(() => extendWith(limits, named("x".repeat(5000)))),
    "maxDerivedSize",
  );
});

test("a reasoner that reached a limit can't be used", () => {
  const reasoner = new Reasoner({ limits: { maxDerivedFacts: 400 } });
  reasoner.add(chain(40));
  let error: unknown;
  try {
    reasoner.run();
  } catch (caught) {
    error = caught;
  }
  assert(error instanceof ReasonerLimitError);
  assertEquals(error.name, "ReasonerLimitError");
  assertEquals(error.limit, "maxDerivedFacts");
  assertEquals(error.maximum, 400);
  assert(reasoner.statistics.work > 400);
  const { x } = variables();
  const later: (() => unknown)[] = [
    () => reasoner.add([]),
    () => reasoner.run(),
    () => reasoner.extend([]),
    () => reasoner.retract([]),
    () => reasoner.closure().next(),
    () => reasoner.has(ex("c0"), ex("next"), ex("c1")),
    () => reasoner.inconsistencies(),
    () => reasoner.size,
    () =>
      reasoner.addRule({ name: "r", body: [[x!, x!, x!]], inconsistent: [x!] }),
  ];
  for (const call of later) {
    assertThrows(call, ReasonerLimitError, "maxDerivedFacts");
  }
});

test("an engine has the same limits", () => {
  const { x, y, z } = variables();
  const rule: Rule = {
    name: "closure",
    body: [atom("edge", x!, ex("p"), y!), atom("edge", y!, ex("p"), z!)],
    head: [atom("edge", x!, ex("p"), z!)],
  };
  const engine = new Engine([rule], {
    equalityRelation: "edge",
    sameAs: ex("same"),
    relations: { edge: 3 },
    limits: { maxDerivedFacts: 50 },
  });
  const id = (name: string) => engine.terms.id(ex(name));
  for (let i = 0; i < 60; i++) {
    engine.add("edge", [id(`n${i}`), id("p"), id(`n${i + 1}`)]);
  }
  assertThrows(() => engine.run(), ReasonerLimitError, "maxDerivedFacts");
  assertThrows(() => engine.run(), ReasonerLimitError);
  assertThrows(() => engine.add("edge", [0, 1, 2]), ReasonerLimitError);
});

test("limits that aren't reached change nothing", () => {
  const large = { maxDerivedFacts: 1e6, maxDerivedSize: 1e8, maxWork: 1e8 };
  const text = (reasoner: Reasoner) =>
    [...reasoner.closure()].map(({ subject, predicate, object }) =>
      [subject.value, predicate.value, object.value].join(" "),
    );
  assertEquals(
    text(extendWith(large, chain(15))),
    text(extendWith({}, chain(15))),
  );
});

test("a limit that isn't a number is refused", () => {
  for (const maxWork of [NaN, -1]) {
    assertThrows(() => new Reasoner({ limits: { maxWork } }), RangeError);
  }
});
