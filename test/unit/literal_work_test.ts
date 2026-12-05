import { test } from "node:test";
import { parseTurtleQuads } from "@wazootech/sparql-engine/parser";
import { dataFactory } from "@wazootech/sparql-engine/term";
import { Reasoner } from "@/mod.ts";
import { assert } from "../asserts.ts";

const PREFIXES = `@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix ex: <https://reasoner.example/> .
`;
/** LIMITS are usual limits. */
const LIMITS = {
  maxDerivedFacts: 30_000,
  maxDerivedSize: 8_000_000,
  maxWork: 4_000_000,
};
const ex = (name: string) =>
  dataFactory.namedNode(`https://reasoner.example/${name}`);
const lit = (value: string, datatype: string) =>
  dataFactory.literal(value, dataFactory.namedNode(datatype));

test("each literal of a class is read once to compare the class's values", () => {
  const others = Array.from(
    { length: 600 },
    (_, index) => `ex:x owl:sameAs "u${index}"^^xsd:anyURI .`,
  );
  const long = `ex:x owl:sameAs "${"7".repeat(200_000)}"^^xsd:integer .`;
  const reasoner = new Reasoner();
  reasoner.add(parseTurtleQuads(PREFIXES + [long, ...others].join("\n")));
  const started = performance.now();
  reasoner.run();
  const seconds = (performance.now() - started) / 1000;
  assert(seconds < 3, `took ${seconds.toFixed(1)} s`);
});

test("long literals the rules don't parse fit the usual limits", () => {
  for (const [datatype, length] of [
    ["http://www.opengis.net/ont/geosparql#wktLiteral", 300_000],
    ["http://www.w3.org/2001/XMLSchema#base64Binary", 400_000],
  ] as const) {
    const reasoner = new Reasoner({ limits: LIMITS });
    const literal = lit("A".repeat(length), datatype);
    reasoner.add([dataFactory.quad(ex("a"), ex("p"), literal)]);
    reasoner.run();
    assert(reasoner.has(ex("a"), ex("p"), literal));
  }
});

test("a literal typed rdfs:Literal is reasoned over", () => {
  const reasoner = new Reasoner({ limits: LIMITS });
  const literal = lit("x", "http://www.w3.org/2000/01/rdf-schema#Literal");
  reasoner.add([dataFactory.quad(ex("a"), ex("p"), literal)]);
  reasoner.run();
  assert(reasoner.has(ex("a"), ex("p"), literal));
});
