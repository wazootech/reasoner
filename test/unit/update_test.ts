import { test } from "node:test";
import type { Quad } from "@rdfjs/types";
import { parseTurtleQuads } from "@wazootech/sparql-engine/parser";
import { Reasoner } from "@/mod.ts";
import { assertEquals } from "../asserts.ts";

const PREFIXES = `@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <https://reasoner.example/> .
`;
const quads = (trig: string): Quad[] => parseTurtleQuads(PREFIXES + trig);
const show = (list: readonly Quad[]) =>
  list
    .filter((q) => q.subject.value.endsWith("/x"))
    .map((q) => `${q.object.value.slice(-1)} @${q.graph.value.slice(-7)}`)
    .sort();

test("update lists a quad that moves to the derived graph", () => {
  const reasoner = new Reasoner();
  reasoner.add(
    quads(`ex:g1 { ex:A rdfs:subClassOf ex:B . ex:x a ex:A . }
      ex:g2 { ex:A rdfs:subClassOf ex:B . }`),
  );
  reasoner.run();
  const { removed, added } = reasoner.update(
    quads(`ex:g1 { ex:A rdfs:subClassOf ex:B . }`),
    [],
    "application",
  );
  assertEquals(show(removed), ["B @mple/g1"]);
  assertEquals(show(added), ["B @derived"]);
});

test("update lists a quad that moves out of the derived graph", () => {
  const reasoner = new Reasoner();
  reasoner.add(
    quads(`ex:g1 { ex:x a ex:A . } ex:g2 { ex:A rdfs:subClassOf ex:B . }`),
  );
  reasoner.run();
  const { removed, added } = reasoner.update(
    [],
    quads(`ex:g1 { ex:A rdfs:subClassOf ex:B . }`),
    "application",
  );
  assertEquals(show(removed), ["B @derived"]);
  assertEquals(show(added), ["B @mple/g1"]);
});
