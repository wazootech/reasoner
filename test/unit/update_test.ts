import { test } from "node:test";
import type { Quad } from "@rdfjs/types";
import { parseTurtleQuads } from "@wazootech/sparql-engine/parser";
import { Reasoner } from "@/mod.ts";
import { TripleKeys } from "@/closure-view.ts";
import { namesAxiom } from "@/graph-keys.ts";
import { assertEquals } from "../asserts.ts";

const PREFIXES = `@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <https://reasoner.example/> .
`;
const quads = (trig: string): Quad[] => parseTurtleQuads(PREFIXES + trig);
const show = (list: readonly Quad[]) =>
  list
    .filter((q) => q.subject.value.endsWith("/x"))
    .map(
      (q) =>
        `${q.object.value.slice(-1)} @${q.graph.value.split(/[/#]/).at(-1)}`,
    )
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
  assertEquals(show(removed), ["B @g1"]);
  assertEquals(show(added), ["B @DerivedGraph"]);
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
  assertEquals(show(removed), ["B @DerivedGraph"]);
  assertEquals(show(added), ["B @g1"]);
});

const AXIOM = `<http://www.w3.org/2002/07/owl#Thing>
  <http://www.w3.org/2002/07/owl#equivalentClass>
  <http://www.w3.org/2002/07/owl#Thing> .`;
const inG0 = (list: readonly Quad[]) =>
  list.filter(
    (q) =>
      q.graph.value.endsWith("/g0") &&
      q.predicate.value.endsWith("#equivalentClass") &&
      q.subject.value.endsWith("#Thing"),
  ).length;

test("update lists an axiomatic triple's quad in the only graph", () => {
  const reasoner = new Reasoner();
  reasoner.run();
  const axiom = quads(`ex:g0 { ${AXIOM} }`);
  assertEquals(inG0(reasoner.update([], axiom).added), 1);
  assertEquals(inG0(reasoner.update(axiom, []).removed), 1);
  assertEquals(inG0(reasoner.extend(axiom)), 1);
  assertEquals(inG0(reasoner.retract(axiom)), 1);
});

test("update lists an axiomatic triple's quad beside another quad", () => {
  const reasoner = new Reasoner();
  reasoner.add(quads(`ex:g0 { ${AXIOM} ex:x a ex:A . }`));
  reasoner.run();
  const { removed } = reasoner.update(quads(`ex:g0 { ${AXIOM} }`), []);
  assertEquals(inG0(removed), 1);
});

test("namesAxiom is true only for an axiomatic triple in a named graph", () => {
  const keys = new TripleKeys();
  const [axiom] = quads(`ex:g0 { ${AXIOM} }`);
  const [other] = quads(`ex:g0 { ex:x a ex:A . }`);
  const axioms = new Set([
    keys.of(axiom!.subject, axiom!.predicate, axiom!.object),
  ]);
  const { graph: _, ...bare } = axiom!;
  assertEquals(namesAxiom([axiom!], axioms, keys), true);
  assertEquals(namesAxiom([other!], axioms, keys), false);
  assertEquals(namesAxiom([bare], axioms, keys), false);
  assertEquals(namesAxiom(quads(AXIOM), axioms, keys), false);
});
