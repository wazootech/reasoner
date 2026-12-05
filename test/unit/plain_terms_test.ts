import { assert, assertEquals } from "../asserts.ts";
import { test } from "node:test";
import type { Quad, Term } from "@rdfjs/types";
import { Reasoner, variables } from "@/mod.ts";

// Terms built by hand, without the `equals` method RDF/JS terms carry. The
// reasoner compares terms by their parts, so these work everywhere.
const EX = "https://plain.example/";
const SAME_AS = "http://www.w3.org/2002/07/owl#sameAs";
const RDF_TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const named = (value: string) => ({ termType: "NamedNode", value }) as Term;
const ex = (name: string) => named(EX + name);
const graph = { termType: "DefaultGraph", value: "" } as Term;
const quad = (s: Term, p: Term, o: Term) =>
  ({ termType: "Quad", subject: s, predicate: p, object: o, graph }) as Quad;

const keys = (quads: Iterable<Quad>) =>
  [...quads]
    .map((q) => `${q.subject.value} ${q.predicate.value} ${q.object.value}`)
    .sort();

test("closure lists facts derived from terms without equals", () => {
  const { x, y, z } = variables();
  const r = new Reasoner({
    rules: [
      {
        name: "grandparent",
        body: [
          [x!, ex("parent"), y!],
          [y!, ex("parent"), z!],
        ],
        head: [[x!, ex("grandparent"), z!]],
      },
    ],
  });
  r.add([
    quad(ex("a"), ex("parent"), ex("b")),
    quad(ex("b"), ex("parent"), ex("c")),
    quad(ex("a"), named(SAME_AS), ex("a2")),
  ]);
  r.run();
  for (const view of ["complete", "application"] as const) {
    const listed = keys(r.closure(view));
    assert(listed.includes(`${EX}a ${EX}grandparent ${EX}c`), view);
  }
  const application = keys(r.closure("application"));
  assertEquals(application.includes(`${EX}a ${SAME_AS} ${EX}a`), false);
  assert(keys(r.closure("complete")).includes(`${EX}a ${SAME_AS} ${EX}a`));
});

test("application view drops rdf:type to a blank class without equals", () => {
  const r = new Reasoner();
  const blank = { termType: "BlankNode", value: "restriction" } as Term;
  r.add([quad(ex("a"), named(RDF_TYPE), blank)]);
  r.run();
  assert(
    keys(r.closure("complete")).includes(`${EX}a ${RDF_TYPE} restriction`),
  );
  assertEquals(
    keys(r.closure("application")).includes(`${EX}a ${RDF_TYPE} restriction`),
    false,
  );
});
