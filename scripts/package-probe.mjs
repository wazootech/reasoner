// Reasons over a small graph with the installed package: a subclass, a custom
// rule, an inconsistency, then an addition and a retraction. It fails if a
// result is wrong, and prints what it saw as one line of JSON. check-package.ts
// runs this same file on Node.js, Bun and Deno and compares the lines, so it
// uses only syntax and globals that all three have.
//
// Usage: <runtime> package-probe.mjs <package specifier>
import { deepStrictEqual, ok } from "node:assert/strict";
import process from "node:process";

const api = await import(process.argv[2]);
const { Reasoner, variables } = api;

// Plain RDF/JS objects, as another library would make them.
const iri = (value) => ({
  termType: "NamedNode",
  value,
  equals: (other) => other?.termType === "NamedNode" && other.value === value,
});
const defaultGraph = {
  termType: "DefaultGraph",
  value: "",
  equals: (other) => other?.termType === "DefaultGraph",
};
const quad = (subject, predicate, object) => ({
  termType: "Quad",
  value: "",
  subject,
  predicate,
  object,
  graph: defaultGraph,
});
const ex = (name) => iri(`https://example.org/${name}`);
const type = iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#type");
const subClassOf = iri("http://www.w3.org/2000/01/rdf-schema#subClassOf");
const disjointWith = iri("http://www.w3.org/2002/07/owl#disjointWith");

/** lines lists the example.org triples, sorted, without their namespace. */
const short = (term) => term.value.replace(/^.*[/#]/, "");
const lines = (quads) =>
  [...quads]
    .filter((q) => q.subject.value.startsWith("https://example.org/"))
    .map((q) => [q.subject, q.predicate, q.object].map(short).join(" "))
    .sort();

const { x, y, z } = variables();
const parent = ex("parent");
const reasoner = new Reasoner({
  rules: [
    {
      name: "grandparent",
      body: [
        [x, parent, y],
        [y, parent, z],
      ],
      head: [[x, ex("grandparent"), z]],
    },
  ],
});
reasoner.add([
  quad(ex("Cat"), subClassOf, ex("Animal")),
  quad(ex("Animal"), disjointWith, ex("Plant")),
  quad(ex("tom"), type, ex("Cat")),
  quad(ex("tom"), parent, ex("ann")),
]);
reasoner.run();
const closure = lines(reasoner.closure("application"));
deepStrictEqual(
  closure.filter((line) => line.startsWith("tom ")),
  ["tom parent ann", "tom type Animal", "tom type Cat", "tom type Thing"],
);

const added = lines(
  reasoner.extend([quad(ex("ann"), parent, ex("bob"))], "application"),
);
deepStrictEqual(
  added.filter((line) => line.startsWith("tom ")),
  ["tom grandparent bob"],
);
const plant = quad(ex("tom"), type, ex("Plant"));
reasoner.extend([plant], "application");
const broken = reasoner.inconsistencies().map(({ rule }) => rule);
ok(broken.includes("cax-dw"), "an animal that is a plant breaks cax-dw");
const removed = lines(reasoner.retract([plant], "application"));
deepStrictEqual(removed, ["tom type Plant"]);
deepStrictEqual(reasoner.inconsistencies().length, 0);

console.log(
  JSON.stringify({ exports: Object.keys(api).sort(), closure, added, removed }),
);
