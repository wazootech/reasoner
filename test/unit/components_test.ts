import { test } from "node:test";
import type { Quad } from "@rdfjs/types";
import { parseTurtleQuads } from "@wazootech/sparql-engine/parser";
import { Reasoner } from "@/mod.ts";
import { assertEquals } from "../asserts.ts";

const PREFIXES = `@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix ex: <https://reasoner.example/> .
`;
const quads = (trig: string): Quad[] => parseTurtleQuads(PREFIXES + trig);

test("a second retract after a schema retract keeps the components whole", () => {
  for (const graphs of ["union", "per-graph"] as const) {
    const reasoner = new Reasoner({ graphs });
    const [first, second, third] = quads(`ex:i3 ex:p3 "hi" .
      ex:g1 { ex:i3 ex:p0 "true" . ex:p0 rdfs:domain ex:C0 . }`);
    reasoner.add([first!, second!, third!]);
    reasoner.run();
    reasoner.retract([first!, third!]);
    reasoner.retract([second!]);
    assertEquals([...reasoner.closure()].filter(isAbout("i3")).length, 0);
  }
});

const isAbout = (name: string) => (q: Quad) =>
  q.subject.value.endsWith(`/${name}`);
