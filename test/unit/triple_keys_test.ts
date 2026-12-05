import { test } from "node:test";
import { dataFactory } from "@wazootech/sparql-engine/term";
import { Reasoner } from "@/mod.ts";
import { assert } from "../asserts.ts";

/** Two literals whose text a weak hash can't tell apart. */
const X =
  "畖儢一秹丷一噸伯麔俒璾椋冁䆗摂匍剆侶膠伬一烽僦一喠伿꺃伸侵젯蝞倉듌蛗兵膼炘仗浘偙侻蠷乢櫓递倴쎵欔内麄丐搀妉傀䩮裧亙鸺菝傋一氄內䀾糽丒一偄偛一蛍凗풒賱俘쀩毨乞一奷伌";
const Y =
  "畖儢一汑乙廦噸伯麔俒璾椋冁䆗燦偻一讛估蔀膠伬一栻兪益餏仳一佧仅一霌侷一蛗兵膼炘仗浘偙侻鵠丆一迓伀倀欔内撎兴㛮光俎一裧亙鸺菝傋一氄內䀾糽丒一偄偛一澁俩一賱俘쀩毨乞一橔乸一";

const { namedNode, literal, quad } = dataFactory;
const ex = (name: string) => namedNode(`http://e.example/${name}`);
const SUB = namedNode("http://www.w3.org/2000/01/rdf-schema#subPropertyOf");

for (const graphs of ["per-graph", "union"] as const) {
  test(`${graphs}: taking one triple back keeps a similar one`, () => {
    const a = literal(`note ${X}`);
    const b = literal(`note ${Y}`);
    const reasoner = new Reasoner({ graphs });
    reasoner.add([
      quad(ex("p"), SUB, ex("q")),
      quad(ex("s"), ex("p"), a),
      quad(ex("s"), ex("p"), b),
    ]);
    reasoner.run();
    const removed = reasoner.retract([quad(ex("s"), ex("p"), b)]);
    assert(!removed.some((q) => q.object.equals(a) || q.subject.equals(a)));
    assert(reasoner.has(ex("s"), ex("p"), a));
    assert(reasoner.has(ex("s"), ex("q"), a));
    assert(!reasoner.has(ex("s"), ex("q"), b));
  });
}
