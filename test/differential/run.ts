// Usage: bun run test:differential [--seeds N] [--graph-stride K] [--verbose]
// Exits 1 when a failure class is not in expected-failures.json, or when a
// pinned repro in it no longer fails with its class (so the list cannot rot).
import { readFileSync } from "node:fs";
import process from "node:process";
import { classify, diff, fmt, MODES, runSeed } from "./differential.ts";
import { runNegationSeed } from "./negation.ts";
import { runNegationProofSeed, runProofSeed } from "./proofs.ts";
import type { Failure, Mode, T3 } from "./differential.ts";

const argv = process.argv.slice(2);
const at = argv.indexOf("--seeds");
const SEEDS = at >= 0 ? Number(argv[at + 1]) : 1000;
// The named-graph modes build a reasoner per graph and cost about ten times
// the others, so by default they run on every third seed; --graph-stride 1
// runs them on every seed.
const strideAt = argv.indexOf("--graph-stride");
const STRIDE = strideAt >= 0 ? Number(argv[strideAt + 1]) : 3;
const verbose = argv.includes("--verbose");
interface Expected {
  mode?: Mode;
  issue: string;
  rules: string[];
  note: string;
  base: T3[];
  delta: T3[];
}
const expected: Record<string, Expected> = JSON.parse(
  readFileSync(new URL("./expected-failures.json", import.meta.url), "utf8"),
);

const classes = new Map<string, { count: number; smallest: Failure }>();
for (let seed = 1; seed <= SEEDS; seed++) {
  for (const mode of MODES) {
    if (/^(union|graphs)-/.test(mode) && seed % STRIDE !== 0) continue;
    const f = runSeed(seed, mode);
    if (f === null) continue;
    const c = classes.get(f.cls);
    if (!c) classes.set(f.cls, { count: 1, smallest: f });
    else {
      c.count++;
      const size = (x: Failure) => x.base.length + x.delta.length;
      if (size(f) < size(c.smallest)) c.smallest = f;
    }
  }
}

console.log(`${SEEDS} seeds, ${classes.size} failure class(es)`);
let bad = false;
for (const [cls, { count, smallest }] of classes) {
  const known = cls in expected;
  console.log(`\n${known ? "KNOWN" : "NEW"} ${cls}: ${count} seed(s)`);
  if (known && !verbose) continue;
  console.log(
    `smallest repro, seed ${smallest.seed}\nbase:\n${fmt(smallest.base)}`,
  );
  console.log(`delta:\n${fmt(smallest.delta)}`);
  console.log(JSON.stringify(smallest.diff, null, 1));
  if (!known) bad = true;
}
// Each pinned repro must still fail with exactly its class, so a fix shows up
// as a stale entry even when the random seeds happen to miss it.
for (const [cls, e] of Object.entries(expected)) {
  const mode = e.mode ?? "extend";
  const d = diff(e.base, e.delta, mode);
  if (d === null || `${mode}: ${classify(d)}` !== cls) {
    console.log(`\nSTALE pinned repro (now ${d && classify(d)}): ${cls}`);
    bad = true;
  }
}
// Rules with negation have their own oracle, which takes a SPARQL query per
// rule and step, so they run on a fifth as many seeds.
let rejected = 0;
const negationSeeds = Math.ceil(SEEDS / 5);
for (let seed = 1; seed <= negationSeeds; seed++) {
  const failure = await runNegationSeed(seed);
  if (failure === "rejected") rejected++;
  else if (failure !== null) {
    console.log(`\nNEW negation failure\n${failure}`);
    bad = true;
    break;
  }
}
console.log(`${negationSeeds} negation seeds, ${rejected} rejected`);
// Every triple of a traced closure must have a proof the checker accepts.
let proofs = 0;
const proofSeeds = Math.ceil(SEEDS / 10);
for (let seed = 1; seed <= proofSeeds; seed++) {
  for (const run of [runProofSeed, runNegationProofSeed]) {
    const { checked, failure } = run(seed);
    proofs += checked;
    if (failure === undefined) continue;
    console.log(`\nNEW proof failure\n${failure}`);
    bad = true;
  }
}
console.log(`${proofSeeds} proof seeds, ${proofs} proofs checked`);
process.exit(bad ? 1 : 0);
