# @wazootech/reasoner

[![npm](https://img.shields.io/npm/v/%40wazootech%2Freasoner)](https://www.npmjs.com/package/@wazootech/reasoner)
[![npm downloads](https://img.shields.io/npm/dm/%40wazootech%2Freasoner)](https://www.npmjs.com/package/@wazootech/reasoner)

An OWL 2 RL reasoner over RDF/JS quad stores, built alongside
[`@wazootech/sparql-engine`](https://github.com/wazootech/sparql-engine).

**Status.** The OWL 2 RL ruleset, the semi-naive engine, `owl:sameAs` as a
union-find, incremental additions (`extend`) and retraction (`retract`) work,
and `bun run test:differential` finds no difference between `extend` or
`retract` and a fresh run on 5,000 random graphs. Worlds uses it for opt-in
inference on the Cloudflare backend: derived quads are stored in their own
column and skipped by search reindexing
([wazootech-archive/worlds-cloudflare#50](https://github.com/wazootech-archive/worlds-cloudflare/pull/50)
to [#53](https://github.com/wazootech-archive/worlds-cloudflare/pull/53),
[#56](https://github.com/wazootech-archive/worlds-cloudflare/pull/56)). The Wiki
switched from `rdfjs-inference-engine` to this package in
[wazootech/wiki#418](https://github.com/wazootech/wiki/pull/418). The plan is
[wazootech/reasoner#1](https://github.com/wazootech/reasoner/issues/1); the
evidence for it is in
[wazootech/wiki#414](https://github.com/wazootech/wiki/issues/414).

## Install

```sh
npm install @wazootech/reasoner     # Node.js 22 or newer
bun add @wazootech/reasoner         # Bun
deno add npm:@wazootech/reasoner    # Deno
```

Deno waits a day before it installs a new release. To get one sooner, add
`--minimum-dependency-age=0` to the command.

Versions up to 0.4.3 were published on JSR as `@wazoo/reasoner`. Only the name
and the registry changed: every export is the same. Don't use the two names in
one app, because they load two copies of `sparql-engine`.

## Usage

```ts
import { Reasoner } from "@wazootech/reasoner";

const reasoner = new Reasoner();
reasoner.add(quads); // RDF/JS quads; the graph term names the graph (see below)
reasoner.run();
for (const quad of reasoner.closure("application")) store.add(quad);
reasoner.inconsistencies(); // [{ rule: "cax-dw", terms: [...] }, ...]

// Later: reason about a change against the closure already computed.
const added = reasoner.extend(moreQuads, "application");

// Or take asserted triples back; the result is what is no longer entailed.
const removed = reasoner.retract(goneQuads, "application");
```

`closure("complete")` lists every entailed triple. `"application"` leaves out
what a graph store has no use for: literal subjects, reflexive `owl:sameAs`,
complement-class skolems, and types whose class is a blank node.

## Named graphs

`new Reasoner()` reasons per graph by default;
`new Reasoner({ graphs: "union" })` merges every graph into one closure listed
in the default graph, as it did when the graph term was ignored. A caller that
uses only the default graph sees no difference.

In per-graph mode entailment still sees every graph, so a rule can join a
subclass axiom in one graph with a typed instance in another. The graphs decide
where a triple is _listed_: each entailed triple is in every graph that asserts
it or whose own closure entails it, in the default graph when it is an axiomatic
triple, and in `DERIVED_GRAPH` (`https://schema.wazoo.dev/DerivedGraph`,
or `https://wazoo.dev/ns/reasoner#derived` before 0.5.0) when
only a combination of graphs entails it. `has(s, p, o, graph?)` takes the graph
too, `inconsistencies()` names the graph (or the derived graph) whose closure
violates each rule, and `extend` and `retract` return quads with their graphs. A
triple asserted in two graphs stays asserted until it is retracted from both.
A change can move an entailed triple from one graph to another, which `extend`
and `retract` don't list. `update(deletions, insertions)` makes both changes and
returns `{ removed, added }`, moves included, so a copy of the closure kept
elsewhere stays the same as the closure.

With more than one graph, per-graph mode also computes the closure of each graph
alone (lazily, once per change) and `extend`/`retract` diff the listings, so
they cost a pass over the closure instead of just the change. Use one graph, or
`"union"`, where that matters.

## Custom rules

Register Datalog-style rules over triple patterns, in the constructor or with
`addRule`. A pattern is `[subject, predicate, object]`; each position is an
RDF/JS term or a variable from `variables()`.

```ts
import { Reasoner, variables } from "@wazootech/reasoner";

const { x, y, z } = variables();
const reasoner = new Reasoner({
  rules: [
    {
      name: "grandparent",
      body: [
        [x, parent, y],
        [y, parent, z],
      ],
      head: [[x, grandparent, z]],
    },
    {
      name: "no-self-parent", // reported as Inconsistency.rule
      body: [[x, parent, x]],
      inconsistent: [x], // up to five terms
    },
  ],
});
reasoner.addRule(anotherRule); // also fine after run(); recomputes once
```

- Custom rules run in the same semi-naive fixpoint as the OWL 2 RL rules, so
  they see derived triples and `owl:sameAs` classes, and their heads feed the
  OWL rules. A head may derive `owl:sameAs`.
- Derived triples are ordinary triples of the closure. `closure("complete")`
  lists them; `closure("application")` lists them under the same filters as any
  other triple (literal subjects, reflexive `owl:sameAs`, skolems and blank-node
  classes are omitted).
- `extend` stays incremental. `retract` does not: with any custom rule
  registered it recomputes the whole closure (the result still equals a fresh
  run), because a custom rule can relate any triples.
- An invalid rule throws an `Error`: unbound head variable, empty body, no head
  and no `inconsistent`, a literal or blank-node head predicate, a duplicate
  name, or a name that is an OWL 2 RL rule name, `asserted` or `same-as`.

### Negation

A `{ not: pattern }` premise holds when no triple of the closure matches it.
This rule blocks an action that nothing approves:

```ts
import { Reasoner, variables } from "@wazootech/reasoner";

const { act, _approval } = variables();
const reasoner = new Reasoner({
  rules: [
    {
      name: "unapproved",
      body: [[act, type, Action], { not: [_approval, approves, act] }],
      head: [[act, type, Blocked]],
    },
  ],
});
reasoner.add(quads);
reasoner.has(pay, type, Blocked); // true

const { removed } = reasoner.update([], [approval]); // removed has the block
```

- A variable that only a negated pattern uses means "any term". Its name must
  start with `_`, so that a misspelled variable is an error, not a wildcard.
- Absence is judged after everything the pattern depends on is derived.
  `not [x, sameAs, y]` holds only when `x` and `y` are not known to be the same
  term. Every term is the same as itself, so a wildcard there is an error.
- Absence is judged against every graph, in both graph modes: an approval in any
  graph counts. Check who can write to the graphs you reason over.
- A rule set where what a rule requires to be absent depends on what it derives
  throws an `Error` when it is registered. A rule with negation can't derive
  `owl:sameAs`.
- OWL axioms in the data can link predicates that the rules don't. If that
  breaks the order, the call throws `ReasonerStratificationError` and the
  reasoner can't be used after it: it never returns an answer that depends on
  the order of the facts. It can also reject data that another order would
  have handled.
- A change can withdraw facts as well as add them, so with such a rule every
  change recomputes the whole closure. Use `update` to get both lists: `extend`
  returns only what was added and `retract` only what was removed.
- One pattern is negated at a time. For "no approval by a manager", derive that
  fact with a rule and negate it.

## Proofs

With `trace: true`, the reasoner records why each fact holds. `explain` returns
the steps from the asserted triples to one triple, and `checkProof` verifies
them without the engine's joins or indexes.

```ts
import { checkProof, Reasoner } from "@wazootech/reasoner";

const reasoner = new Reasoner({ rules, trace: true });
reasoner.add(asserted);

const proof = reasoner.explain(pay, type, Blocked);
// proof.steps: { rule, premises, conclusion, absent } for each inference
checkProof(proof, { asserted, rules, closure: [...reasoner.closure()] });
// { valid: true, conclusion } or { valid: false, step, reason }
```

- `explainInconsistency(report)` proves one of `inconsistencies()`.
- A proof takes every graph together and does not name graphs. Only the first
  derivation found of each fact is kept.
- `checkProof` shares the rule table with the engine and nothing about how the
  engine evaluates it. It can't tell whether `asserted` is true, or whether the
  `closure` it judges absence against is complete. Check the conclusion is the
  one you asked about.
- Pass the `closure()` of the `"complete"` view. It lists no triple with a
  blank-node predicate, so a custom rule with a wildcard predicate under `not`
  can't be checked against those.
- A proof that uses `owl:sameAs` between datatype IRIs, or on a term a rule
  names a generated term after, may pass for a name the engine did not choose.
- A proof can be saved as JSON and checked later, with the same `rules`,
  `asserted` and `closure`. Terms read from JSON have no `equals` method.
- Tracing about doubles the time of a run and takes memory for every fact. With
  it, `retract` recomputes the whole closure. Without it there is no
  measurable cost.

## Limits

OWL 2 RL can entail far more than it is given. Set `limits` to bound that:

```ts
const reasoner = new Reasoner({
  limits: {
    maxDerivedFacts: 30_000,
    maxDerivedSize: 8_000_000,
    maxWork: 5_000_000,
  },
});
```

- `maxDerivedFacts`: facts held, and quads listed by one call, beyond the quads given.
- `maxDerivedSize`: characters of text in those quads.
- `maxWork`: steps taken over the reasoner's lifetime. Steps are counted, not timed,
  so this works where the clock stands still during synchronous work.

There are no limits by default. A call that reaches one throws `ReasonerLimitError`,
whose `limit` and `maximum` say which. The reasoner can't be used after that: every
later call throws the same error, so you never read part of a closure. Make a new one.

Each fact takes roughly 300 to 500 bytes. With the limits above, a run takes at most a
few seconds. The quads you give aren't limited, so check their number and size first.

## Testing

- `bun run ci`: format, lint, type-check, unit tests.
- `bun run build && bun run check:package`: builds the npm package, installs it
  in an empty project, and uses it on Node.js, Bun and Deno, which must all be on
  your PATH.
- `bun run test:parity`: the closure against the Wiki's current engine
  (`rdfjs-inference-engine`), triple for triple, on the corpora in
  `test/parity/corpora/`. Every difference must be a documented divergence.
- `bun run test:w3c`: the W3C OWL 2 RL test cases (approved and proposed),
  fetched from w3.org into `.cache/`. A test in `test/w3c/expected-pass.json`
  that fails is a regression; `bun run test:w3c:update` records new passes.
- `bun run test:differential [--seeds N]`: `Reasoner.extend` and `retract`
  against a fresh run on random graphs (modes extend, retract, retract-instance,
  retract-full, extend-custom, retract-custom, and, with triples spread over
  four named graphs, union-extend, union-retract, graphs-extend, graphs-retract,
  graphs-retract-partial; the graph modes run on every third seed unless
  `--graph-stride 1`); exits 1 on a new failure class. CI runs 1000 seeds (about
  7 s); a nightly workflow runs 5000.
  Rules with negation are checked against a SPARQL `NOT EXISTS` oracle on a
  fifth as many seeds. A tenth of the seeds also check a proof of every triple.
- `bun run bench`: closure time and memory on synthetic graphs
  (`--sizes 1e3,1e4,1e5 --profile plain|equality`).

## Conformance

- **W3C OWL 2 RL suite** (`bun run test:w3c`): 88 of 90 pass. The harness
  reads tests given in OWL functional syntax (a subset, `functional-syntax.ts`),
  follows `owl:imports`, and ignores annotations in the conclusion of
  Direct-Semantics tests. Two conclusions are not entailed, each with its reason
  in `test/w3c/known-gaps.json`: `WebOnt-I5.26-010` and `WebOnt-I5.5-005` (bare
  anonymous class expressions, which the rules never create).
  `New-Feature-ObjectPropertyChain-BJP-002` passes through a rule outside the RL
  table, `prp-trp-chain`: a transitive property gets a skolem `(p p)` chain
  axiom, which the `"application"` view hides.
- **Datatype value equality (dt-eq), numeric and boolean only.** Literals that
  are the same value are put in one `owl:sameAs` class, so functional-property,
  inverse-functional and `owl:hasKey` merges, `owl:differentFrom` and
  `owl:AllDifferent` see them as one value. The spaces follow OWL 2's datatype
  map: `xsd:decimal` and the whole integer family are one space
  (`"1"^^xsd:integer`, `"01"^^xsd:int` and `"1.0"^^xsd:decimal` agree, and
  `"1.0"^^xsd:decimal` is a value of `xsd:integer`), `xsd:float` and
  `xsd:double` are one space each (never equal to each other or to a decimal;
  `+0` and `-0` stay distinct; `NaN` equals nothing), and `xsd:boolean` values
  `"true"`/`"1"` and `"false"`/`"0"` agree. Literals are grouped by value, so
  the cost is linear in the graph's literals. Behavior changes: a subject now
  also holds every equal spelling a literal of the graph has
  (`ex:a ex:p "1"^^xsd:integer` with `"1.0"^^xsd:decimal` used anywhere gives
  `ex:a ex:p "1.0"^^xsd:decimal`, the eq-rep-o copy, in both the `"complete"`
  and `"application"` views), and `isInstanceOf` for the decimal family tests
  the value space rather than the spelling. Unchanged deviations: strings,
  dateTime, binary, anyURI and other datatypes still have one term per spelling,
  no `owl:differentFrom` is materialized between distinct literals, and `dt-eq`
  is never applied to unrelated literals.
- **Parity with `rdfjs-inference-engine`** (`bun run test:parity`): identical
  closures on `bench-1e3`, `docs`, `micro`, and `owl-nosame`. On `owl` this
  package derives two extra triples, a documented divergence (`eq-rep` applied
  to an ontology triple).

## Why

The Wiki CLI and Worlds need OWL 2 RL materialization that scales with the
graph. The engine the Wiki used before, `rdfjs-inference-engine` over Eyeling,
grew quadratically even on graphs that derive nothing: Eyeling evaluates
`owl:sameAs` as a builtin that scans every fact, and the equality rules call it
once per triple. It also re-reasoned over all of its input on every call, while
Worlds needs to reason about a change (Δ) against an existing closure.

## Goals

- **Linear in the data where OWL 2 RL allows it.** The rules are compiled to
  indexed joins, not interpreted as N3 text. Evaluation is semi-naive, and
  `owl:sameAs` is handled with a union-find of representatives instead of
  copying triples.
- **Incremental.** Given a closure and a Δ, derive only what the Δ adds (and
  retract what a deletion removes). `retract` re-derives only the connected
  component of deleted triples about individuals (an index of components is kept
  as triples are asserted). Deleting a schema triple, such as a subclass or a
  restriction, or a component past `maxScope` recomputes the whole closure. This
  shares its "what does this change touch" question with the scoped SHACL
  validation planned for Worlds
  ([worlds-sdk-ts#151](https://github.com/wazootech/worlds-sdk-ts/issues/151)).
- **Gated like `sparql-engine`.** Done means the W3C OWL 2 RL conformance tests
  pass in CI, and the closure matches the Wiki's current engine triple for
  triple on its parity corpora before the Wiki switches over.

## Relationship to `sparql-engine`

A separate package that depends on `@wazootech/sparql-engine`'s term model.
Querying and reasoning have different specifications, test suites, and release
cadences, so neither forces a release of the other.

## Releases

Every merge to `main` runs the Publish workflow. It checks the packed file on
Node.js, Bun and Deno, and publishes that same file to npm **only when
`package.json`'s `version` is not on npm yet**. To release, bump `version` (a
patch, unless the change breaks callers) in the pull request that should publish.
A version with a suffix, such as `0.5.0-rc.0`, goes to the `next` tag instead of
`latest`.

npm accepts the publish because this repository's `publish.yml` is the package's
trusted publisher, so there is no npm token to store or rotate. After publishing,
a second job installs the new version from npm and checks it. If only that job
fails, re-run it on its own.
