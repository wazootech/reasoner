import type { Quad, Term } from "@rdfjs/types";
import { dataFactory } from "@wazootech/sparql-engine/term";
import {
  compileCustomRule,
  type CustomRule,
  type RuleOptions,
} from "@/custom-rule.ts";
import { type ClosureView, shown, TripleKeys } from "@/closure-view.ts";
import { Components } from "@/components.ts";
import { DEFAULT_KEY, graphKey, namesAxiom } from "@/graph-keys.ts";
import { connectors, isHub } from "@/connectors.ts";
import type { Rule } from "@/rule.ts";
import { stratify } from "@/stratify.ts";
import { type Alone, GraphsAlone } from "@/graphs-alone.ts";
import { Meter } from "@/limits.ts";
import { quadSize } from "@/term-size.ts";
import { Engine, type EngineStatistics } from "@/engine.ts";
import type { Fact, Relation } from "@/relation.ts";
import { factKey } from "@/relation.ts";
import {
  AXIOMS,
  complementSkolem,
  INCONSISTENCY,
  isSkolemTerm,
  NONE,
  OWL2RL_RULES,
  RELATIONS,
  TRIPLE,
} from "@/owl2rl/rules.ts";
import { OWL } from "@/owl2rl/vocabulary.ts";
import { matchesTerms, type Present } from "@/negation.ts";
import {
  type Asserted,
  type CoreInconsistency,
  DERIVED_GRAPH,
  type GraphMode,
  type Inconsistency,
  type ReasonerOptions,
  type RetractOptions,
  type Triple,
} from "@/reasoner-types.ts";
import { findGone } from "@/find-gone.ts";
import {
  graphReports,
  graphTerm,
  labelQuads,
  labelsOf,
  reportKey,
  reportRow,
} from "@/graph-reports.ts";
import type { Proof } from "@/proof.ts";
import { expand, quadKey, quadOf } from "@/expand.ts";

export { DERIVED_GRAPH };
export type {
  GraphMode,
  Inconsistency,
  ReasonerOptions,
  RetractOptions,
  Triple,
};

/**
 * Core materializes the OWL 2 RL closure of the triples it is given, as one
 * graph: it ignores the graph term. {@link Reasoner} layers named graphs on top
 * of it.
 *
 * {@link Core.extend} adds more triples to a closure that is already
 * computed and returns only what they entail that was not entailed before,
 * evaluating only the rules the new facts can reach. {@link Core.retract}
 * removes asserted triples and what only they entailed.
 *
 * {@link CustomRule}s, given to the constructor or {@link Reasoner.addRule},
 * run in the same fixpoint as the OWL 2 RL rules. What they derive is stored
 * as triples of the closure, so `closure("complete")` lists it and
 * `closure("application")` lists it under the same filters as any other
 * triple. `extend` stays incremental. `retract` is not: with a custom rule
 * registered it recomputes the whole closure.
 */
class Core {
  #engine!: Engine;
  #triples!: Relation;
  #ran = false;
  /** #asserted holds the triples given to add or extend, not what they entail. */
  #asserted = new Map<string, readonly [Term, Term, Term]>();

  #custom: CustomRule[] = [];
  #compiled: Rule[] = [];
  readonly #present: Present | undefined;
  readonly #trace: boolean;
  readonly #meter: Meter;
  readonly #keys: TripleKeys;
  readonly #components: Components;

  constructor(
    options: RuleOptions & {
      readonly present?: Present;
      readonly trace?: boolean;
    } = {},
    meter: Meter = new Meter(),
    keys: TripleKeys = new TripleKeys(),
  ) {
    this.#meter = meter;
    this.#keys = keys;
    this.#components = new Components(keys);
    this.#present = options.present;
    this.#trace = options.trace ?? false;
    for (const rule of options.rules ?? []) this.#register(rule);
    this.#init();
  }

  /**
   * addRule registers a custom rule. The closure is recomputed from the
   * asserted triples the next time it is read or extended, so the rule applies
   * to everything already added. Throws an `Error` for an invalid rule (see
   * {@link CustomRule}); the reasoner is unchanged then.
   */
  addRule(rule: CustomRule): void {
    this.#register(rule);
    this.#reset();
  }

  /** #reset starts over from the asserted triples, deriving nothing yet. */
  #reset(): void {
    this.#init();
    for (const triple of this.#asserted.values()) this.#store(...triple);
    this.#ran = false;
  }

  /**
   * negates is `true` when a rule has a negated pattern. A change can then
   * withdraw facts as well as add them, so each one starts over.
   */
  get negates(): boolean {
    return this.#compiled.some((rule) => rule.negated !== undefined);
  }

  /** rules lists the custom rules registered so far. */
  get rules(): readonly CustomRule[] {
    return this.#custom;
  }

  #register(rule: CustomRule): void {
    const compiled = compileCustomRule(
      rule,
      new Set(this.#custom.map((r) => r.name)),
    );
    stratify([...this.#compiled, compiled], OWL.sameAs);
    this.#custom.push(rule);
    this.#compiled.push(compiled);
  }

  #init(): void {
    this.#engine?.release();
    // Compiling the rules takes milliseconds, and there is an engine per graph.
    this.#meter.work(5000);
    this.#engine = new Engine(
      [...OWL2RL_RULES, ...this.#compiled],
      {
        equalityRelation: TRIPLE,
        sameAs: OWL.sameAs,
        relations: RELATIONS,
        contentTerm: (term) => term.termType === "Literal",
        present: this.#present,
        trace: this.#trace,
        // The OWL 2 RL rules can derive anything, so only the data can show
        // what they link; the engine checks that after it evaluates.
        strata: stratify(this.#compiled, OWL.sameAs),
      },
      this.#meter,
    );
    this.#triples = this.#engine.relation(TRIPLE);
    for (const [subject, predicate, object] of AXIOMS) {
      this.#store(subject, predicate, object);
    }
  }

  /** statistics count rounds, derivations, and merges across every run. */
  get statistics(): Readonly<EngineStatistics> {
    return this.#engine.statistics;
  }

  /** size is the number of stored facts, before equality classes expand. */
  get size(): number {
    return this.#triples.size;
  }

  /** release stops counting what the closure holds, when it is dropped. */
  release(): void {
    this.#engine.release();
  }

  /** add queues triples for the next {@link Core.run}. */
  add(triples: Iterable<Triple>): void {
    if (this.#ran && this.negates) this.#reset();
    for (const triple of triples) {
      this.#assert(triple.subject, triple.predicate, triple.object);
    }
  }

  /** run computes the closure of everything added so far. */
  run(): void {
    this.#engine.run();
    this.#ran = true;
  }

  /**
   * extend adds `triples` to the computed closure and returns the triples of
   * the closure that are new: the added triples themselves when they were not
   * already entailed, and everything they entail.
   */
  extend(triples: Iterable<Triple>, view: ClosureView = "complete"): Quad[] {
    if (!this.#ran) this.run();
    const since = this.#engine.tick();
    this.add(triples);
    this.run();
    const equality = this.#engine.equality;
    const facts = new Set<Fact>();
    for (const fact of this.#triples.facts()) {
      if (fact.bornAt >= since) facts.add(fact);
    }
    // A merge grows the class of a root whose own facts are not renamed, so
    // their expansion gains members too.
    for (const root of equality.rootsChangedSince(since)) {
      for (let column = 0; column < 3; column++) {
        for (const fact of this.#triples.column(column, root)) {
          if (fact.diedAt === Infinity) facts.add(fact);
        }
      }
    }
    const added: Quad[] = [];
    const list = this.#meter.list();
    for (const fact of facts) {
      for (const [s, p, o] of expand(
        fact,
        this.#engine.equality,
        this.#meter,
      )) {
        const before = this.#triples.get(
          factKey([
            equality.findAt(s, since),
            equality.findAt(p, since),
            equality.findAt(o, since),
          ]),
        );
        if (
          before !== undefined &&
          before.bornAt < since &&
          before.diedAt >= since
        ) {
          continue;
        }
        const quad = quadOf(this.#engine.terms, s, p, o, view);
        if (quad === undefined) continue;
        list(quadSize(quad));
        added.push(quad);
      }
    }
    return added;
  }

  /** replace changes the asserted triples and computes the closure afresh. */
  replace(deletions: Iterable<Triple>, insertions: Iterable<Triple>): void {
    const gone = new Map<string, readonly [Term, Term, Term]>();
    for (const { subject, predicate, object } of deletions) {
      const key = this.#keys.of(subject, predicate, object);
      const triple = this.#asserted.get(key);
      if (triple !== undefined) gone.set(key, triple);
      this.#asserted.delete(key);
    }
    this.#components.reindex(this.#asserted, gone);
    this.#reset();
    this.add(insertions);
    this.run();
  }

  /** matches is `true` when the closure has a triple matching `pattern`. */
  matches(pattern: readonly (Term | number)[]): boolean {
    const { terms, equality } = this.#engine;
    return matchesTerms(
      pattern,
      (term) => terms.lookup(term),
      this.#triples,
      (id) => equality.find(id),
      (steps) => this.#meter.work(steps),
      terms.id(OWL.sameAs),
    );
  }

  /**
   * retract removes asserted `triples` and returns the triples of the closure
   * that are no longer entailed. A triple that was never asserted is ignored,
   * even if it is entailed. The result equals a fresh run on everything
   * asserted but `triples`.
   *
   * Retracting triples about individuals recomputes only their connected
   * component: the triples reachable from them through shared subjects and
   * objects. Classes and properties do not connect, because instances share
   * them without depending on each other. The whole closure is recomputed
   * instead when any retracted triple is schema (subclass, domain, restriction
   * and so on), when the component is larger than
   * {@link RetractOptions.maxScope}, or when it turns out not to be closed
   * (a fact links it to another individual or to a complement class, or an
   * asserted triple outside it names one of its terms).
   *
   * When any {@link CustomRule} is registered, `retract` is not incremental:
   * it always recomputes the whole closure, because a custom rule may relate
   * any triples, so no component is known to be closed. The result is still
   * the same as a fresh run.
   *
   * The result equals a fresh run for every input the differential test in
   * `test/differential/` generates. Rules that derive schema-level facts from
   * instance triples, other than the complement case handled above, are the
   * known place this could be wrong.
   */
  retract(
    triples: Iterable<Triple>,
    view: ClosureView = "complete",
    options: RetractOptions = {},
  ): Quad[] {
    if (!this.#ran) this.run();
    const gone = new Set<string>();
    for (const t of triples) {
      const key = this.#keys.of(t.subject, t.predicate, t.object);
      if (this.#asserted.has(key)) gone.add(key);
    }
    if (gone.size === 0) return [];
    // A custom rule can derive anything from anything, so the component
    // analysis below (which assumes the OWL 2 RL rules) does not hold.
    const goneTriples = new Map(
      [...gone].map((key) => [key, this.#asserted.get(key)!] as const),
    );
    const scope =
      // Nor can a proof outlive a premise that only part of the closure drops.
      this.#custom.length > 0 || this.#trace
        ? undefined
        : this.#components.of(goneTriples);
    for (const key of gone) this.#asserted.delete(key);
    this.#components.reindex(this.#asserted, goneTriples);
    if (scope !== undefined && scope.size <= (options.maxScope ?? 50_000)) {
      const removed = this.#recompute(
        scope,
        gone,
        [...goneTriples.values()],
        view,
      );
      if (removed !== undefined) return removed;
    }
    return this.#rebuild(view);
  }

  /**
   * recompute drops every fact that mentions a term of the component, splits
   * its `owl:sameAs` classes, asserts the component's remaining triples again
   * and runs to a fixpoint. It returns `undefined`, having changed nothing,
   * when the component is not closed (a fact or class links it to a term
   * outside it), so the caller can recompute everything.
   */
  #recompute(
    scope: ReadonlySet<string>,
    gone: ReadonlySet<string>,
    goneTriples: readonly (readonly [Term, Term, Term])[],
    view: ClosureView,
  ): Quad[] | undefined {
    const engine = this.#engine;
    const terms = engine.terms;
    const equality = engine.equality;
    const queue: Term[] = goneTriples.flatMap(connectors);
    for (const key of scope) {
      if (!gone.has(key)) queue.push(...connectors(this.#asserted.get(key)!));
    }
    const ids = new Set<number>();
    while (queue.length > 0) {
      const term = queue.pop()!;
      const id = terms.lookup(term);
      if (id !== undefined) ids.add(id);
      // The complement class of a term is a skolem the rules mint on demand.
      const skolem = terms.lookup(complementSkolem(term));
      if (skolem !== undefined && !ids.has(skolem)) {
        queue.push(terms.term(skolem));
      }
    }
    for (const id of Array.from(ids)) {
      for (const member of equality.members(equality.find(id))) ids.add(member);
    }
    for (const id of ids) if (isHub(terms.term(id))) return undefined;
    const facts = engine.mentioning(ids);
    for (const [relation, group] of facts) {
      for (const fact of group) {
        for (let column = 0; column < fact.args.length; column++) {
          if (relation.name === INCONSISTENCY && column === 0) continue;
          const arg = fact.args[column]!;
          if (ids.has(arg)) continue;
          // Schema terms (classes, properties, vocabulary) are shared; another
          // instance in a fact means the component is not closed.
          const outside = terms.term(arg);
          if (this.#components.has(outside)) return undefined;
          // A complement skolem was minted from these instances, and its own
          // facts (which name no instance) would outlive the purge.
          if (isSkolemTerm(outside)) return undefined;
        }
      }
    }
    const before = new Map<string, Quad>();
    const list = this.#meter.list();
    for (const fact of facts.get(this.#triples) ?? []) {
      for (const [s, p, o] of expand(
        fact,
        this.#engine.equality,
        this.#meter,
      )) {
        // An asserted triple outside the component that names one of its
        // terms (a class used as an individual, say) would be purged and not
        // asserted again, so the whole closure is recomputed instead.
        const key = this.#keys.of(terms.term(s), terms.term(p), terms.term(o));
        if (this.#asserted.has(key) && !scope.has(key)) return undefined;
        const quad = quadOf(this.#engine.terms, s, p, o, "complete");
        if (quad !== undefined) {
          list(quadSize(quad));
          before.set(
            this.#keys.of(quad.subject, quad.predicate, quad.object),
            quad,
          );
        }
      }
    }
    engine.purge(ids, facts, scope.size);
    engine.record();
    for (const key of scope) {
      const triple = this.#asserted.get(key);
      if (triple !== undefined) this.#store(...triple);
    }
    engine.run();
    for (const fact of engine.stopRecording()) {
      if (fact.diedAt !== Infinity) continue;
      if (this.#triples.get(fact.key) !== fact) continue;
      for (const [s, p, o] of expand(
        fact,
        this.#engine.equality,
        this.#meter,
      )) {
        before.delete(
          this.#keys.of(terms.term(s), terms.term(p), terms.term(o)),
        );
      }
    }
    return [...before.values()].filter((quad) =>
      shown(quad.subject, quad.predicate, quad.object, view),
    );
  }

  /** rebuild recomputes the whole closure from the asserted triples. */
  #rebuild(view: ClosureView): Quad[] {
    const old = new Map<string, Quad>();
    const list = this.#meter.list();
    for (const quad of this.closure("complete")) {
      list(quadSize(quad));
      old.set(this.#keys.of(quad.subject, quad.predicate, quad.object), quad);
    }
    this.#init();
    for (const triple of this.#asserted.values()) this.#store(...triple);
    this.run();
    const left = this.#meter.list();
    for (const quad of this.closure("complete")) {
      left(quadSize(quad));
      old.delete(this.#keys.of(quad.subject, quad.predicate, quad.object));
    }
    return [...old.values()].filter((quad) =>
      shown(quad.subject, quad.predicate, quad.object, view),
    );
  }

  /**
   * closure yields every triple of the closure, the axiomatic triples
   * included, with each `owl:sameAs` class expanded to its members.
   */
  *closure(view: ClosureView = "complete"): Generator<Quad> {
    if (!this.#ran) this.run();
    const engine = this.#engine;
    for (const fact of this.#triples.facts()) {
      if (engine !== this.#engine) {
        throw new Error("The reasoner changed while its closure was read");
      }
      for (const [s, p, o] of expand(
        fact,
        this.#engine.equality,
        this.#meter,
      )) {
        const quad = quadOf(this.#engine.terms, s, p, o, view);
        if (quad !== undefined) yield quad;
      }
    }
  }

  /** has is `true` when the closure entails the triple. */
  has(subject: Term, predicate: Term, object: Term): boolean {
    if (!this.#ran) this.run();
    const terms = this.#engine.terms;
    const ids = [subject, predicate, object].map((term) => terms.lookup(term));
    if (ids.some((id) => id === undefined)) return false;
    const equality = this.#engine.equality;
    return this.#triples.has(ids.map((id) => equality.find(id!)));
  }

  /**
   * key is what two reports of one violation share: the rule's name, and for a
   * rule with negation also its terms, so that one violation in one graph
   * doesn't hide another that takes several graphs.
   */
  key(report: CoreInconsistency): string {
    const { rule } = report;
    if (!this.#compiled.some((r) => r.negated && r.name === rule)) return rule;
    return reportKey(report, this.#engine.terms, this.#engine.equality);
  }

  /** explain proves the row of `relation` with these terms, if it holds. */
  explain(relation: string, terms: readonly Term[]): Proof | undefined {
    if (!this.#ran) this.run();
    return this.#engine.explain(relation, terms);
  }

  /** inconsistencies lists every OWL 2 RL `false` rule the closure violates. */
  inconsistencies(): CoreInconsistency[] {
    if (!this.#ran) this.run();
    const terms = this.#engine.terms;
    const none = terms.id(NONE);
    const reports: CoreInconsistency[] = [];
    for (const fact of this.#engine.relation(INCONSISTENCY).facts()) {
      const [rule, ...matched] = fact.args;
      reports.push({
        rule: terms.term(rule!).value,
        terms: matched.filter((id) => id !== none).map((id) => terms.term(id)),
      });
    }
    return reports;
  }

  #assert(subject: Term, predicate: Term, object: Term): void {
    const key = this.#keys.of(subject, predicate, object);
    if (!this.#asserted.has(key)) {
      const triple = [subject, predicate, object] as const;
      this.#asserted.set(key, triple);
      this.#components.link(key, triple);
    }
    this.#store(subject, predicate, object);
  }

  #store(subject: Term, predicate: Term, object: Term): void {
    const terms = this.#engine.terms;
    this.#engine.add(TRIPLE, [
      terms.id(subject),
      terms.id(predicate),
      terms.id(object),
    ]);
  }
}

let baseQuads: Quad[] | undefined;
/** axioms are the triples entailed by nothing: the axiomatic triples. */
function axioms(): Quad[] {
  baseQuads ??= [...new Core().closure("complete")];
  return baseQuads;
}

/**
 * Reasoner materializes the OWL 2 RL closure of the quads it is given, with
 * named graphs (see {@link GraphMode}).
 *
 * ```ts
 * const reasoner = new Reasoner();
 * reasoner.add(quads);
 * reasoner.run();
 * for (const quad of reasoner.closure()) store.add(quad);
 * ```
 *
 * {@link Reasoner.extend} adds more quads to a closure that is already
 * computed and returns only what they entail that was not entailed before,
 * evaluating only the rules the new facts can reach. {@link Reasoner.retract}
 * removes asserted quads and what only they entailed. A triple asserted in two
 * graphs stays asserted until it is retracted from both.
 *
 * Internally one incremental closure holds the union of all graphs. With more
 * than one graph in `"per-graph"` mode, the closure of each graph alone is also
 * computed, lazily, to decide which graphs list a triple; `extend` and
 * `retract` then diff the listings, which costs a pass over the closure.
 */
export class Reasoner {
  readonly #mode: GraphMode;
  readonly #union: Core;
  /** #graphs are the graphs with asserted triples, and those triples. */
  readonly #graphs = new Map<string, Asserted>();
  /** #refs counts the graphs each asserted triple is asserted in. */
  readonly #refs = new Map<string, number>();
  readonly #alone: GraphsAlone<Asserted>;
  readonly #meter: Meter;
  readonly #keys = new TripleKeys();
  #baseKeys: Set<string> | undefined;

  constructor(options: ReasonerOptions = {}) {
    this.#mode = options.graphs ?? "per-graph";
    this.#meter = new Meter(options.limits);
    this.#union = new Core(options, this.#meter, this.#keys);
    this.#alone = new GraphsAlone(this.#meter, (graph) =>
      this.#computeAlone(graph),
    );
  }

  /**
   * explain proves an entailed triple from the asserted ones, for
   * {@link checkProof}. It returns `undefined` when the triple is not
   * entailed, or when the reasoner was made without `trace`. The proof takes
   * every graph together.
   */
  explain(subject: Term, predicate: Term, object: Term): Proof | undefined {
    this.#meter.check();
    return this.#union.explain(TRIPLE, [subject, predicate, object]);
  }

  /** explainInconsistency proves one of {@link Reasoner.inconsistencies}. */
  explainInconsistency({
    rule,
    terms,
  }: Pick<Inconsistency, "rule" | "terms">): Proof | undefined {
    this.#meter.check();
    return this.#union.explain(INCONSISTENCY, reportRow(rule, terms));
  }

  /**
   * addRule registers a custom rule. The closure is recomputed from the
   * asserted quads on the next read. See {@link CustomRule}.
   */
  addRule(rule: CustomRule): void {
    this.#meter.check();
    this.#union.addRule(rule);
    this.#alone.forget();
  }

  /** rules lists the custom rules registered so far. */
  get rules(): readonly CustomRule[] {
    return this.#union.rules;
  }

  /**
   * statistics count rounds, derivations, and merges across every run. `work` is
   * the steps taken, as `limits.maxWork` counts them. They can be read after a limit
   * was reached.
   */
  get statistics(): Readonly<EngineStatistics & { work: number }> {
    return { ...this.#union.statistics, work: this.#meter.used };
  }

  /** size is the number of stored facts, before equality classes expand. */
  get size(): number {
    this.#meter.check();
    return this.#union.size;
  }

  /** add queues quads for the next {@link Reasoner.run}. */
  add(quads: Iterable<Triple>): void {
    this.#meter.check();
    const all = [...quads];
    for (const quad of all) this.#register(quad);
    this.#union.add(all);
  }

  /** run computes the closure of everything added so far. */
  run(): void {
    this.#meter.check();
    this.#union.run();
  }

  /**
   * extend adds `quads` to the computed closure and returns the quads of the
   * closure that are new: the added ones when they were not already entailed in
   * their graph, and everything they entail. A quad that moves out of the
   * derived graph is not returned as removed: use {@link Reasoner.update}.
   */
  extend(quads: Iterable<Triple>, view: ClosureView = "complete"): Quad[] {
    this.#meter.check();
    const all = [...quads];
    if (this.#diffing(all)) return this.#update([], all, view, {}).added;
    for (const quad of all) this.#register(quad);
    return this.#label(this.#union.extend(all, view));
  }

  /**
   * retract removes asserted `quads` and returns the quads of the closure that
   * are no longer entailed. A quad that was not asserted in its graph is
   * ignored, even if it is entailed. The result equals a fresh run on
   * everything asserted but `quads`. A quad that is still entailed but listed in
   * another graph now is not returned: use {@link Reasoner.update} for that.
   */
  retract(
    quads: Iterable<Triple>,
    view: ClosureView = "complete",
    options: RetractOptions = {},
  ): Quad[] {
    this.#meter.check();
    const all = [...quads];
    if (this.#diffing([], all)) {
      return this.#update(all, [], view, options).removed;
    }
    const { gone, lost } = findGone(all, this.#graphs, this.#refs, this.#keys);
    const removed = this.#union.retract(lost, view, options);
    // Labels come from the graphs as they were, so label before unregistering.
    const labelled = this.#label(removed);
    for (const quad of gone) this.#unregister(quad);
    return labelled;
  }

  /**
   * update retracts `deletions`, then extends the closure with `insertions`, and
   * returns the quads of the closure that it lost and gained. Unlike calling
   * retract and extend, it lists the quads that only moved from one graph to
   * another in both: removed from the graph they left, added to the other.
   */
  update(
    deletions: Iterable<Triple>,
    insertions: Iterable<Triple>,
    view: ClosureView = "complete",
    options: RetractOptions = {},
  ): { removed: Quad[]; added: Quad[] } {
    this.#meter.check();
    const fresh = [...insertions];
    if (this.#diffing(fresh)) {
      return this.#update([...deletions], fresh, view, options);
    }
    const removed = this.retract(deletions, view, options);
    return { removed, added: this.extend(fresh, view) };
  }

  /**
   * #diffing is `true` when a change must be found by comparing listings: with
   * negation, which can withdraw on an insertion, or when graphs can list a
   * triple differently after it. That is with more than one graph, or when an
   * axiomatic triple changes in a named graph.
   */
  #diffing(added: readonly Triple[], gone: readonly Triple[] = []): boolean {
    if (this.#union.negates) return true;
    if (this.#mode !== "per-graph") return false;
    const graphs = new Set(this.#graphs.keys());
    for (const quad of added) graphs.add(graphKey(quad.graph));
    if (graphs.size > 1) return true;
    return namesAxiom([...added, ...gone], this.#base(), this.#keys);
  }

  /** #update changes the closure and compares its listing before and after. */
  #update(
    deletions: readonly Triple[],
    insertions: readonly Triple[],
    view: ClosureView,
    options: RetractOptions,
  ): { removed: Quad[]; added: Quad[] } {
    // A malformed quad throws here, before anything is taken away.
    for (const q of insertions) this.#keys.of(q.subject, q.predicate, q.object);
    const before = this.#listing(view);
    const { gone, lost } = findGone(
      deletions,
      this.#graphs,
      this.#refs,
      this.#keys,
    );
    const afresh = this.#union.negates;
    if (!afresh && lost.length > 0) this.#union.retract(lost, view, options);
    for (const quad of gone) this.#unregister(quad);
    for (const quad of insertions) this.#register(quad);
    if (afresh) this.#union.replace(lost, insertions);
    else if (insertions.length > 0) this.#union.extend(insertions, view);
    const added: Quad[] = [];
    for (const quad of this.closure(view)) {
      if (!before.delete(quadKey(this.#keys, quad))) added.push(quad);
    }
    return { removed: [...before.values()], added };
  }

  /**
   * closure yields every quad of the closure, the axiomatic triples included,
   * with each `owl:sameAs` class expanded to its members. See
   * {@link GraphMode} for which graph lists each triple.
   */
  *closure(view: ClosureView = "complete"): Generator<Quad> {
    this.#meter.check();
    const list = this.#meter.list();
    const plain = this.#plain;
    for (const quad of this.#union.closure(view)) {
      for (const labelled of plain ? [quad] : this.#label([quad])) {
        list(quadSize(labelled));
        yield labelled;
      }
    }
  }

  /**
   * has is `true` when the closure entails the triple. With a `graph`, it is
   * `true` only when that graph lists the triple. In `"union"` mode the closure
   * is all in the default graph, so any other `graph` gives `false`.
   */
  has(subject: Term, predicate: Term, object: Term, graph?: Term): boolean {
    this.#meter.check();
    if (!this.#union.has(subject, predicate, object)) return false;
    if (graph === undefined) return true;
    const key = graphKey(graph);
    if (this.#plain) return key === DEFAULT_KEY;
    return this.#labelsOf(this.#keys.of(subject, predicate, object)).includes(
      key,
    );
  }

  /**
   * inconsistencies lists every OWL 2 RL `false` rule the closure violates.
   * Each names the graph whose own closure violates the rule, or
   * {@link DERIVED_GRAPH} for a rule violated only by combining graphs.
   */
  inconsistencies(): Inconsistency[] {
    this.#meter.check();
    const all = this.#union.inconsistencies();
    if (this.#plain) {
      const graph = dataFactory.defaultGraph();
      return all.map((report) => ({ ...report, graph }));
    }
    if (!this.#multi) {
      const [{ graph }] = this.#graphs.values();
      return all.map((report) => ({ ...report, graph }));
    }
    return graphReports(all, this.#graphs, this.#alone, (report) =>
      this.#union.key(report),
    );
  }

  /** #plain is `true` when every triple is listed in the default graph. */
  get #plain(): boolean {
    if (this.#mode === "union" || this.#graphs.size === 0) return true;
    return this.#graphs.size === 1 && this.#graphs.has(DEFAULT_KEY);
  }

  /** #multi is `true` when per-graph closures are needed to label triples. */
  get #multi(): boolean {
    return this.#mode === "per-graph" && this.#graphs.size > 1;
  }

  #register(quad: Triple): void {
    const key = this.#keys.of(quad.subject, quad.predicate, quad.object);
    const gk = graphKey(quad.graph);
    let entry = this.#graphs.get(gk);
    if (entry === undefined) {
      entry = {
        graph: quad.graph ?? dataFactory.defaultGraph(),
        triples: new Map(),
      };
      this.#graphs.set(gk, entry);
    }
    if (entry.triples.has(key)) return;
    entry.triples.set(key, quad);
    this.#refs.set(key, (this.#refs.get(key) ?? 0) + 1);
    this.#meter.give(quadSize(quad));
    this.#forget(gk);
  }

  #unregister(quad: Triple): void {
    const key = this.#keys.of(quad.subject, quad.predicate, quad.object);
    const gk = graphKey(quad.graph);
    const entry = this.#graphs.get(gk)!;
    entry.triples.delete(key);
    if (entry.triples.size === 0) this.#graphs.delete(gk);
    const refs = this.#refs.get(key)! - 1;
    if (refs === 0) this.#refs.delete(key);
    else this.#refs.set(key, refs);
    this.#meter.takeBack(quadSize(quad));
    this.#forget(gk);
  }

  /** #forget drops what graphs entail alone that a change to `key` affects. */
  #forget(key: string): void {
    // Negation is judged against every graph, so one change can affect all.
    this.#alone.forget(this.#union.negates ? undefined : key);
  }

  #computeAlone({ triples }: Asserted): Alone {
    const core = new Core(
      {
        rules: this.#union.rules,
        present: (pattern) => this.#union.matches(pattern),
      },
      this.#meter,
      this.#keys,
    );
    core.add(triples.values());
    const keys: string[] = [];
    const list = this.#meter.list();
    for (const q of core.closure("complete")) {
      const key = this.#keys.of(q.subject, q.predicate, q.object);
      if (this.#base().has(key) && !triples.has(key)) continue;
      list(quadSize(q));
      keys.push(key);
    }
    const inconsistencies = core.inconsistencies();
    core.release();
    return { keys, inconsistencies };
  }

  #labelsOf(key: string): string[] {
    const multi = this.#multi ? this.#alone : undefined;
    return labelsOf(key, this.#base().has(key), this.#graphs, multi);
  }

  /** #label places each default-graph quad of the closure in its graphs. */
  #label(quads: readonly Quad[]): Quad[] {
    if (this.#plain) return [...quads];
    return labelQuads(quads, this.#keys, this.#meter, (key) =>
      this.#labelsOf(key).map((graph) => graphTerm(graph, this.#graphs)),
    );
  }

  /** #base is the keys of the axiomatic triples. */
  #base(): Set<string> {
    this.#baseKeys ??= new Set(
      axioms().map((q) => this.#keys.of(q.subject, q.predicate, q.object)),
    );
    return this.#baseKeys;
  }

  /** #listing is the closure in `view`, keyed by graph and triple. */
  #listing(view: ClosureView): Map<string, Quad> {
    const listing = new Map<string, Quad>();
    for (const quad of this.closure(view))
      listing.set(quadKey(this.#keys, quad), quad);
    return listing;
  }
}
