import type { Term } from "@rdfjs/types";
import type { CompiledAtom, CompiledRule } from "@/plan.ts";
import type { Relation } from "@/relation.ts";
import type { Because, Tracer } from "@/tracer.ts";

/**
 * ReasonerStratificationError says that the data links a rule's negated pattern
 * to that rule's own result (through `owl:sameAs` or an OWL axiom), so there
 * is no order in which "absent" has one answer. The reasoner can't be used
 * after it: every later call throws this error again.
 */
export class ReasonerStratificationError extends Error {
  override readonly name = "ReasonerStratificationError";
  constructor(
    /** rule is the rule whose negated pattern turned out to be present. */
    readonly rule: string,
  ) {
    super(
      `Rule ${JSON.stringify(rule)} cannot be stratified on this data: ` +
        `what it requires to be absent follows from what it derives. ` +
        `This reasoner can't be used any more.`,
    );
  }
}

/**
 * Ground is a negated pattern under one binding: a term id when `>= 0`, else a
 * wildcard. Two equal negative numbers are one wildcard, so they must match
 * equal terms.
 */
export type Ground = readonly number[];

/** Absent is a negated pattern a firing relies on. */
export interface Absent {
  readonly relation: Relation;
  readonly args: Ground;
}

/** Candidate is a firing of a negation rule whose absences are not yet checked. */
interface Candidate {
  readonly rule: string;
  readonly head: readonly { relation: Relation; args: readonly number[] }[];
  readonly absent: readonly Absent[];
  /** because is why it fires, when tracing. */
  readonly because: Because | undefined;
}

/**
 * Present says whether some fact matches a ground pattern. It is asked in place
 * of the engine's own facts when negation is judged against another closure.
 */
export type Present = (pattern: readonly (Term | number)[]) => boolean;

const keyOf = (patterns: readonly Absent[]) =>
  patterns.map(({ relation, args }) => `${relation.name} ${args}`).join(";");

/**
 * Deferred holds the firings of negation rules until the positive rules reach a
 * fixpoint, so that what they find absent does not depend on rule or fact order.
 */
export class Deferred {
  /** #pending and #relied are keyed, so that equal firings count once. */
  #pending = new Map<string, Candidate>();
  #relied = new Map<string, Absent & { readonly rule: string }>();

  /**
   * defer queues the firing of `rule` under `binding`, unless it is blocked
   * already: facts are only added, so what is present stays present.
   */
  defer(
    rule: CompiledRule,
    binding: readonly number[],
    present: (absent: Absent) => boolean,
    tracer?: Tracer,
  ): void {
    const value = (arg: number) => {
      if (arg >= 0) return arg;
      const bound = binding[-arg - 1]!;
      return bound < 0 ? arg : bound;
    };
    const ground = ({ relation, args }: CompiledAtom) => ({
      relation,
      args: args.map(value),
    });
    const absent = rule.negated.map(ground);
    if (absent.some(present)) return;
    const head = rule.head.map(ground);
    const key = `${rule.name}\0${keyOf(head)}\0${keyOf(absent)}`;
    if (this.#pending.has(key)) return;
    const because = tracer?.firing(rule, binding, absent);
    this.#pending.set(key, { rule: rule.name, head, absent, because });
  }

  /**
   * admit empties the queue and returns the firings whose negated patterns
   * match nothing. All are judged before any of them derives a fact.
   */
  admit(present: (absent: Absent) => boolean): Candidate[] {
    const pending = [...this.#pending.values()];
    this.#pending.clear();
    const admitted = pending.filter((c) => !c.absent.some(present));
    for (const { rule, absent } of admitted) {
      for (const pattern of absent) {
        const key = `${rule}\0${keyOf([pattern])}`;
        this.#relied.set(key, { ...pattern, rule });
      }
    }
    return admitted;
  }

  /** broken names a rule that relied as absent on what now exists, if any. */
  broken(present: (absent: Absent) => boolean): string | undefined {
    return [...this.#relied.values()].find(present)?.rule;
  }
}

/**
 * matchesTerms is {@link matches} for a pattern of terms, which another engine
 * numbered; a term this one does not know matches nothing.
 */
export function matchesTerms(
  pattern: readonly (Term | number)[],
  lookup: (term: Term) => number | undefined,
  relation: Relation,
  find: (id: number) => number,
  work: (steps: number) => void,
  sameAs: number,
): boolean {
  const args: number[] = [];
  for (const arg of pattern) {
    const id = typeof arg === "number" ? arg : lookup(arg);
    if (id === undefined) return false;
    args.push(id);
  }
  return matches({ relation, args }, find, work, sameAs);
}

/** matches is `true` when a live fact of `relation` matches `args`. */
export function matches(
  { relation, args }: Absent,
  find: (id: number) => number,
  work: (steps: number) => void,
  sameAs: number,
): boolean {
  const [s, p, o] = args as [number, number, number];
  // A term is always the same as itself, which no fact states.
  if (p >= 0 && find(p) === find(sameAs)) {
    return s < 0 || o < 0 || find(s) === find(o);
  }
  let mask = 0;
  const values: number[] = [];
  for (let column = 0; column < args.length; column++) {
    if (args[column]! < 0) continue;
    mask |= 1 << column;
    values.push(find(args[column]!));
  }
  return relation.lookup(mask, values).some((fact) => {
    work(1);
    return (
      fact.diedAt === Infinity &&
      args.every((arg, column) => {
        if (arg >= 0) return find(arg) === fact.args[column];
        return fact.args[args.indexOf(arg)] === fact.args[column];
      })
    );
  });
}
