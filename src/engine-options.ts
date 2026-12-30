import type { Term } from "@rdfjs/types";
import type { ReasonerLimits } from "@/limits.ts";
import type { Present } from "@/negation.ts";
import type { Rule } from "@/rule.ts";

/** EngineOptions configure the relation that carries `owl:sameAs`. */
export interface EngineOptions {
  /** equalityRelation is the arity-3 relation whose sameAs facts merge terms. */
  readonly equalityRelation: string;
  /** sameAs is the predicate that states two terms are equal. */
  readonly sameAs: Term;
  /** relations declares each relation the rules use, with its arity. */
  readonly relations: Readonly<Record<string, number>>;
  /**
   * contentTerm marks terms (literals, say) whose joining an equality class
   * changes what rules read from it. When a class absorbs one, the facts of
   * the surviving representative are re-seeded, as renamed facts are.
   */
  readonly contentTerm?: (term: Term) => boolean;
  /**
   * limits bound what the engine may use. Facts given to {@link Engine.add}
   * don't count as derived. The engine can't be used once it reached one.
   */
  readonly limits?: ReasonerLimits;
  /**
   * present, when given, judges negated patterns in place of the engine's own
   * facts, so one graph can be reasoned about with absence taken over all.
   */
  readonly present?: Present;
  /**
   * strata orders the rules with negation, and defaults to `stratify` over all
   * rules. A rule it leaves out is in stratum 0, or 1 if it has negation. Rules that can derive any
   * triple, as the OWL 2 RL rules can, must be left out of it.
   */
  readonly strata?: ReadonlyMap<Rule, number>;
  /**
   * trace records why each fact holds, for {@link Engine.explain}. It takes
   * memory for every fact, and nothing when off.
   */
  readonly trace?: boolean;
}

/** EngineStatistics summarize the work of the runs so far. */
export interface EngineStatistics {
  rounds: number;
  derivations: number;
  merges: number;
}
