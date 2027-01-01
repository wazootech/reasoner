import type { NamedNode, Quad, Term } from "@rdfjs/types";
import { dataFactory } from "@wazootech/sparql-engine/term";
import type { CustomRule } from "@/custom-rule.ts";
import type { ReasonerLimits } from "@/limits.ts";

/**
 * Triple is the part of a quad the reasoner reads. The optional `graph` names
 * the graph the triple is asserted in (the default graph when absent); see
 * {@link GraphMode}.
 */
export type Triple = Pick<Quad, "subject" | "predicate" | "object"> & {
  readonly graph?: Term;
};

/** RetractOptions tune {@link Core.retract}. */
export interface RetractOptions {
  /**
   * maxScope is how many asserted triples the connected component of a
   * retraction may hold before `retract` recomputes the whole closure instead
   * of just that component. Defaults to 50,000.
   */
  readonly maxScope?: number;
}

/** Inconsistency is one violated OWL 2 RL `false` rule. */
export interface Inconsistency {
  /** rule is the OWL 2 RL rule name, such as `cax-dw`. */
  readonly rule: string;
  /** terms are the terms the rule matched, in the rule's order. */
  readonly terms: readonly Term[];
  /**
   * graph is the graph whose own closure violates the rule, or
   * {@link DERIVED_GRAPH} when only a combination of graphs does. It is the
   * default graph in `"union"` mode and when only the default graph is used.
   */
  readonly graph: Term;
}

/**
 * DERIVED_GRAPH is the graph a triple lands in when it is entailed only by a
 * combination of graphs: no single graph entails it on its own. Before 0.5.0 it
 * was `https://wazoo.dev/ns/reasoner#derived`.
 */
export const DERIVED_GRAPH: NamedNode = dataFactory.namedNode(
  "https://schema.wazoo.dev/DerivedGraph",
);

/**
 * GraphMode chooses how a {@link Reasoner} treats the graph term of a quad.
 *
 * - `"per-graph"` (the default) keeps graphs apart. The closure lists each
 *   entailed triple in the graphs whose own closure entails it. A triple that
 *   is entailed only by premises from several graphs goes in
 *   {@link DERIVED_GRAPH}. Triples entailed by no premise at all (the axiomatic
 *   triples) are in the default graph. Entailment itself still sees every
 *   graph, so cross-graph consequences are found and nothing is lost; the
 *   graphs only decide where each triple is listed.
 * - `"union"` merges every graph into one closure, as if the graph term were
 *   ignored, and lists it all in the default graph.
 *
 * Callers that use only the default graph get the same closure in both modes.
 */
export type GraphMode = "per-graph" | "union";

/** ReasonerOptions configure a {@link Reasoner}. */
export interface ReasonerOptions {
  /** graphs is the {@link GraphMode}. Defaults to `"per-graph"`. */
  readonly graphs?: GraphMode;
  /** rules are custom rules to evaluate alongside the OWL 2 RL rules. */
  readonly rules?: readonly CustomRule[];
  /** limits bound what the reasoner may use. There are none by default. */
  readonly limits?: ReasonerLimits;
  /**
   * trace records why each fact holds, for {@link Reasoner.explain}. It takes
   * memory for every fact, and `retract` then recomputes the whole closure.
   */
  readonly trace?: boolean;
}

/** CoreInconsistency is an inconsistency before its graph is known. */
export type CoreInconsistency = Omit<Inconsistency, "graph">;

/** Asserted is one graph and the triples asserted in it. */
export interface Asserted {
  readonly graph: Term;
  readonly triples: Map<string, Triple>;
}
