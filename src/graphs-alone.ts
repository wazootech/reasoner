import type { Inconsistency } from "@/reasoner.ts";
import type { Meter } from "@/limits.ts";

/** KEY_SIZE is about how long a key is. */
const KEY_SIZE = 20;

/** Alone is what one graph entails when it is taken alone. */
export interface Alone {
  /** keys are its triples, without the axiomatic ones it does not assert. */
  readonly keys: readonly string[];
  readonly inconsistencies: readonly Omit<Inconsistency, "graph">[];
}

/**
 * GraphsAlone takes each graph alone, to find out which graphs list a triple. It
 * computes a graph again only when its triples changed.
 */
export class GraphsAlone<Graph> {
  readonly #compute: (graph: Graph) => Alone;
  readonly #meter: Meter;
  readonly #known = new Map<string, Alone>();
  #lists: Map<string, string[]> | undefined;

  constructor(meter: Meter, compute: (graph: Graph) => Alone) {
    this.#meter = meter;
    this.#compute = compute;
  }

  /** forget drops what is known about one graph, or about all of them. */
  forget(key?: string): void {
    if (key === undefined) this.#known.clear();
    else this.#known.delete(key);
    this.#lists = undefined;
  }

  /** of returns what one of `graphs` entails alone. */
  of(key: string, graphs: ReadonlyMap<string, Graph>): Alone {
    let alone = this.#known.get(key);
    if (alone === undefined) {
      alone = this.#compute(graphs.get(key)!);
      this.#known.set(key, alone);
    }
    return alone;
  }

  /** listing returns the keys of the graphs that list each triple. */
  listing(graphs: ReadonlyMap<string, Graph>): Map<string, string[]> {
    if (this.#lists !== undefined) return this.#lists;
    const lists = new Map<string, string[]>();
    const list = this.#meter.list();
    for (const graph of graphs.keys()) {
      const alone = this.of(graph, graphs);
      for (const key of alone.keys) {
        list(KEY_SIZE);
        const listedIn = lists.get(key);
        if (listedIn === undefined) lists.set(key, [graph]);
        else listedIn.push(graph);
      }
      for (const { terms } of alone.inconsistencies) list(terms.length);
    }
    return (this.#lists = lists);
  }
}
