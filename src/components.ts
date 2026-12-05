import type { Term } from "@rdfjs/types";
import type { TripleKeys } from "@/closure-view.ts";
import { connectors, isInstance } from "@/connectors.ts";

type Triple = readonly [Term, Term, Term];

/**
 * Components index asserted triples by connected component: a union-find over
 * their non-vocabulary terms, and, per root, the keys of the triples in that
 * component. A retraction does not split a component here, so an index can only
 * be coarser than the truth until {@link Components.reindex} splits it again.
 */
export class Components {
  readonly #keys: TripleKeys;
  readonly #parent = new Map<number, number>();
  readonly #owned = new Map<number, Set<string>>();

  constructor(keys: TripleKeys) {
    this.#keys = keys;
  }

  /** has is `true` when `term` connects asserted triples. */
  has(term: Term): boolean {
    return this.#parent.has(this.#keys.id(term));
  }

  /** link files the asserted triple under the component of its terms. */
  link(key: string, triple: readonly Term[]): void {
    const nodes = this.#nodes(triple);
    if (nodes.length === 0) return;
    for (const node of nodes) {
      if (!this.#parent.has(node)) {
        this.#parent.set(node, node);
        this.#owned.set(node, new Set());
      }
    }
    let root = this.#find(nodes[0]!);
    for (let i = 1; i < nodes.length; i++) {
      let other = this.#find(nodes[i]!);
      if (other === root) continue;
      if (this.#owned.get(other)!.size > this.#owned.get(root)!.size) {
        [root, other] = [other, root];
      }
      const into = this.#owned.get(root)!;
      for (const owned of this.#owned.get(other)!) into.add(owned);
      this.#owned.delete(other);
      this.#parent.set(other, root);
    }
    this.#owned.get(root)!.add(key);
  }

  /**
   * of returns the keys of the asserted triples connected to `gone`, or
   * `undefined` when `gone` touches only vocabulary terms or holds schema.
   */
  of(gone: ReadonlyMap<string, Triple>): Set<string> | undefined {
    for (const triple of gone.values()) {
      if (!isInstance(triple)) return undefined;
    }
    const scope = this.#scope(gone);
    return scope.size === 0 ? undefined : scope;
  }

  /**
   * reindex drops the triples of `gone`, which `asserted` no longer holds, and
   * splits the components they touched again, so they do not stay merged for
   * good. Call it on every retraction, schema too, or a later one finds a key
   * whose triple is in neither map.
   */
  reindex(
    asserted: ReadonlyMap<string, Triple>,
    gone: ReadonlyMap<string, Triple>,
  ): void {
    const scope = this.#scope(gone);
    const nodes = new Set<number>();
    for (const key of scope) {
      const triple = asserted.get(key) ?? gone.get(key)!;
      for (const node of this.#nodes(triple)) nodes.add(node);
    }
    for (const node of nodes) this.#owned.delete(this.#find(node));
    for (const node of nodes) this.#parent.delete(node);
    for (const key of scope) {
      const kept = asserted.get(key);
      if (kept !== undefined) this.link(key, kept);
    }
  }

  /** #scope is the keys of the components the instance triples of `gone` touch. */
  #scope(gone: ReadonlyMap<string, Triple>): Set<string> {
    const roots = new Set<number>();
    for (const triple of gone.values()) {
      const [first] = this.#nodes(triple);
      if (first !== undefined) roots.add(this.#find(first));
    }
    const scope = new Set<string>();
    for (const root of roots) {
      for (const key of this.#owned.get(root)!) scope.add(key);
    }
    return scope;
  }

  /** nodes are the terms of a triple that connect components. */
  #nodes(triple: readonly Term[]): number[] {
    return connectors(triple).map((term) => this.#keys.id(term));
  }

  #find(node: number): number {
    let root = node;
    while (this.#parent.get(root) !== root) root = this.#parent.get(root)!;
    while (this.#parent.get(node) !== root) {
      const next = this.#parent.get(node)!;
      this.#parent.set(node, root);
      node = next;
    }
    return root;
  }
}
