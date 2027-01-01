import type { Term } from "@rdfjs/types";
import { OWL } from "@/owl2rl/vocabulary.ts";
import type { ProofFact } from "@/proof.ts";
import { TermDictionary } from "@/term-dictionary.ts";

/**
 * Sameness is the checker's own record of which terms a proof has shown to be
 * the same.
 */
export class Sameness {
  readonly terms: TermDictionary = new TermDictionary();
  #classes = new Map<number, number[]>();

  id(term: Term): number {
    return this.terms.id(term);
  }

  members(id: number): readonly number[] {
    return this.#classes.get(id) ?? [id];
  }

  /** same is `true` when two ids are one term, or were shown to be. */
  same(a: number, b: number): boolean {
    return a === b || this.members(a).includes(b);
  }

  alike(a: readonly Term[], b: readonly Term[]): boolean {
    return (
      a.length === b.length &&
      a.every((term, i) => this.same(this.id(term), this.id(b[i]!)))
    );
  }

  /** learn merges the two terms of a verified `owl:sameAs` conclusion. */
  learn({ relation, terms }: ProofFact): void {
    if (relation !== "triple") return;
    const [s, p, o] = terms.map((term) => this.id(term)) as [
      number,
      number,
      number,
    ];
    if (!this.same(p, this.id(OWL.sameAs)) || this.same(s, o)) return;
    const merged = [...this.members(s), ...this.members(o)];
    for (const member of merged) this.#classes.set(member, merged);
  }
}
