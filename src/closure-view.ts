import type { Term } from "@rdfjs/types";
import { termKey } from "@wazootech/sparql-engine/term";
import { isSkolemTerm } from "@/owl2rl/rules.ts";
import { OWL, RDF } from "@/owl2rl/vocabulary.ts";

/**
 * ClosureView chooses which entailed triples a closure lists.
 *
 * - `"complete"` lists every entailed triple.
 * - `"application"` leaves out the triples a graph store has no use for, as
 *   the Wiki's previous engine did: triples with a literal subject, reflexive
 *   `owl:sameAs`, triples naming a complement-class skolem, and `rdf:type`
 *   triples whose class is a blank node (an anonymous restriction). The
 *   reasoning behind them still happens; only the listing omits them.
 */
export type ClosureView = "complete" | "application";

/**
 * TripleKeys numbers the text of each term it sees, so that the maps keyed by
 * triples hold short keys instead of a copy of every term's text.
 */
export class TripleKeys {
  readonly #ids = new Map<string, number>();

  /** of is the key that two equal triples share, and no other triple has. */
  of(s: Term, p: Term, o: Term): string {
    return `${this.id(s)} ${this.id(p)} ${this.id(o)}`;
  }

  /** id is the number of `term`'s text. */
  id(term: Term): number {
    const text = termKey(term);
    let id = this.#ids.get(text);
    if (id === undefined) {
      id = this.#ids.size;
      this.#ids.set(text, id);
    }
    return id;
  }
}

/**
 * shown is `true` when the closure view lists the triple. It compares terms by
 * their parts, not with `equals`, so terms built by hand work too.
 */
export function shown(s: Term, p: Term, o: Term, view: ClosureView): boolean {
  if (p.termType !== "NamedNode") return false;
  if (view === "complete") return true;
  if (s.termType === "Literal") return false;
  if (p.value === OWL.sameAs.value && termKey(s) === termKey(o)) return false;
  if (isSkolemTerm(s) || isSkolemTerm(p) || isSkolemTerm(o)) return false;
  return !(p.value === RDF.type.value && o.termType === "BlankNode");
}
