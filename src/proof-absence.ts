import type { Term } from "@rdfjs/types";
import { OWL } from "@/owl2rl/vocabulary.ts";
import type { Sameness } from "@/proof-sameness.ts";
import { Variable } from "@/rule.ts";

/**
 * presence returns a test for whether some triple of `triples` matches a
 * pattern, where each {@link Variable} is a wildcard. It indexes the triples by
 * the columns patterns fix, so ask it only once `sameness` has learned all.
 */
export function presence(
  triples: readonly (readonly Term[])[],
  sameness: Sameness,
): (pattern: readonly (Term | Variable)[]) => boolean {
  const canonical = (term: Term) => sameness.members(sameness.id(term))[0]!;
  const rows = triples.map((triple) => triple.map(canonical));
  const sameAs = canonical(OWL.sameAs);
  const indexes = new Map<string, Map<string, number[][]>>();
  return (pattern) => {
    const ids = pattern.map((arg) =>
      arg instanceof Variable ? undefined : canonical(arg),
    );
    const [s, p, o] = ids;
    // A term is the same as itself, which no triple states.
    if (p === sameAs && (s === undefined || o === undefined || s === o)) {
      return true;
    }
    const columns = [0, 1, 2].filter((column) => ids[column] !== undefined);
    let index = indexes.get(String(columns));
    if (index === undefined) {
      index = new Map();
      indexes.set(String(columns), index);
      for (const row of rows) {
        const key = String(columns.map((column) => row[column]));
        const found = index.get(key);
        if (found === undefined) index.set(key, [row]);
        else found.push(row);
      }
    }
    const candidates = index.get(String(columns.map((c) => ids[c]))) ?? [];
    return candidates.some((row) =>
      pattern.every(
        (arg, column) =>
          !(arg instanceof Variable) ||
          row[column] === row[pattern.indexOf(arg)],
      ),
    );
  };
}
