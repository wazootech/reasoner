// Which of a round's new facts each seed atom is offered.
import type { Equality } from "@/equality.ts";
import type { Meter } from "@/limits.ts";
import type { Seed } from "@/plan.ts";
import type { Fact, Relation } from "@/relation.ts";

/**
 * mayFire is `false` when another body atom of `seed` matches no live fact
 * at the start of the round: its relation is empty, or one of its constant
 * columns holds no live fact. Skipping is sound under semi-naive evaluation.
 * A firing's newest fact is in some round's delta, and every older premise
 * is stored by then, so the seed for that newest fact's atom sees every
 * guard non-empty and is not skipped. Only the per-column indexes every
 * relation already keeps are read, so no index is created.
 */
export function mayFire(seed: Seed, equality: Equality, meter: Meter): boolean {
  for (const atom of seed.guards) {
    if (atom.relation.size === 0) return false;
    for (let column = 0; column < atom.args.length; column++) {
      const arg = atom.args[column]!;
      if (arg < 0) continue;
      const facts = atom.relation.column(column, equality.find(arg));
      const live = facts.findIndex((fact) => fact.diedAt === Infinity);
      meter.work(live === -1 ? facts.length : live);
      if (live === -1) return false;
    }
  }
  return true;
}

/** seedFacts returns the delta facts `seed` can match, grouping on demand. */
export function seedFacts(
  delta: Map<Relation, Fact[]>,
  grouped: Map<Relation, Map<number, Fact[]>[]>,
  seed: Seed,
  equality: Equality,
  meter: Meter,
): readonly Fact[] | undefined {
  const relation = seed.atom.relation;
  const facts = delta.get(relation);
  if (facts === undefined || seed.keyColumn < 0) return facts;
  let columns = grouped.get(relation);
  if (columns === undefined) {
    columns = [];
    grouped.set(relation, columns);
  }
  let groups = columns[seed.keyColumn];
  if (groups === undefined) {
    groups = new Map();
    meter.work(facts.length);
    for (const fact of facts) {
      const id = fact.args[seed.keyColumn]!;
      const group = groups.get(id);
      if (group === undefined) groups.set(id, [fact]);
      else group.push(fact);
    }
    columns[seed.keyColumn] = groups;
  }
  return groups.get(equality.find(seed.atom.args[seed.keyColumn]!));
}
