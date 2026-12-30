import type { CompiledAtom, CompiledRule } from "@/plan.ts";
import type { Fact, Relation } from "@/relation.ts";

/** Grounded is a relation and term ids; a negative id is a wildcard. */
export interface Grounded {
  readonly relation: Relation;
  readonly args: readonly number[];
}

/** Because is why a fact is about to be stored. */
export interface Because {
  readonly rule: string;
  readonly premises: readonly Step[];
  readonly absent: readonly Grounded[];
  /** involved are the ids the rule bound or names, for their sameAs links. */
  readonly involved: readonly number[];
}

/** Step is the first derivation found for a fact. */
export interface Step extends Because, Grounded {
  /** seq orders steps: a step only rests on steps with a lower one. */
  readonly seq: number;
}

const GIVEN: Because = {
  rule: "asserted",
  premises: [],
  absent: [],
  involved: [],
};

/**
 * Tracer records why each fact holds. An engine has one only when tracing was
 * asked for.
 */
export class Tracer {
  #seq = 0;
  #steps = new Map<Fact, Step>();
  /** #matched is the fact each body atom of the running join matched. */
  #matched = new Map<CompiledAtom, Fact>();
  /** #links are the steps that made two terms the same. */
  #links = new Map<number, [number, Step][]>();

  match(atom: CompiledAtom, fact: Fact): void {
    this.#matched.set(atom, fact);
  }

  /** firing is why `rule` fires under `binding`, given its matched facts. */
  firing(
    rule: CompiledRule,
    binding: readonly number[],
    absent: readonly Grounded[],
  ): Because {
    const constants = [...rule.atoms, ...rule.head].flatMap((atom) =>
      atom.args.filter((arg) => arg >= 0),
    );
    return {
      rule: rule.name,
      premises: rule.atoms.map((atom) => this.step(this.#matched.get(atom)!)),
      absent,
      involved: [...binding.filter((id) => id >= 0), ...constants],
    };
  }

  /** renamed is why a fact holds under a merged term's new name. */
  renamed(fact: Fact): Because {
    const premises = [this.step(fact)];
    return { rule: "same-as", premises, absent: [], involved: fact.args };
  }

  /** step returns why `fact` holds. */
  step(fact: Fact): Step {
    return this.#steps.get(fact)!;
  }

  /** note builds the step for `fact`'s args, without recording it. */
  note(
    { relation, args }: Grounded,
    because: Because | undefined = GIVEN,
  ): Step {
    return { ...because, relation, args, seq: ++this.#seq };
  }

  /** stored records that `step` is why `fact` holds. */
  stored(fact: Fact, step: Step): void {
    this.#steps.set(fact, step);
  }

  /** linked records that `step` made `left` and `right` the same. */
  linked(left: number, right: number, step: Step): void {
    for (const [from, to] of [
      [left, right],
      [right, left],
    ] as const) {
      const links = this.#links.get(from);
      if (links === undefined) this.#links.set(from, [[to, step]]);
      else links.push([to, step]);
    }
  }

  /** purge forgets the links of terms whose classes were split again. */
  purge(ids: ReadonlySet<number>): void {
    for (const id of ids) this.#links.delete(id);
  }

  /**
   * proof returns `root` and every step it rests on, in an order where each
   * comes after what it uses, including what made any of its terms the same.
   */
  proof(root: Step): Step[] {
    const found = new Set<Step>([root]);
    for (const step of found) {
      for (const premise of step.premises) found.add(premise);
      const terms = new Set([...step.args, ...step.involved]);
      for (const { args } of step.premises) for (const a of args) terms.add(a);
      // Iterating a set visits what is added during the loop.
      for (const term of terms) {
        for (const [other, link] of this.#links.get(term) ?? []) {
          if (link.seq >= step.seq) continue;
          terms.add(other);
          found.add(link);
        }
      }
    }
    return [...found].sort((a, b) => a.seq - b.seq);
  }
}
