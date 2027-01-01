import type { Relation } from "@/relation.ts";
import type { BuiltinPattern } from "@/rule.ts";

/**
 * A compiled argument: a term id when `>= 0`, else variable slot `-arg - 1`.
 */
type CompiledArgument = number;

export interface CompiledAtom {
  readonly kind: "atom";
  readonly relation: Relation;
  readonly args: readonly CompiledArgument[];
}

export interface CompiledBuiltin {
  readonly kind: "builtin";
  readonly name: string;
  readonly inputs: readonly number[];
  readonly outputs: readonly number[];
  readonly run: BuiltinPattern["run"];
}

export type CompiledStep = CompiledAtom | CompiledBuiltin;

export interface CompiledRule {
  readonly name: string;
  readonly slots: number;
  readonly head: readonly CompiledAtom[];
  readonly negated: readonly CompiledAtom[];
  /** atoms are the body atoms, in the rule's order. */
  readonly atoms: readonly CompiledAtom[];
  /** stratum is 0 for a rule that always runs; see `stratify`. */
  readonly stratum: number;
  /** plans[i] joins the rest of the body after seeding body atom `atoms[i]`. */
  readonly seeds: readonly Seed[];
}

export interface Seed {
  readonly atom: CompiledAtom;
  readonly plan: readonly CompiledStep[];
  /**
   * keyColumn is a column the seed atom fixes to a constant (its predicate,
   * when it has one), or -1. A round only offers the seed the delta facts
   * that hold that constant there.
   */
  readonly keyColumn: number;
  /** guards are the other body atoms, each of which a firing must match. */
  readonly guards: readonly CompiledAtom[];
}

/** variablesOf lists the variable slots `step` reads or binds. */
export function variablesOf(step: CompiledStep): number[] {
  if (step.kind === "builtin") return [...step.inputs, ...step.outputs];
  return step.args.filter((arg) => arg < 0).map((arg) => -arg - 1);
}

/**
 * plan orders the remaining body after a seed: a builtin as soon as its
 * inputs are bound, otherwise the atom with the most bound columns (ties keep
 * the rule's written order, so rules list their schema atoms first).
 */
export function plan(
  name: string,
  seed: CompiledAtom,
  rest: CompiledStep[],
): CompiledStep[] {
  const bound = new Set(variablesOf(seed));
  const ordered: CompiledStep[] = [];
  const remaining = rest.slice();
  while (remaining.length > 0) {
    let chosen = remaining.findIndex(
      (step) =>
        step.kind === "builtin" &&
        step.inputs.every((input) => bound.has(input)),
    );
    if (chosen === -1) {
      let best = -1;
      for (let index = 0; index < remaining.length; index++) {
        const step = remaining[index]!;
        if (step.kind !== "atom") continue;
        const score = step.args.filter(
          (arg) => arg >= 0 || bound.has(-arg - 1),
        ).length;
        if (score > best) {
          best = score;
          chosen = index;
        }
      }
    }
    if (chosen === -1) {
      throw new Error(`Rule ${name}: a builtin's inputs are never bound`);
    }
    const [step] = remaining.splice(chosen, 1);
    ordered.push(step!);
    for (const variable of variablesOf(step!)) bound.add(variable);
  }
  return ordered;
}
