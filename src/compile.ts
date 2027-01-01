import type { Term } from "@rdfjs/types";
import {
  type CompiledAtom,
  type CompiledRule,
  type CompiledStep,
  plan,
  type Seed,
  variablesOf,
} from "@/plan.ts";
import type { Relation } from "@/relation.ts";
import { type AtomPattern, type Rule, Variable } from "@/rule.ts";

/** compile lowers `rule` onto relations, term ids and a join plan per seed. */
export function compile(
  rule: Rule,
  relationOf: (name: string) => Relation,
  constantOf: (term: Term) => number,
  stratum: number,
): CompiledRule {
  const slots = new Map<Variable, number>();
  const slot = (variable: Variable): number => {
    let index = slots.get(variable);
    if (index === undefined) {
      index = slots.size;
      slots.set(variable, index);
    }
    return index;
  };
  const compileAtom = (pattern: AtomPattern): CompiledAtom => {
    const relation = relationOf(pattern.relation);
    if (pattern.args.length !== relation.arity) {
      throw new Error(
        `Rule ${rule.name}: ${pattern.relation} takes ${relation.arity} arguments`,
      );
    }
    return {
      kind: "atom",
      relation,
      args: pattern.args.map((arg) =>
        arg instanceof Variable ? -slot(arg) - 1 : constantOf(arg),
      ),
    };
  };
  const body: CompiledStep[] = rule.body.map((pattern) =>
    pattern.kind === "atom"
      ? compileAtom(pattern)
      : {
          kind: "builtin",
          name: pattern.name,
          inputs: pattern.inputs.map(slot),
          outputs: pattern.outputs.map(slot),
          run: pattern.run,
        },
  );
  const head = rule.head.map(compileAtom);
  // After the body, so a variable only they use keeps a slot nothing binds.
  const negated = (rule.negated ?? []).map(compileAtom);
  const atoms = body.filter(
    (step): step is CompiledAtom => step.kind === "atom",
  );
  if (atoms.length === 0) {
    throw new Error(`Rule ${rule.name} has no body atom to seed from`);
  }
  const seeds = atoms.map((seed): Seed => {
    const constants = seed.args.flatMap((arg, column) =>
      arg >= 0 ? [column] : [],
    );
    return {
      atom: seed,
      plan: plan(
        rule.name,
        seed,
        body.filter((step) => step !== seed),
      ),
      keyColumn: constants.includes(1) ? 1 : (constants[0] ?? -1),
      guards: atoms.filter((atom) => atom !== seed),
    };
  });
  const bodyVariables = new Set<number>();
  for (const step of body) {
    for (const variable of variablesOf(step)) bodyVariables.add(variable);
  }
  for (const atom of head) {
    for (const arg of atom.args) {
      if (arg < 0 && !bodyVariables.has(-arg - 1)) {
        throw new Error(`Rule ${rule.name}: a head variable is unbound`);
      }
    }
  }
  return {
    name: rule.name,
    slots: slots.size,
    head,
    negated,
    atoms,
    stratum,
    seeds,
  };
}
