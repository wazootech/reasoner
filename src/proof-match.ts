import type { Term } from "@rdfjs/types";
import { OWL } from "@/owl2rl/vocabulary.ts";
import type { ProofFact, ProofStep } from "@/proof.ts";
import type { Sameness } from "@/proof-sameness.ts";
import {
  type AtomPattern,
  type BuiltinContext,
  type BuiltinPattern,
  type Rule,
  type RuleArgument,
  Variable,
} from "@/rule.ts";

type Bound = Map<Variable, number>;

/** unify binds `args` to `ids`, or returns `undefined` if they don't match. */
function unify(
  args: readonly RuleArgument[],
  ids: readonly number[],
  bound: Bound,
  sameness: Sameness,
): Bound | undefined {
  if (args.length !== ids.length) return undefined;
  const next = new Map(bound);
  for (const [i, arg] of args.entries()) {
    let known: number | undefined;
    if (arg instanceof Variable) {
      known = next.get(arg);
      if (known === undefined) next.set(arg, ids[i]!);
    } else known = sameness.id(arg);
    if (known !== undefined && !sameness.same(known, ids[i]!)) return undefined;
  }
  return next;
}

/**
 * matchRule returns why `step` is not an instance of `rule` over `premises`,
 * or `undefined` when it is one.
 */
export function matchRule(
  rule: Rule,
  premises: readonly ProofFact[],
  step: ProofStep,
  sameness: Sameness,
): string | undefined {
  const atoms = rule.body.filter((p): p is AtomPattern => p.kind === "atom");
  if (atoms.length !== premises.length) return "wrong number of premises";
  const ids = ({ terms }: ProofFact) => terms.map((t) => sameness.id(t));
  let bound: Bound = new Map();
  for (const [i, atom] of atoms.entries()) {
    const next =
      atom.relation === premises[i]!.relation
        ? unify(atom.args, ids(premises[i]!), bound, sameness)
        : undefined;
    if (next === undefined) return `premise ${i + 1} does not match the rule`;
    bound = next;
  }
  // A builtin that mints a term names it after its class's representative,
  // which may be any member: each one gives a term for the same thing.
  const context = (chosen: number): BuiltinContext => ({
    term: (id) => sameness.terms.term(id),
    id: (term) => sameness.id(term),
    find: (id) =>
      sameness.same(id, chosen) ? chosen : sameness.members(id)[0]!,
    members: (id) => sameness.members(id),
    work: () => {},
  });
  const conclude = (found: Bound): boolean =>
    rule.head.some(
      (head) =>
        head.relation === step.conclusion.relation &&
        unify(head.args, ids(step.conclusion), found, sameness) !== undefined,
    ) && absentAsRequired(rule, step, found, sameness);
  const solve = (rest: BuiltinPattern[], found: Bound): boolean => {
    const builtin = rest.find((b) => b.inputs.every((v) => found.has(v)));
    if (builtin === undefined) return rest.length === 0 && conclude(found);
    const others = rest.filter((b) => b !== builtin);
    const inputs = builtin.inputs.map((v) => found.get(v)!);
    const choices = new Set(inputs.flatMap((id) => sameness.members(id)));
    for (const chosen of choices.size > 0 ? choices : [0]) {
      for (const outputs of builtin.run(inputs, context(chosen))) {
        const next = unify(builtin.outputs, outputs, found, sameness);
        if (next !== undefined && solve(others, next)) return true;
      }
    }
    return false;
  };
  const builtins = rule.body.filter((p) => p.kind === "builtin");
  return solve(builtins, bound)
    ? undefined
    : "conclusion does not follow from the premises";
}

/** absentAsRequired checks that the step lists every negated pattern. */
function absentAsRequired(
  rule: Rule,
  step: ProofStep,
  bound: Bound,
  sameness: Sameness,
): boolean {
  const negated = rule.negated ?? [];
  if (negated.length !== step.absent.length) return false;
  return negated.every((atom, i) =>
    atom.args.every((arg, column) => {
      const listed = step.absent[i]![column]!;
      const wanted =
        arg instanceof Variable ? bound.get(arg) : sameness.id(arg);
      // Only a variable the body leaves open may stay a wildcard.
      if (wanted === undefined) return listed instanceof Variable;
      return (
        !(listed instanceof Variable) &&
        sameness.same(wanted, sameness.id(listed))
      );
    }),
  );
}

/** triplePresent is `true` when some triple matches `pattern`. */
export function triplePresent(
  pattern: readonly (Term | Variable)[],
  triples: readonly (readonly Term[])[],
  sameness: Sameness,
): boolean {
  const [s, p, o] = pattern as [Term, Term, Term];
  const isSameAs =
    !(p instanceof Variable) &&
    sameness.same(sameness.id(p), sameness.id(OWL.sameAs));
  // A term is the same as itself, which no triple states.
  if (isSameAs && (s instanceof Variable || o instanceof Variable)) return true;
  if (isSameAs && sameness.same(sameness.id(s), sameness.id(o))) return true;
  return triples.some((triple) => {
    const wildcards = new Map<Variable, number>();
    return pattern.every((arg, column) => {
      const found = sameness.id(triple[column]!);
      if (!(arg instanceof Variable)) {
        return sameness.same(sameness.id(arg), found);
      }
      const known = wildcards.get(arg);
      if (known === undefined) wildcards.set(arg, found);
      return known === undefined || sameness.same(known, found);
    });
  });
}
