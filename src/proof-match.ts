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
  const context = (chosen: number, renamed: boolean): BuiltinContext => ({
    // A premise may use another name than the engine judged a filter by.
    term: (id) =>
      sameness.terms.term(renamed && sameness.same(id, chosen) ? chosen : id),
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
    const members = choices.size > 0 ? [...choices] : [0];
    return [false, true].some((renamed) =>
      members.some((member) => {
        for (const outputs of builtin.run(inputs, context(member, renamed))) {
          const next = unify(builtin.outputs, outputs, found, sameness);
          if (next !== undefined && solve(others, next)) return true;
        }
        return false;
      }),
    );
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
  return negated.every((atom, i) => {
    // closure() lists no triple with such a predicate, so none can be ruled out.
    const predicate = atom.args[1];
    if (atom.relation === "triple" && !(predicate instanceof Variable)) {
      if (predicate!.termType !== "NamedNode") return false;
    }
    const pattern = step.absent[i]!;
    if (pattern.length !== atom.args.length) return false;
    // Variables the body leaves open and the listed wildcards pair off one to
    // one: a wildcard used twice would check less than the rule asks.
    const wildcards = new Map<Variable, Variable>();
    const used = new Map<Variable, Variable>();
    return atom.args.every((arg, column) => {
      const listed = pattern[column]!;
      const wanted =
        arg instanceof Variable ? bound.get(arg) : sameness.id(arg);
      if (wanted !== undefined) {
        return (
          !(listed instanceof Variable) &&
          sameness.same(wanted, sameness.id(listed))
        );
      }
      const open = arg as Variable;
      if (!(listed instanceof Variable)) return false;
      if ((wildcards.get(open) ?? listed) !== listed) return false;
      if ((used.get(listed) ?? open) !== open) return false;
      wildcards.set(open, listed);
      used.set(listed, open);
      return true;
    });
  });
}
