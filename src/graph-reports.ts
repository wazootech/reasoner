import type { GraphsAlone } from "@/graphs-alone.ts";
import {
  type Asserted,
  type CoreInconsistency,
  DERIVED_GRAPH,
  type Inconsistency,
} from "@/reasoner-types.ts";

/**
 * graphReports names the graph each inconsistency is in: each graph whose own
 * closure has it, else the derived graph.
 */
export function graphReports(
  all: readonly CoreInconsistency[],
  graphs: ReadonlyMap<string, Asserted>,
  alone: GraphsAlone<Asserted>,
  key: (report: CoreInconsistency) => string,
): Inconsistency[] {
  const reports: Inconsistency[] = [];
  const known = new Set<string>();
  alone.listing(graphs);
  for (const [name, { graph }] of graphs) {
    for (const report of alone.of(name, graphs).inconsistencies) {
      known.add(key(report));
      reports.push({ ...report, graph });
    }
  }
  for (const report of all) {
    if (!known.has(key(report))) {
      reports.push({ ...report, graph: DERIVED_GRAPH });
    }
  }
  return reports;
}
