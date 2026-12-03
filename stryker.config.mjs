import process from "node:process";

// Each change runs all the unit tests, and the source gives Stryker about 3,600 changes
// to try. So it is split into areas. mutation.yml runs one job per area.
const areas = {
  datatypes: ["src/owl2rl/datatypes.ts"],
  rules: ["src/owl2rl/**/*.ts", "!src/owl2rl/datatypes.ts"],
  reasoner: ["src/reasoner.ts"],
  engine: ["src/*.ts", "!src/reasoner.ts"],
};

const mutate = areas[process.env.MUTATION_AREA];
if (!mutate) {
  throw new Error(
    `Set MUTATION_AREA to one of: ${Object.keys(areas).join(", ")}`,
  );
}

export default {
  testRunner: "command",
  commandRunner: {
    // Stryker's changed copy of the code runs slower, so the timing test can't pass.
    command:
      'bun test --bail -t "^(?!closure time stays near-linear)" test/unit/',
  },
  coverageAnalysis: "off",
  mutate,
  concurrency: 4,
  // Stryker times the tests alone, then runs four at once, which is slower. With the
  // usual limit (1.5 times), tests that were only slow counted as caught.
  timeoutFactor: 5,
  reporters: ["clear-text", "html", "json"],
  thresholds: { break: null },
};
