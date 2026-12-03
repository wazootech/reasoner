export default {
  testRunner: "command",
  commandRunner: {
    // Stryker's changed copy of the code runs slower, so the timing test can't pass.
    command:
      'bun test --bail -t "^(?!closure time stays near-linear)" test/unit/',
  },
  coverageAnalysis: "off",
  mutate: ["src/**/*.ts"],
  // This turns `i += size` into `i -= size`. A loop that fills a list then never ends, and
  // can use up the machine's memory before the time limit stops it.
  mutator: { excludedMutations: ["AssignmentOperator"] },
  concurrency: 2,
  // Two test runs go at once, which is slower than the one Stryker times first. With
  // the usual limit (1.5 times), tests that were only slow counted as caught.
  timeoutFactor: 5,
  reporters: ["clear-text", "html"],
  thresholds: { break: null },
};
