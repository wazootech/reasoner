# Agent guidelines

## Code health

Family-wide rules live in the
[wazootech workspace constitution](https://github.com/wazootech/workspace/blob/main/AGENTS.md#code-health-standards);
this repo's specifics:

- Set up with `bun install`. Before pushing, run `bun run ci` (format, lint,
  type check, tests); CI runs it on every pull request and push to `main`. Bun 1.4.5 or newer.
- `bun run mutation` finds gaps in the tests: Stryker changes the code in small ways
  and lists every change that no test notices. It runs each week
  ([`mutation.yml`](.github/workflows/mutation.yml)) and only reports. Locally, run
  one file, with its area from `stryker.config.mjs`:
  `MUTATION_AREA=engine bun run mutation --mutate src/relation.ts`.
  Some survivors behave the same as the original, so don't write a test just to raise
  the score.
- Oxlint enforces `no-explicit-any` and `ban-ts-comment` (no `@ts-ignore`), and
  `tsconfig.json` sets `strict: true`.
- `secret-scan.yml` runs gitleaks on every pull request and push to `main`;
  never commit credentials.
- Workflow actions are pinned to full commit SHAs with a version comment, Bun
  floats on `1.x`, and CI installs with `--frozen-lockfile`, so commit any
  `bun.lock` change.
- `package.json` is the manifest of the npm package. `bun run build` makes
  `dist/` with tsdown, which needs Node.js 22.18 or 24.11 and newer.
- Never bundle `@wazootech/sparql-engine`: an app must load one copy of it. The
  build fails if a package is bundled (`tsdown.config.ts`).
- `bun run check:package` packs `dist/`, installs the file in an empty project,
  and uses it on Node.js, Bun and Deno, which must all be on your PATH. Run
  `bun run build` first. It is not part of `bun run ci`; CI runs it on Linux and
  Windows. `scripts/check-package.ts` lists every exported name; update the list
  when you add or remove one.
- A merge to `main` that changes `version` publishes to npm (`publish.yml`); see
  [Releases](README.md#releases). Never run `npm publish` by hand.
- `code-health.yml` fails on a file over 120 lines of code (300 for tests);
  files that were already over it are listed there with a ceiling that only
  shrinks. A `TODO`/`FIXME` without an issue link only warns.
- `.github/CODEOWNERS` routes review to the repo owner.
