import { defineConfig } from "tsdown";

// Nothing is bundled. An app must load one copy of `sparql-engine`, because the
// blank nodes of two copies can collide. The build fails if a package gets
// bundled, or if the output imports a package that is not listed here.
// `@rdfjs/types` has only types, so only `index.d.ts` imports it.
export default defineConfig({
  entry: { index: "src/mod.ts" },
  format: "esm",
  platform: "neutral",
  target: "es2022",
  dts: true,
  outExtensions: () => ({ js: ".js", dts: ".d.ts" }),
  deps: {
    onlyBundle: [],
    onlyImport: ["@rdfjs/types", "@wazootech/sparql-engine"],
  },
});
