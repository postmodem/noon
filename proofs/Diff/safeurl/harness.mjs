// The JavaScript side of the `SafeUrl` 3-way differential test, over
// `runtime/core.mjs::safeUrl`. Prints, per encoded line, `<image> <link>`.
//
//   node harness.mjs RUNTIME_CORE_MJS CORPUS
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const [core, corpus] = process.argv.slice(2);
if (core === undefined || corpus === undefined) {
  console.error("usage: node harness.mjs RUNTIME_CORE_MJS CORPUS");
  process.exit(2);
}
const { safeUrl } = await import(pathToFileURL(path.resolve(core)).href);

// Sanity-check non-string inputs and unknown kinds.
for (const bad of [null, undefined, 0, 42, {}, [], true]) {
  if (safeUrl(bad, "image") !== false || safeUrl(bad, "link") !== false) {
    console.error(`safeUrl accepted non-string input: ${String(bad)}`);
    process.exit(1);
  }
}
if (safeUrl("https://a.example", "other") !== false) {
  console.error("safeUrl accepted unknown kind");
  process.exit(1);
}

const out = [];
const flush = () => {
  if (out.length > 0) fs.writeSync(1, out.join("\n") + "\n");
  out.length = 0;
};
for (const line of fs.readFileSync(corpus, "utf8").split("\n")) {
  if (line.length === 0) continue;
  if (!line.startsWith(":")) {
    console.error(`bad corpus line: ${line}`);
    process.exit(1);
  }
  const s = Buffer.from(line.slice(1), "hex").toString("utf8");
  out.push(`${safeUrl(s, "image")} ${safeUrl(s, "link")}`);
  if (out.length >= 65536) flush();
}
flush();
