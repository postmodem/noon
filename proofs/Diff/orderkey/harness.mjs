// The JavaScript side of the `OrderKey` differential test, over
// `runtime/core.mjs`. Prints, per pair of the corpus, `first`, `between a b`,
// `between b a`, `after a`, `before a`, `before b`.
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
const { OrderKey, NoonTrap } = await import(pathToFileURL(path.resolve(core)).href);

const show = (f) => {
  try {
    return f();
  } catch (e) {
    if (e instanceof NoonTrap) return "!" + e.code;
    throw e;
  }
};

const out = [];
const flush = () => {
  if (out.length > 0) fs.writeSync(1, out.join("\n") + "\n");
  out.length = 0;
};
for (const line of fs.readFileSync(corpus, "utf8").split("\n")) {
  if (line.length === 0) continue;
  const parts = line.split("\t");
  if (parts.length !== 2) {
    console.error(`bad line: ${line}`);
    process.exit(1);
  }
  const [a, b] = parts;
  out.push(
    [
      OrderKey.first(),
      show(() => OrderKey.between(a, b)),
      show(() => OrderKey.between(b, a)),
      show(() => OrderKey.after(a)),
      show(() => OrderKey.before(a)),
      show(() => OrderKey.before(b)),
    ].join(" "),
  );
  if (out.length >= 65536) flush();
}
flush();
