// The Node side of the JavaScript differential test: evaluates each generated
// decision expression with the runtime's `idOf` on the generated image,
// viewer, and constants, and compares with the value the Lean model computes.
//
//   node check.mjs RUNTIME_CORE_MJS CASES     CASES is the output of `js-diff`
import fs from "node:fs";
import path from "node:path";
import readline from "node:readline";
import { pathToFileURL } from "node:url";

const [core, cases] = process.argv.slice(2);
if (core === undefined || cases === undefined) {
  console.error("usage: node check.mjs RUNTIME_CORE_MJS CASES");
  process.exit(2);
}
const { idOf } = await import(pathToFileURL(path.resolve(core)).href);

// A value of the case file as a JavaScript value: a number, a row handle
// (an object with a string `id`), or the JSON value itself.
function decode(v) {
  if (v === null || typeof v !== "object") return v;
  if ("row" in v) return { id: v.row };
  if (v.r === "-0") return -0;
  return Number(v.r[0]) * 2 ** v.r[1];
}
const decodeAll = (o) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, decode(v)]));

let count = 0;
const lines = readline.createInterface({ input: fs.createReadStream(cases), crlfDelay: Infinity });
for await (const line of lines) {
  if (line.length === 0) continue;
  const item = JSON.parse(line);
  const img = decodeAll(item.img);
  const viewer =
    item.viewer === null ? null : { id: decode(item.viewer.id), user: decodeAll(item.viewer.user) };
  const consts = decodeAll(item.consts);
  const names = Object.keys(consts);
  const f = new Function("img", "__viewer", "idOf", ...names, `return ${item.expr};`);
  const got = f(img, viewer, idOf, ...names.map((n) => consts[n]));
  if (got !== item.result) {
    console.error(
      `js: case ${count} differs: node ${got}, model ${item.result}\n  ${item.expr}\n  ${line}`,
    );
    process.exit(1);
  }
  count++;
}
console.log(`js: the model and Node ${process.versions.node} agree on ${count} decisions`);
