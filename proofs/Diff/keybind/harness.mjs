// The JavaScript side of the `KeyBind` 2-way differential test, over
// `runtime/client_view.mjs::matchKeyBind`. Compares every generated case
// against the binding id (or `null`) computed by `Noon.KeyBind.dispatchKey`.
//
//   node harness.mjs RUNTIME_CLIENT_VIEW_MJS CASES
import fs from "node:fs";
import path from "node:path";
import readline from "node:readline";
import { pathToFileURL } from "node:url";

const [clientView, cases] = process.argv.slice(2);
if (clientView === undefined || cases === undefined) {
  console.error("usage: node harness.mjs RUNTIME_CLIENT_VIEW_MJS CASES");
  process.exit(2);
}

const mod = await import(pathToFileURL(path.resolve(clientView)).href);
const { matchKeyBind } = mod;
if (typeof matchKeyBind !== "function") {
  console.error(`keybind: ${clientView} does not export matchKeyBind`);
  process.exit(1);
}

let count = 0;
let matched = 0;
let unmatched = 0;
let pageMatches = 0;
let dialogMatches = 0;
let textMatches = 0;
let interactiveMatches = 0;

const lines = readline.createInterface({
  input: fs.createReadStream(cases),
  crlfDelay: Infinity,
});

for await (const line of lines) {
  if (line.length === 0) continue;
  const item = JSON.parse(line);
  const got = matchKeyBind(item.openDialogs, item.active, item.ev, item.bindings);
  if (item.expected === null) {
    if (got !== null && got !== undefined) {
      console.error(
        `keybind: case ${count} differs: node matched id ${got.id}, model none\n  ${line}`,
      );
      process.exit(1);
    }
    unmatched += 1;
  } else {
    const expectedBinding = item.bindings[item.expected];
    if (got !== expectedBinding || got.id !== item.expected) {
      const gotDesc = got == null ? "none" : `id ${got.id}`;
      console.error(
        `keybind: case ${count} differs: node ${gotDesc}, model id ${item.expected}\n  ${line}`,
      );
      process.exit(1);
    }
    matched += 1;
    if (got.scope === null) pageMatches += 1;
    else dialogMatches += 1;
    if (item.active === "text") textMatches += 1;
    if (item.active === "interactive") interactiveMatches += 1;
  }
  count += 1;
}

if (
  matched === 0 ||
  unmatched === 0 ||
  pageMatches === 0 ||
  dialogMatches === 0 ||
  textMatches === 0 ||
  interactiveMatches === 0
) {
  console.error(
    `keybind: corpus coverage incomplete (count=${count}, matched=${matched}, unmatched=${unmatched}, page=${pageMatches}, dialog=${dialogMatches}, text=${textMatches}, interactive=${interactiveMatches})`,
  );
  process.exit(1);
}

console.log(
  `keybind: the model and Node ${process.versions.node} agree on ${count} cases (${matched} matched, ${unmatched} unmatched)`,
);
