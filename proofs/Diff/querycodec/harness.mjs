// The JavaScript side of the `QueryCodec` 3-way differential test, over the
// codec in `runtime/core.mjs`. Prints, per `<tag>:<hex>` line, the codec's
// results.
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
const {
  percentEncodeBytes,
  percentDecodeBytes,
  toKebab,
  parseScalar,
  parseQueryBytes,
  formatQuery,
} = await import(pathToFileURL(path.resolve(core)).href);

const enumOf = (wires) => ({ e: wires.map((_, i) => `V${i}`), w: wires });
const schemas = [
  [
    { n: "feed", t: enumOf(["global", "following"]), o: false, d: "V0" },
    { n: "page", t: "i", o: false, d: 1 },
  ],
  [
    { n: "q", t: "s", o: false, d: "" },
    { n: "author", t: "s", o: true, d: null },
  ],
  [
    { n: "tag", t: "d", o: true, d: null },
    { n: "flag", t: "b", o: false, d: false },
    { n: "n", t: "i", o: true, d: null },
    { n: "sort", t: enumOf(["most-recent", "httpstatus", "a"]), o: true, d: null },
  ],
  [
    { n: "x", t: "i", o: false, d: -5 },
    { n: "y", t: "b", o: true, d: null },
    { n: "z", t: enumOf(["a", "b", "c"]), o: false, d: "V2" },
    { n: "page_2", t: "s", o: false, d: "é" },
  ],
];
const segScalars = ["i", "b", enumOf(["global", "following", "most-recent"]), "d"];

const hex = (s) => Buffer.from(s, "utf8").toString("hex");

function showVal(t, v) {
  if (v === null) return "n";
  if (t === "i") return `i${v}`;
  if (t === "b") return v ? "b1" : "b0";
  if (typeof t === "object") return `e${t.e.indexOf(v)}`;
  return `s${hex(v)}`;
}

function runLine(tag, input) {
  if (tag === "e") {
    const dq = percentDecodeBytes(input, true);
    const dp = percentDecodeBytes(input, false);
    const parts = [
      percentEncodeBytes(input),
      dq === null ? "-" : `x${hex(dq)}`,
      dp === null ? "-" : `x${hex(dp)}`,
    ];
    for (const t of segScalars) {
      const v = dp === null ? null : parseScalar(t, dp);
      parts.push(v === null ? "-" : showVal(t, v));
    }
    return parts.join(" ");
  }
  if (tag === "k") return hex(toKebab(Buffer.from(input).toString("latin1")));
  const s = schemas[Number(tag.slice(1))];
  const vals = parseQueryBytes(s, input);
  return `${vals.map((v, i) => showVal(s[i].t, v)).join(",")} f${formatQuery(s, vals)}`;
}

const out = [];
const flush = () => {
  if (out.length > 0) fs.writeSync(1, out.join("\n") + "\n");
  out.length = 0;
};
for (const line of fs.readFileSync(corpus, "utf8").split("\n")) {
  if (line.length === 0) continue;
  const m = /^([a-z][0-9]?):([0-9a-f]*)$/.exec(line);
  if (!m || m[2].length % 2 !== 0) {
    console.error(`bad corpus line: ${line}`);
    process.exit(1);
  }
  out.push(runLine(m[1], new Uint8Array(Buffer.from(m[2], "hex"))));
  if (out.length >= 65536) flush();
}
flush();
