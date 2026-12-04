// The SQLite side of the SQL differential test: runs each generated statement
// in `node:sqlite` on the generated database and compares the rows with the
// rows the Lean model returns.
//
//   node check.mjs CASES     CASES is the output of `sql-diff`
import fs from "node:fs";
import readline from "node:readline";
import { DatabaseSync } from "node:sqlite";

const path = process.argv[2];
if (path === undefined) {
  console.error("usage: node check.mjs CASES");
  process.exit(2);
}

// What the model assumes of SQLite, checked once.
{
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE p (id TEXT PRIMARY KEY, k TEXT) STRICT");
  db.exec("CREATE UNIQUE INDEX p_k ON p(k)");
  let rejected = false;
  try {
    db.prepare("INSERT INTO p VALUES (?, ?)").run(null, "x");
  } catch {
    rejected = true;
  }
  if (!rejected) fail("a STRICT table accepted a NULL primary key");
  // Rows with NULL in a unique index do not conflict with each other.
  db.prepare("INSERT INTO p VALUES (?, ?)").run("1", null);
  db.prepare("INSERT INTO p VALUES (?, ?)").run("2", null);
  rejected = false;
  try {
    db.prepare("INSERT INTO p VALUES (?, ?)").run("1", "y");
  } catch {
    rejected = true;
  }
  if (!rejected) fail("a primary key accepted a duplicate");
}

function fail(message) {
  console.error(`sql: ${message}`);
  process.exit(1);
}

// A value of the case file as a JavaScript value: INTEGER as BigInt, REAL as
// a number, TEXT as a string.
function decode(v) {
  if (v === null) return null;
  if ("i" in v) return BigInt(v.i);
  if ("t" in v) return v.t;
  if (v.r === "-0") return -0;
  return Number(v.r[0]) * 2 ** v.r[1];
}

// A value as a comparable key: storage class and value, with -0 as 0.
function key(x) {
  if (x === null) return "null";
  if (typeof x === "bigint") return `i:${x}`;
  if (typeof x === "number") return `r:${x === 0 ? 0 : x}`;
  return `t:${x}`;
}
const rowKey = (row) => row.map(key).join("\u0001");

let ddl = null;
let db = null;
let cases = 0;
const lines = readline.createInterface({ input: fs.createReadStream(path), crlfDelay: Infinity });
for await (const line of lines) {
  if (line.length === 0) continue;
  const item = JSON.parse(line);
  if ("ddl" in item) {
    ddl = item.ddl;
  } else if ("db" in item) {
    if (db !== null) db.close();
    db = new DatabaseSync(":memory:");
    for (const stmt of ddl) db.exec(stmt);
    for (const [table, rows] of Object.entries(item.db)) {
      if (rows.length === 0) continue;
      const marks = rows[0].map(() => "?").join(", ");
      const insert = db.prepare(`INSERT INTO ${table} VALUES (${marks})`);
      for (const row of rows) insert.run(...row.map(decode));
    }
  } else {
    let got;
    try {
      const stmt = db.prepare(item.sql);
      stmt.setReadBigInts(true);
      stmt.setReturnArrays(true);
      got = stmt.all(...item.binds.map(decode)).map(rowKey);
    } catch (e) {
      fail(`case ${cases}: ${e.message}\n  ${item.sql}`);
    }
    const want = item.rows.map((row) => rowKey(row.map(decode)));
    if (!item.ordered) {
      got.sort();
      want.sort();
    }
    if (got.length !== want.length || got.some((g, i) => g !== want[i])) {
      fail(
        `case ${cases} differs\n  ${item.sql}\n  binds ${JSON.stringify(item.binds)}\n` +
          `  sqlite ${JSON.stringify(got)}\n  model  ${JSON.stringify(want)}`,
      );
    }
    cases++;
  }
}
console.log(`sql: the model and SQLite ${process.versions.sqlite ?? ""} agree on ${cases} statements`);
