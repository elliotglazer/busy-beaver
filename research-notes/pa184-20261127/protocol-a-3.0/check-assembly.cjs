// Check the integrated PA184 PRA candidate against its canonical literal machine.
"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const here = __dirname;
const tex = fs.readFileSync(path.join(here, "pa184-pra.tex"), "utf8");
const raw = fs.readFileSync(path.join(here, "..", "pa184.tm"), "utf8").replace(/\r\n/g, "\n");
const hash = x => crypto.createHash("sha256").update(x).digest("hex");
const literalHash = "8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197";

function check(source, literal) {
  const section = source.match(/\\begin\{longtable\}([\s\S]*?)\\end\{longtable\}/);
  if (!section) throw Error("literal table absent");
  const rows = new Map();
  const tableRow = /^(\d+) & ([01])([LR])(\d+) & ([01])([LR])(\d+) & (\d+) & ([01])([LR])(\d+) & ([01])([LR])(\d+)\\\\$/gm;
  for (const row of section[1].matchAll(tableRow)) {
    for (const block of [1, 8]) {
      const q = Number(row[block]);
      if (q >= 184 || rows.has(2 * q)) throw Error("state repeated or out of range");
      for (const r of [0, 1]) {
        const [w, dir, next] = row.slice(block + 1 + 3 * r, block + 4 + 3 * r);
        rows.set(2 * q + r, [q, r, w, dir, next].join(" "));
      }
    }
  }
  if (rows.size !== 368) throw Error("transition count");
  const reconstructed = Array.from({length: 368}, (_, i) => rows.get(i)).join("\n") + "\n";
  if (reconstructed !== literal) throw Error("printed transitions differ from machine");
  if (hash(literal) !== literalHash) throw Error("unexpected canonical machine hash");

  const labels = Array.from(source.matchAll(/\\label\{([^}]+)\}/g), m => m[1]);
  const uniqueLabels = new Set(labels);
  if (labels.length !== uniqueLabels.size) throw Error("duplicate label");
  const refs = Array.from(source.matchAll(/\\ref\{([^}]+)\}/g), m => m[1]);
  for (const ref of refs) if (!uniqueLabels.has(ref)) throw Error("missing label " + ref);
  const sources = new Set(Array.from(source.matchAll(/\\bibitem\{([^}]+)\}/g), m => m[1]));
  for (const match of source.matchAll(/\\cite\{([^}]+)\}/g)) {
    for (const key of match[1].split(",")) if (!sources.has(key)) throw Error("missing bibliography key " + key);
  }
  const stack = [];
  for (const m of source.matchAll(/\\(begin|end)\{([^}]+)\}/g)) {
    if (m[1] === "begin") stack.push(m[2]);
    else if (stack.pop() !== m[2]) throw Error("environment mismatch");
  }
  if (stack.length) throw Error("open environment");
  return {rows: rows.size, labels: labels.length, references: refs.length};
}

const evidence = check(tex, raw);
const edited = tex.replace("0 & 1L1 & 1L5 & 92 &", "0 & 0L1 & 1L5 & 92 &");
if (edited === tex) throw Error("mutation site missing");
let rejected = false;
try { check(edited, raw); } catch (e) {
  if (e.message !== "printed transitions differ from machine") throw e;
  rejected = true;
}
if (!rejected) throw Error("changed printed transition accepted");
console.log(JSON.stringify({node: process.version, ...evidence, machineSHA256: literalHash,
  texSHA256: hash(tex), changedPrintedTransition: "rejected"}));
