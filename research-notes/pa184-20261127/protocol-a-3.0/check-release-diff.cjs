"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const read = p => fs.readFileSync(path.resolve(__dirname, p), "utf8");
const hash = s => crypto.createHash("sha256").update(s).digest("hex");
const oldTex = read("../protocol-a-pra-candidate/pa184-pra.tex");
const newTex = read("pa184-pra.tex");
const spec = JSON.parse(read("release-prose-changes.json"));
assert.equal(hash(oldTex), spec.candidateSHA256);
assert.equal(hash(newTex), spec.releaseSHA256);
assert.equal(spec.substitutions.length, 9);
let result = oldTex;
for (const edit of spec.substitutions) {
  assert.equal(result.split(edit.candidate).length, 2);
  result = result.replace(edit.candidate, () => edit.release);
}
assert.equal(result, newTex);
const theorem = /\\begin\{theorem\}[\s\S]*?\\end\{theorem\}/g;
const table = /\\begin\{longtable\}[\s\S]*?\\end\{longtable\}/g;
const displays = /\\\[[\s\S]*?\\\]|\\begin\{(align\*?|equation\*?|gather\*?|multline\*?)\}[\s\S]*?\\end\{\1\}/g;
const inline = /(?<!\\)\$[^$]*?(?<!\\)\$/g;
const blocks = re => {
  const before = oldTex.match(re) || [], after = newTex.match(re) || [];
  assert.deepEqual(before, after);
  return before.length;
};
console.log(JSON.stringify({node:process.version, candidateSHA256:hash(oldTex),
  finalSHA256:hash(newTex), replacements:spec.substitutions.length,
  identicalTheorems:blocks(theorem), identicalTables:blocks(table),
  identicalDisplayBlocks:blocks(displays), identicalInlineMath:blocks(inline)}));
