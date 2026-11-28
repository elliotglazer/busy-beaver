import fs from "node:fs";
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
const here=new URL(".",import.meta.url),bytes=p=>fs.readFileSync(new URL(p,here));
const data=bytes("Z1480.tm"),raw=JSON.parse(bytes("fused-raw.json")),mask=bytes("fused-mask.bin");
const record=JSON.parse(bytes("fused-hill.json")),map=record.map;
assert.equal(createHash("sha256").update(data).digest("hex"),"531a84d04091c9a1dd760cc5825b53f930d3c835dd09e9381cfbde408a92da28");
const rows=data.toString().trim().split(String.fromCharCode(10)).map((line,i)=>{
 const [q,b,w,d,p]=line.trim().split(' ');assert.equal(+q,i>>1);assert.equal(+b,i%2);
 assert(["0","1"].includes(w)&&["L","R"].includes(d)&&Number.isInteger(+p)&&+p>=0&&+p<=1480);
 return 4*(+p)+2*(d==="R")+Number(w);
});
assert.equal(rows.length,2960);assert.equal(raw.length,4048);assert.equal(mask.length,raw.length);
assert.equal(map.length,2024);assert.equal(map[0],0);
function local(rows){
 let n=0,halt=0;const image=new Set();
 for(let i=0;i<raw.length;i++){
  assert(mask[i]===0||mask[i]===1);if(!mask[i])continue;
  const s=map[i>>1],dest=raw[i]>>>2,t=dest===map.length?1480:map[dest];
  assert(Number.isInteger(s)&&s>=0&&s<1480&&Number.isInteger(t)&&t>=0&&t<=1480);
  assert.equal(rows[2*s+(i&1)],4*t+(raw[i]&3));
  n++;if(t===1480)halt++;image.add(s);
 }
 assert.equal(n,3022);assert.equal(halt,1);assert.equal(image.size,1480);
}
local(rows);const corrupted=rows.slice();corrupted[0]^=1;assert.throws(()=>local(corrupted));
console.log("1480 working states, 2960 rows, 3022 covered raw equations, one covered halt; changed first write rejected.");

