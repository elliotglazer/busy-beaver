const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const sha=s=>crypto.createHash('sha256').update(s,'utf8').digest('hex');
function auditTable(text,expected,defaultStart="0"){
 const rows=new Map();let start=defaultStart;
 for(const line of text.trim().split(/\r?\n/)){if(line.startsWith("#! start ")){start=line.slice(9).trim();continue;}if(!line.trim()||line.startsWith("#"))continue;
 const [q,b,w,d,n,...extra]=line.trim().split(/\s+/);if(extra.length||!["0","1"].includes(b)||!["0","1"].includes(w)||!["L","R"].includes(d))throw Error("Bad row "+line);
 const rs=rows.get(q)??[];if(rs[+b])throw Error("Duplicate "+q);rs[+b]={w:+w,d:d==="L"?-1:1,n};rows.set(q,rs);
 }
 if(rows.size!==expected||[...rows.values()].some(rs=>!rs[0]||!rs[1]))throw Error("Count/domain");
 const halt=new Set([...rows.values()].flat().filter(r=>!rows.has(r.n)).map(r=>r.n));if(halt.size!==1)throw Error("Terminal count");
 const reach=new Set([start]),stack=[start];while(stack.length){const q=stack.pop();if(!rows.has(q))throw Error("bad start");for(const r of rows.get(q))if(rows.has(r.n)&&!reach.has(r.n)){reach.add(r.n);stack.push(r.n);}}
 return {states:rows.size,rows:rows.size*2,start,halt:[...halt][0],graphReachable:reach.size,sha256:sha(text)};
}
const root=path.resolve(__dirname,'..');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'table-structure.json'),'utf8')).tables;
const paths={"nf173":"upstream/wlad-svennik/notes/nf-bb173/NF_173.tm","nf-axcount182":"upstream/wlad-svennik/notes/nf-axcount-bb182/machine.tm","nf-cs197":"upstream/wlad-svennik/notes/nf-cs-bb197/NF_CS_197.tm","c0-198":"upstream/wlad-svennik/notes/c0-198/C0_198.tm","c0-198-direct":"upstream/wlad-svennik/notes/c0-198/C0_198_direct.tm","q218":"machines/q218/machine.tm","zf192":"machines/zf192/machine.tm"};
for(const e of expected){const a=auditTable(fs.readFileSync(path.join(root,paths[e.name]),'utf8'),e.states,e.start);for(const k of ['states','rows','start','halt','graphReachable','sha256'])if(a[k]!==e[k])throw Error(e.name+': '+k);console.log(e.name+': PASS '+a.states+' states '+a.sha256);}
