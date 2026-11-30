import fs from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const base=new URL('.',import.meta.url),read=n=>fs.readFileSync(new URL(n,base)),get=n=>JSON.parse(read(n));
const hash=x=>createHash('sha256').update(x).digest('hex');
const rules=read('../../schema/rules.json');
assert.equal(hash(rules),'7eb62bc306e7696e9ef0847fc63df018cc293c563867f546cd2ed2da93e88df8');
const {rules:rows,goal}=JSON.parse(rules),vm=get('program.json'),old=get('../../schema/program.json');
const sig={Z:['n',''],S:['n','n'],F:['f',''],I:['f','ff'],A:['f','nf'],E:['f','nn'],M:['f','nn'],
 N:['j','n'],Th:['j','f'],W:['j','f'],D:['j','nn'],NF:['j','nf'],Sub:['j','nnff'],BD:['j','f'],VS:['j','nnnn']};
for(const [c,[s,args]] of Object.entries(sig))if(c in vm.constructorCodes){
 const code=vm.constructorCodes[c];assert.match(code,/^[01]+$/);
 let holes=1;
 for(const b of code){assert(holes>0);holes+=b==='1'?1:-1;}
 assert.equal(holes,args.length);
 for(const [d,[r]] of Object.entries(sig))if(d in vm.constructorCodes&&d!==c&&s===r)assert(!vm.constructorCodes[d].startsWith(code));
}
function verifySort(t,s,vars){
 if(typeof t==='string'){if(vars.has(t))assert.equal(vars.get(t),s);else vars.set(t,s);return;}
 const [tag,...args]=t,[r,ss]=sig[tag];assert.equal(r,s);assert.equal(ss.length,args.length);
 args.forEach((a,i)=>verifySort(a,ss[i],vars));
}
for(const r of rows){const m=new Map();[r.head,...r.premises].forEach(t=>verifySort(t,'j',m));}
function walk(t,legacy){
 if(typeof t==='string')return[t];
 const [f,...a]=t;
 if(!legacy)return [...vm.constructorCodes[f]].map(Number).concat(...a.map(x=>walk(x,false)));
 if(f==='Z'||f==='F')return[0];
 return [1,...old.tags[f]].map(Number).concat(...a.map((x,i)=>[...(i<a.length-1?[1]:[]),...walk(x,true)]));
}
function command(r,legacy){
 const terms=[r.head,...r.premises].map(t=>walk(t,legacy));
 let vars=[...new Set(terms.flat().filter(x=>typeof x==='string'))];
 if(!legacy&&vm.fieldOrder)vars=vm.fieldOrder[rows.indexOf(r)];
 const render=t=>t.slice().reverse().map(x=>typeof x==='number'?String(x):'C'+(vars.length-1-vars.indexOf(x)));
 return {terms,vars,ops:[...vars.map(()=>'P'),...render(terms[0]),'Q',...terms.slice(1).reverse().flatMap(t=>[...render(t),'G']),'E']};
}
function unpack(bits,codes){
 const inv=new Map(Object.entries(codes).map(([k,v])=>[v,k]));let p=0;const ops=[];
 while(p<bits.length){
  let code='';while(!inv.has(code)){assert(p<bits.length);code+=bits[p++];}
  let op=inv.get(code);
  if(op==='C'){let n=0;while(bits[p]==='0'){p++;n++;}assert.equal(bits[p++],'1');op='C'+n;}
  if(/^[01]+$/.test(op))ops.push(...op);else ops.push(op);
 }
 return ops;
}
assert.deepEqual(vm.goal,walk(goal,false));assert.deepEqual(old.goal,walk(goal,true));
const rom=[...vm.records.join('')].map(Number),slot=k=>vm.order.indexOf(k),blocks=[];
for(const x of vm.initial){if(x===1)blocks.push([]);else blocks.at(-1).push(x-2);}
assert.equal(blocks.length,vm.order.length+1);assert.deepEqual(blocks[slot(7)],rom);
assert(blocks.every((a,i)=>i===slot(7)||!a.length));
function exec(goals,input,pool){
 const st=Array.from({length:vm.stacks},()=>[]),put=(k,v)=>st[slot(k)]=v.slice().reverse();
 put(1,input);put(2,goals);put(8,pool);put(7,rom);let q=vm.dispatch,steps=0;
 do{assert(++steps<4000000);const [op,k,a,b,c]=vm.program[q],s=st[k];
  if(op==='push'){s.push(a);q=b;}else{assert.equal(op,'pop');q=s.length?(s.pop()?c:b):a;}
 }while(q!==vm.dispatch&&q!==vm.reject&&q!=='HALT');
 return {q,read:k=>st[slot(k)].slice().reverse()};
}
let good=0,bad=0,ops=0;
for(let i=0;i<rows.length;i++){
 const r=rows[i],now=command(r,false),prev=command(r,true);
 assert.deepEqual(unpack(vm.records[i],vm.codes),now.ops);assert.deepEqual(unpack(old.records[i],old.codes),prev.ops);ops+=now.ops.length;
 const {terms,vars}=now;
 for(let j=0;j<2;j++){
  const fields=vars.map((_,k)=>[[0],[1,0,0],[1,1,0,0,0],[1,0,1,0,0]][(j+k)%4]);
  const subst=t=>t.flatMap(x=>typeof x==='string'?fields[vars.indexOf(x)]:[x]);
  const head=subst(terms[0]),tail=[1,0,0],rest=[1,0,1],pool=[1,0,0],word=[...Array(i).fill(1),0,...fields.flat(),...rest];
  const g=exec([...head,...tail],word,pool);assert.equal(g.q,vm.dispatch);assert.deepEqual(g.read(1),rest);assert.deepEqual(g.read(7),rom);
  assert.deepEqual(g.read(2),[...terms.slice(1).flatMap(subst),...tail]);assert.deepEqual(g.read(8),[...fields.slice().reverse().flat(),...pool]);good++;
  const miss=head.slice();miss[0]^=1;assert.equal(exec([...miss,...tail],word,pool).q,vm.reject);bad++;
 }
}
const m=get('candidate.json'),literal=read('candidate.tm'),raw=get('raw.json'),mask=read('mask.bin'),cov=get('coverage.json');
assert.equal(hash(literal),m.sha256);assert.equal(hash(mask),m.maskHash);assert.equal(raw.length,mask.length);
const tab=literal.toString().trim().split(/\r?\n/).map((line,i)=>{
 const [q,b,w,d,t]=line.split(' ');assert.equal(2*Number(q)+Number(b),i);assert(/^[01]$/.test(w)&&/^[LR]$/.test(d)&&+t>=0&&+t<=m.size);
 return 4*Number(t)+2*(d==='R')+Number(w);
});
assert.equal(tab.length,2*m.size);assert.equal(m.map[0],0);assert.equal(new Set(m.map.filter(q=>q>=0)).size,m.size);
let live=0,halts=0;
for(let i=0;i<raw.length;i++)if(mask[i]){
 const a=raw[i],q=a>>>2,to=q===m.map.length?m.size:m.map[q];assert(to>=0);
 assert.equal(tab[2*m.map[i>>>1]+(i&1)],4*to+(a&3));live++;if(to===m.size)halts++;
}
assert.equal(halts,1);
const bias=50000,A=new Uint8Array(100000),B=new Uint8Array(100000);let pa=bias,pb=bias,qa=0,qb=0;
for(let t=0;t<cov.steps;t++){
 assert.equal(pa,pb);assert.equal(m.map[qa],qb);const k=2*qa+A[pa],a=raw[k],b=tab[2*qb+B[pb]];assert(mask[k]);assert.equal(a&3,b&3);
 A[pa]=a&1;B[pb]=b&1;pa+=a&2?1:-1;pb+=b&2?1:-1;qa=a>>>2;qb=b>>>2;
}
assert.deepEqual(A,B);assert.equal(qa,cov.entry);assert.equal(qb,m.map[cov.entry]);assert.equal(pa-bias,cov.head);
const expected=vm.initial.flatMap(x=>[x>>1,x&1]);
assert.deepEqual(Array.from(B.slice(pb,pb+expected.length)),expected);
assert(!B[pb-1]&&!B[pb-2]&&!B.slice(pb+expected.length).some(x=>x));
const receipt={size:m.size,sha256:m.sha256,rules:rows.length,sourceSHA256:hash(rules),romBits:rom.length,vmRows:vm.program.length,
 expandedOps:ops,good,bad,covered:live,uniqueCoveredHalt:halts,blankSteps:cov.steps,entry:cov.entry,head:cov.head};
fs.writeFileSync(new URL('verified.json',base),JSON.stringify(receipt,null,2)+'\n');console.log(receipt);
