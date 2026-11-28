import {readFileSync,writeFileSync} from 'node:fs';
import {strict as assert} from 'node:assert';
import {createHash} from 'node:crypto';
const data=f=>readFileSync(new URL(f,import.meta.url));
const get=f=>JSON.parse(data(f));
const hash=x=>createHash('sha256').update(x).digest('hex');
const rules=data('rules.json'),prior=data('../compact-set-schemata-20261127/kp-schema-20261127/open-rules.json');
assert(rules.equals(prior));assert.equal(hash(rules),'f68076af555832b78d6336bd014d97fd134bb7c588b462e6798d911d4d03824e');
const {rules:rows,goal}=JSON.parse(rules),vm=get('program.json');
assert.equal(rows.length,48);
assert.deepEqual(goal,['Th',['F']]);
const old=get('../compact-set-schemata-20261127/kp-schema-20261127/winner-init.json'),oldTags=get('../compact-set-schemata-20261127/kp-schema-20261127/receipt.json').find(r=>r.variant==='open').tags;
assert.deepEqual(vm.tags,oldTags);
const walk=t=>{
 if(typeof t==='string')return [t];
 if(t[0]==='Z'||t[0]==='F')return [0];
 const result=[1,...[...oldTags[t[0]]].map(Number)];
 for(let i=1;i<t.length;i++){if(i<t.length-1)result.push(1);result.push(...walk(t[i]));}
 return result;
};
assert.deepEqual(walk(goal),vm.goal);assert.deepEqual(vm.goal,old.goal);
const inv=codes=>Object.fromEntries(Object.entries(codes).map(([k,v])=>[v,k]));
function unpack(bits,codes,unary){
 let ops=[],i=0;const inverse=inv(codes);
 while(i<bits.length){
  let s='';
  while(!(s in inverse)){assert(i<bits.length);s+=bits[i++];}
  let op=inverse[s];
  if(op==='C'&&unary){let n=0;while(bits[i]==='0'){i++;n++;}assert.equal(bits[i++],'1');op='C'+n;}
  if(/^[01]+$/.test(op))ops.push(...op.split(''));else ops.push(op);
 }
 return ops;
}
const rom=[...vm.records.join('')].map(Number),stacks=vm.order.length,slot=i=>vm.order.indexOf(i);
const blocks=[];for(const sym of vm.initial){if(sym===1)blocks.push([]);else blocks.at(-1).push(sym-2);}
assert.deepEqual(blocks[slot(7)],rom);assert.equal(blocks.length,stacks+1);assert(blocks.every((b,i)=>i===slot(7)||!b.length));
let commands=0,matches=0,negative=0,maxVm=0;
function single(goals,input,oldpool){
 const st=Array.from({length:stacks},()=>[]);
 st[slot(2)]=goals.slice().reverse();st[slot(1)]=input.slice().reverse();st[slot(7)]=rom.slice().reverse();
 st[slot(8)]=oldpool.slice().reverse();
 let q=vm.dispatch,t=0;
 do{
  assert(++t<2000000);const [op,k,a,b,c]=vm.program[q],stack=st[k];
  if(op==='push'){stack.push(a);q=b;}
  else q=stack.length?(stack.pop()?c:b):a;
 }while(q!==vm.dispatch&&q!==vm.reject&&q!=='HALT');
 maxVm=Math.max(maxVm,t);
 return {q,top:i=>st[slot(i)].slice().reverse()};
}
for(let i=0;i<rows.length;i++){
 const row=rows[i],terms=[row.head,...row.premises].map(walk);
 const names=[...new Set(terms.flat().filter(x=>typeof x==='string'))];
 const render=t=>t.slice().reverse().map(x=>typeof x==='string'?'C'+(names.length-1-names.indexOf(x)):String(x));
 const want=[...names.map(()=>'P'),...render(terms[0]),'Q',...terms.slice(1).reverse().flatMap(t=>[...render(t),'G']),'E'];
 assert.deepEqual(unpack(vm.records[i],vm.codes,true),want);
 assert.deepEqual(unpack(old.records[i],old.codes,false),want);
 commands+=want.length;
 for(let j=0;j<2;j++){
  const fields=names.map((_,k)=>[[0],[1,0,0],[1,1,0,0,0],[1,0,1,0,0]][(j+k)%4]);
  const subst=t=>t.flatMap(x=>typeof x==='string'?fields[names.indexOf(x)]:[x]);
  const head=subst(terms[0]),tail=[1,0,0],rest=[1,0,1],oldpool=[1,0,0],selector=[...Array(i).fill(1),0],word=[...selector,...fields.flat(),...rest];
  const got=single([...head,...tail],word,oldpool);
  assert.equal(got.q,vm.dispatch);assert.deepEqual(got.top(1),rest);assert.deepEqual(got.top(7),rom);assert.deepEqual(got.top(2),[...terms.slice(1).flatMap(subst),...tail]);assert.deepEqual(got.top(8),[...fields.slice().reverse().flat(),...oldpool]);matches++;
  const bad=head.slice();bad[0]^=1;
  assert.equal(single([...bad,...tail],word,oldpool).q,vm.reject);negative++;
 }
}
const raw=get('fused-raw.json'),mask=data('fused-mask.bin'),m=get('fused-hill.json'),seed=get('fused.json'),cov=get('fused-coverage.json'),literal=data('fused-hill.tm');
assert.equal(hash(literal),m.sha256);assert.equal(hash(mask),seed.maskHash);
const tab=literal.toString().trim().split(/\r?\n/).map((l,i)=>{
 const [q,b,w,d,t]=l.split(' ');assert.equal(2*Number(q)+Number(b),i);assert(/^[01]$/.test(w)&&/^[LR]$/.test(d)&&+t>=0&&+t<=m.size);return 4*Number(t)+2*(d==='R')+Number(w);
});
assert.equal(tab.length,2*m.size);assert.equal(raw.length,mask.length);assert.equal(m.map[0],0);
assert.equal(new Set(m.map.filter(q=>q>=0)).size,m.size);
function square(table,bits){
 assert(bits[0]&&bits.includes(1)&&bits.includes(0));let halt=0,live=0;
 for(let k=0;k<bits.length;k++)if(bits[k]){
  const v=raw[k],t=v>>>2,im=t===m.map.length?m.size:m.map[t];assert(im>=0);assert.equal(table[2*m.map[k>>>1]+(k&1)],4*im+(v&3));live++;if(im===m.size)halt++;
 }
 assert.equal(halt,1);return live;
}
const covered=square(tab,mask),corrupt=tab.slice();corrupt[0]^=1;assert.throws(()=>square(corrupt,mask));assert.throws(()=>square(tab,Buffer.alloc(mask.length)));
const bias=50000,A=new Uint8Array(100000),B=new Uint8Array(A.length);
let ra=0,rb=0,ha=bias,hb=bias;
for(let t=0;t<cov.steps;t++){
 assert.equal(m.map[ra],rb);assert.equal(ha,hb);assert(ha>0&&ha<A.length-1);
 const k=2*ra+A[ha],v=raw[k],w=tab[2*rb+B[hb]];assert(mask[k]);assert.equal(v&3,w&3);
 A[ha]=v&1;B[hb]=w&1;ha+=v&2?1:-1;hb+=w&2?1:-1;ra=v>>>2;rb=w>>>2;
}
assert.equal(ra,cov.entry);assert.equal(rb,m.map[cov.entry]);assert.equal(ha,hb);assert.equal(ha-bias,cov.head);assert.deepEqual(A,B);
const expected=vm.initial.flatMap(s=>[s>>1,s%2]);assert.deepEqual(Array.from(B.slice(hb,hb+expected.length)),expected);
assert(!B[hb-1]&&!B[hb-2]&&!B.slice(hb+expected.length).some(x=>x));assert.equal(B.slice(0,hb-2).reduce((a,b)=>a+b),cov.left);
const receipt={states:m.size,rows:tab.length,sha256:m.sha256,ruleHash:hash(rules),schemaCount:rows.length,expandedOps:commands,romBits:rom.length,vmRows:vm.program.length,matches,wrongHeadsRejected:negative,maxVm,rawStates:raw.length/2,covered,steps:cov.steps,head:cov.head,left:cov.left,squareMutationsRejected:2,maskSHA256:hash(mask)};
writeFileSync(new URL('verified.json',import.meta.url),JSON.stringify(receipt,null,2));console.log(receipt);
