'use strict';
// Resolve the PRA243 source tree and bind every register instruction to its macro.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
function graph(sites){
 const paths=sites.map(r=>r[0]); assert.equal(new Set(paths).size,3954);
 const prefix=new Map();
 for(let i=0;i<paths.length;i++){
  const p=paths[i];assert.match(p,/^[01]+$/);
  for(let n=0;n<p.length;n++) assert.ok(!paths.includes(p.slice(0,n)));
  const k=p.replace(/0+$/,'');assert.ok(!prefix.has(k));prefix.set(k,i);
 }
 const loc=p=>{const k=p.replace(/0+$/,'');assert.ok(prefix.has(k));return prefix.get(k);};
 const next=p=>{const i=p.lastIndexOf('0');assert.ok(i>=0);return loc(p.slice(0,i)+'1');};
 const cut=(p,c,k)=>{while(k--){const i=p.lastIndexOf(c);assert.ok(i>=0);p=p.slice(0,i);}return p;};
 return sites.map(([p,op,k])=>{
  switch(op){
   case 'CI':return ['i',k,next(p)];
   case 'CD':return ['d',k,next(cut(p,'0',1)),next(p)];
   case 'CB':return ['j',next(cut(p,'0',k))];
   case 'CC':return ['j',loc(cut(p,'1',k))];
   case 'CH':return ['h'];
   default:throw Error('unknown instruction '+op);
  }
 });
}
const N=0,T=1,W=2,A=3,D=4,H=5,X=6,Y=7,L=8;
const inc=(r,n)=>['i',r,n], dec=(r,z,p)=>['d',r,z,p], j=n=>['j',n];
function move(pc,r,dst) {
  const end=pc+dst.length+2;
  return [dec(r,end,pc+1),...dst.map((x,i)=>inc(x,pc+2+i)),j(pc)];
}
function readPartial(q,r) {
  return [dec(r,q+8,q+1),inc(Y,q+2),dec(X,q+4,q+3),j(q+7),
    ...move(q+4,Y,[X]),j(q),...move(q+8,Y,[r])];
}
function read(q,r,to) {return [...readPartial(q,r),...move(q+11,X,[to])];}
function pair(q) {
  return [...move(q,T,[Y,X]),dec(X,q+10,q+5),inc(Y,q+6),
    ...move(q+6,X,[T]),j(q)];
}
function push(q) {return [...move(q,T,[X]),...move(q+3,W,[T]),...pair(q+6),...move(q+16,Y,[W])];}
function copy(q,r) {return [...move(q,r,[T,X]),...move(q+4,X,[r])];}
function cons(q) {return [...readPartial(q,W),...pair(q+11),...move(q+21,Y,[T,T,T,T])];}
function test(q,eq,ne) {
  // Compare H and X; both clear. At unequal H,X use the loops at q+5.
  return [dec(H,q+4,q+1),dec(X,q+3,q+2),j(q),j(q+5),dec(X,eq,q+5),
    ...move(q+5,H,[]),dec(X,q+9,q+8),j(q+5),j(ne)];
}
const macros = [
 ['push',push],['cons',cons],['copyA',q=>copy(q,A)],['copyD',q=>copy(q,D)],
 ['copyH',q=>copy(q,H)],['incT',q=>[inc(T,q+1)]],
 ['readH',q=>read(q,L,H)],['readD',q=>read(q,L,D)]
];
function certifyGraph(rows) {
  const covered=Array(3954).fill(0);
  const match=(q,chunk)=>chunk.every((e,i)=>JSON.stringify(e)===JSON.stringify(rows[q+i]));
  function bind(q,chunk) {
    assert.ok(match(q,chunk),'literal block mismatch at PC '+q);
    for (let i=0;i<chunk.length;i++) assert.equal(covered[q+i]++,0,'overlap');
  }
  // Shift's postlude starting at zero checks H against X; equality is the halt branch.
  bind(0,test(0,10,11)); bind(10,[['h']]); bind(11,read(11,W,H));
  bind(25,[dec(L,27,26),j(34),...move(27,N,[L,X]),inc(N,32),dec(X,34,33),j(31)]);
  bind(34,read(34,L,A)); bind(48,[dec(A,3942,49),dec(A,3835,50)]);
  const plan=[];
  for (let q=50;q<3800;) {
    const choices=macros.map(([op,make])=>[op,make(q)]).filter(([,c])=>match(q,c));
    assert.equal(choices.length,1,'ambiguous macro PC '+q);
    const [op,chunk]=choices[0]; bind(q,chunk); plan.push(op); q+=chunk.length;
  }
  bind(3800,move(3800,A,[Y,X]));
  bind(3804,test(3804,3814,3816)); bind(3814,move(3814,T,[]));
  bind(3816,move(3816,Y,[X])); bind(3819,move(3819,D,[H]));
  bind(3822,test(3822,3832,3834)); bind(3832,move(3832,T,[])); bind(3834,[j(3941)]);
  bind(3835,read(3835,L,D)); bind(3849,push(3849)); bind(3868,copy(3868,D)); bind(3875,cons(3875));
  bind(3902,move(3902,T,[X])); bind(3905,test(3905,3915,3941)); bind(3915,push(3915));
  bind(3934,copy(3934,D)); bind(3941,[j(25)]);
  bind(3942,move(3942,T,[X])); bind(3945,move(3945,H,[T,X])); bind(3949,move(3949,X,[H]));
  bind(3952,[inc(X,3953),j(0)]);
  assert.ok(covered.every(x=>x===1));
  assert.equal(plan.length,356);
  return plan;
}


function formulas(plan) {
 const add=(a,b)=>a===0?b:b===0?a:typeof a==='number'&&typeof b==='number'?a+b:
  typeof b==='number'&&Array.isArray(a)&&a[0]==='+'&&typeof a[2]==='number'?['+',a[1],a[2]+b]:['+',a,b];
 const I=(a,b)=>{if(typeof a!=='number'||typeof b!=='number')return ['I',a,b];
  const value=2n*(BigInt(a)+BigInt(b))*(BigInt(a)+BigInt(b)+1n)+4n*BigInt(b);
  assert.ok(value<=BigInt(Number.MAX_SAFE_INTEGER));return Number(value);};
 const E=(a,b)=>add(I(a,b),2),P=(a,b)=>add(I(a,b),3);
 const [O,c,d,h,y,x]=['t','c','d','h','y','x'];
 const fields=[y,x],stack=[];let t=O,dd=d,hh=h;
 for(const op of plan){
  switch(op){
   case 'push':stack.unshift(t);t=0;break;
   case 'cons':assert.ok(stack.length);t=I(stack.shift(),t);break;
   case 'copyD':t=add(t,dd);break;
   case 'copyH':t=add(t,hh);break;
   case 'copyA':t=add(t,c);break;
   case 'incT':t=add(t,1);break;
   case 'readH':assert.ok(fields.length);hh=add(hh,fields.shift());break;
   case 'readD':assert.ok(fields.length);dd=add(dd,fields.shift());break;
   default:throw Error(op);
  }
 }
 const a=add(d,x),b=add(h,y),id=P(1,9),B=P(0,id),U=P(I(5,1),9);
 const equations=[
  E(I(I(a,b),c),I(a,I(b,c))),E(I(0,a),0),E(I(1,P(a,b)),a),
  E(I(9,P(a,b)),b),E(I(E(a,b),B),a),E(I(E(a,b),U),I(b,E(a,b))),
  I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(I(a,c),I(b,c))),
  I(E(a,b),E(I(c,a),I(c,b))),I(E(I(1,a),I(1,b)),I(E(I(9,a),I(9,b)),E(a,b))),
  I(E(I(a,B),b),I(E(I(a,U),I(c,a)),E(a,E(b,c))))];
 assert.deepEqual([dd,hh,fields],[a,b,[]]);assert.equal(E(0,5),82);
 assert.equal(t,13948);assert.equal(t,I(82,1));
 assert.deepEqual(stack,equations.reverse().concat([2,O]));
}
const sites=JSON.parse(fs.readFileSync(path.join(__dirname,'native/source.sites.json'),'utf8'));
const rows=graph(sites),plan=certifyGraph(rows);formulas(plan);
const bad=structuredClone(rows);bad[3808][2]=3816;
assert.throws(()=>certifyGraph(bad),/literal block mismatch/);
const wrong=plan.slice();wrong[1]='copyD';assert.throws(()=>formulas(wrong));
console.log(JSON.stringify({sites:rows.length,macros:plan.length,counts:Object.fromEntries(
 [...new Set(plan)].map(k=>[k,plan.filter(p=>p===k).length])),coverage:'each row bound exactly once',
 negativeControls:['wrong guard branch rejected','wrong symbolic copy rejected']},null,2));
