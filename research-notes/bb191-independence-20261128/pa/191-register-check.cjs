'use strict';

// Register semantics of the 191-state pointed-adjunction source.
// Usage: node 191-register-check.cjs [/path/to/busy-beaver-release]
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

function readGraph(source) {
  const defs = new Map();
  for (const m of source.matchAll(/^def (\w+) : Tree := \.node (.+)$/gm)) {
    const fields = m[2].trim().replace(/\(\.leaf \(\.(\w+)(?: (\d+))?\)\)/g,
      (_,op,r) => op+(r||'')).split(' ');
    assert.equal(fields.length,2);
    defs.set(m[1],fields);
  }
  const nodes={};
  const convert=x=>{
    if(nodes[x]) return nodes[x];
    const m=/^(inc|dec|breakTo|continueTo)(\d+)$/.exec(x);
    if(!m){assert.equal(x,'halt');return {op:['halt']};}
    return {op:[m[1],Number(m[2])]};
  };
  for(const [k,[x,y]] of defs) nodes[k]={l:convert(x),r:convert(y)};
  nodes.trie=nodes.node172;
  const leaves=[], index=new Map();
  function walk(n,p) {
    if(n.op) {index.set(p.replace(/0+$/,''),leaves.length);leaves.push([p,n.op.join('')]);return;}
    walk(n.l,p+'0');walk(n.r,p+'1');
  }
  walk(compileGate(nodes),'');
  assert.equal(leaves.length,3966);
  assert.equal(index.size,3966);
  const at = p => {
    const result=index.get(p.replace(/0+$/,''));
    assert.ok(Number.isInteger(result));
    return result;
  };
  const next = p => { const j=p.lastIndexOf('0'); return j<0?0:at(p.slice(0,j)+'1'); };
  const cut = (p,b,k) => {
    while (k--) { const j=p.lastIndexOf(b); assert.ok(j>=0); p=p.slice(0,j); }
    return p;
  };
  return leaves.map(([p,op]) => {
    const m=/^(inc|dec|breakTo|continueTo)(\d+)$/.exec(op);
    if (!m) { assert.equal(op,'halt'); return ['h']; }
    const k=Number(m[2]);
    switch(m[1]) {
      case 'inc': return ['i',k,next(p)];
      case 'dec': return ['d',k,next(cut(p,'0',1)),next(p)];
      case 'breakTo': return ['j',next(cut(p,'0',k))];
      case 'continueTo': return ['j',at(cut(p,'1',k))];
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
  const covered=Array(3966).fill(0);
  const match=(q,chunk)=>chunk.every((e,i)=>JSON.stringify(e)===JSON.stringify(rows[q+i]));
  function bind(q,chunk) {
    assert.ok(match(q,chunk),'literal block mismatch at PC '+q);
    for (let i=0;i<chunk.length;i++) assert.equal(covered[q+i]++,0,'overlap');
  }
  // Shift's postlude starting at zero checks H against X; equality is the halt branch.
  bind(0,test(0,10,11)); bind(10,[['h']]); bind(11,read(11,W,H));
  bind(25,[dec(L,27,26),j(34),...move(27,N,[L,X]),inc(N,32),dec(X,34,33),j(31)]);
  bind(34,read(34,L,A)); bind(48,[dec(A,3954,49),dec(A,3847,50)]);
  const plan=[];
  for (let q=50;q<3812;) {
    const choices=macros.map(([op,make])=>[op,make(q)]).filter(([,c])=>match(q,c));
    assert.equal(choices.length,1,'ambiguous macro PC '+q);
    const [op,chunk]=choices[0]; bind(q,chunk); plan.push(op); q+=chunk.length;
  }
  bind(3812,move(3812,A,[Y,X]));
  bind(3816,test(3816,3826,3828)); bind(3826,move(3826,T,[]));
  bind(3828,move(3828,Y,[X])); bind(3831,move(3831,D,[H]));
  bind(3834,test(3834,3844,3846)); bind(3844,move(3844,T,[])); bind(3846,[j(3953)]);
  bind(3847,read(3847,L,D)); bind(3861,push(3861)); bind(3880,copy(3880,D)); bind(3887,cons(3887));
  bind(3914,move(3914,T,[X])); bind(3917,test(3917,3927,3953)); bind(3927,push(3927));
  bind(3946,copy(3946,D)); bind(3953,[j(25)]);
  bind(3954,move(3954,T,[X])); bind(3957,move(3957,H,[T,X])); bind(3961,move(3961,X,[H]));
  bind(3964,[inc(X,3965),j(0)]);
  assert.ok(covered.every(x=>x===1));
  assert.ok(plan.length>264);
  return plan;
}

// Expression trees use formulas I(x,y)=4p(x,y), successor, sum and atoms.
// Hash consing makes identity of symbolic expression trees an integer comparison.
function certifyFormulas(plan) {
  const ids=new Map();
  const node=(...xs)=>{
    const k=xs.join(':');
    if (!ids.has(k)) ids.set(k,ids.size);
    return ids.get(k);
  };
  const zero=node('zero'), succ=t=>node('succ',t), one=succ(zero);
  const I=(a,b)=>node('I',a,b), plus=(a,b)=>a===zero?b:b===zero?a:node('plus',a,b);
  const mem=(a,b)=>succ(I(a,b)), U=(a,b)=>succ(succ(I(b,a)));
  const E=(a,b)=>succ(succ(succ(I(a,b))));
  const neg=a=>I(a,one), and=(a,b)=>neg(I(a,neg(b))), ex=(r,p)=>neg(U(r,neg(p)));
  const [old,c,d,h,y,x]=['t','c','d','h','y','x'].map(a=>node('atom',a));
  const fields=[y,x]; let t=old, dd=d, hh=h; const stack=[];
  for (const op of plan) {
    switch(op) {
      case 'push': stack.unshift(t); t=zero; break;
      case 'cons': assert.ok(stack.length); t=I(stack.shift(),t); break;
      case 'copyA': t=plus(t,c); break;
      case 'copyD': t=plus(t,dd); break;
      case 'copyH': t=plus(t,hh); break;
      case 'incT': t=succ(t); break;
      case 'readD': assert.ok(fields.length); dd=plus(dd,fields.shift()); break;
      case 'readH': assert.ok(fields.length); hh=plus(hh,fields.shift()); break;
      default: throw Error('unknown AX operation');
    }
  }
  assert.equal(fields.length,0);
  const D0=plus(d,x), H0=plus(h,y);
  assert.equal(dd,D0); assert.equal(hh,H0);
  const head1=I(ex(D0,U(D0,H0)),H0);
  const head2=I(U(D0,U(c,H0)),U(c,U(D0,H0)));
  const head3=I(mem(H0,D0),I(E(H0,c),mem(c,D0)));
  const head4=I(E(H0,D0),I(mem(c,H0),mem(c,D0)));
  const head5=ex(D0,E(H0,D0));
  const head6=I(U(D0,c),I(U(D0,I(c,H0)),U(D0,H0)));
  const rho=I(I(I(H0,d),D0),I(I(D0,H0),I(c,H0)));
  assert.deepEqual(stack,[head6,head5,head4,head3,head2,head1,rho,U(d,h),old]);
  const a=H0,b=D0;
  const delta=I(E(a,b),U(c,E(a,b))), v=I(mem(a,b),U(c,mem(a,b)));
  const point=I(c,mem(c,b));
  const sep=U(b,and(I(mem(a,b),point),I(mem(c,b),I(neg(mem(a,b)),c))));
  const q=U(c,I(sep,neg(point)));
  assert.equal(t,neg(I(delta,I(v,q))));
  return {macroOperations:plan.length,stackHeads:stack.length,expressionNodes:ids.size};
}


const root=process.argv[2]||path.resolve(__dirname,'../../..');
const {compileGate}=require(path.join(path.resolve(root),'research-notes/pointed-adjunction-20261128/gate.cjs'));
const src=fs.readFileSync(path.join(root,'machines/pa184/inputs/Program.lean'),'utf8');
assert.equal(require('node:crypto').createHash('sha256').update(src).digest('hex'),'024e667ca069ff6a58c492f23ff8b38c8a73ba1306f3ac062655d941ed52edfa');
const rows=readGraph(src), plan=certifyGraph(rows), report=certifyFormulas(plan);
for(const [pc,field] of [[48,2],[3816,2],[3834,2],[10,0]]) {
    const wrong=structuredClone(rows);wrong[pc][field]=0;
    assert.throws(()=>certifyGraph(wrong));
}
const wrong=plan.slice(); wrong[1]='copyD';assert.throws(()=>certifyFormulas(wrong));
console.log(JSON.stringify({sites:rows.length,...report,negativeControls:5}));
