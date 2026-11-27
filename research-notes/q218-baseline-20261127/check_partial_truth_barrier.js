'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const F = ['F'], Z = ['Z'], One = ['S', Z];
const V = x => ['V', x];
const I = (a,b) => ['I',a,b];
const E = (a,b) => ['E',a,b];
const U = (x,a) => ['U',x,a];
const N = a => I(a,F);
const And = (a,b) => N(I(a,N(b)));
const Or = (a,b) => I(N(a),b);
const Top = I(F,F);
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const nodes = a => Array.isArray(a) ? 1+a.slice(1).reduce((s,b)=>s+nodes(b),0) : 0;
const Good = x => Or(E(V(x),Z),E(V(x),One));
function matrix(n, table) {
  let a = F;
  for(let mask=0;mask<(1<<n);mask++) if((table>>mask)&1) {
    let c=Top;
    for(let j=0;j<n;j++) {
      let atom=E(V(j),One);
      c=And(c, ((mask>>j)&1)?atom:N(atom));
    }
    a=Or(a,c);
  }
  return a;
}
function translate(n,table,prefix) {
  let a=matrix(n,table);
  for(let j=n-1;j>=0;j--)
    a=((prefix>>j)&1)?N(U(j,I(Good(j),N(a)))):U(j,I(Good(j),a));
  return a;
}
function boolEval(n,table,prefix,j=0,mask=0) {
  if(j===n) return !!((table>>mask)&1);
  let a=boolEval(n,table,prefix,j+1,mask);
  let b=boolEval(n,table,prefix,j+1,mask|(1<<j));
  return ((prefix>>j)&1)?a||b:a&&b;
}
function term(t,env) {
  if(t[0]==='Z') return 0;
  if(t[0]==='S') return term(t[1],env)+1;
  if(t[0]==='V') return env[t[1]];
  throw Error('bad term');
}
function evalArithmetic(a,domain,env=[]) {
  switch(a[0]) {
    case 'F':return false;
    case 'E':return term(a[1],env)===term(a[2],env);
    case 'I':return !evalArithmetic(a[1],domain,env)||evalArithmetic(a[2],domain,env);
    case 'U': {
      const old=env[a[1]];
      for(let z=0;z<domain;z++) {
        env[a[1]]=z;
        if(!evalArithmetic(a[2],domain,env)) {env[a[1]]=old;return false;}
      }
      env[a[1]]=old;return true;
    }
    default:throw Error('bad formula');
  }
}
function identityProof(a) {
  const k=(x,y)=>I(x,I(y,x));
  const s=(x,y,z)=>I(I(x,I(y,z)),I(I(x,y),I(x,z)));
  return [
    {rule:'K',a,b:I(a,a),f:k(a,I(a,a))},
    {rule:'K',a,b:a,f:k(a,a)},
    {rule:'S',a,b:I(a,a),c:a,f:s(a,I(a,a),a)},
    {rule:'MP',minor:0,major:2,f:I(I(a,I(a,a)),I(a,a))},
    {rule:'MP',minor:1,major:3,f:I(a,a)}
  ];
}
function checkProof(rows) {
  for(let i=0;i<rows.length;i++) {
    const r=rows[i];let f;
    if(r.rule==='K')f=I(r.a,I(r.b,r.a));
    else if(r.rule==='S')f=I(I(r.a,I(r.b,r.c)),I(I(r.a,r.b),I(r.a,r.c)));
    else {
      assert(r.rule==='MP'&&r.minor<i&&r.major<i);
      const a=rows[r.minor].f, b=rows[r.major].f;
      assert(b[0]==='I'&&same(a,b[1]));
      f=b[2];
    }
    assert(same(f,r.f));
  }
  return true;
}
let cases=0,domainChecks=0,proofChecks=0,maxProofRatio=0;
for(let n=0;n<=3;n++) {
  for(let table=0;table<(1<<(1<<n));table++)
    for(let prefix=0;prefix<(1<<n);prefix++) {
      const a=translate(n,table,prefix);
      const expect=boolEval(n,table,prefix);
      for(const domain of [2,3,5]) {
        assert.equal(evalArithmetic(a,domain),expect);domainChecks++;
      }
      const p=identityProof(a);checkProof(p);
      assert(same(p[4].f,I(a,a)));
      maxProofRatio=Math.max(maxProofRatio,p.reduce((s,r)=>s+nodes(r.f),0)/nodes(a));
      proofChecks++;cases++;
    }
}
let finiteFunctions=0;
for(let d=1;d<=6;d++) {
  const count=d**d;
  for(let code=0;code<count;code++) {
    let x=code;const outputs=[];
    for(let k=0;k<d;k++){outputs.push(x%d);x=Math.floor(x/d);}
    const injective=new Set(outputs).size===d;
    const avoidsZero=outputs.every(x=>x!==0);
    assert(!(injective&&avoidsZero));finiteFunctions++;
  }
}
const receipt={
  status:'PASS',purpose:'Independent finite checks of the guarded-QBF reduction and five-row ordinary Hilbert identity proof; not a full G packet or a consistency detector.',
  qbf_cases:cases,guarded_semantics_checks:domainChecks,hilbert_identity_checks:proofChecks,
  checked_finite_domains:[2,3,5],maximum_formula_nodes_ratio: maxProofRatio,
  finite_successor_functions_checked:finiteFunctions,
  finite_model_test_scope:'No successor on domains 1..6 is both injective and avoids 0; general argument is the finite pigeonhole principle.',
  conditional_complexity_claim:'Polynomial full Boolean-subformula truth output would imply P=PSPACE. No P!=PSPACE assertion.',
  general_truth_claim_scope:'Only full Q-model-compatible truth output for arbitrary valid proof subformulas; excludes no root-only or refutation-promised certificate route.'
};
fs.writeFileSync(path.join(__dirname,'partial-truth-barrier-checks.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt,null,2));
