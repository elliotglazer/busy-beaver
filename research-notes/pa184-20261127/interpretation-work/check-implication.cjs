'use strict';

function certify(lines) {
  const stack = [];
  const imp = (a,b) => [a,b];
  const eq = (a,b) => typeof a === 'string' ? a === b :
    Array.isArray(a) && Array.isArray(b) && eq(a[0],b[0]) && eq(a[1],b[1]);
  const sub = (a,b) => eq(a,b) || (Array.isArray(b) && (sub(a,b[0]) || sub(a,b[1])));
  function read(text, names) {
    let i=0;
    function node() {
      const c=text[i++];
      if (c === '>') return [node(),node()];
      if (c && names.includes(c)) return c;
      throw Error('invalid symbol');
    }
    const result=node();
    if (i !== text.length) throw Error('trailing symbols');
    return result;
  }
  const subst = (tree, args) => Array.isArray(tree) ?
    [subst(tree[0],args),subst(tree[1],args)] : args[tree];
  for (const [k,line] of lines.entries()) {
    const {v,g,f,i} = line;
    const require = (check,code) => { if (!check) throw Error(code+' at '+(k+1)); };
    require(/^[a-z]+$/.test(v) && new Set(v).size === v.length,'variables');
    const guards = g.map(t => {
      require(Array.isArray(t) && t.length===2,'guard');
      return [read(t[0],v),read(t[1],v)];
    });
    const bound = (a,b) => sub(a,b) || guards.some(([c,d]) => sub(a,c) && sub(d,b));
    function app(ref) {
      const [at,...tokens]=ref;
      require(Number.isInteger(at)&&at>=1&&at<=k,'earlier line');
      const src=stack[at-1];
      require(tokens.length===src.v.length,'arity');
      const terms=Object.fromEntries(tokens.map((t,j)=>[src.v[j],read(t,v)]));
      for (const [a,b] of src.guards) require(bound(subst(a,terms),subst(b,terms)),'unjustified dominance');
      return subst(src.tree,terms);
    }
    const expected=read(f,v);
    if (i[0] === 'r') {
      require(i.length===5,'row arity');
      const [a,b,c,u]=i.slice(1).map(t=>read(t,v));
      require(bound(u,a),'row outside dominance');
      require(eq(expected,imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c)))),'row formula');
    } else {
      require(i.length===3&&i[0]==='m','rule');
      const major=app(i[1]),minor=app(i[2]);
      require(eq(major,imp(minor,expected)),'MP mismatch');
    }
    stack.push({v,guards,tree:expected});
  }
  for (const [i,target] of [[13,'>a>ba'],[16,'>>>abaa'],[57,'>>a>bc>>ab>ac']]) {
    const line=stack[i-1];
    if (!line || line.guards.length || !eq(line.tree,read(target,line.v))) throw Error('missing goal '+i);
  }
  return stack.length;
}
if (typeof module !== 'undefined' && require.main === module) {
  const assert=require('node:assert/strict');
  const cert=require('./implication-templates.json');
  assert.equal(certify(cert),57);
  const badMP=structuredClone(cert);
  badMP[56].i[2][0]=13;
  assert.throws(()=>certify(badMP));
  const badGuard=structuredClone(cert);
  badGuard[1].g=[];
  assert.throws(()=>certify(badGuard), /dominance/);
  console.log(JSON.stringify({workingSchemata:57,K:13,Peirce:16,S:57,wrongMP:'rejected',missingGuard:'rejected'}));
}
