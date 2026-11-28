import {zRules} from '../z1618-20261127/backend/rules.mjs';
import {makeRomProgram,reorder,frequencyOrder} from '../z1618-20261127/backend/stored.mjs';
import {build} from '../z1618-20261127/bytecode.mjs';
const F=['F'], n=i=>i?['S',n(i-1)]:['Z'];
const I=(p,q)=>['I',p,q], A=(i,p)=>['A',i,p], M=(i,j)=>['M',i,j], neg=p=>I(p,F);
const and=(p,q)=>neg(I(p,neg(q))), or=(p,q)=>I(neg(p),q), ex=(i,p)=>neg(A(i,neg(p)));
const iff=(p,q)=>and(I(p,q),I(q,p));
const original=zRules();
export function rules(mode='sandwich',guard='side'){
 if(mode==='original')return original;
 const [x,s,a,b]=[0,1,2,3].map(n);
 const p=guard==='bind'?A(s,'p'):'p';
 const subset=A(s,I(M(s,x),M(s,a))), union=ex(s,and(M(s,b),M(x,s)));
 const D=(mode.startsWith('power')||mode==='unique')?subset:or(subset,union);
 const body=(mode==='sandwich'||mode==='power')?and(I(M(x,s),p),I(D,I(p,M(x,s)))):iff(M(x,s),and(D,p));
 const C=I(p,M(x,s)), upper=A(x,I(M(x,s),p));
 const lowSubset=A(x,I(subset,C)), lowUnion=A(x,A(n(4),I(M(n(4),b),I(M(x,n(4)),C))));
 const rigid=A(b,I(A(x,iff(M(x,b),M(x,s))),['E',b,s]));
 const named=mode==='unique'?neg(A(s,I(upper,I(A(x,I(D,C)),I(rigid,F))))):mode==='split'?neg(A(s,I(upper,I(lowSubset,I(lowUnion,F))))):(mode==='continuation'||mode==='power-cont')?neg(A(s,I(upper,I(A(x,I(D,C)),F)))):ex(s,A(x,body));
 const r={name:mode,head:['Th',named],premises:[['W','p'],...(guard==='side'?[['NF',s,'p']]:[]),...(mode==='split'?[['NF',n(4),'p']]:[])]};
 return {rules:[...original.rules.filter(t=>!(mode==='unique'&&t.name==='extensionality')&&!['empty-set','pairing','union','power-set','foundation','separation'].includes(t.name)),r],goal:original.goal};
}
export function makeVM(m=0,flip=4,mode='sandwich',guard='side'){
 const named=rules(mode,guard),tokens=makeRomProgram(named).tokens;
 const spec={rules:named.rules.map(r=>({...r,head:tokens(r.head),premises:r.premises.map(p=>tokens(p))})),goal:tokens(named.goal)};
 const vm=build(spec,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,flip});
 return reorder(vm,frequencyOrder(vm));
}
