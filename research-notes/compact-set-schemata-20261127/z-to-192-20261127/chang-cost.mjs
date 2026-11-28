import fs from 'node:fs';
import {zRules} from '../z1618-20261127/backend/rules.mjs';

// Constructor operations are precisely those in the numerical appendix of ZF192.
const I=(a,b)=>['I',a,b], M=(a,b)=>['M',a,b], E=(a,b)=>['E',a,b], Q=(i,p)=>['Q',p,i];
const F=1, neg=p=>I(p,F), and=(p,q)=>neg(I(p,neg(q))), or=(p,q)=>I(neg(p),q), ex=(i,p)=>neg(Q(i,neg(p)));
const x=1,a=2,b=3,P='p',s=['+',P,4],y=s;
const upper=I(M(x,s),P), support=I(P,M(x,s)), subset=Q(y,I(M(y,x),M(y,a)));
const low=I(subset,support), union=ex(y,and(M(y,b),M(x,y))), mask=or(subset,union);
const unary=neg(Q(s,I(Q(x,upper),I(Q(x,low),F))));
const binary=neg(Q(s,I(Q(x,upper),I(Q(x,I(mask,support)),F))));
const kP='p',kD='d',kH='h';
const kB=Q(kH,I(kP,neg(Q(kH,I(kP,I(M(kH,kP),F))))));
const kS=Q(kD,I(Q(kP,I(M(kP,kD),M(kP,kH))),kB));
const kBody=Q(kH,I(M(kH,kP),neg(Q(kD,I(kP,I(kS,F))))));
const cmp=3,rigid=Q(cmp,I(Q(x,and(I(M(x,cmp),M(x,s)),I(M(x,s),M(x,cmp)))),E(cmp,s)));
const unaryRigid=neg(Q(s,I(Q(x,upper),I(Q(x,low),I(rigid,F)))));
const original=neg(I(I(E(kH,kD),Q(kP,E(kH,kD))),I(I(M(kH,kD),Q(kP,M(kH,kD))),Q(kP,I(kBody,I(I(kP,M(kH,kP)),F))))));
function conv(t){
 const [f,u,v]=t;
 switch(f){case 'F':return F;case 'Z':return 0;case 'S':return 1+conv(u);
 case 'I':return I(conv(u),conv(v));case 'M':return M(conv(u),conv(v));case 'E':return E(conv(u),conv(v));case 'A':return Q(conv(u),conv(v));default:throw Error(f);}
}
function circuit(term) {
 const seen=new Map(),instructions=[],expanded={},counts={};
 function visit(t){
  if(!Array.isArray(t))return {input:t};
  expanded[t[0]]=(expanded[t[0]]??0)+1;
  const left=visit(t[1]),right=visit(t[2]),key=JSON.stringify([t[0],left,right]);
  if(!seen.has(key)){counts[t[0]]=(counts[t[0]]??0)+1;seen.set(key,instructions.length);instructions.push([t[0],left,right]);}
  return {ref:seen.get(key)};
 }
 const out=visit(term);
 return {uniqueOps:instructions.length,expandedOps:Object.values(expanded).reduce((u,v)=>u+v,0),counts,out,instructions};
}
const fixed=Object.fromEntries(zRules().rules.filter(r=>['extensionality','infinity'].includes(r.name)).map(r=>[r.name,conv(r.head[1])]));
const bundled=and(fixed.infinity,unaryRigid);
const all=Object.fromEntries(Object.entries({original,unary,binary,unaryRigid,bundled,...fixed}).map(([k,v])=>[k,circuit(v)]));
fs.writeFileSync(new URL('chang-circuits.json',import.meta.url),JSON.stringify(all,null,2));
console.log(Object.fromEntries(Object.entries(all).map(([n,c])=>[n,[c.uniqueOps,c.expandedOps]])));
