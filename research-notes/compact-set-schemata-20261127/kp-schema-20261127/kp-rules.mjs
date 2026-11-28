import {zRules} from '../z1739-v4-20261127/frozen/rules.mjs';
const ops=Object.fromEntries('Z S F I A E M Th N W NF Sub BD D'.split(' ').map(tag=>[tag,(...args)=>[tag,...args]]));
const {Z,S,F,I,A,E,M,Th,N,W,NF,Sub,BD,D}=ops;
const neg=p=>I(p,F()),and=(p,q)=>neg(I(p,neg(q))),ex=(x,p)=>neg(A(x,neg(p)));
const allIn=(x,t,p)=>A(x,I(M(x,t),p)),someIn=(x,t,p)=>neg(allIn(x,t,neg(p)));
export function kpRules(strong,weak=false,simplify=false){
 const {rules,goal}=zRules();
 const out=rules.filter(r=>!['power-set','foundation','separation','empty-set'].includes(r.name));
 function add(name,head,...premises){out.push({name,head,premises});}
 const x='x',y='y',u='u',v='v',a='a',b='b';
 add('bounded-false',BD(F()));
 for(const op of [M,E])add('bounded-'+op(x,y)[0],BD(op(x,y)),N(x),N(y));
 add('bounded-imp',BD(I(a,b)),BD(a),BD(b));
 add('bounded-all',BD(allIn(x,y,a)),D(x,y),BD(a));
 // These four literal names are reserved; free schema parameters can be moved aside.
 const X=Z(),Y=S(X),U=S(Y),V=S(U);
 if(weak){
  for(const name of ['pairing','union']){
   const ix=out.findIndex(r=>r.name===name);
   out.splice(ix,1);
  }
  if(weak===true)add('weak-pair',Th(A(X,A(Y,ex(U,and(M(X,U),M(Y,U)))))));
  if(weak!==4)add('weak-union',Th(A(X,ex(U,allIn(Y,X,allIn(V,Y,M(V,U)))))));
 }
 const H=S(V),flatten=weak===4;
 const each=p=>flatten?allIn(H,U,allIn(X,H,p)):allIn(X,U,p);
 const some=p=>flatten?someIn(H,U,someIn(X,H,p)):someIn(X,U,p);
 const hit=someIn(Y,V,a),total=each(ex(Y,a));
 let bound=each(hit);
 if(strong)bound=and(bound,allIn(Y,V,some(a)));
 add(strong?'strong-bounded-collection':'bounded-collection',
   Th(A(U,I(total,ex(V,bound)))),BD(a),NF(V,a),...(flatten?[NF(H,a)]:[]));
 if(!strong){
  const b0=M(X,Y),b1=and(M(X,U),a);
  add('bounded-separation',Th(A(U,ex(Y,A(X,and(I(b0,b1),I(b1,b0)))))),BD(a),NF(Y,a));
 }
 if(weak===3 || weak===4)add('set-induction-rule',Th(a),Th(I(allIn(Y,X,b),a)),NF(Y,a),Sub(X,Y,a,b));
 else add('set-induction',Th(I(A(X,I(allIn(Y,X,b),a)),A(X,a))),W(a),W(b),NF(Y,a),Sub(X,Y,a,b));
 if(simplify){
  function nn(t){
   if(typeof t==='string')return t;
   const r=[t[0],...t.slice(1).map(nn)];
   if(r[0]==='I' && r[2][0]==='F' && Array.isArray(r[1]) && r[1][0]==='I' && r[1][2][0]==='F')return r[1][1];
   return r;
  }
  for(const r of out){
   if(!['extensionality','infinity','weak-union','strong-bounded-collection'].includes(r.name))continue;
   let f=r.head[1];
   while(f[0]==='A')f=f[2];
   r.head=Th(nn(f));
  }
 }
 return {rules:out,goal};
}





