import {kpRules} from '../kp-rules.mjs';
const C=(n,...args)=>[n,...args], I=(p,q)=>C('I',p,q),A=(x,p)=>C('A',x,p),M=(x,y)=>C('M',x,y);
const F=C('F'),neg=p=>I(p,F),and=(p,q)=>neg(I(p,neg(q))),ex=(x,p)=>neg(A(x,neg(p)));
const each=(x,t,p)=>A(x,I(M(x,t),p)),some=(x,t,p)=>neg(each(x,t,neg(p)));
const names=[C('Z')];while(names.length<6)names.push(C('S',names[names.length-1]));
const [X,Y,H,U,V]=names, seed=X,relation='a';
const nn=t=>{
 if(typeof t==='string')return t;
 const [op,...rest]=t, args=rest.map(nn);
 if(op==='I'&&args[1][0]==='F'&&args[0][0]==='I'&&args[0][2][0]==='F')return args[0][1];
 return C(op,...args);
};
export function hullRules(shallow=false){
 const {rules,goal}=kpRules(true,3,true);
 const retained=rules.filter(r=>!['weak-union','strong-bounded-collection'].includes(r.name));
 const total=A(X,ex(Y,relation));
 const trans=each(X,H,each(Y,X,M(Y,H)));
 const exact=and(each(X,U,some(Y,V,relation)),each(Y,V,some(X,U,relation)));
 const relevant=I(neg(C('E',U,seed)),M(U,seed));
 const close=shallow?A(U,I(relevant,some(V,H,exact))):each(U,H,some(V,H,exact));
 const schema=nn(I(total,ex(H,and(M(seed,H),and(trans,close)))));
 retained.push({name:'cumulative-exact-witness-pools',head:C('Th',schema),premises:[C('BD',relation),...[H,U,V].map(v=>C('NF',v,relation))]});
 return {rules:retained,goal};
}

