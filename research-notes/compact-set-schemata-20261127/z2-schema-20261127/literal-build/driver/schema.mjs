import {zRules} from '../z1618-20261127/backend/rules.mjs';
import {makeRomProgram,reorder,frequencyOrder} from '../z1618-20261127/backend/stored.mjs';
import {build} from '../z1618-20261127/bytecode.mjs';
const n=i=>i?['S',n(i-1)]:['Z'];
const F=['F'],I=(p,q)=>['I',p,q],neg=p=>I(p,F), A=(i,p)=>['A',i,p], M=(i,j)=>['M',i,j], E=(i,j)=>['E',i,j];
const and=(p,q)=>neg(I(p,neg(q))), or=(p,q)=>I(neg(p),q), ex=(i,p)=>neg(A(i,neg(p))), iff=(p,q)=>and(I(p,q),I(q,p));
export function rules(){
 const base=zRules(), [c,x,y,u,t]=[0,1,2,3,4].map(n);
 const seed=ex(x,and(M(x,c),neg(M(x,x))));
 const pair=A(t,iff(M(t,u),or(E(t,x),E(t,y))));
 const closed=A(x,I(M(x,c),A(y,I(M(y,c),ex(u,and(M(u,c),pair))))));
 const limit=base.rules.findIndex(r=>r.name==='extensionality');
 if(limit<0)throw Error('missing theory boundary');
 const named=key=>base.rules.find(r=>r.name===key);
 return {rules:[...base.rules.slice(0,limit),named('extensionality'),
    {name:'pair-closed-seed',head:['Th',ex(c,and(seed,closed))],premises:[]},
    named('separation')],goal:base.goal};
}
export function makeVM(m=0,flip=4){
 const named=rules(),tokens=makeRomProgram(named).tokens;
 const spec={rules:named.rules.map(r=>({...r,head:tokens(r.head),premises:r.premises.map(p=>tokens(p))})),goal:tokens(named.goal)};
 const vm=build(spec,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,flip});
 return reorder(vm,frequencyOrder(vm));
}
