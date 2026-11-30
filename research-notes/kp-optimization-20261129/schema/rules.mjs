import {readFileSync} from 'node:fs';

export function rules(variant = 'serial-diagonal') {
  const input = JSON.parse(readFileSync(new URL('../../kp-fused-20261128/rules.json', import.meta.url)));
  const Z=['Z'], y=['S',Z], z=['S',y];
  const M=(a,b)=>['M',a,b], I=(a,b)=>['I',a,b], A=(a,b)=>['A',a,b], F=['F'];
  const neg=a=>I(a,F), ex=(v,a)=>neg(A(v,neg(a)));
  const allIn=(v,s,a)=>A(v,I(M(v,s),a));
  // A nonempty set with a membership successor for each of its elements.
  // ¬∀i ((∀x ¬x∈i) ∨ ¬(∀x∈i (∃y∈i x∈y))), expanded without double negation.
  const successor=neg(A(z,I(M(z,Z),neg(M(y,z)))));
  const serial=allIn(y,Z,successor);
  const inhabited=neg(A(y,neg(M(y,Z))));
  const serialInfinity=neg(A(Z,I(inhabited,neg(serial))));
  const ext=I(allIn(z,Z,M(z,y)),I(allIn(z,y,M(z,Z)),['E',Z,y]));
  const set=variant.includes('serial'), unchecked=!variant.includes('typed');
  const equality=!variant.includes('oldeq');
  const diagonal=variant.includes('diagonal');
  const drop=new Set(equality?['reflexivity','transitivity']:[]);
  const compact=variant.includes('compact');
  if(compact)for(const name of ['K','S','Peirce'])drop.add(name);
  if(diagonal){
    drop.delete('reflexivity');
    for(const name of ['symmetry','transitivity','hit','miss','unchanged','identity-sub','sub-E','sub-M','sub-imp','sub-all'])drop.add(name);
  }
  input.rules=input.rules.filter(rule=>!drop.has(rule.name) && (!unchecked||!['N','W'].includes(rule.head[0]))).map(rule=>{
    const next={...rule,premises:rule.premises.filter(p=>!unchecked||!['N','W'].includes(p[0]))};
    if(set && rule.name==='infinity') {next.name='serial-infinity'; next.head=['Th',serialInfinity];}
    if(compact && rule.name==='infinity'){
      const guard=I(M(y,Z),M(y,z));
      next.head=['Th',ex(Z,A(y,neg(A(z,I(M(z,Z),neg(guard))))))];
    }
    if(equality && rule.name==='extensionality') next.head=['Th',ext];
    if(diagonal && rule.name==='instantiation'){
      next.name='self-instantiation'; next.head=['Th',I(A('x','a'),'a')]; next.premises=[];
    }
    if(diagonal && rule.name==='set-induction-rule'){
      next.name='diagonal-set-induction';
      const atMember=A(Z,I(['E',Z,y],'a'));
      next.premises=[['Th',I(allIn(y,Z,atMember),'a')],['NF',y,'a']];
    }
    return next;
  });
  if(diagonal){
    input.rules.push({name:'equality-left',head:['Th',I(['E','x','y'],I(['E','x','z'],['E','y','z']))],premises:[]});
    input.rules.push({name:'diagonal-witness',head:['Th',ex('x',['E','x','y'])],premises:[]});
  }
  if(compact)input.rules.push({name:'lukasiewicz',head:['Th',I(I(I('p','q'),'r'),I(I('r','p'),I('s','p')))],premises:[]});
  return input;
}
