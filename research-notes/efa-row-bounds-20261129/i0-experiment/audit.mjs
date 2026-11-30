// Decode the generated rule ROM a second way and verify the prefix code
// for every constructor used by a given sort.
export function auditImage(spec,vm) {
  const tags={},groups=[['S'],['I','A','M','E','Rel'],['Th','N','W','D','NF','VS','Sub','Args','FreshArgs','SubArgs']];
  const arities={S:1,I:2,A:2,M:2,E:2,Rel:2,Th:1,N:1,W:1,D:2,NF:2,Sub:4,VS:4,Args:1,FreshArgs:2,SubArgs:4};
  if(spec.rules.some(r=>r.head[0]==='Def')){groups[2].push('Def');arities.Def=2;}
  const leaf=[0];
  for(const group of groups){
    const used=new Set();
    for(const name of group) {
      const xs=Array.from({length:arities[name]},(_,i)=>'var'+i),word=vm.tokens([name,...xs]);
      let i=1, debt=1;if(word[0]!==1)throw Error('missing pair node');
      while(debt){if(word[i]!==0&&word[i]!==1)throw Error('incomplete tag');debt+=word[i++]?1:-1;}
      const tag=word.slice(1,i); if(used.has(tag.join('')))throw Error('tag collision');used.add(tag.join(''));tags[name]=tag;
      const shape=[];for(let j=0;j<xs.length;j++){if(j+1<xs.length)shape.push(1);shape.push(xs[j]);}
      if(JSON.stringify(shape)!==JSON.stringify(word.slice(i)))throw Error('bad argument framing');
    }
  }
  if(vm.tokens(['Z']).join('')!=='0'||vm.tokens(['F']).join('')!=='0')throw Error('bad nullary tag');
  function encode(t) {
    if(typeof t==='string')return [t];if(t[0]==='F'||t[0]==='Z')return leaf;
    if(t[0]==='Pair'){
      if(t.length!==3)throw Error('malformed raw pair');
      return [1,...encode(t[1]),...encode(t[2])];
    }
    const out=[1,...tags[t[0]]];if(arities[t[0]]!==t.length-1)throw Error('bad rule arity');
    for(let j=1;j<t.length;j++){if(j+1<t.length)out.push(1);out.push(...encode(t[j]));}return out;
  }
  let p=0;const get=()=>{if(p===vm.romBits.length)throw Error('truncated ROM');return vm.romBits[p++];};
  for(const r of spec.rules){
    const [head,...body]=[r.head,...r.premises].map(encode),vars=[...new Set([head,...body].flat().filter(t=>typeof t==='string'))];
    const expected=vars.map((_,i)=>'parse'+i),actual=[];
    function term(seq){for(const b of seq.toReversed())expected.push(typeof b==='number'?'bit'+b:'copy'+vars.indexOf(b));}
    term(head);expected.push('compare');for(const b of body.toReversed()){term(b);expected.push('put');}
    for(;;){if(!get()){actual.push('bit'+get());continue;}
      if(!get()){const op=get()?'parse':'copy';actual.push(op+(4*get()+2*get()+get()));continue;}
      if(!get()){actual.push('compare');continue;}if(!get()){actual.push('put');continue;}break;}
    if(expected.join(',')!==actual.join(','))throw Error('rule mismatch: '+r.name);
  }
  if(p!==vm.romBits.length)throw Error('excess ROM');
  return {records:spec.rules.length,bits:p};
}

