function auditRecords(spec,vm) {
  const shapes={Z:'0',S:'10a',F:'0',I:'101ab',A:'1101001ab',M:'11001ab',E:'1110001ab',
    Th:'1100a',W:'110100a',N:'10a',D:'1110001ab',NF:'110101001ab',VS:'111001001a1b1cd',Sub:'110110001a1b1cd'};
  function encode(term,seq=[]){
    if(typeof term==='string'){seq.push(term);return seq}
    for(const ch of shapes[term[0]]){
      if(ch==='0'||ch==='1')seq.push(Number(ch));else encode(term['abcd'.indexOf(ch)+1],seq);
    }
    return seq;
  }
  let p=0;const bs=vm.romBits;
  const get=()=>{if(p===bs.length)throw Error('truncated rule image');return bs[p++]};
  const field=()=>4*get()+2*get()+get();
  for(const r of spec.rules){
    const ts=[r.head,...r.premises].map(t=>encode(t));
    const vars=[...new Set(ts.flat().filter(x=>typeof x==='string'))];
    const expected=[];
    vars.forEach((v,j)=>expected.push('parse'+j));
    function term(seq){for(const x of [...seq].reverse())expected.push(typeof x==='number'?'bit'+x:'copy'+vars.indexOf(x))}
    term(ts[0]);expected.push('compare');
    for(const seq of ts.slice(1).reverse()){term(seq);expected.push('put')}
    const got=[];
    for(;;){
      if(!get()){got.push('bit'+get());continue}
      if(!get()){const name=get()?'parse':'copy';got.push(name+field());continue}
      if(!get()){got.push('compare');continue}if(!get()){got.push('put');continue}break;
    }
    if(expected.join(',')!==got.join(','))throw Error('rule mismatch '+r.name);
  }
  if(p!==bs.length)throw Error('trailing image bits');return {records:spec.rules.length,bits:p};
}
function checkToy(makeRom, reorder, order, wide, binary, compress, block) {
  const s={rules:[{name:'fixture',head:['Th',['F']],premises:[]}],goal:['Th',['F']]};
  const ref=makeRom(s),vm=reorder(ref,order(ref));
  const body=compress(binary(wide(vm),true).table).table,m=block(body,vm.initial,4).table;
  let q=0,p=0,n=0;const cells=new Set();
  while(q!==m.length/2&&n<2000000){const a=m[2*q+Number(cells.has(p))];if(a&1)cells.add(p);else cells.delete(p);
    q=a>>>2;p+=a&2?1:-1;n++}
  if(q!==m.length/2)throw Error('toy search failed to halt');return {states:q,steps:n};
}
function validateRectangle(table, duration, rows) {
  const states=table.length/2,w=2*duration+1;
  if(!Number.isSafeInteger(duration)||duration<0||rows.length!==duration+1)return false;
  for(let i=0;i<rows.length;i++){
    const [q,h,bits]=rows[i];
    if(!Number.isInteger(q)||q<0||q>states||!Number.isInteger(h)||h<0||h>=w||
       bits.length!==w||bits.some(x=>x!==0&&x!==1))return false;
    if(!i&&(q!==0||h!==duration||bits.some(b=>b)))return false;
    if(i===duration)return q===states;
    if(q===states)return false;
    const a=table[2*q+bits[h]], [nq,nh,nb]=rows[i+1];
    if(nq!==(a>>>2)||nh!==h+(a&2?1:-1))return false;
    for(let j=0;j<w;j++)if(nb[j]!== (j===h?a&1:bits[j]))return false;
  }return false;
}
function checkRectangles(){
  const t=Int32Array.of(7,4,8,10), z=[0,0,0,0,0], a=[0,0,1,0,0];
  const good=[[0,2,z],[1,3,a],[2,2,a]];
  if(!validateRectangle(t,2,good) ||validateRectangle(t,2,[good[0],[1,3,z],good[2]])||
     validateRectangle(t,2,[good[0],[1,2,a],good[2]])||validateRectangle(t,2,[good[0],good[1],[1,2,a]]))
    throw Error('flat history fixtures failed');
  return 4;
}
export { auditRecords, checkToy, validateRectangle, checkRectangles };
