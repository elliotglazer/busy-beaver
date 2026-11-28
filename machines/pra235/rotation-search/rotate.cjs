'use strict';
const fs = require('node:fs'), path=require('node:path');
const read=file=>fs.readFileSync(path.join(__dirname,'../pra235',file),'utf8');
const write=(file,data)=>fs.writeFileSync(path.join(__dirname,file),JSON.stringify(data)+'\n');
const S=JSON.parse(read('body-0.sites.json'));
const T=new Map(), incoming=new Map();
for(const line of read('../pra241/edited-native.tm').trim().split(/\r?\n/)){
 const [q,b,w,d,t]=line.split(' ');
 if(!T.has(+q))T.set(+q,[]);
 T.get(+q)[+b]=[+w,d==='R'?1:-1,+t];
 if(!incoming.has(+t))incoming.set(+t,[]);incoming.get(+t).push([+q,+b]);
}
const states=[...T.keys()];
const strip=p=>p.replace(/0+$/,'');
function cfg(src){const m=new Map(src.map(([p],i)=>[strip(p),i])), out=[];
 const cut=(p,b,n)=>{while(n--){const j=p.lastIndexOf(b);if(j<0)return '!';p=p.slice(0,j);}return p;};
 const after=p=>{const j=p.lastIndexOf('0');if(j<0)return -2;return m.get(strip(p.slice(0,j)+'1'))??-2;};
 for(const[p,o,a]of src)out.push(o==='CH'?[]:o==='CI'?[after(p)]:o==='CD'?[after(cut(p,'0',1)),after(p)]:o==='CB'?[after(cut(p,'0',a))]:[m.get(strip(cut(p,'1',a)))??-2]);
 return out;
}
const original=cfg(S),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const raw241=new Map(T);
for(const [q,b,w,d,t] of JSON.parse(read('body-0.json')).changes){
 const z=T.get(q).slice();z[b]=[w,d,t];T.set(q,z);
}
const crypto=require('node:crypto');
const protectedQ=new Set([0,1,2,3,16,22,25,32,33,36,40,48,51,54,55,60,64,66,74,84,94,97,113,198]);
function signature(rs){return rs[0].join()+'/'+rs[1].join();}
function liveTab(A){
 const inc=new Map(),live=new Set([74]),order=[74];for(const q of order)for(const [,,t] of A.get(q)){
  inc.set(t,(inc.get(t)||0)+1);if(t!==254&&!live.has(t)){live.add(t);order.push(t);}
 }return [order,inc];
}
function options(A,neutral){
 const [order,inc]=liveTab(A),byKey=new Map();
 for(const q of order){const k=signature(A.get(q));if(!byKey.has(k))byKey.set(k,[]);byKey.get(k).push(q);}
 const out=[];
 for(const q of order)for(const d of [0,1]){
  if(q<84||protectedQ.has(q))continue;
  const rs=A.get(q),[w,m,x]=rs[d];if(w!==d||m!==1||x===q||!A.has(x)||protectedQ.has(x))continue;
  const xx=A.get(x);const [w2,m2,tt]=xx[1-d];if(w2!==1-d||m2!==1)continue;
  const sub=rs.slice();sub[d]=[d,1,tt];
  let choices=(byKey.get(signature(sub))||[]).filter(t=>t!==q&&t!==x);
  if(neutral&&inc.get(x)===1&&x>=84)choices=choices.concat(x);
  for(const k of choices){
    const qrow=rs.slice();qrow[d]=xx[d];qrow[1-d]=[1-d,1,k];
    const edits=[[q,qrow]];if(k===x)edits.push([x,sub]);
    out.push({q,d,x,k,edits});
  }
 }
 return out;
}
function transported(S,T,q,d,intermediate=false){
const at=new Map([['',84]]), tree=new Map();
for(const [p,op,arg]of S){tree.set(p,[op,arg]);for(let j=1;j<p.length;j++){
 const s=p.slice(0,j);if(at.has(s))continue;
 let q=at.get(s.slice(0,-1)),h=j-1,ok=false;
 const bits=[1,...[...s].map(Number)],tape=bits.slice();
 for(let k=0;k<128;k++){if(q<0||q===254||h< -1||h>=j)break;
 const[w,d,t]=T.get(q)[tape[h+1]];tape[h+1]=w;h+=d;q=t;
 if(h===j){ok=tape.every((v,i)=>v===bits[i]);break;}}
 at.set(s,ok?q:-1);
}}
 const cutset=new Set([...at].filter(([,state])=>state===q).map(([p])=>p));
 if(!cutset.size)return null;
 const dest=[];let ill=false;
 for(const [p,op,arg]of S){let out='',i=0;
  while(i<p.length){if(!cutset.has(p.slice(0,i))){out+=p[i++];continue;}
   const v=+p[i++];if(v!==d){out+=String(v)+String(v);continue;}
   if(i===p.length){ill=true;break;}
   const u=+p[i++];out+=u===d?String(d):String(1-d)+String(d);
  }dest.push([out,op,arg]);}
 if(ill)return null;
 const cfg2=cfg(dest),diff=cfg2.reduce((a,v,j)=>a+!eq(v,original[j]),0);
return intermediate||(!diff&&dest[50][0]===bootPath)?dest:null;
}
function quotient(table){const order=[74],seen=new Set([74]);for(const q of order)for(const row of table.get(q)){const t=row[2];if(t!==254&&!seen.has(t)){seen.add(t);order.push(t);}}
 let g=new Map(order.map(q=>[q,0]));g.set(254,-1);
 for(;;){const keys=new Map(),h=new Map([[254,-1]]);let changed=false;for(const q of order){const key=table.get(q).map(([w,d,t])=>[w,d,g.get(t)].join()).join('/');if(!keys.has(key))keys.set(key,keys.size);const v=keys.get(key);h.set(q,v);if(v!==g.get(q))changed=true;}if(!changed)return keys.size;g=h;}}
const P=[6,2,0,4,3,7,8,5,1],origin=256,width=512;
const W=(fn,src,i,gap,vs)=>{ let k=origin;fn(k-1,1);
 for(const b of src[i][0])fn(k++,Number(b));
 k=origin+64+gap;fn(k++,1);
 for(const n of vs){k++;for(let j=0;j<=n;j++)fn(k++,1);}
};
const cases=S.flatMap(([,op],i)=>(op==='CD'?[1,0]:[-1]).map(z=>[i,z]));
let rejection=null;function concrete(src,tab,bodyOnly=false){rejection=null;
 const A=new Int32Array(2*(Math.max(...states)+1)),B=new Int8Array(2*(Math.max(...states)+1)),C=new Int8Array(2*(Math.max(...states)+1));
 for(const [q,rs]of tab)for(let bit=0;bit<2;bit++){const k=2*q+bit;[B[k],C[k],A[k]]=rs[bit];}
 if(A[0]===0)throw Error('rows');
 if(!bodyOnly){const targetBoot=JSON.parse(read('../pra243/native/startup.json')).complete_frame.relative_ones;
 const ones=new Set();let bq=74,bh=0;
 for(let n=0;n<128812;n++){const k=2*bq+Number(ones.has(bh));if(B[k])ones.add(bh);else ones.delete(bh);bh+=C[k];bq=A[k];if(bq===254){rejection="boot halted";return false;}}
 if(bq!==84||bh!==-2||ones.size!==targetBoot.length||!targetBoot.every(x=>ones.has(x+bh))){rejection="boot mismatch";return false;}
 }for(const[i,z]of cases){const [p,op,arg]=src[i],n=i%6+2,vr=P[arg];const j=original[i][op==='CD'?1-z:0]??-1;
  const vs=Array.from({length:12},(_,k)=>(i+2*k)%4);if(op==='CD')vs[vr]=z?0:1+i%3;
  const t=new Uint8Array(width),want=new Uint8Array(width);W((k,b)=>{t[k]=b;},src,i,n,vs);
  if(op==='CI'){vs[vr]++;vs.push(1);}if(op==='CD'&&!z)vs[vr]--;
  if(j>=0)W((k,b)=>{want[k]=b;},src,j,n+(op==='CD'&&!z?1:0),vs);
  let mism=0;for(let k=0;k<width;k++)mism+=(t[k]!==want[k]);let q=84,h=origin,accept=false;
  for(let l=0;l<1800;l++){const bit=t[h],k=q*2+bit,b=B[k];if(b!==bit){mism+=b===want[h]?-1:1;t[h]=b;}h+=C[k];q=A[k];
   if(q===254){accept=j<0;break;}if(h<1||h>=width-1)break;
   if(q===84&&j>=0){if(h===origin&&mism===0){accept=true;break;}
    if(h!==origin){let same=true;for(let pos=0;pos<width;pos++)if(t[pos] !== (want[pos+origin-h]||0)){same=false;break;}if(same){accept=true;break;}}}
  }
  if(!accept){rejection="source "+i+"/"+z;return false;}
 }
 return true;
}
const keyFor=A=>JSON.stringify([...A].flatMap(([q,r])=>eq(r,T.get(q))?[]:[[q,r]]));
const applied=(A,o)=>{const u=new Map(A);for(const [q,r] of o.edits)u.set(q,r);return u;};
const compact=o=>[o.q,o.d,o.x,o.k];
if(!concrete(S,T)||quotient(T)!==235)throw Error('failed known control');
const bootPath=S[50][0];const sourceMap=new Map(),visited=new Set([keyFor(T)]);let lowest=235;const bodyFailures=new Map(),bodySurvivors=[],failures=new Map(),successes=[],stats={first_raw:0,first_neutral:0,pairs_scored:0,smaller:0,distinct_smaller:0,source_pass:0,physical_pass:0};
for(const a of options(T,true)){
 stats.first_raw++;const A=applied(T,a),na=quotient(A);if(na!==235)continue;
 const ka=keyFor(A);if(visited.has(ka))continue;visited.add(ka);
 stats.first_neutral++;for(const b of options(A,true)){stats.pairs_scored++;
  const B=applied(A,b),nb=quotient(B);if(nb>=235)continue;stats.smaller++;
  const kb=keyFor(B);if(visited.has(kb))continue;visited.add(kb);stats.distinct_smaller++;
  if(!sourceMap.has(ka))sourceMap.set(ka,transported(S,T,a.q,a.d,true));const src=sourceMap.get(ka);if(!src)continue;
  const src2=transported(src,A,b.q,b.d);if(!src2)continue;stats.source_pass++;
  if(!concrete(src2,B)){const f=rejection;failures.set(f,(failures.get(f)||0)+1);
   if(f==='boot mismatch'){
    if(concrete(src2,B,true)){
     const id=bodySurvivors.length;const changes=[...B].flatMap(([q,rows])=>rows.flatMap((r,i)=>eq(r,raw241.get(q)[i])?[]:[[q,i,...r]]));
     write('body-'+id+'.json',{score:nb,sequence:[compact(a),compact(b)],changes});
     write('body-'+id+'.sites.json',src2);bodySurvivors.push([nb,compact(a),compact(b)]);
    }else bodyFailures.set(rejection,(bodyFailures.get(rejection)||0)+1);
   }continue;}stats.physical_pass++;successes.push([nb,compact(a),compact(b)]);
  if(nb<lowest){lowest=nb;const changes=[...B].flatMap(([q,rows])=>rows.flatMap((r,i)=>eq(r,raw241.get(q)[i])?[]:[[q,i,...r]]));
   write('screen-'+nb+'.sites.json',src2);write('screen-'+nb+'.json',{score:nb,sequence:[compact(a),compact(b)],changes});console.log('SMALLER',nb,compact(a),compact(b));}
 }
}
write('screen-results.json',{stats,lowest,successes,failures:[...failures],bodyFailures:[...bodyFailures],bodySurvivors});console.log(JSON.stringify({stats,lowest}));
