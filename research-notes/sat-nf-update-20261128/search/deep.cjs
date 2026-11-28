const fs=require('fs'),path=require('path'),D=__dirname,rows=fs.readFileSync(path.join(D,'candidate.tm'),'utf8').trim().split(/\r?\n/);
const start=rows.shift().split(' ').pop(),entries=rows.map(l=>l.split(' ')),S=[...new Set(entries.map(r=>r[0])),'halt'],n=S.length-1,id=Object.fromEntries(S.map((q,i)=>[q,i])),init=id[start],entry=id['d:0'];
const T=new Uint16Array(2*n); for(const [q,b,w,m,t] of entries)T[2*id[q]+ +b]=4*id[t]+2*(m=='R')+ +w;
let r=Number(process.argv[2]||4),W=1<<(2*r+1),M=1<<r,mask=W-1;
function options(t){
 const sets=Array.from({length:2*n},()=>null);
 let cases=JSON.parse(fs.readFileSync(path.join(D,'cases.json'),'utf8'));
 let ctx=Array.from({length:2*n},()=>new Set());
 function record(q,h,tape,bit){let v=0;for(let delta=-r;delta<=r;delta++)v|=bit(tape,h+delta)<<(delta+r);ctx[2*q+((v>>r)&1)].add(v)}
 const bit=(t,h)=>t[h]||0;
 for(let [pc,mode,z,input,output,end] of cases){
 let tape=new Uint8Array(320),goal=new Uint8Array(320);for(let x of input)tape[x]=1;for(let x of output||[])goal[x]=1;
 let diff=0;for(let h=0;h<320;h++)diff+=tape[h]^goal[h];let h=24,q=entry;
 for(let k=0;k<3100;k++){
 record(q,h,tape,bit);let old=tape[h],a=t[2*q+old],w=a&1;if(w!=old){diff+=w==goal[h]?-1:1;tape[h]=w}
 h+=a&2?1:-1;q=a>>2;if(q==n||q==entry&&h==end&&!diff&&output!==null)break;
 }
 }
 let tq=init,th=0,blank=new Set(),limit=67998;
 for(let i=0;i<limit;i++){record(tq,th,blank,(v,h)=>+v.has(h));let a=t[2*tq+ +blank.has(th)];if(a&1)blank.add(th);else blank.delete(th);tq=a>>2;th+=a&2?1:-1}
 for(let key=0;key<2*n;key++)for(let v of ctx[key]){
  let q=key>>1,j=t[key];  let pool=sets[key]; if(pool&&pool.size==0)continue;
  function trace(j, match=null){
   let q=j>>2,h=r+(j&2?1:-1),x=(v&~M)|((j&1)<<r),out=new Set();
   for(let k=0;k<64;k++){
    let cfg=(q*(2*r+5)+(h+1))*W+x;
    if(match){if(match.has(cfg))return true}
    else out.add(cfg);
    if(q==n||q==entry||h<0||h>2*r)break;
    let nextKey=2*q+((x>>h)&1);if(match && nextKey==key)break;let a=t[nextKey];x=(x&~(1<<h))|((a&1)<<h);h+=a&2?1:-1;q=a>>2;
   }
   return match?false:out;
  }
  let witness=trace(j),possible=new Set();
  if(!pool){for(let a=0;a<4*(n+1);a++)if(a!=j&&trace(a,witness))possible.add(a)}
  else for(let a of pool)if(trace(a,witness))possible.add(a);  sets[key]=pool?new Set([...pool].filter(x=>possible.has(x))):possible;
 }
 return sets.flatMap((s,k)=>s?[...s].map(j=>[k,j]):[]);
}
function quotient(t){
 let classes=new Array(n).fill(0);
 for(;;){let bank=new Map(),next=S.slice(0,n).map((_,q)=>{let sq=[0,1].map(b=>{let a=t[2*q+b],j=a>>2;return (a&3)+'/'+(j==n?'H':classes[j])}).join(',');if(!bank.has(sq))bank.set(sq,bank.size);return bank.get(sq)});if(next.every((x,i)=>x==classes[i]))break;classes=next}
 let reps=new Map();for(let q of [entry,init,...T.keys()].filter(q=>q<n))if(!reps.has(classes[q]))reps.set(classes[q],q);
 let rep=q=>q==n?n:reps.get(classes[q]),out=new Map(),reachable=[rep(init)];
 for(let i=0;i<reachable.length;i++){let q=reachable[i];if(out.has(q)||q==n)continue;let a=[0,1].map(b=>{let j=t[2*q+b];return 4*rep(j>>2)+(j&3)});out.set(q,a);reachable.push(a[0]>>2,a[1]>>2)}
 return out;
}
let seen=new Set(),front=[T],minimum=n,stats=[];
for(let depth=0;depth<1;depth++){
 let nxt=[],cnt=0;
 for(let t of front){
  let opts=options(t); if(depth==0)fs.writeFileSync(path.join(D,"sample-options-deep.json"),JSON.stringify(opts.map(([k,a])=>[S[k>>1],k&1,a&1,a&2?"R":"L",S[a>>2]])));for(let [k,v] of opts){
   let tt=t.slice();tt[k]=v;let sig=Buffer.from(tt.buffer).toString('base64');
   if(seen.has(sig))continue;seen.add(sig);cnt++;let Q=quotient(tt);
   if(Q.size<minimum && Q.has(entry)){minimum=Q.size;const out=['#! start '+start];for(let [q,aa] of Q)aa.forEach((a,b)=>out.push([S[q],b,a&1,a&2?'R':'L',S[a>>2]].join(' ')));fs.writeFileSync(path.join(D,'validated-path-'+minimum+'.tm'),out.join('\n')+'\n');console.log('candidate',minimum,depth)}
   if(nxt.length<12)nxt.push(tt);
  }
 }
 stats.push({depth,count:cnt,best:minimum});console.log(stats.at(-1));front=nxt;if(!front.length)break;
}
fs.writeFileSync(path.join(D,'empirical-'+r+'.json'),JSON.stringify(stats));





