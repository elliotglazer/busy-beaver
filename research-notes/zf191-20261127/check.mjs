import fs from 'node:fs';
import path from 'node:path';
const base = process.argv[2];
if (!base) throw Error('Pass a directory containing the pinned zf192.tm and source.json');
const input = {'d0':fs.readFileSync(path.join(base,'zf192.tm'),'utf8'),'fil1':fs.readFileSync(path.join(base,'source.json'),'utf8')};
const load=k=>input[k];
const text=console.log;
const R=load('d0').trim().split('\n').map(x=>x.trim().split(' ')).map(([q,b,w,d,t])=>[+w,d==='L'?-1:1,+t]),A=JSON.parse(load('fil1')),D=new Set(A.removed);const pw=Array.from({length:47},(_,i)=>2**i);function bit(x,p){return Math.floor(x/pw[p])%2}function sitewin(s){let m=0;for(let h=-38;h<=8;h++){const b=h<=0?s[-h]!=='1':h>=2&&h<=7;if(b)m+=pw[h+38]}return m}function run(q,p,t,mode){const rec=[];for(let n=0;n<500;n++){if(n&&(q===157||q===192||p<0))return {q,p,t,rec};if(p>46||p<0)throw Error(q+' '+p);const b=bit(t,p),e=2*q+b,[w,d,v]=R[e];rec.push([q,p,t,e]);t+=(w-b)*pw[p];p+=d;q=v}throw Error('cycle')}const cases=[];for(let i=0;i<A.sites.length;i++){if(D.has(i))continue;const op=A.cfg[i][0],e=run(157,38,sitewin(A.sites[i][0]));cases.push(e);if(e.p<0){for(let q of (op==='inc'?[117]:[129,117]))cases.push(run(q,0,e.t));}} 
const PROTECT=new Set([0,79,96,111,118,124,125,134,157,117,129,...cases.filter(c=>c.p<0).map(c=>c.q)]);const uses=Array.from({length:384},()=>[]);for(let j=0;j<cases.length;j++){let c=cases[j];for(let i=0;i<c.rec.length;i++){const [q,p,t,e]=c.rec[i];uses[e].push([p,t,c.q,c.p,c.t,j]);}}function trial(q,p,t,goal){for(let n=0;n<160;n++){if(q===157||q===192||p<0)return q===goal[2]&&p===goal[3]&&t===goal[4];if(p>46)return false;const b=bit(t,p),[w,d,v]=R[2*q+b];t+=(w-b)*pw[p];p+=d;q=v;}return false}function opts(e,q){const configs=uses[e],b=e%2,ans=[];if(!configs.length)return [];for(let d of [-1,1])for(let w of [0,1])for(let v=1;v<=192;v++){if(v===q)continue;let ok=true;for(let data of configs){const [p,t]=data;if(!trial(v,p+d,t+(w-b)*pw[p],data)){ok=false;break}}if(ok)ans.push([w,d,v])}return ans} 
function reach(B){const P=A.cfg.length,s=Array.from({length:P},()=>Array(9).fill(0)),first=[4,1,1,1,1,1,1,1,1],alls=(1<<(B+1))-1,top=(1<<B),Q=[22],inQ=Array(P).fill(false),edges=new Set(),upd=(j,regs)=>{let changed=false;for(let r=0;r<9;r++){const z=s[j][r]|regs[r];if(z!==s[j][r]){s[j][r]=z;changed=true}}if(changed&&!inQ[j]){inQ[j]=true;Q.push(j)}};s[22]=first;while(Q.length){let i=Q.pop();inQ[i]=false;const x=A.cfg[i],r=x[1],regs=s[i];let a=regs.slice();if(x[0]==='jump'){upd(r,regs)}else if(x[0]==='inc'){a[r]=((regs[r]<<1)&alls)|(regs[r]&top);upd(x[2],a)}else if(x[0]==='dec'){if(regs[r]&1){a[r]=1;upd(x[2],a);edges.add(i+'z');}if(regs[r]&~1){a[r]=(regs[r]>>1)|(regs[r]&top);upd(x[3],a);edges.add(i+'p');}}}return [s,edges]} 
const [abstractStores,edges] = reach(4);
const unreachable = A.cfg.map((a,i)=>!D.has(i)&&!abstractStores[i][0]?i:-1).filter(i=>i>=0);
const forced = A.cfg.map((a,i)=>a[0]==='dec'&&abstractStores[i][0]&&(!edges.has(i+'z')||!edges.has(i+'p'))?i:-1).filter(i=>i>=0);
console.log({contracts:cases.length,unreachable,forced});
const choices=[],singles=[],pre = [];
for(let e=0;e<R.length;e++){
 const orig=R[e];
 const options=PROTECT.has(e>>1)||!uses[e].length?[]:opts(e,-1);
 pre[e]=options;
 for(let o of options){
  if(o.join()===orig.join())continue;choices.push([e,o]);R[e]=o;
  if(uses[e].every(data=>{let [p,t]=data;return trial(o[2],p+o[1],t+(o[0]-e%2)*pw[p],data)})) singles.push([e,o]);
  R[e]=orig;
 }
}
console.log({singleVisitOptions:choices.length,singleRowVariants:singles.length});input.ecand=singles;
{
const ES=load('ecand'),opts=R.map(r=>[r]);for(let [e,c]of ES)opts[e].push(c);function enc(q,t){return t*256+q}function adv(t,w,d){const b=Math.floor(t/2**19)%2;const v=t+(w-b)*2**19;if(d===1&&v%2||d===-1&&v>=2**38)return null;return d===1?v/2:v*2}const ref=new Map();{let q=0,t=0;for(let n=0;n<200;n++){ref.set(enc(q,t),n);const b=Math.floor(t/2**19)%2,[w,d,v]=R[2*q+b];t=adv(t,w,d);q=v;if(t===null)break;}}function bootDFS(delta,depth){const ans=[],choice=Array(384).fill(-1),current=new Set(),changes=new Map();let n=0;function dfs(start,q,t,k,d){if(q===192||d>depth||n>2e7)return;const key=enc(q,t);if(ref.has(key)){ans.push([start,ref.get(key),[...changes]]);return;}if(current.has(key))return;current.add(key);n++;const b=Math.floor(t/2**19)%2,e=q*2+b,was=choice[e];for(let j=was===-1?0:was;j<=(was!==-1?was:k===delta?0:opts[e].length-1);j++){choice[e]=j;const [w,r,v]=opts[e][j],u=adv(t,w,r);if(u!==null){if(was===-1&&j)changes.set(e,opts[e][j]);dfs(start,v,u,k+(was===-1&&j?1:0),d+1);if(was===-1&&j)changes.delete(e)}}choice[e]=was;current.delete(key)}for(let q=1;q<192;q++)dfs(q,q,0,0,0);return [n,ans]} 
for(let k=1;k<=7;k++){
 const [n,ans]=bootDFS(k,k<6?70:110);
 console.log({changedRowLimit:k,n,witnesses:ans.length});
}
}
