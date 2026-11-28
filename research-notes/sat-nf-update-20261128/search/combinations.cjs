const fs=require('fs');
const folder=process.argv[2],file=folder+'/candidate.tm';
const lines=fs.readFileSync(file,'utf8').trim().split(/\r?\n/),start=lines.shift().split(' ').pop();
let raw=lines.map(l=>l.split(' ')),names=[...new Set(raw.map(r=>r[0])),'halt'],n=names.length-1,id=Object.fromEntries(names.map((s,i)=>[s,i])),T=new Int32Array(2*n);
for(let [q,b,w,m,j] of raw)T[2*id[q]+ +b]=4*id[j]+(m=='R'?2:0)+ +w;
const init=id['d:0'],cases=JSON.parse(fs.readFileSync(folder+'/cases.json','utf8')).map(([pc,mode,z,a,b,end])=>{
 const i=new Uint8Array(320),o=new Uint8Array(320);for(let x of a)i[x]=1;for(let x of b||[])o[x]=1;let diff=0;for(let x=0;x<320;x++)diff+=i[x]^o[x];return {pc,mode,z,i,o,end,halt:b===null,diff}
});
function sim(t,c,usage=null){let tape=c.i.slice(),h=24,q=init,df=c.diff;for(let k=0;k<3100;k++){let read=tape[h],key=2*q+read,j=t[key],w=j&1;if(usage)usage.add(key);if(w!=read){df+=(tape[h]^c.o[h])?-1:1;tape[h]=w;}h+=(j&2)?1:-1;q=j>>2;if(q==n)return c.halt;if(q==init&&h==c.end&&!df&&!c.halt)return true;if(h<0||h>=320)return false}return false}
function count(t){let seen=new Set(),todo=[id[start]];while(todo.length){let x=todo.pop();if(x==n||seen.has(x))continue;seen.add(x);todo.push(t[2*x]>>2,t[2*x+1]>>2)}return seen.size}
const dirs=fs.readdirSync(folder).filter(f=>f.startsWith('test-cut-'));let report={};
for(let dir of dirs){
 const ds=JSON.parse(fs.readFileSync(folder+'/'+dir+'/allowed.json')).map(([q,b,actions])=>[2*id[q]+b,actions.map(([w,m,q])=>4*id[q]+2*(m=='R')+w)]);
 let seenCases=[],best=0,bestEdit,ex=0,pass=0,changed=[];
 function dfs(i){
  if(i<ds.length){let [k,as]=ds[i],save=T[k];for(let a of as){T[k]=a;changed[i]=a;dfs(i+1)}T[k]=save;return}
  ex++;for(let j of seenCases){if(!sim(T,cases[j]))return}
  for(let j=0;j<cases.length;j++){if(!sim(T,cases[j])){seenCases.push(j);best=Math.max(best,j);return}}
  pass++;let text='#! start '+start+'\n'+raw.map(([q,b])=>{let a=T[2*id[q]+ +b];return [q,b,a&1,a&2?'R':'L',names[a>>2]].join(' ')}).join('\n')+'\n';
  fs.writeFileSync(folder+'/'+dir+'/passes-'+pass+'.tm',text);
 }
 dfs(0);report[dir]={ex,pass,counterexampleCases:seenCases.map(i=>[i,cases[i].pc,cases[i].mode]),best};console.log(dir,ex,pass);
}
fs.writeFileSync(folder+'/finite-combinations.json',JSON.stringify(report));
