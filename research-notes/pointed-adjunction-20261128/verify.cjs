'use strict';
// Physical replay adapted from machines/pa184/verify.cjs.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {compileGate}=require('./gate.cjs');
const digest=data=>crypto.createHash('sha256').update(data).digest('hex');
const auditPA184 = function auditPA184(zftxt,source,patxt,target) {
  const native = target === 187 ? require('./native187.cjs') : null;
  const check=(p,m)=>{if(!p)throw Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const defs={};
  for(const m of patxt.matchAll(/^def (\w+) : Tree := (.+)$/gm)){
    const tok=m[2].match(/\.\w+|\w+|[()]/g);let i=0;
    function expr(){
      const t=tok[i++];
      if(t==="("){const x=expr();check(tok[i++]===")","closing");return x;}
      if(t===".node")return {l:expr(),r:expr()};
      if(t===".leaf"){check(tok[i++]==="(","leaf open");const op=tok[i++].slice(1),a=op==="halt"?[]:[Number(tok[i++])];check(tok[i++]===")","leaf close");return {op:[op,...a]};}
      check(!!defs[t],"unknown "+t);return defs[t];
    }
    defs[m[1]]=expr();check(i===tok.length,"parser tail");
  }
  const leaves=[];
  function flatten(n,p=""){if(n.op)leaves.push([p,n.op]);else{flatten(n.l,p+"0");flatten(n.r,p+"1");}}
  flatten(compileGate(defs));
  function successor(p){let a=p.split("");for(let i=a.length-1;i>=0;i--){if(a[i]==="0"){a[i]="1";return a.join("");}a[i]="0";}return null;}
  function cut(p,bit,k){for(let i=p.length-1;i>=0;i--)if(p[i]===bit&&!--k)return p.slice(0,i);throw Error("cut");}
  function locate(p){let j=leaves.findIndex(s=>s[0].startsWith(p)||(p.startsWith(s[0])&&/^0*$/.test(p.slice(s[0].length))));check(j>=0,"locate");return j;}
  function after(p){const q=successor(p);return q===null?null:locate(q);}
  const cfg=leaves.map(([p,o])=>{switch(o[0]){case"inc":return ["inc",o[1],after(p)];case"dec":return ["dec",o[1],after(cut(p,"0",1)),after(p)];case"breakTo":return ["jump",after(cut(p,"0",o[1]))];case"continueTo":return ["jump",locate(cut(p,"1",o[1]))];case"halt":return ["halt"];default:throw Error("op");}});
  const origArith=leaves.map((s,i)=>({path:s[0],op:s[1],site:i})).filter(s=>["inc","dec","halt"].includes(s.op[0]));
  const origOrd=new Map(origArith.map((s,i)=>[s.site,i]));
  let maxSourceJumps=0;
  function sourceTarget(i){let n=0;while(cfg[i]?.[0]==="jump"){check(n++<10,"source jump loop");i=cfg[i][1];}maxSourceJumps=Math.max(maxSourceJumps,n);check(origOrd.has(i),"missing arithmetic destination");return origOrd.get(i);}
  const removed=new Set(source.removed);
  const live=source.sites.map((s,i)=>({path:s[0],op:[s[1][0],...s[1].slice(1).map(Number)],old:i})).filter(s=>!removed.has(s.old));
  const ctx=live.filter(s=>!s.path.startsWith("1010100110")&&!s.path.startsWith("10101001110")).map(s=>({...s}));
  const oldSlots="0000 0001000 00010010 000100110 000100111 000101 000110 00011100 00011101 0001111 00100 0010100 0010101 001011 0011000 00110010 001100110 001100111 001101 001110 00111100 00111101 0011111 010 0110 011100 011101 01111 1000 1001 10100 1010100 1010101 101011 10110 10111000 1011100100 10111001010 10111001011 101110011 101110100 1011101010 1011101011 101110110 1011101110 10111011110 10111011111 1011110 10111110 1011111100 1011111101 101111111".split(" ");
  const oldTokens="inc1 70 65 inc1 inc1 65 58 55 65 inc1 58 55 65 inc1 70 65 inc1 inc1 65 58 55 65 inc1 70 70 55 65 inc1 65 65 70 55 65 inc1 70 65 49 inc1 65 65 49 inc1 65 55 65 inc1 inc1 70 70 55 65 inc1".split(" ");
  const donors={"58":"10101001000","55":"101010010010","65":"1010100100110","70":"101010010100110100111000","49":"101010010100110100111011000","inc1":"10101001001110"};
  
  const graftTokens=['58','55','65','inc1','49','inc1','65','70','65'];
  const tokens=[...oldTokens.slice(0,34),...graftTokens,...oldTokens.slice(35)];
  const comb=['0','10','110','1110','11110','111110','1111110','11111110','11111111'];
  const packed=['00','010','0110','0111','100','1010','1011','110','111'];
  const graftShape = native ? native.suffixes : target === 191 ? packed : comb;
  const graftSlots=graftShape.map(p=>oldSlots[34]+p);
  const slots=[...oldSlots.slice(0,34),...graftSlots,...oldSlots.slice(35)];
  for(let k=0;k<tokens.length;k++){const d=donors[tokens[k]], sub=live.filter(s=>s.path.startsWith(d));check(sub.length>0,"empty donor");for(const s of sub)ctx.push({path:"101010011"+slots[k]+s.path.slice(d.length),op:s.op.slice()});}
  ctx.sort((a,b)=>a.path.localeCompare(b.path));check(ctx.length>0,"context size");
  const norm=o=>[o[0]==="incLoop"?"inc":o[0],...o.slice(1)];
  const arith=ctx.map((s,i)=>({...s,site:i,op:norm(s.op)})).filter(s=>["inc","dec","halt"].includes(s.op[0]));
  check(arith.length===origArith.length,"arithmetic count");
  for(let i=0;i<arith.length;i++)check(eq(arith[i].op,origArith[i].op),"arithmetic mismatch "+i);
  const ctxOrd=new Map(arith.map((s,i)=>[s.site,i]));
  function parse(txt){const t=[];for(const line of txt.trim().split(/\r?\n/)){const [qs,bs,ws,ds,ns]=line.split(/\s+/),q=+qs,b=+bs;check(!t[q]?.[b],"duplicate row");(t[q]??=[])[b]={q,b,w:+ws,d:ds==="L"?-1:1,n:+ns};}return t;}
  const original=parse(zftxt), pre=JSON.parse(JSON.stringify(original));
  const replacements={183:[202,195],193:[144,149],194:[193,138],195:[115,194],196:[5,82],197:[196,126],198:[115,197],199:[198,41],200:[199,60],201:[200,40],202:[133,201]};
  for(const [qs,ns] of Object.entries(replacements)){const q=+qs;pre[q]=ns.map((n,b)=>({q,b,w:b,d:-1,n}));}
  for(const q of [97,196])pre[q]=[{q,b:0,w:0,d:1,n:39},{q,b:1,w:1,d:1,n:126}];
  for(const q of [76,109])pre[q]=[{q,b:0,w:0,d:-1,n:93},{q,b:1,w:1,d:1,n:123}];
  for(const q of [123,199])pre[q]=[{q,b:0,w:0,d:-1,n:198},{q,b:1,w:1,d:1,n:198}];
  const chainI=[79,59,42,26,67,69,49,52,33,89,102],chainD=[118,106,91,74,56,70,51,36,50,66,103];
  function windowFor(p){const t=Array(47).fill(1);t[39]=t[46]=0;for(let k=0;k<p.length;k++)t[38-k]=p[k]==="1"?0:1;return t;}

const P="101010011",oo=JSON.parse(JSON.stringify(pre));
function at(prefix){let q=157,h=38,t=windowFor(prefix);for(let n=0;n<100;n++){if(h===38-prefix.length)return q;let r=oo[q][t[h]];t[h]=r.w;h+=r.d;q=r.n;}throw Error("entry "+prefix);}
const routes={},inc={};
for(let i=0;i<oldSlots.length;i++){const f=P+oldSlots[i],key=oldTokens[i];if(key==="inc1"){const bit=+(f.at(-1)==="0");inc[bit]=oo[at(f.slice(0,-1))][bit];}else routes[key]=at(f);}

let fresh=260;const memo=new Map();const actkey=rs=>JSON.stringify(rs.map(x=>[x.w,x.d,x.n]));const pool=new Map(oo.flatMap((rs,q)=>rs&&q!==157&&q!==192?[[actkey(rs),q]]:[]));function intern(rs){const k=actkey(rs);if(pool.has(k))return pool.get(k);const q=fresh++;pre[q]=rs.map((x,b)=>({...x,q,b}));pool.set(k,q);return q;}
function act(q,b,next){return {q,b,w:b,d:-1,n:next};}
function synth(prex){let i=slots.indexOf(prex);
  if(native){const entry=native.entries.get(prex.slice(oldSlots[34].length));if(entry!==undefined)return entry;}
  if(i!==-1){if(tokens[i]==="inc1")return "CI";return routes[tokens[i]];}let child=[synth(prex+"1"),synth(prex+"0")];let key=JSON.stringify(child);if(memo.has(key))return memo.get(key);let q=intern(child.map((x,b)=>x==="CI"?inc[b]:act(0,b,x)));memo.set(key,q);return q;}
const roots={[P+oldSlots[34]]:synth(oldSlots[34])};
function clone(p){if(p in roots)return roots[p];const q=p===""?157:fresh++;const orig=at(p);pre[q]=[0,1].map(b=>{const f=p+(1-b);if(Object.keys(roots).some(s=>s.startsWith(f)))return act(q,b,clone(f));return {...oo[orig][b],q,b};});return q;}
clone("");
  const windows=ctx.map(s=>windowFor(s.path)),byWindow=new Map(windows.map((w,i)=>[w.join(""),i]));check(byWindow.size===ctx.length,"address collision");
  function execute(tm,t0,q,h,kind,root=157,halt=192){
    const t=t0.slice(),arms=[];
    for(let steps=0;steps<=300;steps++){
      if(steps>0&&((kind==="gate"&&h===0)||(kind==="root"&&q===root&&h===38)||(kind==="halt"&&q===halt)))return {q,h,t,steps,arms};
      check(steps<300&&h>=0&&h<47&&q!==halt,"window escape/timeout/unexpected halt");
      const b=t[h],r=tm[q]?.[b];check(!!r,"missing row");arms.push(2*q+b);t[h]=r.w;h+=r.d;q=r.n;
    }
  }
  const used=new Set(),cases=[],entry=[],returns=[],nextJump=[];
  const keep=(c)=>{for(const x of c.out.arms)used.add(x);cases.push(c);};
  for(let i=0;i<ctx.length;i++){
    const op=norm(ctx[i].op),stop=op[0]==="halt"?"halt":["inc","dec"].includes(op[0])?"gate":"root";
    let out;try{out=execute(pre,windows[i],157,38,stop);}catch(e){throw Error("site "+i+" "+ctx[i].path+" "+op+" "+e.message)}entry[i]=out;keep({site:i,kind:"entry",t:windows[i],q:157,h:38,stop,out});
    if(stop==="gate"){
      check(out.q===(op[0]==="inc"?chainI:chainD)[op[1]+2],"wrong selector "+i+" "+ctx[i].path+" "+op+" "+out.q);
      returns[i]=[];
      for(const kind of op[0]==="inc"?["positive"]:["zero","positive"]){
        const t=out.t.slice();t[0]=1;const q=kind==="zero"?129:117,r=(()=>{try{return execute(pre,t,q,1,"root")}catch(err){throw Error("return "+i+" "+ctx[i].path+" "+op+" "+kind+" "+err)}})();const to=byWindow.get(r.t.join(""));
        check(to!==undefined,"return not canonical");returns[i].push(to);keep({site:i,kind,t,q,h:1,stop:"root",out:r});
      }
    }else if(stop==="root"){const to=byWindow.get(out.t.join(""));check(to!==undefined,"jump not canonical");nextJump[i]=to;}
  }
  let maxContextJumps=0,edges=0;
  function physicalTarget(i){let n=0;while(!ctxOrd.has(i)){check(n++<10,"physical jump loop");check(nextJump[i]!==undefined,"missing jump");i=nextJump[i];}maxContextJumps=Math.max(maxContextJumps,n);return ctxOrd.get(i);}
  for(let k=0;k<arith.length;k++){
    const o=cfg[origArith[k].site],src=o[0]==="inc"?[o[2]]:o[0]==="dec"?o.slice(2):[],phys=returns[arith[k].site]??[];
    check(src.length===phys.length,"edge count");
    for(let j=0;j<src.length;j++){check(sourceTarget(src[j])===physicalTarget(phys[j]),"edge mismatch "+k);edges++;}
  }
  
  function boot(tm,halt=192){const ones=new Set(),arms=new Set();let q=0,h=0;for(let i=0;i<44181;i++){check(q!==halt,"early startup halt");const b=ones.has(h)?1:0,r=tm[q]?.[b];check(!!r,"boot missing row");arms.add(q*2+b);if(r.w)ones.add(h);else ones.delete(h);h+=r.d;q=r.n;}return {q,h,ones:[...ones].sort((a,b)=>a-b),arms:[...arms]};}
  const preBoot=boot(pre),oldBoot=boot(original);check(eq({...preBoot,arms:0},{...oldBoot,arms:0}),"boot changed");check(preBoot.q===157&&preBoot.h===-121&&preBoot.ones.length===186,"boot checkpoint");
  const ones=new Set(preBoot.ones),get=x=>ones.has(preBoot.h+x)?1:0;
  check(windows[22].every((b,i)=>get(i-38)===b),"boot window");
  check(ctx[22].path==="100000"&&origArith[ctxOrd.get(22)].site===25,"initial correspondence");
  const G=86;check(get(-G)===0&&get(-G-1)===0,"gate");
  for(let x=-38;x>-G;x--)check(get(x)===1,"padding");
  let pos=-G-2;const vals=[];
  for(let r=0;r<9;r++){let n=0;while(get(pos)===1){n++;pos--;}check(n>=1,"empty register block");vals.push(n-1);pos--;}
  check(eq(vals,[2,0,0,0,0,0,0,0,0]),"startup registers");
  check(preBoot.ones.every(x=>x>=preBoot.h+pos+1),"nonzero after register file");
  for(const a of preBoot.arms)used.add(a);
  const engine=[79,96,111,118,124,125,134,117,129,59,42,26,67,69,49,52,33,89,102,106,91,74,56,70,51,36,50,66,103];
  for(const q of engine)for(let b=0;b<2;b++){check(eq(pre[q][b],original[q][b]),"engine modified");used.add(q*2+b);}
  const alias=target===196?{}:{196:97,113:0,199:123,114:9},rep=q=>alias[q]??q;
  const order=[...new Set([...used].map(x=>rep(Math.floor(x/2))))].sort((a,b)=>a-b);
  let count=order.length;if(native)check(count===188,"intermediate state count");const map=new Map(order.map((q,i)=>[q,i]));map.set(192,count);
  let index=q=>q;
  const renamed=q=>index(map.get(rep(q)));
  let dense=Array.from({length:count},()=>[]);
  for(const a of used){const q=Math.floor(a/2),b=a%2,r=pre[q][b],d={q:renamed(q),b,w:r.w,d:r.d,n:renamed(r.n)};check(d.q!==undefined&&d.n!==undefined,"missing class");const old=dense[d.q][b];check(!old||eq(old,d),"quotient row conflict");dense[d.q][b]=d;}
  for(let q=0;q<count;q++) for(let b=0;b<2;b++) if(!dense[q][b]) dense[q][b]={q,b,w:b,d:1,n:target===196?count:q};
  if(native){
    const spare=renamed(123),partner=renamed(24);
    check(![...used].some(a=>a%2===0&&renamed(a>>1)===spare),"startup arm in use");
    const relocated=native.relocateStartup(dense,spare,partner);
    dense=relocated.table;index=relocated.index;count=dense.length;
  }
  check(count===target,"state count");
  for(const c of cases){const r=execute(dense,c.t,renamed(c.q),c.h,c.stop,renamed(157),count);check(r.q===renamed(c.out.q)&&r.h===c.out.h&&eq(r.t,c.out.t)&&r.steps===c.out.steps,"dense replay");}
  for(const q of engine)for(let b=0;b<2;b++){const o=original[q][b],d=dense[renamed(q)][b];check(d.w===o.w&&d.d===o.d&&d.n===renamed(o.n),"dense engine mismatch");}
  const db=boot(dense,count);check(db.q===renamed(preBoot.q)&&db.h===preBoot.h&&eq(db.ones,preBoot.ones),"dense startup");
  const reach=new Set([0]),queue=[0];while(queue.length){const q=queue.pop();for(const r of dense[q])if(r.n!==count&&!reach.has(r.n)){reach.add(r.n);queue.push(r.n);}}check(reach.size===count,"unreachable final state");
  const terminal=dense.flat().filter(r=>r.n===count);
  
  return {table:dense.flat().map(r=>`${r.q} ${r.b} ${r.w} ${r.d===-1?"L":"R"} ${r.n}`).join("\n")+"\n",
    report:{workingStates:count,rows:2*count,sourceSites:leaves.length,contextualSites:ctx.length,arithmeticHaltSites:arith.length,contractedEdges:edges,windowCases:cases.length,maxWindowSteps:Math.max(...cases.map(c=>c.out.steps)),maxSourceJumps,maxContextJumps,engineRows:58,prescribedSparseRows:used.size,rootState:renamed(157),haltState:count,startupSteps:44181,startupHead:db.h,startupOnes:db.ones.length,startupRegisters:vals,terminalTransitions:terminal,allStatesReachable:true,errors:[]},
    ...(native?{}:{mask:[...new Set([...used].map(x=>2*renamed(x>>1)+x%2))],order,map:[...map],alias})};
};


const inputDir=path.join(__dirname,'../../machines/pa184/inputs');
const expectedInputs={
  'zf192.tm':'be1db915a6f40e37a601d3cb54bc0cf0d9597bdf0c75e97098cf4c201c6d5585',
  'source.json':'8c258c075daf5e37cea26129d4273b5c1dd12cd4e9d8fc206dde6704bd5f9771',
  'Program.lean':'024e667ca069ff6a58c492f23ff8b38c8a73ba1306f3ac062655d941ed52edfa',
};
function load(name) {
  const data=fs.readFileSync(path.join(inputDir,name));
  if(digest(data)!==expectedInputs[name]) throw Error('input hash: '+name);
  return data.toString('utf8');
}
const raw=load('zf192.tm'), source=JSON.parse(load('source.json')), program=load('Program.lean');
const reports=[];
for(const target of [196,193,191,187]) {
  const {table,report}=auditPA184(raw,source,program,target);
  const literal=fs.readFileSync(path.join(__dirname,'machine-'+target+'.tm'));
  if (!literal.equals(Buffer.from(table))) throw Error('literal output mismatch '+target);
  reports.push({...report,sha256:digest(literal)});
}
console.log(JSON.stringify(reports,null,2));
