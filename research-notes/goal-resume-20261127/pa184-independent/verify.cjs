const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const dir = __dirname;
const read = name => fs.readFileSync(path.join(dir, name), "utf8");
const manifest = JSON.parse(read("manifest.json"));
const digest = text => crypto.createHash("sha256").update(text,"utf8").digest("hex");
for (const input of manifest.inputFiles) if (digest(read(input.file)) !== input.sha256) throw Error("Pinned input hash mismatch: "+input.file);
const auditPA184 = function auditPA184(zftxt,source,patxt) {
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
  flatten(defs.trie);check(leaves.length===3812,"source size");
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
  const slots="0000 0001000 00010010 000100110 000100111 000101 000110 00011100 00011101 0001111 00100 0010100 0010101 001011 0011000 00110010 001100110 001100111 001101 001110 00111100 00111101 0011111 010 0110 011100 011101 01111 1000 1001 10100 1010100 1010101 101011 10110 10111000 1011100100 10111001010 10111001011 101110011 101110100 1011101010 1011101011 101110110 1011101110 10111011110 10111011111 1011110 10111110 1011111100 1011111101 101111111".split(" ");
  const tokens="inc1 70 65 inc1 inc1 65 58 55 65 inc1 58 55 65 inc1 70 65 inc1 inc1 65 58 55 65 inc1 70 70 55 65 inc1 65 65 70 55 65 inc1 70 65 49 inc1 65 65 49 inc1 65 55 65 inc1 inc1 70 70 55 65 inc1".split(" ");
  const donors={"58":"10101001000","55":"101010010010","65":"1010100100110","70":"101010010100110100111000","49":"101010010100110100111011000","inc1":"10101001001110"};
  check(slots.length===52&&tokens.length===52,"slot count");
  for(let k=0;k<52;k++){const d=donors[tokens[k]], sub=live.filter(s=>s.path.startsWith(d));check(sub.length>0,"empty donor");for(const s of sub)ctx.push({path:"101010011"+slots[k]+s.path.slice(d.length),op:s.op.slice()});}
  ctx.sort((a,b)=>a.path.localeCompare(b.path));check(ctx.length===2966,"context size");
  const norm=o=>[o[0]==="incLoop"?"inc":o[0],...o.slice(1)];
  const arith=ctx.map((s,i)=>({...s,site:i,op:norm(s.op)})).filter(s=>["inc","dec","halt"].includes(s.op[0]));
  check(arith.length===2664&&origArith.length===2664,"arithmetic count");
  for(let i=0;i<2664;i++)check(eq(arith[i].op,origArith[i].op),"arithmetic mismatch "+i);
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
  const windows=ctx.map(s=>windowFor(s.path)),byWindow=new Map(windows.map((w,i)=>[w.join(""),i]));check(byWindow.size===2966,"address collision");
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
    const out=execute(pre,windows[i],157,38,stop);entry[i]=out;keep({site:i,kind:"entry",t:windows[i],q:157,h:38,stop,out});
    if(stop==="gate"){
      check(out.q===(op[0]==="inc"?chainI:chainD)[op[1]+2],"wrong selector");
      returns[i]=[];
      for(const kind of op[0]==="inc"?["positive"]:["zero","positive"]){
        const t=out.t.slice();t[0]=1;const q=kind==="zero"?129:117,r=execute(pre,t,q,1,"root");const to=byWindow.get(r.t.join(""));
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
  check(edges===3810&&cases.length===6776,"corpus size");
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
  check(used.size===372,"prescribed count");
  const alias={196:97,113:0,199:123,114:9},rep=q=>alias[q]??q;
  const order=[...new Set([...used].map(x=>rep(Math.floor(x/2))))].sort((a,b)=>a-b);
  check(order.length===184,"quotient size");const map=new Map(order.map((q,i)=>[q,i]));map.set(192,184);
  const renamed=q=>map.get(rep(q)),dense=Array.from({length:184},()=>[]);
  for(const a of used){const q=Math.floor(a/2),b=a%2,r=pre[q][b],d={q:renamed(q),b,w:r.w,d:r.d,n:renamed(r.n)};check(d.q!==undefined&&d.n!==undefined,"missing class");const old=dense[d.q][b];check(!old||eq(old,d),"quotient row conflict");dense[d.q][b]=d;}
  check(dense.every(rs=>rs.length===2&&rs.every(Boolean)),"unspecified final row");
  for(const c of cases){const r=execute(dense,c.t,renamed(c.q),c.h,c.stop,renamed(157),184);check(r.q===renamed(c.out.q)&&r.h===c.out.h&&eq(r.t,c.out.t)&&r.steps===c.out.steps,"dense replay");}
  for(const q of engine)for(let b=0;b<2;b++){const o=original[q][b],d=dense[renamed(q)][b];check(d.w===o.w&&d.d===o.d&&d.n===renamed(o.n),"dense engine mismatch");}
  const db=boot(dense,184);check(db.q===renamed(preBoot.q)&&db.h===preBoot.h&&eq(db.ones,preBoot.ones),"dense startup");
  const reach=new Set([0]),queue=[0];while(queue.length){const q=queue.pop();for(const r of dense[q])if(r.n!==184&&!reach.has(r.n)){reach.add(r.n);queue.push(r.n);}}check(reach.size===184,"unreachable final state");
  const terminal=dense.flat().filter(r=>r.n===184);
  check(terminal.length===1&&terminal[0].q===157&&terminal[0].b===0,"terminal row");
  return {table:dense.flat().map(r=>`${r.q} ${r.b} ${r.w} ${r.d===-1?"L":"R"} ${r.n}`).join("\n")+"\n",
    report:{workingStates:184,rows:368,sourceSites:3812,contextualSites:2966,arithmeticHaltSites:2664,contractedEdges:edges,windowCases:cases.length,maxWindowSteps:Math.max(...cases.map(c=>c.out.steps)),maxSourceJumps,maxContextJumps,engineRows:58,prescribedSparseRows:372,rootState:renamed(157),haltState:184,startupSteps:44181,startupHead:db.h,startupOnes:db.ones.length,startupRegisters:vals,terminalTransitions:terminal,allStatesReachable:true,errors:[]},
    order,map:[...map],alias};
};

const result = auditPA184(read("zf192.tm"),JSON.parse(read("source.json")),read("Program.lean"));
if (result.table !== read("pa184.tm")) throw Error("Literal table differs from reconstruction");
if (digest(result.table) !== manifest.output.sha256) throw Error("Final table hash mismatch");
console.log(JSON.stringify({...result.report,sha256:digest(result.table),status:"PASS"},null,2));
