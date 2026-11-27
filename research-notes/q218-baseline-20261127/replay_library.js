
function replayQ218Libraries(inputs) {
  const nodes=[], index=new Map();
  function mk(t) {
    if (["I","Q","R","E"].includes(t[0]) &&
        nodes[t[1]]?.[0]==="NUM" && nodes[t[1]][1]===0 &&
        nodes[t[2]]?.[0]==="NUM" && nodes[t[2]][1]===0)
      return mk(["NUM",{I:0,Q:2,R:1,E:3}[t[0]]]);
    const key=JSON.stringify(t);
    if(index.has(key)) return index.get(key);
    const i=nodes.length;nodes.push(t);index.set(key,i);return i;
  }
  const F=mk(["NUM",1]);
  const I=(a,b)=>mk(["I",a,b]),Q=(x,a)=>mk(["Q",x,a]);
  const R=(a,b)=>mk(["R",a,b]),E=(a,b)=>mk(["E",a,b]);
  const N=a=>I(a,F),Ex=(x,a)=>N(Q(x,N(a))),And=(a,b)=>N(I(a,N(b)));
  function gate(a,b,c) {
    const z=E(a,b),t=R(a,b),X=R(z,t),Y=R(a,t),Z=E(t,b);
    const C=Ex(z,Q(t,And(I(I(Y,Z),X),I(X,I(Y,Z)))));
    return N(I(C,I(I(E(a,b),Q(c,E(a,b))),I(I(R(a,b),Q(c,R(a,b))),F))));
  }
  const templates=new Map(), imported=[];
  for(let ci=0;ci<inputs.length;ci++) {
    const d=inputs[ci],ids=[];
    for(const t of d.terms)
      ids.push(mk(["NUM","VAR"].includes(t[0])?t:[t[0],ids[t[1]],ids[t[2]]]));
    for(const src of d.templates) {
      if(ci===1 && !["universalSeriality","universalSelfInstanceFromVacuity"].includes(src.name)) continue;
      if(templates.has(src.name)) throw new Error("duplicate template "+src.name);
      const rows=src.proof.map(r=>{
        let a=r.args;
        if(r.rule==="MP") a=[...a];
        else if(r.rule==="GEN") a=[ids[a[0]],a[1]];
        else if(r.rule==="CALL") a=[a[0],a[1].map(x=>ids[x]),a[2]||[]];
        else if(r.rule==="R8") a=[...a.slice(0,4).map(x=>ids[x]),a[4]];
        else a=a.map(x=>ids[x]);
        return {rule:r.rule,args:a,formula:ids[r.formula]};
      });
      const t={name:src.name,parameters:src.parameters.map(x=>ids[x]),guards:(src.guards||[]).map(p=>p.map(x=>ids[x])),disequalities:(src.disequalities||[]).map(p=>p.map(x=>ids[x])),output:ids[src.output],proof:rows,endpoint:src.endpoint};
      templates.set(t.name,t);imported.push(t.name);
    }
  }
  function subst(root,env,memo=new Map()) {
    if(env.has(root)) return env.get(root);
    if(memo.has(root)) return memo.get(root);
    const t=nodes[root];
    const v=["NUM","VAR"].includes(t[0])?root:mk([t[0],subst(t[1],env,memo),subst(t[2],env,memo)]);
    memo.set(root,v);return v;
  }
  const errors=[],done=new Set(),active=new Set(),counts={templates:0,rows:0,primitive:0,mp:0,gen:0,calls:0,orderGuards:0,disequalityGuards:0};
  const samePair=(a,b,c,d)=>(a===c&&b===d)||(a===d&&b===c);
  function ne(a,b,t){return t.disequalities.some(p=>samePair(a,b,...p));}
  function le(u,a,w,t) {
    if(!Array.isArray(w)) return false;
    if(w[0]==="guard") return !!t.guards[w[1]]&&t.guards[w[1]][0]===u&&t.guards[w[1]][1]===a;
    if(w[0]!=="path") return false;
    let cur=a;
    for(const s of w[1]){let n=nodes[cur];if(n[0]!=="I"||!["L","R"].includes(s))return false;cur=n[s==="L"?1:2];}
    return cur===u;
  }
  function err(t,i,why,details){errors.push({template:t.name,row:i,why,details});}
  function verify(name) {
    if(done.has(name))return;
    if(active.has(name))throw new Error("cyclic CALL "+name);
    const t=templates.get(name);if(!t)throw new Error("unknown CALL "+name);
    active.add(name);
    for(const r of t.proof) if(r.rule==="CALL")verify(r.args[0]);
    for(let i=0;i<t.proof.length;i++) {
      const r=t.proof[i],a=r.args;let expected;counts.rows++;
      switch(r.rule) {
      case "H1":expected=I(Ex(a[0],Q(a[0],a[1])),a[1]);break;
      case "H2":expected=I(Q(a[0],Q(a[1],a[2])),Q(a[1],Q(a[0],a[2])));break;
      case "H3":expected=I(R(a[0],a[1]),I(E(a[0],a[2]),R(a[2],a[1])));break;
      case "H4":expected=I(E(a[0],a[1]),I(R(a[2],a[0]),R(a[2],a[1])));break;
      case "H5":expected=Ex(a[0],E(a[1],a[0]));break;
      case "H6":expected=I(Q(a[0],a[1]),I(Q(a[0],I(a[1],a[2])),Q(a[0],a[2])));break;
      case "SYM":expected=I(E(a[0],a[1]),E(a[1],a[0]));break;
      case "GATE_Q218":
        expected=gate(...a);
        if(!ne(a[2],a[0],t)||!ne(a[2],a[1],t))err(t,i,"GATE missing explicit disequality");
        counts.disequalityGuards+=2;break;
      case "R8":
        expected=I(I(I(a[2],a[3]),a[0]),I(I(a[0],a[2]),I(a[1],a[2])));
        if(!le(a[3],a[0],a[4],t))err(t,i,"R8 dominance witness");
        counts.orderGuards++;break;
      case "MP":
        counts.mp++;if(a.length!==2||a.some(x=>x<0||x>=i)){err(t,i,"MP index");continue;}
        expected=I(t.proof[a[1]].formula,r.formula);
        if(t.proof[a[0]].formula!==expected)err(t,i,"MP expression",{major:t.proof[a[0]].formula,expected});
        continue;
      case "GEN":
        counts.gen++;if(a[1]<0||a[1]>=i){err(t,i,"GEN index");continue;}
        expected=Q(a[0],t.proof[a[1]].formula);break;
      case "CALL": {
        counts.calls++;const c=templates.get(a[0]);
        if(c.parameters.length!==a[1].length){err(t,i,"CALL arity");continue;}
        const env=new Map(c.parameters.map((p,j)=>[p,a[1][j]])),memo=new Map();
        expected=subst(c.output,env,memo);
        if(a[2].length!==c.guards.length)err(t,i,"CALL order guard arity");
        c.guards.forEach((g,j)=>{counts.orderGuards++;if(!le(subst(g[0],env,memo),subst(g[1],env,memo),a[2][j],t))err(t,i,"CALL dominance witness",{callee:c.name,j});});
        c.disequalities.forEach(g=>{counts.disequalityGuards++;if(!ne(subst(g[0],env,memo),subst(g[1],env,memo),t))err(t,i,"CALL disequality",{callee:c.name});});
        break;}
      default:err(t,i,"unrecognized rule",r.rule);continue;
      }
      if(!["GEN","CALL"].includes(r.rule))counts.primitive++;
      if(expected!==r.formula)err(t,i,"formula mismatch",{rule:r.rule,expected,actual:r.formula});
    }
    if(t.endpoint<0||t.endpoint>=t.proof.length||t.proof[t.endpoint].formula!==t.output)err(t,t.endpoint,"endpoint mismatch");
    active.delete(name);done.add(name);counts.templates++;
  }
  for(const n of imported)verify(n);
  return {status:errors.length?"fail":"pass",counts,canonicalTerms:nodes.length,errors:errors.slice(0,30),errorCount:errors.length,rootNames:imported.slice(-4),scope:"Merged L97 plus the two universal-instance templates; structural constructor identities and exact saved guards only. No literal machine or B compiler theorem."};
}

function runControls(originals) {
  const find=(d,rule)=>{for(const t of d.templates){const i=t.proof.findIndex(r=>r.rule===rule);if(i>=0)return[t,i,t.proof[i]];}throw Error(rule);};
  const controls=[["self MP",(a)=>{let[t,i,r]=find(a[0],"MP");r.args[0]=i;}],
["self GEN",(a)=>{let[t,i,r]=find(a[0],"GEN");r.args[1]=i;}],
["changed CALL actual",(a)=>{let[t,i,r]=find(a[0],"CALL");r.args[1][0]=a[0].terms.findIndex(t=>t[0]==="NUM"&&t[1]===0);}],
["invalid endpoint",(a)=>a[0].templates[0].endpoint=999999],
["old GATE primitive",(a)=>find(a[0],"GATE_Q218")[2].rule="GATE"],
["changed H1 formula",(a)=>find(a[0],"H1")[2].formula=a[0].terms.findIndex(t=>t[0]==="NUM"&&t[1]===0)],
["reversed H5 arguments",(a)=>find(a[0],"H5")[2].args.reverse()],
["invalid dominance path",(a)=>find(a[0],"R8")[2].args[4]=["path","X"]],
["missing GATE disequalities",(a)=>find(a[0],"GATE_Q218")[0].disequalities=[]],
["missing exposed order guard",(a)=>a[0].templates.find(t=>t.guards.length).guards=[]],
["missing called template",(a)=>a[0].templates=a[0].templates.filter(t=>t.name!=="nativeS")],
["wrong Self output",(a)=>a[1].templates.find(t=>t.name==="universalSelfInstanceFromVacuity").output=a[1].terms.findIndex(t=>t[0]==="NUM"&&t[1]===0)],
["cyclic Seriality call",(a)=>{let t=a[1].templates.find(t=>t.name==="universalSeriality");t.proof[0].args[0]="universalSeriality";}],
["swapped Q fields",(a)=>{let t=a[0].terms.find(t=>t[0]==="Q"&&t[1]!==t[2]);[t[1],t[2]]=[t[2],t[1]];}]];
  return controls.map(([name,f])=>{
    const a=JSON.parse(JSON.stringify(originals));f(a);
    try {const r=replayQ218Libraries(a);return {name,rejected:r.status==="fail",errors:r.errorCount};}
    catch(e){return {name,rejected:true,error:String(e)};}
  });
}
module.exports={replayQ218Libraries,runControls};
if(require.main===module) {
  const fs=require("node:fs"),crypto=require("node:crypto");
  if(process.argv.length!==4)throw Error("Usage: node replay_library.js neighborhood-certificate.json universal-certificate.json");
  const bytes=process.argv.slice(2).map(p=>fs.readFileSync(p));
  const data=bytes.map(b=>JSON.parse(b.toString("utf8")));
  const report=replayQ218Libraries(data);
  report.negativeControls=runControls(data);
  report.allCorruptionsRejected=report.negativeControls.every(n=>n.rejected);
  report.sourceSha256=bytes.map(b=>crypto.createHash("sha256").update(b).digest("hex"));
  report.checkerSha256=crypto.createHash("sha256").update(fs.readFileSync(__filename)).digest("hex");
  report.runtime=process.version;
  process.stdout.write(JSON.stringify(report,null,2)+"\n");
  process.exitCode=report.status==="pass"&&report.allCorruptionsRejected?0:1;
}

