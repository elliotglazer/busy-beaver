  const liveSites=new Set([22]),todoSites=[22];
  while(todoSites.length){
    const i=todoSites.pop();
    for(const j of returns[i]??(nextJump[i]===undefined?[]:[nextJump[i]]))
      if(!liveSites.has(j)){liveSites.add(j);todoSites.push(j);}
  }
  const relevant=cases.filter(c=>liveSites.has(c.site));
  const rootState=renamed(157), guard=new Set([0,rootState,...engine.map(renamed)]);
  for(const q of engine)for(const row of dense[renamed(q)])guard.add(row.n);
  const touched=Array.from({length:184},()=>[]);
  for(const c of relevant){
    const qs=new Set(c.out.arms.map(a=>renamed(a>>1)));
    for(const q of qs)touched[q].push(c);
  }
  const bootSet=new Set(db.arms.map(a=>a>>1));
  function okCase(c){
    let q=renamed(c.q),h=c.h,t=c.t.slice();
    for(let n=0;n<=360;n++){
      if(n&&((c.stop==="gate"&&h===0)||(c.stop==="root"&&q===rootState&&h===38)||(c.stop==="halt"&&q===184)))
        return q===renamed(c.out.q)&&h===c.out.h&&t.every((x,k)=>x===c.out.t[k]);
      if(h<0||h>=47||q===184)return false;
      const r=dense[q][t[h]];
      t[h]=r.w;h+=r.d;q=r.n;
    }
    return false;
  }
  const incoming=Array.from({length:184},(_,q)=>dense.flat().filter(r=>r.n===q));
  const record={sites:liveSites.size,cases:relevant.length,protected:[...guard],tested:0,success:[]};
  for(let q=1;q<184;q++){
    if(guard.has(q)) continue;
    for(let t=1;t<q;t++){
      if(guard.has(t)) continue;
      const affected=[...new Set([...touched[q],...touched[t]])];
      const saved=dense[t].slice();
      for(const r of incoming[q])r.n=t;
      for(const bit of [0,1]){
        record.tested++;
        dense[t][bit]={...dense[q][bit],q:t};
        let pass=affected.every(okCase);
        if(pass&&(bootSet.has(q)||bootSet.has(t))){
          try{const b=boot(dense,184);pass=b.q===db.q&&b.h===db.h&&eq(b.ones,db.ones);}catch{pass=false;}
        }
        if(pass){
          check(relevant.every(okCase),"full replay failure");
          const ix=x=>x-(x>q?1:0);
          const table=dense.filter((_,k)=>k!==q).flat().map(r=>[ix(r.q),r.b,r.w,r.d===-1?"L":"R",ix(r.n)].join(" ")).join("\n")+"\n";
          const name="pa183-hybrid-"+q+"-"+t+"-"+bit+".tm";
          fs.writeFileSync(path.join(__dirname,name),table);
          record.success.push({q,t,bit,name,sha256:require("crypto").createHash("sha256").update(table).digest("hex")});
        }
        dense[t][bit]=saved[bit];
      }
      for(const r of incoming[q])r.n=q;
    }
  }
  fs.writeFileSync(path.join(__dirname,"hybrid-search.json"),JSON.stringify(record,null,2));
  console.log(JSON.stringify(record));
