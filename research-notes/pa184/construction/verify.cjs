'use strict';
// node verify.cjs path/to/jamesyc-BusyBeaver-checkout
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const root=process.argv[2];
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const here=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
const rec=JSON.parse(here('receipt-194.json'));
const z=JSON.parse(read('ZF192/data/source.json'));
const prior=read('ZF192/data/zf192.tm').trim().split(/\r?\n/).map(row=>{const [q,b,w,d,n]=row.split(' ');return [+w,d==='R'?1:-1,+n]});
const rows=prior.slice(); for(const [i,e] of Object.entries(rec.changedTransitionsIndexedByTwiceStatePlusBit))rows[+i]=e;
const defs={};for(const m of read('PA196/ProofSources/PA196/Program.lean').matchAll(/def (\w+) : Tree := \.node (.+)/g))defs[m[1]]=m[2].trim().replace(/\(\.leaf \(\.(\w+)(?: (\d+))?\)\)/g,(_,o,r)=>o+(r||'')).split(' ');
const macroTemplates={"node58":[["000",["dec","1"]],["001",["incLoop","6"]],["0100",["dec","2"]],["0101",["incLoop","1"]],["011000",["dec","1"]],["0110010",["inc","7"]],["01100110",["inc","6"]],["011010",["dec","6"]],["01101100",["inc","7"]],["011011010",["dec","6"]],["011011011",["incLoop","1"]],["0110111",["continueTo","3"]],["01110",["dec","7"]],["01111",["incLoop","2"]],["100",["dec","5"]],["1010",["inc","1"]],["10110",["inc","6"]],["110",["dec","6"]],["111",["incLoop","5"]]],"node55":[["000",["dec","1"]],["001",["incLoop","6"]],["0100",["dec","2"]],["0101",["incLoop","1"]],["011000",["dec","1"]],["0110010",["inc","7"]],["01100110",["inc","6"]],["011010",["dec","6"]],["01101100",["inc","7"]],["011011010",["dec","6"]],["011011011",["incLoop","1"]],["0110111",["continueTo","3"]],["01110",["dec","7"]],["01111",["incLoop","2"]],["100",["dec","4"]],["1010",["inc","1"]],["10110",["inc","6"]],["110",["dec","6"]],["111",["incLoop","4"]]],"node65":[["000",["dec","2"]],["0010",["inc","7"]],["0011000",["dec","6"]],["0011001",["breakTo","1"]],["0011010",["dec","7"]],["0011011",["incLoop","6"]],["00111",["continueTo","3"]],["010",["dec","7"]],["011",["incLoop","2"]],["1000",["dec","1"]],["10010",["inc","7"]],["100110",["inc","6"]],["1010",["dec","6"]],["101100",["inc","7"]],["1011010",["dec","6"]],["1011011",["incLoop","1"]],["10111",["continueTo","3"]],["110",["dec","7"]],["111000",["inc","1"]],["111001",["inc","1"]],["11101",["inc","1"]],["1111",["inc","1"]]],"inc1":[["",["inc","1"]]],"node72":[["000",["dec","8"]],["0010",["inc","7"]],["0011000",["dec","6"]],["0011001",["breakTo","1"]],["0011010",["dec","7"]],["0011011",["incLoop","6"]],["00111",["continueTo","3"]],["010",["dec","7"]],["011",["incLoop","8"]],["10",["dec","6"]],["11",["incLoop","5"]]],"node75":[["0000",["dec","8"]],["00010",["inc","7"]],["00011000",["dec","6"]],["00011001",["breakTo","1"]],["00011010",["dec","7"]],["00011011",["incLoop","6"]],["000111",["continueTo","3"]],["0010",["dec","7"]],["0011",["incLoop","8"]],["0100",["dec","6"]],["0101",["incLoop","4"]],["011000",["dec","1"]],["011001",["incLoop","6"]],["0110100",["dec","2"]],["0110101",["incLoop","1"]],["011011000",["dec","1"]],["0110110010",["inc","7"]],["01101100110",["inc","6"]],["011011010",["dec","6"]],["01101101100",["inc","7"]],["011011011010",["dec","6"]],["011011011011",["incLoop","1"]],["0110110111",["continueTo","3"]],["01101110",["dec","7"]],["01101111",["incLoop","2"]],["011100",["dec","4"]],["0111010",["inc","1"]],["01110110",["inc","6"]],["011110",["dec","6"]],["011111",["incLoop","4"]],["1000",["dec","2"]],["10010",["inc","7"]],["10011000",["dec","6"]],["10011001",["breakTo","1"]],["10011010",["dec","7"]],["10011011",["incLoop","6"]],["100111",["continueTo","3"]],["1010",["dec","7"]],["1011",["incLoop","2"]],["11000",["dec","1"]],["110010",["inc","7"]],["1100110",["inc","6"]],["11010",["dec","6"]],["1101100",["inc","7"]],["11011010",["dec","6"]],["11011011",["incLoop","1"]],["110111",["continueTo","3"]],["1110",["dec","7"]],["1111000",["inc","1"]],["1111001",["inc","1"]],["111101",["inc","1"]],["11111",["inc","1"]]],"node70":[["000",["dec","1"]],["001",["incLoop","6"]],["0100",["dec","2"]],["0101",["incLoop","1"]],["011000",["dec","1"]],["0110010",["inc","7"]],["01100110",["inc","6"]],["011010",["dec","6"]],["01101100",["inc","7"]],["011011010",["dec","6"]],["011011011",["incLoop","1"]],["0110111",["continueTo","3"]],["01110",["dec","7"]],["01111",["incLoop","2"]],["100",["dec","3"]],["1010",["inc","1"]],["10110",["inc","6"]],["110",["dec","6"]],["111",["incLoop","3"]]],"node49":[["00",["dec","1"]],["01",["incLoop","6"]],["100",["dec","2"]],["101",["incLoop","1"]],["11000",["dec","1"]],["110010",["inc","7"]],["1100110",["inc","6"]],["11010",["dec","6"]],["1101100",["inc","7"]],["11011010",["dec","6"]],["11011011",["incLoop","1"]],["110111",["continueTo","3"]],["1110",["dec","7"]],["1111",["incLoop","2"]]]};
const makeSites=(function makeSites(C,Z,T){const rm=new Set(Z.removed);let rs=Z.sites.filter(([p,o],i)=>!rm.has(i)&&!p.startsWith('1010100110')&&!p.startsWith('10101001110'));for(let [k,p] of C.pathList)for(let [s,o] of T[k])rs.push([p+s,o]);rs.sort((a,b)=>a[0]<b[0]?-1:1);return rs});
const sites=makeSites({pathList:rec.macroAddresses},z,macroTemplates);
const audit=(function audit(rows,sites,defs){
 const regI=[79,59,42,26,67,69,49,52,33,89,102],regD=[118,106,91,74,56,70,51,36,50,66,103];
 const er=[],raw=[],ord=[],pa=[];let pMap=new Map();
 function rec(n,s){if(defs[n]){rec(defs[n][0],s+'0');rec(defs[n][1],s+'1')}else{pMap.set(s,raw.length);raw.push([s,n])}}rec('node172','');
 function cut(p,b,k){while(k--){let j=p.lastIndexOf(b);if(j<0)throw Error('cut');p=p.slice(0,j)}return p}
 function at(p){while(!pMap.has(p)){if(p.endsWith('0')){let x=p.slice(0,-1);while(x.endsWith('0')&&!pMap.has(x))x=x.slice(0,-1);if(pMap.has(x))return pMap.get(x)}p+='0';if(p.length>100)throw Error('at')}return pMap.get(p)}
 function next(p){let j=p.lastIndexOf('0');return j<0?0:at(p.slice(0,j)+'1')}
 let edges=raw.map(([p,n],i)=>{let k=+(n.match(/\d+/)?.[0]||0);if(n.startsWith('inc'))return[next(p)];if(n.startsWith('dec'))return[next(cut(p,'0',1)),next(p)];if(n.startsWith('break'))return[next(cut(p,'0',k))];if(n.startsWith('continue'))return[at(cut(p,'1',k))];return []});
 let seq=new Map();raw.forEach(([p,n],i)=>{if(/^(inc|dec|halt)/.test(n)){seq.set(i,seq.size);ord.push(i)}});
 let close=i=>{let n=0;while(!seq.has(i)){i=edges[i][0];if(++n>15)throw Error('jump cycle')}return seq.get(i)};
 let idx=new Map(),addrs=new Map(),ns=0;
 sites.forEach(([p,o],i)=>{addrs.set(p.replace(/0+$/,''),i);if(/^(inc|dec|halt)/.test(o[0]))idx.set(i,ns++)});
 const dest=(tape)=>{let w='';for(let j=0;j<39;j++)w+=1-tape[38-j];return addrs.get(w.replace(/0+$/,''))};
 function exec(q,h,tape){for(let n=0;n<1200;n++){if(h< -38)return ['exit',q,h];if(h>8)return ['window',q,h];let b=tape[h+38],e=rows[2*q+b];if(!e)return ['halt',q,h];tape[h+38]=e[0];h+=e[1];q=e[2];if(q===157)return ['root',q,h];if(q===192)return ['halt',q,h]}return ['fuel',q,h]}
 let log=[],cases=0;
 for(let i=0;i<sites.length;i++){let [p,o]=sites[i];let a=new Uint8Array(47).fill(1);
 for(let j=0;j<p.length;j++)a[38-j]=1-(+p[j]);a[39]=0;a[46]=0;
 const wrap=(out,t)=>{let [kind,q,h]=out;if(kind!=='root'||h!==0||t[39]!==0||t[46]!==0||t.slice(40,46).some(k=>k!==1))return [kind,q,h];let d=dest(t);return d===undefined?['badaddress',Array.from(t.slice(0,39)).reverse().join('')]:d};
 let x=exec(157,0,a);cases++;if(o[0]==='halt'){log[i]=[];if(x[0]!=='halt')er.push([i,'halt',x]);continue}
 if(!/^(inc|dec)/.test(o[0])){log[i]=[wrap(x,a)];if(typeof log[i][0]!=='number')er.push([i,'jump',log[i]]);continue}
 let d=o[0]==='dec',expect=(d?regD:regI)[+o[1]+2];if(x[0]!=='exit'||x[1]!==expect||x[2]!==-39){er.push([i,'selector',expect,x]);log[i]=[];continue}
 log[i]=(d?[129,117]:[117]).map(q=>{cases++;let t=a.slice();return wrap(exec(q,-38,t),t)});
 if(log[i].some(v=>typeof v!=='number'))er.push([i,'return',log[i]])
 }
 let contracted=0,maxJump=0;for(let [i,a] of idx){let [p,o]=sites[i],n=ord[a];if(raw[n][1]!==o.join('').replace('Loop','')){er.push([i,'op',a]);continue}for(let [j,t] of log[i].entries()){let k=t,v=0;while(typeof k==='number'&&!idx.has(k)&&v<20){k=log[k]?.[0];v++}maxJump=Math.max(maxJump,v);if(idx.get(k)!==close(edges[n][j]))er.push([i,'target',j,idx.get(k),close(edges[n][j])]);else contracted++}}
 return {cases,errors:er.length,first:er.slice(0,6),arithmetic:idx.size,contracted,maxJump}
});
const runBlank=(raw,steps)=>{let t=new Set(),x=0,q=0;let changed={};for(let k=0;k<steps;k++){let b=+t.has(x),e=raw[q*2+b];if(!e)return {k,q,x};if(q===183)changed[b]=(changed[b]??0)+1;if(e[0])t.add(x);else t.delete(x);x+=e[1];q=e[2]}return {q,x,t:[...t].sort((a,b)=>a-b),changed}};
const result=audit(rows,sites,defs);assert.equal(result.errors,0);assert.equal(result.contracted,3810);assert.equal(sites.length,2966);
const a=runBlank(prior,44181),b=runBlank(rows,44181);assert.deepEqual(a,b);assert.equal(a.q,157);assert.equal(a.x,-121);
let stack=[0],seen=new Set(stack);while(stack.length){let q=stack.pop();for(let bit=0;bit<2;bit++){let n=rows[2*q+bit][2];if(n!==192&&!seen.has(n)){stack.push(n);seen.add(n)}}}
const qs=[...seen].sort((a,b)=>a-b),map=new Map(qs.map((q,i)=>[q,i]));map.set(192,qs.length);assert.deepEqual(qs,rec.donorSparseLabels);
const lines=qs.flatMap((q,i)=>[0,1].map(b=>{let [w,d,n]=rows[2*q+b];return [i,b,w,d===1?'R':'L',map.get(n)].join(' ')}));assert.equal(lines.join('\n')+'\n',here('pa194.tm').replace(/\r\n/g,'\n'));console.log(JSON.stringify({working:qs.length,setupSteps:44181,...result}));
module.exports = { rows, prior, sites, defs, audit, runBlank };
