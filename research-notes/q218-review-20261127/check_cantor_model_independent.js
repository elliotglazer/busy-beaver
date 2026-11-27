"use strict";
// Additive independent finite check of the proposed all-natural Cantor-list model.
const fs = require("fs");
function bitlen(n){return n===0n?0:n.toString(2).length;}
function unpair(n){let lo=0n,hi=n+1n;while(hi-lo>1n){const m=(lo+hi)>>1n;if(m*(m+1n)/2n<=n)lo=m;else hi=m;}const b=n-lo*(lo+1n)/2n;return[lo-b,b];}
function decode(n){if(n<2n)return null;const[h,t]=unpair((n>>1n)-1n);return{key:h>>1n,bit:h&1n,tail:t};}
function cons(y,b,x,c){const s=x+2n*y+b;return s*(s+1n)+2n*x+2n+c;}
function look(x,u){while(x>=2n){const p=decode(x);if(p.key===u)return p.bit;x=p.tail;}return 0n;}
function rho(x,u){return (x&1n)^(u&1n)^look(x,u);}
function trace(x){
  const b=1n<<BigInt(bitlen(x)),D=2n*b*b,r=b-1n+2n*b*x;
  if(x<2n)return{W:r+D,M:1n,U:D};
  const z=trace(decode(x).tail);
  return{W:r+D*z.W,M:1n+D*z.M,U:D*z.U};
}
function parseTrace(t,x){
  let a=1n,last=x,mask=0n,rows=0;
  while(a<t.U){
    if((t.M/a)%2n!==1n)throw Error("boundary");
    const q=t.W/a;
    let b=1n;while((q&b)!==0n)b*=2n;
    const v=(q/(2n*b))%b,D=2n*b*b;
    if(v!==last||b!==(1n<<BigInt(bitlen(v))))throw Error("trace payload");
    mask+=a;rows++;a*=D;
    if(last<2n){if(a!==t.U)throw Error("terminal");break;}
    last=decode(last).tail;
  }
  if(a!==t.U||mask!==t.M||t.W/t.U!==1n)throw Error("trace exhaustiveness");
  return rows;
}
let diag=0,identities=0,records=0,maxratio=0,tracecases=0,powerCases=0;
for(let x=0n;x<4096n;x++){
  if(rho(x,x)!==0n)throw Error("diagonal");
  diag++;
  const t=trace(x);parseTrace(t,x);
  if(!(t.U<=t.W&&t.W<2n*t.U&&t.M<t.U))throw Error("marker");
  if(t.W>2n*(x+1n)**8n)throw Error("numeric polynomial bound");
  const L=bitlen(t.W);
  if(x>0n&&L>8*bitlen(x))throw Error("bit bound");
  if(x===0n&&L!==2)throw Error("zero trace");
  tracecases++;maxratio=Math.max(maxratio,L/Math.max(1,bitlen(x)));
  let cur=x;
  while(cur>=2n){const p=decode(cur);if(!(p.key<cur&&p.tail<cur&&(p.tail+1n)**2n<=cur))throw Error("descent");cur=p.tail;}
}
for(let x=0n;x<48n;x++)for(let y=0n;y<48n;y++){
  const b=(x&1n)^(y&1n),c=1n-(x&1n),z=cons(y,b,x,c),d=decode(z);
  if(d.key!==y||d.bit!==b||d.tail!==x||(z&1n)!==c)throw Error("constructor");records++;
  for(let u=0n;u<64n;u++){if(rho(z,u)!==((1n-rho(x,u))|(u===y?1n:0n)))throw Error("cadj");identities++;}
  for(const u of[z,x,y,2n*z+1n]){if(rho(z,u)!==((1n-rho(x,u))|(u===y?1n:0n)))throw Error("boundary");identities++;}
}
let seed=736291n;function rnd(){seed=(seed*6364136223846793005n+1442695040888963407n)&((1n<<256n)-1n);return seed;}
for(let i=0;i<32;i++){
  const x=rnd(),y=rnd(),z=cons(y,(x&1n)^(y&1n),x,1n-(x&1n));
  for(const u of[x,y,z,rnd()]){if(rho(z,u)!==((1n-rho(x,u))|(u===y?1n:0n)))throw Error("large");identities++;}
  const t=trace(x);parseTrace(t,x);
  if(t.W>2n*(x+1n)**8n)throw Error("large trace bound");
  tracecases++;
}
for(let n=1n;n<1024n;n++){
  let oddDivisorsOne=true;
  for(let d=3n;d<=n;d+=2n)if(n%d===0n){oddDivisorsOne=false;break;}
  if(oddDivisorsOne!==((n&(n-1n))===0n))throw Error("Pow2");
  powerCases++;
}
const receipt={status:"PASS",model:"single Cantor pair, head=2*key+bit",diagonalCases:diag,
 constructorCases:records,CADJIdentityCases:identities,traceCases:tracecases,powerPredicateCases:powerCases,
 largestTraceBitsPerInputBit:maxratio,scope:"independent finite arithmetic and literal trace checks; no emitted I-Delta0 proof bank"};
console.log(JSON.stringify(receipt,null,2));
if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify(receipt,null,2)+"\n");
