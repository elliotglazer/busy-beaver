from pathlib import Path
import json
out=Path(__file__).resolve().parent
items=json.loads((out/"ordinary-rotations.json").read_bytes());rows=json.loads((out/"native-pair189.sites.json").read_bytes())
def act(s,p,d):
 if not s.startswith(p):return s
 prefix=s[:len(p)];u=s[len(p):]
 maps={"0":[("00","0"),("01","10"),("1","11")],"1":[("0","00"),("10","01"),("11","1")]}
 for a,b in maps[d]:
  if u.startswith(a):return prefix+b+u[len(a):]
 raise ValueError((s,p,d))
ok=[]
for hist,n,t in items["results"]:
 def path(s):
  for p,d in hist:s=act(s,p,d)
  return s
 if all("000000" not in (s:=path(r[0])) and not(r[1]=="CI" and s.endswith("00000")) for r in rows):ok.append([hist,n,t])
result={"priced":len(items["results"]),"geometry_valid":len(ok),"best_valid":min([189]+[t for _,_,t in ok]),"valid":ok}
(out/"ordinary-rotations-geometry.json").write_text(json.dumps(result,indent=2));print({k:v for k,v in result.items() if k!="valid"})
