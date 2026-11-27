from pathlib import Path
import sys,json
out=Path(__file__).resolve().parent
checks=out.parent/"NF_AxCount_194/checks"
sys.path.insert(0,str(checks))
s=(checks/"physical.py").read_text()
i=s.index("    keys =");j=s.index("    selector =",i)
s=s[:i]+s[j:]
ns={"__name__":"phase_checks"}
exec(compile(s,str(checks/"physical.py"),"exec"),ns)
table=out/(sys.argv[1]+".tm" if len(sys.argv)>1 else "nf-fused.tm")
s=s.replace("        n = len(address)","        global current; current=(address,op,operand); n=len(address)")
exec(compile(s,"phase","exec"),ns)
try: print(ns["check"](out/("nf192.sites.json" if len(sys.argv)>1 else "nf-fused.sites.json"),table,out/"nf192.rerendered.tm",80))
except Exception: print(ns.get("current"));raise

