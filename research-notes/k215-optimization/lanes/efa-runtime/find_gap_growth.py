from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
# Run the established symbolic checker with a trace-only collector at the already
# verified return point. This does not change transitions or acceptance.
p=HERE/'check_efa_candidate.py';s=p.read_text();needle="maxextra=max(maxextra,targets[rt.norm(state[3])]);break"
assert s.count(needle)==1
s=s.replace(needle,"extra=targets[rt.norm(state[3])]\n      if extra: extra_cases.append({'site':i,'path':path,'op':[op,arg],'branch':branch,'extra':extra})\n      maxextra=max(maxextra,extra);break")
s=s.replace("checked=0;maxticks=0;maxextra=0","checked=0;maxticks=0;maxextra=0;extra_cases=[]")
s=s.replace("r.update(status=", "r['extra_cases']=extra_cases\n r.update(status=")
s=s.replace("('scope','failures','coverage','startup')","('scope','failures','coverage','startup','extra_cases')")
exec(compile(s,str(p),'exec'),{'__name__':'__main__','__file__':str(p)})
