from pathlib import Path
HERE=Path(__file__).resolve().parent
src=HERE.parent/'physical-folds/plateau_layout2.py'
body=src.read_text(encoding='utf-8-sig')
body=body.replace("P/'pa196-complete-entry-guards.json'", "P.parent/'physical-folds/pa196-complete-entry-guards.json'")
body=body.replace('root=cv(tree)', "root=cv(tree)\nanchor=cv(next(iter(groups[1329])))\nlocked={cv(n) for n in pa.sp.nodes(next(iter(groups[1329])))}")
body=body.replace('if leaf(q):return []','if leaf(q) or q in locked:return []')
body=body.replace('def score(q):', '''@lru_cache(None)
def ci_safe(q,trail):
 if leaf(q):return True
 for bit,ch in enumerate(N[q]):
  if leaf(ch):
   if N[ch]==('CI',1) and trail>=5:return False
  elif not ci_safe(ch,min(5,trail+1) if bit==0 else 0):return False
 return True

def score(q):''')
body=body.replace('reach=reachable(q);b=bounds(q)', 'reach=reachable(q);b=bounds(q)\n if anchor not in reach or not ci_safe(q,0):return None')
body=body.replace('deadline=start+35','deadline=start+30').replace('range(1,25)','range(1,31)')
body=body.replace("print('level',levels[-1],flush=True)","pass # compact output only")
body=body.replace('boundary.cache_clear();bounds.cache_clear()', 'boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()')
body=body.replace("P/'plateau-layout2'", "P/'locked1329-layout'")
body=body.replace("'scope':'Closed-factor global rotations, exact primitive word and two guarded CFG checks for every saved source. Context-retention score is a heuristic, not physical allocation. No table emitted.'", "'scope':'Locked1329 subtree: no rotation inside its DAG and exact anchor required throughout. CI1 parent paths cannot end in five zeros. Closed-factor rotations, exact primitive word and two CFG checks. Context score is heuristic; no table accepted.'")
(HERE/'locked1329_layout.py').write_text(body,encoding='utf-8')
