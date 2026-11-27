from pathlib import Path
p=Path(__file__).parent/'make_k214_allocator.py';s=p.read_text()
old="""  assert q in(1305,1339,1355),('unexpected changed guarded role',q)
  assert all(not a.s.leaf(ch)and T[q,bit][:2]==(bit,1)for bit,ch in enumerate(role))
  omitted.append(q);continue"""
new="""  ps=[p for p in paths[q]if a.s.subtree(tree,p)==role]
  local=set()
  for pref in ps:
   for bit,ch in enumerate(role):
    assert not a.s.leaf(ch),('changed leaf guard needs separate audit',q)
    dest,used=a.edge(T,q,pref,bit)
    assert dest is not None and ch in groups[dest]
    local.update(used)
  r=dict(r);r['required_suffix_any']=[''];r['required_full_prefix_any']=ps
  r['protected_detour_rows']=[list(k)for k in sorted(local)]
  omitted.append({'state':q,'replacement':'exact finite-prefix guard','prefixes':len(ps)})"""
assert old in s;p.write_text(s.replace(old,new))
