from pathlib import Path
p=Path(__file__).parent
s=(p/'occurrence_local_plus3.py').read_text()
s=s.replace("rr=replace_at(parent,path,new);evaluated+=1", """n_before=len(N)
      rr=replace_at(parent,path,new);evaluated+=1""")
s=s.replace("if H[rr] in visited:continue", """if H[rr] in visited:
       for xx in N[n_before:]:del intern[xx]
       del N[n_before:];del H[n_before:];boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()
       continue""")
s=s.replace("if sc is None:continue", """if sc is None:
       for xx in N[n_before:]:del intern[xx]
       del N[n_before:];del H[n_before:];boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()
       continue""")
s=s.replace("out=OWN/'occurrence-local-plus3'", "out=OWN/'occurrence-local-bounded'")
(p/'occurrence_local_bounded.py').write_text(s)
