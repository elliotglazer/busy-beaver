import fused_source as f
for name,m in f.macro.items():
    leaves=f.flatten(m,"")
    print(name,max((len(p)-len(p.lstrip("0")) for p,k,x in leaves)),any("000000" in p for p,k,x in leaves))
