from pathlib import Path
import ast,re,json,subprocess
H=Path(__file__).resolve().parent;t=ast.parse((H/'test_lean_transport.py').read_text(encoding='utf-8-sig'));source=next(ast.literal_eval(n.value) for n in t.body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='source' for x in n.targets))
for k in ['CMD','CA','OUT','URL']:source=re.sub(r'\b'+k+r'\b',lambda m:'"test"',source)
p=H/'TransportSyntaxProbe.lean';p.write_text(source,encoding='utf-8');r=subprocess.run(['C:/Users/glaze/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe','-j1','-M2048',str(p)],cwd=H,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',timeout=60);print(r.returncode,r.stdout);assert r.returncode==0
