from pathlib import Path
import zipfile,json,hashlib,re
repo=Path.cwd()
names=["NF_AxCount_Research_Handoff.zip","NF_AxCount_Research_Handoff (1).zip","nf-interp.zip","nf-interp (1).zip"]
secret=re.compile(rb"(?:github_pat_[A-Za-z0-9_]{30,}|gh[pousr]_[A-Za-z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-proj-[A-Za-z0-9_-]{25,})")
res=[]
for name in names:
 p=Path(r"C:\Users\glaze\Downloads")/name
 with zipfile.ZipFile(p) as z:
  bad=[x.filename for x in z.infolist() if re.search(r"(?i)(conversation|chatlog|credentials|secrets|\.env$|id_rsa)",x.filename)]
  hits=[]
  for x in z.infolist():
   if x.file_size>20_000_000: continue
   if Path(x.filename).suffix.lower() in {".md",".txt",".json",".py",".lean",".tex",".log",".cjs",".js"}:
    raw=z.read(x)
    if secret.search(raw) or re.search(rb"(?m)^\s*\[ordinal [0-9]+",raw): hits.append(x.filename)
  res.append({"name":name,"bytes":p.stat().st_size,"sha256":hashlib.sha256(p.read_bytes()).hexdigest(),"members":len(z.infolist()),"flagged_names":bad,"flagged_content_paths":hits,"largest_member":max(x.file_size for x in z.infolist())})
print(json.dumps(res,indent=2))

