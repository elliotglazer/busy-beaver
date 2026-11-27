from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'split_price.py')}
exec((root/'split_price.py').read_text(encoding='utf-8-sig').split('def run(protect_fail,keepzero):')[0],ns)
for k in ['base','source','prefix','patch','push','donor','entry','labels','state_at']:globals()[k]=ns[k]
for i in [4292,4296,4301,4302,4321]:
    path=prefix(i)
    print(i,path,[(path[:j],state_at(path[:j])) for j in range(4,min(len(path),12))])

