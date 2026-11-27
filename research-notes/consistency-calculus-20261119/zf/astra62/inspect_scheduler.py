from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'split_price.py')}
exec((root/'split_price.py').read_text(encoding='utf-8-sig').split('def run(protect_fail,keepzero):')[0],ns)
for k in ['base','source','prefix','patch','push','donor','entry','labels','state_at']:globals()[k]=ns[k]
for i in range(25,48):
    path=prefix(i)
    print(i,path,[(path[:j],state_at(path[:j])) for j in range(max(0,len(path)-3),len(path))])

