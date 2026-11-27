from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'unary_price.py')};exec((root/'unary_price.py').read_text(encoding='utf-8-sig').split('seen=set();out=[]')[0],ns)
s=ns['s'];tr=ns['tree'];group=ns['groups']
def w(t):return tuple((op,arg) for _,op,arg in s.sites(t))
for left,right in [(4236,4289),(4236,4262),(4255,4289),(4233,4289),(4234,4289)]:
   pattern=tuple((op,arg) for _,op,arg in ns['rows'][left:right]);hits=[]
   for t,qs in group.items():
       if w(t)==pattern:hits.append(sorted(qs))
   print(left,right,len(pattern),hits)

