"""Finite AX/MP recoding check: equation tag3 ->2, term tags fixed."""
from pathlib import Path
from math import isqrt
import json,itertools,hashlib
H=Path(__file__).resolve().parent
axes=json.loads((H/'pra-iter12-axioms.json').read_text())
pair=lambda a,b:(a+b)*(a+b+1)//2+b
def unpair(n):
 w=(isqrt(8*n+1)-1)//2;b=n-w*(w+1)//2;return w-b,b
I=lambda a,b:4*pair(a,b)
def enc(f,env,tag):
 if isinstance(f,str):return int(f)if f.isdigit()else env[f]
 op,a,b=f;a,b=enc(a,env,tag),enc(b,env,tag)
 return 4*pair(a,b)+{'I':0,'C':0,'P':3,'R':2,'E':tag}[op]
def ax(j,a,b,c,tag):return enc(axes[j][1],dict(a=a,b=b,c=c),tag)
def translate(n,source,target):
 if n==0:return 0
 if n%4==source:
  a,b=unpair(n//4);return 4*pair(a,b)+target
 if n%4==0:
  a,b=unpair(n//4);return I(translate(a,source,target),translate(b,source,target))
 return n

def check(proof,tag):
 vals=[]
 for row in proof:
  if row[0]=='AX':v=ax(*row[1:],tag)
  elif row[0]=='D':assert row==['D'];v=2
  elif row[0]=='T':assert row==['T'];v=0
  elif row[0]=='B':assert row==['B'];v=I(4*pair(0,1)+tag,1)
  else:
   assert row[0]=='MP'and len(row)==3
   p,q=row[1:];assert 0<=p<len(vals)and 0<=q<len(vals)
   h=vals[q];assert h%4==0
   ant,v=unpair(h//4);assert ant==vals[p]
  vals.append(v)
 return vals

def reflexivity(tag):
 d=enc(['C','0',['P','5','9']],{},tag)
 rows=[['AX',1,0,0,0],['AX',7,0,0,d],['MP',0,1],['MP',0,2]]
 assert check(rows,tag)[-1]==tag
 return rows

def reverse(proof):
 out=[];indices=[]
 for row in proof:
  if row[0]=='D':
   offset=len(out)
   for q in reflexivity(3):out.append(q if q[0]=='AX'else[q[0],q[1]+offset,q[2]+offset])
  elif row[0] in('AX','T','B'):out.append(row)
  else:out.append(['MP',indices[row[1]],indices[row[2]]])
  indices.append(len(out)-1)
 ov=check(out,3);nv=check(proof,2)
 assert [ov[j]for j in indices]==[translate(x,2,3)for x in nv]
 return out

def main():
 old=reflexivity(3);new=reflexivity(2)
 assert check(new,2)==[translate(x,3,2)for x in check(old,3)]
 # New dummy2 actively used twice as an equality premise, not merely dropped.
 using_dummy=[['T'],['B'],['D'],['AX',7,0,0,0],['MP',2,3],['MP',2,4]]
 assert translate(316,3,2)==268 and translate(268,2,3)==316
 assert translate(1,3,2)==translate(1,2,3)==1
 assert check([['T'],['B']],2)==[translate(v,3,2) for v in check([['T'],['B']],3)]
 reverse_proof=reverse(using_dummy);assert check(reverse_proof,3)[-1]==3
 cases=0
 for abc in itertools.product((0,1,2,3,13,459),repeat=3):
  for j in range(12):
   x,y=ax(j,*abc,3),ax(j,*abc,2)
   assert translate(x,3,2)==y and translate(y,2,3)==x;cases+=1
 for f in(['P','5','9'],['R','0','1'],['C',['P','5','9'],['R','0','1']]):assert enc(f,{},2)==enc(f,{},3)
 assert enc(['E','0','1'],{},2)==10 and enc(['I',['E','0','1'],'1'],{},2)==268
 malformed=[row[:]for row in new];malformed[-1]=['MP',1,0]
 rejected=False
 try:check(malformed,2)
 except AssertionError:rejected=True
 assert rejected
 report={'status':'EQUATION_TAG2_FINITE_PROOF_RECODING_PASS','term_tags':{'C':0,'P':3,'It':2},'formula_tags_old':{'I':0,'E':3},'formula_tags_new':{'I':0,'E':2},'unrestricted_parameter_sample_cases':cases,'old_E00_proof':old,'new_E00_proof':new,'new_dummy_using_proof':using_dummy,'old_translation_of_dummy_using_proof':reverse_proof,'old_target':11,'new_target':10,'old_bridge':316,'new_bridge':268,'dummy2_maps_back_to_old_E00':3,'changed_MP_rejected':True,'native_row_kinds_checked':['AX','MP','D','T','B'],'goal1_fixed_both_ways':True,'bridge_recoding_both_ways':True,'scope':'Explicit four-row E00 derivation and uniform finite AX/MP proof translation; bounded numeric cases supplement structural induction. Source and literal runtime remain separate.'}
 raw=(json.dumps(report,indent=2)+'\n').encode();(H/'pra-equation-tag2-recoding.json').write_bytes(raw);print(json.dumps({k:v for k,v in report.items()if not isinstance(v,list)}))
if __name__=='__main__':main()

