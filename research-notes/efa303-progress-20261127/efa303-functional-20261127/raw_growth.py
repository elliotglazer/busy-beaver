"""Exact raw decoder size/rank checks; no universal evaluator is assumed."""
from math import isqrt
from pathlib import Path
import json

def pair(a,b):return (a+b)*(a+b+1)//2+b
def unpair(q):
 w=(isqrt(8*q+1)-1)//2;b=q-w*(w+1)//2;return w-b,b
def bits(a):return max(1,a.bit_length())
def decode(c):
 if c==0 or c%4==1:return None
 return (c%4,*unpair(c//4))

def main():
 count=100001; leaves=[0]*count;nodes=[0]*count;rank=[0]*count;maximum_ratio=0
 for c in range(count):
  d=decode(c)
  if d is None:leaves[c]=nodes[c]=rank[c]=1
  else:
   tag,a,b=d;assert max(a,b)<c and 4*pair(a,b)+tag==c
   assert bits(a)+bits(b)<=bits(c)
   leaves[c]=leaves[a]+leaves[b];nodes[c]=nodes[a]+nodes[b]+1
   if tag==0:rank[c]=rank[a]+rank[b]
   elif tag==3:rank[c]=max(rank[a],rank[b])+2
   elif tag==2:rank[c]=max(rank[a],rank[b]+2)+2
   else:raise AssertionError('tag')
  assert nodes[c]==2*leaves[c]-1
  assert leaves[c]<=bits(c)
  assert rank[c]<=4*nodes[c]<8*bits(c)
 pairs=0
 for a in range(513):
  for b in range(513):
   for tag in (0,2,3):
    c=4*pair(a,b)+tag
    if not c:continue
    assert bits(a)+bits(b)<=bits(c)
    pairs+=1
 # Polynomial/exponential envelope inequalities used in the exact induction.
 inequalities=0
 for u in range(4,1001):
  assert (2*u+1)**2<=1<<(2*u)
  assert 2*u*u<=1<<(2*u)
  assert 2*u<=1<<u
  inequalities+=3
 out={'status':'PASS','raw_codes':count,'constructor_bit_inequalities':pairs,'envelope_inequalities':inequalities,'max_observed_nodes':max(nodes),'max_observed_rank':max(rank),'alias_C00_handled_as_atom':decode(0) is None,'scope':'finite tests of exact coding and arithmetic rank identities; generic envelope proved in RAW-GROWTH.md'}
 p=Path(__file__).with_name('raw-growth-receipt.json');p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
