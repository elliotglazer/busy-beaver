"""Tiny command-code and length diagnostics; no full proof word is encoded."""
from pathlib import Path
from datetime import datetime,timezone
from itertools import product
from math import isqrt
import hashlib,json
H=Path(__file__).resolve().parent;R=H.parents[2]
pins={
'lanes/q-machine/viable-alternative/q218-bounded-command-word-construction.txt':'531c03138095545e2e02564af7d0d2d236b6edf211c446a3b25ac967521df990',
'lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean':'ad4c8114db396437df2dce651efe76621b8ed37320abdfd14faf87609f9b41f8'}
for f,s in pins.items():assert hashlib.sha256((R/f).read_bytes()).hexdigest()==s
P=lambda a,b:(a+b)*(a+b+1)//2+b
def dec(n):
 s=(isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2
 return s-b,b
def ec(c,u):
 if c[0]==0:return P(0,u)
 if c[0]==1:return P(1,P(c[1],u))
 return P(c[1]+2,P(c[3],P(c[2],u)))
def parse(n):
 k,u=dec(n)
 if k==0:return (0,0,0,0),u
 x,v=dec(u)
 if k==1:return (1,x,0,0),v
 y,t=dec(v);return (2,k-2,y,x),t
def tails(cs):
 out=[0]
 for c in reversed(cs):
  t=ec(c,out[-1])+1
  assert t.bit_length()<8192
  out.append(t)
 return out
commands=[(0,0,0,0),(1,0,0,0),(1,3,0,0),(2,0,0,0),(2,1,2,3)]
words=0;maxbits=0;inequalities=0
for length in range(1,4):
 for cs in product(commands,repeat=length):
  ts=tails(cs);code=ts[-1]-1;got=[]
  for i in range(length):
   c,u=parse(code);got.append(c)
   assert u==ts[-2-i]
   if i+1<length:
    assert u>0;code=u-1
   else:assert u==0
  assert tuple(got)==cs
  if cs[0]==(2,0,0,0):assert ts[-1]-1>=3
  maxbits=max(maxbits,ts[-1].bit_length());words+=1
for A in (15,16,31):
 for u in range(20):
  for c in commands:
   assert max(c[1:])<=A
   assert ec(c,u)+1+A+8<=(u+A+8)**32;inequalities+=1
# Exact conservative length recurrence, allowing repeated earlier premises.
for i in range(1,12):
 T=134*((1<<i)-1);nxt=134*((1<<(i+1))-1)
 assert 2*T+37<=nxt and T+24<=nxt
for n in range(1,20):
 for w in range(4,20):
  p=n+w+16;L=134*((1<<n)-1)+2
  assert L<(1<<(n+8))<(1<<p)
  assert p*n*(1+4*L)<(1<<(p*p))
  assert 5*L+w+4<(1<<(p*p))
  assert (1<<(p*p))+n+9<(1<<(p**4))
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_WORD_CODE_DIAGNOSTIC_PASS','source_pins':pins,'tiny_words':words,'max_encoded_bits':maxbits,'one_step_inequalities':inequalities,'scope':'Only <=3-command words encoded. Full compiled words, execution traces and enormous resource towers were not constructed. Tests supplement the conventional review.'}
(H/'q218-command-word-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result))
