"""Full quantified standard-Q Hilbert checker with compact binary certificates.
This preserves quantified cut/MP. It is a source prototype, not a compiled TM.
Run this file for bounded self-tests. The unbounded search is never run by default.
"""
from pathlib import Path
import json
Z=('z',);F=('f',)
V=lambda n:('v',n)
S=lambda t:('s',t)
Add=lambda t,u:('p',t,u)
Mul=lambda t,u:('m',t,u)
Eq=lambda t,u:('e',t,u)
I=lambda a,b:('i',a,b)
All=lambda a:('a',a)
Not=lambda a:I(a,F)
Ex=lambda a:Not(All(Not(a)))
x,y=V(1),V(0)
Q_AXIOMS=[
 All(Not(Eq(S(V(0)),Z))),
 All(All(I(Eq(S(x),S(y)),Eq(x,y)))),
 All(I(Not(Eq(V(0),Z)),Ex(Eq(V(1),S(V(0)))))),
 All(Eq(Add(V(0),Z),V(0))),
 All(All(Eq(Add(x,S(y)),S(Add(x,y))))),
 All(Eq(Mul(V(0),Z),Z)),
 All(All(Eq(Mul(x,S(y)),Add(Mul(x,y),x)))),
]

def walk_transform(root,variable,depth=0):
 # Explicit postorder traversal: no host recursion bound is imposed on proofs.
 tasks=[(False,root,depth)];values=[]
 while tasks:
  finish,node,d=tasks.pop();tag=node[0]
  if finish:
   arity=len(node)-1;children=values[-arity:];del values[-arity:]
   values.append((tag,*children))
  elif tag in ('z','f'):values.append(node)
  elif tag=='v':values.append(variable(node[1],d))
  else:
   tasks.append((True,node,d))
   for child in reversed(node[1:]):tasks.append((False,child,d+int(tag=='a')))
 assert len(values)==1
 return values[0]

def shift_term(t,amount=1,cutoff=0):
 return walk_transform(t,lambda n,d:V(n+amount if n>=d else n),cutoff)

def shift_formula(a,amount=1,cutoff=0):
 return walk_transform(a,lambda n,d:V(n+amount if n>=d else n),cutoff)

def substitute_term(t,replacement,depth=0):
 return walk_transform(t,lambda n,d:shift_term(replacement,d)if n==d else V(n-1 if n>d else n),depth)

def instantiate(body,replacement,depth=0):
 return substitute_term(body,replacement,depth)

def generalize(a,variable):
 return All(walk_transform(a,lambda n,d:V(d if n==d+variable else n+1 if n>=d else n)))

def gamma(n):
 assert isinstance(n,int)and n>=0
 bits=bin(n+1)[2:];return '0'*(len(bits)-1)+bits

def syntax_bits(root):
 tasks=[root];out=[]
 prefixes={'z':'00','v':'01','s':'10','p':'110','m':'111','f':'00','e':'01','i':'10','a':'11'}
 while tasks:
  node=tasks.pop();tag=node[0];out.append(prefixes[tag])
  if tag=='v':out.append(gamma(node[1]))
  else:tasks.extend(reversed(node[1:]))
 return ''.join(out)
term_bits=syntax_bits
formula_bits=syntax_bits

class Invalid(ValueError):pass
class Reader:
 def __init__(self,bits):
  if not bits or set(bits)-{'0','1'}:raise Invalid('Nonempty bit string required')
  self.bits=bits;self.at=0
 def take(self,n):
  if self.at+n>len(self.bits):raise Invalid('Truncated certificate')
  ans=self.bits[self.at:self.at+n];self.at+=n;return ans
 def natural(self):
  zeros=0
  while self.take(1)=='0':zeros+=1
  return int('1'+self.take(zeros),2)-1
 def syntax(self,kind):
  tasks=[('parse',kind)];values=[]
  while tasks:
   task=tasks.pop()
   if task[0]=='finish':
    _,op,arity=task;children=values[-arity:];del values[-arity:];values.append((op,*children));continue
   kind=task[1];tag=self.take(2)
   if tag=='00':values.append(Z if kind=='t'else F);continue
   if kind=='t'and tag=='01':values.append(V(self.natural()));continue
   if kind=='t':
    if tag=='10':op,kinds='s',['t']
    else:op,kinds=('p'if self.take(1)=='0'else'm'),['t','t']
   elif tag=='01':op,kinds='e',['t','t']
   elif tag=='10':op,kinds='i',['f','f']
   else:op,kinds='a',['f']
   tasks.append(('finish',op,len(kinds)))
   tasks.extend(('parse',k)for k in reversed(kinds))
  if len(values)!=1:raise Invalid('Syntax stack')
  return values[0]
 def term(self):return self.syntax('t')
 def formula(self):return self.syntax('f')

# Each record has a4-bit opcode and self-delimiting arguments. There are no
# Cantor-coded proof trees. References point to earlier lines in the same flat list.
SIGNATURES={0:'n',1:'ffff',2:'ff',3:'ft',4:'f',5:'t',6:'ttt',7:'tt',8:'ttt',9:'ttt',10:'ttt',11:'ttt',12:'nn',13:'nn',14:'f'}

def line_bits(record):
 tag,*args=record
 if tag not in SIGNATURES or len(args)!=len(SIGNATURES[tag]):raise Invalid('Bad record')
 encode={'n':gamma,'f':formula_bits,'t':term_bits}
 return format(tag,'04b')+''.join(encode[k](arg)for k,arg in zip(SIGNATURES[tag],args))

def reference(lines,n):
 if not 0<=n<len(lines):raise Invalid('Reference is not an earlier line')
 return lines[n]

def infer(record,lines):
 tag,*xs=record
 if tag==0:
  if xs[0]>=7:raise Invalid('Unknown Q axiom')
  return Q_AXIOMS[xs[0]]
 if tag==1:
  a,b,c,u=xs;return I(I(I(c,u),a),I(I(a,c),I(b,c)))
 if tag==2:
  a,b=xs;return I(All(I(a,b)),I(All(a),All(b)))
 if tag==3:
  a,t=xs;return I(All(a),instantiate(a,t))
 if tag==4:
  a=xs[0];return I(a,All(shift_formula(a)))
 if tag==5:return Eq(xs[0],xs[0])
 if tag==6:
  c,a,b=xs;return I(Eq(c,a),I(Eq(c,b),Eq(a,b)))
 if tag==7:
  a,b=xs;return I(Eq(a,b),Eq(S(a),S(b)))
 if 8<=tag<=11:
  a,b,c=xs;op=Add if tag<=9 else Mul
  return I(Eq(a,b),Eq(op(a,c),op(b,c)))if tag%2==0 else I(Eq(a,b),Eq(op(c,a),op(c,b)))
 if tag==12:
  minor,major=(reference(lines,n)for n in xs)
  if major[0]!='i' or formula_bits(major[1])!=formula_bits(minor):raise Invalid('Invalid modus ponens')
  return major[2]
 if tag==13:return generalize(reference(lines,xs[0]),xs[1])
 if tag==14:return I(F,xs[0])
 raise Invalid('Unknown rule')

def check(bits):
 """Return all derived formulas, or None for a malformed proof certificate.
 Parsing, substitution and serialization use explicit stacks; no fixed
 host-recursion cutoff excludes deeply nested finite certificates.
 """
 try:
  r=Reader(bits);lines=[]
  while r.at<len(bits):
   tag=int(r.take(4),2)
   if tag not in SIGNATURES:raise Invalid('Unknown rule')
   methods={'n':r.natural,'t':r.term,'f':r.formula}
   args=[methods[k]()for k in SIGNATURES[tag]]
   lines.append(infer((tag,*args),lines))
  return lines
 except Invalid:return None

def refutes(bits):
 lines=check(bits)
 return lines is not None and F in lines

def certificate_code(bits):
 n=1
 for bit in reversed(bits):n=2*n+int(bit)
 return n

def bits_from_code(code):
 if code<1:raise Invalid('Zero is not a stream code')
 out=[]
 while code>1:
  out.append(str(code%2));code//=2
 return ''.join(out)

def search():
 """Specification-level fair search. Never invoked by the bounded test entrypoint."""
 n=1
 while True:
  bits=bits_from_code(n) # Sentinel1, first stream bit at the low end.
  if bits and refutes(bits):return n
  n+=1

def main():
 # Nested-binder substitution, with capture avoidance and index lowering.
 assert generalize(Eq(V(0),V(1)),0)==All(Eq(V(0),V(2)))
 assert generalize(Eq(V(0),V(1)),1)==All(Eq(V(1),V(0)))
 assert instantiate(All(Eq(V(1),V(0))),V(0))==All(Eq(V(1),V(0)))
 assert instantiate(All(Eq(V(2),V(1))),S(V(0)))==All(Eq(V(1),S(V(1))))
 terms=[Z,V(0),V(1),V(15),S(Z),Add(V(0),S(V(2))),Mul(S(V(0)),V(1))]
 forms=[F,Eq(V(0),Z),I(Eq(V(0),Z),F),All(Eq(V(1),V(0))),*Q_AXIOMS]
 count=0
 deep=F
 for _ in range(2000):deep=All(deep)
 deepbits=formula_bits(deep);reader=Reader(deepbits)
 assert formula_bits(reader.formula())==deepbits and reader.at==len(deepbits)
 assert formula_bits(shift_formula(deep))==deepbits
 for t in terms:
  r=Reader(term_bits(t));assert r.term()==t and r.at==len(r.bits);count+=1
 for f in forms:
  r=Reader(formula_bits(f));assert r.formula()==f and r.at==len(r.bits);count+=1
 # A Q axiom is instantiated, cut by MP, and then generalized.
 body=Q_AXIOMS[3][1]
 proof=[(0,3),(3,body,S(Z)),(12,0,1),(13,2,0)]
 bits=''.join(map(line_bits,proof));lines=check(bits)
 assert bits_from_code(certificate_code(bits))==bits
 goal=Eq(Add(S(Z),Z),S(Z))
 assert lines==[Q_AXIOMS[3],I(Q_AXIOMS[3],goal),goal,All(goal)]
 assert not refutes(bits)
 assert check(bits+line_bits((12,0,0))) is None
 assert check(bits+'1111') is None
 assert check('0000'+gamma(7)) is None
 # Every non-reference schema is round-tripped through the exact wire parser.
 samples=[]
 for tag,sig in SIGNATURES.items():
  if tag in (12,13):continue
  args=[0 if k=='n'else forms[(i+tag)%len(forms)]if k=='f'else terms[(i+tag)%len(terms)]for i,k in enumerate(sig)]
  record=(tag,*args);assert check(line_bits(record))==[infer(record,[])];samples.append(tag)
 out={'status':'PASS_BOUNDED_QUANTIFIED_Q_CHECKER_TESTS','axioms':Q_AXIOMS,
 'axiom_bit_lengths':[len(formula_bits(f))for f in Q_AXIOMS],
 'total_axiom_bits':sum(len(formula_bits(f))for f in Q_AXIOMS),
 'syntax_roundtrips':count,'deep_quantifier_test':2000,'logical_rule_opcodes':len(SIGNATURES),
 'all_nonreference_rule_roundtrips':samples,'example_proof_lines':4,'example_certificate_bits':len(bits),
 'scope':'Executable full quantified standard-Q proof checker only. No binary TM or B-internal correctness proof yet.'}
 Path(__file__).with_name('quantified-q-check.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items()if k!='axioms'}))
if __name__=='__main__':main()



