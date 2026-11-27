from pathlib import Path
p=Path(__file__).with_name('quantified_q.py');text=p.read_text(encoding='utf-8-sig')
lo=text.index('def shift_term(');hi=text.index('def gamma(')
text=text[:lo]+'''def walk_transform(root,variable,depth=0):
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

''' +text[hi:]
lo=text.index('def term_bits(');hi=text.index('class Invalid(')
text=text[:lo]+'''def syntax_bits(root):
 tasks=[root];out=[]
 prefixes={'z':'00','v':'01','s':'10','p':'110','m':'111','f':'00','e':'01','i':'10','a':'11'}
 while tasks:
  node=tasks.pop();tag=node[0];out.append(prefixes[tag])
  if tag=='v':out.append(gamma(node[1]))
  else:tasks.extend(reversed(node[1:]))
 return ''.join(out)
term_bits=syntax_bits
formula_bits=syntax_bits

''' +text[hi:]
lo=text.index(' def term(self):');hi=text.index('# Each record')
text=text[:lo]+''' def syntax(self,kind):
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

''' +text[hi:]
text=text.replace("major[1]!=minor","formula_bits(major[1])!=formula_bits(minor)")
text=text.replace(' except (Invalid,RecursionError):return None',' except Invalid:return None')
text=text.replace(' Recursive Python parsing is a prototype implementation detail; the target\n machine will use an explicit stack with the same bounded syntax traversal.',' Parsing, substitution and serialization use explicit stacks; no fixed\n host-recursion cutoff excludes deeply nested finite certificates.')
needle=" count=0\n"
text=text.replace(needle," count=0\n deep=F\n for _ in range(2000):deep=All(deep)\n deepbits=formula_bits(deep);reader=Reader(deepbits)\n assert formula_bits(reader.formula())==deepbits and reader.at==len(deepbits)\n assert formula_bits(shift_formula(deep))==deepbits\n")
text=text.replace("'syntax_roundtrips':count,","'syntax_roundtrips':count,'deep_quantifier_test':2000,")
p.write_text(text,encoding='utf-8')
