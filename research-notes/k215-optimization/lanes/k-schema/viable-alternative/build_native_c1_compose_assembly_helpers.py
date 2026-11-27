"""Small native helpers consumed by the exact C1 Compose assembly."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();added=[]
def add(name,params,p):
 sc=export(name,params,p,[list(g)for g in sorted(required(p))]);added.append(sc);schemas[name]=sc;return sc
p0,p1,e0,e1=[T('VAR','c1ComposeIffMap',n)for n in('p0','p1','e0','e1')]
def ANDintro(p,q):
 a=nodes[p][2];b=nodes[q][2];h=hyp(I(a,N(b)));return abstract(h,mp(mp(h,p),q))
pps=hyp(I(p0,p1));psp=hyp(I(p1,p0));ees=hyp(I(e0,e1));ese=hyp(I(e1,e0));old=hyp(AND(I(p0,e0),I(e0,p0)))
ope=neg_imp_left(old);oep=dne(neg_imp_right(old))
pnew=hyp(p1);ef=abstract(pnew,mp(ees,mp(ope,mp(psp,pnew))))
enew=hyp(e1);pr=abstract(enew,mp(pps,mp(oep,mp(ese,enew))))
f=abstract(old,ANDintro(ef,pr))
for hh in(ese,ees,psp,pps):f=abstract(hh,f)
add('c1ComposeIffMap',(p0,p1,e0,e1),f)
a,b,c,d=[T('VAR','c1ComposeImplicationMap',n)for n in('a','b','c','d')];ca=hyp(I(c,a));bd=hyp(I(b,d));ab=hyp(I(a,b));cc=hyp(c)
f=abstract(ca,abstract(bd,abstract(ab,abstract(cc,mp(bd,mp(ab,mp(ca,cc)))))))
add('c1ComposeImplicationMap',(a,b,c,d),f)
def allD(c,j):z=c['terms'][j];assert z[0]=='Q';return c['terms'][z[1]][1],*imp(c,z[2])
_,old6,oj=allD(witness,32530);_,old7,om=allD(witness,oj);_,new29,nj=allD(source,9402);_,new30,nm=allD(source,nj)
assert(old6,old7,new29,new30)==(6392,6395,723,728)
Ds=[]
for row,oldid,newid,name in[(29,old6,new29,'c1ComposeCanonicalDomain29ToOld'),(30,old7,new30,'c1ComposeCanonicalDomain30ToOld')]:
 oldformula=subst(parse(witness,oldid),6 if row==29 else 7,row);newformula=parse(source,newid)
 assert oldformula==('Q',2,('I',('R',1,2),('R',row,2)))
 f=align_one(newformula,oldformula);assert nodes[f][2]==I(enc(newformula),enc(oldformula));add(name,(),f);Ds.append((enc(oldformula),enc(newformula)))
cert={**base,'format':'native-c1-compose-assembly-helpers-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PIN,'definitions':{'OldDomain29':Ds[0][0],'CanonicalDomain29':Ds[0][1],'OldDomain30':Ds[1][0],'CanonicalDomain30':Ds[1][1]},'meaning':'Two generic closed implication/biconditional assembly templates and two exact paid canonical-to-old domain maps for Compose member29/30. Inputs of generic templates remain explicit theorem premises, consumed by linked concrete proof.'}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
out=H/'native-c1-compose-assembly-helpers-certificate.json';assert not out.exists();out.write_bytes(raw)
r={'status':'C1_COMPOSE_ASSEMBLY_HELPERS_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in added},'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-compose-assembly-helpers-generation.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
