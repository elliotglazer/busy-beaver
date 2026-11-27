"""Exact helpers for C1 same-witness partially canonical output."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();PP='e9e2f0107287a077b5428bdc21e492343ba2fad43567146134e6eb3d253b017d';base=load(H/'native-c2-existential-assembly-helpers-certificate.json',PP);prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0;added=[]
def add(name,params,p):
 sc=export(name,params,p,[list(g)for g in sorted(required(p))]);added.append(sc);schemas[name]=sc;return sc
def ai(p,q):
 a,b=nodes[p][2],nodes[q][2];h=hyp(I(a,N(b)));return abstract(h,mp(mp(h,p),q))
def al(ps):
 p=ps[-1]
 for q in reversed(ps[:-1]):p=ai(q,p)
 return p
def li(p):return neg_imp_left(p)
def ri(p):return dne(neg_imp_right(p))
Do=enc(parse(witness,6544));Ds=enc(parse(witness,6548));Wo=enc(parse(witness,6563));Po=enc(parse(witness,7415));Uo=enc(parse(witness,18676));Fo=enc(parse(witness,34205));Co=enc(parse(witness,32530));Bo=enc(parse(witness,witness['definitions']['Composition_support_body']))
Dn=enc(parse(source,589));Dsn=enc(parse(source,594));Wn=enc(parse(source,2210));Fn=enc(parse(source,9385));Cn=enc(parse(source,9402));Bn=AND(Dsn,AND(Wn,AND(Po,AND(Uo,AND(Fn,Cn)))))
Smap=I(AND(Do,AND(Ds,Wo)),AND(Dn,AND(Dsn,Wn)));Fmap=I(Fo,Fn);Cmap=I(Co,Cn)
hs,hf,hc,hd,hb=[hyp(x)for x in(Smap,Fmap,Cmap,Do,Bo)];bundle=li(hb);graphs=ri(hb);ds=li(bundle);r=ri(bundle);ww=li(r);r=ri(r);pp=li(r);r=ri(r);uu=li(r)
assert [nodes[x][2]for x in(ds,ww,pp,uu)]==[Ds,Wo,Po,Uo]
typed=mp(hs,al([hd,ds,ww]));supports=ri(typed);newds=li(supports);neww=ri(supports);newf=mp(hf,li(graphs));newc=mp(hc,ri(graphs));q=al([newds,neww,pp,uu,newf,newc]);assert nodes[q][2]==Bn
for hh in(hb,hd,hc,hf,hs):q=abstract(hh,q)
add('c1KnownOutputFieldsPointwise',(),q)
# The generic outer row map has two proved implication inputs.
d0,d1,e0,e1=[T('VAR','c1OuterRowMap',n)for n in('d0','d1','e0','e1')];hmap=hyp(I(d0,d1));hcond=hyp(I(d0,I(e0,e1)));hrow=hyp(AND(d0,e0));a=li(hrow);e=ri(hrow);p=ai(mp(hmap,a),mp(mp(hcond,a),e));p=abstract(hmap,abstract(hcond,abstract(hrow,p)));add('c1OuterRowMap',(d0,d1,e0,e1),p)
x,a,b=[T('VAR','c1ExistsMap',n)for n in('x','a','b')];h=hyp(Q(x,I(a,b)));ct=gen(x,contra_theorem(a,b));qn=mp(mp(call('distribution',I(a,b),I(N(b),N(a)),x),ct),h);ip=mp(call('distribution',N(b),N(a),x),qn);p=abstract(h,contra(ip));assert nodes[p][2]==I(Q(x,I(a,b)),I(EX(x,a),EX(x,b)));add('c1ExistsMap',(x,a,b),p)
p=Vac(parse(witness,6544),28);assert nodes[p][2]==I(Do,Q(numeral(28),Do));add('c1OldRowDomain27VacuousAt28',(),p)
p,_=Alpha(parse(witness,6544)[2],2,28);assert nodes[p][2]==I(Do,Dn);add('c1OldRowDomain27ToCanonical',(),p)
cert={**base,'format':'native-c1-partial-witness-helpers-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PP,'definitions':{'OldDomain27':Do,'CanonicalDomain27':Dn,'OldSupportBody28':Bo,'PartiallyCanonicalSupportBody28':Bn,'SupportMap':Smap,'FunMap':Fmap,'ComposeMap':Cmap,'OldP27':Po,'OldU27':Uo},'meaning':'Concrete pointwise output-fields helper with explicit support/Fun/Compose implication inputs; generic finite existential/row maps and exact D27 vacuity/domain proofs. Old P/U retained literally.'}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
out=H/'native-c1-partial-witness-helpers-certificate.json';assert not out.exists();out.write_bytes(raw)
r={'status':'C1_PARTIAL_WITNESS_HELPERS_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in added},'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-partial-witness-helpers-generation.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
