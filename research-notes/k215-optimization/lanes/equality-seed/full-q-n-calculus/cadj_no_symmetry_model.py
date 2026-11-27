"""Exact ray/finite-exception algebra checks for the infinite no-SYM model.
Finite-event comparison checks equality on the entire integer line for each
chosen tuple, not merely on a fixed bounded interval. Not a kernel proof.
"""
from dataclasses import dataclass
from pathlib import Path
import random,json

@dataclass(frozen=True)
class Row:
    orientation:int # 1 upper, 0 lower
    boundary:int
    exceptions:frozenset
    def has(self,p):
        _,n=p
        base=n>self.boundary if self.orientation else n<self.boundary
        return bool(base)^bool(p in self.exceptions)
    def complement(self):
        level=frozenset({(0,self.boundary),(1,self.boundary)})
        return Row(1-self.orientation,self.boundary,self.exceptions^level)
    def add(self,p):
        e=set(self.exceptions)
        base=p[1]>self.boundary if self.orientation else p[1]<self.boundary
        if base:e.discard(p)
        else:e.add(p)
        return Row(self.orientation,self.boundary,frozenset(e))
    def dominates_at(self):
        coords=[self.boundary]+[p[1]for p in self.exceptions]
        return min(coords)-1 if self.orientation else max(coords)+1

@dataclass(frozen=True)
class Object:
    canonical:bool
    row:Row
    profile:tuple

def canonical(p):return Object(True,Row(p[0],p[1],frozenset()),p)
def ghost(row):return Object(False,row,(row.orientation,row.dominates_at()))
def E(x,y):return y.canonical and y.profile==x.profile
def R(x,y):return x.row.has(y.profile)
def cadj(x,y):
    row=x.row.complement()
    if y.canonical:row=row.add(y.profile)
    return ghost(row)

def events(rows,extra=()):
    coords=set(extra)
    for r in rows:
        coords.add(r.boundary);coords.update(p[1]for p in r.exceptions)
    # All predicates are constant in every gap between these event points.
    # Both points at each event and one neighbor in each nonempty gap suffice.
    return[(o,n+d)for n in coords for d in(-1,0,1)for o in(0,1)]

def main():
    r=random.Random(195222);count=0;transport=0
    objects=[canonical((o,n))for o in(0,1)for n in range(-3,4)]
    for _ in range(300):
        row=Row(r.randrange(2),r.randrange(-9,10),frozenset((r.randrange(2),r.randrange(-12,13))for _ in range(r.randrange(8))))
        x=ghost(row);objects.append(x)
        p=canonical(x.profile)
        assert not R(x,x)and E(x,p)and not E(p,x)
        for u in events([row,p.row]):assert not row.has(u)or p.row.has(u)
    for _ in range(3000):
        x,y=r.choice(objects),r.choice(objects);z=cadj(x,y)
        assert not R(z,z)
        for pt in events([x.row,z.row], [y.profile[1]]):
            assert z.row.has(pt)==((not x.row.has(pt))or(y.canonical and pt==y.profile))
        count+=1
        p=canonical(x.profile);u=r.choice(objects)
        assert E(x,p)
        assert R(u,x)==R(u,p)
        assert not R(x,u)or R(p,u)
        assert E(x,y)==E(p,y)
        transport+=1
    # Concrete reverse-container failure.
    x=ghost(Row(1,0,frozenset()));p=canonical(x.profile);u=canonical((0,0))
    assert E(x,p)and R(p,u)and not R(x,u)
    report={'status':'INFINITE_RAY_ALGEBRA_CHECK_PASS','generated_objects':len(objects),
      'cadj_exact_event_comparisons':count,'transport_cases':transport,
      'reverse_container_failure':{'ghost_upper_boundary':0,'profile_upper_boundary':-1,'member_coordinate':0},
      'scope':'Finite tuple tests with exact whole-integer-line event comparison; conventional universal proof and WS1S decidability reduction remain in companion note.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))
if __name__=='__main__':main()
