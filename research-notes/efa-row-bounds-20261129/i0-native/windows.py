"""Synthesize native decoder nodes from bounded excursions of arbitrary old tape states.

The input at the starting head and its two predecessors are known. One further
cell on either side of the three-cell donor window is symbolic and exhausted
on both bits. A matched excursion restores the entire five-cell window
(except for the donor's jump erasures) and has the prescribed head offset.
"""
from collections import defaultdict
class Windows:
    def __init__(self,rows,seq_edges,inc,dec,issue,ret,literal,erase,maxsteps=7):
        self.rows=rows;self.edges=seq_edges;self.inc=inc;self.dec=dec;self.issue=issue
        self.twobit=False
        self.ret=ret;self.literal=literal;self.erase=erase;self.limit=maxsteps
        self.arms=defaultdict(int);self.count=0;self.known={};self.primary={};self.extras=0
        self.populate()
    def run(self,q,p,e,b,h):
        l,r=h>>1,h&1;bits=(l|(e<<1)|(p<<2)|(b<<3)|(r<<4))
        mem=bits;pos=3;steps=[];seen=set();original=q
        for _ in range(self.limit):
            if pos<0 or pos>4 or q<0 or (q,pos,mem) in seen:return
            seen.add((q,pos,mem))
            read=(mem>>pos)&1;steps.append((q,read))
            w,dr,q=self.rows[q][read]
            # Physical returns to the global decoder dispatch are relinked.
            if q==7:return
            mem=(mem&~(1<<pos))|(w<<pos);pos+=1 if dr else -1
            if pos==4 and mem==bits:
                if q>=0:yield q,steps
                if q in self.issue:yield 10000+self.issue[q],steps
            if b and pos==2 and mem==(bits&~8) and q in self.ret:
                yield 10000+self.ret[q],steps
            if b and p and pos==1 and mem==(bits&~12) and q==41:
                yield 10473,steps
            if self.twobit:
                if pos==5 and mem==bits:
                    if q>=0:yield 30000+q,steps
                    if q in self.issue:yield 40000+self.issue[q],steps
                if r and pos==3 and mem==(bits&~16) and q in self.ret:
                    yield 40000+self.ret[q],steps
                if r and b and pos==2 and mem==(bits&~24) and q==41:
                    yield 40473,steps
    def populate(self):
        while self.count<len(self.rows):
            q=self.count;self.count+=1;bq=1<<q
            for p in range(2):
                for e in range(2):
                    for b in range(2):
                        for h in range(4):
                            for dest,_ in self.run(q,p,e,b,h):
                                self.arms[p,e,b,h,dest]|=bq
    @staticmethod
    def each(mask):
        while mask:
            lo=mask&-mask;yield lo.bit_length()-1;mask^=lo
    def supporting(self,sub,p,e,b,h):
        if sub>=0:return self.arms.get((p,e,b,h,10000+sub),0)
        out=0
        for v in self.each(self.known[sub,b,p]):out|=self.arms.get((p,e,b,h,v),0)
        if self.twobit:
            c=h&1;grand=self.edges[sub][c]
            if grand>=0:out|=self.arms.get((p,e,b,h,40000+grand),0)
            else:
                for v in self.each(self.known[grand,c,b]):out|=self.arms.get((p,e,b,h,30000+v),0)
        return out
    def realize(self,t,p,e):
        key=t,p,e
        if key in self.primary:return self.primary[key]
        children=self.edges[t]
        # Recompute all acceptable old states from their actual transitions.
        for b,u in enumerate(children):
            if u<0:self.realize(u,b,p)
        good=(1<<self.count)-1
        for b,u in enumerate(children):
            for h in range(4):
                good &= self.supporting(u,p,e,b,h)
                if not good:break
            if not good:break
        if good:
            v=(good&-good).bit_length()-1
        else:
            def action(b,t):
                if t<0:return b,1,self.primary[t,b,p]
                if t in (470,471,472):
                    assert b;return 0,0,{470:15,471:38,472:41}[t]
                if t==473:
                    assert b and p;return 0,0,self.erase
                return b,1,self.inc[t-452] if t<461 else self.dec[t-461] if t<470 else -1
            v=self.literal(action(0,children[0]),action(1,children[1]));self.populate()
            good=1<<v
        self.primary[key]=v;self.known[key]=good
        return v
    def certify(self,t,q,p,e):
        visited=set();used=set();stats=defaultdict(int)
        def prove(t,q,p,e):
            k=t,q,p,e
            if k in visited:return
            visited.add(k)
            for b,c in enumerate(self.edges[t]):
                base_wanted={10000+c} if c>=0 else set(self.each(self.known[c,b,p]))
                for h in range(4):
                    wanted=base_wanted.copy()
                    if self.twobit and c<0:
                        v2=h&1;grand=self.edges[c][v2]
                        wanted.update([40000+grand] if grand>=0 else (30000+x for x in self.each(self.known[grand,v2,b])))
                    for v,trace in self.run(q,p,e,b,h):
                        if v in wanted:
                            used.update(trace);stats[len(trace)]+=1
                            if v>=30000:
                                stats['twoBitExits']+=1
                                if grand<0:prove(grand,v-30000,v2,b)
                            elif c<0:prove(c,v,b,p)
                            break
                    else:raise ValueError(('unmatched window',k,b,h,c))
        prove(t,q,p,e)
        return visited,used,dict(stats)

class TwoBitWindows(Windows):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.twobit=True;self.count=0;self.arms.clear();self.populate()

