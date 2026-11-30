"""Jointly synthesize literal actions for several address contexts at one time."""
from collections import defaultdict
from functools import cache
from windows import Windows

class SharedWindows(Windows):
    def __init__(self,*args,**kwargs):
        self.alternatives=defaultdict(int);self.actions_indexed=0
        super().__init__(*args,**kwargs)
    @staticmethod
    def action_code(w,dr,q):return 4*(q+1)+2*dr+w
    @staticmethod
    def unpack(a):return (a&1,(a>>1)&1,(a>>2)-1)
    def possible(self,w,dr,q,p,e,b,h):
        l,r=h>>1,h&1;initial=l|(e<<1)|(p<<2)|(b<<3)|(r<<4)
        mem=(initial&~8)|(w<<3);pos=4 if dr else 2;seen=set()
        for _ in range(self.limit):
            if q==7:return
            if pos==4 and mem==initial:
                if q>=0:yield q
                if q in self.issue:yield 10000+self.issue[q]
            if b and pos==2 and mem==(initial&~8) and q in self.ret:yield 10000+self.ret[q]
            if b and p and pos==1 and mem==(initial&~12) and q==41:yield 10473
            if q<0 or pos<0 or pos>4 or (q,pos,mem) in seen:return
            seen.add((q,pos,mem))
            read=(mem>>pos)&1;w,dr,q=self.rows[q][read]
            mem=(mem&~(1<<pos))|(w<<pos);pos+=1 if dr else -1
    def extend_actions(self):
        for q in range(-1 if self.actions_indexed==0 else self.actions_indexed,len(self.rows)):
            for dr in (0,1):
                for w in (0,1):
                    ac=1<<self.action_code(w,dr,q)
                    for p in (0,1):
                        for e in (0,1):
                            for b in (0,1):
                                for h in range(4):
                                    for dst in self.possible(w,dr,q,p,e,b,h):
                                        self.alternatives[p,e,b,h,dst]|=ac
        self.actions_indexed=len(self.rows)
    def arm_candidates(self,sub,p,e,b,index):
        accepted=[10000+sub] if sub>=0 else list(self.each(self.known[sub,b,p]))
        full=None
        for h in range(4):
            choices=0
            for v in accepted:choices|=index.get((p,e,b,h,v),0)
            full=choices if full is None else full&choices
        return full
    def realize(self,root,p,e):
        queue=defaultdict(list);seen=set()
        @cache
        def height(t):return 0 if t>=0 else 1+max(map(height,self.edges[t]))
        def gather(t,p,e):
            if t>=0 or (t,p,e) in seen:return
            seen.add((t,p,e));queue[height(t)].append((t,p,e))
            for b,sub in enumerate(self.edges[t]):gather(sub,b,p)
        gather(root,p,e)
        self.shared=0;self.max_group=0
        for layer in sorted(queue):
            waiting=[];self.populate();self.extend_actions()
            for k in queue[layer]:
                t,p,e=k;left,right=self.edges[t]
                ok=self.arm_candidates(left,p,e,0,self.arms)&self.arm_candidates(right,p,e,1,self.arms)
                if ok:
                    self.known[k]=ok;self.primary[k]=(ok&-ok).bit_length()-1
                else:
                    a=self.arm_candidates(left,p,e,0,self.alternatives)
                    b=self.arm_candidates(right,p,e,1,self.alternatives)
                    assert a and b,(k,left,right)
                    waiting.append((a.bit_count()*b.bit_count(),a,b,k))
            groups=[]
            for _,a,b,k in sorted(waiting):
                possible=[(len(ms), (a&x).bit_count()*(b&y).bit_count(),i) for i,(x,y,ms) in enumerate(groups) if a&x and b&y]
                if possible:
                    i=max(possible)[-1];x,y,ms=groups[i];groups[i]=(x&a,y&b,ms+[k])
                else:groups.append((a,b,[k]))
            for a,b,ms in groups:
                self.shared+=len(ms)-1;self.max_group=max(len(ms),self.max_group)
                def choose(mask,read):
                    # Prefer a direct right move. Break any tie with the
                    # smallest already-emitted control.
                    return max((self.unpack(x) for x in self.each(mask)),key=lambda k:(k[1] and k[0]==read,-k[2]))
                q=self.literal(choose(a,0),choose(b,1))
                for k in ms:self.known[k]=1<<q;self.primary[k]=q
        return self.primary[root,p,e] if (root,p,e) in self.primary else self.primary[root,1,0]

