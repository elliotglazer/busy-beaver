"""Direct blank-start binary ROM and unary register machine. No native PA decoder."""
import gzip
import hashlib
import json
from pathlib import Path
from horn_source import e

HERE=Path(__file__).resolve().parent
H='HALT'
END,SEP,BOUND,UNIT=range(4)

class Compiler:
    def __init__(self,program):
        self.cfg=program
        self.width=(len(program)-1).bit_length()
        self.rows={}
        self.shared={}
        self.alias={}
        self.token={}
        self.anchor={}
        self.put('sink',((0,1,'sink'),(1,1,'sink')))

    def put(self,name,rows):
        assert name not in self.rows
        self.rows[name]=rows

    def intern(self,a,b):
        k=(a,b)
        if k not in self.shared:
            name=len(self.shared)
            self.shared[k]=name
            self.rows[name]=k
        return self.shared[k]

    def move(self,dest,direction):
        return self.intern((0,direction,dest),(1,direction,dest))

    def write(self,bit,direction,dest):
        tr=(bit,direction,dest)
        return self.intern(tr,tr)

    def rewind(self,count,dest):
        for _ in range(count):
            dest=self.move(dest,-1)
        return dest

    def source_actions(self):
        # Each action starts at B. Scans and copies run on aligned two-bit cells.
        def rule(q,s,w,d,nxt):
            self.token[q,s]=(w,d,nxt)
        for flag in (0,1):
            q=('back',flag)
            for s in range(4):
                rule(q,s,s,0,('rewind',flag)) if s==BOUND else rule(q,s,s,-1,q)
        for op in ('inc','dec'):
            for r in range(9):
                start=('action',op,r)
                rule(start,BOUND,BOUND,1,(op,r))
                if r:
                    rule((op,r),UNIT,UNIT,1,(op,r))
                    rule((op,r),SEP,SEP,1,(op,r-1))
        for s in (UNIT,SEP,END):
            rule(('inc',0),s,UNIT,1,('carry',s))
            for carry in (UNIT,SEP):
                rule(('carry',carry),s,carry,1,('carry',s))
        rule(('carry',END),END,END,-1,('back',1))
        for s in (SEP,END):
            rule(('dec',0),s,s,-1,('back',0))
        rule(('dec',0),UNIT,UNIT,1,'lookahead')
        for s in (UNIT,SEP,END):
            rule('lookahead',s,s,-1,('overwrite',s))
            for old in (UNIT,SEP,END):
                if s==END:
                    rule(('overwrite',s),old,s,-1,('back',1))
                else:
                    rule(('overwrite',s),old,s,1,'skip_copied')
            rule('skip_copied',s,s,1,'lookahead')

    def token_binary(self):
        for q in {key[0] for key in self.token}:
            branches=[]
            for first in range(2):
                second=[]
                for last in range(2):
                    action=self.token.get((q,2*first+last))
                    if action is None:
                        second.append((last,-1,'sink'))
                        continue
                    sym,d,dest=action
                    if d==-1:
                        dest=self.rewind(2,dest)
                    write_last=self.write(sym%2,1 if d==1 else -1,dest)
                    write_first=self.write(sym//2,1,write_last)
                    second.append((last,-1,write_first))
                branches.append((first,1,self.intern(*second)))
            self.put(q,tuple(branches))

    def trie(self,leaves):
        n=1<<self.width
        level=list(leaves)+['sink']*(n-len(leaves))
        while len(level)>1:
            level=[self.intern((0,1,level[i]),(1,1,level[i+1]))
                   for i in range(0,len(level),2)]
        return level[0]

    def writer(self,n):
        dest=self.move('action_root',1)
        # Read/write n least-significant bit first, from the rightmost cell.
        for bit in f'{n:0{self.width}b}':
            dest=self.write(int(bit),-1,dest)
        return self.move(dest,-1)

    def compile(self):
        self.source_actions()
        self.token_binary()
        ops=[]
        nexts=[[],[]]
        for effect,dest in self.cfg:
            key=effect[0]
            if key=='decrement':
                ops.append(('action','dec',effect[1]))
                z,p=dest
            elif key=='increment':
                ops.append(('action','inc',effect[1]))
                z=p=dest[0]
            elif key=='identity':
                ops.append(('rewind',1))
                z=p=dest[0]
            else:
                assert key=='halt' and not dest
                ops.append(H)
                z=p=0
            nexts[0].append(self.writer(z))
            nexts[1].append(self.writer(p))
        self.alias['action_root']=self.trie(ops)
        for flag in (0,1):
            self.alias['rewind',flag]=self.rewind(self.width,self.trie(nexts[flag]))
        # Origin is the leftmost PC cell. At ordinal 25 the old clean logical
        # file is (2,0,...,0), the physical-to-logical permutation maps 6 to 0.
        regs=[2]+[0]*8
        bits=self.initial_bits(25,regs)
        writer=self.rewind(len(bits),'action_root')
        for bit in reversed(bits):
            writer=self.write(bit,1,writer)
        self.anchor={'blank':writer,'dispatch':'action_root'}
        return self

    def initial_bits(self,pc,regs):
        tokens=[BOUND]
        for i,x in enumerate(regs):
            tokens.extend([UNIT]*x)
            if i<8:
                tokens.append(SEP)
        tokens.append(END)
        return [int(x) for x in f'{pc:0{self.width}b}'+''.join(f'{x:02b}' for x in tokens)]

    def resolve(self,q):
        while q in self.alias:
            q=self.alias[q]
        return q

    def dense(self):
        start=self.resolve(self.anchor['blank'])
        nodes=[start]
        index={start:0}
        output=[]
        for q in nodes:
            result=[]
            for w,d,dest in self.rows[q]:
                dest=self.resolve(dest)
                if dest!=H and dest not in index:
                    index[dest]=len(nodes)
                    nodes.append(dest)
                result.append((w,d,H if dest==H else index[dest]))
            output.append(result)
        return output,index

def main():
    sites=json.loads((HERE/'horn-program.sites.json').read_text())
    cfg=e.s.graph_intervals(sites)
    c=Compiler(cfg).compile()
    table,index=c.dense()
    n=len(table)
    raw=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {n if z==H else z}\n'
                for q,row in enumerate(table) for b,(w,d,z) in enumerate(row)).encode()
    compressed=gzip.compress(raw,compresslevel=9,mtime=0)
    (HERE/'horn-reference.tm.gz').write_bytes(compressed)
    receipt={'status':'LITERAL_REFERENCE_TABLE_PENDING_REVIEW','working_states':n,'rows':2*n,
             'start':0,'halt':n,'pc_width':c.width,'dispatch':index[c.resolve('action_root')],
             'source_sites':len(cfg),'raw_bytes':len(raw),'compressed_bytes':len(compressed),
             'sha256':hashlib.sha256(raw).hexdigest(),'gzip_sha256':hashlib.sha256(compressed).hexdigest()}
    (HERE/'horn-binary.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

if __name__=='__main__':
    main()
