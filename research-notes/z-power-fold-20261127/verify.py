"""Independently read the released tables and check their saved native projections."""
import hashlib,json,sys
from nativecut import emit
from oracle import verify as check_formula
from zschema import HERE,DONOR,fold,term,assemble,symbolic,build,replay,blank,live_arms
from replay_winner import read_table,startup,squares

def verify(mode):
    prefix=HERE/'results'
    meta=json.loads((prefix/(mode+'.json')).read_bytes())
    proof=json.loads((prefix/(mode+'-map.json')).read_bytes())
    t=term(mode);word=assemble(t);symbolic(word,t)
    assert len(word)==meta['program_operations']
    assert meta['mode']==mode
    if mode == 'unchanged-Z':
        published = json.loads((DONOR/'direct/best/power-program.json').read_bytes())
        assert published['ast'] == json.loads(json.dumps(t)) and published['word'] == word
        logical = {'matches_archived_Z352_formula_and_word': True}
    else:
        logical = check_formula(mode)
    saved_program = prefix/(mode+'-program.json')
    if saved_program.exists():
        assert json.loads(saved_program.read_bytes()) == {'ast': json.loads(json.dumps(t)), 'word': word}
    raw,expected=emit(word,meta['layout'],mode)
    n,visited=replay(raw,expected)
    steps=blank(raw)
    assert (len(expected),n,steps)==(meta['source_sites'],meta['checked_windows'],meta['startup_steps'])
    rows={tuple(v) for v in proof['rows']}
    assert rows==live_arms(raw,visited,steps) and len(rows)==meta['covered_rows']
    proj={int(k):v for k,v in proof['projection'].items()}
    data=(prefix/(mode+'.tm')).read_bytes();size=meta['states']
    assert hashlib.sha256(data).hexdigest()==meta['sha256']
    assert proj[0]==0 and proj[192]==size and set(proj.values())==set(range(size+1))
    assert [q for q,f in proj.items() if f==size]==[192]
    table=read_table(data,size)
    regenerated, regenerated_map = fold(raw,rows,meta['fold_seed'])
    assert regenerated == data and regenerated_map == proj
    squares(raw,table,proj,rows)
    q,h,tape=startup(raw,steps)
    assert (q,h,len(tape))==(157,-121,186)
    assert startup(table,steps)==(proj[q],h,tape)
    corrupt=dict(table);w,m,s=table[0,0];corrupt[0,0]=(1-w,m,s)
    try:squares(raw,corrupt,proj,rows)
    except AssertionError:pass
    else:raise AssertionError("corrupted blank transition accepted")
    native = {v for k,v in proj.items() if k < 192}
    return dict(**meta,**logical,classes_containing_donor_ids=len(native),
                splice_only_classes=size-len(native),zero_bit_corruption_rejected=True)

def labels():
    from check_labels import foundation_pair
    # Map the five permitted ordinary variable names into the compact palette.
    def perm(n):
        return {3:17,17:5,5:3,4:10,10:4}.get(n,n)
    assert sorted(perm(n) for n in range(18))==list(range(18))
    assert [perm(1+foundation_pair(0,j)) for j in range(5)]==[1,2,3,4,5]
    assert [perm(1+foundation_pair(1,j)) for j in range(3)]==[17,10,6]
    return dict(available=list(range(1,6)),reserved=[17,10,6],fixes_above=17)

if __name__=='__main__':
    modes=sys.argv[1:] or json.loads((HERE/'release.json').read_bytes())['machines']
    print(json.dumps({'labels':labels(),'machines':[verify(m) for m in modes]},indent=2))
