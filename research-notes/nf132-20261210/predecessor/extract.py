"""Offline reconstitution of seven proof modules using an independently supplied source zip."""
from pathlib import Path
from hashlib import sha256
import re,zipfile,sys

ARCHIVE="84bd445c12bd6aedb532304fb0359b4497d0a96f38c4b6a7fccdceb2bb83f994"
def generate(archive, out):
    assert sha256(archive.read_bytes()).hexdigest()==ARCHIVE, "wrong NF_177_Verification.zip"
    with zipfile.ZipFile(archive) as z:
        def source(name, *spans):
            src=z.read('logic/src/'+name+'.lean').decode().splitlines()
            return '\n'.join(line for a,b in spans for line in src[a-1:b])+'\n'
        def emit(name, header, src, footer='end Model\nend NFUCut\n'):
            src=src.replace('tauto','grind').replace('by_contra fun','Classical.byContradiction fun')
            src=re.sub(r'(?m)^( +)by_contra (\w+)',r'\1apply Classical.byContradiction\n\1intro \2',src)
            (out / (name+'.lean')).write_text(header+'\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\nset_option linter.unusedSectionVars false\n'+src+footer)
        emit('CoreCut','import Compat',source('ConNF/NF/NFUCut',(30,1139)), 'end NFUCut\n')
        emit('CoreArith','import CoreCut',source('ConNF/NF/NFUArith',(40,249),(339,367)))
        emit('CoreInf','import CoreArith',source('NFSpecker',(9,1173)))
        path=out / 'CoreInf.lean'
        source0=path.read_text()
        marker='  refine ⟨g, fun s hs => ?_, fun s s\' t t\' hs hs\' hp hp\' => ?_⟩'
        assert source0.count(marker)==2
        path.write_text(source0.replace(marker, '''    constructor
    · rintro ⟨u,w,_,_,e,rfl,rfl,r⟩
      exact ⟨u,w,e,r⟩
    · rintro ⟨u,w,e,r⟩
      exact ⟨u,w,_,_,e,rfl,rfl,r⟩
'''+marker,1))
        # The grammar, stratification checker, semantics, and model interface of
        # NFUCut remain byte-identical to this exact archive slice.
        assert source('ConNF/NF/NFUCut',(30,81)) in (out/'CoreCut.lean').read_text()

        def get(f):
            return z.read('logic/src/'+f+'.lean').decode()
        def emit(dest, dep, body):
            s = f'''import {dep}
-- Adapted from logic/src/{dest[4:]}.lean of the lane's nf177.zip by adapt.py.
set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Forward.Fn
variable {{M : Type}} [A : Ops M] [Nonempty M]
local infixl:70 " ⬝ " => App
''' + body
            s = s.replace('end FFL.FirstOrder.FNF','end Forward.Fn')
            (out/(dest+'.lean')).write_text(s)
        s=get('FnSets')
        s=s[s.index('/-- The `i`-th entry'):s.index('/-- The true relation.')] + s[s.index('/-- A finite conjunction.'):]
        s=s.replace('rw [List.getD_eq_getElem _ _ hi] at this','simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at this')
        emit('PortFnSets','BT',s)
        s=get('FnInfinity')
        s=s[s.index('/-- Keep the first variable'):]
        s=s.replace('tt_ne_ff hM','A.ne').replace('fn_ext hM','A.ext')
        s=re.sub(r'(?m)^( +)by_contra (\w+\'?)',r'\1apply Classical.byContradiction\n\1intro \2',s)
        s=s.replace('  choose Y _ hY using hY', '''  let Y := fun i => Classical.choose (hY i)
  have hY := fun i => (Classical.choose_spec (hY i)).2''')
        s=s.replace('fin_cases i <;> rfl','obtain ⟨i,h⟩ := i; match i, h with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | n+5, h => omega')
        s=s.replace('fin_cases j <;> rfl','obtain ⟨i,h⟩ := j; match i, h with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | n+5, h => omega')
        emit('PortFnInfinity','PortFnSets',s)
        path=out/'PortFnInfinity.lean'
        s=path.read_text().replace('by simpa using hb, he','by rw [(show ∀ i : Fin 5, i + 1 - 1 = i by decide) i]; exact hb, he').replace('      rw [← this]\n      simp\n','      rw [← this]\n      exact ((show ∀ j : Fin 5, j - 1 + 1 = j by decide) j).symm\n')
        path.write_text(s)
        # The actual de Bruijn schema used by NFUCut.Model.dom_isNF.
        s=get('ConNF/NF/Hailperin').splitlines()
        raw='\n'.join(s[601:626]+s[880:884])
        assert raw.startswith('inductive Fm') and 'structure IsNF' in raw
        (out/'Interface.lean').write_text('import Compat\nnamespace ConNF.NF\n'+raw+'\nend ConNF.NF\n')
        assert '\n'.join(get('ConNF/NF/NFUCut').splitlines()[29:81]) in (out/'CoreCut.lean').read_text()
        b=get('NFUInterpretsNFEq')
        for phrase in ['variable {V : Type} [Nonempty V] (M : Model V) [hinf : Fact M.Infinity]',
                       'def Dom : Type := {x : V // Sat M.mem M.isSet nfDom (fun _ => x)}',
                       'def dmem (x y : M.Dom) : Prop := Sat M.mem M.isSet nfEps (Function.update (fun _ => x.1) 103 y.1)',
                       'theorem dom_isNF : ConNF.NF.IsNF M.Dom M.dmem := by']:
            assert phrase in b
        def read(p):return z.read('logic/src/'+p+'.lean').decode()
        p=read('C188RelabelBasis')
        q=read('VariableSyntax')
        d=read('VariableDetector')
        a='''import Init
-- The syntax, beta and binary pairing proofs are excerpted from the lane's
-- pinned nf177.zip C188RelabelBasis, VariableSyntax and VariableDetector.
''' + p[p.index('namespace NF188'):p.index('private theorem val_id')]+'\nend Syntax\nend NF188.Relabel\n'
        a+=q[q.index('open NF188'):q.index('end VariableMarker')]
        a+=d[d.index('def up '):d.index('def refBody')]
        a+='end VariableMarker\n#print axioms VariableMarker.pair_inj\n'
        (out/'Syntax.lean').write_text(a)
    for name,final,dep,dep2 in [('PortFnInfinity','PortInf145','PortFnSets','PortSets145'),('PortFnSets','PortSets145','BT','BT145')]:
        file=out/(name+'.lean')
        text=file.read_text()
        prefix='import '+dep+'\n'
        assert text.startswith(prefix)
        (out/(final+'.lean')).write_text('import '+dep2+'\n'+text[len(prefix):])
        file.unlink()
