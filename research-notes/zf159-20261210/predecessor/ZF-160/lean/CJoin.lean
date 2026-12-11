import CTest
namespace Chime
variable {W : Type} {f : Frame W}
set_option maxHeartbeats 1800000

theorem changeOuter (l : Laws f) {a b x y c z : Nat} {w : W} {p : W → Prop}
    (sx : Safe l a b x) (sy : Safe l a b y)
    (ca : c ≠ a) (cb : c ≠ b) (cw : ev f (l.form c) w)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z)
    (mw : f.m a b w) (e : f.e c z w) (b0 : B f x c p w) (p0 : AltP f x y c z p w) :
    B f x z p w ∧ P f x y z p w := by
  have eq : ∀ is : List Nat, c ∉ is → z ∉ is → SafePath l a b is → ∀ v, path f is w v →
      (f.m x c v ↔ f.m x z v) :=
    fun _ ic iz sg _ r => congrPath l false xc xz ic iz r e cw ca cb mw sg
  constructor
  · intro u r p1
    obtain ⟨v,s,pv,mv⟩ := b0 u r p1
    refine ⟨v,s,pv,(eq [x,x] ?_ ?_ ?_ v ⟨u,r,v,s,rfl⟩).mp mv⟩
    · simp [Ne.symm xc]
    · simp [Ne.symm xz]
    · simp [SafePath,sx]
  · intro t rt mt
    have t0 := (eq [x] (by simp [Ne.symm xc]) (by simp [Ne.symm xz])
      (by simp [SafePath,sx]) t ⟨t,rt,rfl⟩).mpr mt
    obtain ⟨u,ru,pu,h⟩ := p0 t rt t0
    refine ⟨u,ru,pu,?_⟩
    intro v rv uv g rg pg
    obtain ⟨d,rd,pd,md⟩ := h v rv uv g rg pg
    refine ⟨d,rd,pd,(eq [x,y,y,x,x] ?_ ?_ ?_ d ⟨t,rt,u,ru,v,rv,g,rg,d,rd,rfl⟩).mp md⟩
    · simp [Ne.symm xc,Ne.symm yc]
    · simp [Ne.symm xz,Ne.symm yz]
    · simp [SafePath,sx,sy]

theorem takeHull (l : Laws f) {a b x y z c : Nat} {v : W} (p : Pure)
    (ok : p.ok) (sp : p.safe l a b) (sx : Safe l a b x) (sy : Safe l a b y) (sz : Safe l a b z)
    (xz : x ≠ z) (yz : y ≠ z) (fz : p.fresh z) (mv : f.m a b v)
    (ca : c ≠ a) (cb : c ≠ b) (cv : ev f (l.form c) v)
    (xc : x ≠ c) (yc : y ≠ c) (cz : c ≠ z)
    (cc : Maps l (p.slice x a) c)
    {u : W} (ru : f.r x v u) (bh : B f x c (Off l c) u) (ph : P f x y c (Off l c) u) :
    Hull f (ev f p.form) x y z v := by
  have nz := nfFresh fz
  have mark := safeMove l sx ru mv
  have b1 := improveB l p ok sp sx xc mark cc bh
  have p1 := improveP l p ok sp nz sx sy sz xc yc xz yz cz ca cb mark cc ph
  obtain ⟨t,s,e⟩ := copy l c z mv
  have mt := safeMove l sz s mv
  let body := (p.b x c).con (p.alt x y c z)
  have bo : body.ok := by
    simp [body,Pure.con,Pure.b,Pure.alt,Pure.u,Pure.pos,Pure.notF,Pure.ok,
      ok,xc,Ne.symm xz,Ne.symm yz]
  have bs : body.safe l a b := by
    simp [body,Pure.con,Pure.b,Pure.alt,Pure.u,Pure.pos,Pure.notF,Pure.safe,
      sp,sx,sy,sz]
  have bn : body.noFree z := by
    simp [body,Pure.con,Pure.b,Pure.alt,Pure.u,Pure.pos,Pure.notF,Pure.noFree,nz,xz,cz]
  have bu : ev f body.form u := (evCon l u _ _).mpr
    ⟨(evB l u _ _ _).mpr b1,(evAlt l u _ _ _ _ _).mpr p1⟩
  have bn' : body.noFree x := by
    simp [body,Pure.con,Pure.b,Pure.alt,Pure.notF,Pure.noFree]
  have bv := vac l body bo bn' bs sx (l.sym ru) mark bu
  have et := (evCon l t _ _).mp (vac l body bo bn bs sz s mv bv)
  have slok : (p.slice x a).ok := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.ok,ok,Ne.symm sx.2.1]
  have slsp : (p.slice x a).safe l a b := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.safe,sp,sx]
  have slnz : (p.slice x a).noFree z := by
    simp [Pure.slice,Pure.con,Pure.allInc,Pure.notF,Pure.noFree,nz,Ne.symm sz.2.1,xz]
  have ct := fActive l cc slok slsp slnz sz s mv cv
  exact ⟨t,s,changeOuter l sx sy ca cb ct xc yc xz yz mt e
    ((evB l t _ _ _).mp et.1) ((evAlt l t _ _ _ _ _).mp et.2)⟩

theorem restore (l : Laws f) {a b n x y z : Nat} {w : W} (names : Names l a b n) (p : Pure)
    (ok : p.ok) (sp : p.safe l a b) (sx : Safe l a b x) (sy : Safe l a b y) (sz : Safe l a b z)
    (xz : x ≠ z) (yz : y ≠ z) (fz : p.fresh z) (xn : x ≠ n) (mw : Mark f a b n w) :
    Hull f (ev f p.form) x y z w := by
  obtain ⟨u,ru,nu⟩ := hasGap l names p ok sp sx xn mw
  have mu := safeMove l sx ru mw.1
  obtain ⟨c,hc,ec⟩ := l.rich (.neg (p.slice x a).form) (x+y+a+b+z+p.lim)
  have cc : Maps l (p.slice x a) c := ec
  have xc : x ≠ c := by omega
  have yc : y ≠ c := by omega
  have cz : c ≠ z := by omega
  have ca : c ≠ a := by omega
  have cb : c ≠ b := by omega
  have fc := pfresh p (z:=c) (by omega)
  obtain ⟨v,r,t,rt,b0,p0,_⟩ := l.raw c x y (by omega) (by omega) u
  obtain ⟨cv,mv⟩ := active l ca cb r ((cc u).mpr nu) mu
  have h := takeHull l p ok sp sx sy sz xz yz fz mv ca cb cv xc yc cz cc rt b0 p0
  let req := p.hull x y z
  have ho : req.ok := by
    simp [req,Pure.hull,Pure.con,Pure.b,Pure.require,Pure.u,Pure.pos,Pure.notF,Pure.ok,
      ok,xz,Ne.symm xz,Ne.symm yz]
  have hs : req.safe l a b := by
    simp [req,Pure.hull,Pure.con,Pure.b,Pure.require,Pure.u,Pure.pos,Pure.notF,Pure.safe,
      sp,sx,sy,sz]
  have hc0 : req.noFree c := by
    simp [req,Pure.hull,Pure.con,Pure.b,Pure.require,Pure.u,Pure.pos,Pure.notF,Pure.noFree,
      nfFresh fc,xc,yc,Ne.symm cz]
  have hx : req.noFree x := by
    simp [req,Pure.hull,Pure.con,Pure.b,Pure.require,Pure.pos,Pure.notF,Pure.noFree]
  have hu := vacuity l a b req c ho hc0 hs ca cb (l.sym r) mv cv ((evHull l v _ _ _ _).mpr h)
  exact (evHull l w _ _ _ _).mp (vac l req ho hx hs sx (l.sym ru) mu hu)

#print axioms changeOuter
#print axioms takeHull
#print axioms restore
end Chime
