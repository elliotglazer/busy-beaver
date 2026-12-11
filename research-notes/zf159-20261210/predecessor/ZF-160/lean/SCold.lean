import SClock
import CZF

namespace ChimeCmd.Spruce
open Cmd
variable (F : Schemes)

/-- Candidate clock is charged once per positive command. A reload includes
one uncharged SHIFT. This is the da branch, with no stop before a mandatory pop. -/
def read (n : Nat) : Nat → Mem → Cmd × Nat
  | 0, _ => (sh,n)
  | k+1,m => decode k m

inductive Stops : Nat → Nat → Mem → Prop where
 | here (n l m) : Trip false (read n l m).1 m → Stops n l m
 | later (n l m) :
    Stops (if l=0 then n else n+1) (read n l m).2 (go F (read n l m).1 m) → Stops n l m

theorem soundRun {n l : Nat} {m : Mem} (h : Stops F n l m) (good : Good F m) :
    Proof F 1 := by
  induction h with
  | here _ _ _ h => exact (sound F good _ false).2 h
  | later _ _ _ _ ih => exact ih (sound F good _ false).1

open ChimeCmd.Spruce.Clock

theorem test (c : Cmd) (m : Mem) : Trip false c m ∨ ¬ Trip false c m := by
  cases c with
  | sh =>
    change m.t+m.h=1 ∨ m.t+m.h≠1
    exact Decidable.em _
  | ax a b c d => exact .inr id
  | mp x => exact .inr (fun h => Bool.noConfusion h.1)

theorem exhaust (l n : Nat) (m : Mem) :
    Stops F n l m ∨ ∃ z m', Done F false l m z ∧ (Stops F (n+z) 0 m' → Stops F n l m) := by
  induction l using Nat.strongRecOn generalizing m n with
  | ind l ih =>
    cases l with
    | zero => exact .inr ⟨0,m,.nil m,id⟩
    | succ k =>
      rcases test (decode k m).1 m with hit|miss
      · exact .inl (.here _ _ _ hit)
      rcases ih _ (Nat.lt_succ_of_le (dec_le k m)) (n+1) (go F (decode k m).1 m)
          with done|⟨v,f,hv,hf⟩
      · exact .inl (.later _ _ _ done)
      refine .inr ⟨1+v,f,.step k m v miss hv,fun hd => .later _ _ _ (hf ?_)⟩
      rwa [Nat.add_assoc]

theorem completeRun (n : Nat) (m : Mem) (hn : 0<n) (pf : Proof F 1) : Stops F n 0 m := by
  obtain ⟨p,hp,hb⟩ := barrier n pf false
  suffices h : ∀ l k, 0 < l → l ≤ p → p-l ≤ k → ∀ a, Stops F l 0 a from h n p hn hp (Nat.sub_le ..) m
  intro l k
  induction k generalizing l with
  | zero =>
    intro hl hu hk a
    rcases exhaust F l l (go F sh a) with hit|⟨z,f,hv,_⟩
    · exact .later _ _ _ hit
    · have hz := hb hu hv
      exfalso
      cases hv <;> omega
  | succ k ih =>
    intro hl hu hk a
    rcases exhaust F l l (go F sh a) with hit|⟨z,f,hv,hf⟩
    · exact .later _ _ _ hit
    · have hz := hb hu hv
      have pos : 0<z := by cases hv <;> omega
      exact .later _ _ _ (hf (ih (l+z) (by omega) hz (by omega) f))

private theorem link (n l : Nat) (m : Mem) (c : Cmd) (t k : Nat) (r : Mem)
    (rd : read n l m=(c,t)) (np : (if l=0 then n else n+1)=k)
    (no : ¬Trip false c m) (goes : go F c m=r) :
    Stops F n l m ↔ Stops F k t r := by
  subst k r
  constructor
  · intro h
    cases h with
    | here _ _ _ h => rw [rd] at h;exact (no h).elim
    | later _ _ _ h => rw [rd] at h;exact h
  · intro h
    exact .later _ _ _ (by rw [rd];exact h)

def cold : Mem := ⟨2,0,0,[3]⟩
theorem flush (hi : 1 < F.a16 0 0 0) (hk : 1 < F.a7 0 0 0 0) : Stops F 0 4 cold ↔ Stops F 6 0 ⟨0,0,1,[]⟩ := by
  let X := F.a16 0 0 0
  let K₀ := F.a7 0 0 0 0
  let Z := Q 0 0
  let m1 : Mem := ⟨0,X,0,[K₀,Z,2,3]⟩
  let m2 : Mem := ⟨X,K₀,0,[Z,2,3]⟩
  let m3 : Mem := ⟨K₀,Z,0,[2,3]⟩
  let m4 : Mem := ⟨Z,2,0,[3]⟩
  let m5 : Mem := ⟨0,3,0,[]⟩
  let m6 : Mem := ⟨3,0,0,[]⟩
  let m7 : Mem := ⟨0,0,0,[]⟩
  let m8 : Mem := ⟨0,0,0,[]⟩
  have i0 := link F 0 4 cold (ax 0 0 0 (some 0)) 0 1 m1 rfl rfl (fun h => h) rfl
  have i1 := link F 1 0 m1 sh 1 1 m2 rfl rfl (by change 0+F.a16 0 0 0 ≠ 1;omega) rfl
  have i2 := link F 1 1 m2 sh 0 2 m3 rfl rfl (by change F.a16 0 0 0 + F.a7 0 0 0 0 ≠ 1;omega) rfl
  have i3 := link F 2 0 m3 sh 2 2 m4 rfl rfl (by change F.a7 0 0 0 0 + Q 0 0 ≠ 1;omega) rfl
  have i4 := link F 2 2 m4 (mp 0) 0 3 m5 rfl rfl (fun h => Bool.noConfusion h.1)
    rfl
  have i5 := link F 3 0 m5 sh 3 3 m6 rfl rfl (by simp only [Trip];decide) rfl
  have i6 := link F 3 3 m6 sh 1 4 m7 rfl rfl (by simp only [Trip];decide) rfl
  have i7 := link F 4 1 m7 sh 0 5 m8 rfl rfl (by simp only [Trip];decide) rfl
  have i8 := link F 5 0 m8 sh 5 5 m8 rfl rfl (by simp only [Trip];decide) rfl
  have i9 := link F 5 5 m8 (mp 1) 0 6 ⟨0,0,1,[]⟩ rfl rfl (fun h => Bool.noConfusion h.1) rfl
  exact i0.trans (i1.trans (i2.trans (i3.trans (i4.trans
    (i5.trans (i6.trans (i7.trans (i8.trans i9))))))))

theorem generic_command (hi : 1 < F.a16 0 0 0) (hk : 1 < F.a7 0 0 0 0) : Stops F 0 4 cold ↔ Proof F 1 := by
  rw [flush F hi hk]
  exact ⟨fun h => soundRun _ h ⟨.zero,.zero,by simp⟩,completeRun _ _ _ (by decide)⟩

#print axioms flush
#print axioms generic_command
theorem spruce_command : Stops raw 0 4 cold ↔ Proof raw 1 :=
  generic_command _ (by decide) (by decide)
theorem fromZF (h : ConjectureMachines.ZFInconsistent) : Stops raw 0 4 cold :=
  spruce_command.mpr (Canon.ofZF h)
theorem chime : Stops raw 0 4 cold ↔ ChimeCmd.Stops raw 0 4 ChimeCmd.cold :=
  spruce_command.trans ChimeCmd.exact_command.symm
#print axioms spruce_command
#print axioms fromZF
#print axioms chime
end ChimeCmd.Spruce
