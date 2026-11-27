module
public import PA196.Source.Readers
public import Champion.K214.Source.Program

/-! The exact K214 MP offset reader, including the old D accumulator. -/

@[expose] public section
namespace K214.Source.MPField
open M6.Source

def rename (r : Fin 9) : Fin 9 :=
  if r = 2 then 8 else if r = 8 then 2 else if r = 4 then 5 else if r = 5 then 4 else r

def relocation : UnpairRelocation := ⟨rename, by decide, 4244, 4258⟩

theorem bound : PA196.Source.Readers.Bound Program.sites relocation := by
  unfold PA196.Source.Readers.Bound
  simp only [Program.resolve_tree]
  decide +kernel

def registers (l d : Nat) (f : Registers) : Registers := fun r =>
  if r = 8 then l else if r = 4 then d else if r = 6 ∨ r = 7 then 0 else f r

private theorem register_bridge (l d : Nat) (f : Registers) :
    relocation.regs (Unpair.registers ⟨l,d,0,0,relocation.regs f⟩) = registers l d f := by
  funext j
  simp only [UnpairRelocation.regs, Unpair.registers, registers,
    relocation.rename_eq_iff, relocation.involution]
  by_cases h6 : j = 6 <;> by_cases h7 : j = 7 <;>
    simp_all [relocation, rename]

/-- The complete 14-row reader preserves N,T,W,A,H and returns X=Y=0. -/
theorem read (l d : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ m ≤ Unpair.loopCost l (0,0) +
      (3*(Cantor.decode l).2+1) + (3*(Cantor.decode l).1+1) ∧
      Steps Program.sites m ⟨.at 4244,registers l d f⟩
        ⟨.at 4258,registers (Cantor.decode l).2 (d+(Cantor.decode l).1) f⟩ := by
  have h := PA196.Source.Readers.unpair_add relocation bound l d (relocation.regs f)
  simpa only [UnpairRelocation.embed, Unpair.configAt, Unpair.exitAt,
    UnpairRelocation.control, register_bridge,
    show relocation.base = 4244 from rfl, show relocation.exitPort = 4258 from rfl,
    Nat.sub_self, Nat.add_zero] using h

end K214.Source.MPField
