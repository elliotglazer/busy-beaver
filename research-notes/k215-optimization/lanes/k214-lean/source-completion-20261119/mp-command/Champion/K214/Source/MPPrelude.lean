module
public import Champion.K214.Source.MPStore
/-! Arithmetic proof adapted from PA196.Source.MPPrelude; every literal
source binding is reproved against the K214 program. -/
@[expose] public section
namespace K214.Source.MP
open M6.Source

/-- Actual MP push/copy/constructor prefix, keeping the decoded offset D.
The stack is restored after extracting the just-pushed antecedent. -/
theorem pre_guard (t w d h l : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (config 4258 t w d h l f)
      (config 4311 (AXCode.wim t d) w d h l f) := by
  obtain ⟨np,hp,sp⟩ := MPPush.push t w (registers 0 0 d h l f)
  have a : Steps Program.sites np (config 4258 t w d h l f)
      (config 4277 0 (Cantor.pair t w) d h l f) := by
    simpa only [push_registers,config] using sp
  have b : Steps Program.sites (7*d+2) (config 4277 0 (Cantor.pair t w) d h l f)
      (config 4284 d (Cantor.pair t w) d h l f) := by
    simpa only [CopyToT.config,copy_registers,Nat.zero_add,config]
      using MPCopy.first_copy d 0 (registers 0 (Cantor.pair t w) 0 h l f)
  obtain ⟨nc,hc,sc⟩ := MPCons.cons d (Cantor.pair t w) (registers 0 0 d h l f)
  have c : Steps Program.sites nc (config 4284 d (Cantor.pair t w) d h l f)
      (config 4311 (AXCode.wim t d) w d h l f) := by
    simpa only [push_registers,Cantor.decode_pair,config] using sc
  exact ⟨np+(7*d+2)+nc,by omega,(a.append b).append c⟩

/-- Field decode through the actual equality decision. The only remaining
successful branch is the zero-push and D restoration after ordinal4324. -/
theorem to_guard_result (t w d h l : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (config 4244 t w d h l f)
      (config (if AXCode.wim t (d+(Cantor.decode l).1) = h then 4324 else 4350)
        0 w (d+(Cantor.decode l).1) 0 (Cantor.decode l).2 f) := by
  obtain ⟨nf,hf,hfu,sf⟩ := MPField.read l d (registers t w 0 h 0 f)
  have a : Steps Program.sites nf (config 4244 t w d h l f)
      (config 4258 t w (d+(Cantor.decode l).1) h (Cantor.decode l).2 f) := by
    simpa only [field_registers,config] using sf
  obtain ⟨np,hp,sp⟩ := pre_guard t w (d+(Cantor.decode l).1) h (Cantor.decode l).2 f
  obtain ⟨ng,hg,sg⟩ := MPGuard.guard (AXCode.wim t (d+(Cantor.decode l).1)) h
    (registers 0 w (d+(Cantor.decode l).1) 0 (Cantor.decode l).2 f)
  have c : Steps Program.sites ng
      (config 4311 (AXCode.wim t (d+(Cantor.decode l).1)) w
        (d+(Cantor.decode l).1) h (Cantor.decode l).2 f)
      (config (if AXCode.wim t (d+(Cantor.decode l).1) = h then 4324 else 4350)
        0 w (d+(Cantor.decode l).1) 0 (Cantor.decode l).2 f) := by
    simpa only [MPGuard.config,guard_registers,config] using sg
  exact ⟨nf+np+ng,by omega,(a.append sp).append c⟩
end K214.Source.MP

