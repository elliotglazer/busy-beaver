module
public import Champion.K214.Source.MPCommand
public import Champion.K214.Source.AXCommand

/-! The exact K214 MP body and fetch/selector composition on command stores. -/

@[expose] public section
namespace K214.Source
open M6.Source

/-- The literal MP store operation, defined on every raw command store. -/
def mpOutput (x : Nat) (s : PA196.Commands.Store) : PA196.Commands.Store :=
  ⟨if AXCode.wim s.t (s.d+x) = s.h then s.d+x else 0,
   if AXCode.wim s.t (s.d+x) = s.h then Cantor.pair 0 s.w else s.w,
   s.d+x, 0⟩

theorem command_mp_registers (n l a t w d h : Nat) :
    MP.registers t w d h l (commandRegisters n 0 a ⟨0,0,0,0⟩) =
      commandRegisters n l a ⟨t,w,d,h⟩ := by
  funext ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Every MP entry returns to fetch with the exact success or failure store. -/
theorem mp_body_command_steps (n tail x : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 4244 n (Cantor.pair x tail) 0 s)
      (commandConfig 25 n tail 0 (mpOutput x s)) := by
  rcases s with ⟨t,w,d,h⟩
  obtain ⟨m,hm,hs⟩ := MP.command_field t w d h x tail
    (commandRegisters n 0 0 ⟨0,0,0,0⟩)
  refine ⟨m,hm,?_⟩
  simpa only [MP.config, command_mp_registers, mpOutput, commandConfig] using hs

/-- Fetch, selector one, offset decoding and both MP branches are consumed. -/
theorem mp_command_steps (n l x tail : Nat) (s : PA196.Commands.Store)
    (hseed : FetchDispatch.seed n l = Cantor.pair 1 (Cantor.pair x tail)) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (commandConfig 25 (FetchDispatch.nextN n l) tail 0 (mpOutput x s)) := by
  obtain ⟨nf,hf,pf⟩ := fetch_command_steps n l s
  have ht : Dispatch.target 1 = 4244 := by simp [Dispatch.target]
  have pf' : Steps Program.sites nf (commandConfig 25 n l 0 s)
      (commandConfig 4244 (FetchDispatch.nextN n l) (Cantor.pair x tail) 0 s) := by
    simpa only [parsedEntry, hseed, Cantor.decode_pair, ht, Nat.reduceSub] using pf
  obtain ⟨nb,hb,pb⟩ := mp_body_command_steps (FetchDispatch.nextN n l) tail x s
  exact ⟨nf+nb,by omega,pf'.append pb⟩

/-- A fresh candidate consumes its own raw code and increments the counter. -/
theorem mp_fresh_command_steps (x tail : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 25 (Cantor.pair 1 (Cantor.pair x tail)) 0 0 s)
      (commandConfig 25 (Cantor.pair 1 (Cantor.pair x tail)+1) tail 0 (mpOutput x s)) := by
  simpa only [FetchDispatch.nextN, ↓reduceIte] using
    mp_command_steps (Cantor.pair 1 (Cantor.pair x tail)) 0 x tail s rfl

/-- A positive continuation consumes code+1 and preserves the counter. -/
theorem mp_positive_command_steps (n x tail : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 25 n (Cantor.pair 1 (Cantor.pair x tail)+1) 0 s)
      (commandConfig 25 n tail 0 (mpOutput x s)) := by
  have hs : FetchDispatch.seed n (Cantor.pair 1 (Cantor.pair x tail)+1) =
      Cantor.pair 1 (Cantor.pair x tail) := by simp [FetchDispatch.seed]
  simpa [FetchDispatch.nextN] using
    mp_command_steps n (Cantor.pair 1 (Cantor.pair x tail)+1) x tail s hs

end K214.Source
