module
public import Champion.K214.Source.AXComplete
public import Champion.K214.Semantic.NumericShift
public import PA196.Source.Readers
public import M6.Source.Determinism

/-!
Actual K214 fetch and dispatch, followed by its complete AX command. The fresh
counter and positive continuation conventions are retained exactly. All source
rows 25 through 49 are rebound to K214, including the changed Shift/MP targets.
Only the source-parametric reader proof is imported from the earlier verifier.
-/

@[expose] public section

namespace K214.Source
open M6.Source

def fetchPrefixExpected : Array Instruction := #[
  .dec 8 (some 27) (some 26), .jump (some 34),
  .dec 0 (some 31) (some 28), .inc 8 (some 29), .inc 6 (some 30),
  .jump (some 27), .inc 0 (some 32), .dec 6 (some 34) (some 33), .jump (some 31)
]

theorem fetch_prefix_fragment :
    (List.range 9).map (fun j => resolveAt Program.sites (25+j)) = fetchPrefixExpected.toList.map some := by
  simp only [Program.resolve_tree]
  decide +kernel

theorem fetch_prefix_at (j : Fin 9) :
    resolveAt Program.sites (25+j.val) = some fetchPrefixExpected[j.val] := by
  have h := congrArg (fun xs => xs[j.val]?) fetch_prefix_fragment
  have hj : j.val < fetchPrefixExpected.size := j.isLt
  simpa only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
    Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.some.injEq] using h
end K214.Source

namespace K214.Source.FetchPrefix
open M6.Source
structure Store where
  n : Nat
  l : Nat
  x : Nat
  frame : Registers

def registers (s : Store) : Registers := fun r =>
  if r = 0 then s.n else if r = 8 then s.l else if r = 6 then s.x else s.frame r

def configAt (k : Nat) (s : Store) : Configuration := ⟨.at (25+k),registers s⟩
private theorem write_n (s : Store) (v : Nat) :
    write (registers s) 0 v = registers { s with n := v } := by
  funext r
  by_cases h0 : r = 0 <;> by_cases h8 : r = 8 <;> by_cases h6 : r = 6 <;>
    simp_all [write, registers]
private theorem write_l (s : Store) (v : Nat) :
    write (registers s) 8 v = registers { s with l := v } := by
  funext r
  by_cases h0 : r = 0 <;> by_cases h8 : r = 8 <;> by_cases h6 : r = 6 <;>
    simp_all [write, registers]
private theorem write_x (s : Store) (v : Nat) :
    write (registers s) 6 v = registers { s with x := v } := by
  funext r
  by_cases h0 : r = 0 <;> by_cases h8 : r = 8 <;> by_cases h6 : r = 6 <;>
    simp_all [write, registers]
private theorem step_0 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 0 ⟨n,l,x,f⟩) = if l = 0 then configAt 2 ⟨n,l,x,f⟩ else configAt 1 ⟨n,l-1,x,f⟩ := by
  change step Program.sites ⟨.at 25,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 25 = some fetchPrefixExpected[0] :=
    fetch_prefix_at ⟨0,by decide⟩
  rw [step_of_resolved hb]
  by_cases hz : l = 0
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_1 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 1 ⟨n,l,x,f⟩) = configAt 9 ⟨n,l,x,f⟩ := by
  change step Program.sites ⟨.at 26,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 26 = some fetchPrefixExpected[1] :=
    fetch_prefix_at ⟨1,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_2 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 2 ⟨n,l,x,f⟩) = if n = 0 then configAt 6 ⟨n,l,x,f⟩ else configAt 3 ⟨n-1,l,x,f⟩ := by
  change step Program.sites ⟨.at 27,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 27 = some fetchPrefixExpected[2] :=
    fetch_prefix_at ⟨2,by decide⟩
  rw [step_of_resolved hb]
  by_cases hz : n = 0
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_3 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 3 ⟨n,l,x,f⟩) = configAt 4 ⟨n,l+1,x,f⟩ := by
  change step Program.sites ⟨.at 28,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 28 = some fetchPrefixExpected[3] :=
    fetch_prefix_at ⟨3,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_4 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 4 ⟨n,l,x,f⟩) = configAt 5 ⟨n,l,x+1,f⟩ := by
  change step Program.sites ⟨.at 29,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 29 = some fetchPrefixExpected[4] :=
    fetch_prefix_at ⟨4,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_5 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 5 ⟨n,l,x,f⟩) = configAt 2 ⟨n,l,x,f⟩ := by
  change step Program.sites ⟨.at 30,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 30 = some fetchPrefixExpected[5] :=
    fetch_prefix_at ⟨5,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_6 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 6 ⟨n,l,x,f⟩) = configAt 7 ⟨n+1,l,x,f⟩ := by
  change step Program.sites ⟨.at 31,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 31 = some fetchPrefixExpected[6] :=
    fetch_prefix_at ⟨6,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_7 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 7 ⟨n,l,x,f⟩) = if x = 0 then configAt 9 ⟨n,l,x,f⟩ else configAt 8 ⟨n,l,x-1,f⟩ := by
  change step Program.sites ⟨.at 32,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 32 = some fetchPrefixExpected[7] :=
    fetch_prefix_at ⟨7,by decide⟩
  rw [step_of_resolved hb]
  by_cases hz : x = 0
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]
private theorem step_8 (n l x : Nat) (f : Registers) :
    step Program.sites (configAt 8 ⟨n,l,x,f⟩) = configAt 6 ⟨n,l,x,f⟩ := by
  change step Program.sites ⟨.at 33,registers ⟨n,l,x,f⟩⟩ = _
  have hb : resolveAt Program.sites 33 = some fetchPrefixExpected[8] :=
    fetch_prefix_at ⟨8,by decide⟩
  rw [step_of_resolved hb]
  all_goals simp_all [fetchPrefixExpected, execute, destination, configAt, write_n, write_l, write_x, registers]

theorem drain_n (n l x : Nat) (f : Registers) :
    Steps Program.sites (4*n+1) (configAt 2 ⟨n,l,x,f⟩)
      (configAt 6 ⟨0,l+n,x+n,f⟩) := by
  induction n generalizing l x with
  | zero =>
    apply Steps.cons
    rw [step_2]
    simp only [↓reduceIte, Nat.add_zero]
    exact Steps.refl _
  | succ n ih =>
    have he : 4*(n+1)+1 = (4*n+1)+1+1+1+1 := by omega
    rw [he]
    apply Steps.cons
    rw [step_2]
    simp only [Nat.add_eq_zero_iff, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    apply Steps.cons
    rw [step_3]
    apply Steps.cons
    rw [step_4]
    apply Steps.cons
    rw [step_5]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (l+1) (x+1)

theorem restore_x (x n l : Nat) (f : Registers) :
    Steps Program.sites (3*x+2) (configAt 6 ⟨n,l,x,f⟩)
      (configAt 9 ⟨n+x+1,l,0,f⟩) := by
  induction x generalizing n with
  | zero =>
    apply Steps.cons
    rw [step_6]
    apply Steps.cons
    rw [step_7]
    simp only [↓reduceIte, Nat.add_zero]
    exact Steps.refl _
  | succ x ih =>
    have he : 3*(x+1)+2 = (3*x+2)+1+1+1 := by omega
    rw [he]
    apply Steps.cons
    rw [step_6]
    apply Steps.cons
    rw [step_7]
    simp only [Nat.add_eq_zero_iff, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    apply Steps.cons
    rw [step_8]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

theorem positive (n l : Nat) (f : Registers) :
    Steps Program.sites 2 (configAt 0 ⟨n,l+1,0,f⟩) (configAt 9 ⟨n,l,0,f⟩) := by
  apply Steps.cons
  rw [step_0]
  simp only [Nat.add_eq_zero_iff, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
  apply Steps.cons
  rw [step_1]
  exact Steps.refl _

theorem fresh (n : Nat) (f : Registers) :
    Steps Program.sites (7*n+4) (configAt 0 ⟨n,0,0,f⟩) (configAt 9 ⟨n+1,n,0,f⟩) := by
  have hd := drain_n n 0 0 f
  simp only [Nat.zero_add] at hd
  have h := hd.append (restore_x n 0 n f)
  simp only [Nat.zero_add] at h
  have he : 7*n+4 = ((4*n+1)+(3*n+2))+1 := by omega
  rw [he]
  apply Steps.cons
  rw [step_0]
  simp only [↓reduceIte]
  exact h


end K214.Source.FetchPrefix

namespace K214.Source.FetchUnpair
open M6.Source

def registers (l a x y : Nat) (frame : Registers) : Registers := fun r =>
  if r = 8 then l else if r = 3 then a else if r = 6 then x else if r = 7 then y else frame r

private def relocation : UnpairRelocation :=
  ⟨M6.Source.FetchUnpair.rename, M6.Source.FetchUnpair.rename_involution, 34, 48⟩

private theorem bound : PA196.Source.Readers.Bound Program.sites relocation := by
  unfold PA196.Source.Readers.Bound
  simp only [Program.resolve_tree]
  decide +kernel

private theorem register_bridge (l a x y : Nat) (f : Registers) :
    relocation.regs (Unpair.registers ⟨l,a,x,y,relocation.regs f⟩) =
      registers l a x y f := by
  funext ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Exact selector decoding in the K214 source, from physical port 34 to 48. -/
theorem fetch_decode (n : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ m ≤ Unpair.loopCost n (0,0) +
      (3*(Cantor.decode n).2+1) + (3*(Cantor.decode n).1+1) ∧
      Steps Program.sites m ⟨.at 34,registers n 0 0 0 f⟩
        ⟨.at 48,registers (Cantor.decode n).2 (Cantor.decode n).1 0 0 f⟩ := by
  obtain ⟨m,hm,hbound,hs⟩ := PA196.Source.Readers.unpair_add relocation bound n 0 (relocation.regs f)
  refine ⟨m,hm,hbound,?_⟩
  change Steps Program.sites m
    ⟨.at 34,relocation.regs (Unpair.registers ⟨n,0,0,0,relocation.regs f⟩)⟩
    ⟨.at 48,relocation.regs
      (Unpair.registers ⟨(Cantor.decode n).2,0+(Cantor.decode n).1,0,0,relocation.regs f⟩)⟩ at hs
  simpa only [register_bridge,Nat.zero_add] using hs


end K214.Source.FetchUnpair

namespace K214.Source.Fetch
open M6.Source

def registers (n l a : Nat) (f : Registers) : Registers :=
  FetchUnpair.registers l a 0 0 (write f 0 n)

def start (n l : Nat) (f : Registers) : Configuration := ⟨.at 25,registers n l 0 f⟩
def selected (n seed : Nat) (f : Registers) : Configuration :=
  ⟨.at 48,registers n (Cantor.decode seed).2 (Cantor.decode seed).1 f⟩

def decodeCost (seed : Nat) : Nat :=
  Unpair.loopCost seed (0,0) + (3*(Cantor.decode seed).2+1) + (3*(Cantor.decode seed).1+1)

private theorem bridge (n l : Nat) (f : Registers) :
    FetchPrefix.registers ⟨n,l,0,FetchUnpair.registers 0 0 0 0 f⟩ = registers n l 0 f := by
  funext r
  by_cases h0 : r = 0 <;> by_cases h8 : r = 8 <;> by_cases h3 : r = 3 <;>
    by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [FetchPrefix.registers,FetchUnpair.registers,registers,write]

/-- Positive continuation L consumes L-1, without advancing the fresh counter. -/
theorem positive (n l : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ m ≤ 2 + decodeCost l ∧
      Steps Program.sites m (start n (l+1) f) (selected n l f) := by
  have hp := FetchPrefix.positive n l (FetchUnpair.registers 0 0 0 0 f)
  simp only [FetchPrefix.configAt, bridge] at hp
  rcases FetchUnpair.fetch_decode l (write f 0 n) with ⟨m,hm,hbound,hd⟩
  refine ⟨2+m,by omega,by exact Nat.add_le_add_left hbound 2,?_⟩
  exact hp.append hd

/-- A fresh fetch consumes N and increments N, proving the exact exceptional
zero-pointer convention rather than subtracting one from the fresh candidate. -/
theorem fresh (n : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ m ≤ 7*n+4 + decodeCost n ∧
      Steps Program.sites m (start n 0 f) (selected (n+1) n f) := by
  have hp := FetchPrefix.fresh n (FetchUnpair.registers 0 0 0 0 f)
  simp only [FetchPrefix.configAt, bridge] at hp
  rcases FetchUnpair.fetch_decode n (write f 0 (n+1)) with ⟨m,hm,hbound,hd⟩
  refine ⟨7*n+4+m,by omega,by exact Nat.add_le_add_left hbound (7*n+4),?_⟩
  exact hp.append hd

/-- All clean source fetch invocations terminate at the literal selector port. -/
theorem total (n l : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ Steps Program.sites m (start n l f)
      (selected (if l = 0 then n+1 else n) (if l = 0 then n else l-1) f) := by
  cases l with
  | zero =>
    rcases fresh n f with ⟨m,hm,_,hs⟩
    exact ⟨m,hm,hs⟩
  | succ l =>
    rcases positive n l f with ⟨m,hm,_,hs⟩
    exact ⟨m,hm,hs⟩


end K214.Source.Fetch

namespace K214.Source.Dispatch
open M6.Source

theorem resolve_48 : resolveAt Program.sites 48 = some (.dec 3 (some 4351) (some 49)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem resolve_49 : resolveAt Program.sites 49 = some (.dec 3 (some 4244) (some 50)) := by
  rw [Program.resolve_tree]
  decide +kernel

private theorem write_same (r : Registers) (k : Fin 9) : write r k (r k) = r := by
  funext j
  simp only [write]
  split <;> simp_all

private theorem write_twice (r : Registers) (k : Fin 9) (a b : Nat) :
    write (write r k a) k b = write r k b := by
  funext j
  by_cases h : j = k <;> simp [write,h]

theorem zero (r : Registers) (ha : r 3 = 0) :
    Steps Program.sites 1 ⟨.at 48,r⟩ ⟨.at 4351,r⟩ := by
  apply Steps.cons
  rw [step_of_resolved resolve_48]
  simp only [execute, ha, ↓reduceIte, destination]
  exact Steps.refl _

theorem one (r : Registers) (ha : r 3 = 1) :
    Steps Program.sites 2 ⟨.at 48,r⟩ ⟨.at 4244,write r 3 0⟩ := by
  apply Steps.cons
  rw [step_of_resolved resolve_48]
  simp only [execute, ha, Nat.reduceEqDiff, ↓reduceIte, destination, Nat.reduceSub]
  apply Steps.cons
  rw [step_of_resolved resolve_49]
  simp only [execute, write, ↓reduceIte, destination]
  exact Steps.refl _

theorem many (a : Nat) (r : Registers) (ha : r 3 = a+2) :
    Steps Program.sites 2 ⟨.at 48,r⟩ ⟨.at 50,write r 3 a⟩ := by
  apply Steps.cons
  rw [step_of_resolved resolve_48]
  have hn : a+2 ≠ 0 := by omega
  simp only [execute, ha, hn, ↓reduceIte, destination]
  apply Steps.cons
  rw [step_of_resolved resolve_49]
  have hread : write r 3 (a+2-1) 3 = a+1 := by simp [write]
  have hn' : a+1 ≠ 0 := by omega
  simp only [execute, hread, hn', ↓reduceIte, destination, Nat.add_sub_cancel, write_twice]
  exact Steps.refl _

def target (a : Nat) : Nat := if a = 0 then 4351 else if a = 1 then 4244 else 50
def cost (a : Nat) : Nat := if a = 0 then 1 else 2

/-- Exact three-way dispatch: S, MP, or AX with selector minus two. -/
theorem total (a : Nat) (r : Registers) (ha : r 3 = a) :
    Steps Program.sites (cost a) ⟨.at 48,r⟩ ⟨.at (target a),write r 3 (a-2)⟩ := by
  cases a with
  | zero =>
    have hw : write r 3 0 = r := by rw [← ha]; exact write_same r 3
    simpa only [cost,target,↓reduceIte,Nat.zero_sub,hw] using zero r ha
  | succ a =>
    cases a with
    | zero => exact one r ha
    | succ a =>
      have ht : target (a+2) = 50 := by simp [target]
      have hc : cost (a+2) = 2 := by simp [cost]
      change Steps Program.sites (cost (a+2)) ⟨.at 48,r⟩ ⟨.at (target (a+2)),write r 3 (a+2-2)⟩
      simpa only [ht,hc,Nat.add_sub_cancel] using many a r ha


end K214.Source.Dispatch

namespace K214.Source.FetchDispatch
open M6.Source

def seed (n l : Nat) : Nat := if l = 0 then n else l-1
def nextN (n l : Nat) : Nat := if l = 0 then n+1 else n

def commandEntry (n l : Nat) (f : Registers) : Configuration :=
  let p := Cantor.decode (seed n l)
  ⟨.at (Dispatch.target p.1),Fetch.registers (nextN n l) p.2 (p.1-2) f⟩

private theorem write_a (n l a b : Nat) (f : Registers) :
    write (Fetch.registers n l a f) 3 b = Fetch.registers n l b f := by
  funext r
  by_cases h8 : r = 8 <;> by_cases h3 : r = 3 <;> by_cases h6 : r = 6 <;>
    by_cases h7 : r = 7 <;>
    simp_all [write, Fetch.registers, FetchUnpair.registers]

/-- Every clean invocation reaches precisely the S, MP or AX entry selected by
its decoded field. Both fresh and positive continuation conventions are exact. -/
theorem total (n l : Nat) (f : Registers) :
    ∃ m, 0 < m ∧ Steps Program.sites m (Fetch.start n l f) (commandEntry n l f) := by
  rcases Fetch.total n l f with ⟨m,hm,hfetch⟩
  have hd := Dispatch.total (Cantor.decode (seed n l)).1
    (Fetch.registers (nextN n l) (Cantor.decode (seed n l)).2 (Cantor.decode (seed n l)).1 f)
    (by simp [Fetch.registers,FetchUnpair.registers])
  simp only [write_a] at hd
  refine ⟨m+Dispatch.cost (Cantor.decode (seed n l)).1,by omega,?_⟩
  exact hfetch.append hd


end K214.Source.FetchDispatch

namespace K214.Source
open M6.Source

def commandRegisters (n l a : Nat) (s : PA196.Commands.Store) : Registers :=
  fun r => [n,s.t,s.w,a,s.d,s.h,0,0,l].getD r.val 0

def commandConfig (pc n l a : Nat) (s : PA196.Commands.Store) : Configuration :=
  ⟨.at pc,commandRegisters n l a s⟩

theorem command_fetch_registers (n l a : Nat) (s : PA196.Commands.Store) :
    Fetch.registers n l a (commandRegisters 0 0 0 s) = commandRegisters n l a s := by
  funext ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem command_ax_registers (n l a t d h bottom : Nat) (stack : List Nat) :
    AXMacro.registers ⟨t,a,d,h,l,stack⟩ bottom (commandRegisters n 0 0 ⟨0,0,0,0⟩) =
      commandRegisters n l a ⟨t,AXCode.stackCode stack bottom,d,h⟩ := by
  funext ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The exact physical command entry selected by the current source pointer. -/
def parsedEntry (n l : Nat) (s : PA196.Commands.Store) : Configuration :=
  let p := Cantor.decode (FetchDispatch.seed n l)
  commandConfig (Dispatch.target p.1) (FetchDispatch.nextN n l) p.2 (p.1 - 2) s

/-- Every clean command boundary reaches its actual selected entry. -/
theorem fetch_command_steps (n l : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s) (parsedEntry n l s) := by
  obtain ⟨m, hm, hs⟩ := FetchDispatch.total n l (commandRegisters 0 0 0 s)
  exact ⟨m, hm, by
    simpa only [Fetch.start, FetchDispatch.commandEntry, command_fetch_registers,
      parsedEntry, commandConfig] using hs⟩

/-- Actual AX entry and return implement the accepted K214 arithmetic output. -/
theorem ax_body_command_steps (n tail a x y : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 50 n (Cantor.pair y (Cantor.pair x tail)) a s)
      (commandConfig 25 n tail 0 (K214.Numeric.nativeAxOutput a x y s)) := by
  rcases s with ⟨t, w, d, h⟩
  obtain ⟨m, hm, hs⟩ := ax_return_steps t a d h y x tail w []
    (commandRegisters n 0 0 ⟨0, 0, 0, 0⟩)
  refine ⟨m, hm, ?_⟩
  simpa only [AXMacro.configAt, command_ax_registers, AXCode.stackCode,
    List.foldr_nil, K214.Numeric.nativeAxOutput, commandConfig] using hs

/-- Fetch, selector, both operands, all emissions/collisions, and return for AX. -/
theorem ax_command_steps (n l a x y tail : Nat) (s : PA196.Commands.Store)
    (hseed : FetchDispatch.seed n l = Cantor.pair (a + 2) (Cantor.pair y (Cantor.pair x tail))) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (commandConfig 25 (FetchDispatch.nextN n l) tail 0 (K214.Numeric.nativeAxOutput a x y s)) := by
  obtain ⟨nf, hf, pf⟩ := fetch_command_steps n l s
  have ht : Dispatch.target (a + 2) = 50 := by simp [Dispatch.target]
  have pf' : Steps Program.sites nf (commandConfig 25 n l 0 s)
      (commandConfig 50 (FetchDispatch.nextN n l) (Cantor.pair y (Cantor.pair x tail)) a s) := by
    simpa only [parsedEntry, hseed, Cantor.decode_pair, ht, Nat.add_sub_cancel] using pf
  obtain ⟨nb, hb, pb⟩ := ax_body_command_steps (FetchDispatch.nextN n l) tail a x y s
  exact ⟨nf + nb, by omega, pf'.append pb⟩

end K214.Source
