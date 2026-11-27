module
public import C198ColdBatches
public import C198FrozenMP
public import C198SearchCore
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace C198.Register
open NF192 NF192.Numerical NF192.Emitter NF192.Emitter.Registers
open NF192.ProofSearch (pack)
theorem frozenDecZero (pc yes no : Nat) (r : Register) (rs : Registers)
    (op : frozen pc = .dec r yes no) (hz : rs r = 0) :
    Reaches frozen ⟨pc,rs⟩ (some ⟨yes,rs⟩) := by
  apply Reaches.one
  simp [NF192.Emitter.step, op, hz]

theorem frozen_mp_to_refill (ts : Nat × Nat) :
    Reaches frozen (coldFrame 3322 0 ts)
      (some ⟨2, mk9 0 0 ts.2 0 0 0 0 0 0⟩) := by
  have h := Frozen.mp_reaches 0 ts.1 ts.2 0 0 0 0
  simp only [ite_self] at h
  exact h.trans (frozenDecZero 0 2 1 8 _ (by decide) rfl)

def startProof : C198.State := ⟨0,[],0,0⟩

def startupRows : List Nat := rows 0 0 0 [(0,0),(0,0)] startProof

def startupProof : C198.State := afterAX startProof startupRows

theorem startupPayload_matches : startupPayload.2 = pack startupProof.stack := by
  let xs := startupRows
  have hh : startupPayload = pushRows (startProof.top, pack startProof.stack) xs := by
    simp only [startupPayload, coldPayload, xs, startupRows, rows, tailRows, startProof,
      List.length_cons, List.length_nil, Nat.zero_add, List.append_nil, pack, pushRows_append]
  rw [hh, pushRows_lists]
  change pack ((xs.reverse ++ startProof.top :: startProof.stack).tail) =
    pack (xs.reverse.tail ++ startProof.top :: startProof.stack)
  have ne : xs.reverse ≠ [] := by
    intro h
    have zero : xs.length = 0 := by simpa using congrArg List.length h
    simp [xs, startupRows, rows, tailRows, C198.rowList, C200.rowList, startProof] at zero
  cases e : xs.reverse with
  | nil => exact False.elim (ne e)
  | cons a l => rfl

theorem startupProof_sound : startupProof.Sound := by
  refine ⟨deriv_zero, ?_, deriv_zero⟩
  intro x hx
  change x ∈ startupRows.reverse.tail ++ startProof.top :: startProof.stack at hx
  rcases List.mem_append.mp hx with h | h
  · have h' := List.mem_of_mem_tail h
    exact rows_sound _ _ _ _ _ _ (List.mem_reverse.mp h')
  · have hz : x = 0 := by simpa [startProof] using h
    exact hz ▸ deriv_zero

theorem frozen_prefix :
    Reaches frozen (coldFrame 40 2 (0,0))
      (some ⟨2,mk9 0 startupProof.top (pack startupProof.stack) 0 0 startupProof.cache 0 0 0⟩) := by
  have h := frozen_three_batches.trans (frozen_mp_to_refill startupPayload)
  rw [startupPayload_matches] at h
  exact h

theorem first_increment (top stack cache : Nat) :
    bootstrapStep (true,atFrame 2 ⟨0,top,stack,0,0,cache,0⟩) =
      (false,atFrame 3 ⟨0,top,stack,0,0,cache,0⟩) := by
  have inst : Raw.program 2 = Source.Command.inc 0 3 := by decide
  have finst : actual 2 = .inc 0 3 := by decide
  have same : Source.setReg (liftRegisters (mk9 0 top stack 0 0 cache 0 0 0)) 0 0 =
      liftRegisters (mk9 0 top stack 0 0 cache 0 0 0) :=
    (liftRegisters_set _ (0 : Register) 0).trans (congrArg liftRegisters (mk9_set_0 _ _ _ _ _ _ _ _ _ _))
  simp only [bootstrapStep, atFrame, Frame.regs, Source.Config.active, finst, inst, usesCounter,
    Bool.true_eq, if_true, same] <;> rfl

theorem warm_skip (top stack cache : Nat) :
    bootstrapAdvance 3 (true,atFrame 2 ⟨0,top,stack,0,0,cache,0⟩) =
      (false,atFrame 10 ⟨0,top,stack,0,0,cache,0⟩) := by
  let f : Frame := ⟨0,top,stack,0,0,cache,0⟩
  have three : Raw.program 3 = Source.Command.dec 0 7 4 false := by decide
  have seven : Raw.program 7 = Source.Command.dec 6 10 8 false := by decide
  have c₃ : Raw.step (atFrame 3 f) = atFrame 7 f := by
    simp only [atFrame, Raw.step, three]
    rfl
  have c₇ : Raw.step (atFrame 7 f) = atFrame 10 f := by
    simp only [atFrame, Raw.step, seven]
    rfl
  have h := first_increment top stack cache
  change bootstrapStep (bootstrapStep (bootstrapStep (true,atFrame 2 f))) = _
  rw [show bootstrapStep (true,atFrame 2 f) = (false,atFrame 3 f) from h]
  change (false, Raw.step (Raw.step (atFrame 3 f))) = _
  rw [c₃,c₇]

/-- From the first AX, with logical R0=-1, to a natural-register state at
ordinal 10 with logical R0=0. -/
theorem signed_startup :
    ∃ n, 0 < n ∧ bootstrapAdvance n (true,atFrame 40 ⟨0,0,0,2,0,0,0⟩) =
      (false,atFrame 10 ⟨0,startupProof.top,pack startupProof.stack,0,0,startupProof.cache,0⟩) := by
  obtain ⟨n, hn, h⟩ := frozen_prefix
  have left := frozen_run n h
  change bootstrapAdvance n (true,atFrame 40 ⟨0,0,0,2,0,0,0⟩) =
    (true,atFrame 2 ⟨0,startupProof.top,pack startupProof.stack,0,0,startupProof.cache,0⟩) at left
  exact ⟨n+3, by omega, by rw [bootstrapAdvance_add,left,warm_skip]⟩

#print axioms signed_startup
end C198.Register
