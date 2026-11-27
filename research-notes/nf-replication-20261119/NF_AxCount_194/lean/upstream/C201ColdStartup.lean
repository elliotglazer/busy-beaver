module
public import C201ColdBatches
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace C201.Register
open NF192 NF192.Numerical NF192.Emitter NF192.Emitter.Registers
open NF192.ProofSearch (pack)
theorem frozenDecZero (pc yes no : Nat) (r : Register) (rs : Registers)
    (op : frozen pc = .dec r yes no) (hz : rs r = 0) :
    Reaches frozen ⟨pc,rs⟩ (some ⟨yes,rs⟩) := by
  apply Reaches.one
  simp [NF192.Emitter.step, op, hz]

def popCache : Code := .seq NF192.Emitter.Literal.seq160 NF192.Emitter.Literal.seq207

theorem frozen_pop_embedded : Embedded frozen popCache 3359 3373 [] [] :=
  frozen_placement (embedded_of_matches _ _ _ (by decide)) (by decide)

theorem popCache_eval (top stack : Nat) :
    Eval popCache (mk9 0 top stack 0 0 0 0 0 0) .normal
      (mk9 0 top (Cantor.unpair stack).2 0 0 (Cantor.unpair stack).1 0 0 0) := by
  apply Eval.seq_normal (seq160_normal 0 top stack 0 0 0 0)
  simpa only [Nat.zero_add] using seq207_eval 0 top (Cantor.unpair stack).2 0 0 0 (Cantor.unpair stack).1 0 0

theorem frozen_nip_to_refill (ts : Nat×Nat) :
    Reaches frozen (coldFrame 3326 0 ts)
      (some ⟨2,mk9 0 ts.1 (Cantor.unpair ts.2).2 0 0 (Cantor.unpair ts.2).1 0 0 0⟩) := by
  apply (frozenDecZero 3326 3353 3327 4 _ (by decide) rfl).trans
  apply (frozenDecZero 3353 3357 3354 5 _ (by decide) rfl).trans
  apply (frozenDecZero 3357 3359 3358 5 _ (by decide) rfl).trans
  apply ((popCache_eval ts.1 ts.2).compiled frozen 3359 3373 [] [] frozen_pop_embedded).trans
  apply (frozenJump 3373 0 _ (by decide)).trans
  exact frozenDecZero 0 2 1 8 _ (by decide) rfl

def startProof : C201.State := ⟨0,[],0,0⟩

def startupProof : C201.State :=
  afterAX startProof (rows 0 0 0 [(0,0),(0,0)] startProof)

theorem startupPayload_matches : startupPayload =
    (startupProof.top, pair startupProof.cache (pack startupProof.stack)) := by
  let xs := rows 0 0 0 [(0,0),(0,0)] startProof
  calc
    startupPayload = pushRows (startProof.top,pack startProof.stack) xs := by
      simp only [startupPayload, coldPayload, xs, rows, tailRows, startProof, List.length_cons,
        List.length_nil, Nat.zero_add, List.append_nil, pack, pushRows_append]
    _ = _ := payload_afterAX startProof xs (by dsimp only [xs]; rw [rows_length]; omega)

theorem startupProof_sound : startupProof.Sound := by
  apply step_sound (.ax 0 0 0 [(0,0),(0,0)]) startProof
  exact ⟨deriv_zero, by simp [startProof], deriv_zero⟩

theorem frozen_prefix :
    Reaches frozen (coldFrame 40 2 (0,0))
      (some ⟨2,mk9 0 startupProof.top (pack startupProof.stack) 0 0 startupProof.cache 0 0 0⟩) := by
  have h := frozen_three_batches.trans (frozen_nip_to_refill startupPayload)
  rw [startupPayload_matches, Cantor.unpair_pair] at h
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
end C201.Register
