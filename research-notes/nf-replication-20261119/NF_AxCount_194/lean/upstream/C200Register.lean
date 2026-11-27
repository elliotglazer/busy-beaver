module
public import C200Control
public import NumericalAXBatches
public import SourceRoundtrip
public import C201Logic
public import C201Model
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace C200.Register
open NF192 NF192.Numerical NF192.Emitter NF192.Emitter.Registers NF192.SourceFields
open NF192.ProofSearch (Command pack pop_pack candidate candidate_prefix candidate_ne_nil)
section AXBatches
theorem payload_afterAX (s : C200.State) (xs : List Nat) (h : 2 ≤ xs.length) :
    pushRows (s.top, pack s.stack) xs =
      ((afterAX s xs).top, pair (afterAX s xs).cache (pack (afterAX s xs).stack)) := by
  rw [pushRows_lists]
  have len : 2 ≤ xs.reverse.length := by simpa only [List.length_reverse] using h
  cases he : xs.reverse with
  | nil => simp [he] at len
  | cons a rest =>
      cases rest with
      | nil => simp [he] at len
      | cons b tail => simp [afterAX, he, asPayload, pack]

variable (embedded : Embedded actual C200.batchCode 40 3325 [] [])
include embedded

theorem one_ax_then_guard (n c u v y d tail : Nat) (ts : Nat × Nat) :
    Moves (atFrame 40 (frameWith n ts c u v (encodeBatch (y,d) tail)))
      (atFrame 39 (frameWith n (pushRows ts (C200.rowList (u+d) (v+y) c u)) c 0 0 tail)) := by
  have first := ax_program_of_embedding embedded n ts.1 ts.2 c u v y d tail
  change Moves (atFrame 40 (frameWith n ts c u v (encodeBatch (y,d) tail)))
    (atFrame 3325 (save (frameWith n ts c 0 0 tail) (C200.rowList (u+d) (v+y) c u))) at first
  rw [save_frameWith] at first
  exact first.trans (jump_at _ _ _ row3325_cmd)

theorem remaining_ax_batches (rest : List (Nat×Nat)) (n tail : Nat) (ts : Nat×Nat) :
    Moves (atFrame 39 (frameWith n ts rest.length 0 0 (encodeBatches rest tail)))
      (atFrame 3326 (frameWith n (pushRows ts (tailRows rest)) 0 0 0 tail)) := by
  induction rest generalizing ts with
  | nil => exact mode_entry n ts.1 ts.2 0 0 tail
  | cons w rest ih =>
      obtain ⟨y,d⟩ := w
      have h₁ := ax_entry n ts.1 ts.2 rest.length 0 0 (encodeBatches ((y,d)::rest) tail)
      have h₂ := one_ax_then_guard embedded n rest.length 0 0 y d (encodeBatches rest tail) ts
      simp only [Nat.zero_add] at h₂
      have h₃ := ih (pushRows ts (C200.rowList d y rest.length 0))
      simpa only [tailRows, pushRows_append, frameWith, List.length_cons] using (h₁.trans (h₂.trans h₃))

/-- The exact endpoint already isolates the top, cached formula and stack
required by the subsequent automatic NIP. -/
theorem ax_batches_of_embedding (n u y d : Nat) (rest : List (Nat×Nat)) (tail : Nat) (s : C200.State) :
    Moves (atFrame 40 ⟨n,s.top,pack s.stack,rest.length,s.param+u,s.cache,
      encodeBatch (y,d) (encodeBatches rest tail)⟩)
      (atFrame 3326 ⟨n,(afterAX s (rows u y d rest s)).top,
        pair (afterAX s (rows u y d rest s)).cache (pack (afterAX s (rows u y d rest s)).stack),
        0,0,0,tail⟩) := by
  let ts := (s.top, pack s.stack)
  have first := one_ax_then_guard embedded n rest.length (s.param+u) s.cache y d (encodeBatches rest tail) ts
  have other := remaining_ax_batches embedded rest n tail
    (pushRows ts (C200.rowList (s.param+u+d) (s.cache+y) rest.length (s.param+u)))
  have h := first.trans other
  rw [← pushRows_append] at h
  change Moves _ (atFrame 3326 (frameWith n (pushRows ts (rows u y d rest s)) 0 0 0 tail)) at h
  have ht : 2 ≤ (rows u y d rest s).length := by rw [rows_length]; omega
  rw [show ts = (s.top, pack s.stack) from rfl, payload_afterAX s _ ht] at h
  exact h

end AXBatches
def boundary (s : StreamState) : Source.Config :=
  frame 0 (s.next-1) s.proof.top (pack s.proof.stack) 0 s.proof.param s.proof.cache 0 0 s.cursor

def embed : Option StreamState → Source.Config
  | none => Source.Config.halted
  | some s => boundary s

def Valid : Option StreamState → Prop
  | none => True
  | some s => 0 < s.next

theorem valid_step {s : StreamState} (hs : 0 < s.next) : Valid (streamStep s) := by
  simp only [streamStep]
  generalize one _ s.proof = out
  cases out with
  | none => trivial
  | some t =>
    change 0 < (if s.cursor = 0 then s.next + 1 else s.next)
    split <;> omega

theorem halted_absorbing (ticks : Nat) : Raw.advance ticks Source.Config.halted = Source.Config.halted := by
  induction ticks with
  | zero => rfl
  | succ k ih => exact ih

/-- Every source command has positive duration on both checked outcomes. -/
def StepSimulation : Prop :=
  ∀ s : StreamState, 0 < s.next → Visits (boundary s) (embed (streamStep s))

theorem realize_run (oneCmd : StepSimulation) (k : Nat) (s : StreamState) (hs : 0 < s.next) :
    ∃ ticks, k ≤ ticks ∧ Raw.advance ticks (boundary s) = embed (streamRun k s) := by
  induction k generalizing s with
  | zero => exact ⟨0,Nat.le_refl 0,rfl⟩
  | succ k ih =>
    obtain ⟨ticks,pos,hr⟩ := oneCmd s hs
    cases he : streamStep s with
    | none =>
      rw [he] at hr
      refine ⟨ticks+k, by omega, ?_⟩
      rw [Raw.advance_add, hr]
      exact halted_absorbing k
        |>.trans (by simp only [streamRun, he, Option.bind_none]; rfl)
    | some t =>
      have ht : 0 < t.next := by
        have := valid_step hs
        simpa only [he, Valid] using this
      obtain ⟨tail, htail, hres⟩ := ih t ht
      refine ⟨ticks+tail, by omega, ?_⟩
      rw [Raw.advance_add, hr, he]
      simpa only [streamRun, he, Option.bind_some, embed] using hres

/-- The converse covers a halt at an arbitrary instruction tick. Reaching at
least that many literal ticks forces the abstract command execution to have
observed the absorbing halt too. -/
theorem source_halts_iff_stream (oneCmd : StepSimulation) (s : StreamState) (hs : 0 < s.next) :
    (∃ ticks, Raw.advance ticks (boundary s) = Source.Config.halted) ↔
    (∃ k, streamRun k s = none) := by
  constructor
  · rintro ⟨ticks,halt⟩
    obtain ⟨dt,hle,hr⟩ := realize_run oneCmd ticks s hs
    have large : Raw.advance dt (boundary s) = Source.Config.halted := by
      rw [show dt = ticks+(dt-ticks) by omega, Raw.advance_add, halt, halted_absorbing]
    rw [large] at hr
    refine ⟨ticks,?_⟩
    cases he : streamRun ticks s with
    | none => rfl
    | some out =>
      rw [he] at hr
      cases hr
  · rintro ⟨k,hk⟩
    obtain ⟨ticks,_,hr⟩ := realize_run oneCmd k s hs
    exact ⟨ticks,by simpa only [hk,embed] using hr⟩

theorem source_halts_iff_goal (oneCmd : StepSimulation) (n : Nat) (s : State) (hs : s.Sound) :
    (∃ ticks, Raw.advance ticks (boundary ⟨n+1,0,s⟩) = Source.Config.halted) ↔
    C200.Deriv Numerical.goal :=
  (source_halts_iff_stream oneCmd ⟨n+1,0,s⟩ (Nat.zero_lt_succ n)).trans
    (stream_halting_iff_goal (n+1) s hs)
def registers (n cursor : Nat) (s : State) : Frame :=
  ⟨n,s.top,pack s.stack,0,s.param,s.cache,cursor⟩

def after (n cursor : Nat) : Option State → Source.Config
  | none => Source.Config.halted
  | some s => atFrame 0 (registers n cursor s)

theorem selected_mp (n d tail : Nat) (s : State) :
    Moves (atFrame 3374 ⟨n,s.top,pack s.stack,0,s.param+d,s.cache,tail⟩)
      (after n tail (one (.mp d) s)) := by
  exact mp_correct n s.top (pack s.stack) 0 (s.param+d) s.cache tail

theorem selected_mode (n d tail : Nat) (s : State) :
    Moves (atFrame 3326 ⟨n,s.top,pack s.stack,0,s.param+d,s.cache,tail⟩)
      (after n tail (one (.mode d) s)) := by
  have hm := mode_correct n s.top (pack s.stack) 0 (s.param+d) s.cache tail
  rw [pop_pack] at hm
  by_cases hit : s.cache = goal
  · simpa only [hit, one, observes, beq_self_eq_true, ite_true, after, ite_eq_left, atFrame, frame, Frame.regs, Visits] using hm
  · have nohit : (s.cache == goal) = false := beq_eq_false_iff_ne.mpr hit
    cases hn : s.param+d with
    | zero => simpa only [one, observes, nohit, Bool.false_eq_true, ite_false, after, C200.step, hn,
        ite_eq_right hit, registers, atFrame, frame, Frame.regs] using hm
    | succ k => simpa only [one, observes, nohit, Bool.false_eq_true, ite_false, after, C200.step, hn,
        ite_eq_right hit, registers, atFrame, frame, Frame.regs] using hm

/-- All the AX batches, their loop branches, and the automatic final NIP. -/
def AxSimulation : Prop := ∀ (n u b d tail : Nat) (rest : List (Nat × Nat)) (s : State),
  Moves (atFrame 40 ⟨n,s.top,pack s.stack,rest.length,s.param+u,s.cache,
              encodeBatch (b,d) (encodeBatches rest tail)⟩)
    (after n tail (one (.ax u b d rest) s))

theorem command_encoded (ax : AxSimulation) (n : Nat) (c : Command)
    (tail : Nat) (s : State) :
    Moves (atFrame 10 (registers n (assemble c tail) s)) (after n tail (one c s)) := by
  cases c with
  | mp d =>
    have rd := outer_read_fields n s.top (pack s.stack) 0 s.param s.cache 0 d tail
    exact (rd.trans (dispatch_mp _ _ _ _ _ _)).trans (selected_mp n d tail s)
  | mode d =>
    have rd := outer_read_fields n s.top (pack s.stack) 0 s.param s.cache 1 d tail
    exact ((rd.trans (dispatch_positive _ _ _ 0 _ _ _)).trans (mode_entry _ _ _ _ _ _)).trans
      (selected_mode n d tail s)
  | ax u b d rest =>
    have rd := outer_read_fields n s.top (pack s.stack) 0 s.param s.cache (rest.length+2) u
      (encodeBatch (b,d) (encodeBatches rest tail))
    rw [Nat.zero_add] at rd
    exact ((rd.trans (dispatch_positive _ _ _ (rest.length+1) _ _ _)).trans
      (ax_entry _ _ _ rest.length _ _ _)).trans (ax n u b d tail rest s)

theorem command_arbitrary (ax : AxSimulation) (n raw : Nat) (s : State) :
    Moves (atFrame 10 (registers n raw s)) (after n (parse raw).2 (one (parse raw).1 s)) := by
  have h := command_encoded ax n (parse raw).1 (parse raw).2 s
  rwa [assemble_parse] at h

theorem after_embed (n cursor : Nat) (res : Option State) :
    after n cursor res = embed (res.map (fun s => (⟨n+1,cursor,s⟩ : StreamState))) := by
  cases res <;> rfl

theorem step_simulation (ax : AxSimulation) : StepSimulation := by
  rintro ⟨next,cursor,s⟩ hn
  cases next with
  | zero => contradiction
  | succ n =>
    cases cursor with
    | zero =>
      have ref := outer_fresh n s.top (pack s.stack) 0 s.param s.cache
      have act := command_arbitrary ax (n+1) (n+1) s
      rw [after_embed] at act
      exact ref.trans act
    | succ k =>
      have ref := outer_continued n s.top (pack s.stack) 0 s.param s.cache k
      have act := command_arbitrary ax n k s
      rw [after_embed] at act
      exact ref.trans act
theorem selected_ax : AxSimulation := by
  intro n u b d tail rest s
  let out := afterAX s (rows u b d rest s)
  have h₁ := ax_batches_of_embedding batch_embedded n u b d rest tail s
  have h₂ := mode_correct n out.top (pair out.cache (pack out.stack)) 0 0 0 tail
  simp only [Cantor.unpair_pair, show (0 : Nat) ≠ goal by decide, ite_false] at h₂
  exact h₁.trans h₂

theorem literal_step : StepSimulation := step_simulation selected_ax

theorem command_boundary_halts_iff (n : Nat) (s : State) (hs : s.Sound) :
    (∃ ticks, Raw.advance ticks (boundary ⟨n+1,0,s⟩) = Source.Config.halted) ↔ Deriv goal :=
  source_halts_iff_goal literal_step n s hs

/-- Starting in a continued candidate also suffices. Either it already observes
the goal, or its finite tail reaches the next ordinary refill. -/
theorem stream_halts_any_cursor (next cursor : Nat) (s : State) (hs : s.Sound) :
    (∃ k, streamRun k ⟨next,cursor,s⟩ = none) ↔ Deriv goal := by
  constructor
  · rintro ⟨k,hk⟩
    have h := stream_run_sound k ⟨next,cursor,s⟩ hs
    simpa only [hk,StreamSound] using h
  · intro d
    cases cursor with
    | zero => exact (stream_halting_iff_goal next s hs).2 d
    | succ p =>
      let k := (candidate p).length
      have hc := stream_candidate p next s
      cases he : checkedRun (candidate p) s with
      | none =>
        exact ⟨k, by simpa only [he, Option.map_none] using hc⟩
      | some t =>
        have ht : streamRun k ⟨next,p+1,s⟩ = some ⟨next,0,t⟩ := by
          simpa only [he,Option.map_some] using hc
        have sound : t.Sound := by
          have h := stream_run_sound k ⟨next,p+1,s⟩ hs
          simpa only [ht,StreamSound] using h
        obtain ⟨ticks,done⟩ := (stream_halting_iff_goal next t sound).2 d
        exact ⟨k+ticks,by rw [stream_run_add, ht]; exact done⟩

/-- Every physically representable sound command boundary, regardless of its
register-zero counter, context stack, cache, parameter or residual cursor. -/
theorem literal_source_iff_goal (n cursor : Nat) (s : State) (hs : s.Sound) :
    (∃ ticks, Raw.advance ticks (atFrame 0 (registers n cursor s)) = Source.Config.halted) ↔
    Deriv goal :=
  (source_halts_iff_stream literal_step ⟨n+1,cursor,s⟩ (Nat.zero_lt_succ n)).trans
    (stream_halts_any_cursor (n+1) cursor s hs)

def emptyState : State := ⟨0,[],0,0⟩

theorem empty_sound : emptyState.Sound := ⟨deriv_zero, by simp [emptyState], deriv_zero⟩

theorem literal_zero_iff_goal :
    (∃ ticks, Raw.advance ticks (atFrame 0 (registers 0 0 emptyState)) = Source.Config.halted) ↔
    Deriv goal := literal_source_iff_goal 0 0 emptyState empty_sound

theorem register_countermodel (n cursor : Nat) (s : C200.State) (hs : s.Sound) :
  (¬ ∃ ticks, Raw.advance ticks (atFrame 0 (registers n cursor s)) = Source.Config.halted) ↔
    ∃ r, C201.RowsHold r ∧ ¬ r NF192.Numerical.s NF192.Numerical.q :=
  (not_congr (literal_source_iff_goal n cursor s hs)).trans ((not_congr (C200.deriv_iff_reference _)).trans C201.not_deriv_iff_ground_model)

theorem source_iff_counting_chart (n cursor : Nat) (s : C200.State) (hs : s.Sound) :
    (¬ ∃ ticks, Raw.advance ticks (atFrame 0 (registers n cursor s)) = Source.Config.halted) ↔
      ∃ M : Type, Nonempty (NF201.GroundChart.Chart M) :=
  (register_countermodel n cursor s hs).trans C201.ground_model_iff_chart

end C200.Register
#print axioms C200.Register.source_iff_counting_chart
#print axioms C200.Register.literal_source_iff_goal
#print axioms C200.Register.register_countermodel
