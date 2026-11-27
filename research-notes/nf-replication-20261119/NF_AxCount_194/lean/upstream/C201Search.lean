module
public import C201Rows
public import SourceEnumeration

@[expose] public section
/-! The ten-row AX builds exactly its numerical closure under modus ponens.
The preserved MP, NIP, source parser, and cofinality arguments are adapted
from NF192 ProofCommands, ProofWords and SourceEnumeration. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
namespace C201
open NF192.Numerical NF192.Emitter
open NF192.ProofSearch (Command candidate candidate_prefix candidate_ne_nil)
open NF192.SourceFields

theorem rows_derivable (a b c u : Nat) (h : u ≤ a) (x : Nat) (hx : x ∈ rowList a b c u) : Deriv x := .row h hx



structure State where
  top : Nat
  stack : List Nat
  cache : Nat
  param : Nat

/-- After the first AX batch the four arithmetic auxiliaries are reset. -/
def tailRows : List (Nat × Nat) → List Nat
  | [] => []
  | (b, δ) :: rest => rowList δ b rest.length 0 ++ tailRows rest

def rows (u b δ : Nat) (rest : List (Nat × Nat)) (s : State) : List Nat :=
  rowList (s.param + u + δ) (s.cache + b) rest.length (s.param + u) ++ tailRows rest

/-- Consume the automatic final NIP after pushing the AX rows. -/
def afterAX (s : State) (chronological : List Nat) : State :=
  let zs := chronological.reverse
  ⟨zs.headD 0, zs.tail.tail ++ s.top :: s.stack, zs.tail.headD 0, 0⟩

/-- Step with goal observation suppressed; a successful checked step agrees
with this execution. A failed MP leaves the proposed consequent in R4. -/
def step (cmd : Command) (s : State) : State :=
  match cmd with
  | .mp d =>
    let b := s.param + d
    ⟨if s.cache = imp s.top b then b else 0, s.stack, 0, b⟩
  | .mode d =>
    match s.param + d with
    | 0 => ⟨s.top, s.stack.tail, s.stack.headD 0, 0⟩
    | w+1 => ⟨s.cache, s.stack, s.top, w⟩
  | .ax u b δ rest => afterAX s (rows u b δ rest s)

/-- SWAP (positive MODE) threads through NIP and checks the old cache too. -/
def observes (cmd : Command) (s : State) : Bool :=
  match cmd with
  | .mode _ => s.cache == goal
  | _ => false

def run : List Command → State → State
  | [], s => s
  | c :: cs, s => run cs (step c s)

def checkedRun : List Command → State → Option State
  | [], s => some s
  | c :: cs, s => if observes c s then none else checkedRun cs (step c s)

theorem run_append (u v : List Command) (s : State) :
    run (u ++ v) s = run v (run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (step c s)

theorem checkedRun_append (u v : List Command) (s : State) :
    checkedRun (u ++ v) s = (checkedRun u s).bind (checkedRun v) := by
  induction u generalizing s with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : observes c s = true <;> simp [checkedRun, h, ih]

theorem checkedRun_survives {cs : List Command} {s t : State}
    (h : checkedRun cs s = some t) : t = run cs s := by
  induction cs generalizing s with
  | nil => exact (Option.some.inj h).symm
  | cons c cs ih =>
    by_cases e : observes c s = true
    · simp [checkedRun, e] at h
    · exact ih (by simpa [checkedRun, e] using h)

def State.Sound (s : State) : Prop :=
  Deriv s.top ∧ (∀ x ∈ s.stack, Deriv x) ∧ Deriv s.cache

private theorem tailRows_sound (rest : List (Nat × Nat)) : ∀ x ∈ tailRows rest, Deriv x := by
  induction rest with
  | nil => simp [tailRows]
  | cons p rest ih =>
    rcases p with ⟨b,d⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact rows_derivable d b _ 0 (Nat.zero_le _) x h
    · exact ih x h

theorem rows_sound (u b d : Nat) (rest : List (Nat × Nat)) (s : State) :
    ∀ x ∈ rows u b d rest s, Deriv x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact rows_derivable _ _ _ _ (Nat.le_add_right _ _) x h
  · exact tailRows_sound rest x h

theorem rows_length (u b d : Nat) (rest : List (Nat × Nat)) (s : State) :
    (rows u b d rest s).length = 10 + (tailRows rest).length := by
  simp only [rows, List.length_append]
  rfl

private theorem head_sound {xs : List Nat} (h : ∀ x ∈ xs, Deriv x) :
    Deriv (xs.headD 0) := by
  cases xs with
  | nil => exact deriv_zero
  | cons x xs => exact h x (by simp)

private theorem tail_sound {xs : List Nat} (h : ∀ x ∈ xs, Deriv x) :
    ∀ x ∈ xs.tail, Deriv x := by
  intro x hx
  cases xs with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a xs => exact h _ (List.mem_cons_of_mem a hx)

theorem step_sound (c : Command) (s : State) (h : s.Sound) : (step c s).Sound := by
  obtain ⟨ht, hs, hc⟩ := h
  cases c with
  | mp d =>
    refine ⟨?_, hs, deriv_zero⟩
    change Deriv (if s.cache = imp s.top (s.param+d) then s.param+d else 0)
    split
    next eq => exact Deriv.mp (eq ▸ hc) ht
    next => exact deriv_zero
  | mode d =>
    cases hw : s.param+d with
    | zero =>
      simpa only [step, hw, State.Sound] using
        (show Deriv s.top ∧ (∀ x ∈ s.stack.tail, Deriv x) ∧ Deriv (s.stack.headD 0)
          from ⟨ht, tail_sound hs, head_sound hs⟩)
    | succ n =>
      simpa only [step, hw, State.Sound] using
        (show Deriv s.cache ∧ (∀ x ∈ s.stack, Deriv x) ∧ Deriv s.top from ⟨hc, hs, ht⟩)
  | ax u b d rest =>
    let zs := (rows u b d rest s).reverse
    have hz : ∀ x ∈ zs, Deriv x := fun x hx =>
      rows_sound u b d rest s x (List.mem_reverse.mp hx)
    refine ⟨head_sound hz, ?_, head_sound (tail_sound hz)⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tail_sound (tail_sound hz) x hx
    · rcases List.mem_cons.mp hx with e | e
      · exact e ▸ ht
      · exact hs x e

theorem detects_only_goal {cs : List Command} {s : State} (hs : s.Sound)
    (h : checkedRun cs s = none) : Deriv goal := by
  induction cs generalizing s with
  | nil => contradiction
  | cons c cs ih =>
    by_cases o : observes c s = true
    · cases c with
      | mp d => simp [observes] at o
      | ax u b d rest => simp [observes] at o
      | mode d =>
        have e : s.cache = goal := by simpa only [observes, beq_iff_eq] using o
        exact e ▸ hs.2.2
    · exact ih (step_sound c s hs) (by simpa [checkedRun, o] using h)




def nips : Nat → List Command
  | 0 => []
  | n+1 => .mode 0 :: nips n

private theorem nips_over (pre tail : List Nat) (t c : Nat) :
    ∃ w, run (nips pre.length) ⟨t, pre ++ tail, c, 0⟩ = ⟨t, tail, w, 0⟩ := by
  induction pre generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons a pre ih => exact ih a

private theorem nips_to (pre tail : List Nat) (x t c : Nat) :
    run (nips (pre.length+1)) ⟨t, pre ++ x :: tail, c, 0⟩ = ⟨t, tail, x, 0⟩ := by
  induction pre generalizing c with
  | nil => rfl
  | cons a pre ih => exact ih a

private theorem split_at_member {x : Nat} {as : List Nat} (h : x ∈ as) :
    ∃ pre post, as = pre ++ x :: post := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], as, rfl⟩
    · obtain ⟨pre,post,eq⟩ := ih h'
      exact ⟨a :: pre, post, congrArg (List.cons a) eq⟩

/-- Extract any of the pushed rows while preserving the previous top and all
of its stack. The single word depends on the selected position only. -/
theorem extract_rows (zs : List Nat) (x : Nat) (h : x ∈ zs) (hlen : 2 ≤ zs.length) :
    ∃ word, ∀ s : State, ∃ c, run word (afterAX s zs) = ⟨x, s.top :: s.stack, c, 0⟩ := by
  have mem := List.mem_reverse.mpr h
  have len : 2 ≤ zs.reverse.length := by simpa using hlen
  generalize e : zs.reverse = rev at mem len
  rcases rev with _ | ⟨t, rest⟩
  · contradiction
  rcases rest with _ | ⟨c,front⟩
  · simp at len
  have H (s : State) : afterAX s zs = ⟨t, front ++ s.top :: s.stack, c, 0⟩ := by
    simp only [afterAX, e, List.headD_cons, List.tail_cons]
  rcases List.mem_cons.mp mem with ht | h'
  · subst x
    refine ⟨nips front.length, fun s => ?_⟩
    rw [H]
    exact nips_over front _ _ _
  rcases List.mem_cons.mp h' with hc | hp
  · subst x
    refine ⟨.mode 1 :: nips front.length, fun s => ?_⟩
    rw [H]
    exact nips_over front _ _ _
  obtain ⟨pre,post,hp'⟩ := split_at_member hp
  refine ⟨nips (pre.length+1) ++ (.mode 1 :: nips post.length), fun s => ?_⟩
  rw [H, hp', List.append_assoc, run_append]
  rw [show (x :: post) ++ s.top :: s.stack = x :: (post ++ s.top :: s.stack) from rfl]
  rw [nips_to]
  exact nips_over post _ _ _

def resetWord : List Command := .ax 0 0 0 [] :: (nips 8 ++ [.mp 0])

def recoverWord : List Command := .ax 0 0 0 [] :: (nips 9 ++ [.mode 1])

private theorem emitted_shape (s : State) :
    ∃ z y rest, (rows 0 0 0 [] s).reverse = z :: y :: rest ∧ rest.length = 8 := by
  have length : (rows 0 0 0 [] s).reverse.length = 10 := by
    rw [List.length_reverse, rows_length]
    rfl
  generalize h : (rows 0 0 0 [] s).reverse = zs at length
  rcases zs with _ | ⟨z, zs⟩
  · contradiction
  rcases zs with _ | ⟨y,rest⟩
  · simp at length
  refine ⟨z, y, rest, rfl, ?_⟩
  simp only [List.length_cons] at length
  omega

/-- One blank batch and eight NIPs discard the emitted rows. MP(0) clears the
top and cache whether the comparison succeeds or fails. -/
theorem reset_results (s : State) :
    run resetWord s = ⟨0, s.top :: s.stack, 0, 0⟩ := by
  obtain ⟨z,y,rest,hr,hl⟩ := emitted_shape s
  change run (nips 8 ++ [.mp 0]) (afterAX s _) = _
  simp only [afterAX, hr, List.headD_cons, List.tail_cons]
  rw [run_append, ← hl]
  obtain ⟨w,eq⟩ := nips_over rest (s.top :: s.stack) z y
  rw [eq]
  simp only [run, step, Nat.zero_add, ite_self]

/-- A blank batch resets R4 even after successful MP has left its consequent
there. The subsequent nine NIPs and SWAP restore the incoming top and stack. -/
theorem recover_results (s : State) :
    ∃ c, run recoverWord s = ⟨s.top, s.stack, c, 0⟩ := by
  obtain ⟨z,y,rest,hr,hl⟩ := emitted_shape s
  refine ⟨z, ?_⟩
  change run (nips 9 ++ [.mode 1]) (afterAX s _) = _
  simp only [afterAX, hr, List.headD_cons, List.tail_cons]
  rw [run_append, show 9 = rest.length+1 by omega, nips_to]
  rfl

def Builds (x : Nat) (word : List Command) : Prop :=
  ∀ (t : Nat) (stack : List Nat) (cache : Nat), ∃ c,
    run word ⟨t, stack, cache, 0⟩ = ⟨x, t :: stack, c, 0⟩

/-- Starting with a zero cache, the first AX batch hits every allowed instance
with u≤a by choosing the additive field δ=a−u and selector c+2. -/
theorem builds_row {a b c u x : Nat} (hu : u ≤ a) (hx : x ∈ rowList a b c u) :
    ∃ word, Builds x word := by
  let rest : List (Nat × Nat) := List.replicate c (0,0)
  let zs := rowList a b c u ++ tailRows rest
  have length : 2 ≤ zs.length := by
    change 2 ≤ (rowList a b c u ++ tailRows rest).length
    rw [List.length_append, show (rowList a b c u).length = 10 from rfl]
    omega
  have hrow : x ∈ zs := List.mem_append_left _ hx
  obtain ⟨extract, he⟩ := extract_rows zs x hrow length
  let ax := Command.ax u b (a-u) rest
  refine ⟨resetWord ++ (ax :: (extract ++ [.mode 0])), ?_⟩
  intro t stack cache
  let saved : State := ⟨0, t :: stack, 0, 0⟩
  have rs : rows u b (a-u) rest saved = zs := by
    simp only [rows, saved, zs, rest, List.length_replicate, Nat.zero_add,
      show u+(a-u)=a by omega]
  obtain ⟨c', hc'⟩ := he saved
  refine ⟨0, ?_⟩
  rw [run_append, reset_results]
  change run (extract ++ [.mode 0]) (afterAX saved (rows u b (a-u) rest saved)) = _
  rw [rs, run_append, hc']
  rfl

theorem builds_mp {a b : Nat} {minor major : List Command}
    (hm : Builds a minor) (hM : Builds (imp a b) major) :
    Builds b (minor ++ major ++ [.mode 0, .mode 1, .mp b] ++ recoverWord) := by
  intro t stack cache
  obtain ⟨c1, e1⟩ := hm t stack cache
  obtain ⟨c2, e2⟩ := hM a (t :: stack) c1
  rw [run_append, run_append, run_append, e1, e2]
  have e : run [.mode 0, .mode 1, .mp b]
      ⟨imp a b, a :: t :: stack, c2, 0⟩ = ⟨b, t :: stack, 0, b⟩ := by
    simp [run, step]
  rw [e]
  exact recover_results _

/-- Every numerical derivation has one finite word that works uniformly on
every incoming top, cache and finite stack at parameter zero. -/
theorem deriv_buildable {x : Nat} (d : Deriv x) : ∃ word, Builds x word := by
  induction d with
  | row h hx => exact builds_row h hx
  | mp _ _ major minor =>
    obtain ⟨m,h⟩ := major
    obtain ⟨n,k⟩ := minor
    exact ⟨_, builds_mp k h⟩

/-- If the goal is provable, a single finite word halts from every command
boundary, even when an earlier candidate left a nonzero parameter. -/
theorem exists_detecting_word (d : Deriv goal) :
    ∃ cs : List Command, ∀ s, checkedRun cs s = none := by
  obtain ⟨w,hw⟩ := deriv_buildable d
  let front := resetWord ++ w
  refine ⟨front ++ [.mode 1, .mode 0], fun s => ?_⟩
  rw [checkedRun_append]
  cases h : checkedRun front s with
  | none => rfl
  | some t =>
    have e := checkedRun_survives h
    obtain ⟨c,hr⟩ := hw 0 (s.top :: s.stack) 0
    rw [show run front s = ⟨goal,0::s.top::s.stack,c,0⟩ by
      rw [show front = resetWord ++ w from rfl, run_append, reset_results]; exact hr] at e
    subst t
    change checkedRun [.mode 1, .mode 0] ⟨goal,0::s.top::s.stack,c,0⟩ = none
    by_cases hc : c = goal
    · simp [checkedRun, observes, hc]
    · simp [checkedRun, observes, step, hc]

theorem detects_iff_derives {s : State} (hs : s.Sound) :
    (∃ cs : List Command, checkedRun cs s = none) ↔ Deriv goal := by
  constructor
  · rintro ⟨cs,h⟩
    exact detects_only_goal hs h
  · intro h
    obtain ⟨cs,k⟩ := exists_detecting_word h
    exact ⟨cs,k s⟩
def one (c : Command) (s : State) : Option State :=
  if observes c s then none else some (step c s)

theorem checkedRun_cons (c : Command) (cs : List Command) (s : State) :
    checkedRun (c::cs) s = (one c s).bind (checkedRun cs) := by
  by_cases h : observes c s = true <;> simp [checkedRun, one, h]

def scan (start : Nat) (s : State) : Nat → Option State
  | 0 => some s
  | k+1 => (scan start s k).bind (checkedRun (candidate (start+k)))

theorem scan_eventually_halts (d : Deriv goal) (start : Nat) (s : State) :
    ∃ k, scan start s k = none := by
  obtain ⟨cs, universal⟩ := exists_detecting_word d
  obtain ⟨n, hn, hword⟩ := cofinal cs start
  have idx : start + (n-start) = n := by omega
  refine ⟨(n-start)+1, ?_⟩
  rw [scan,idx,candidate_prefix hword]
  cases h : scan start s (n-start) with
  | none => rfl
  | some old =>
    simp only [Option.bind_some, checkedRun_append, universal, Option.bind_none]

structure StreamState where
  next : Nat
  cursor : Nat
  proof : State

def streamStep (s : StreamState) : Option StreamState :=
  let fresh := s.cursor = 0
  let input := if fresh then s.next else s.cursor-1
  let next := if fresh then s.next+1 else s.next
  let parsed := parse input
  (one parsed.1 s.proof).map (fun result => ⟨next,parsed.2,result⟩)

def streamRun : Nat → StreamState → Option StreamState
  | 0,s => some s
  | n+1,s => (streamStep s).bind (streamRun n)

theorem stream_run_add (n m : Nat) (s : StreamState) :
    streamRun (n+m) s = (streamRun n s).bind (streamRun m) := by
  induction n generalizing s with
  | zero => simp only [Nat.zero_add, streamRun, Option.bind_some]
  | succ n ih =>
    rw [Nat.succ_add, streamRun, streamRun]
    cases h : streamStep s with
    | none => rfl
    | some t => simpa only [Option.bind_some] using ih t

theorem stream_continued (n next : Nat) (s : State) :
    streamStep ⟨next,n+1,s⟩ =
      (one (parse n).1 s).map (fun t => ⟨next,(parse n).2,t⟩) := by
  simp [streamStep]

theorem stream_candidate (n next : Nat) (s : State) :
    streamRun (candidate n).length ⟨next,n+1,s⟩ =
      (checkedRun (candidate n) s).map (fun t => ⟨next,0,t⟩) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [candidate]
    simp only [List.length_cons, streamRun, stream_continued, checkedRun_cons]
    cases hs : one (parse n).1 s with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.bind_some]
      by_cases hz : (parse n).2 = 0
      · simp [hz, streamRun, checkedRun]
      · simp only [hz, ↓reduceDIte]
        have hlt : (parse n).2 - 1 < n := by
          have hle := parse_decreases n
          omega
        have he : (parse n).2 = ((parse n).2-1)+1 := by omega
        rw [he]
        exact ih ((parse n).2-1) hlt t

theorem stream_fresh (n : Nat) (s : State) :
    streamStep ⟨n,0,s⟩ = streamStep ⟨n+1,n+1,s⟩ := by simp [streamStep]

theorem stream_candidate_fresh (n : Nat) (s : State) :
    streamRun (candidate n).length ⟨n,0,s⟩ =
      (checkedRun (candidate n) s).map (fun t => ⟨n+1,0,t⟩) := by
  have he := stream_candidate n (n+1) s
  have hn := List.length_pos_iff.mpr (candidate_ne_nil n)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (candidate n).length ≠ 0)
  rw [hm, streamRun, stream_fresh]
  simpa only [hm, streamRun] using he

theorem scan_reached (start : Nat) (s : State) (k : Nat) :
    ∃ ticks, streamRun ticks ⟨start,0,s⟩ = (scan start s k).map (fun t => ⟨start+k,0,t⟩) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨ticks,ht⟩ := ih
    refine ⟨ticks+(candidate (start+n)).length, ?_⟩
    rw [stream_run_add, ht, scan]
    cases hs : scan start s n with
    | none => rfl
    | some s => exact stream_candidate_fresh (start+n) s

def StreamSound : Option StreamState → Prop
  | none => Deriv goal
  | some s => s.proof.Sound

theorem stream_step_sound (s : StreamState) (hs : s.proof.Sound) :
    StreamSound (streamStep s) := by
  simp only [streamStep]
  generalize parse (if s.cursor = 0 then s.next else s.cursor-1) = parsed
  rcases parsed with ⟨c, tail⟩
  by_cases o : observes c s.proof = true
  · have halt : checkedRun [c] s.proof = none := by simp [checkedRun, o]
    simpa [one, o, StreamSound] using detects_only_goal hs halt
  · simpa [one, o, StreamSound] using step_sound c s.proof hs

theorem stream_run_sound (ticks : Nat) (s : StreamState) (hs : s.proof.Sound) :
    StreamSound (streamRun ticks s) := by
  induction ticks generalizing s with
  | zero => exact hs
  | succ n ih =>
    have hc := stream_step_sound s hs
    cases he : streamStep s with
    | none => simpa only [streamRun, he, Option.bind_none] using hc
    | some t =>
      have ht : t.proof.Sound := by simpa only [he, StreamSound] using hc
      simpa only [streamRun, he, Option.bind_some] using ih t ht

/-- For every sound entry at a refill boundary, the successive natural
candidates halt exactly when the ten-family calculus derives numeral 3. -/
theorem stream_halting_iff_goal (start : Nat) (s : State) (hs : s.Sound) :
    (∃ ticks, streamRun ticks ⟨start,0,s⟩ = none) ↔ Deriv goal := by
  constructor
  · rintro ⟨ticks, ht⟩
    simpa only [ht, StreamSound] using stream_run_sound ticks ⟨start,0,s⟩ hs
  · intro h
    obtain ⟨k,hk⟩ := scan_eventually_halts h start s
    obtain ⟨ticks,ht⟩ := scan_reached start s k
    exact ⟨ticks, by simpa only [hk, Option.map_none] using ht⟩

end C201
#print axioms C201.deriv_buildable
#print axioms C201.stream_halting_iff_goal
