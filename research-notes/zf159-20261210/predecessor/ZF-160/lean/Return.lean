import SCold
import MBasic
import FView
import NPAZF
import Joint161

noncomputable section
namespace Pop160
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
open ChimeCmd SPA.Recode
local notation "A" => PAM ℕ
local notation "oI" => cIA A
local notation "oQ" => cQA A
local notation "oM" => cMA A
local notation "oE" => cEA A
local notation "P₀" => J168.CProofA A
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def a (n : Nat) := (U ((n-4)/4)).2
def b (n : Nat) := (U ((n-4)/4)).1

theorem less (n : Nat) (h : 4 ≤ n) : a n < n ∧ b n < n := by
  have e : C (b n) (a n) = (n-4)/4 := pair_unpair _
  have := pair_bounds (b n) (a n)
  omega

def put (k : Nat) (x y : A) : A :=
  if k=0 then oI x y else if k=1 then oQ y x else if k=2 then oM x y else oE x y

def tr (n : Nat) : A :=
  if h : n < 4 then if n = 2 then oM 2 2 else n
  else put (n%4) (tr (a n)) (tr (b n))
termination_by n
decreasing_by
  · exact (less n (by omega)).1
  · exact (less n (by omega)).2

theorem tr0 : tr 0 = 0 := by rw [tr]; simp
theorem tr1 : tr 1 = 1 := by rw [tr]; simp
theorem tr2 : tr 2 = oM 2 2 := by rw [tr]; simp

theorem trNode (x y k : Nat) (h : k < 4) :
    tr (4*C y x + 4 + k) = put k (tr x) (tr y) := by
  rw [tr,dite_eq_right (by omega),a,b, show (4*C y x + 4 + k - 4)/4 = C y x by omega,
    unpair_pair, show (4*C y x + 4 + k)%4 = k by omega]

theorem trI (x y : Nat) : tr (I x y) = oI (tr x) (tr y) := trNode x y 0 (by decide)
theorem trQ (i x : Nat) : tr (Q i x) = oQ (tr i) (tr x) := trNode x i 1 (by decide)
theorem trM (x y : Nat) : tr (M x y) = oM (tr x) (tr y) := trNode x y 2 (by decide)
theorem trE (x y : Nat) : tr (E x y) = oE (tr x) (tr y) := trNode x y 3 (by decide)

def inspect (m : A) : Key A :=
  if m < 4 then .lit m else if left m = 2 then .lit 2 else .node (num m) (left m) (right m)

theorem skip (n : Nat) : tr n ≠ 2 := by
  suffices tr n = 2 → tr n < 4 → False from fun e => this e (e.symm ▸ lt2)
  rw [tr]
  split
  · next h =>
      split
      · exact fun _ => largeM _ _
      · next hn => exact fun he _ => pne_nat' hn (by simpa using he)
  · unfold put
    split
    · exact fun _ => largeI _ _
    split
    · exact fun _ => largeQ _ _
    split
    · exact fun _ => largeM _ _
    · exact fun _ => largeE _ _

theorem smallTag (n : Nat) (h : n < 4) : inspect (tr n) = .lit (n : A) := by
  rw [tr,dite_eq_left h]
  by_cases he : n = 2
  · subst n; simp [inspect]
  · simp [inspect,he,rc_lt4 n h]

theorem bigTag (n : Nat) (h : 4 ≤ n) :
    inspect (tr n) = .node ((n%4 : Nat) : A) (tr (a n)) (tr (b n)) := by
  rw [tr,dite_eq_right (by omega)]
  have tags : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases tags with h0|h0|h0|h0 <;> simp [h0,put,inspect,skip]

theorem inj : Function.Injective tr := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m e
    have k := congrArg inspect e
    rcases lt_or_ge n 4 with hn|hn <;> rcases lt_or_ge m 4 with hm|hm
    · rw [smallTag _ hn,smallTag _ hm] at k
      exact natCast_inj_pam.mp (Key.lit.inj k)
    · rw [smallTag _ hn,bigTag _ hm] at k; contradiction
    · rw [bigTag _ hn,smallTag _ hm] at k; contradiction
    · rw [bigTag _ hn,bigTag _ hm] at k
      obtain ⟨k0,ka,kb⟩ := Key.node.inj k
      have eq := natCast_inj_pam.mp k0
      have fa := ih _ (less n hn).1 ka
      have fb := ih _ (less n hn).2 kb
      have pa : C (b n) (a n) = (n-4)/4 := pair_unpair _
      have pb : C (b m) (a m) = (m-4)/4 := pair_unpair _
      rw [fa,fb] at pa
      omega

local notation "R₀" => NightPA.newRules (M := ℕ)

theorem swapBottom (a d h : A) :
    P₀ (oI (oQ d (oI (oI (oQ d h) a) a)) (oI (oI (oQ d a) (oM 2 2)) h)) := by
  have hx : P₀ (oI (oI (oQ d a) (oM 2 2)) (oI (oQ d a) (oM d d))) :=
    (R₀).mp (Mid.s_cB' R₀ _ _ _) (Mid.explode R₀ 2 (oM d d))
  exact Mid.s_cComp R₀ ((R₀).axA16 a d h) ((R₀).mp (Mid.s_cB R₀ _ _ h) hx)

theorem intoOld {n : Nat} (p : Proof raw n) : P₀ (tr n) := by
  induction p with
  | zero => rw [tr0]; exact (R₀).ax0
  | mp p q hp hq => rw [trI] at hp; exact (R₀).mp hp hq
  | gen i p hp => rw [trQ]; exact (R₀).gen _ hp
  | a16 x d h =>
    change P₀ (tr (A16 x d h))
    simp only [A16,N,D,trI,trQ,tr2]
    exact swapBottom _ _ _
  | a7 x d h u _ =>
    change P₀ (tr (ChimeCmd.cAxA7SwA x d h u))
    simp only [ChimeCmd.cAxA7SwA,trI]
    exact NightPA.fullA7 _ _ _ _
  | g x d h xd xh =>
    change P₀ (tr (G x d h))
    simp only [G,N,K,D,A34,VM,P,B,Y,J,trE,trM,trI,trQ,tr2]
    exact Mid.s_cComp R₀ ((R₀).axG (tr x) (tr d) (tr h) (inj.ne xd) (inj.ne xh))
      (Mid.explode R₀ (tr d) (oM 2 2))

theorem numerical : Spruce.Stops raw 0 4 Spruce.cold ↔ ZFInconsistent := by
  refine ⟨fun h => ?_,Spruce.fromZF⟩
  have p := intoOld (Spruce.spruce_command.mp h)
  rw [tr1] at p
  apply Chime161.exact_result.mp
  apply Chime161.ordinary.mpr
  simpa only [J168.CInconsistentA,ofNatA_pam,Nat.cast_one] using p

open ConjectureMachines.Zf173.Logic
theorem ordinary (em : OrdinaryReview.EM) :
    Spruce.Stops raw 0 4 Spruce.cold ↔ ND Hier.ZFSentence [] .bot :=
  numerical.trans (Hier.ordinaryRefutation_iff_numerical em).symm

#print axioms inj
#print axioms intoOld
#print axioms numerical
#print axioms ordinary
end Pop160
