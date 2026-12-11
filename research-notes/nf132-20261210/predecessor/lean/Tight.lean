import Correspondence
import Duration

namespace Micro
open Wall (program)
open Unary (Cell lift)
open Port133 (first after)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Include the time spent with seven physical registers. Every ordinary
-- instruction before the borrow contributes at least one literal step.
def Safe (u : Wall.State) (n : Nat) : Prop :=
  ∀ i < n, (Wall.walk program i u).1 ≠ program.halt ∧
             (program.node (Wall.walk program i u).1).j.val < 7

theorem seven_time (s : Wall.State) (n : Nat) {a : Cell} {p : Nat}
    (ha : Wall.shortActive program s.1 s.2 p a) (path : Safe s n) (x : Int) :
    ∃ b q k y, p ≤ q ∧ n ≤ k ∧ Boot.run k (lift a x) = lift b y ∧
      Wall.shortActive program (Wall.walk program n s).1 (Wall.walk program n s).2 q b := by
  induction n generalizing a p s x with
  | zero => exact ⟨a,p,0,x,Nat.le_refl _,Nat.le_refl _,rfl,ha⟩
  | succ n ih =>
    obtain ⟨ne,j⟩ := path 0 (Nat.zero_lt_succ n)
    obtain ⟨b,q,le,go,hb⟩ := Wall.shortAdvance Wall.ready s ha ne j
    obtain ⟨k,hk,y,atY⟩ := go x
    obtain ⟨c,r,l,z,le',hl,atZ,hc⟩ := ih (Wall.next program s) hb
      (fun i hi => path (i+1) (Nat.succ_lt_succ hi)) y
    exact ⟨c,r,k+l,z,Nat.le_trans le le',by omega,by rw [Boot.add,atY,atZ],hc⟩

theorem full_time {s : Wall.State} {n : Nat} (eq : Wall.walk program n Wall.first = s)
    (path : Safe Wall.first n) (pc : s.1 = 6)
    (hs : 0 < s.2 6) (hw : s.2 7 = 0) :
    ∃ a p k x, 311720+n+1 ≤ k ∧ Boot.run k Wall.blank = lift a x ∧
      Wall.active program 7 (Wall.upd s.2 6 false) p a := by
  obtain ⟨a,q,k,y,le,hk,atY,h⟩ := seven_time Wall.first n Wall.frame path (-10)
  rw [eq,pc] at h
  cases q with
  | zero => omega
  | succ p =>
    obtain ⟨b,m,hb⟩ := Wall.promote h hs hw
    obtain ⟨l,hl,z,atZ⟩ := m y
    exact ⟨b,p+1,311720+(k+l),z,by omega,by rw [Boot.add,Wall.seed,Boot.add,atY,atZ],hb⟩

theorem one_borrow (r : Port133.Reg) :
    Wall.next program (proj (borrow r)) = (7,Wall.upd (frame r).2 6 false) := by
  have h : ops 6 = .dn Loc.W 7 12 := by rfl
  rw [post]
  exact (next_eq (mem (borrow r)) (p:=6) (by rw [h];exact Op.noConfusion)).trans
    (by rw [h];rfl)

theorem time133 {n t : Nat} (eq : Wall.walk program n Wall.first = before)
    (path : Safe Wall.first n) (halt : (Boot.run t Wall.blank).q = 133) :
    ∃ k, k + 311720 + n ≤ t ∧ (Port133.walk first k).1 = true := by
  obtain ⟨a,p,l,x,hl,atX,active⟩ := full_time eq path rfl stack_live cursor_clear
  let endpt : Wall.State := (7,Wall.upd before.2 6 false)
  have live : (Boot.run l Wall.blank).q ≠ 133 := by
    rw [atX]
    exact awake (s:=endpt) active (by decide +kernel)
  have ht : l ≤ t := Nat.le_of_not_lt fun lt =>
    Unary.live_prefix live t (Nat.le_of_lt lt) halt
  have h : (Boot.run (t-l) (lift a x)).q = 133 := by
    rw [← atX,← Boot.add,Nat.add_sub_of_le ht]
    exact halt
  have hit : ∃ j, j ≤ t-l ∧ (Wall.walk program j endpt).1 = program.halt := by
    apply Classical.byContradiction
    intro contra
    apply graph_live_for Wall.ready (s:=endpt) active x (t-l) _ h
    exact fun j hj eq => contra ⟨j,hj,eq⟩
  obtain ⟨j,hj,e⟩ := hit
  have from6 : (Wall.walk program (j+1) (proj first)).1 = program.halt := by
    have g : Wall.next program (proj first) = endpt := one_borrow after
    rw [Wall.walk,g]
    exact e
  obtain ⟨k,hk,ek⟩ := reflect_bound first (j+1) from6
  exact ⟨k, by omega, ek⟩

theorem tight133 {t : Nat} (h : (Boot.run t ⟨0,0,0,0⟩).q = 133) :
    ∃ k, k + 311720 ≤ t ∧ (Port133.walk first k).1 = true := by
  obtain ⟨n,e,p⟩ := short_prefix
  obtain ⟨k,hk,g⟩ := time133 e p h
  exact ⟨k,by omega,g⟩

#print axioms seven_time
#print axioms full_time
#print axioms time133
#print axioms tight133
end Micro
