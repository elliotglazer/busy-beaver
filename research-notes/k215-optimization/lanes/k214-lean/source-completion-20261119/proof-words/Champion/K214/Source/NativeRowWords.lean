module
public import Champion.K214.Source.NativeWords

/-! Each literal emitted row has an explicit word that restores the caller's stack. -/

@[expose] public section
namespace K214.Source.ProofWords
open M6.Source M6.Source.Cantor K214.Numeric PA196.Logic

/-- Positions one through six select native heads six through one. -/
def select (j D H A : Nat) : List Enumeration.Command :=
  discard ++ ([.ax A D H] ++ List.replicate (j+1) .shift) ++ pops (8-j)

theorem select_head6 (D H A t w : Nat) :
    executeWord (select 1 D H A) ⟨t,w,0,0⟩ = .normal ⟨head6 D A H,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨head6 D A H,([head4 H D A,head3 H D A,head2 D A H,head1 D H,
      rho8 D A H 0,wal 0 0]++[0]).foldr pair w,0,nativeHead5 D H⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, implication_even, Nat.zero_mod]
  · exact pops_stack [head4 H D A,head3 H D A,head2 D A H,head1 D H,
      rho8 D A H 0,wal 0 0] (head6 D A H) 0 w 0 (nativeHead5 D H)

theorem select_head5 (D H A t w : Nat) :
    executeWord (select 2 D H A) ⟨t,w,0,0⟩ = .normal ⟨nativeHead5 D H,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨nativeHead5 D H,([head3 H D A,head2 D A H,head1 D H,
      rho8 D A H 0,wal 0 0]++[0]).foldr pair w,0,head4 H D A⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, nativeHead5, wex, wn, implication_even, Nat.zero_mod]
  · exact pops_stack [head3 H D A,head2 D A H,head1 D H,
      rho8 D A H 0,wal 0 0] (nativeHead5 D H) 0 w 0 (head4 H D A)

theorem select_head4 (D H A t w : Nat) :
    executeWord (select 3 D H A) ⟨t,w,0,0⟩ = .normal ⟨head4 H D A,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨head4 H D A,([head2 D A H,head1 D H,rho8 D A H 0,wal 0 0]++[0]).foldr pair w,
      0,head3 H D A⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, nativeHead5, head4, wex, wn, implication_even, Nat.zero_mod]
  · exact pops_stack [head2 D A H,head1 D H,rho8 D A H 0,wal 0 0]
      (head4 H D A) 0 w 0 (head3 H D A)

theorem select_head3 (D H A t w : Nat) :
    executeWord (select 4 D H A) ⟨t,w,0,0⟩ = .normal ⟨head3 H D A,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨head3 H D A,([head1 D H,rho8 D A H 0,wal 0 0]++[0]).foldr pair w,
      0,head2 D A H⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, nativeHead5, head4, head3, wex, wn,
      implication_even, Nat.zero_mod]
  · exact pops_stack [head1 D H,rho8 D A H 0,wal 0 0]
      (head3 H D A) 0 w 0 (head2 D A H)

theorem select_head2 (D H A t w : Nat) :
    executeWord (select 5 D H A) ⟨t,w,0,0⟩ = .normal ⟨head2 D A H,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨head2 D A H,([rho8 D A H 0,wal 0 0]++[0]).foldr pair w,0,head1 D H⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, nativeHead5, head4, head3, head2, wex, wn,
      implication_even, Nat.zero_mod]
  · exact pops_stack [rho8 D A H 0,wal 0 0] (head2 D A H) 0 w 0 (head1 D H)

theorem select_head1 (D H A t w : Nat) :
    executeWord (select 6 D H A) ⟨t,w,0,0⟩ = .normal ⟨head1 D H,w,0,0⟩ := by
  unfold select
  refine append_normal _ _ _
    ⟨head1 D H,([wal 0 0]++[0]).foldr pair w,0,rho8 D A H 0⟩ _ ?_ ?_
  · refine append_normal _ _ _ _ _ (discard_total t w) ?_
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, executeWord, command_ax, nativeAxOutput, nativeHeads,
      List.foldr_cons, List.foldr_nil, Nat.zero_add, command_shift_even_pair,
      gateValue_even, head6, nativeHead5, head4, head3, head2, head1, wex, wn,
      implication_even, Nat.zero_mod]
  · exact pops_stack [wal 0 0] (head1 D H) 0 w 0 (rho8 D A H 0)

def selectRho8 (a b c u : Nat) : List Enumeration.Command :=
  (discard ++ offset u) ++ ([.ax b (a-u) c] ++ List.replicate 8 .shift) ++ pop

theorem select_rho8 (a b c u t w : Nat) (hu : u ≤ a) :
    executeWord (selectRho8 a b c u) ⟨t,w,0,0⟩ = .normal ⟨rho8 a b c u,w,0,0⟩ := by
  have hadd : u+(a-u)=a := by omega
  have hx := ax_shift8 b (a-u) c 0 w u 0
  simp only [Nat.zero_add, hadd] at hx
  exact append_normal _ _ _ _ _
    (append_normal _ _ _ _ _
      (append_normal _ _ _ _ _ (discard_total t w) (offset_total u w)) hx)
    (pop_total (rho8 a b c u) 0 w 0 (wal u 0))

def selectGate (a b c : Nat) : List Enumeration.Command :=
  (discard ++ [.ax c b a]) ++ pops 9

/-- Both guard outcomes are represented, including the literal zero default. -/
theorem select_gateValue (a b c t w : Nat) :
    executeWord (selectGate a b c) ⟨t,w,0,0⟩ = .normal ⟨gateValue a b c,w,0,0⟩ := by
  have hx : executeWord [.ax c b a] ⟨0,w,0,0⟩ =
      .normal ⟨gateValue a b c,(nativeHeads b a c 0 0++[0]).foldr pair w,0,0⟩ := by
    simp only [executeWord, command_ax, nativeAxOutput, Nat.zero_add]
  exact append_normal _ _ _ _ _
    (append_normal _ _ _ _ _ (discard_total t w) hx)
    (pops_stack (nativeHeads b a c 0 0) (gateValue a b c) 0 w 0 0)

theorem select_guarded_gate (a b c t w : Nat) (hca : c ≠ a) (hcb : c ≠ b) :
    executeWord (selectGate a b c) ⟨t,w,0,0⟩ = .normal ⟨gateCode a b c,w,0,0⟩ := by
  simpa only [gateValue, hca, hcb, or_self, ↓reduceIte] using select_gateValue a b c t w

end K214.Source.ProofWords
