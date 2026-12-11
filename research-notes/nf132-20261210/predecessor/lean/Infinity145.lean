import CoreInf
import PortInf145

namespace Forward
open NFUCut

/-- Convert the inductive-family statement to the Frege-numeral Infinity
used in the archive's NFU-to-NF construction. -/
theorem infinity_of_family {V : Type} [Nonempty V] (m : Model V)
    (h : Fn.UnivInfinite m.mem) : m.Infinity := by
  obtain ⟨F,z,s,n⟩ := h
  intro k hk u
  have fin : m.Fin m.univ := ⟨m.univ_isSet,k,hk,u⟩
  exact n m.univ m.mem_univ (m.fin_ind (F:=F) (z m.emp m.not_mem_emp)
    (fun a b ha => s a ha b (m.adj a b) (fun _ => m.mem_adj)) fin)

theorem Ops.infinity {V : Type} [Nonempty V] (A : Ops V) : A.nfu.Infinity := by
  letI : Ops V := A
  exact infinity_of_family A.nfu (Fn.univInfinite (M:=V))

#print axioms Fn.univInfinite
#print axioms Ops.infinity
end Forward
