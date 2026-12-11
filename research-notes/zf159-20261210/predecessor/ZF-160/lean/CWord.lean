import CCold
import CRaw

namespace ChimeCmd
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def symbol : List Char := ['h', 'd', 'I', '+', 'a', 'd', 'I', 'D', 'd', 'I', 'H', 'd', 'a', 'I', 'h', 'a', 'I', 'I', 'I', 'h', 'd', 'I', '+', 'a', 'I', 'a', 'I', 'd', 'I', '+', 'a', 'd', 'I', '+', 'P', '+', '+', 'I', 'h', 'I', 'I', 'a', 'd', 'I', '+', '+', 'a', 'h', 'I', '+', '+', 'I', 'd', 'a', 'I', '+', '+', 'h', 'a', 'I', '+', '+', 'I', 'h', 'd', 'I', '+', '+', '+', 'I', 'I', 'h', 'd', 'I', '+', '+', '+', 'I', 'a', 'd', 'h', 'I', '+', '+', 'I', 'a', 'd', 'h', 'I', '+', '+', 'I', 'a', 'I', '+', 'I', 'a', 'd', 'I', '+', '+', 'a', 'h', 'I', '+', '+', 'I', 'a', 'I', '+', 'd', 'a', 'I', '+', '+', 'a', 'I', 'a', 'I', 'd', 'I', '+', 'a', 'I', 'd', 'I', '+', 'I', 'h', 'I', '+', 'a', 'I', 'h', 'I', '+', 'd', 'a', 'I', '+', '+', 'I', 'd', 'I', '+', 'd', 'a', 'I', '+', '+', 'a', 'I', 'a', 'I', 'd', 'I', '+', 'a', 'I', 'd', 'I', '+', 'h', 'd', 'I', '+', '+', '+', 'I', 'I', 'd', 'I', '+', 'a', 'I', '+', 'I', 'I', 'P', '+', '+', 'I', 'X', 'Y']

/-- Raw arithmetic evaluator until the two final register blocks. The stack
    head is the current expression. Malformed programs are rejected. -/
def eval (a r s : Nat) : List Char → Nat → Nat → List Nat → Option (Nat × Nat × List Nat)
 | ['X','Y'], d, h, w => some (d,h,w)
 | 'a' :: l,d,h,w => eval a r s l d h (a::w)
 | 'd' :: l,d,h,w => eval a r s l d h (d::w)
 | 'h' :: l,d,h,w => eval a r s l d h (h::w)
 | 'D' :: l,d,h,w => eval a r s l (d+r) h w
 | 'H' :: l,d,h,w => eval a r s l d (h+s) w
 | 'P' :: l,d,h,w => eval a r s l d h (0::w)
 | '+' :: l,d,h,x::w => eval a r s l d h ((x+1)::w)
 | 'I' :: l,d,h,x::y::w => eval a r s l d h (I y x::w)
 | _,_,_,_ => none

theorem word (a r s u v t : Nat) (w : List Nat) :
    eval a r s symbol u v (t::w) =
    some (u+r,v+s,G a (u+r) (v+s) :: A16 a (u+r) (v+s) ::
      cAxA7SwA a (u+r) (v+s) u :: Q u v :: t :: w) := by
  rfl

theorem spelling : symbol = "hdI+adIDdIHdaIhaIIIhdI+aIaIdI+adI+P++IhIIadI++ahI++IdaI++haI++IhdI+++IIhdI+++IadhI++IadhI++IaI+IadI++ahI++IaI+daI++aIaIdI+aIdI+IhI+aIhI+daI++IdI+daI++aIaIdI+aIdI+hdI+++IIdI+aI+IIP++IXY".toList := by rfl
theorem exact_command : Stops raw 0 4 cold ↔ Proof raw 1 :=
  generic_command _ (by decide) (by decide)
#print axioms exact_command
#print axioms ChimeCmd.word
#print axioms ChimeCmd.spelling
end ChimeCmd
