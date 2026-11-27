module
public import Champion.EFA303.Proof.IdentityAdapters

/-!
Cartesian composition laws in the exact retained bare calculus.
Source: NextCartesian-source-task.txt and raw-decoder-source-proof.txt:65-84.
Every input is an unrestricted natural term code. The proofs construct only
retained axiom instances and modus ponens, with no semantic interpretation.
-/

@[expose] public section
namespace EFA303.Proof.Cartesian
open Calculus
open HornErasure (Bare)
open BareIdentity
open IdentityAdapters

/-- Retained original row0, at frozen list position1. -/
def compAssoc (a b c : Nat) :
    Bare (eqCode (comp (comp a b) c) (comp a (comp b c))) :=
  Bare.axiom a b c (by
    unfold axioms
    exact List.Mem.tail _ (List.Mem.head _))

/-- Composition distributes through a pair, with both projections proved. -/
def compPair (a b h : Nat) :
    Bare (eqCode (comp (pairCode a b) h)
      (pairCode (comp a h) (comp b h))) :=
  let left : Bare (eqCode (comp 5 (comp (pairCode a b) h))
      (comp 5 (pairCode (comp a h) (comp b h)))) :=
    trans
      (trans (symm (compAssoc 5 (pairCode a b) h))
        (compLeft (leftProjection a b) h))
      (symm (leftProjection (comp a h) (comp b h)))
  let right : Bare (eqCode (comp 9 (comp (pairCode a b) h))
      (comp 9 (pairCode (comp a h) (comp b h)))) :=
    trans
      (trans (symm (compAssoc 9 (pairCode a b) h))
        (compLeft (rightProjection a b) h))
      (symm (rightProjection (comp a h) (comp b h)))
  pairExtensionality left right

/-- The deleted eta row follows from retained projections and extensionality. -/
def pairEta (a : Nat) :
    Bare (eqCode (pairCode (comp 5 a) (comp 9 a)) a) :=
  pairExtensionality
    (leftProjection (comp 5 a) (comp 9 a))
    (rightProjection (comp 5 a) (comp 9 a))

/-- The composite identity acts on the left at every raw term code. -/
def leftIdentity (a : Nat) : Bare (eqCode (comp (pairCode 5 9) a) a) :=
  trans (compPair 5 9 a) (pairEta a)

end EFA303.Proof.Cartesian
