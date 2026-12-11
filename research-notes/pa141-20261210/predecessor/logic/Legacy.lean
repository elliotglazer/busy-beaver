-- Adapted imports and namespace for the joint 147-state calculus, December 2026.
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColBase

@[expose] public section
namespace ConjectureMachines.Zf173.Logic

def OldcAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cI (cI (cQ h a) d) d)) (cI (cI (cQ h d) cF) a)

def OldcVMQ (a d h : Nat) : Nat := cI (cM d h) (cQ a (cM d h))
def OldcPoint (a d h : Nat) : Nat := cI (cM a h) d
def OldcUpper (a d h : Nat) : Nat := cQ h (cI (cQ a d) (cM a h))
def OldcLower (a d h : Nat) : Nat := cQ h (cI (cI (OldcPoint a d h) cF) (cM d h))
def OldcCoreQ (a d h : Nat) : Nat :=
  cQ a (cI (OldcUpper a d h) (cI (OldcLower a d h) (cI (OldcPoint a d h) cF)))
def OldcAxG (a d h : Nat) : Nat := cI (cI (OldcVMQ a d h) (OldcCoreQ a d h)) cF

inductive OldCGB2Proof : Nat → Prop
  | ax0 : OldCGB2Proof 0
  | axA16 (a d h : Nat) : OldCGB2Proof (OldcAxA16 a d h)
  | axA5' (a d h : Nat) : OldCGB2Proof (cAxA5' a d h)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : OldCGB2Proof (cAxA7 a d h u)
  | axG (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : OldCGB2Proof (OldcAxG a d h)
  | mp {a b : Nat} : OldCGB2Proof (cI a b) → OldCGB2Proof a → OldCGB2Proof b
  | gen (d : Nat) {a : Nat} : OldCGB2Proof a → OldCGB2Proof (cQ d a)

/-- Refutability (machine halting target): derivability of the atom `1`. -/
def OldCGB2Inconsistent : Prop := OldCGB2Proof 1

end ConjectureMachines.Zf173.Logic
