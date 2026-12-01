/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Encoding semi-unbounded gate kinds

The tags distinguish leaves, OR gates, and the two AND arities. The payload encodes a
leaf's truth value or the ordered child IDs of an AND gate.

## Main definitions

* `Cslib.Circuits.Boolean.GateKind.equivSum`: the tagged sum representation of gate kinds.
* `Cslib.Circuits.Boolean.encGateKind`: the binary encoding given a child encoding.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- The tagged sum representation of a gate kind, with an ordered pair for binary AND. -/
@[expose] def GateKind.equivSum (G : Type*) : GateKind G ≃ Bool ⊕ ((G ⊕ (G × G)) ⊕ Unit) where
  toFun
    | .leaf b => .inl b
    | .and (.unary c) => .inr (.inl (.inl c))
    | .and (.binary l r) => .inr (.inl (.inr (l, r)))
    | .or => .inr (.inr ())
  invFun
    | .inl b => .leaf b
    | .inr (.inl (.inl c)) => .and (.unary c)
    | .inr (.inl (.inr (l, r))) => .and (.binary l r)
    | .inr (.inr ()) => .or
  left_inv
    | .leaf _ | .and (.unary _) | .and (.binary _ _) | .or => rfl
  right_inv
    | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr (_, _))) | .inr (.inr ()) => rfl

/-- Encode a gate kind using the supplied child encoding and tagged sums. -/
@[expose] def encGateKind {G : Type*} (child : G ↪ List Bool) : GateKind G ↪ List Bool :=
  (GateKind.equivSum G).toEmbedding.trans
    (encSum encBool (encSum (encSum child (encPair child child)) encUnit))

end Cslib.Circuits.Boolean
