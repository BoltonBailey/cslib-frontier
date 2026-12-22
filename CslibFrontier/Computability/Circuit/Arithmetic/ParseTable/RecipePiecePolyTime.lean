/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSourcePolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time resolution of field pieces

Encode offsets and lengths in unary. A slice reads only direct fields, so expanding
all references uses list operations of fixed nesting depth on polynomial-length lists.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a piece: a constructor tag, then its offsets and widths in unary, and for a
slice its direct field indices as a framed list of unary numbers. -/
enc_inductive ePiece : Piece where
  | hid : encUnary, encUnary
  | recv : encUnary, encUnary
  | zero : encUnary
  | slice : (encList encUnary), encUnary, encUnary

attribute [nolint defsWithUnderscore] ePiece_toSum ePiece_elim

/-- Encoding of the pieces of a list of fields: a framed list of framed lists of pieces. -/
abbrev eFieldPieces : List (List Piece) ↪ List Bool :=
  encList (encList ePiece)

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The direct sources of a computed piece. -/
@[fun_prop]
private theorem Piece.direct_polyTime {p : γ → Piece} (hp : ComputableInPolyTime p encIn ePiece) :
    ComputableInPolyTime (fun x => (p x).direct) encIn (encList eSrc) :=
  ((ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (g0 := fun q : γ × ℕ × ℕ => (List.range q.2.2).map fun i => Src.hid (q.2.1 + i))
    (g1 := fun q : γ × ℕ × ℕ => (List.range q.2.2).map fun i => Src.recv (q.2.1 + i))
    (g2 := fun q : γ × ℕ => List.replicate q.2 (.const false))
    (g3 := fun _ => [])
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
      (id'.prod hp)).of_enc_eq fun x => by
    apply congrArg (encList eSrc)
    cases h : p x <;> simp [h, ePiece_elim, ePiece_toSum, Piece.direct]

/-- The direct sources of field `k` of computed pieces. -/
@[fun_prop]
private theorem baseField_polyTime {fields : γ → List (List Piece)} {k : γ → ℕ}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => baseField (fields x) (k x)) encIn (encList eSrc) := by
  polytime [baseField]

/-- The resolved sources of a computed piece. -/
@[fun_prop]
private theorem Piece.resolve_polyTime {fields : γ → List (List Piece)} {p : γ → Piece}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hp : ComputableInPolyTime p encIn ePiece) :
    ComputableInPolyTime (fun x => (p x).resolve (fields x)) encIn (encList eSrc) :=
  ((ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (g0 := fun q : γ × ℕ × ℕ => (Piece.hid q.2.1 q.2.2).direct)
    (g1 := fun q : γ × ℕ × ℕ => (Piece.recv q.2.1 q.2.2).direct)
    (g2 := fun q : γ × ℕ => (Piece.zero q.2).direct)
    (g3 := fun q : γ × List ℕ × ℕ × ℕ =>
      ((q.2.1.flatMap (baseField (fields q.1))).drop q.2.2.1).take q.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
      (id'.prod hp)).of_enc_eq fun x => by
    apply congrArg (encList eSrc)
    cases h : p x <;> simp [h, ePiece_elim, ePiece_toSum, Piece.resolve]

/-- The sources of computed field pieces. -/
@[fun_prop]
theorem fieldSrc_polyTime {fields : γ → List (List Piece)} {pieces : γ → List Piece}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hp : ComputableInPolyTime pieces encIn (encList ePiece)) :
    ComputableInPolyTime (fun x => fieldSrc (fields x) (pieces x)) encIn (encList eSrc) := by
  polytime [fieldSrc]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
