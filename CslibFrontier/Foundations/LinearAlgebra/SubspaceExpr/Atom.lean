/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.DimOfRank
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Atoms and column ranks

The *atom* `U_j` is the subspace expression of the subspace supplied at the label `j`
(`Cslib.SubspaceExpr.PPExpr.atom`). For the dimension calculus of a threshold rank
[OpenAI2026HamiltonianPermanent, Proposition 9.2], the column image `Σ_i c_i U_{j_i}` of atoms has
dimension the threshold rank of the labeled matrix with columns `c_i` and labels `j_i`
(`Cslib.SubspaceExpr.ThresholdRank.dim_addImg_atom`): this is the threshold rank `r_s(C)` of the
columns of a matrix in [OpenAI2026HamiltonianPermanent, Section 10.3].

For the dimension calculus of an additive supplier value
(`Cslib.SubspaceExpr.AdditiveSupplierValue.toDimCalculus`), the column image of atoms has the rank
of the column suppliers at their labels
(`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_addImg_atom`), an atom has the rank of its label on
a line (`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_atom`), and the whole space has dimension
one (`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_top`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Proposition 9.2 and
  Section 10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K]

/-- The atom `U_j`: the subspace supplied at the label `j`. -/
@[expose, reducible] def PPExpr.atom (j : J) : PPExpr K J Unit where
  σ := Unit
  γ := Empty
  lab _ := some j
  P := 1
  Q := 0

namespace ThresholdRank

variable (R : ThresholdRank K J)

/-- **Column images of atoms have the threshold rank of the labeled matrix.** -/
theorem dim_addImg_atom {b N : Type} [Fintype b] [Fintype N] [DecidableEq b] [DecidableEq N]
    (lab : N → J) (c : N → b → K) :
    R.dim (PPExpr.addImg (PPExpr.zero b) (fun i => PPExpr.atom (lab i)) c) =
      R.rank (fun i => some (lab i)) (Matrix.of fun r i => c i r) := by
  set T := PPExpr.addImg (PPExpr.zero b) (fun i => PPExpr.atom (K := K) (lab i)) c
  have : IsEmpty T.γ := by
    change IsEmpty (Empty ⊕ Σ _ : N, Empty)
    infer_instance
  rw [R.dim_of_isEmpty_constraints T]
  have column (i : N) : (fun r => T.P r (Sum.inr ⟨i, ()⟩)) = c i := by
    funext r
    simp [T, Matrix.mul_apply, Fintype.sum_sum_type, PPExpr.rowMat_inl, PPExpr.rowMat_inr,
      Matrix.fromBlocks, PPExpr.famP]
  refine R.rank_eq_of_span _ _ _ _ fun j' => ?_
  simp only [spanOf]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases s with s | ⟨i, ⟨⟩⟩
    · exact s.elim
    · exact ⟨i, hs, column i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Sum.inr ⟨i, ()⟩, hi, (column i).symm⟩

end ThresholdRank

end Cslib.SubspaceExpr

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

universe u

variable {K : Type u} [Field K] {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- **The column image of atoms has the threshold rank of the columns** at their labels. -/
theorem dim_addImg_atom {b N : Type} [Fintype b] [Fintype N] [DecidableEq b] [DecidableEq N]
    (lab : N → Y × ℝ) (c : N → b → K) :
    V.toDimCalculus.dim (PPExpr.addImg (PPExpr.zero b) (fun i => PPExpr.atom (lab i)) c) =
      V.rank (colSub (Matrix.of fun r i => c i r)) lab := by
  change V.toThresholdRank.dim _ = _
  rw [ThresholdRank.dim_addImg_atom]
  rfl

private theorem colSub_one :
    colSub (1 : Matrix Unit Unit K) = fun _ => (⊤ : Submodule K (Unit → K)) :=
  funext fun _ => (Submodule.span_singleton_eq_top_iff K _).mpr fun v => ⟨v (), by ext; simp⟩

/-- **An atom has the rank of its label on a line.** -/
theorem dim_atom (j : Y × ℝ) :
    V.toDimCalculus.dim (PPExpr.atom j) =
      V.rank (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => j) := by
  change V.toThresholdRank.dim (PPExpr.atom j) = _
  rw [V.toThresholdRank.dim_of_isEmpty_constraints]
  change V.rank (colSub (1 : Matrix Unit Unit K)) (fun _ => labOf C (some j)) = _
  rw [colSub_one]
  rfl

/-- The span of two site atoms has exactly the threshold rank of the corresponding
two one-dimensional suppliers, for arbitrary sites and biases. -/
theorem dim_add_atom_atom (j k : Y × ℝ) :
    V.toDimCalculus.dim ((PPExpr.atom j).add (PPExpr.atom k)) =
      V.rank (Sum.elim (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ : Unit => ⊤))
        (Sum.elim (fun _ => j) (fun _ => k)) := by
  let P := (PPExpr.atom (K := K) j).add (PPExpr.atom k)
  change V.toThresholdRank.dim P = _
  have : IsEmpty P.γ := by change IsEmpty (Empty ⊕ Empty); infer_instance
  rw [V.toThresholdRank.dim_of_isEmpty_constraints P]
  change V.rank (colSub P.P) (fun s => labOf C (P.lab s)) = _
  have hc : colSub P.P = Sum.elim (fun _ : Unit => ⊤) (fun _ : Unit => ⊤) := by
    funext s
    cases s <;> exact congrFun (colSub_one (K := K)) ()
  have hl : (fun s => labOf C (P.lab s)) =
      Sum.elim (fun _ : Unit => j) (fun _ : Unit => k) := by
    funext s
    cases s <;> rfl
  rw [hc, hl]

/-- **The expression of the whole space has dimension one.** -/
theorem dim_top : V.toDimCalculus.dim (PPExpr.top : PPExpr K (Y × ℝ) Unit) = 1 := by
  change V.toThresholdRank.dim PPExpr.top = _
  rw [V.toThresholdRank.dim_of_isEmpty_constraints]
  change V.rank (colSub (1 : Matrix Unit Unit K)) (fun _ => labOf C none) = _
  rw [colSub_one, show (fun _ : Unit => labOf C none) = fun _ => (C.tip, 1) from rfl,
    V.rank_tip _ zero_lt_one, iSup_const, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unit, Nat.cast_one]

end Cslib.SubspaceExpr.AdditiveSupplierValue
