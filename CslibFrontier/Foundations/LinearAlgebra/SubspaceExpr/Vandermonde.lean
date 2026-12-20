/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spanning by Vandermonde columns

The first square block is invertible, so the column subspaces of a rectangular
Vandermonde matrix span the ambient space when the parameters are distinct.

## Main results

* `Cslib.SubspaceExpr.iSup_colSub_transpose_rectVandermonde` gives the spanning statement.
-/

public section

namespace Cslib.SubspaceExpr

/-- **The columns of a Vandermonde matrix with distinct parameters span the space** when there
are at least as many columns as rows. The rows of the original matrix become the
columns of its transpose. -/
theorem iSup_colSub_transpose_rectVandermonde {K : Type*} [Field K] {N b : ℕ} (t : Fin N → K)
    (ht : Function.Injective t) (hb : b ≤ N) :
    ⨆ i, AdditiveSupplierValue.colSub (Matrix.rectVandermonde t 1 b).transpose i = ⊤ := by
  let e := Fin.castLEEmb hb
  let M := (Matrix.vandermonde fun i : Fin b => t (e i)).transpose
  have hd : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (ht.comp e.injective)
  have htop := (Matrix.linearIndependent_cols_of_det_ne_zero hd).span_eq_top_of_card_eq_finrank'
    (by simp)
  rw [Submodule.span_range_eq_iSup] at htop
  refine eq_top_iff.mpr (htop ▸ iSup_le fun i => le_iSup_of_le (e i) (le_of_eq ?_))
  refine congrArg (fun v => K ∙ v) (funext fun r => ?_)
  simp [M, Matrix.rectVandermonde_apply]

end Cslib.SubspaceExpr
