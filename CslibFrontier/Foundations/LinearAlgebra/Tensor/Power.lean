/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: tensor powers)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic

/-!
# Sums and products of exponents of tensor powers

The tensor power `Cslib.Tensor.tpow` is indexed by functions on `Fin d`. Adding exponents splits
the index functions along `Fin.appendEquiv`, and multiplying exponents curries them along
`finProdFinEquiv`, so both laws of exponents hold up to reindexing all three legs by the same
equivalence.

## Main results

* `Cslib.Tensor.tpow_add`: `tpow (m + n) T` is a reindexing of `tpow m T ⊗ tpow n T`.
* `Cslib.Tensor.exists_reindex_tpow_mul`: `tpow m (tpow n T)` is a reindexing of
  `tpow (m * n) T`.
-/

public section

namespace Cslib.Tensor

variable {R X Y Z : Type*} [CommMonoid R]

/-- `tpow (m + n) T` is `tpow m T ⊗ tpow n T`, reindexed by appending index functions. -/
theorem tpow_add (m n : ℕ) (T : Tensor R X Y Z) :
    tpow (m + n) T = reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (Fin.appendEquiv m n)
      (tprod (tpow m T) (tpow n T)) := by
  funext x y z
  exact Fin.prod_univ_add _

/-- `tpow m (tpow n T)` is `tpow (m * n) T`, reindexed on each leg by currying index functions
along `finProdFinEquiv`. -/
theorem exists_reindex_tpow_mul (m n : ℕ) (T : Tensor R X Y Z) :
    ∃ (e₁ : (Fin (m * n) → X) ≃ (Fin m → Fin n → X))
      (e₂ : (Fin (m * n) → Y) ≃ (Fin m → Fin n → Y))
      (e₃ : (Fin (m * n) → Z) ≃ (Fin m → Fin n → Z)),
      tpow m (tpow n T) = reindex e₁ e₂ e₃ (tpow (m * n) T) := by
  refine ⟨(Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry _ _ X),
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ Y),
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Z)).trans (Equiv.curry _ _ Z), ?_⟩
  funext x y z
  simp only [tpow_apply, reindex_apply]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

end Cslib.Tensor
