/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Large-Support Vectors in Finite-Dimensional Coordinate Subspaces

Proves `Cslib.ForMathlib.Submodule.exists_mem_card_support_ge_finrank`: over any field `K`, every
subspace `W ≤ (Fin k → K)` contains a vector whose support has cardinality at least
`Module.finrank K W`.
-/

public section

namespace Cslib.ForMathlib.Submodule

/-- Every `K`-subspace `W ≤ (Fin k → K)` over a field `K` contains a vector whose support size is
at least `Module.finrank K W` (via pivot coordinates). -/
theorem exists_mem_card_support_ge_finrank {K : Type*} [Field K] [DecidableEq K] {k : ℕ}
    (W : Submodule K (Fin k → K)) :
    ∃ u ∈ W, Module.finrank K W ≤ (Finset.univ.filter fun i : Fin k => u i ≠ 0).card := by
  let ev (i : Fin k) : Module.Dual K W := (LinearMap.proj i).comp W.subtype
  obtain ⟨ι, f, hf, hspan, hli⟩ := exists_linearIndependent' K ev
  let : Fintype ι := Fintype.ofInjective f hf
  let T : W →ₗ[K] (ι → K) := LinearMap.pi fun j => ev (f j)
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw => by
    have hle : Submodule.span K (Set.range (ev ∘ f)) ≤ LinearMap.ker (Module.Dual.eval K W w) :=
      Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact congrFun hw j
    exact Subtype.ext <| funext fun i => hle (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
  have hcard : Fintype.card ι = Module.finrank K W := le_antisymm
    (by simpa [Subspace.dual_finrank_eq] using hli.fintype_card_le_finrank)
    (by simpa using LinearMap.finrank_le_finrank_of_injective hT_inj)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa using hcard.symm)).mp hT_inj 1
  refine ⟨u.val, u.property, ?_⟩
  rw [← hcard, ← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hf]
  exact Finset.card_le_card fun i hi => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp [show u.val (f j) = 1 from congrFun hu j]

end Cslib.ForMathlib.Submodule

end
