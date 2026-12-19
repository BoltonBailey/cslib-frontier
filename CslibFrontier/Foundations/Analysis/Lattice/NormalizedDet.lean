/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Normalized determinants of lattices

For a `ℤ`-submodule `U` of a real inner product space `E`, the *determinant* `det(U)`
(`ZLattice.latticeDet`) is the volume of `(span U) / U`: the square root of the determinant of
the Gram matrix of a `ℤ`-basis of `U` (and `0` when `U` has no finite `ℤ`-basis). Its
*normalized determinant* is `nd(U) = det(U) ^ (1 / rk U)` (`ZLattice.normalizedDet`), and the
*minimum normalized determinant* `nd_min(L)` (`ZLattice.minNormalizedDet`) is the infimum of
`nd(U)` over the nonzero sublattices `U` of `L`, of all ranks (Definition 1.1(a) of the fourth
paper of `anthropics/formal-math/lattices`, *Public-key encryption from GapSVP within Õ(n),
classically*; `τ(L)` in Dadush's notation).

The determinant does not depend on the chosen basis (`ZLattice.latticeDet_eq_sqrt_det_gram`),
equals the product of the Gram–Schmidt norms of any ordered `ℤ`-basis
(`ZLattice.latticeDet_eq_prod_norm_gramSchmidt`), and agrees with Mathlib's covolume on full-rank
discrete lattices (`ZLattice.latticeDet_eq_covolume`). On rank-one sublattices `ℤ ∙ v`,
`nd(ℤ ∙ v) = ‖v‖` (`ZLattice.normalizedDet_span_singleton`).

This file develops the main structural bounds of Lemma 2.4 of the fourth paper:

* **Lemma 2.4(a)**: Minkowski's bounds `λ₁(L) / √(rk L) ≤ nd_min(L) ≤ λ₁(L)`
  (`ZLattice.minimum_div_sqrt_finrank_le_minNormalizedDet`, `ZLattice.minNormalizedDet_le_minimum`)
  and monotonicity `nd_min(L) ≤ nd_min(P L)` under any norm-nondecreasing linear map `P`
  (`Pᵀ P ⪰ I`, `ZLattice.minNormalizedDet_le_minNormalizedDet_map`).
* **Lemma 2.4(c)**: for a full-rank discrete lattice `Γ` and any sublattice `V ≤ Γ*`,
  `det(Γ ∩ (span ℝ V)ᗮ) ≤ det Γ · det V` (`ZLattice.latticeDet_inf_orthogonal_le_mul`), hence a
  full-rank semistable lattice (`nd_min Γ = nd Γ`) has semistable dual with
  `nd_min(Γ*) = (nd Γ)⁻¹` (`ZLattice.minNormalizedDet_dualSubmodule_eq_inv`).
* **Lemma 2.4(d)** (basis-independent half): for any ordered `ℤ`-basis `b : Fin r → L`,
  `⨅ i, ‖gramSchmidt ℝ b i‖ ≤ nd_min(L)` (`ZLattice.iInf_norm_gramSchmidt_le_minNormalizedDet`).
  The `3/4`-LLL-reduced companion bounds (`ZLattice.rpow_mul_minNormalizedDet_le_norm_gramSchmidt`
  and `ZLattice.norm_zero_le_mul_minNormalizedDet`) live downstream in
  `CslibFrontier.Algorithms.LatticeReduction.NormalizedDet`.

## Main definitions

* `ZLattice.latticeDet`: the determinant `det(U)` of a `ℤ`-submodule.
* `ZLattice.normalizedDet`: the normalized determinant `nd(U) = det(U) ^ (1 / rk U)`.
* `ZLattice.minNormalizedDet`: the minimum normalized determinant `nd_min(L)`.

## Main results

* `ZLattice.normalizedDet_pow_finrank`: power-rank recovery `nd(U) ^ rk U = det(U)`.
* `ZLattice.latticeDet_eq_sqrt_det_gram`: `det(U)` is computed by any `ℤ`-basis.
* `ZLattice.latticeDet_eq_prod_norm_gramSchmidt`: `det(U) = ∏ i, ‖gramSchmidt ℝ b i‖`.
* `ZLattice.latticeDet_eq_covolume`: `det(L)` is the covolume of a full-rank discrete lattice.
* `ZLattice.latticeDet_dualSubmodule` and `ZLattice.normalizedDet_dualSubmodule`: determinant and
  normalized determinant invert under the inner-product dual.
* `ZLattice.normalizedDet_span_singleton`: `nd(ℤ ∙ v) = ‖v‖` for `v ≠ 0`.
* `ZLattice.minimum_le_sqrt_mul_normalizedDet`: Minkowski's bound `λ₁(U) ≤ √(rk U) · nd(U)`.
* `ZLattice.minNormalizedDet_le_minimum`, `ZLattice.minimum_div_sqrt_finrank_le_minNormalizedDet`,
  and `ZLattice.minNormalizedDet_le_minNormalizedDet_map`: Lemma 2.4(a).
* `ZLattice.finrank_inf_orthogonal_add`, `ZLattice.latticeDet_inf_orthogonal_le_mul`, and
  `ZLattice.minNormalizedDet_dualSubmodule_eq_inv`: Lemma 2.4(c) for full-rank lattices.
* `ZLattice.exists_prod_norm_gramSchmidt_le_latticeDet` and
  `ZLattice.iInf_norm_gramSchmidt_le_minNormalizedDet`: basis-independent part of Lemma 2.4(d).
* `Cslib.ForMathlib.ZLattice.finrank_eq_finrank_span`,
  `Cslib.ForMathlib.ZLattice.linearIndependent_coe_of_discrete`,
  `Cslib.ForMathlib.ZLattice.span_int_eq_of_basis`,
  `Cslib.ForMathlib.ZLattice.exists_eq_span_singleton_of_finrank_eq_one`, and
  `Cslib.ForMathlib.ZLattice.finrank_inf_singleton_eq_one`: `finrank`, `span`, and rank-1
  structure results.
* `Cslib.ForMathlib.ZLattice.finrank_smul`, `Cslib.ForMathlib.ZLattice.latticeDet_smul`,
  `Cslib.ForMathlib.ZLattice.normalizedDet_smul`, `Cslib.ForMathlib.ZLattice.minNormalizedDet_smul`,
  `Cslib.ForMathlib.ZLattice.latticeDet_eq_norm_of_basis_one`, and
  `Cslib.ForMathlib.ZLattice.minNormalizedDet_eq_latticeDet_of_finrank_eq_one`: scaling laws
  and rank-1 determinant identities.
* `Cslib.ForMathlib.ZLattice.latticeDet_map_isometry`,
  `Cslib.ForMathlib.ZLattice.normalizedDet_map_isometry`,
  `Cslib.ForMathlib.ZLattice.minNormalizedDet_map_isometry`,
  `Cslib.ForMathlib.ZLattice.span_inf_span_singleton_eq`,
  `Cslib.ForMathlib.ZLattice.finrank_restrictToSpan`,
  `Cslib.ForMathlib.ZLattice.latticeDet_restrictToSpan`,
  `Cslib.ForMathlib.ZLattice.normalizedDet_restrictToSpan`,
  `Cslib.ForMathlib.ZLattice.minNormalizedDet_restrictToSpan`, and
  `Cslib.ForMathlib.ZLattice.lattice_toMatrix_det_eq_latticeDet`: linear-isometry,
  `restrictToSpan`, and orthonormal-basis coordinate-matrix determinant invariance.
* `Cslib.ForMathlib.ZLattice.latticeDet_mul_le_latticeDet_of_duality`,
  `Cslib.ForMathlib.ZLattice.le_normalizedDet_of_corank`, and
  `Cslib.ForMathlib.ZLattice.minNormalizedDet_eq_minimum_of_finrank_eq_two_lt`: duality transfer
  (`det Γ * c^k ≤ det U` and `nd Γ ≤ nd U`) and rank-2 minimum attainment.

## Scope

Lemma 2.4(b) (tensor products of lattices) and the `2^{O(n)}` deterministic `1.01 λ₁` algorithm
of Lemma 2.5 (deduced from Micciancio–Voulgaris) are not formalized here; the `3/4`-LLL-reduced
companion bounds live in `CslibFrontier.Algorithms.LatticeReduction.NormalizedDet`. Lemma 2.4(c)
is stated for full-rank discrete lattices using Mathlib's `LinearMap.BilinForm.dualSubmodule`;
lower-rank sublattices reduce to this case inside their real span.

## References

* The fourth paper of the `anthropics/formal-math/lattices` collection, *Public-key encryption
  from GapSVP within Õ(n), classically* (Definition 1.1(a) and Lemma 2.4, pp. 1 and 9), and its
  Lean statements
  [P04.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P04.lean)
  (Apache-2.0); the definitions here are restated on this library's lattice API, and the proofs are
  new.
-/

public section

open Module MeasureTheory InnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

open Classical in
/-- The determinant `det(U)` of a `ℤ`-submodule `U`: the volume of `(span U) / U`, the square root
of the determinant of the Gram matrix of a `ℤ`-basis of `U`. It is `0` when `U` has no finite
`ℤ`-basis. -/
noncomputable def latticeDet (U : Submodule ℤ E) : ℝ :=
  if h : Module.Free ℤ U ∧ Module.Finite ℤ U then
    haveI := h.1
    haveI := h.2
    √(Matrix.gram ℝ fun i => ((Module.finBasis ℤ U i : U) : E)).det
  else 0

/-- The normalized determinant `nd(U) = det(U) ^ (1 / rk U)` of a `ℤ`-submodule `U`. At
`finrank ℤ U = 0`, Lean's `0⁻¹ = 0` and `x ^ 0 = 1` conventions yield `normalizedDet ⊥ = 1` and
also `normalizedDet U = 1` for infinite-rank submodules (where `latticeDet U = 0` and
`finrank ℤ U = 0`); theorems relying on rank positivity require `U ≠ ⊥` (or `[Nontrivial E]`). -/
noncomputable def normalizedDet (U : Submodule ℤ E) : ℝ :=
  latticeDet U ^ ((finrank ℤ U : ℝ)⁻¹)

/-- Definitional equation for `ZLattice.normalizedDet`. -/
theorem normalizedDet_eq (U : Submodule ℤ E) :
    normalizedDet U = latticeDet U ^ ((finrank ℤ U : ℝ)⁻¹) := by
  rw [normalizedDet]

/-- The minimum normalized determinant `nd_min(L)`: the infimum of `nd(U)` over the nonzero
`ℤ`-submodules `U ≤ L`, of all ranks. -/
noncomputable def minNormalizedDet (L : Submodule ℤ E) : ℝ :=
  sInf (normalizedDet '' {U | U ≤ L ∧ U ≠ ⊥})

/-- Definitional equation for `ZLattice.minNormalizedDet`. -/
theorem minNormalizedDet_eq (L : Submodule ℤ E) :
    minNormalizedDet L = sInf (normalizedDet '' {U | U ≤ L ∧ U ≠ ⊥}) := by
  rw [minNormalizedDet]

/-! ### Basic properties -/

theorem latticeDet_nonneg (U : Submodule ℤ E) : 0 ≤ latticeDet U := by
  unfold latticeDet
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem normalizedDet_nonneg (U : Submodule ℤ E) : 0 ≤ normalizedDet U :=
  Real.rpow_nonneg (latticeDet_nonneg U) _

/-- Raising `nd(U)` to the rank of `U` recovers `det(U)` when `rk U > 0`. -/
theorem normalizedDet_pow_finrank {U : Submodule ℤ E} (hU : 0 < finrank ℤ U) :
    normalizedDet U ^ finrank ℤ U = latticeDet U := by
  rw [normalizedDet, ← Real.rpow_natCast, ← Real.rpow_mul (latticeDet_nonneg U),
    inv_mul_cancel₀ (by exact_mod_cast hU.ne'), Real.rpow_one]

private theorem bddBelow_normalizedDet_image (L : Submodule ℤ E) :
    BddBelow (normalizedDet '' {U | U ≤ L ∧ U ≠ ⊥}) :=
  ⟨0, fun _ ⟨U, _, h⟩ => h ▸ normalizedDet_nonneg U⟩

theorem minNormalizedDet_nonneg (L : Submodule ℤ E) : 0 ≤ minNormalizedDet L :=
  Real.sInf_nonneg fun _ ⟨U, _, h⟩ => h ▸ normalizedDet_nonneg U

/-- `nd_min(L)` is at most the normalized determinant of every nonzero sublattice of `L`. -/
theorem minNormalizedDet_le_normalizedDet {L U : Submodule ℤ E} (hU : U ≤ L) (h0 : U ≠ ⊥) :
    minNormalizedDet L ≤ normalizedDet U :=
  csInf_le (bddBelow_normalizedDet_image L) ⟨U, ⟨hU, h0⟩, rfl⟩

/-- A lower bound for the normalized determinants of all nonzero sublattices bounds `nd_min`. -/
theorem le_minNormalizedDet_iff {L : Submodule ℤ E} (hL : L ≠ ⊥) {r : ℝ} :
    r ≤ minNormalizedDet L ↔ ∀ U ≤ L, U ≠ ⊥ → r ≤ normalizedDet U := by
  rw [minNormalizedDet, le_csInf_iff (bddBelow_normalizedDet_image L) ⟨_, L, ⟨le_rfl, hL⟩, rfl⟩]
  exact ⟨fun h U hU h0 => h _ ⟨U, ⟨hU, h0⟩, rfl⟩, fun h _ ⟨U, ⟨hU, h0⟩, hEq⟩ => hEq ▸ h U hU h0⟩

/-- Passing to a nonzero sublattice cannot decrease `nd_min`. -/
theorem minNormalizedDet_anti {L U : Submodule ℤ E} (hU : U ≤ L) (h0 : U ≠ ⊥) :
    minNormalizedDet L ≤ minNormalizedDet U :=
  (le_minNormalizedDet_iff h0).mpr fun _ hW hW0 =>
    minNormalizedDet_le_normalizedDet (hW.trans hU) hW0

/-! ### Basis independence and Gram–Schmidt determinant -/

private theorem gram_basis_le_eq {V U : Submodule ℤ E} {n : ℕ} (hVU : V ≤ U)
    (bU : Basis (Fin n) ℤ U) (bV : Basis (Fin n) ℤ V) :
    Matrix.gram ℝ (fun i => (bV i : E)) =
      Matrix.transpose ((Int.castRingHom ℝ).mapMatrix
          (bU.toMatrix fun j => ⟨(bV j : E), hVU (bV j).property⟩)) *
        Matrix.gram ℝ (fun i => (bU i : E)) *
        (Int.castRingHom ℝ).mapMatrix
          (bU.toMatrix fun j => ⟨(bV j : E), hVU (bV j).property⟩) := by
  let bV_in_U : Fin n → U := fun j => ⟨(bV j : E), hVU (bV j).property⟩
  let A := (Int.castRingHom ℝ).mapMatrix (bU.toMatrix bV_in_U)
  have hb : (fun i => (bV i : E)) = fun j => ∑ k, A k j • (bU k : E) := funext fun j => by
    calc (bV j : E) = U.subtype (∑ k, bU.toMatrix bV_in_U k j • bU k) :=
          congrArg U.subtype (bU.sum_toMatrix_smul_self bV_in_U j).symm
      _ = ∑ k, A k j • (bU k : E) := by
          simp only [map_sum, map_smul, Submodule.coe_subtype, A, RingHom.mapMatrix_apply,
            Matrix.map_apply, Int.coe_castRingHom, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hb]
  simpa only [A, RingHom.mapMatrix_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Cslib.ForMathlib.Matrix.gram_linearCombination (fun k => (bU k : E)) A

private theorem det_gram_basis_eq {U : Submodule ℤ E} {n : ℕ} (b b₀ : Basis (Fin n) ℤ U) :
    (Matrix.gram ℝ (fun i => (b₀ i : E))).det = (Matrix.gram ℝ (fun i => (b i : E))).det := by
  have hunit : IsUnit (b.toMatrix b₀).det :=
    Matrix.isUnit_det_of_left_inverse (b₀.toMatrix_mul_toMatrix_flip b)
  have hsq : ((b.toMatrix b₀).det : ℝ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  rw [gram_basis_le_eq le_rfl b b₀, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det (Int.castRingHom ℝ)]
  simp only [Int.coe_castRingHom]
  linear_combination (Matrix.gram ℝ (fun i => (b i : E))).det * hsq

/-- The determinant of a `ℤ`-submodule is computed by any of its `ℤ`-bases. -/
theorem latticeDet_eq_sqrt_det_gram {U : Submodule ℤ E} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ U) : latticeDet U = √(Matrix.gram ℝ fun i => (b i : E)).det := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have e : ι ≃ Fin (finrank ℤ U) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  have hgram : Matrix.gram ℝ (fun i => (b i : E)) =
      (Matrix.gram ℝ fun i => ((b.reindex e) i : E)).submatrix e e := by
    ext i j
    simp [Matrix.gram_apply, Basis.reindex_apply]
  rw [latticeDet, dite_eq_left ⟨inferInstance, inferInstance⟩, hgram,
    Matrix.det_submatrix_equiv_self, det_gram_basis_eq (b.reindex e) (Module.finBasis ℤ U)]

/-- The determinant of a `ℤ`-submodule is the product of the Gram–Schmidt norms of any ordered
`ℤ`-basis. -/
theorem latticeDet_eq_prod_norm_gramSchmidt {U : Submodule ℤ E} {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (b : Basis ι ℤ U) :
    latticeDet U = ∏ i, ‖gramSchmidt ℝ (fun j => (b j : E)) i‖ := by
  rw [latticeDet_eq_sqrt_det_gram b, det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]

private theorem span_real_eq_span_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Submodule ℤ E} {r : ℕ} (b : Basis (Fin r) ℤ U) :
    Submodule.span ℝ (U : Set E) = Submodule.span ℝ (Set.range fun j => (b j : E)) := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv => ?_)
    (Submodule.span_mono (Set.range_subset_iff.mpr fun j => (b j).property))
  have hval : v = ∑ j, ((b.repr ⟨v, hv⟩ j : ℤ) : ℝ) • (b j : E) := by
    calc v = U.subtype (∑ j, b.repr ⟨v, hv⟩ j • b j) :=
          congrArg U.subtype (b.sum_repr ⟨v, hv⟩).symm
      _ = ∑ j, ((b.repr ⟨v, hv⟩ j : ℤ) : ℝ) • (b j : E) := by
          simp only [map_sum, map_smul, Submodule.coe_subtype, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hval]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-! ### Rank-one sublattices -/

/-- The normalized determinant of the rank-one sublattice `ℤ ∙ v` is `‖v‖`. -/
theorem normalizedDet_span_singleton {v : E} (hv : v ≠ 0) :
    normalizedDet (Submodule.span ℤ {v}) = ‖v‖ := by
  have : Module.IsTorsionFree ℤ E := .trans_faithfulSMul ℤ ℝ E
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => v) := linearIndependent_unique_iff.mpr hv
  have hrange : Set.range (fun _ : Fin 1 => v) = {v} := Set.range_const
  let b : Basis (Fin 1) ℤ (Submodule.span ℤ {v}) :=
    (Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [hrange]))
  have hb (i : Fin 1) : (b i : E) = v := by simp [b]
  have hrank : finrank ℤ (Submodule.span ℤ {v}) = 1 := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  rw [normalizedDet, latticeDet_eq_sqrt_det_gram b, hrank, Nat.cast_one, inv_one, Real.rpow_one,
    Matrix.det_fin_one, Matrix.gram_apply, hb, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

/-! ### Comparison with Mathlib's covolume and dual lattices -/

/-- If every nonzero vector of `M` is at least as long as some nonzero vector of `L`, then
`λ₁(L) ≤ λ₁(M)`. -/
private theorem minimum_le_minimum {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {L : Submodule ℤ E₁} {M : Submodule ℤ E₂} (hM : M ≠ ⊥)
    (h : ∀ w ∈ M, w ≠ 0 → ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ≤ ‖w‖) : minimum L ≤ minimum M :=
  (le_minimum_iff hM).mpr fun w hw hw0 =>
    let ⟨_, hv, hv0, hle⟩ := h w hw hw0
    (minimum_le_norm hv hv0).trans hle

/-- The upper bound of Lemma 2.4(a): `nd_min(L) ≤ λ₁(L)`, attained on rank-one sublattices. -/
theorem minNormalizedDet_le_minimum {L : Submodule ℤ E} (hL : L ≠ ⊥) :
    minNormalizedDet L ≤ minimum L :=
  (le_minimum_iff hL).mpr fun v hv hv0 =>
    (minNormalizedDet_le_normalizedDet ((Submodule.span_singleton_le_iff_mem v L).mpr hv)
      (by simpa using hv0)).trans_eq (normalizedDet_span_singleton hv0)

variable [FiniteDimensional ℝ E]

/-- For a full-rank discrete lattice, the determinant is Mathlib's covolume. -/
theorem latticeDet_eq_covolume [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : latticeDet L = covolume L := by
  let b := Module.finBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ
  let idx : Fin (finrank ℝ E) ≃ Fin (finrank ℤ L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq_card_basis bR, Fintype.card_fin])
  let e : OrthonormalBasis (Fin (finrank ℤ L)) ℝ E := (stdOrthonormalBasis ℝ E).reindex idx
  have hv : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 :=
    (measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)).trans <| by
      simpa only [measureReal_def, e.coe_toBasis, ENNReal.toReal_one] using
        congrArg ENNReal.toReal e.volume_parallelepiped
  have hbR : (fun i => (b i : E)) = bR := funext fun i => (b.ofZLatticeBasis_apply ℝ L i).symm
  rw [covolume_eq_det_mul_measureReal L volume b e.toBasis, hv, mul_one,
    latticeDet_eq_sqrt_det_gram b, hbR, Matrix.gram_eq_conjTranspose_mul e, Matrix.det_mul,
    Matrix.det_conjTranspose, star_trivial, ← sq, Real.sqrt_sq_eq_abs, Basis.det_apply]
  congr 2
  ext i j
  simp [Basis.toMatrix_apply, ← hbR]

/-- The determinant of the inner-product dual of a full-rank discrete lattice is the reciprocal of
the determinant. -/
theorem latticeDet_dualSubmodule (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    latticeDet (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) = (latticeDet L)⁻¹ := by
  borelize E
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :=
    discreteTopology_dualSubmodule L
  have : IsZLattice ℝ (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :=
    isZLattice_dualSubmodule L
  rw [latticeDet_eq_covolume, latticeDet_eq_covolume, covolume_dualSubmodule]

/-- The normalized determinant of the inner-product dual of a full-rank discrete lattice is the
reciprocal of the normalized determinant. -/
theorem normalizedDet_dualSubmodule [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    normalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) = (normalizedDet L)⁻¹ := by
  set D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have hn : 0 < finrank ℝ E := finrank_pos
  have h1 : normalizedDet D ^ finrank ℝ E = ((normalizedDet L)⁻¹) ^ finrank ℝ E := by
    rw [inv_pow, ← ZLattice.rank ℝ L, normalizedDet_pow_finrank (ZLattice.rank ℝ L ▸ hn),
      ZLattice.rank ℝ L, ← ZLattice.rank ℝ D, normalizedDet_pow_finrank (ZLattice.rank ℝ D ▸ hn),
      latticeDet_dualSubmodule]
  exact (pow_left_inj₀ (normalizedDet_nonneg D) (inv_nonneg.mpr (normalizedDet_nonneg L))
    hn.ne').mp h1

/-! ### Minkowski's bound for sublattices -/

/-- Minkowski's first theorem in an arbitrary finite-dimensional real inner product space of
dimension `n ≥ 1`: `λ₁(L) ≤ √n · det(L)^{1/n}` for a full-rank discrete lattice. -/
private theorem minimum_le_sqrt_mul_latticeDet_rpow [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    minimum L ≤ √(finrank ℝ E) * latticeDet L ^ ((finrank ℝ E : ℝ)⁻¹) := by
  borelize E
  let f : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    (stdOrthonormalBasis ℝ E).repr.symm.toContinuousLinearEquiv
  have hf : MeasurePreserving f volume volume :=
    (stdOrthonormalBasis ℝ E).repr.symm.measurePreserving
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, finrank_pos⟩⟩
  have hL : L ≠ ⊥ := ZLattice.ne_bot L
  have hL' : ZLattice.comap ℝ L f.toLinearMap ≠ ⊥ := ZLattice.ne_bot _
  have hmin : minimum (ZLattice.comap ℝ L f.toLinearMap) = minimum L := by
    refine le_antisymm (minimum_le_minimum hL fun v hv hv0 => ⟨f.symm v, ?_, ?_, ?_⟩)
      (minimum_le_minimum hL' fun x hx hx0 => ⟨f x, hx, by simpa using hx0, by simp [f]⟩)
    · simpa [ZLattice.comap] using hv
    · simpa using hv0
    · simp [f]
  have h := minimum_le_sqrt_mul_covolume_rpow (ZLattice.comap ℝ L f.toLinearMap)
  rw [covolume_comap L volume volume hf, hmin, Fintype.card_fin] at h
  rwa [latticeDet_eq_covolume]

/-- A sublattice viewed as a full-rank lattice inside its real span. -/
private abbrev inSpan (U : Submodule ℤ E) : Submodule ℤ (Submodule.span ℝ (U : Set E)) :=
  U.comap ((Submodule.span ℝ (U : Set E)).subtype.restrictScalars ℤ)

omit [FiniteDimensional ℝ E] in
private theorem discreteTopology_inSpan (U : Submodule ℤ E) [DiscreteTopology U] :
    DiscreteTopology (inSpan U) :=
  DiscreteTopology.of_continuous_injective
    (f := fun x : inSpan U => (⟨x.val.val, x.property⟩ : U)) (by fun_prop)
    fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

omit [FiniteDimensional ℝ E] in
private theorem isZLattice_inSpan (U : Submodule ℤ E) [DiscreteTopology (inSpan U)] :
    IsZLattice ℝ (inSpan U) :=
  ⟨by simp [inSpan]⟩

/-- The `ℤ`-linear identification of `U` with its copy inside its real span. -/
private def equivInSpan (U : Submodule ℤ E) : U ≃ₗ[ℤ] inSpan U where
  toFun x := ⟨⟨x, Submodule.subset_span x.property⟩, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end ZLattice

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section FiniteAmbient

variable [FiniteDimensional ℝ E]

/-- The `ℤ`-rank of a discrete `ℤ`-submodule equals the `ℝ`-dimension of its real span. -/
theorem finrank_eq_finrank_span (U : Submodule ℤ E) [DiscreteTopology U] :
    finrank ℤ U = finrank ℝ (Submodule.span ℝ (U : Set E)) := by
  have hs : DiscreteTopology (Submodule.span ℤ (U : Set E)) := by rwa [Submodule.span_eq]
  have h := (Real.finrank_eq_int_finrank_of_discrete hs).symm
  rw [Set.finrank, Set.finrank] at h
  exact (LinearEquiv.ofEq _ _ (Submodule.span_eq U)).finrank_eq.symm.trans h

/-- Every nonzero discrete `ℤ`-submodule has positive `ℤ`-rank. -/
theorem finrank_pos_of_ne_bot {U : Submodule ℤ E} [DiscreteTopology U] (hU : U ≠ ⊥) :
    0 < finrank ℤ U :=
  (Module.finrank_pos_iff_of_free ℤ U).mpr (Submodule.nontrivial_iff_ne_bot.mpr hU)

/-- A `ℤ`-submodule `U` equals the `ℤ`-span of any `ℤ`-basis `b` of `U`. -/
theorem span_int_eq_of_basis {E' ι : Type*} [AddCommGroup E'] {U : Submodule ℤ E'}
    (b : Basis ι ℤ U) :
    Submodule.span ℤ (Set.range fun j => (b j : E')) = U := by
  change Submodule.span ℤ (Set.range (U.subtype ∘ b)) = U
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Every discrete rank-1 `ℤ`-submodule is spanned by a single nonzero vector. -/
theorem exists_eq_span_singleton_of_finrank_eq_one {U : Submodule ℤ E} [DiscreteTopology U]
    (hU : finrank ℤ U = 1) : ∃ v : E, v ≠ 0 ∧ U = Submodule.span ℤ {v} := by
  let b : Basis (Fin 1) ℤ U := (Module.finBasis ℤ U).reindex (finCongr hU)
  refine ⟨(b 0 : E), fun h => b.ne_zero 0 (Subtype.ext h), le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (b 0).property)⟩
  intro x hx
  have hsum := congrArg U.subtype (b.sum_repr ⟨x, hx⟩).symm
  simp only [Fin.sum_univ_one, map_zsmul, Submodule.coe_subtype] at hsum
  exact Submodule.mem_span_singleton.mpr ⟨b.repr ⟨x, hx⟩ 0, hsum.symm⟩

end FiniteAmbient

/-- Any finite `ℤ`-basis of a discrete `ℤ`-submodule is `ℝ`-linearly independent. -/
theorem linearIndependent_coe_of_discrete {U : Submodule ℤ E} [DiscreteTopology U] {r : ℕ}
    (b : Basis (Fin r) ℤ U) : LinearIndependent ℝ fun i => (b i : E) := by
  let V := Submodule.span ℝ (U : Set E)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun j => (b j : E))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ V :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ (span_real_eq_span_basis b).symm)
  have : DiscreteTopology (restrictToSpan U) := discreteTopology_restrictToSpan U
  have : IsZLattice ℝ (restrictToSpan U) := isZLattice_restrictToSpan U
  let e : U ≃ₗ[ℤ] restrictToSpan U :=
    { toFun := fun x => ⟨⟨x, Submodule.subset_span x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrank_V : finrank ℤ U = finrank ℝ V := by
    have h := finrank_eq_finrank_span (restrictToSpan U)
    rw [IsZLattice.span_top (K := ℝ) (L := restrictToSpan U), finrank_top] at h
    exact e.finrank_eq.trans h
  let f' : Fin r → V := fun i => ⟨(b i : E), Submodule.subset_span (b i).property⟩
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range f') := by
    have hmap : (Submodule.span ℝ (Set.range f')).map V.subtype =
        (⊤ : Submodule ℝ V).map V.subtype := by
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact (span_real_eq_span_basis b).symm
    exact (Submodule.map_injective_of_injective V.injective_subtype hmap).ge
  have hcard : Fintype.card (Fin r) = finrank ℝ V := by
    rw [Fintype.card_fin, ← hrank_V, Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard).map' V.subtype
    (Submodule.ker_subtype V)

end

/-- For a rank-`1` submodule, `normalizedDet` coincides with `latticeDet`. -/
theorem normalizedDet_eq_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Submodule ℤ E} (hU : finrank ℤ U = 1) :
    normalizedDet U = latticeDet U := by
  have h := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)
  simp only [hU, pow_one] at h
  exact h

end Cslib.ForMathlib.ZLattice

open Cslib.ForMathlib.ZLattice
  (finrank_eq_finrank_span finrank_pos_of_ne_bot
    exists_eq_span_singleton_of_finrank_eq_one normalizedDet_eq_of_finrank_eq_one)

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem latticeDet_inSpan (U : Submodule ℤ E) [DiscreteTopology U] :
    latticeDet (inSpan U) = latticeDet U := by
  have : DiscreteTopology (inSpan U) := discreteTopology_inSpan U
  have : IsZLattice ℝ (inSpan U) := isZLattice_inSpan U
  let b := Module.finBasis ℤ (inSpan U)
  rw [latticeDet_eq_sqrt_det_gram b, latticeDet_eq_sqrt_det_gram (b.map (equivInSpan U).symm)]
  congr 2

/-- Every discrete `ℤ`-submodule of a finite-dimensional real inner product space is free and of
finite rank, and has positive determinant. -/
theorem latticeDet_pos (U : Submodule ℤ E) [DiscreteTopology U] : 0 < latticeDet U := by
  borelize ↥(Submodule.span ℝ (U : Set E))
  have : DiscreteTopology (inSpan U) := discreteTopology_inSpan U
  have : IsZLattice ℝ (inSpan U) := isZLattice_inSpan U
  rw [← latticeDet_inSpan U, latticeDet_eq_covolume]
  exact covolume_pos (inSpan U) volume

/-- Every nonzero discrete `ℤ`-submodule has positive normalized determinant. -/
theorem normalizedDet_pos {U : Submodule ℤ E} [DiscreteTopology U] (hU : U ≠ ⊥) :
    0 < normalizedDet U := by
  have _ := finrank_pos_of_ne_bot hU
  exact Real.rpow_pos_of_pos (latticeDet_pos U) _

/-- Minkowski's bound for sublattices: every nonzero discrete `ℤ`-submodule `U` satisfies
`λ₁(U) ≤ √(rk U) · nd(U)`. -/
theorem minimum_le_sqrt_mul_normalizedDet {U : Submodule ℤ E} [DiscreteTopology U] (hU : U ≠ ⊥) :
    minimum U ≤ √(finrank ℤ U) * normalizedDet U := by
  set V := Submodule.span ℝ (U : Set E)
  have : DiscreteTopology (inSpan U) := discreteTopology_inSpan U
  have : IsZLattice ℝ (inSpan U) := isZLattice_inSpan U
  have : Nontrivial V := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨⟨⟨u, Submodule.subset_span hu⟩, 0, by simpa using hu0⟩⟩
  have hrank : finrank ℤ U = finrank ℝ V :=
    (equivInSpan U).finrank_eq.trans (ZLattice.rank ℝ (inSpan U))
  have hU' : inSpan U ≠ ⊥ := ZLattice.ne_bot _
  have hmin : minimum (inSpan U) = minimum U := by
    refine le_antisymm (minimum_le_minimum hU fun u hu hu0 =>
        ⟨⟨u, Submodule.subset_span hu⟩, hu, by simpa using hu0, le_rfl⟩)
      (minimum_le_minimum hU' fun x hx hx0 => ⟨x, hx, by simpa using hx0, le_rfl⟩)
  have h := minimum_le_sqrt_mul_latticeDet_rpow (inSpan U)
  rwa [hmin, latticeDet_inSpan U, ← hrank] at h

/-! ### The lower bound of Lemma 2.4(a) -/

/-- The lower bound of Lemma 2.4(a) for an arbitrary nonzero discrete lattice `L`:
`λ₁(L) / √(rk L) ≤ nd_min(L)`. -/
theorem minimum_div_sqrt_finrank_le_minNormalizedDet {L : Submodule ℤ E} [DiscreteTopology L]
    (hL : L ≠ ⊥) : minimum L / √(finrank ℤ L) ≤ minNormalizedDet L := by
  have hn : 0 < √(finrank ℤ L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast finrank_pos_of_ne_bot hL)
  refine (le_minNormalizedDet_iff hL).mpr fun U hU h0 => ?_
  have : DiscreteTopology U := DiscreteTopology.of_subset ‹DiscreteTopology L› hU
  have hrank : finrank ℤ U ≤ finrank ℤ L := by
    rw [finrank_eq_finrank_span U, finrank_eq_finrank_span L]
    exact Submodule.finrank_mono (Submodule.span_mono hU)
  rw [div_le_iff₀ hn]
  calc minimum L ≤ minimum U := (le_minimum_iff h0).mpr fun u hu hu0 => minimum_le_norm (hU hu) hu0
    _ ≤ √(finrank ℤ U) * normalizedDet U := minimum_le_sqrt_mul_normalizedDet h0
    _ ≤ √(finrank ℤ L) * normalizedDet U := by
        gcongr
        exact normalizedDet_nonneg U
    _ = normalizedDet U * √(finrank ℤ L) := mul_comm _ _

/-- `nd_min(L) > 0` for every nonzero discrete lattice. -/
theorem minNormalizedDet_pos {L : Submodule ℤ E} [DiscreteTopology L] (hL : L ≠ ⊥) :
    0 < minNormalizedDet L :=
  (div_pos (minimum_pos hL)
    (Real.sqrt_pos.mpr (by exact_mod_cast finrank_pos_of_ne_bot hL))).trans_le
    (minimum_div_sqrt_finrank_le_minNormalizedDet hL)

/-! ### Norm-nondecreasing linear maps (Lemma 2.4(a), second part) -/

section LinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
private noncomputable def equivMapOfNormLe (U : Submodule ℤ E) (P : E →ₗ[ℝ] F)
    (hP : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖x‖ ≤ ‖P x‖) :
    U ≃ₗ[ℤ] U.map (P.restrictScalars ℤ) :=
  LinearEquiv.ofBijective ((P.restrictScalars ℤ).submoduleMap U)
    ⟨fun x y h => by
       have h0 : P ((x : E) - (y : E)) = 0 := by
         rw [map_sub, sub_eq_zero]
         exact congrArg Subtype.val h
       have hmem : (x : E) - (y : E) ∈ Submodule.span ℝ (U : Set E) :=
         Submodule.sub_mem _ (Submodule.subset_span x.property) (Submodule.subset_span y.property)
       exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
         (le_antisymm (by simpa [h0] using hP _ hmem) (norm_nonneg _)))),
     fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem one_le_det_gram_of_norm_le {r : ℕ} {e : Fin r → E} {S : Submodule ℝ E}
    (he : Orthonormal ℝ e) (heS : ∀ i, e i ∈ S)
    (P : E →ₗ[ℝ] F) (hP : ∀ x ∈ S, ‖x‖ ≤ ‖P x‖) :
    1 ≤ (Matrix.gram ℝ fun i => P (e i)).det := by
  set M := Matrix.gram ℝ (fun i => P (e i))
  have hM : M.IsHermitian := Matrix.isHermitian_gram ℝ _
  rw [hM.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ => ?_
  set v := hM.eigenvectorBasis i
  set x : E := ∑ j, v j • e j
  have hxS : x ∈ S := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (heS j)
  have hx : ‖x‖ ^ 2 = 1 := by
    have hv : ∑ j, v j * v j = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 i
      rw [← sq_eq_one_iff.mpr (Or.inl h1), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [v, sq]
    rw [← real_inner_self_eq_norm_sq, ← hv]
    simp only [x, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hPx : ‖P x‖ ^ 2 = hM.eigenvalues i := by
    rw [hM.eigenvalues_eq i, RCLike.re_to_real, dotProduct, ← real_inner_self_eq_norm_sq]
    simp only [x, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mulVec, dotProduct, Matrix.gram_apply, star_trivial,
      Finset.mul_sum, Pi.star_apply, M]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [real_inner_comm]
      dsimp only [v]
      ring
  have hle : ‖x‖ ^ 2 ≤ ‖P x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hP x hxS) 2
  linarith

omit [FiniteDimensional ℝ E] in
/-- A linear map that is norm-nondecreasing on `span ℝ U` does not decrease the determinant of a
`ℤ`-submodule `U`. -/
theorem latticeDet_le_latticeDet_map (U : Submodule ℤ E) (P : E →ₗ[ℝ] F)
    (hP : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖x‖ ≤ ‖P x‖) :
    latticeDet U ≤ latticeDet (U.map (P.restrictScalars ℤ)) := by
  by_cases hU : Module.Free ℤ U ∧ Module.Finite ℤ U
  · have : Module.Free ℤ U := hU.1
    have : Module.Finite ℤ U := hU.2
    set r := finrank ℤ U
    let bU : Basis (Fin r) ℤ U := Module.finBasis ℤ U
    by_cases hli : LinearIndependent ℝ (fun j => (bU j : E))
    · set V := Submodule.span ℝ (U : Set E)
      let bV : Basis (Fin r) ℝ V :=
        (Basis.span hli).map (LinearEquiv.ofEq _ _ (span_real_eq_span_basis bU).symm)
      have : FiniteDimensional ℝ V := Module.Finite.of_basis bV
      have hdim : finrank ℝ V = r := (finrank_eq_card_basis bV).trans (Fintype.card_fin r)
      let bPU : Basis (Fin r) ℤ (U.map (P.restrictScalars ℤ)) := bU.map (equivMapOfNormLe U P hP)
      let e : OrthonormalBasis (Fin r) ℝ V :=
        (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
      let A : Matrix (Fin r) (Fin r) ℝ :=
        Matrix.of fun k j => ⟪e k, (⟨(bU j : E), Submodule.subset_span (bU j).property⟩ : V)⟫_ℝ
      have hbU (j : Fin r) : (bU j : E) = ∑ k, A k j • (e k : E) := by
        have h := congrArg V.subtype
          (e.sum_repr' (⟨(bU j : E), Submodule.subset_span (bU j).property⟩ : V)).symm
        simpa only [map_sum, map_smul, Submodule.coe_subtype, A, Matrix.of_apply] using h
      have hbPU (j : Fin r) : (bPU j : F) = ∑ k, A k j • P (e k : E) := by
        have h : (bPU j : F) = P (bU j : E) := rfl
        rw [h, hbU j, map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul P _ _
      have he : Orthonormal ℝ (fun i : Fin r => (e i : E)) := by
        simpa [orthonormal_iff_ite] using orthonormal_iff_ite.mp e.orthonormal
      have hgramE : Matrix.gram ℝ (fun i : Fin r => (e i : E)) = 1 := by
        ext i j
        simp [Matrix.gram_apply, Matrix.one_apply, orthonormal_iff_ite.mp he]
      have hgramU : Matrix.gram ℝ (fun j => (bU j : E)) =
          A.transpose * Matrix.gram ℝ (fun i => (e i : E)) * A := by
        rw [funext hbU, Cslib.ForMathlib.Matrix.gram_linearCombination,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hgramPU : Matrix.gram ℝ (fun j => (bPU j : F)) =
          A.transpose * Matrix.gram ℝ (fun i => P (e i : E)) * A := by
        rw [funext hbPU, Cslib.ForMathlib.Matrix.gram_linearCombination,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [latticeDet_eq_sqrt_det_gram bU, latticeDet_eq_sqrt_det_gram bPU,
        hgramU, hgramPU, hgramE, Matrix.mul_one,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← sq]
      have hM := one_le_det_gram_of_norm_le he (fun i => (e i).property) P hP
      refine Real.sqrt_le_sqrt ?_
      calc A.det ^ 2 = A.det ^ 2 * 1 := (mul_one _).symm
        _ ≤ A.det ^ 2 * (Matrix.gram ℝ fun i => P (e i : E)).det :=
            mul_le_mul_of_nonneg_left hM (sq_nonneg _)
        _ = A.det * (Matrix.gram ℝ fun i => P (e i : E)).det * A.det := by ring
    · rw [latticeDet_eq_sqrt_det_gram bU,
        not_not.mp (mt Matrix.det_gram_ne_zero_iff_linearIndependent.mp hli), Real.sqrt_zero]
      exact latticeDet_nonneg _
  · simp only [latticeDet, hU, ↓reduceDIte]
    exact latticeDet_nonneg _

omit [FiniteDimensional ℝ E] in
/-- A linear map that is norm-nondecreasing on `span ℝ U` does not decrease the normalized
determinant of a `ℤ`-submodule `U`. -/
theorem normalizedDet_le_normalizedDet_map (U : Submodule ℤ E)
    (P : E →ₗ[ℝ] F) (hP : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖x‖ ≤ ‖P x‖) :
    normalizedDet U ≤ normalizedDet (U.map (P.restrictScalars ℤ)) := by
  have hrank : finrank ℤ (U.map (P.restrictScalars ℤ)) = finrank ℤ U :=
    (equivMapOfNormLe U P hP).symm.finrank_eq
  rw [normalizedDet, normalizedDet, hrank]
  exact Real.rpow_le_rpow (latticeDet_nonneg U) (latticeDet_le_latticeDet_map U P hP)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [FiniteDimensional ℝ E] in
/-- Second part of Lemma 2.4(a): a linear map that is norm-nondecreasing on `span ℝ L` does not
decrease `nd_min` of a nonzero `ℤ`-submodule `L`. -/
theorem minNormalizedDet_le_minNormalizedDet_map {L : Submodule ℤ E}
    (hL : L ≠ ⊥) (P : E →ₗ[ℝ] F) (hP : ∀ x ∈ Submodule.span ℝ (L : Set E), ‖x‖ ≤ ‖P x‖) :
    minNormalizedDet L ≤ minNormalizedDet (L.map (P.restrictScalars ℤ)) := by
  have hPL : L.map (P.restrictScalars ℤ) ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    intro h
    have hmem : P v = 0 := (Submodule.mem_bot ℤ).mp (h ▸ Submodule.mem_map_of_mem hv)
    exact hv0 (norm_eq_zero.mp (le_antisymm (by simpa [hmem] using hP v (Submodule.subset_span hv))
      (norm_nonneg v)))
  refine (le_minNormalizedDet_iff hPL).mpr fun W hW hW0 => ?_
  set U := L ⊓ W.comap (P.restrictScalars ℤ)
  have hU_le : U ≤ L := inf_le_left
  have hU_map : U.map (P.restrictScalars ℤ) = W := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨u, ⟨-, huW⟩, rfl⟩
      exact huW
    · obtain ⟨u, huL, rfl⟩ := hW hw
      exact ⟨u, ⟨huL, hw⟩, rfl⟩
  have hU0 : U ≠ ⊥ := fun h => hW0 (by rw [← hU_map, h, Submodule.map_bot])
  have hPU : ∀ x ∈ Submodule.span ℝ (U : Set E), ‖x‖ ≤ ‖P x‖ :=
    fun x hx => hP x (Submodule.span_mono hU_le hx)
  calc minNormalizedDet L ≤ normalizedDet U := minNormalizedDet_le_normalizedDet hU_le hU0
    _ ≤ normalizedDet (U.map (P.restrictScalars ℤ)) := normalizedDet_le_normalizedDet_map U P hPU
    _ = normalizedDet W := by rw [hU_map]

end LinearMap

/-! ### Dual of a semistable lattice (Lemma 2.4(c)) -/

omit [FiniteDimensional ℝ E] in
private theorem det_ne_zero_of_linearIndependent {r : ℕ} {M : Type*} [AddCommGroup M]
    (A : Matrix (Fin r) (Fin r) ℤ) {f : Fin r → M} (hf : LinearIndependent ℤ f)
    (hcol : ∀ v : Fin r → ℤ, A.mulVec v = 0 → ∑ j, v j • f j = 0) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv0 (funext fun j => (Fintype.linearIndependent_iff.mp hf) v (hcol v hAv) j)

omit [FiniteDimensional ℝ E] in
/-- A full-rank submodule of a `ℤ`-submodule has determinant at least that of the ambient
submodule. -/
theorem latticeDet_le_of_le_of_finrank_eq {U V : Submodule ℤ E}
    (hVU : V ≤ U) (hrk : finrank ℤ V = finrank ℤ U) : latticeDet U ≤ latticeDet V := by
  by_cases hU : Module.Free ℤ U ∧ Module.Finite ℤ U
  · have : Module.Free ℤ U := hU.1
    have : Module.Finite ℤ U := hU.2
    have : Module.IsTorsionFree ℤ E := .trans_faithfulSMul ℤ ℝ E
    have : Module.Finite ℤ V :=
      Module.Finite.of_injective (Submodule.inclusion hVU) (Submodule.inclusion_injective hVU)
    have : Module.Free ℤ V := Module.free_of_finite_type_torsion_free'
    set r := finrank ℤ U
    let bU : Basis (Fin r) ℤ U := Module.finBasis ℤ U
    let bV : Basis (Fin r) ℤ V := (Module.finBasis ℤ V).reindex (finCongr hrk)
    let bV_in_U : Fin r → U := fun j => ⟨(bV j : E), hVU (bV j).property⟩
    let A : Matrix (Fin r) (Fin r) ℤ := bU.toMatrix bV_in_U
    have hdet0 : A.det ≠ 0 :=
      det_ne_zero_of_linearIndependent A bV.linearIndependent fun c hAc => by
      apply Subtype.ext
      have h1 : (∑ j, c j • bV_in_U j : U) = 0 := by
        apply bU.equivFun.injective
        ext i
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          map_zero, Pi.zero_apply, Basis.equivFun_apply]
        have hi := congrFun hAc i
        simp only [A, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, Pi.zero_apply] at hi
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans hi
      simpa [Submodule.coe_sum, bV_in_U] using congrArg Subtype.val h1
    have hsq : (1 : ℝ) ≤ (A.det : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast Int.one_le_abs hdet0
      rw [← sq_abs (A.det : ℝ)]
      exact one_le_pow₀ h1
    rw [latticeDet_eq_sqrt_det_gram bU, latticeDet_eq_sqrt_det_gram bV,
      gram_basis_le_eq hVU bU bV, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      ← RingHom.map_det (Int.castRingHom ℝ)]
    simp only [Int.coe_castRingHom]
    refine Real.sqrt_le_sqrt ?_
    calc (Matrix.gram ℝ fun i => (bU i : E)).det
        = (Matrix.gram ℝ fun i => (bU i : E)).det * 1 := (mul_one _).symm
      _ ≤ (Matrix.gram ℝ fun i => (bU i : E)).det * (A.det : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))
      _ = (A.det : ℝ) * (Matrix.gram ℝ fun i => (bU i : E)).det * (A.det : ℝ) := by ring
  · simp only [latticeDet, hU, ↓reduceDIte]
    exact latticeDet_nonneg V

private theorem sqrt_det_gram_mul_eq_abs_det_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = finrank ℝ E) (f g : ι → E) :
    √(Matrix.gram ℝ f).det * √(Matrix.gram ℝ g).det =
      |(Matrix.of fun i j => ⟪f i, g j⟫_ℝ).det| := by
  let e : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard]))
  have hmul (u v : ι → E) :
      Matrix.transpose (Matrix.of fun p i => ⟪e p, u i⟫_ℝ) *
        (Matrix.of fun p j => ⟪e p, v j⟫_ℝ) = Matrix.of fun i j => ⟪u i, v j⟫_ℝ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← e.repr.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ => by
      simp [Matrix.transpose_apply, Matrix.of_apply, e.repr_apply_apply, mul_comm]
  have hdiag (u : ι → E) : √(Matrix.gram ℝ u).det = |(Matrix.of fun p i => ⟪e p, u i⟫_ℝ).det| := by
    rw [show Matrix.gram ℝ u = _ from (hmul u u).symm, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Real.sqrt_sq_eq_abs]
  rw [hdiag f, hdiag g, ← abs_mul, ← Matrix.det_transpose, ← Matrix.det_mul, hmul f g]

/-- The `ℤ`-linear pairing of `Γ` against a `ℤ`-basis `bV` of a sublattice `V ≤ Γ*`. -/
private noncomputable def dualPairing {Γ V : Submodule ℤ E} {j : ℕ}
    (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) (bV : Basis (Fin j) ℤ V) :
    Γ →ₗ[ℤ] (Fin j → ℤ) :=
  LinearMap.pi fun a =>
    LinearMap.BilinForm.dualSubmoduleToDual (innerₗ E) Γ ⟨(bV a : E), hV (bV a).property⟩

omit [FiniteDimensional ℝ E] in
private theorem ker_dualPairing {Γ V : Submodule ℤ E} {j : ℕ}
    (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) (bV : Basis (Fin j) ℤ V) :
    LinearMap.ker (dualPairing hV bV) =
      (Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ).comap Γ.subtype := by
  have hspan := span_real_eq_span_basis bV
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.restrictScalars_mem, hx, true_and, Submodule.mem_orthogonal, hspan]
  constructor
  · intro hφ y hy
    refine Submodule.span_induction (fun _ ⟨a, ha⟩ => ?_) (inner_zero_left x)
      (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
      (fun _ _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hy
    have h0 : dualPairing hV bV ⟨x, hx⟩ a = 0 := congrFun hφ a
    simp only [dualPairing, LinearMap.pi_apply,
      LinearMap.BilinForm.dualSubmoduleToDual_apply_apply] at h0
    have hspec := LinearMap.BilinForm.dualSubmodulePairing_spec (B := innerₗ E)
      ⟨(bV a : E), hV (bV a).property⟩ ⟨x, hx⟩
    rw [← ha]
    simpa [h0] using hspec.symm
  · intro horth
    ext a
    have hspec := LinearMap.BilinForm.dualSubmodulePairing_spec (B := innerₗ E)
      ⟨(bV a : E), hV (bV a).property⟩ ⟨x, hx⟩
    have h0 : ⟪(bV a : E), x⟫_ℝ = 0 := horth (bV a : E) (Submodule.subset_span ⟨a, rfl⟩)
    simp only [dualPairing, LinearMap.pi_apply,
      LinearMap.BilinForm.dualSubmoduleToDual_apply_apply, Pi.zero_apply]
    have : ((LinearMap.BilinForm.dualSubmodulePairing (innerₗ E)
        ⟨(bV a : E), hV (bV a).property⟩ ⟨x, hx⟩ : ℤ) : ℝ) = 0 := by
      simpa [h0] using hspec
    exact_mod_cast this

omit [FiniteDimensional ℝ E] in
private noncomputable def kerDualPairingEquiv {Γ V : Submodule ℤ E} {j : ℕ}
    (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) (bV : Basis (Fin j) ℤ V) :
    LinearMap.ker (dualPairing hV bV) ≃ₗ[ℤ]
      (Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ : Submodule ℤ E) :=
  (LinearEquiv.ofEq _ _ (ker_dualPairing hV bV)).trans
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [FiniteDimensional ℝ E] in
private noncomputable def splitDualEquiv {Γ V : Submodule ℤ E} {j : ℕ}
    (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) (bV : Basis (Fin j) ℤ V)
    (s : LinearMap.range (dualPairing hV bV) →ₗ[ℤ] Γ)
    (hs : ∀ y, dualPairing hV bV (s y) = y.val) :
    ((Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ : Submodule ℤ E) ×
      LinearMap.range (dualPairing hV bV)) ≃ₗ[ℤ] Γ where
  toFun p := ⟨(p.1 : E), p.1.property.1⟩ + s p.2
  invFun x :=
    (⟨((x - s ((dualPairing hV bV).rangeRestrict x) : Γ) : E), by
        have hmem : x - s ((dualPairing hV bV).rangeRestrict x) ∈
            LinearMap.ker (dualPairing hV bV) := by
          simp [LinearMap.mem_ker, hs]
        rwa [ker_dualPairing hV bV] at hmem⟩,
      (dualPairing hV bV).rangeRestrict x)
  map_add' p q := Subtype.ext (by
    change (p.1 : E) + (q.1 : E) + (s (p.2 + q.2) : E) =
      (p.1 : E) + (s p.2 : E) + ((q.1 : E) + (s q.2 : E))
    rw [map_add, Submodule.coe_add]
    abel)
  map_smul' c p := Subtype.ext (by
    change c • (p.1 : E) + (s (c • p.2) : E) = c • ((p.1 : E) + (s p.2 : E))
    rw [map_smul, SetLike.val_smul, smul_add])
  left_inv := fun ⟨w, y⟩ => by
    have hw : dualPairing hV bV ⟨(w : E), w.property.1⟩ = 0 := by
      rw [← LinearMap.mem_ker, ker_dualPairing hV bV]
      exact w.property
    have hrr : (dualPairing hV bV).rangeRestrict (⟨(w : E), w.property.1⟩ + s y) = y :=
      Subtype.ext (by simp [hw, hs])
    refine Prod.ext (Subtype.ext ?_) hrr
    change ((⟨(w : E), w.property.1⟩ + s y - s ((dualPairing hV bV).rangeRestrict _) : Γ) : E) =
      (w : E)
    rw [hrr]
    simp
  right_inv x := Subtype.ext (by
    change (x : E) - (s ((dualPairing hV bV).rangeRestrict x) : E) +
      (s ((dualPairing hV bV).rangeRestrict x) : E) = (x : E)
    abel)

/-- For a full-rank discrete lattice `Γ` and any sublattice `V ≤ Γ*`, the orthogonal section
`Γ ∩ (span ℝ V)ᗮ` has rank `dim E - rk V`. -/
theorem finrank_inf_orthogonal_add {Γ V : Submodule ℤ E} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :
    finrank ℤ (Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ : Submodule ℤ E) +
      finrank ℤ V = finrank ℝ E := by
  set W := Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :=
    discreteTopology_dualSubmodule Γ
  have : DiscreteTopology V := DiscreteTopology.of_subset ‹_› hV
  have : DiscreteTopology W := DiscreteTopology.of_subset ‹DiscreteTopology Γ› inf_le_left
  let bV := Module.finBasis ℤ V
  let φ := dualPairing hV bV
  have hrank_add : finrank ℤ (LinearMap.range φ) + finrank ℤ W = finrank ℝ E := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [(kerDualPairingEquiv hV bV).finrank_eq, ZLattice.rank ℝ Γ] at hq
    rwa [(φ.quotKerEquivRange).finrank_eq] at hq
  have him_le : finrank ℤ (LinearMap.range φ) ≤ finrank ℤ V := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_fin_fun] at hle
  have hWdim := finrank_eq_finrank_span W
  have hVdim := finrank_eq_finrank_span V
  have horth := (Submodule.span ℝ (V : Set E)).finrank_add_finrank_orthogonal
  have hmono : finrank ℝ (Submodule.span ℝ (W : Set E)) ≤
      finrank ℝ (Submodule.span ℝ (V : Set E))ᗮ :=
    Submodule.finrank_mono (Submodule.span_le.mpr fun _ hx => hx.2)
  omega

private theorem exists_split_basis_of_dual {Γ V : Submodule ℤ E} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :
    let W := Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ
    ∃ (bW : Basis (Fin (finrank ℤ W)) ℤ W) (bV : Basis (Fin (finrank ℤ V)) ℤ V)
      (u : Fin (finrank ℤ V) → Γ) (C : Matrix (Fin (finrank ℤ V)) (Fin (finrank ℤ V)) ℤ),
      C.det ≠ 0 ∧
      (∀ a b, ⟪(bV a : E), (u b : E)⟫_ℝ = (C a b : ℝ)) ∧
      ∃ bΓ : Basis (Fin (finrank ℤ W) ⊕ Fin (finrank ℤ V)) ℤ Γ,
        (∀ a, (bΓ (Sum.inl a) : E) = (bW a : E)) ∧
        (∀ b, (bΓ (Sum.inr b) : E) = (u b : E)) := by
  intro W
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :=
    discreteTopology_dualSubmodule Γ
  have : DiscreteTopology V := DiscreteTopology.of_subset ‹_› hV
  have : DiscreteTopology W := DiscreteTopology.of_subset ‹DiscreteTopology Γ› inf_le_left
  let bV := Module.finBasis ℤ V
  let bW := Module.finBasis ℤ W
  let φ := dualPairing hV bV
  have : Module.Finite ℤ (LinearMap.range φ) :=
    Module.Finite.of_surjective φ.rangeRestrict (LinearMap.surjective_rangeRestrict φ)
  have : Module.Free ℤ (LinearMap.range φ) := Module.free_of_finite_type_torsion_free'
  have him_eq : finrank ℤ (LinearMap.range φ) = finrank ℤ V := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [(kerDualPairingEquiv hV bV).finrank_eq, ZLattice.rank ℝ Γ,
      (φ.quotKerEquivRange).finrank_eq] at hq
    have hsum := finrank_inf_orthogonal_add hV
    omega
  let c : Basis (Fin (finrank ℤ V)) ℤ (LinearMap.range φ) :=
    (Module.finBasis ℤ (LinearMap.range φ)).reindex (finCongr him_eq)
  choose u hu using fun b : Fin (finrank ℤ V) => (c b).property
  let s : LinearMap.range φ →ₗ[ℤ] Γ := c.constr ℤ u
  have hs (y : LinearMap.range φ) : φ (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun
      (c.ext fun b => Subtype.ext (by simp [s, hu b]) : φ.rangeRestrict.comp s = LinearMap.id) y)
  let C : Matrix (Fin (finrank ℤ V)) (Fin (finrank ℤ V)) ℤ := Matrix.of fun a b => (c b).val a
  have hCdet : C.det ≠ 0 := det_ne_zero_of_linearIndependent C c.linearIndependent fun v hCv =>
    Subtype.ext <| funext fun a => by
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      have ha := congrFun hCv a
      simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at ha
      exact (Finset.sum_congr rfl fun b _ => mul_comm _ _).trans ha
  have hCu (a b : Fin (finrank ℤ V)) : ⟪(bV a : E), (u b : E)⟫_ℝ = (C a b : ℝ) := by
    have hspec := LinearMap.BilinForm.dualSubmodulePairing_spec (B := innerₗ E)
      ⟨(bV a : E), hV (bV a).property⟩ (u b)
    have hφu : φ (u b) a = C a b := congrFun (hu b) a
    simp only [φ, dualPairing, LinearMap.pi_apply,
      LinearMap.BilinForm.dualSubmoduleToDual_apply_apply] at hφu
    simpa [hφu] using hspec.symm
  exact ⟨bW, bV, u, C, hCdet, hCu, (bW.prod c).map (splitDualEquiv hV bV s hs),
    fun a => by simp [splitDualEquiv],
    fun b => by simp [splitDualEquiv, s, Finsupp.single_apply]⟩

/-- Orthogonal-complement determinant bound (Lemma 2.4(c), equation (2.1) in inequality form):
for a full-rank discrete lattice `Γ` and any sublattice `V ≤ Γ*`,
`det(Γ ∩ (span ℝ V)ᗮ) ≤ det Γ · det V`. -/
theorem latticeDet_inf_orthogonal_le_mul {Γ V : Submodule ℤ E} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (hV : V ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :
    latticeDet (Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ) ≤
      latticeDet Γ * latticeDet V := by
  set W := Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ
  have : DiscreteTopology W := DiscreteTopology.of_subset ‹DiscreteTopology Γ› inf_le_left
  obtain ⟨bW, bV, u, C, hCdet, hCu, bΓ, hbWl, hbWr⟩ := exists_split_basis_of_dual hV
  have horth' (b : Fin (finrank ℤ V)) (a : Fin (finrank ℤ W)) : ⟪(bV b : E), (bW a : E)⟫_ℝ = 0 :=
    (bW a).property.2 (bV b : E) (Submodule.subset_span (bV b).property)
  have horth (a : Fin (finrank ℤ W)) (b : Fin (finrank ℤ V)) : ⟪(bW a : E), (bV b : E)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (horth' b a)
  let f : Fin (finrank ℤ W) ⊕ Fin (finrank ℤ V) → E :=
    Sum.elim (fun a => (bW a : E)) (fun b => (bV b : E))
  have hgram_f : Matrix.gram ℝ f =
      Matrix.fromBlocks (Matrix.gram ℝ fun a => (bW a : E)) 0 0
        (Matrix.gram ℝ fun b => (bV b : E)) := by
    ext (a | a) (b | b) <;> simp [Matrix.gram_apply, f, horth, horth']
  have hinner_fg : (Matrix.of fun p q => ⟪f p, (bΓ q : E)⟫_ℝ) =
      Matrix.fromBlocks (Matrix.gram ℝ fun a => (bW a : E))
        (Matrix.of fun a b => ⟪(bW a : E), (u b : E)⟫_ℝ) 0
        ((Int.castRingHom ℝ).mapMatrix C) := by
    ext (a | a) (b | b) <;> simp [f, hbWl, hbWr, Matrix.gram_apply, hCu, horth']
  have hcard : Fintype.card (Fin (finrank ℤ W) ⊕ Fin (finrank ℤ V)) = finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact finrank_inf_orthogonal_add hV
  have hid := sqrt_det_gram_mul_eq_abs_det_inner hcard f fun k => (bΓ k : E)
  have hWdet0 : 0 ≤ (Matrix.gram ℝ fun a => (bW a : E)).det :=
    Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
  rw [hgram_f, Matrix.det_fromBlocks_zero₂₁, Real.sqrt_mul hWdet0,
    ← latticeDet_eq_sqrt_det_gram bW, ← latticeDet_eq_sqrt_det_gram bV,
    ← latticeDet_eq_sqrt_det_gram bΓ, hinner_fg, Matrix.det_fromBlocks_zero₂₁,
    ← RingHom.map_det (Int.castRingHom ℝ), abs_mul, abs_of_nonneg hWdet0,
    show (Matrix.gram ℝ fun a => (bW a : E)).det = latticeDet W ^ 2 by
      rw [latticeDet_eq_sqrt_det_gram bW, Real.sq_sqrt hWdet0]] at hid
  simp only [Int.coe_castRingHom] at hid
  have hC1 : (1 : ℝ) ≤ |(C.det : ℝ)| := by exact_mod_cast Int.one_le_abs hCdet
  exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (latticeDet W), hid, hC1]) (latticeDet_pos W)

/-- Lemma 2.4(c): if a full-rank discrete lattice `Γ` is semistable (`nd_min Γ = nd Γ`), then
every nonzero sublattice of `Γ*` has normalized determinant at least `(nd Γ)⁻¹`. -/
private theorem inv_normalizedDet_le_minNormalizedDet_dualSubmodule [Nontrivial E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hss : minNormalizedDet Γ = normalizedDet Γ) :
    (normalizedDet Γ)⁻¹ ≤ minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) := by
  set D := LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ
  have : DiscreteTopology D := discreteTopology_dualSubmodule Γ
  have : IsZLattice ℝ D := isZLattice_dualSubmodule Γ
  have hndpos : 0 < normalizedDet Γ := normalizedDet_pos (ZLattice.ne_bot Γ)
  refine (le_minNormalizedDet_iff (ZLattice.ne_bot D)).mpr fun V hV hV0 => ?_
  have : DiscreteTopology V := DiscreteTopology.of_subset ‹DiscreteTopology D› hV
  have hVrk_le : finrank ℤ V ≤ finrank ℝ E := by
    rw [finrank_eq_finrank_span V]
    exact Submodule.finrank_le _
  have hVrk_pos : 0 < finrank ℤ V := finrank_pos_of_ne_bot hV0
  rcases hVrk_le.eq_or_lt with hfull | hlt
  · have hDle : latticeDet D ≤ latticeDet V :=
      latticeDet_le_of_le_of_finrank_eq hV (hfull.trans (ZLattice.rank ℝ D).symm)
    rw [← normalizedDet_dualSubmodule Γ, normalizedDet, normalizedDet,
      ZLattice.rank ℝ D, hfull]
    exact Real.rpow_le_rpow (latticeDet_nonneg D) hDle (inv_nonneg.mpr (Nat.cast_nonneg _))
  · set W := Γ ⊓ (Submodule.span ℝ (V : Set E))ᗮ.restrictScalars ℤ
    have hsum : finrank ℤ W + finrank ℤ V = finrank ℝ E := finrank_inf_orthogonal_add hV
    have hm_pos : 0 < finrank ℤ W := by omega
    have hW0 : W ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hm_pos
      exact hm_pos.false
    have hWle : normalizedDet Γ ≤ normalizedDet W :=
      hss ▸ minNormalizedDet_le_normalizedDet inf_le_left hW0
    have hWpow : normalizedDet Γ ^ finrank ℤ W ≤ latticeDet W :=
      (pow_le_pow_left₀ hndpos.le hWle _).trans_eq (normalizedDet_pow_finrank hm_pos)
    have hΓpow : normalizedDet Γ ^ finrank ℝ E = latticeDet Γ := by
      rw [← ZLattice.rank ℝ Γ]
      exact normalizedDet_pow_finrank (ZLattice.rank ℝ Γ ▸ finrank_pos)
    have hpow_le : (normalizedDet Γ)⁻¹ ^ finrank ℤ V ≤ latticeDet V := by
      have hprod : normalizedDet Γ ^ finrank ℤ W * normalizedDet Γ ^ finrank ℤ V =
          normalizedDet Γ ^ finrank ℝ E := by
        rw [← pow_add, hsum]
      rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hndpos _), mul_comm]
      have hbase : normalizedDet Γ ^ finrank ℤ W * 1 ≤
          normalizedDet Γ ^ finrank ℤ W * (normalizedDet Γ ^ finrank ℤ V * latticeDet V) := by
        rw [mul_one, ← mul_assoc, hprod, hΓpow]
        exact hWpow.trans (latticeDet_inf_orthogonal_le_mul hV)
      exact le_of_mul_le_mul_left hbase (pow_pos hndpos _)
    have hrpow := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hndpos.le) _) hpow_le
      (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℤ V)))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hndpos.le),
      mul_inv_cancel₀ (by exact_mod_cast hVrk_pos.ne'), Real.rpow_one] at hrpow

/-- The inner-product dual of a full-rank semistable lattice is semistable, with
`nd_min(Γ*) = (nd Γ)⁻¹`. -/
theorem minNormalizedDet_dualSubmodule_eq_inv [Nontrivial E] (Γ : Submodule ℤ E)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hss : minNormalizedDet Γ = normalizedDet Γ) :
    minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) = (normalizedDet Γ)⁻¹ := by
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :=
    discreteTopology_dualSubmodule Γ
  have : IsZLattice ℝ (LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ) :=
    isZLattice_dualSubmodule Γ
  exact le_antisymm
    ((minNormalizedDet_le_normalizedDet le_rfl (ZLattice.ne_bot _)).trans_eq
      (normalizedDet_dualSubmodule Γ))
    (inv_normalizedDet_le_minNormalizedDet_dualSubmodule Γ hss)

/-! ### Gram–Schmidt bounds and LLL-reduced bases (Lemma 2.4(d)) -/

/-- Vectors of `M ≤ ℤ^r` vanishing from coordinate `k` onward. -/
private def truncSubmodule {r : ℕ} (M : Submodule ℤ (Fin r → ℤ)) (k : ℕ) :
    Submodule ℤ (Fin r → ℤ) where
  carrier := {x ∈ M | ∀ j : Fin r, k ≤ j.val → x j = 0}
  add_mem' hx hy := ⟨M.add_mem hx.1 hy.1, fun j hj => by simp [hx.2 j hj, hy.2 j hj]⟩
  zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
  smul_mem' c _ hx := ⟨M.smul_mem c hx.1, fun j hj => by simp [hx.2 j hj]⟩

/-- Splitting equivalence `M_k × ℤ ≃ M_{k+1}` given a generator `w ∈ M_{k+1}` whose `k`-th
coordinate `d ≠ 0` divides the `k`-th coordinate of every element of `M_{k+1}`. -/
private def truncSplitEquiv {r : ℕ} (M : Submodule ℤ (Fin r → ℤ)) {k : ℕ} (hk : k < r)
    (w : truncSubmodule M (k + 1)) {d : ℤ} (hd : d ≠ 0) (hw : w.val ⟨k, hk⟩ = d)
    (hdvd : ∀ x : truncSubmodule M (k + 1), d ∣ x.val ⟨k, hk⟩) :
    (truncSubmodule M k × (Fin 1 → ℤ)) ≃ₗ[ℤ] truncSubmodule M (k + 1) where
  toFun p :=
    (⟨p.1.val, p.1.property.1, fun j hj => p.1.property.2 j (by omega)⟩ :
      truncSubmodule M (k + 1)) + p.2 0 • w
  invFun x :=
    (⟨(x - (x.val ⟨k, hk⟩ / d) • w).val, (x - (x.val ⟨k, hk⟩ / d) • w).property.1, fun j hj => by
        rcases eq_or_lt_of_le hj with heq | hlt
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq.symm
          rw [hj_eq]
          change x.val ⟨k, hk⟩ - (x.val ⟨k, hk⟩ / d) * w.val ⟨k, hk⟩ = 0
          rw [hw, Int.ediv_mul_cancel (hdvd x), sub_self]
        · exact (x - (x.val ⟨k, hk⟩ / d) • w).property.2 j (by omega)⟩,
      fun _ => x.val ⟨k, hk⟩ / d)
  map_add' p q := Subtype.ext (funext fun j => by
    change (p.1.val j + q.1.val j) + (p.2 0 + q.2 0) * w.val j =
      (p.1.val j + p.2 0 * w.val j) + (q.1.val j + q.2 0 * w.val j)
    ring)
  map_smul' c p := Subtype.ext (funext fun j => by
    change c * p.1.val j + (c * p.2 0) * w.val j = c * (p.1.val j + p.2 0 * w.val j)
    ring)
  left_inv := fun ⟨y, q⟩ => by
    have hdiv : (y.val ⟨k, hk⟩ + q 0 * w.val ⟨k, hk⟩) / d = q 0 := by
      rw [y.property.2 ⟨k, hk⟩ le_rfl, hw, zero_add, Int.mul_ediv_cancel _ hd]
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (funext fun j => ?_)
    · change (y.val j + q 0 * w.val j) -
        ((y.val ⟨k, hk⟩ + q 0 * w.val ⟨k, hk⟩) / d) * w.val j = y.val j
      rw [hdiv]
      ring
    · change (y.val ⟨k, hk⟩ + q 0 * w.val ⟨k, hk⟩) / d = q j
      rw [hdiv, Subsingleton.elim j 0]
  right_inv x := Subtype.ext (funext fun j => by
    change (x.val j - (x.val ⟨k, hk⟩ / d) * w.val j) + (x.val ⟨k, hk⟩ / d) * w.val j = x.val j
    ring)

private def truncZeroEquiv {r : ℕ} (M : Submodule ℤ (Fin r → ℤ)) :
    (Fin 0 → ℤ) ≃ₗ[ℤ] truncSubmodule M 0 where
  toFun _ := 0
  invFun _ := Fin.elim0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := funext fun i => i.elim0
  right_inv x := Subtype.ext (funext fun j => (x.property.2 j (Nat.zero_le _)).symm)

/-- Every submodule `M ≤ ℤ^r` supported on `< k` admits an upper-triangular `ℤ`-basis with
strictly increasing pivot coordinates. -/
private theorem exists_triangular_int_basis {r : ℕ} (M : Submodule ℤ (Fin r → ℤ)) :
    ∀ k ≤ r, ∃ (m : ℕ) (u : Basis (Fin m) ℤ (truncSubmodule M k)) (ι : Fin m → Fin r),
      StrictMono ι ∧ ∀ s, (ι s).val < k ∧ (u s).val (ι s) ≠ 0 ∧
        ∀ j : Fin r, ι s < j → (u s).val j = 0 := by
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨0, (Pi.basisFun ℤ (Fin 0)).map (truncZeroEquiv M), Fin.elim0,
      fun a => a.elim0, fun s => s.elim0⟩
  | succ k ih =>
    intro hkr
    have hk : k < r := by omega
    obtain ⟨m, u, ι, hmono, hprop⟩ := ih (by omega)
    let φ : truncSubmodule M (k + 1) →ₗ[ℤ] ℤ :=
      { toFun := fun x => x.val ⟨k, hk⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    set d := Submodule.IsPrincipal.generator (LinearMap.range φ)
    have hgen : Submodule.span ℤ {d} = LinearMap.range φ :=
      Submodule.IsPrincipal.span_singleton_generator (LinearMap.range φ)
    by_cases hd : d = 0
    · have hEq : truncSubmodule M k = truncSubmodule M (k + 1) :=
        le_antisymm (fun _ hx => ⟨hx.1, fun j hj => hx.2 j (by omega)⟩) fun x hx =>
          ⟨hx.1, fun j hj => (eq_or_lt_of_le hj).elim
            (fun heq => by
              subst heq
              simpa [hd, φ] using (hgen.symm ▸ ⟨⟨x, hx⟩, rfl⟩ : φ ⟨x, hx⟩ ∈ Submodule.span ℤ {d}))
            (fun hlt => hx.2 j (by omega))⟩
      exact ⟨m, u.map (LinearEquiv.ofEq _ _ hEq), ι, hmono, fun s =>
        ⟨Nat.lt_succ_of_lt (hprop s).1, (hprop s).2.1, (hprop s).2.2⟩⟩
    · obtain ⟨w, hw⟩ : d ∈ LinearMap.range φ := hgen ▸ Submodule.subset_span (Set.mem_singleton d)
      have hdvd (x : truncSubmodule M (k + 1)) : d ∣ x.val ⟨k, hk⟩ :=
        let ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (hgen.symm ▸ ⟨x, rfl⟩)
        ⟨q, hq.symm.trans (mul_comm q d)⟩
      let u' : Basis (Fin (m + 1)) ℤ (truncSubmodule M (k + 1)) :=
        ((u.prod (Pi.basisFun ℤ (Fin 1))).map (truncSplitEquiv M hk w hd hw hdvd)).reindex
          finSumFinEquiv
      let ι' : Fin (m + 1) → Fin r := Fin.snoc ι ⟨k, hk⟩
      have hmono' : StrictMono ι' := fun a b hab => by
        induction b using Fin.lastCases with
        | last =>
          obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hab)
          simpa only [ι', Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def] using (hprop a').1
        | cast b' =>
          obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr (hab.trans (Fin.castSucc_lt_last b')).ne
          simpa only [ι', Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
      refine ⟨m + 1, u', ι', hmono', Fin.lastCases ?_ fun s' => ?_⟩
      · have hlast : (u' (Fin.last m)).val = w.val := by
          simp [u', truncSplitEquiv, finSumFinEquiv_symm_last]
        exact ⟨by simp [ι'],
          by simpa only [ι', Fin.snoc_last, hlast, show w.val ⟨k, hk⟩ = d from hw] using hd,
          fun j hj => hlast ▸ w.property.2 j
            (Nat.succ_le_of_lt (by simpa only [ι', Fin.snoc_last, Fin.lt_def] using hj))⟩
      · have hcast : (u' s'.castSucc).val = (u s').val := by simp [u', truncSplitEquiv]
        exact ⟨by simpa only [ι', Fin.snoc_castSucc] using Nat.lt_succ_of_lt (hprop s').1,
          by simpa [ι', hcast] using (hprop s').2.1,
          fun j hj => by simpa [ι', hcast] using (hprop s').2.2 j (by simpa [ι'] using hj)⟩

omit [FiniteDimensional ℝ E] in
private noncomputable def truncBasisEquiv {L U : Submodule ℤ E} {r : ℕ}
    (b : Basis (Fin r) ℤ L) (hU : U ≤ L) :
    truncSubmodule ((U.comap L.subtype).map b.equivFun.toLinearMap) r ≃ₗ[ℤ] U :=
  have hMr : truncSubmodule ((U.comap L.subtype).map b.equivFun.toLinearMap) r =
      (U.comap L.subtype).map b.equivFun.toLinearMap :=
    le_antisymm (fun _ hx => hx.1) fun _ hx => ⟨hx, fun j hj => absurd j.isLt (by omega)⟩
  (LinearEquiv.ofEq _ _ hMr).trans
    ((Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective
        (U.comap L.subtype)).symm.trans
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hU x.property⟩, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

omit [FiniteDimensional ℝ E] in
/-- For any ordered `ℤ`-basis `b : Fin r → L` and any sublattice `U ≤ L`, there is a strictly
increasing selection of `rk U` Gram–Schmidt norms whose product is at most `det U`. -/
theorem exists_prod_norm_gramSchmidt_le_latticeDet {L U : Submodule ℤ E} {r : ℕ}
    (b : Basis (Fin r) ℤ L) (hU : U ≤ L) :
    ∃ ι : Fin (finrank ℤ U) → Fin r, StrictMono ι ∧
      ∏ s, ‖gramSchmidt ℝ (fun j => (b j : E)) (ι s)‖ ≤ latticeDet U := by
  let M : Submodule ℤ (Fin r → ℤ) := (U.comap L.subtype).map b.equivFun.toLinearMap
  obtain ⟨m, uM, ι, hmono, hprop⟩ := exists_triangular_int_basis M r le_rfl
  let u : Basis (Fin m) ℤ U := uM.map (truncBasisEquiv b hU)
  have hmrk : m = finrank ℤ U := by rw [finrank_eq_card_basis u, Fintype.card_fin]
  have hu_eq (s : Fin m) : (u s : E) = ∑ j, (uM s).val j • (b j : E) := by
    have h1 : b.equivFun ⟨(u s : E), hU (u s).property⟩ = (uM s).val :=
      congrArg Subtype.val ((Submodule.equivMapOfInjective b.equivFun.toLinearMap
        b.equivFun.injective (U.comap L.subtype)).apply_symm_apply
          ⟨(uM s).val, (uM s).property.1⟩)
    have h2 : (⟨(u s : E), hU (u s).property⟩ : L) = ∑ j, (uM s).val j • b j := by
      simpa [← Basis.equivFun_apply, h1] using (b.sum_repr ⟨(u s : E), hU (u s).property⟩).symm
    simpa [Submodule.coe_sum] using congrArg Subtype.val h2
  have hnorm_le (s : Fin m) :
      ‖gramSchmidt ℝ (fun j => (b j : E)) (ι s)‖ ≤ ‖gramSchmidt ℝ (fun t => (u t : E)) s‖ := by
    set f := fun j : Fin r => (b j : E)
    set g := fun t : Fin m => (u t : E)
    have hspan_le : Submodule.span ℝ (g '' Set.Iio s) ≤ Submodule.span ℝ (f '' Set.Iio (ι s)) := by
      refine Submodule.span_le.mpr fun _ ⟨t, hts, ht⟩ => ht ▸ ?_
      rw [show g t = ∑ j, ((uM t).val j : ℝ) • f j by
        simp only [g, f, hu_eq t, ← Int.cast_smul_eq_zsmul ℝ]]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ≤ ι t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, lt_of_le_of_lt hj (hmono hts), rfl⟩)
      · rw [(hprop t).2.2 j (not_le.mp hj), Int.cast_zero, zero_smul]
        exact Submodule.zero_mem _
    have horth : ⟪gramSchmidt ℝ f (ι s), gramSchmidt ℝ g s⟫_ℝ = ⟪gramSchmidt ℝ f (ι s), g s⟫_ℝ :=
      sub_eq_zero.mp <| (inner_sub_right _ _ _).symm.trans <|
        (Submodule.mem_orthogonal' _ _).mp
          (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio ℝ f (ι s)) _
          (hspan_le (gramSchmidt_sub_mem_span_Iio ℝ g s))
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (gramSchmidt ℝ f (ι s)) (gramSchmidt ℝ g s)
    rw [horth, show g s = ∑ j, (uM s).val j • f j from hu_eq s,
      inner_gramSchmidt_sum_zsmul (𝕜 := ℝ) f (uM s).val (hprop s).2.2] at hcs
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_mul, norm_pow, Real.norm_eq_abs, abs_norm]
      at hcs
    have hc1 : (1 : ℝ) ≤ |((uM s).val (ι s) : ℝ)| := by exact_mod_cast Int.one_le_abs (hprop s).2.1
    rcases eq_or_ne (gramSchmidt ℝ f (ι s)) 0 with h0 | h0
    · simp [h0]
    · exact le_of_mul_le_mul_left
        (sq ‖gramSchmidt ℝ f (ι s)‖ ▸ (le_mul_of_one_le_left (sq_nonneg _) hc1).trans hcs)
        (norm_pos_iff.mpr h0)
  let e : Fin (finrank ℤ U) ≃ Fin m := finCongr hmrk.symm
  refine ⟨ι ∘ e, hmono.comp (fun _ _ h => h), ?_⟩
  rw [latticeDet_eq_prod_norm_gramSchmidt u, ← e.prod_comp]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => hnorm_le (e s)

omit [FiniteDimensional ℝ E] in
/-- First part of Lemma 2.4(d) in lower-bound form: if every Gram–Schmidt norm of a `ℤ`-basis `b`
of `L` is at least `c`, then `c ≤ nd_min(L)`. -/
private theorem le_minNormalizedDet_of_le_norm_gramSchmidt {L : Submodule ℤ E} {r : ℕ}
    (b : Basis (Fin r) ℤ L) (hL : L ≠ ⊥) {c : ℝ}
    (h : ∀ i : Fin r, c ≤ ‖gramSchmidt ℝ (fun j => (b j : E)) i‖) :
    c ≤ minNormalizedDet L := by
  by_cases hc : 0 ≤ c
  · have : Module.Free ℤ L := Module.Free.of_basis b
    have : Module.Finite ℤ L := Module.Finite.of_basis b
    have : Module.IsTorsionFree ℤ E := .trans_faithfulSMul ℤ ℝ E
    refine (le_minNormalizedDet_iff hL).mpr fun U hU hU0 => ?_
    have : Module.Finite ℤ U :=
      Module.Finite.of_injective (Submodule.inclusion hU) (Submodule.inclusion_injective hU)
    have : Module.Free ℤ U := Module.free_of_finite_type_torsion_free'
    have hUrk : 0 < finrank ℤ U := by
      by_contra h0
      have hzero : finrank ℤ U = 0 := by omega
      have hsub : Subsingleton U := by
        have hbU := Module.finBasis ℤ U
        rw [hzero] at hbU
        exact hbU.equivFun.toEquiv.subsingleton
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      exact hu0 (congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : U) 0))
    obtain ⟨ι, -, hprod⟩ := exists_prod_norm_gramSchmidt_le_latticeDet b hU
    have hpow : c ^ finrank ℤ U ≤ latticeDet U := by
      calc c ^ finrank ℤ U = ∏ _ : Fin (finrank ℤ U), c := by
            rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ s : Fin (finrank ℤ U), ‖gramSchmidt ℝ (fun j => (b j : E)) (ι s)‖ :=
            Finset.prod_le_prod₀ (fun _ _ => hc) fun s _ => h (ι s)
        _ ≤ latticeDet U := hprod
    have hrpow := Real.rpow_le_rpow (pow_nonneg hc _) hpow
      (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℤ U)))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hc,
      mul_inv_cancel₀ (by exact_mod_cast hUrk.ne'), Real.rpow_one] at hrpow
  · exact (le_of_not_ge hc).trans (minNormalizedDet_nonneg L)

omit [FiniteDimensional ℝ E] in
/-- First part of Lemma 2.4(d): `⨅ i, ‖gramSchmidt ℝ b i‖ ≤ nd_min(L)` for any `ℤ`-basis
`b : Fin r → L` with `r ≥ 1`. -/
theorem iInf_norm_gramSchmidt_le_minNormalizedDet {L : Submodule ℤ E} {r : ℕ} [NeZero r]
    (b : Basis (Fin r) ℤ L) :
    ⨅ i, ‖gramSchmidt ℝ (fun j => (b j : E)) i‖ ≤ minNormalizedDet L := by
  have hL : L ≠ ⊥ := by
    intro h
    have hb0 := b.ne_zero (0 : Fin r)
    exact hb0 (Subtype.ext (by simpa [h] using (b 0).property))
  exact le_minNormalizedDet_of_le_norm_gramSchmidt b hL
    fun i => ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i

/-! ### Concrete `ℤ²` and `ℤ³` witnesses -/

/-- The standard integer lattice `ℤⁿ` (`n ≥ 1`) has `det = nd = nd_min = 1`, and its dual has
`nd_min = 1`. -/
private theorem stdLattice_det_eq_one (n : ℕ) [NeZero n] :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let L := Submodule.span ℤ (Set.range b)
    latticeDet L = 1 ∧ normalizedDet L = 1 ∧ minNormalizedDet L = 1 ∧
      minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ _) L) = 1 := by
  intro b L
  let bZ : Basis (Fin n) ℤ L := Basis.span (b.linearIndependent.restrict_scalars' ℤ)
  have hbZ (i : Fin n) : (bZ i : EuclideanSpace ℝ (Fin n)) = b i :=
    congrArg Subtype.val (Basis.span_apply _ i)
  have horth : Pairwise fun i j : Fin n =>
      ⟪(bZ i : EuclideanSpace ℝ (Fin n)), (bZ j : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
    intro i j hij
    rw [hbZ, hbZ]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij
  have hgs (i : Fin n) : ‖gramSchmidt ℝ (fun j => (bZ j : EuclideanSpace ℝ (Fin n))) i‖ = 1 := by
    rw [gramSchmidt_of_orthogonal ℝ horth]
    change ‖(bZ i : EuclideanSpace ℝ (Fin n))‖ = 1
    rw [hbZ]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  have hdet : latticeDet L = 1 := by
    rw [latticeDet_eq_prod_norm_gramSchmidt bZ]
    simp [hgs]
  have hnd : normalizedDet L = 1 := by
    rw [normalizedDet, hdet, Real.one_rpow]
  have hmin : minNormalizedDet L = 1 :=
    le_antisymm ((minNormalizedDet_le_normalizedDet le_rfl (ZLattice.ne_bot L)).trans_eq hnd)
      ((le_ciInf fun i => (hgs i).ge).trans (iInf_norm_gramSchmidt_le_minNormalizedDet bZ))
  have hdual : minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ _) L) = 1 := by
    rw [minNormalizedDet_dualSubmodule_eq_inv L (hmin.trans hnd.symm), hnd, inv_one]
  exact ⟨hdet, hnd, hmin, hdual⟩

private example :
    let L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    latticeDet L = 1 ∧ normalizedDet L = 1 ∧ minNormalizedDet L = 1 ∧
      minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ _) L) = 1 :=
  stdLattice_det_eq_one 2

private example :
    let L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    latticeDet L = 1 ∧ normalizedDet L = 1 ∧ minNormalizedDet L = 1 ∧
      minNormalizedDet (LinearMap.BilinForm.dualSubmodule (innerₗ _) L) = 1 :=
  stdLattice_det_eq_one 3

/-- A sheared lattice in `ℝ²` generated by `(2, 0)` and `(1, 3)` has `det = 6`, `nd = √6`, and
strictly smaller `nd_min = 2 < nd`. -/
private example :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(2 : ℝ) • e₀, e₀ + (3 : ℝ) • e₁]
    let L := Submodule.span ℤ (Set.range v)
    latticeDet L = 6 ∧ normalizedDet L = √6 ∧ minNormalizedDet L = 2 ∧
      minNormalizedDet L < normalizedDet L := by
  intro e₀ e₁ v L
  have hli : LinearIndependent ℤ v := Fintype.linearIndependent_iff.mpr fun c hc => by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hc
    simp only [Fin.sum_univ_two, v, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.zero_apply, zsmul_eq_mul,
      smul_eq_mul] at h0 h1
    norm_num at h0 h1
    rw [h1, Int.cast_zero, add_zero] at h0
    exact Fin.forall_fin_two.mpr ⟨by exact_mod_cast (show ((c 0 : ℤ) : ℝ) = 0 by linarith), h1⟩
  let bZ : Basis (Fin 2) ℤ L := Basis.span hli
  have hbZ (i : Fin 2) : (bZ i : EuclideanSpace ℝ (Fin 2)) = v i :=
    congrArg Subtype.val (Basis.span_apply hli i)
  have hgs0 : gramSchmidt ℝ (fun j => (bZ j : EuclideanSpace ℝ (Fin 2))) 0 = (2 : ℝ) • e₀ := by
    rw [← bot_eq_zero, gramSchmidt_bot, hbZ]
    rfl
  have hgs1 : gramSchmidt ℝ (fun j => (bZ j : EuclideanSpace ℝ (Fin 2))) 1 = (3 : ℝ) • e₁ := by
    refine (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_).symm
    · have hsub : (3 : ℝ) • e₁ - (bZ 1 : EuclideanSpace ℝ (Fin 2)) =
          (-1 / 2 : ℝ) • (bZ 0 : EuclideanSpace ℝ (Fin 2)) := by
        rw [hbZ 1, hbZ 0]
        ext i
        fin_cases i <;> simp [v, e₀, e₁, EuclideanSpace.single]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
    · refine (Submodule.mem_orthogonal' _ _).mpr fun y hy => Submodule.span_induction
        (fun _ ⟨j, hj, hx⟩ => by
          obtain rfl : j = 0 := by fin_cases j <;> simp_all
          rw [← hx]
          change ⟪(3 : ℝ) • e₁, (bZ 0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0
          rw [hbZ 0]
          simp [v, e₀, e₁, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left])
        (inner_zero_right _) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun _ _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hy
  have hn0 : ‖gramSchmidt ℝ (fun j => (bZ j : EuclideanSpace ℝ (Fin 2))) 0‖ = 2 := by
    norm_num [hgs0, norm_smul, e₀, PiLp.norm_single]
  have hn1 : ‖gramSchmidt ℝ (fun j => (bZ j : EuclideanSpace ℝ (Fin 2))) 1‖ = 3 := by
    norm_num [hgs1, norm_smul, e₁, PiLp.norm_single]
  have hdet : latticeDet L = 6 := by
    norm_num [latticeDet_eq_prod_norm_gramSchmidt bZ, Fin.prod_univ_two, hn0, hn1]
  have hnd : normalizedDet L = √6 := by
    norm_num [normalizedDet, hdet, finrank_eq_card_basis bZ, Real.sqrt_eq_rpow]
  have hv0 : (2 : ℝ) • e₀ ≠ 0 :=
    ne_of_apply_ne (fun x => x 0) (by simp [e₀, EuclideanSpace.single])
  have hmin : minNormalizedDet L = 2 :=
    le_antisymm
      ((minNormalizedDet_le_normalizedDet
          ((Submodule.span_singleton_le_iff_mem ((2 : ℝ) • e₀) L).mpr
            (Submodule.subset_span ⟨0, rfl⟩))
          (by simpa using hv0)).trans_eq (by rw [normalizedDet_span_singleton hv0, ← hgs0, hn0]))
      ((le_ciInf (Fin.forall_fin_two.mpr ⟨hn0.ge, by linarith [hn1]⟩)).trans
        (iInf_norm_gramSchmidt_le_minNormalizedDet bZ))
  refine ⟨hdet, hnd, hmin, ?_⟩
  rw [hmin, hnd, Real.lt_sqrt (by norm_num)]
  norm_num

end ZLattice

namespace Cslib.ForMathlib.ZLattice

section Scaling

open scoped Pointwise

section ModuleScaling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem map_smulOfNeZero_eq (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    L.map ((LinearEquiv.smulOfNeZero ℝ E c hc).toLinearMap.restrictScalars ℤ) = c • L := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, LinearEquiv.smulOfNeZero_apply]

/-- Scaling a `ℤ`-submodule by `c ≠ 0` preserves `ℤ`-rank. -/
theorem finrank_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    finrank ℤ (c • L : Submodule ℤ E) = finrank ℤ L := by
  let φ := (LinearEquiv.smulOfNeZero ℝ E c hc).toLinearMap.restrictScalars ℤ
  rw [← map_smulOfNeZero_eq L hc]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective φ (LinearEquiv.smulOfNeZero ℝ E c hc).injective L).symm

end ModuleScaling

section NormedScaling

/-- For any nonzero element `v₁ ∈ L` of a discrete lattice, `L ⊓ (ℝ ∙ v₁)` has `ℤ`-rank `1`. -/
theorem finrank_inf_singleton_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {v₁ : E} (hv₁_mem : v₁ ∈ L) (hv₁0 : v₁ ≠ 0) :
    finrank ℤ (L ⊓ (ℝ ∙ v₁).restrictScalars ℤ : Submodule ℤ E) = 1 := by
  let K := L ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  let V := ℝ ∙ v₁
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v₁)
  let KV : Submodule ℤ V := K.comap (V.subtype.restrictScalars ℤ)
  let e : K ≃ₗ[ℤ] KV :=
    { toFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology KV := DiscreteTopology.of_continuous_injective
    (f := fun x : KV => (⟨x.val.val, x.property⟩ : K)) (by fun_prop)
    fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  have hne : KV ≠ ⊥ := fun h => hv₁0 <| by
    have hmem : (⟨v₁, Submodule.mem_span_singleton_self v₁⟩ : V) ∈ KV :=
      ⟨hv₁_mem, Submodule.mem_span_singleton_self v₁⟩
    exact congrArg (fun x : V => (x : E)) ((Submodule.mem_bot ℤ).mp (h ▸ hmem))
  have hpos : 0 < finrank ℤ KV := finrank_pos_of_ne_bot hne
  have hle : finrank ℤ KV ≤ 1 := by
    rw [finrank_eq_finrank_span KV]
    exact (Submodule.finrank_le _).trans_eq (finrank_span_singleton hv₁0)
  rw [e.finrank_eq]
  omega

end NormedScaling

section InnerScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The determinant of the zero lattice `⊥` is `1`. -/
@[simp]
theorem latticeDet_bot : latticeDet (⊥ : Submodule ℤ E) = 1 := by
  rw [latticeDet_eq_prod_norm_gramSchmidt (Basis.empty (⊥ : Submodule ℤ E) :
    Basis (Fin 0) ℤ (⊥ : Submodule ℤ E))]
  simp

/-- The determinant of a `ℤ`-submodule vanishes when it is not a finitely generated free
`ℤ`-module. -/
theorem latticeDet_eq_zero_of_not_free_and_finite {U : Submodule ℤ E}
    (h : ¬ (Module.Free ℤ U ∧ Module.Finite ℤ U)) : latticeDet U = 0 := by
  simp [latticeDet, h]

/-- Scaling a `ℤ`-submodule by `c ≠ 0` scales `latticeDet` by `|c| ^ rk L`. -/
theorem latticeDet_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    latticeDet (c • L) = |c| ^ finrank ℤ L * latticeDet L := by
  let φ := LinearEquiv.smulOfNeZero ℝ E c hc
  let e : L ≃ₗ[ℤ] (c • L : Submodule ℤ E) :=
    (Submodule.equivMapOfInjective (φ.toLinearMap.restrictScalars ℤ) φ.injective L).trans
      (LinearEquiv.ofEq _ _ (map_smulOfNeZero_eq L hc))
  by_cases hL : Module.Free ℤ L ∧ Module.Finite ℤ L
  · have : Module.Free ℤ L := hL.1
    have : Module.Finite ℤ L := hL.2
    let b := Module.finBasis ℤ L
    let b' := b.map e
    have hb' : (fun i => (b' i : E)) = fun i => c • (b i : E) := funext fun _ => rfl
    have hgram : Matrix.gram ℝ (fun i => (b' i : E)) =
        c ^ 2 • Matrix.gram ℝ (fun i => (b i : E)) := by
      ext i j
      rw [hb', Matrix.gram_apply, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [latticeDet_eq_sqrt_det_gram b', latticeDet_eq_sqrt_det_gram b, hgram, Matrix.det_smul,
      Fintype.card_fin, Real.sqrt_mul (pow_nonneg (sq_nonneg c) _), ← pow_mul, mul_comm 2,
      pow_mul, Real.sqrt_sq_eq_abs, abs_pow]
  · have hL' : ¬ (Module.Free ℤ (c • L : Submodule ℤ E) ∧
        Module.Finite ℤ (c • L : Submodule ℤ E)) := fun ⟨_, _⟩ =>
      hL ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    rw [latticeDet_eq_zero_of_not_free_and_finite hL',
      latticeDet_eq_zero_of_not_free_and_finite hL, mul_zero]

/-- The minimal normalized determinant of the zero lattice `⊥` is `0`. -/
@[simp]
theorem minNormalizedDet_bot : minNormalizedDet (⊥ : Submodule ℤ E) = 0 := by
  rw [minNormalizedDet_eq]
  simp

private theorem smul_ne_bot {L : Submodule ℤ E} (hL : L ≠ ⊥) {c : ℝ} (hc : c ≠ 0) :
    (c • L : Submodule ℤ E) ≠ ⊥ := fun h => hL <| eq_bot_iff.mpr fun x hx => by
  have hc' : c • x ∈ (⊥ : Submodule ℤ E) :=
    h ▸ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩
  exact (smul_eq_zero.mp ((Submodule.mem_bot ℤ).mp hc')).resolve_left hc

private theorem minNormalizedDet_eq_zero_of_not_discrete {L : Submodule ℤ E}
    (hL : ¬ DiscreteTopology L) : minNormalizedDet L = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (minNormalizedDet_nonneg L)
  rw [zero_add]
  have hnot : ¬ IsOpen ({0} : Set L) := mt discreteTopology_iff_isOpen_singleton_zero.mpr hL
  rw [Metric.isOpen_singleton_iff] at hnot
  push Not at hnot
  obtain ⟨x, hxε, hx0⟩ := hnot ε hε
  have hv0 : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hmem : Submodule.span ℤ {(x : E)} ≤ L :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr x.property
  calc minNormalizedDet L
      ≤ normalizedDet (Submodule.span ℤ {(x : E)}) :=
        minNormalizedDet_le_normalizedDet hmem (by simpa using hv0)
    _ = ‖(x : E)‖ := normalizedDet_span_singleton hv0
    _ ≤ ε := by simpa [dist_zero_right] using hxε.le

variable [FiniteDimensional ℝ E]

/-- Scaling a nonzero discrete lattice by `c ≠ 0` scales `normalizedDet` by `|c|`. -/
theorem normalizedDet_smul (L : Submodule ℤ E) [DiscreteTopology L]
    (hL : L ≠ ⊥) {c : ℝ} (hc : c ≠ 0) :
    normalizedDet (c • L) = |c| * normalizedDet L := by
  have hpos : 0 < finrank ℤ L := finrank_pos_of_ne_bot hL
  have h1 : normalizedDet (c • L) ^ finrank ℤ L = (|c| * normalizedDet L) ^ finrank ℤ L := by
    conv_lhs => rw [← finrank_smul L hc]
    rw [normalizedDet_pow_finrank (U := (c • L : Submodule ℤ E))
        (by rw [finrank_smul L hc]; exact hpos),
      latticeDet_smul L hc, mul_pow, normalizedDet_pow_finrank hpos]
  exact (pow_left_inj₀ (normalizedDet_nonneg _)
    (mul_nonneg (abs_nonneg c) (normalizedDet_nonneg L)) hpos.ne').mp h1

/-- Scaling a `ℤ`-submodule by `c ≠ 0` scales `minNormalizedDet` by `|c|`. -/
theorem minNormalizedDet_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    minNormalizedDet (c • L) = |c| * minNormalizedDet L := by
  have h_ge : ∀ (M : Submodule ℤ E) [DiscreteTopology M] {a : ℝ}, a ≠ 0 →
      |a| * minNormalizedDet M ≤ minNormalizedDet (a • M) := fun M _ a ha => by
    by_cases hM : M = ⊥
    · rw [hM, Submodule.smul_bot', minNormalizedDet_bot, mul_zero]
    have : DiscreteTopology (a • M : Submodule ℤ E) := discreteTopology_smul M a
    refine (le_minNormalizedDet_iff (smul_ne_bot hM ha)).mpr fun V hV hV0 => ?_
    have hinv : a⁻¹ • V ≤ M := by
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using smul_mono_right a⁻¹ hV
    have : DiscreteTopology V := DiscreteTopology.of_subset inferInstance hV
    have hle := (minNormalizedDet_le_normalizedDet hinv (smul_ne_bot hV0 (inv_ne_zero ha))).trans_eq
      (normalizedDet_smul V hV0 (inv_ne_zero ha))
    rw [abs_inv] at hle
    calc |a| * minNormalizedDet M ≤ |a| * (|a|⁻¹ * normalizedDet V) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg a)
      _ = normalizedDet V := by rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
  by_cases hdisc : DiscreteTopology L
  · refine le_antisymm ?_ (h_ge L hc)
    have : DiscreteTopology (c • L : Submodule ℤ E) := discreteTopology_smul L c
    have h2 := h_ge (c • L) (inv_ne_zero hc)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h2
    calc minNormalizedDet (c • L) = |c| * (|c|⁻¹ * minNormalizedDet (c • L)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
      _ ≤ |c| * minNormalizedDet L := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  · have hdisc_c : ¬ DiscreteTopology (c • L : Submodule ℤ E) := fun h => by
      have hinv : c⁻¹ • (c • L : Submodule ℤ E) = L := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hdisc (hinv ▸ discreteTopology_smul (c • L) c⁻¹)
    rw [minNormalizedDet_eq_zero_of_not_discrete hdisc_c,
      minNormalizedDet_eq_zero_of_not_discrete hdisc, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- Determinant of a rank-1 `ℤ`-submodule with `ℤ`-basis `b` equals `‖(b 0 : E)‖`. -/
theorem latticeDet_eq_norm_of_basis_one {U : Submodule ℤ E} (b : Basis (Fin 1) ℤ U) :
    latticeDet U = ‖(b 0 : E)‖ := by
  rw [latticeDet_eq_sqrt_det_gram b, Matrix.det_fin_one, Matrix.gram_apply,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- For any discrete rank-1 lattice `K`, `minNormalizedDet K = latticeDet K`. -/
theorem minNormalizedDet_eq_latticeDet_of_finrank_eq_one {K : Submodule ℤ E}
    [DiscreteTopology K] (hK : finrank ℤ K = 1) :
    minNormalizedDet K = latticeDet K := by
  have hK0 : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  refine le_antisymm ((minNormalizedDet_le_normalizedDet le_rfl hK0).trans_eq
    (normalizedDet_eq_of_finrank_eq_one hK)) ?_
  refine (le_minNormalizedDet_iff hK0).mpr fun U hU hU0 => ?_
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hrkU : finrank ℤ U = 1 := by
    have h1 : finrank ℤ U ≤ 1 := (Submodule.finrank_mono hU).trans_eq hK
    have h0 : 1 ≤ finrank ℤ U := finrank_pos_of_ne_bot hU0
    omega
  rw [normalizedDet_eq_of_finrank_eq_one hrkU]
  exact ZLattice.latticeDet_le_of_le_of_finrank_eq hU (hrkU.trans hK.symm)

/-- Raising `c ≤ normalizedDet S` to `finrank ℤ S` bounds `latticeDet S` for nonzero discrete
`S`. -/
theorem pow_finrank_le_latticeDet {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : S ≠ ⊥) {c : ℝ} (hc : 0 ≤ c) (hnd : c ≤ normalizedDet S) :
    c ^ finrank ℤ S ≤ latticeDet S :=
  (pow_le_pow_left₀ hc hnd _).trans_eq (normalizedDet_pow_finrank (finrank_pos_of_ne_bot hS))

end InnerScaling

end Scaling

section IsometryAndSpan

section ModuleSpan

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Image of `restrictToSpan L` under the span-subtype inclusion recovers `L`. -/
theorem restrictToSpan_map (L : Submodule ℤ E) :
    (restrictToSpan L).map ((Submodule.span ℝ (L : Set E)).subtype.restrictScalars ℤ) = L := by
  ext x; exact ⟨fun ⟨_, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩

/-- `finrank ℤ (restrictToSpan L) = finrank ℤ L`. -/
theorem finrank_restrictToSpan (L : Submodule ℤ E) :
    finrank ℤ (restrictToSpan L) = finrank ℤ L := by
  let φ := (Submodule.span ℝ (L : Set E)).subtype.restrictScalars ℤ
  have h := (Submodule.equivMapOfInjective φ
    (Submodule.span ℝ (L : Set E)).injective_subtype (restrictToSpan L)).finrank_eq
  rwa [restrictToSpan_map L] at h

/-- Real span of `U ⊓ ℝ ∙ v` equals `ℝ ∙ v` whenever a nonzero integer multiple of `v` lies in
`U`. -/
theorem span_inf_span_singleton_eq {U : Submodule ℤ E} {v : E}
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • v ∈ U) :
    Submodule.span ℝ ((U ⊓ (Submodule.span ℝ ({v} : Set E)).restrictScalars ℤ :
      Submodule ℤ E) : Set E) = Submodule.span ℝ ({v} : Set E) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  obtain ⟨m, hm0, hmU⟩ := hv0
  have hm1 : (m : ℝ) • v ∈ (U ⊓ (Submodule.span ℝ ({v} : Set E)).restrictScalars ℤ :
      Submodule ℤ E) := by
    rw [Int.cast_smul_eq_zsmul]
    exact ⟨hmU, Submodule.smul_mem _ m (Submodule.subset_span (Set.mem_singleton _))⟩
  refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  have hv_eq : v = (m : ℝ)⁻¹ • ((m : ℝ) • v) := by
    rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hm0), one_smul]
  have hmem := Submodule.smul_mem _ ((m : ℝ)⁻¹) (Submodule.subset_span (R := ℝ) hm1)
  rwa [← hv_eq] at hmem

end ModuleSpan

section NormedIsometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mapping a `ℤ`-submodule by a linear isometry preserves `ℤ`-rank. -/
theorem finrank_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    finrank ℤ (L.map (f.toLinearMap.restrictScalars ℤ)) = finrank ℤ L :=
  (Submodule.equivMapOfInjective (f.toLinearMap.restrictScalars ℤ) f.injective L).finrank_eq.symm

end NormedIsometry

section InnerIsometry

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Mapping a `ℤ`-submodule by a linear isometry preserves `latticeDet`. -/
theorem latticeDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    latticeDet (L.map (f.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  let e := Submodule.equivMapOfInjective (f.toLinearMap.restrictScalars ℤ) f.injective L
  by_cases hL : Module.Free ℤ L ∧ Module.Finite ℤ L
  · have : Module.Free ℤ L := hL.1
    have : Module.Finite ℤ L := hL.2
    let b := Module.finBasis ℤ L
    let b' := b.map e
    have hgram : Matrix.gram ℝ (fun i => (b' i : F)) = Matrix.gram ℝ (fun i => (b i : E)) := by
      ext i j
      exact f.inner_map_map _ _
    rw [latticeDet_eq_sqrt_det_gram b', latticeDet_eq_sqrt_det_gram b, hgram]
  · have hL' : ¬ (Module.Free ℤ (L.map (f.toLinearMap.restrictScalars ℤ)) ∧
        Module.Finite ℤ (L.map (f.toLinearMap.restrictScalars ℤ))) := fun ⟨_, _⟩ =>
      hL ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    rw [latticeDet_eq_zero_of_not_free_and_finite hL',
      latticeDet_eq_zero_of_not_free_and_finite hL]

/-- Mapping a `ℤ`-submodule by a linear isometry preserves `normalizedDet`. -/
theorem normalizedDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    normalizedDet (L.map (f.toLinearMap.restrictScalars ℤ)) = normalizedDet L := by
  simp only [normalizedDet_eq, latticeDet_map_isometry, finrank_map_isometry]

/-- Mapping a `ℤ`-submodule by a linear isometry preserves `minNormalizedDet`. -/
theorem minNormalizedDet_map_isometry (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    minNormalizedDet (L.map (f.toLinearMap.restrictScalars ℤ)) = minNormalizedDet L := by
  by_cases hL : L = ⊥
  · simp [hL]
  refine le_antisymm ?_
    (ZLattice.minNormalizedDet_le_minNormalizedDet_map hL f.toLinearMap fun x _ =>
      (f.norm_map x).ge)
  refine (le_minNormalizedDet_iff hL).mpr fun U hU hU0 => ?_
  have hUmap0 : U.map (f.toLinearMap.restrictScalars ℤ) ≠ ⊥ := fun h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    exact hv0 (f.injective (by simpa using (Submodule.mem_bot ℤ).mp (h ▸ ⟨v, hv, rfl⟩)))
  calc minNormalizedDet (L.map (f.toLinearMap.restrictScalars ℤ))
      ≤ normalizedDet (U.map (f.toLinearMap.restrictScalars ℤ)) :=
        minNormalizedDet_le_normalizedDet (Submodule.map_mono hU) hUmap0
    _ = normalizedDet U := normalizedDet_map_isometry f U

/-- `latticeDet (restrictToSpan L) = latticeDet L`. -/
theorem latticeDet_restrictToSpan (L : Submodule ℤ E) :
    latticeDet (restrictToSpan L) = latticeDet L := by
  have h := (latticeDet_map_isometry (Submodule.span ℝ (L : Set E)).subtypeₗᵢ
    (restrictToSpan L)).symm
  rw [show (Submodule.span ℝ (L : Set E)).subtypeₗᵢ.toLinearMap =
      (Submodule.span ℝ (L : Set E)).subtype from rfl, restrictToSpan_map L] at h
  exact h

/-- `normalizedDet (restrictToSpan L) = normalizedDet L`. -/
theorem normalizedDet_restrictToSpan (L : Submodule ℤ E) :
    normalizedDet (restrictToSpan L) = normalizedDet L := by
  simp only [normalizedDet_eq, latticeDet_restrictToSpan, finrank_restrictToSpan]

/-- `minNormalizedDet (restrictToSpan L) = minNormalizedDet L`. -/
theorem minNormalizedDet_restrictToSpan (L : Submodule ℤ E) :
    minNormalizedDet (restrictToSpan L) = minNormalizedDet L := by
  have h := (minNormalizedDet_map_isometry (Submodule.span ℝ (L : Set E)).subtypeₗᵢ
    (restrictToSpan L)).symm
  rw [show (Submodule.span ℝ (L : Set E)).subtypeₗᵢ.toLinearMap =
      (Submodule.span ℝ (L : Set E)).subtype from rfl, restrictToSpan_map L] at h
  exact h

/-- Magnitude of the determinant of the coordinate matrix of a lattice `ℤ`-basis in an
orthonormal basis equals `latticeDet N`. -/
theorem lattice_toMatrix_det_eq_latticeDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) {N : Submodule ℤ E} (b : Basis ι ℤ N) :
    |(e.toBasis.toMatrix (fun i => (b i : E))).det| = latticeDet N := by
  have hm : e.toBasis.toMatrix (fun i => (b i : E)) =
      Matrix.of fun i j => e.repr (b j : E) i := by
    ext i j
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, Matrix.of_apply]
  rw [hm, latticeDet_eq_sqrt_det_gram b, Matrix.gram_eq_conjTranspose_mul e, Matrix.det_mul,
    Matrix.det_conjTranspose, star_trivial, ← sq, Real.sqrt_sq_eq_abs]

end InnerIsometry

end IsometryAndSpan

section DualityAndRankTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Duality transfer inequality: if every sublattice `W ≤ Γ*` of rank `k = rk Γ - rk U` has
`c ≤ nd W`, then `det Γ * c^k ≤ det U`. -/
theorem latticeDet_mul_le_latticeDet_of_duality
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {U : Submodule ℤ E} (hU : U ≤ Γ) (hrk_lt : finrank ℤ U < finrank ℤ Γ)
    {c : ℝ} (hc : 0 ≤ c)
    (hdual : ∀ W ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ,
      finrank ℤ W = finrank ℤ Γ - finrank ℤ U → c ≤ normalizedDet W) :
    latticeDet Γ * c ^ (finrank ℤ Γ - finrank ℤ U) ≤ latticeDet U := by
  set D := LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ
  set W := D ⊓ (Submodule.span ℝ (U : Set E))ᗮ.restrictScalars ℤ
  have : DiscreteTopology D := discreteTopology_dualSubmodule Γ
  have : IsZLattice ℝ D := isZLattice_dualSubmodule Γ
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance inf_le_left
  have hU_dual : U ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) D := by
    rwa [dualSubmodule_dualSubmodule Γ]
  have hsum := ZLattice.finrank_inf_orthogonal_add (Γ := D) (V := U) hU_dual
  change finrank ℤ W + finrank ℤ U = finrank ℝ E at hsum
  have hΓ_dim : finrank ℤ Γ = finrank ℝ E := ZLattice.rank ℝ Γ
  have hrkW : finrank ℤ W = finrank ℤ Γ - finrank ℤ U := by omega
  have hrkW_pos : 0 < finrank ℤ W := by omega
  have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrkW_pos; omega
  have hinf := ZLattice.latticeDet_inf_orthogonal_le_mul (Γ := D) (V := U) hU_dual
  have hndW : c ^ (finrank ℤ Γ - finrank ℤ U) ≤ latticeDet W :=
    hrkW ▸ pow_finrank_le_latticeDet hW0 hc (hdual W inf_le_left hrkW)
  calc latticeDet Γ * c ^ (finrank ℤ Γ - finrank ℤ U)
      ≤ latticeDet Γ * latticeDet W := mul_le_mul_of_nonneg_left hndW (latticeDet_nonneg Γ)
    _ ≤ latticeDet Γ * (latticeDet D * latticeDet U) :=
          mul_le_mul_of_nonneg_left hinf (latticeDet_nonneg Γ)
    _ = (latticeDet Γ * (latticeDet Γ)⁻¹) * latticeDet U := by
          rw [latticeDet_dualSubmodule Γ]; ring
    _ = latticeDet U := by rw [mul_inv_cancel₀ (latticeDet_pos Γ).ne', one_mul]

/-- Corank transfer for normalized determinants: if every rank-`(rk Γ - rk U)` sublattice of
`Γ*` has `(nd Γ)⁻¹ ≤ nd W`, then `nd Γ ≤ nd U`. -/
theorem le_normalizedDet_of_corank
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {U : Submodule ℤ E} (hU : U ≤ Γ) (hU0 : U ≠ ⊥) (hrk_lt : finrank ℤ U < finrank ℤ Γ)
    (hdual : ∀ W ≤ LinearMap.BilinForm.dualSubmodule (innerₗ E) Γ,
      finrank ℤ W = finrank ℤ Γ - finrank ℤ U → (normalizedDet Γ)⁻¹ ≤ normalizedDet W) :
    normalizedDet Γ ≤ normalizedDet U := by
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hΓ_ne : Γ ≠ ⊥ := fun h => hU0 (le_bot_iff.mp (h ▸ hU))
  have hΓ_pos : 0 < normalizedDet Γ := normalizedDet_pos hΓ_ne
  have hΓ_rk_pos : 0 < finrank ℤ Γ := finrank_pos_of_ne_bot hΓ_ne
  have hU_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hpow := latticeDet_mul_le_latticeDet_of_duality Γ hU hrk_lt
    (inv_nonneg.mpr hΓ_pos.le) hdual
  rw [← normalizedDet_pow_finrank hΓ_rk_pos] at hpow
  have hadd : finrank ℤ U + (finrank ℤ Γ - finrank ℤ U) = finrank ℤ Γ :=
    Nat.add_sub_of_le hrk_lt.le
  have hpow_split : normalizedDet Γ ^ finrank ℤ Γ =
      normalizedDet Γ ^ finrank ℤ U * normalizedDet Γ ^ (finrank ℤ Γ - finrank ℤ U) := by
    conv_lhs => rw [← hadd, pow_add]
  have hEq : normalizedDet Γ ^ finrank ℤ Γ * (normalizedDet Γ)⁻¹ ^ (finrank ℤ Γ - finrank ℤ U) =
      normalizedDet Γ ^ finrank ℤ U := by
    rw [hpow_split, mul_assoc, ← mul_pow, mul_inv_cancel₀ hΓ_pos.ne', one_pow, mul_one]
  rw [hEq, ← normalizedDet_pow_finrank hU_pos] at hpow
  exact (pow_le_pow_iff_left₀ hΓ_pos.le (normalizedDet_nonneg U) hU_pos.ne').mp hpow

/-- For a discrete rank-2 lattice `L`, strict inequality `nd_min L < nd L` forces `nd_min L` to
be attained at the first minimum `λ₁(L)`. -/
theorem minNormalizedDet_eq_minimum_of_finrank_eq_two_lt {L : Submodule ℤ E}
    [DiscreteTopology L] (hL : finrank ℤ L = 2) (hlt : minNormalizedDet L < normalizedDet L) :
    minNormalizedDet L = minimum L := by
  have hL0 : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL; omega
  have hrk1_ge : ∀ U ≤ L, finrank ℤ U = 1 → minimum L ≤ normalizedDet U := by
    intro U hUL hU_rk
    have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
    obtain ⟨v, hv0, rfl⟩ := exists_eq_span_singleton_of_finrank_eq_one hU_rk
    rw [normalizedDet_span_singleton hv0]
    exact minimum_le_norm (hUL (Submodule.mem_span_singleton_self v)) hv0
  have hrk2_ge : ∀ U ≤ L, finrank ℤ U = 2 → normalizedDet L ≤ normalizedDet U := by
    intro U hUL hU_rk
    have hdet_le := latticeDet_le_of_le_of_finrank_eq hUL (hU_rk.trans hL.symm)
    have h1 : normalizedDet L ^ 2 = latticeDet L := by
      have h := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L); rwa [hL] at h
    have h2 : normalizedDet U ^ 2 = latticeDet U := by
      have h := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U); rwa [hU_rk] at h
    exact (sq_le_sq₀ (normalizedDet_nonneg L) (normalizedDet_nonneg U)).mp (by linarith)
  have hmin_lt_nd : minimum L < normalizedDet L := by
    have hne : (normalizedDet '' {U : Submodule ℤ E | U ≤ L ∧ U ≠ ⊥}).Nonempty :=
      ⟨normalizedDet L, L, ⟨le_rfl, hL0⟩, rfl⟩
    rw [minNormalizedDet_eq] at hlt
    obtain ⟨_, ⟨W, ⟨hWL, hW0⟩, rfl⟩, hW_lt⟩ := exists_lt_of_csInf_lt hne hlt
    have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hWL
    have hW_pos : 0 < finrank ℤ W := finrank_pos_of_ne_bot hW0
    have hW_le : finrank ℤ W ≤ 2 := (Submodule.finrank_mono hWL).trans_eq hL
    have hW_ne2 : finrank ℤ W ≠ 2 := fun h2 => not_le_of_gt hW_lt (hrk2_ge W hWL h2)
    exact (hrk1_ge W hWL (by omega)).trans_lt hW_lt
  refine le_antisymm (minNormalizedDet_le_minimum hL0) ((le_minNormalizedDet_iff hL0).mpr ?_)
  intro U hUL hU0
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  have hU_rk_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hU_rk_le : finrank ℤ U ≤ 2 := (Submodule.finrank_mono hUL).trans_eq hL
  interval_cases hU_rk : finrank ℤ U
  · exact hrk1_ge U hUL hU_rk
  · exact hmin_lt_nd.le.trans (hrk2_ge U hUL hU_rk)

end DualityAndRankTwo

end Cslib.ForMathlib.ZLattice
