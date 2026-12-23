/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltration
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Combinatorics.Janson
import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Log

/-!
# Closure properties, smoothing-minimum bounds, and dyadic scales

Intermediate Section 3 steps toward #16720 (after [AnthropicLattices2026P02], Section 3,
printed pp. 22–25), developed atop `CslibFrontier.Foundations.Analysis.Lattice.Sublattice` and
`CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltration`. These results are
intermediate steps and helpers rather than registered results-inventory endpoints (no
`CslibFrontierResults/Entries/` entry is added until independently source-checked under #16720).

## Source mapping and scope

* **Parameter and rank convention:** [AnthropicLattices2026P02], Section 3 (p. 22) fixes
  `ε ∈ (0, 1)`. All statements here admit arbitrary `ε > 0` (and `isSmooth_bot`,
  `IsSmooth.of_spanRank_eq`, `IsSmooth.mono`, `IsSmooth.of_forall_gt`, `smoothTerm_mono`, and
  `smoothTerm_eq_of_le` omit `0 < ε`), and rank is expressed via `spanRank`.
* **Determinant convention:** Following `Sublattice.lean` and [AnthropicLattices2026P02],
  Fact 2.1(f) (p. 20), `prod_smoothingMinimum_le_prod_gramSchmidt` encodes `det(X / X_(s))` in
  Lemma 3.7(b) (pp. 24–25) as `∏ j, ‖gramSchmidt ℝ q j‖` for a `ℤ`-basis `q` of
  `quotientLattice (smoothTerm ε X s) X`.
* **Dyadic scale cover (`exists_dyadic_scale_mem`):** Lemma 3.10 (p. 25) assumes a Siegel-reduced
  basis `B` (satisfied in particular by any `3/4`-LLL-reduced basis), shows that for each `i`
  there exists `d = 2^j ∈ D` with `2⁻ⁿ ‖b*ₗ‖ ≤ d ≤ 2ⁿ ‖b*ₗ‖` and `sᵢ(L) ≤ η_ε(ℤ) d ≤ 2 sᵢ(L)`,
  and bounds `|D| ≤ n(2n + 1)`. Here `exists_dyadic_scale_mem` weakens Siegel reduction to the
  consecutive Gram–Schmidt step bound `‖b*ᵢ‖ ≤ 2 · ‖b*_{i+1}‖` (avoiding a `Foundations/` import
  from `Algorithms/LatticeReduction/`), and takes a scale `s > 0` and nonzero `x ∈ X_(s)` to
  exhibit `j : ℤ` and `l : Fin k` with `2⁻ᵏ ‖b*ₗ‖ ≤ 2^j ≤ 2^k ‖b*ₗ‖`, `x ∈ X_(η_ε(ℤ) · 2^j)`, and
  `η_ε(ℤ) · 2^j ≤ 2 s` (the dyadic-cover step used in Corollary 4.6(a), p. 28), omitting
  `|D| ≤ n(2n + 1)` and the per-`i` `sᵢ(L) ≤ η_ε(ℤ) d ≤ 2 sᵢ(L)` formulation.
* **Hypothesis weakenings and omitted parts:**
  - Lemma 3.2 (pp. 22–23): `(Rank one)` (`isSmooth_span_singleton_iff`) also admits `x = 0`;
    `(Linear images)` (`IsSmooth.of_linearImage`) omits `[DiscreteTopology Λ']`; `(Extensions)`
    (`IsSmooth.extend`) weakens primitivity of `Λ₁` to `Λ₁ ≤ Λ`; Lemma 3.2(a) covers finite-index
    superlattices (`IsSmooth.of_spanRank_eq`, omitting `0 < s` and `[DiscreteTopology Λ₂]`) and
    width monotonicity (`IsSmooth.mono`), while its quotient clause follows directly from
    `IsSmooth.of_linearImage` on orthogonal projections and is not separated out; Lemma 3.2(d)
    (tensor products `Λ ⊗ Π`) and Lemma 3.2(e) (`η_ε(Λ)` / `nd(Λ)` comparisons) are omitted.
  - Proposition 3.3 (pp. 23–24): `isGreatest_smoothTerm`, `isSmooth_smoothTerm`,
    `isSaturated_smoothTerm`, and `smoothTerm_mono` cover the unnumbered opening claims (p. 23);
    Proposition 3.3(a) for arbitrary-rank `X'` is omitted (see `mem_smoothTerm` and
    `smoothTerm_eq_self` in `SmoothingFiltration.lean`); Proposition 3.3(b)
    (`lt_minimum_quotient_smoothTerm`) proves `λ₁(X / X_(s)) > s / η_ε(ℤ)` without separating the
    nontrivial-sublattice exclusion; Proposition 3.3(d) (`linearImage_smoothTerm_le`) drops
    injectivity of `A`.
  - Lemma 3.7 (pp. 24–25): `smoothingMinimum_bounds_gramSchmidt` proves the Gram–Schmidt bounds of
    Lemma 3.7(a) (`0`-indexed `i : Fin k` for `𝔰_{i+1}(X)`); the `λᵢ(X)` and `η_ε(X)` bounds of
    Lemma 3.7(a) are omitted for arbitrary rank (proved for full rank in
    `SmoothingFiltration.lean`).
  - Definition 3.8, Lemma 3.9, Remark 3.11 (pp. 25–26), and Section 4 (`DilateReduce`,
    Theorem 4.5, Corollary 4.6, pp. 26–28) are deferred to follow-ups under #16720.

## Main results

* `Cslib.ForMathlib.ZLattice.discreteTopology_spanDual` and
  `Cslib.ForMathlib.ZLattice.span_spanDual`: discreteness and span of the in-span dual
  `spanDual Λ`.
* `Cslib.ForMathlib.ZLattice.isSmooth_bot`, `Cslib.ForMathlib.ZLattice.isSmooth_span_singleton_iff`,
  `Cslib.ForMathlib.ZLattice.IsSmooth.of_linearImage`, `Cslib.ForMathlib.ZLattice.IsSmooth.extend`,
  `Cslib.ForMathlib.ZLattice.IsSmooth.of_spanRank_eq`, `Cslib.ForMathlib.ZLattice.IsSmooth.mono`,
  `Cslib.ForMathlib.ZLattice.IsSmooth.sup`, `Cslib.ForMathlib.ZLattice.IsSmooth.of_forall_gt`,
  `Cslib.ForMathlib.ZLattice.IsSmooth.of_basis_gramSchmidt`: steps toward closure properties of
  `IsSmooth` ([AnthropicLattices2026P02], Lemma 3.2, pp. 22–23).
* `Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_of_gramSchmidt`: explicit full-rank
  Gram–Schmidt upper bound `η_{2^{-k}}(L) ≤ s` for all `k : ℕ` and `0 ≤ s`, derived from
  `IsSmooth.of_basis_gramSchmidt` and `smoothingParameter_intLatticeReal_halfPow_le`.
* `Cslib.ForMathlib.ZLattice.isGreatest_smoothTerm`,
  `Cslib.ForMathlib.ZLattice.isSmooth_smoothTerm`,
  `Cslib.ForMathlib.ZLattice.isSaturated_smoothTerm`, `Cslib.ForMathlib.ZLattice.smoothTerm_mono`,
  `Cslib.ForMathlib.ZLattice.smoothTerm_eq_of_spanRank_le`,
  `Cslib.ForMathlib.ZLattice.lt_minimum_quotient_smoothTerm`,
  `Cslib.ForMathlib.ZLattice.inner_eq_zero_of_mem_smoothTerm`,
  `Cslib.ForMathlib.ZLattice.linearImage_smoothTerm_le`,
  `Cslib.ForMathlib.ZLattice.smoothTerm_eq_of_le`, `Cslib.ForMathlib.ZLattice.smoothTerm_le_take`:
  steps toward the structure of `smoothTerm` ([AnthropicLattices2026P02], Proposition 3.3,
  pp. 23–24, and Gram–Schmidt tail stripping from the proofs of Lemma 3.7(a), p. 24, and
  Theorem 4.5(b), p. 28).
* `Cslib.ForMathlib.ZLattice.isLeast_smoothingMinimum`,
  `Cslib.ForMathlib.ZLattice.smoothingMinimum_le_iff`,
  `Cslib.ForMathlib.ZLattice.smoothingMinimum_pos`,
  `Cslib.ForMathlib.ZLattice.smoothingMinimum_bounds_gramSchmidt`,
  `Cslib.ForMathlib.ZLattice.prod_smoothingMinimum_le_prod_gramSchmidt`: steps toward
  smoothing-minimum attainment, Gram–Schmidt bounds, and the quotient Gram–Schmidt potential
  inequality ([AnthropicLattices2026P02], Definition 3.6 and Lemma 3.7, pp. 24–25).
* `Cslib.ForMathlib.ZLattice.exists_dyadic_scale_mem`: dyadic scale-cover step from consecutive
  Gram–Schmidt bounds `‖b*ᵢ‖ ≤ 2 · ‖b*_{i+1}‖` ([AnthropicLattices2026P02], Lemma 3.10, p. 25, and
  Corollary 4.6(a), p. 28).

## References

* [Anthropic, *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and
  GapSVP*][AnthropicLattices2026P02], Section 3, printed pp. 22–25 (and proofs of Theorem 4.5(b)
  and Corollary 4.6(a), p. 28; PDF SHA-256
  `98374475fc7853a167716b524bef3ac093ca60a5c93b27e9af8b3974aaa78eb3`), and
  [P02.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P02.lean)
  (Apache-2.0); all proofs here are written natively on `cslib-frontier`'s lattice, Gram–Schmidt,
  and Gaussian APIs.
-/

public section

open Module ProbabilityTheory InnerProductSpace Filter ZLattice
open scoped RealInnerProductSpace Topology

namespace Cslib.ForMathlib.ZLattice

section SpanDualHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem span_saturate {Λ Λ₁ : Submodule ℤ E} (h : Λ₁ ≤ Λ) :
    Submodule.span ℝ ((Λ ⊓ (Submodule.span ℝ (Λ₁ : Set E)).restrictScalars ℤ : Submodule ℤ E) :
        Set E) = Submodule.span ℝ (Λ₁ : Set E) := by
  refine le_antisymm (Submodule.span_le.2 fun _ hx ↦ hx.2) (Submodule.span_mono ?_)
  exact fun _ hx ↦ ⟨h hx, Submodule.subset_span hx⟩

private theorem spanRank_eq_zero_iff (Λ : Submodule ℤ E) : spanRank Λ = 0 ↔ Λ = ⊥ := by
  rw [spanRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  exact ⟨fun h ↦ (Submodule.eq_bot_iff _).2 h,
    fun h x hx ↦ (Submodule.mem_bot ℤ).1 (h ▸ hx)⟩

private theorem spanDual_spec (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    DiscreteTopology (spanDual Λ) ∧
      Submodule.span ℝ ((spanDual Λ : Submodule ℤ E) : Set E) = Submodule.span ℝ (Λ : Set E) := by
  let V := Submodule.span ℝ (Λ : Set E)
  let LV := restrictToSpan Λ
  have : DiscreteTopology LV := discreteTopology_restrictToSpan Λ
  have : IsZLattice ℝ LV := isZLattice_restrictToSpan Λ
  let DV := LinearMap.BilinForm.dualSubmodule (innerₗ V) LV
  have : DiscreteTopology DV := discreteTopology_dualSubmodule LV
  have : IsZLattice ℝ DV := isZLattice_dualSubmodule LV
  have hmem (y : V) : y ∈ DV ↔ (y : E) ∈ spanDual Λ := by
    rw [LinearMap.BilinForm.mem_dualSubmodule, mem_spanDual]
    refine ⟨fun hy ↦ ⟨y.property, fun x hx ↦ ?_⟩, fun ⟨_, hy⟩ x hx ↦ ?_⟩
    · exact Submodule.mem_one.1 (hy ⟨x, Submodule.subset_span hx⟩ hx)
    · exact Submodule.mem_one.2 (hy x hx)
  let eD : DV ≃ₜ spanDual Λ := {
    toFun := fun y ↦ ⟨(y.val : E), (hmem y.val).1 y.property⟩
    invFun := fun z ↦ ⟨⟨(z : E), (mem_spanDual.1 z.property).1⟩, (hmem _).2 z.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  }
  have himg : (V.subtype '' (DV : Set V)) = (spanDual Λ : Set E) :=
    Set.ext fun y ↦ ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (hmem z).1 hz,
      fun hy ↦ ⟨⟨y, (mem_spanDual.1 hy).1⟩, (hmem _).2 hy, rfl⟩⟩
  refine ⟨eD.discreteTopology_iff.mp inferInstance, ?_⟩
  rw [← himg, ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := DV), Submodule.map_top,
    Submodule.range_subtype]

/-- The in-span dual lattice `spanDual Λ` is discrete whenever `Λ` is discrete. -/
theorem discreteTopology_spanDual (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    DiscreteTopology (spanDual Λ) :=
  (spanDual_spec Λ).1

/-- The real span of `spanDual Λ` equals the real span of `Λ`. -/
theorem span_spanDual (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    Submodule.span ℝ ((spanDual Λ : Submodule ℤ E) : Set E) = Submodule.span ℝ (Λ : Set E) :=
  (spanDual_spec Λ).2

private theorem spanDual_quotientLattice {Λ₁ Λ : Submodule ℤ E} (hle : Λ₁ ≤ Λ) :
    spanDual (quotientLattice Λ₁ Λ) =
      spanDual Λ ⊓ (Submodule.span ℝ (Λ₁ : Set E))ᗮ.restrictScalars ℤ := by
  ext y
  rw [mem_spanDual, span_quotientLattice hle, Submodule.mem_inf, Submodule.mem_inf, mem_spanDual]
  refine ⟨fun ⟨⟨hyV, hyO⟩, hint⟩ ↦ ⟨⟨hyV, fun x hx ↦ ?_⟩, hyO⟩,
    fun ⟨⟨hyV, hint⟩, hyO⟩ ↦ ⟨⟨hyV, hyO⟩, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hint _ ⟨x, hx, rfl⟩
    refine ⟨n, hn.trans ?_⟩
    simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hyO]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, hn.trans ?_⟩
    simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hyO]

private theorem map_starProjection_spanDual_le {Λ₁ Λ : Submodule ℤ E} (hle : Λ₁ ≤ Λ) :
    (spanDual Λ).map
        (((Submodule.span ℝ (Λ₁ : Set E)).starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) ≤
      spanDual Λ₁ := by
  rintro _ ⟨w, hw, rfl⟩
  simp only [SetLike.mem_coe, mem_spanDual] at hw
  rw [mem_spanDual]
  refine ⟨Submodule.starProjection_apply_mem _ _, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hw.2 x (hle hx)
  refine ⟨n, hn.trans ?_⟩
  simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span hx)]

end SpanDualHelpers

/-! ### Steps toward Lemma 3.2: Closure properties of smoothness -/

section SmoothClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The trivial lattice `⊥` is smooth at every positive width `s` and parameter `ε`. -/
theorem isSmooth_bot (ε s : ℝ) (hs : 0 < s) : IsSmooth ε s (⊥ : Submodule ℤ E) := by
  refine ⟨hs, ?_⟩
  intro W hW
  have hbot : W = ⊥ := (Submodule.eq_bot_iff _).2 fun _ hy ↦ by
    simpa using (mem_spanDual.1 (hW hy)).1
  have hrk : spanRank (⊥ : Submodule ℤ E) = 0 := by simp [spanRank]
  rw [hbot, hrk, pow_zero, gaussianMass,
    tsum_eq_single 0 fun w hw ↦ absurd (Subsingleton.elim w 0) hw]
  simp [gaussianWeight]

omit [FiniteDimensional ℝ E] in
/-- Step toward [AnthropicLattices2026P02], Lemma 3.2 (Rank one, p. 22; #16720): a line `ℤ ∙ x` is
`s`-smooth iff `η_ε(ℤ) · ‖x‖ ≤ s` (also admitting `x = 0` and arbitrary `ε > 0`). -/
theorem isSmooth_span_singleton_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {x : E} :
    IsSmooth ε s (Submodule.span ℤ {x}) ↔
      smoothingParameter intLatticeReal ε * ‖x‖ ≤ s := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [Submodule.span_zero_singleton, norm_zero, mul_zero, hs.le, iff_true]
    exact isSmooth_bot ε s hs
  refine ⟨fun hS ↦ ?_, isSmooth_span_singleton hε hx⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let y : E := (‖x‖ ^ 2)⁻¹ • x
  have hy0 : y ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hxpos.ne')) hx
  let W : Submodule ℤ E := Submodule.span ℤ {y}
  have hinner_k (k : ℤ) : ⟪k • y, x⟫ = (k : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hxpos.ne']
  have hW_le : W ≤ spanDual (Submodule.span ℤ {x}) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_spanDual]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.mem_span_singleton_self x)),
      fun u hu ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hu
    refine ⟨k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
    simpa [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left] using (hinner_k k).symm
  have hWrk : spanRank W = 1 := by
    rw [spanRank, Submodule.span_span_of_tower ℤ ℝ, finrank_span_singleton hy0]
  have hmass_le : gaussianMass W (1 / s) 0 ≤ 1 + ε := by simpa [hWrk] using hS.2 W hW_le
  let e : intLatticeReal ≃ W := {
    toFun := fun k ↦ ⟨⌊(k : ℝ)⌋ • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩
    invFun := fun w ↦ ⟨⟪(w : E), x⟫, by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 w.property
      exact (mem_intLatticeReal_iff _).2 ⟨k, (hk ▸ hinner_k k).symm⟩⟩
    left_inv := fun k ↦ Subtype.ext <| by
      obtain ⟨m, hm⟩ := (mem_intLatticeReal_iff (k : ℝ)).1 k.property
      simpa [← hm] using hinner_k m
    right_inv := fun w ↦ Subtype.ext <| by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 w.property
      simp [← hk, hinner_k]
  }
  have hmass_eq : gaussianMass intLatticeReal (1 / (s / ‖x‖)) 0 = gaussianMass W (1 / s) 0 := by
    rw [gaussianMass, gaussianMass, ← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    obtain ⟨m, hm⟩ := (mem_intLatticeReal_iff (k : ℝ)).1 k.property
    simp only [e, Equiv.coe_fn_mk, sub_zero, gaussianWeight, ← hm, Int.floor_intCast,
      ← Int.cast_smul_eq_zsmul ℝ, y, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
    exact congrArg Real.exp (by field_simp [hxpos.ne'])
  have hle : smoothingParameter intLatticeReal ε ≤ s / ‖x‖ := by
    rw [smoothingParameter_le_iff intLatticeReal (div_pos hs hxpos) hε,
      dualSubmodule_intLatticeReal]
    linarith
  exact (le_div_iff₀ hxpos).1 hle

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2 (Linear images, p. 22; #16720): if `Λ` is
`s`-smooth, `‖A x‖ ≤ μ · ‖x‖` on `span ℝ Λ`, and `A(Λ) ≤ Λ'` has the same `ℝ`-span as `Λ'`,
then `Λ'` is `(μ · s)`-smooth (omitting `[DiscreteTopology Λ']` and allowing arbitrary `ε > 0`). -/
theorem IsSmooth.of_linearImage {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {ε s μ : ℝ} (hμ : 0 < μ)
    {Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : IsSmooth ε s Λ)
    {A : E →ₗ[ℝ] E'} (hA : ∀ x ∈ Submodule.span ℝ (Λ : Set E), ‖A x‖ ≤ μ * ‖x‖)
    {Λ' : Submodule ℤ E'}
    (hle : Λ.map (A.restrictScalars ℤ) ≤ Λ')
    (hspan : ∀ y ∈ Λ', y ∈ Submodule.span ℝ
      ((Λ.map (A.restrictScalars ℤ) : Submodule ℤ E') : Set E')) :
    IsSmooth ε (μ * s) Λ' := by
  have hs : 0 < s := hΛ.1
  refine ⟨mul_pos hμ hs, ?_⟩
  set V := Submodule.span ℝ (Λ : Set E)
  set A' : E' →ₗ[ℝ] E := (V.starProjection : E →ₗ[ℝ] E).comp (LinearMap.adjoint A)
  have hadj (w : E') {x : E} (hx : x ∈ V) : ⟪A' w, x⟫ = ⟪w, A x⟫ := by
    simp only [A', LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx,
      LinearMap.adjoint_inner_left]
  have hinto : (spanDual Λ').map (A'.restrictScalars ℤ) ≤ spanDual Λ := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_spanDual.2 ⟨Submodule.starProjection_apply_mem _ _, fun x hx ↦
      hadj w (Submodule.subset_span hx) ▸ (mem_spanDual.1 hw).2 (A x) (hle ⟨x, hx, rfl⟩)⟩
  have hdisj : Disjoint (Submodule.span ℝ (Λ' : Set E')) (LinearMap.ker A') := by
    refine Submodule.disjoint_def.2 fun w hw hker ↦ ?_
    obtain ⟨v, hv, rfl⟩ := (span_map_restrictScalars A Λ ▸ Submodule.span_le.2 hspan hw :
      w ∈ V.map A)
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hadj (A v) hv, show A' (A v) = 0 from hker,
      inner_zero_left]
  have hnorm (w : E') : ‖A' w‖ ≤ μ * ‖w‖ := by
    by_cases h0 : A' w = 0
    · simpa [h0] using mul_nonneg hμ.le (norm_nonneg w)
    have hmem : A' w ∈ V := Submodule.starProjection_apply_mem _ _
    have hsq : ‖A' w‖ * ‖A' w‖ ≤ μ * ‖w‖ * ‖A' w‖ := calc
      ‖A' w‖ * ‖A' w‖ = ⟪w, A (A' w)⟫ := by rw [← hadj w hmem, ← sq, real_inner_self_eq_norm_sq]
      _ ≤ ‖w‖ * (μ * ‖A' w‖) := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hA _ hmem) (norm_nonneg _))
      _ = μ * ‖w‖ * ‖A' w‖ := by ring
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.2 h0)
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  intro W hW
  let W' : Submodule ℤ E := W.map (A'.restrictScalars ℤ)
  have hW'_le : W' ≤ spanDual Λ := (Submodule.map_mono hW).trans hinto
  have : DiscreteTopology W' := DiscreteTopology.of_subset inferInstance hW'_le
  have hinj_span : Function.Injective (A'.domRestrict (Submodule.span ℝ (W : Set E'))) :=
    fun x y hxy ↦ Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1
      (hdisj.mono_left ((Submodule.span_mono (show (W : Set E') ⊆ _ from hW)).trans
        (Submodule.span_le.2 fun _ hy ↦ (mem_spanDual.1 hy).1))) _
      (Submodule.sub_mem _ x.property y.property)
      (LinearMap.mem_ker.2 ((map_sub A' x.val y.val).trans (sub_eq_zero.2 hxy)))))
  let fW : W → W' := fun w ↦ ⟨A' w, ⟨w, w.property, rfl⟩⟩
  have hfW_inj : Function.Injective fW := fun w₁ w₂ h ↦ Subtype.ext <|
    congrArg (Subtype.val : Submodule.span ℝ (W : Set E') → E')
      (hinj_span (a₁ := ⟨w₁, Submodule.subset_span w₁.property⟩)
        (a₂ := ⟨w₂, Submodule.subset_span w₂.property⟩) (congrArg (Subtype.val : W' → E) h))
  have : DiscreteTopology W := DiscreteTopology.of_continuous_injective
    ((A'.continuous_of_finiteDimensional.comp continuous_subtypeVal).subtype_mk _) hfW_inj
  have hrk : spanRank W' = spanRank W := by
    rw [spanRank, spanRank, span_map_restrictScalars, ← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (A'.domRestrict _) hinj_span).finrank_eq.symm
  have hmass : gaussianMass W (1 / (μ * s)) 0 ≤ gaussianMass W' (1 / s) 0 := by
    refine Summable.tsum_le_tsum_of_inj fW hfW_inj (fun _ _ ↦ (gaussianWeight_pos _ _).le)
      (fun w ↦ ?_) (summable_gaussianWeight W _ (by positivity) 0)
      (summable_gaussianWeight W' _ (by positivity) 0)
    simp only [sub_zero, gaussianWeight, fW]
    have hsq : ‖A' (w : E')‖ ^ 2 ≤ μ ^ 2 * ‖(w : E')‖ ^ 2 :=
      mul_pow μ ‖(w : E')‖ 2 ▸ pow_le_pow_left₀ (norm_nonneg _) (hnorm w) 2
    refine Real.exp_le_exp.2 ?_
    rw [div_pow, div_pow, one_pow, one_div, one_div, div_inv_eq_mul, div_inv_eq_mul, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ Real.pi * s ^ 2 by positivity)]
  exact hmass.trans (hrk ▸ hΛ.2 W' hW'_le)

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2 (Extensions, p. 23; #16720): if `Λ₁ ≤ Λ`
and both `Λ₁` and `Λ / Λ₁` are `s`-smooth, then `Λ` is `s`-smooth (weakening primitivity of `Λ₁`
to `Λ₁ ≤ Λ` and allowing arbitrary `ε > 0`). -/
theorem IsSmooth.extend {ε s : ℝ} (hε : 0 < ε) {Λ₁ Λ : Submodule ℤ E}
    [DiscreteTopology Λ] (hle : Λ₁ ≤ Λ)
    (hΛ₁ : IsSmooth ε s Λ₁) (hq : IsSmooth ε s (quotientLattice Λ₁ Λ)) :
    IsSmooth ε s Λ := by
  refine ⟨hΛ₁.1, ?_⟩
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  have : DiscreteTopology Λ₁ := DiscreteTopology.of_subset inferInstance hle
  have : DiscreteTopology (spanDual Λ₁) := discreteTopology_spanDual Λ₁
  set V₁ := Submodule.span ℝ (Λ₁ : Set E)
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  let Q := W.map ((V₁.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  let W₀ := W ⊓ V₁ᗮ.restrictScalars ℤ
  have hQ_le : Q ≤ spanDual Λ₁ :=
    (Submodule.map_mono hW).trans (map_starProjection_spanDual_le hle)
  have hW₀_le : W₀ ≤ spanDual (quotientLattice Λ₁ Λ) :=
    spanDual_quotientLattice hle ▸ inf_le_inf_right _ hW
  have : DiscreteTopology Q := DiscreteTopology.of_subset inferInstance hQ_le
  have hrk : spanRank Q + spanRank W₀ ≤ spanRank W := by
    let SW := Submodule.span ℝ (W : Set E)
    let f : SW →ₗ[ℝ] E := (V₁.starProjection : E →ₗ[ℝ] E).comp SW.subtype
    have hrange : LinearMap.range f = Submodule.span ℝ ((Q : Submodule ℤ E) : Set E) := by
      rw [span_map_restrictScalars]
      ext x
      simp [f, SW, Submodule.mem_map]
    have hker : finrank ℝ (Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E)) ≤
        finrank ℝ (LinearMap.ker f) := by
      have hle' : Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E) ≤
          (LinearMap.ker f).map SW.subtype := Submodule.span_le.2 fun x (hx : x ∈ W ∧ x ∈ V₁ᗮ) ↦
        ⟨⟨x, Submodule.subset_span hx.1⟩,
          (Submodule.starProjection_apply_eq_zero_iff V₁).2 hx.2, rfl⟩
      exact (Submodule.finrank_mono hle').trans_eq
        (LinearEquiv.finrank_eq ((LinearMap.ker f).equivMapOfInjective SW.subtype
          SW.injective_subtype).symm)
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange] at hnull
    change finrank ℝ (Submodule.span ℝ ((Q : Submodule ℤ E) : Set E)) +
      finrank ℝ (Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E)) ≤ finrank ℝ SW
    omega
  calc gaussianMass W (1 / s) 0
      ≤ gaussianMass Q (1 / s) 0 * gaussianMass W₀ (1 / s) 0 :=
        gaussianMass_le_mul_starProjection (W := W) (one_div_pos.2 hΛ₁.1) V₁
    _ ≤ (1 + ε) ^ spanRank Q * (1 + ε) ^ spanRank W₀ :=
        mul_le_mul (hΛ₁.2 Q hQ_le) (hq.2 W₀ hW₀_le)
          (tsum_nonneg fun _ ↦ (gaussianWeight_pos _ _).le) (by positivity)
    _ = (1 + ε) ^ (spanRank Q + spanRank W₀) := (pow_add _ _ _).symm
    _ ≤ (1 + ε) ^ spanRank W := pow_le_pow_right₀ (by linarith) hrk

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2(a) (finite-index superlattices, p. 23;
#16720): equal-rank superlattices inherit smoothness. -/
theorem IsSmooth.of_spanRank_eq {ε s : ℝ} {Λ Λ₂ : Submodule ℤ E}
    (hΛ : IsSmooth ε s Λ) (hle : Λ ≤ Λ₂)
    (hrk : spanRank Λ = spanRank Λ₂) : IsSmooth ε s Λ₂ := by
  have hsp : Submodule.span ℝ (Λ : Set E) = Submodule.span ℝ (Λ₂ : Set E) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (show (Λ : Set E) ⊆ Λ₂ from hle)) hrk.ge
  have hdual : spanDual Λ₂ ≤ spanDual Λ := fun y hy ↦ by
    rw [mem_spanDual] at hy ⊢
    exact ⟨hsp.symm ▸ hy.1, fun x hx ↦ hy.2 x (hle hx)⟩
  exact ⟨hΛ.1, fun W hW ↦ hΛ.2 W (hW.trans hdual)⟩

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2(a) (width monotonicity, p. 23; #16720):
smoothness is monotone in the width `s`. -/
theorem IsSmooth.mono {ε s s' : ℝ} {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : IsSmooth ε s Λ) (hle : s ≤ s') : IsSmooth ε s' Λ := by
  refine ⟨hΛ.1.trans_le hle, ?_⟩
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  exact (gaussianMass_le_of_le W (one_div_pos.2 (hΛ.1.trans_le hle))
    (one_div_le_one_div_of_le hΛ.1 hle) 0).trans (hΛ.2 W hW)

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2(b) (p. 23; #16720): the sum `Λ₁ ⊔ Λ₂` of two
`s`-smooth sublattices of a discrete lattice `Λ` is `s`-smooth (for arbitrary `ε > 0`). -/
theorem IsSmooth.sup {ε s : ℝ} (hε : 0 < ε) {Λ Λ₁ Λ₂ : Submodule ℤ E}
    [DiscreteTopology Λ] (h₁ : Λ₁ ≤ Λ) (h₂ : Λ₂ ≤ Λ)
    (hs₁ : IsSmooth ε s Λ₁) (hs₂ : IsSmooth ε s Λ₂) : IsSmooth ε s (Λ₁ ⊔ Λ₂) := by
  have : DiscreteTopology (Λ₁ ⊔ Λ₂ : Submodule ℤ E) :=
    DiscreteTopology.of_subset inferInstance (sup_le h₁ h₂)
  have : DiscreteTopology Λ₂ := DiscreteTopology.of_subset inferInstance h₂
  have hquot_eq : quotientLattice Λ₁ (Λ₁ ⊔ Λ₂) = quotientLattice Λ₁ Λ₂ := by
    unfold quotientLattice
    rw [Submodule.map_sup]
    have hzero : Λ₁.map
        (((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun _ ⟨x, hx, h⟩ ↦
        h ▸ Submodule.starProjection_orthogonal_apply_eq_zero (K := Submodule.span ℝ (Λ₁ : Set E))
          (Submodule.subset_span hx)
    rw [hzero, bot_sup_eq]
  refine hs₁.extend hε le_sup_left (hquot_eq.symm ▸ ?_)
  simpa using hs₂.of_linearImage one_pos
    (A := ((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection : E →ₗ[ℝ] E))
    (fun x _ ↦ by simpa using (Submodule.span ℝ (Λ₁ : Set E))ᗮ.norm_starProjection_apply_le x)
    (Λ' := quotientLattice Λ₁ Λ₂) le_rfl fun _ hy ↦ Submodule.subset_span hy

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2 (Right continuity, p. 23; #16720): if `Λ`
is `s'`-smooth for all `s' > s > 0`, then `Λ` is `s`-smooth (omitting `0 < ε`). -/
theorem IsSmooth.of_forall_gt {ε s : ℝ} (hs : 0 < s) {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : ∀ s' > s, IsSmooth ε s' Λ) : IsSmooth ε s Λ := by
  refine ⟨hs, ?_⟩
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have hsum := summable_gaussianWeight W (1 / s) (one_div_pos.2 hs) 0
  have hlim : Tendsto (fun s' : ℝ ↦ gaussianMass W (1 / s') 0)
      (𝓝[>] s) (𝓝 (gaussianMass W (1 / s) 0)) := by
    unfold gaussianMass
    refine tendsto_tsum_of_dominated_convergence hsum (fun w ↦ ?_) ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ gaussianWeight (1 / t) ((w : E) - 0)) s := by
        simp only [sub_zero, gaussianWeight, one_div, inv_pow, div_inv_eq_mul]
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' hs' w
      rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
      exact gaussianWeight_le_of_le (one_div_pos.2 (hs.trans hs'))
        (one_div_le_one_div_of_le hs hs'.le) ((w : E) - 0)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs' using (hΛ s' hs').2 W hW

/-- Step toward [AnthropicLattices2026P02], Lemma 3.2(c) (p. 23; #16720): if `b : Fin k → E` is a
`ℤ`-basis of `Λ` and `η_ε(ℤ) · ‖b*ᵢ‖ ≤ s` for all `i`, then `Λ` is `s`-smooth (for arbitrary
`ε > 0`). -/
theorem IsSmooth.of_basis_gramSchmidt {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b)
    (hgs : ∀ i, smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b i‖ ≤ s) :
    IsSmooth ε s (Submodule.span ℤ (Set.range b)) := by
  induction k with
  | zero => simpa using isSmooth_bot (E := E) ε s hs
  | succ k ih =>
    have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
    let Λ := Submodule.span ℤ (Set.range b)
    let b' : Fin k → E := b ∘ Fin.castSucc
    let Λ₁ := Submodule.span ℤ (Set.range b')
    have hli' : LinearIndependent ℝ b' := hli.comp _ (Fin.castSucc_injective k)
    have hgs_cast (i : Fin k) : gramSchmidt ℝ b' i = gramSchmidt ℝ b i.castSucc :=
      gramSchmidt_comp b Fin.strictMono_castSucc (by
        rintro a c hac ⟨l, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac l.isLt⟩, rfl⟩) i
    have hΛ₁ : IsSmooth ε s Λ₁ := ih hli' fun i ↦ hgs_cast i ▸ hgs i.castSucc
    have hquot : quotientLattice Λ₁ Λ = Submodule.span ℤ {gramSchmidt ℝ b (Fin.last k)} := by
      have hV₁ : Submodule.span ℝ (Λ₁ : Set E) = Submodule.span ℝ (b '' Set.Iio (Fin.last k)) := by
        rw [Submodule.span_span_of_tower ℤ ℝ, Set.range_comp]
        exact congrArg (Submodule.span ℝ) (congrArg (b '' ·) (Set.ext fun j ↦
          Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_lt_last]) j))
      have hproj_last : (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection (b (Fin.last k)) =
          gramSchmidt ℝ b (Fin.last k) := by
        refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_
          (hV₁ ▸ Submodule.starProjection_apply_mem _ _)
        rw [← hV₁]
        have hsum := Submodule.starProjection_add_starProjection_orthogonal
          (K := Submodule.span ℝ (Λ₁ : Set E)) (b (Fin.last k))
        rw [eq_sub_of_add_eq' hsum, sub_right_comm, sub_self, zero_sub]
        exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
        ⟨b (Fin.last k), Submodule.subset_span ⟨Fin.last k, rfl⟩, hproj_last⟩)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
      change (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection (∑ i, c i • b i) ∈ _
      rw [Fin.sum_univ_castSucc, map_add, map_sum, Finset.sum_eq_zero (fun i _ ↦ by
        rw [map_zsmul, Submodule.starProjection_orthogonal_apply_eq_zero
          (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩ : b i.castSucc ∈ Λ₁)), smul_zero]),
        zero_add, map_zsmul, hproj_last]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact hΛ₁.extend hε (Submodule.span_mono (Set.range_comp_subset_range _ _))
      (hquot ▸ isSmooth_span_singleton hε (gramSchmidt_ne_zero (Fin.last k) hli)
        (hgs (Fin.last k)))

omit [FiniteDimensional ℝ E] in
/-- Explicit Gram–Schmidt upper bound on the smoothing parameter of a full-rank lattice `L`: if
`b : Fin n → E` is an `ℝ`-linearly independent `ℤ`-basis of `L`, `0 ≤ s`, and
`√(k + Nat.clog 2 (n + 1) + 3) * ‖b*ⱼ‖ ≤ s` for every `j : Fin n`, then
`η_{2^{-k}}(L) ≤ s` (for every `k : ℕ`, including `k = 0, 1` and `n = 0`). -/
theorem smoothingParameter_halfPow_le_of_gramSchmidt {n : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hspan : Submodule.span ℤ (Set.range b) = L) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hgs : ∀ j : Fin n,
      Real.sqrt ((k + Nat.clog 2 (n + 1) + 3 : ℕ) : ℝ) * ‖gramSchmidt ℝ b j‖ ≤ s) :
    smoothingParameter L ((1 / 2 : ℝ) ^ k) ≤ s := by
  have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
    rw [← Submodule.span_span_of_tower ℤ ℝ, hspan, IsZLattice.span_top]
  let bE : Basis (Fin n) ℝ E := Basis.mk hli htop.ge
  have : FiniteDimensional ℝ E := Module.Finite.of_basis bE
  have hfin : finrank ℝ E = n := (Module.finrank_eq_card_basis bE).trans (Fintype.card_fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    rw [smoothingParameter_eq_zero_of_subsingleton L (by positivity)]
    exact hs
  set c := Nat.clog 2 (n + 1)
  set ε₀ : ℝ := (1 / 2 : ℝ) ^ (k + c + 1)
  have hε₀ : 0 < ε₀ := by positivity
  have hs_pos : 0 < s := lt_of_lt_of_le
    (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (norm_pos_iff.mpr (gramSchmidt_ne_zero ⟨0, hn⟩ hli)))
    (hgs ⟨0, hn⟩)
  have hη1 : smoothingParameter intLatticeReal ε₀ ≤ Real.sqrt ((k + c + 3 : ℕ) : ℝ) :=
    (smoothingParameter_intLatticeReal_halfPow_le (k + c + 1)).trans_eq
      (congrArg Real.sqrt (by
        push_cast
        ring))
  have hsm : IsSmooth ε₀ s L := hspan ▸
    IsSmooth.of_basis_gramSchmidt hε₀ hs_pos hli fun j ↦
      (mul_le_mul_of_nonneg_right hη1 (norm_nonneg _)).trans (hgs j)
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have hmass := hsm.2 D (spanDual_eq_dualSubmodule L).symm.le
  have hrk : spanRank D ≤ n := (Submodule.finrank_le _).trans_eq hfin
  have hpow : (1 + ε₀) ^ spanRank D ≤ (1 + ε₀) ^ n := pow_le_pow_right₀ (by linarith) hrk
  have hcl : (n : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1 < 2) (n + 1))
  have hx_le : ε₀ * (n : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := calc
    ε₀ * (n : ℝ) ≤ (1 / 2 : ℝ) ^ (k + c + 1) * (2 : ℝ) ^ c :=
      mul_le_mul_of_nonneg_left hcl hε₀.le
    _ = (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) * 2) ^ c := by
      rw [show k + c + 1 = (k + 1) + c by omega, pow_add, mul_pow, mul_assoc]
    _ = (1 / 2 : ℝ) ^ (k + 1) := by norm_num
  have hx_half : ε₀ * (n : ℝ) ≤ 1 / 2 := hx_le.trans <|
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 k)).trans_eq (pow_one _)
  have hbern := Cslib.one_add_pow_le_one_add_two_mul hε₀.le hx_half
  have h2x : 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  refine smoothingParameter_le_of_dual_mass_le L hs_pos ?_
  linarith

end SmoothClosure

/-! ### Steps toward Proposition 3.3, Definition 3.6, Lemma 3.7, and Lemma 3.10 -/

section FiltrationProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem smoothTerm_spec {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] :
    IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) ∧
      IsSaturated (smoothTerm ε X s) X := by
  set S : Set (Submodule ℤ E) := {Λ | Λ ≤ X ∧ IsSmooth ε s Λ}
  have hbdd : BddAbove (spanRank '' S) :=
    ⟨spanRank X, Set.forall_mem_image.2 fun _ hΛ ↦
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from hΛ.1))⟩
  have hne : (spanRank '' S).Nonempty := ⟨0, ⊥, ⟨bot_le, isSmooth_bot ε s hs⟩, by simp [spanRank]⟩
  obtain ⟨Λ₀, ⟨hΛ₀_le, hΛ₀_sm⟩, hmax⟩ := Nat.sSup_mem hne hbdd
  let M := X ⊓ (Submodule.span ℝ (Λ₀ : Set E)).restrictScalars ℤ
  have hsat : IsSaturated M X := isSaturated_inf X _
  have hM_sm : IsSmooth ε s M := hΛ₀_sm.of_spanRank_eq
    (le_inf hΛ₀_le fun _ hx ↦ Submodule.subset_span hx)
    (by rw [spanRank, spanRank, span_saturate hΛ₀_le])
  have hgreat : IsGreatest S M := by
    refine ⟨⟨hsat.1, hM_sm⟩, fun Λ' ⟨hΛ'_le, hΛ'_sm⟩ x hx ↦ ?_⟩
    have hrk : spanRank (Λ₀ ⊔ Λ') ≤ spanRank Λ₀ :=
      hmax ▸ le_csSup hbdd ⟨Λ₀ ⊔ Λ',
        ⟨sup_le hΛ₀_le hΛ'_le, hΛ₀_sm.sup hε hΛ₀_le hΛ'_le hΛ'_sm⟩, rfl⟩
    have hsp : Submodule.span ℝ (Λ₀ : Set E) =
        Submodule.span ℝ ((Λ₀ ⊔ Λ' : Submodule ℤ E) : Set E) :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)) hrk
    exact ⟨hΛ'_le hx, hsp.ge (Submodule.subset_span (Submodule.mem_sup_right hx))⟩
  have heq : smoothTerm ε X s = M := hgreat.isLUB.sSup_eq
  exact ⟨heq ▸ hgreat, heq ▸ hsat⟩

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3 (opening claim, p. 23; #16720):
`smoothTerm ε X s` is the greatest `s`-smooth sublattice of `X` (for arbitrary `ε > 0`). -/
theorem isGreatest_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] :
    IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) :=
  (smoothTerm_spec hε hs).1

/-- `smoothTerm ε X s` is itself `s`-smooth (after [AnthropicLattices2026P02], Proposition 3.3,
p. 23; #16720). -/
theorem isSmooth_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] : IsSmooth ε s (smoothTerm ε X s) :=
  (smoothTerm_spec hε hs).1.1.2

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3 (primitivity, p. 23; #16720):
`smoothTerm ε X s` is a saturated sublattice of `X`. -/
theorem isSaturated_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] : IsSaturated (smoothTerm ε X s) X :=
  (smoothTerm_spec hε hs).2

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3 (monotonicity, p. 23; #16720):
the smoothing filtration `smoothTerm ε X s` is monotone in `s > 0` (omitting `0 < ε`). -/
theorem smoothTerm_mono {ε s s' : ℝ} {X : Submodule ℤ E}
    [DiscreteTopology X] (hle : s ≤ s') : smoothTerm ε X s ≤ smoothTerm ε X s' :=
  sSup_le_sSup fun Λ ⟨hΛX, hsm⟩ ↦
    have : DiscreteTopology Λ := DiscreteTopology.of_subset inferInstance hΛX
    ⟨hΛX, hsm.mono hle⟩

/-- If `0 < s ≤ s'` and `smoothTerm ε X s'` has no larger rank than `smoothTerm ε X s`, then the
two filtration terms coincide. -/
theorem smoothTerm_eq_of_spanRank_le {ε s s' : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] (hle : s ≤ s')
    (hrk : spanRank (smoothTerm ε X s') ≤ spanRank (smoothTerm ε X s)) :
    smoothTerm ε X s' = smoothTerm ε X s :=
  (((isSaturated_smoothTerm hε hs).of_le (smoothTerm_mono hle)
    (smoothTerm_le ε X s')).eq_of_finrank_span_le hrk).symm

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3(c) (p. 23; #16720): every dual vector
`w ∈ spanDual X` of norm `< η_ε(ℤ) / s` is orthogonal to `smoothTerm ε X s` (for arbitrary
`ε > 0`). -/
theorem inner_eq_zero_of_mem_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] {w : E} (hw : w ∈ spanDual X)
    (hlt : ‖w‖ < smoothingParameter intLatticeReal ε / s) :
    ∀ y ∈ smoothTerm ε X s, ⟪w, y⟫ = 0 := by
  intro y hy
  by_contra hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦ hne (by simp [h0])
  have : DiscreteTopology (smoothTerm ε X s) :=
    DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s)
  let G : Submodule ℤ ℝ := (smoothTerm ε X s).map ((innerₗ E w).restrictScalars ℤ)
  have hG_le : G ≤ intLatticeReal := by
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_intLatticeReal_iff _).2 ((mem_spanDual.1 hw).2 u (smoothTerm_le ε X s hu))
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal (G.comap (Algebra.linearMap ℤ ℝ))).principal
  have hG_eq : G = Submodule.span ℤ {(m : ℝ)} := by
    have hle_rng : G ≤ LinearMap.range (Algebra.linearMap ℤ ℝ) :=
      hG_le.trans fun r hr ↦ (mem_intLatticeReal_iff r).1 hr
    rw [← Submodule.map_comap_eq_of_le hle_rng, hm, Submodule.map_span]
    simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hmem : ⟪w, y⟫ ∈ Submodule.span ℤ {((0 : ℤ) : ℝ)} := hG_eq ▸ ⟨y, hy, rfl⟩
    simp [hne] at hmem
  have hsm : IsSmooth ε (‖w‖ * s) (Submodule.span ℤ {(m : ℝ)}) :=
    (isSmooth_smoothTerm hε hs).of_linearImage hw_pos (A := innerₗ E w)
      (fun u _ ↦ abs_real_inner_le_norm w u) hG_eq.le
      fun _ hz ↦ Submodule.subset_span (hG_eq.ge hz)
  have hwide := (isSmooth_span_singleton_iff hε (mul_pos hw_pos hs)).1 hsm
  have h1 : (1 : ℝ) ≤ ‖(m : ℝ)‖ :=
    (Real.norm_eq_abs _).symm ▸ (by exact_mod_cast Int.one_le_abs hm0)
  exact hlt.not_ge ((div_le_iff₀ hs).2
    ((le_mul_of_one_le_right (smoothingParameter_nonneg _ _) h1).trans hwide))

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3(d) (p. 24; #16720): if `‖A y‖ ≤ μ · ‖y‖`
on `span ℝ X_(s)`, then `A(X_(s)) ≤ (A X)_(μ s)` (omitting injectivity of `A` and allowing
arbitrary `ε > 0`). -/
theorem linearImage_smoothTerm_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {ε s μ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hμ : 0 < μ)
    {X : Submodule ℤ E} [DiscreteTopology X] {A : E →ₗ[ℝ] E'}
    (hA : ∀ y ∈ Submodule.span ℝ ((smoothTerm ε X s : Submodule ℤ E) : Set E), ‖A y‖ ≤ μ * ‖y‖) :
    (smoothTerm ε X s).map (A.restrictScalars ℤ) ≤
      smoothTerm ε (X.map (A.restrictScalars ℤ)) (μ * s) := by
  have : DiscreteTopology (smoothTerm ε X s) :=
    DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s)
  exact le_smoothTerm (Submodule.map_mono (smoothTerm_le ε X s))
    ((isSmooth_smoothTerm hε hs).of_linearImage hμ hA le_rfl
      fun _ hy ↦ Submodule.subset_span hy)

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3(e) (p. 24; #16720): if `X_(s) ≤ X' ≤ X`
and `s' ≤ s`, then `X'_(s') = X_(s')` (omitting `0 < ε`). -/
theorem smoothTerm_eq_of_le {ε s s' : ℝ} (hle' : s' ≤ s)
    {X' X : Submodule ℤ E} [DiscreteTopology X] (hX' : X' ≤ X)
    (hge : smoothTerm ε X s ≤ X') : smoothTerm ε X' s' = smoothTerm ε X s' :=
  le_antisymm
    (sSup_le_sSup fun _ ⟨hΛ, hsm⟩ ↦ ⟨hΛ.trans hX', hsm⟩)
    (sSup_le_sSup fun Λ ⟨hΛ, hsm⟩ ↦
      have : DiscreteTopology Λ := DiscreteTopology.of_subset inferInstance hΛ
      ⟨(le_smoothTerm hΛ (hsm.mono hle')).trans hge, hsm⟩)

private theorem smoothTerm_le_castSucc {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ}
    {b : Fin (k + 1) → E} (hli : LinearIndependent ℝ b)
    (hlt : s < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b (Fin.last k)‖) :
    smoothTerm ε (Submodule.span ℤ (Set.range b)) s ≤
      Submodule.span ℤ (Set.range (b ∘ Fin.castSucc)) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
  set g := gramSchmidt ℝ b (Fin.last k)
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 (gramSchmidt_ne_zero (Fin.last k) hli)
  set w : E := (‖g‖ ^ 2)⁻¹ • g
  have hw_dual : w ∈ spanDual (Submodule.span ℤ (Set.range b)) := by
    rw [mem_spanDual]
    refine ⟨Submodule.smul_mem _ _ (by
      rw [Submodule.span_span_of_tower ℤ ℝ, ← span_gramSchmidt ℝ b]
      exact Submodule.subset_span ⟨Fin.last k, rfl⟩), fun x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    refine ⟨c (Fin.last k), ?_⟩
    rw [real_inner_smul_left,
      inner_gramSchmidt_sum_zsmul b c (fun j hj ↦ absurd hj (Fin.le_last j).not_gt)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    change (c (Fin.last k) : ℝ) = (‖g‖ ^ 2)⁻¹ * ((c (Fin.last k) : ℝ) * ‖g‖ ^ 2)
    field_simp [hgpos.ne']
  have hw_short : ‖w‖ < smoothingParameter intLatticeReal ε / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm, sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hgpos.ne', mul_one, lt_div_iff₀ hs, inv_mul_lt_iff₀ hgpos, mul_comm]
    exact hlt
  intro y hy
  have hzero : ⟪w, y⟫ = 0 := inner_eq_zero_of_mem_smoothTerm hε hs hw_dual hw_short y hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (smoothTerm_le _ _ _ hy)
  rw [← hc, real_inner_smul_left, inner_gramSchmidt_sum_zsmul b c
    (fun j hj ↦ absurd hj (Fin.le_last j).not_gt)] at hzero
  have hclast : c (Fin.last k) = 0 := Int.cast_eq_zero.1 <| by
    have hne : (‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hgpos.ne')
    linear_combination hzero - (c (Fin.last k) : ℝ) * hne
  rw [← hc, Fin.sum_univ_castSucc, hclast, zero_smul, add_zero]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Gram–Schmidt tail-stripping step (after [AnthropicLattices2026P02], proof of Lemma 3.7(a),
p. 24, and proof of Theorem 4.5(b), p. 28; #16720): if every trailing Gram–Schmidt vector from
index `i` onward satisfies `s < η_ε(ℤ) · ‖b*ⱼ‖`, then `X_(s)` lies in the `ℤ`-span of the first
`i` basis vectors. -/
theorem smoothTerm_le_take {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k i : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b) (hi : i ≤ k)
    (hlt : ∀ j : Fin k, i ≤ (j : ℕ) →
      s < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖) :
    smoothTerm ε (Submodule.span ℤ (Set.range b)) s ≤
      Submodule.span ℤ (Set.range (b ∘ Fin.castLE hi)) := by
  induction k with
  | zero =>
    obtain rfl := Nat.le_zero.1 hi
    exact (smoothTerm_le _ _ _).trans (Submodule.span_mono fun _ ⟨j, _⟩ ↦ j.elim0)
  | succ k ih =>
    rcases hi.eq_or_lt with rfl | hlt_i
    · exact (smoothTerm_le _ _ _).trans (by simp)
    · have hik : i ≤ k := Nat.le_of_lt_succ hlt_i
      have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
      have hstrip := smoothTerm_le_castSucc hε hs hli (hlt (Fin.last k) (by simpa using hik))
      have heq := smoothTerm_eq_of_le le_rfl
        (Submodule.span_mono (Set.range_comp_subset_range _ _)) hstrip
      rw [← heq]
      change smoothTerm ε (Submodule.span ℤ (Set.range (b ∘ Fin.castSucc))) s ≤
        Submodule.span ℤ (Set.range ((b ∘ Fin.castSucc) ∘ Fin.castLE hik))
      refine ih (hli.comp _ (Fin.castSucc_injective k)) hik fun j hj ↦ ?_
      have hgs := gramSchmidt_comp (𝕜 := ℝ) b Fin.strictMono_castSucc (by
        rintro a c hac ⟨l, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac l.isLt⟩, rfl⟩) j
      exact hgs.symm ▸ hlt j.castSucc hj

/-- Step toward [AnthropicLattices2026P02], Proposition 3.3(b) (second claim, p. 23; #16720):
when `X_(s) ≠ X`, `s / η_ε(ℤ) < λ₁(X / X_(s))` (for arbitrary `ε > 0`; the general
nontrivial-sublattice exclusion is omitted here). -/
theorem lt_minimum_quotient_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X] (hne : smoothTerm ε X s ≠ X) :
    s / smoothingParameter intLatticeReal ε < minimum (quotientLattice (smoothTerm ε X s) X) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set N := smoothTerm ε X s
  have hsat : IsSaturated N X := isSaturated_smoothTerm hε hs
  have : DiscreteTopology (quotientLattice N X) := discreteTopology_quotientLattice hsat.1
  have hqne : quotientLattice N X ≠ ⊥ := fun hbot ↦ hne <| by
    have hrk : spanRank N + spanRank (quotientLattice N X) = spanRank X :=
      finrank_span_add_quotientLattice hsat.1
    rw [hbot, (spanRank_eq_zero_iff ⊥).2 rfl, add_zero] at hrk
    exact hsat.eq_of_finrank_span_le hrk.ge
  obtain ⟨x, hx, hx0, hxnorm⟩ := exists_norm_eq_minimum (L := quotientLattice N X) hqne
  rw [← hxnorm, div_lt_iff₀' (smoothingParameter_pos intLatticeReal hε)]
  by_contra! hle
  have hline : IsSmooth ε s (Submodule.span ℤ {x}) := isSmooth_span_singleton hε hx0 hle
  set P : Submodule ℤ E :=
    X ⊓ (Submodule.span ℤ {x}).comap
      (((Submodule.span ℝ (N : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  have hNP : N ≤ P := le_inf hsat.1 fun u hu ↦ Submodule.mem_comap.2 <| by
    change (Submodule.span ℝ (N : Set E))ᗮ.starProjection u ∈ Submodule.span ℤ {x}
    rw [Submodule.starProjection_orthogonal_apply_eq_zero (K := Submodule.span ℝ (N : Set E))
      (Submodule.subset_span hu)]
    exact zero_mem _
  have hqP : quotientLattice N P = Submodule.span ℤ {x} := by
    refine le_antisymm (fun _ ⟨_, hu, h⟩ ↦ h ▸ hu.2)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    obtain ⟨u, huX, hux⟩ := hx
    exact ⟨u, ⟨huX, Submodule.mem_comap.2 (hux.symm ▸ Submodule.mem_span_singleton_self x)⟩, hux⟩
  have : DiscreteTopology P := DiscreteTopology.of_subset inferInstance inf_le_left
  have hPsm : IsSmooth ε s P := (isSmooth_smoothTerm hε hs).extend hε hNP (hqP.symm ▸ hline)
  have hPle : P ≤ N := le_smoothTerm inf_le_left hPsm
  have hxP : x ∈ quotientLattice N P := hqP.symm ▸ Submodule.mem_span_singleton_self x
  obtain ⟨u, huN, rfl⟩ := Submodule.map_mono hPle hxP
  exact hx0 (Submodule.starProjection_orthogonal_apply_eq_zero (K := Submodule.span ℝ (N : Set E))
    (Submodule.subset_span huN))

/-- Step toward [AnthropicLattices2026P02], Definition 3.6 (p. 24; #16720): the `i`-th smoothing
minimum `𝔰_i(X)` is attained and strictly positive for `1 ≤ i ≤ spanRank X` (for arbitrary
`ε > 0`). -/
theorem isLeast_smoothingMinimum {ε : ℝ} (hε : 0 < ε) {X : Submodule ℤ E} [DiscreteTopology X]
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ spanRank X) :
    IsLeast {s | 0 < s ∧ i ≤ spanRank (smoothTerm ε X s)} (smoothingMinimum ε X i) := by
  set S : Set ℝ := {s | 0 < s ∧ i ≤ spanRank (smoothTerm ε X s)}
  have hne : S.Nonempty := by
    obtain ⟨b, hli, hsp⟩ := exists_basis_of_discrete X
    let M := ∑ j, ‖gramSchmidt ℝ b j‖
    let s₀ := smoothingParameter intLatticeReal ε * M + 1
    have hs₀ : 0 < s₀ := add_pos_of_nonneg_of_pos
      (mul_nonneg (smoothingParameter_nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      zero_lt_one
    have hsm : IsSmooth ε s₀ X := hsp ▸ IsSmooth.of_basis_gramSchmidt hε hs₀ hli fun j ↦
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun l ↦ ‖gramSchmidt ℝ b l‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
        (smoothingParameter_nonneg _ _)).trans (lt_add_one _).le
    exact ⟨s₀, hs₀, hi.trans (Submodule.finrank_mono
      (Submodule.span_mono (show (X : Set E) ⊆ _ from le_smoothTerm le_rfl hsm)))⟩
  have hlow : ∃ δ > 0, δ ∈ lowerBounds S := by
    have : DiscreteTopology (spanDual X) := discreteTopology_spanDual X
    obtain ⟨c, -, hc_sp⟩ := exists_basis_of_discrete (spanDual X)
    let B := ∑ j, ‖c j‖ + 1
    have hB : 0 < B :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
    refine ⟨smoothingParameter intLatticeReal ε / B,
      div_pos (smoothingParameter_pos intLatticeReal hε) hB, fun s ⟨hs, hri⟩ ↦ ?_⟩
    by_contra! hlt
    have hbot : smoothTerm ε X s = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy ↦ by
      have horth (j) : ⟪c j, y⟫ = 0 :=
        inner_eq_zero_of_mem_smoothTerm hε hs (hc_sp ▸ Submodule.subset_span ⟨j, rfl⟩)
          ((lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
            (lt_add_one _)).trans ((lt_div_iff₀ hs).2 (by linarith [(lt_div_iff₀ hB).1 hlt]))) y hy
      have hmem : y ∈ Submodule.span ℝ (Set.range c) := by
        rw [← Submodule.span_span_of_tower ℤ ℝ, hc_sp, span_spanDual]
        exact Submodule.subset_span (smoothTerm_le ε X s hy)
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      rw [show ⟪y, y⟫ = ⟪∑ j, r j • c j, y⟫ from congrArg (⟪·, y⟫) hr.symm, sum_inner]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, horth j, mul_zero]
    rw [hbot, (spanRank_eq_zero_iff ⊥).2 rfl] at hri
    omega
  obtain ⟨δ, hδpos, hδlow⟩ := hlow
  have hpos : 0 < smoothingMinimum ε X i := hδpos.trans_le (le_csInf hne hδlow)
  refine ⟨⟨hpos, ?_⟩, fun _ ↦ csInf_le ⟨δ, hδlow⟩⟩
  let r (s : ℝ) : ℕ := spanRank (smoothTerm ε X s)
  let s₁ := Function.argminOn r (Set.Ioi (smoothingMinimum ε X i)) Set.nonempty_Ioi
  have hs₁_gt : smoothingMinimum ε X i < s₁ := Function.argminOn_mem r _ Set.nonempty_Ioi
  have hle_s : smoothTerm ε X s₁ ≤ smoothTerm ε X (smoothingMinimum ε X i) := by
    have : DiscreteTopology (smoothTerm ε X s₁) :=
      DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s₁)
    refine le_smoothTerm (smoothTerm_le ε X s₁) (IsSmooth.of_forall_gt hpos fun s' hs' ↦ ?_)
    rcases le_total s' s₁ with hle' | hle'
    · rw [smoothTerm_eq_of_spanRank_le hε (hpos.trans hs') hle' (Function.argminOn_le r _ hs')]
      exact isSmooth_smoothTerm hε (hpos.trans hs')
    · exact (isSmooth_smoothTerm hε (hpos.trans hs₁_gt)).mono hle'
  obtain ⟨s₂, ⟨hs₂pos, hs₂rk⟩, hs₂lt⟩ := exists_lt_of_csInf_lt hne hs₁_gt
  exact hs₂rk.trans <| (Submodule.finrank_mono (Submodule.span_mono
    (show (_ : Set E) ⊆ _ from smoothTerm_mono hs₂lt.le))).trans
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hle_s)))

/-- Step toward [AnthropicLattices2026P02], Section 3 (after Definition 3.6, p. 24; #16720): for
`0 < s` and `i ≤ spanRank X`, `𝔰_i(X) ≤ s` iff `i ≤ spanRank (smoothTerm ε X s)`. -/
theorem smoothingMinimum_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] {i : ℕ} (hi : i ≤ spanRank X) :
    smoothingMinimum ε X i ≤ s ↔ i ≤ spanRank (smoothTerm ε X s) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have h0 : smoothingMinimum ε X 0 = 0 := by
      have hset : {t : ℝ | 0 < t ∧ 0 ≤ spanRank (smoothTerm ε X t)} = Set.Ioi 0 :=
        Set.ext fun t ↦ by simp
      rw [smoothingMinimum, hset, csInf_Ioi]
    simp [h0, hs.le]
  obtain ⟨⟨hpos, hrk⟩, hleast⟩ := isLeast_smoothingMinimum hε hi1 hi
  exact ⟨fun h ↦ hrk.trans (Submodule.finrank_mono
    (Submodule.span_mono (show (_ : Set E) ⊆ _ from smoothTerm_mono h))),
    fun h ↦ hleast ⟨hs, h⟩⟩

/-- Every smoothing minimum `𝔰_i(X)` (`1 ≤ i ≤ spanRank X`) is strictly positive (after
[AnthropicLattices2026P02], Definition 3.6, p. 24; #16720). -/
theorem smoothingMinimum_pos {ε : ℝ} (hε : 0 < ε) {X : Submodule ℤ E} [DiscreteTopology X]
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ spanRank X) : 0 < smoothingMinimum ε X i :=
  (isLeast_smoothingMinimum hε hi1 hi).1.1

/-- Step toward [AnthropicLattices2026P02], Lemma 3.7(a) (first sentence, p. 24; #16720): for any
`ℤ`-basis `b : Fin k → E` of `X` and `i : Fin k`,
`η_ε(ℤ) · inf_{j ≥ i} ‖b*ⱼ‖ ≤ 𝔰_{i+1}(X) ≤ η_ε(ℤ) · sup_{j ≤ i} ‖b*ⱼ‖` (0-indexed; the `λᵢ(X)`
and `η_ε(X)` bounds are omitted for arbitrary rank). -/
theorem smoothingMinimum_bounds_gramSchmidt {ε : ℝ} (hε : 0 < ε) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b) {X : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = X)
    (i : Fin k) :
    (∃ j, i ≤ j ∧ smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ ≤
        smoothingMinimum ε X ((i : ℕ) + 1)) ∧
      ∃ j, j ≤ i ∧ smoothingMinimum ε X ((i : ℕ) + 1) ≤
        smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ := by
  have : DiscreteTopology X := hspan ▸ discreteTopology_span_int hli
  have hrkX : spanRank X = k := finrank_span_eq_of_basis hli hspan
  have hi : (i : ℕ) + 1 ≤ spanRank X := hrkX ▸ i.isLt
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  constructor
  · obtain ⟨j, hj, hmin⟩ := (Finset.Ici i).exists_mem_eq_inf' Finset.nonempty_Ici
      (‖gramSchmidt ℝ b ·‖)
    refine ⟨j, Finset.mem_Ici.1 hj, ?_⟩
    by_contra! hlt
    have hstrip := smoothTerm_le_take hε (smoothingMinimum_pos hε (Nat.le_add_left 1 i) hi)
      hli i.isLt.le fun l hl ↦ hlt.trans_le (mul_le_mul_of_nonneg_left
        (hmin.symm ▸ Finset.inf'_le (‖gramSchmidt ℝ b ·‖) (Finset.mem_Ici.2 hl)) hη.le)
    rw [hspan] at hstrip
    have h1 := (isLeast_smoothingMinimum hε (Nat.le_add_left 1 i) hi).1.2
    have h2 : spanRank (Submodule.span ℤ (Set.range (b ∘ Fin.castLE i.isLt.le))) = i :=
      finrank_span_eq_of_basis (hli.comp _ (Fin.castLE_injective _)) rfl
    have h3 : spanRank (smoothTerm ε X (smoothingMinimum ε X ((i : ℕ) + 1))) ≤ i :=
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hstrip))).trans_eq h2
    omega
  · obtain ⟨j, hj, hmax⟩ := (Finset.Iic i).exists_mem_eq_sup' Finset.nonempty_Iic
      (‖gramSchmidt ℝ b ·‖)
    refine ⟨j, Finset.mem_Iic.1 hj, ?_⟩
    have hpos : 0 < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ :=
      mul_pos hη (norm_pos_iff.2 (gramSchmidt_ne_zero j hli))
    let b' : Fin ((i : ℕ) + 1) → E := b ∘ Fin.castLE i.isLt
    have hli' : LinearIndependent ℝ b' := hli.comp _ (Fin.castLE_injective _)
    have hgs' (l : Fin ((i : ℕ) + 1)) :
        gramSchmidt ℝ b' l = gramSchmidt ℝ b (Fin.castLE i.isLt l) :=
      gramSchmidt_comp b (Fin.strictMono_castLE _) (by
        rintro a c hac ⟨m, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac m.isLt⟩, rfl⟩) l
    have hsm : IsSmooth ε (smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖)
        (Submodule.span ℤ (Set.range b')) :=
      IsSmooth.of_basis_gramSchmidt hε hpos hli' fun l ↦ mul_le_mul_of_nonneg_left
        (hgs' l ▸ hmax.symm ▸ Finset.le_sup' (‖gramSchmidt ℝ b ·‖)
          (Finset.mem_Iic.2 (Nat.le_of_lt_succ l.isLt))) hη.le
    have hle : Submodule.span ℤ (Set.range b') ≤ smoothTerm ε X _ :=
      le_smoothTerm (hspan ▸ Submodule.span_mono (Set.range_comp_subset_range _ _)) hsm
    rw [smoothingMinimum_le_iff hε hpos hi]
    exact (finrank_span_eq_of_basis hli' rfl).symm.le.trans
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hle)))

private theorem lt_smoothingMinimum_succ {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X] (hlt : spanRank (smoothTerm ε X s) < spanRank X) :
    s < smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1) :=
  not_le.1 fun h ↦ ((smoothingMinimum_le_iff hε hs hlt).1 h).not_gt (Nat.lt_succ_self _)

/-- Step toward [AnthropicLattices2026P02], Lemma 3.7(b) (p. 24; #16720):
`𝔰_{rk X_(s)+1}(X) / η_ε(ℤ) ≤ λ₁(X / X_(s))`. -/
private theorem smoothingMinimum_div_le_minimum_quotient {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X]
    (hlt : spanRank (smoothTerm ε X s) < spanRank X) :
    smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1) /
        smoothingParameter intLatticeReal ε ≤
      minimum (quotientLattice (smoothTerm ε X s) X) := by
  have hη := smoothingParameter_pos intLatticeReal hε
  have hs_lt := lt_smoothingMinimum_succ hε hs hlt
  rw [div_le_iff₀ hη]
  refine le_of_forall_lt_imp_le_of_dense fun s' hs' ↦ ?_
  have hmpos : 0 < max s s' := hs.trans_le (le_max_left s s')
  have hrk : spanRank (smoothTerm ε X (max s s')) ≤ spanRank (smoothTerm ε X s) :=
    Nat.le_of_lt_succ (not_le.1 fun h ↦
      ((smoothingMinimum_le_iff hε hmpos hlt).2 h).not_gt (max_lt hs_lt hs'))
  have hfirst := lt_minimum_quotient_smoothTerm hε hmpos fun h ↦ (h ▸ hrk).not_gt hlt
  rw [smoothTerm_eq_of_spanRank_le hε hs (le_max_left s s') hrk] at hfirst
  exact (le_max_right s s').trans ((div_lt_iff₀ hη).1 hfirst).le

private theorem block_prod_le_gramSchmidt {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X]
    (hlt : spanRank (smoothTerm ε X s) < spanRank X)
    {kB : ℕ} {qB : Fin kB → E} (hqB_li : LinearIndependent ℝ qB)
    (hqB_span : Submodule.span ℤ (Set.range qB) =
      quotientLattice (smoothTerm ε X s)
        (smoothTerm ε X (smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1)))) :
    ∏ j ∈ Finset.Ioc (spanRank (smoothTerm ε X s))
        (spanRank (smoothTerm ε X (smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1)))),
        smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
      ∏ i, ‖gramSchmidt ℝ qB i‖ := by
  set s₁ := smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1)
  set B := quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)
  have hss₁ : s < s₁ := lt_smoothingMinimum_succ hε hs hlt
  have hs₁ : 0 < s₁ := hs.trans hss₁
  have hr₁_gt : spanRank (smoothTerm ε X s) < spanRank (smoothTerm ε X s₁) :=
    (isLeast_smoothingMinimum hε (Nat.le_add_left 1 _) hlt).1.2
  have hr₁_le : spanRank (smoothTerm ε X s₁) ≤ spanRank X :=
    Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s₁))
  have hadd : spanRank (smoothTerm ε X s) + kB = spanRank (smoothTerm ε X s₁) :=
    finrank_span_eq_of_basis hqB_li hqB_span ▸
      finrank_span_add_quotientLattice (smoothTerm_mono hss₁.le)
  have hmin_le : minimum (quotientLattice (smoothTerm ε X s) X) ≤ minimum B :=
    (le_minimum_iff (L := B) fun h0 ↦ (by omega : kB ≠ 0)
      (finrank_span_eq_of_basis hqB_li hqB_span ▸
        h0.symm ▸ (spanRank_eq_zero_iff ⊥).2 rfl)).2 fun x hxB hx0 ↦
      minimum_le_norm (Submodule.map_mono (smoothTerm_le ε X s₁) hxB) hx0
  have hsqrt_pos : 0 < Real.sqrt (spanRank X) :=
    Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < spanRank X))
  have hbound : s₁ / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
      (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) :=
    calc s₁ / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X))
        = s₁ / smoothingParameter intLatticeReal ε / Real.sqrt (spanRank X) := (div_div _ _ _).symm
      _ ≤ minimum B / Real.sqrt (spanRank X) := by
          gcongr
          exact (smoothingMinimum_div_le_minimum_quotient hε hs hlt).trans hmin_le
      _ ≤ (Real.sqrt kB * (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹)) /
            Real.sqrt (spanRank X) := by
          gcongr
          exact minimum_le_sqrt_mul_prod_gramSchmidt_rpow (by omega) hqB_li hqB_span
      _ ≤ (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) := (div_le_iff₀ hsqrt_pos).2 (by
          rw [mul_comm]
          gcongr
          exact_mod_cast (by omega : kB ≤ spanRank X))
  calc ∏ j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
          smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X))
      ≤ ∏ _j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
          (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Real.sInf_nonneg fun _ h ↦ h.1.le)
          (mul_nonneg (smoothingParameter_nonneg _ _) hsqrt_pos.le)) fun j hj ↦
          (div_le_div_of_nonneg_right
            ((smoothingMinimum_le_iff hε hs₁ ((Finset.mem_Ioc.1 hj).2.trans hr₁_le)).2
              (Finset.mem_Ioc.1 hj).2)
            (mul_nonneg (smoothingParameter_nonneg _ _) hsqrt_pos.le)).trans hbound
    _ = ∏ i, ‖gramSchmidt ℝ qB i‖ := by
        rw [Finset.prod_const, Nat.card_Ioc, show spanRank (smoothTerm ε X s₁) -
            spanRank (smoothTerm ε X s) = kB by omega,
          Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by omega)]

/-- Step toward [AnthropicLattices2026P02], Lemma 3.7(b) (pp. 24–25; #16720): for every `s > 0`
and any `ℤ`-basis `q : Fin r → E` of `quotientLattice (smoothTerm ε X s) X`,
`∏_{i ∈ (rk X_(s), rk X]} 𝔰_i(X) / (η_ε(ℤ) · √(rk X)) ≤ ∏ j, ‖q*ⱼ‖` (encoding `det(X / X_(s))`
via the Gram–Schmidt product after Fact 2.1(f), p. 20). -/
theorem prod_smoothingMinimum_le_prod_gramSchmidt {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X] {r : ℕ} {q : Fin r → E}
    (hq_li : LinearIndependent ℝ q)
    (hq_span : Submodule.span ℤ (Set.range q) = quotientLattice (smoothTerm ε X s) X) :
    ∏ i ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank X),
        smoothingMinimum ε X i / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
      ∏ j, ‖gramSchmidt ℝ q j‖ := by
  induction he : spanRank X - spanRank (smoothTerm ε X s) using Nat.strong_induction_on
      generalizing s r with
  | _ m ih =>
    have hsat := isSaturated_smoothTerm (X := X) hε hs
    have hrk_le : spanRank (smoothTerm ε X s) ≤ spanRank X :=
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s))
    rcases hrk_le.eq_or_lt with htop | hlt
    · have h1 : spanRank (smoothTerm ε X s) + r = spanRank X :=
        finrank_span_eq_of_basis hq_li hq_span ▸ finrank_span_add_quotientLattice hsat.1
      obtain rfl : r = 0 := by omega
      rw [htop, Finset.Ioc_self, Finset.prod_empty, Finset.univ_eq_empty, Finset.prod_empty]
    set k₀ := spanRank (smoothTerm ε X s)
    set s₁ := smoothingMinimum ε X (k₀ + 1)
    have hss₁ : s < s₁ := lt_smoothingMinimum_succ hε hs hlt
    have hs₁ : 0 < s₁ := hs.trans hss₁
    have hr₁_gt : k₀ < spanRank (smoothTerm ε X s₁) :=
      (isLeast_smoothingMinimum hε (Nat.le_add_left 1 k₀) hlt).1.2
    have hr₁_le : spanRank (smoothTerm ε X s₁) ≤ spanRank X :=
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s₁))
    have hsat₁ := isSaturated_smoothTerm (X := X) hε hs₁
    have hsat' := hsat.of_le (smoothTerm_mono hss₁.le) hsat₁.1
    have : DiscreteTopology (smoothTerm ε X s) := DiscreteTopology.of_subset inferInstance hsat.1
    have : DiscreteTopology (smoothTerm ε X s₁) := DiscreteTopology.of_subset inferInstance hsat₁.1
    have := discreteTopology_quotientLattice hsat'.1
    have := discreteTopology_quotientLattice hsat₁.1
    obtain ⟨b, hb_li, hb_sp⟩ := exists_basis_of_discrete X
    obtain ⟨b₀, hb₀_li, hb₀_sp⟩ := exists_basis_of_discrete (smoothTerm ε X s)
    obtain ⟨b₁, hb₁_li, hb₁_sp⟩ := exists_basis_of_discrete (smoothTerm ε X s₁)
    obtain ⟨qB, hqB_li, hqB_sp⟩ :=
      exists_basis_of_discrete (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁))
    obtain ⟨q₁, hq₁_li, hq₁_sp⟩ :=
      exists_basis_of_discrete (quotientLattice (smoothTerm ε X s₁) X)
    have hsplit : ∏ j, ‖gramSchmidt ℝ q j‖ =
        (∏ j, ‖gramSchmidt ℝ qB j‖) * ∏ j, ‖gramSchmidt ℝ q₁ j‖ :=
      mul_left_cancel₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.2 (gramSchmidt_ne_zero i hb₀_li)).ne'
        (by rw [← hsat.prod_norm_gramSchmidt_eq_mul hb_li hb_sp hb₀_li hb₀_sp hq_li hq_span,
          ← mul_assoc,
          ← hsat'.prod_norm_gramSchmidt_eq_mul hb₁_li hb₁_sp hb₀_li hb₀_sp hqB_li hqB_sp,
          ← hsat₁.prod_norm_gramSchmidt_eq_mul hb_li hb_sp hb₁_li hb₁_sp hq₁_li hq₁_sp])
    rw [hsplit, ← Finset.prod_Ioc_consecutive _ hr₁_gt.le hr₁_le]
    exact mul_le_mul (block_prod_le_gramSchmidt hε hs hlt hqB_li hqB_sp)
      (ih (spanRank X - spanRank (smoothTerm ε X s₁)) (by omega) hs₁ hq₁_li hq₁_sp rfl)
      (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Real.sInf_nonneg fun _ h ↦ h.1.le)
        (mul_nonneg (smoothingParameter_nonneg _ _) (Real.sqrt_nonneg _)))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### Step toward Lemma 3.10: Dyadic scale cover from a Gram–Schmidt step bound -/

omit [FiniteDimensional ℝ E] in
private theorem norm_gramSchmidt_le_of_step {k : ℕ} {b : Fin k → E}
    (hstep : ∀ i j : Fin k, (j : ℕ) = i + 1 → ‖gramSchmidt ℝ b i‖ ≤ 2 * ‖gramSchmidt ℝ b j‖)
    {i j : Fin k} (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ≤ (2 : ℝ) ^ ((j : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b j‖ := by
  have h (d : ℕ) : ∀ {j : Fin k}, (j : ℕ) = (i : ℕ) + d →
      ‖gramSchmidt ℝ b i‖ ≤ (2 : ℝ) ^ d * ‖gramSchmidt ℝ b j‖ := by
    induction d with
    | zero =>
      intro j hj
      simp [Fin.ext hj]
    | succ d ih =>
      intro j hj
      let j' : Fin k := ⟨(i : ℕ) + d, by omega⟩
      calc ‖gramSchmidt ℝ b i‖ ≤ (2 : ℝ) ^ d * ‖gramSchmidt ℝ b j'‖ := ih rfl
        _ ≤ (2 : ℝ) ^ d * (2 * ‖gramSchmidt ℝ b j‖) := by
            gcongr
            exact hstep j' j (by simp [j', hj, Nat.add_assoc])
        _ = (2 : ℝ) ^ (d + 1) * ‖gramSchmidt ℝ b j‖ := by ring
  exact h ((j : ℕ) - (i : ℕ)) (Nat.add_sub_of_le (Fin.le_def.1 hij)).symm

/-- Dyadic scale-cover step toward [AnthropicLattices2026P02], Lemma 3.10 (p. 25) and
Corollary 4.6(a) (p. 28) (#16720): given a `ℤ`-basis `b : Fin k → E` of `X` with
`‖b*ᵢ‖ ≤ 2 · ‖b*_{i+1}‖` (weaker than Siegel/`3/4`-LLL-reduced), every nonzero `x ∈ X_(s)`
(`s > 0`) lies in `X_(η_ε(ℤ) · 2^j)` for some `j : ℤ` and `l : Fin k` with
`2⁻ᵏ ‖b*ₗ‖ ≤ 2^j ≤ 2^k ‖b*ₗ‖` and `η_ε(ℤ) · 2^j ≤ 2 s` (omitting `|D| ≤ n(2n + 1)` and per-`i`
`sᵢ(X)` bounds). -/
theorem exists_dyadic_scale_mem {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b)
    (hstep : ∀ i j : Fin k, (j : ℕ) = i + 1 → ‖gramSchmidt ℝ b i‖ ≤ 2 * ‖gramSchmidt ℝ b j‖)
    {X : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = X)
    {x : E} (hx : x ∈ smoothTerm ε X s) (hx0 : x ≠ 0) :
    ∃ j : ℤ, (∃ l : Fin k, (2 : ℝ)⁻¹ ^ k * ‖gramSchmidt ℝ b l‖ ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b l‖) ∧
      x ∈ smoothTerm ε X (smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j) ∧
      smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j ≤ 2 * s := by
  have : DiscreteTopology X := hspan ▸ discreteTopology_span_int hli
  have hrkX : spanRank X = k := finrank_span_eq_of_basis hli hspan
  set r := spanRank (smoothTerm ε X s)
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h0 ↦
    hx0 (by simpa [(spanRank_eq_zero_iff _).1 h0] using hx)
  have hr_le : r ≤ k := hrkX ▸ Submodule.finrank_mono
    (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s))
  let idx : Fin k := ⟨r - 1, by omega⟩
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  obtain ⟨⟨j₁, hle₁, hlo⟩, ⟨j₂, hle₂, hhi⟩⟩ := smoothingMinimum_bounds_gramSchmidt hε hli hspan idx
  have hidx_succ : (idx : ℕ) + 1 = r := Nat.sub_add_cancel hr1
  rw [hidx_succ] at hlo hhi
  set y := smoothingMinimum ε X r / smoothingParameter intLatticeReal ε
  have hy_pos : 0 < y := div_pos (smoothingMinimum_pos hε hr1 (hrkX ▸ hr_le)) hη
  let j : ℤ := Int.clog 2 y
  have hj_lo : y ≤ (2 : ℝ) ^ j := Int.self_le_zpow_clog one_lt_two y
  have hj_hi : (2 : ℝ) ^ j < 2 * y := by
    have hprev : (2 : ℝ) ^ (j - 1) < y := Int.zpow_pred_clog_lt_self one_lt_two hy_pos
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hprev
    linarith
  have habove : ‖gramSchmidt ℝ b idx‖ ≤ (2 : ℝ) ^ k * y :=
    calc ‖gramSchmidt ℝ b idx‖ ≤ (2 : ℝ) ^ ((j₁ : ℕ) - (idx : ℕ)) * ‖gramSchmidt ℝ b j₁‖ :=
          norm_gramSchmidt_le_of_step hstep hle₁
      _ ≤ (2 : ℝ) ^ k * y := by
          gcongr
          · norm_num
          · omega
          · exact (le_div_iff₀' hη).2 hlo
  have hbelow : y ≤ (2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖ :=
    calc y ≤ (2 : ℝ) ^ ((idx : ℕ) - (j₂ : ℕ)) * ‖gramSchmidt ℝ b idx‖ :=
          ((div_le_iff₀' hη).2 hhi).trans (norm_gramSchmidt_le_of_step hstep hle₂)
      _ ≤ (2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _)
  have hsm_pos : 0 < smoothingMinimum ε X r := smoothingMinimum_pos hε hr1 (hrkX ▸ hr_le)
  have hsm_le_s : smoothingMinimum ε X r ≤ s :=
    (smoothingMinimum_le_iff hε hs (hrkX ▸ hr_le)).2 le_rfl
  have hx_at_sm : x ∈ smoothTerm ε X (smoothingMinimum ε X r) :=
    (smoothTerm_eq_of_spanRank_le hε hsm_pos hsm_le_s
      (isLeast_smoothingMinimum hε hr1 (hrkX ▸ hr_le)).1.2) ▸ hx
  refine ⟨j, ⟨idx, ?_, ?_⟩,
    smoothTerm_mono ((div_le_iff₀' hη).1 hj_lo) hx_at_sm, ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact habove.trans (mul_le_mul_of_nonneg_left hj_lo (by positivity))
  · calc (2 : ℝ) ^ j ≤ 2 * y := hj_hi.le
      _ ≤ 2 * ((2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖) := by gcongr
      _ = (2 : ℝ) ^ k * ‖gramSchmidt ℝ b idx‖ := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · calc smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j
        ≤ smoothingParameter intLatticeReal ε * (2 * y) := by gcongr
      _ = 2 * smoothingMinimum ε X r := by
          rw [mul_left_comm, mul_div_cancel₀ _ hη.ne']
      _ ≤ 2 * s := by linarith

end FiltrationProps

section Witnesses

private example {ε : ℝ} (hε : 0 < ε) :
    IsSmooth ε (smoothingParameter intLatticeReal ε) (Submodule.span ℤ {(1 : ℝ)}) ∧
      ¬ IsSmooth ε (smoothingParameter intLatticeReal ε / 2) (Submodule.span ℤ {(1 : ℝ)}) ∧
      smoothingMinimum ε intLatticeReal 1 = smoothingParameter intLatticeReal ε := by
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  refine ⟨(isSmooth_span_singleton_iff hε hη).2 (by simp), fun hhalf ↦ ?_, ?_⟩
  · have hle := (isSmooth_span_singleton_iff hε (by positivity)).1 hhalf
    simp only [norm_one, mul_one] at hle
    linarith
  · have hsp : Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ (1 : ℝ)) = intLatticeReal := by
      ext x
      rw [mem_intLatticeReal_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, by simpa using hc⟩,
        fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, by simpa using hk⟩⟩
    obtain ⟨⟨j₁, -, hlo⟩, ⟨j₂, -, hhi⟩⟩ := smoothingMinimum_bounds_gramSchmidt hε
      (Fintype.linearIndependent_iff.2 fun g hg i ↦ by
        fin_cases i
        simpa using hg) hsp 0
    obtain rfl := Subsingleton.elim j₁ 0
    obtain rfl := Subsingleton.elim j₂ 0
    simp only [Fin.isValue, Fin.val_zero, zero_add] at hlo hhi
    rw [← bot_eq_zero, gramSchmidt_bot ℝ (fun _ : Fin 1 ↦ (1 : ℝ)), norm_one, mul_one] at hlo hhi
    exact le_antisymm hhi hlo

end Witnesses

end Cslib.ForMathlib.ZLattice
