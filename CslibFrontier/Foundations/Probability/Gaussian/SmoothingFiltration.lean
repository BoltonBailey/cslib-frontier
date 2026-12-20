/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter

/-!
# The smoothing filtration of a lattice

For a `ℤ`-submodule `Λ` of a real inner product space, `Cslib.ForMathlib.ZLattice.spanDual Λ` is
the dual of `Λ` taken inside the real span of `Λ`: the vectors `y` of that span with `⟪y, x⟫ ∈ ℤ`
for every `x ∈ Λ`. Unlike `LinearMap.BilinForm.dualSubmodule`, this is the right dual for lattices
of arbitrary rank, and it agrees with `dualSubmodule` on full-rank lattices
(`Cslib.ForMathlib.ZLattice.spanDual_eq_dualSubmodule`).

Following Definitions 3.1, 3.4 and 3.6 of the second paper of `anthropics/formal-math/lattices`
(*Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*), a lattice `Λ`
is smooth at positive width `s` relative to `ε` (`Cslib.ForMathlib.ZLattice.IsSmooth`) when every
subgroup `W` of its dual has mass `ρ_{1/s}(W) ≤ (1 + ε)^{rk W}`. The term `L_(s)` of the smoothing
filtration of a lattice `L` (`Cslib.ForMathlib.ZLattice.smoothTerm`) is the supremum of the smooth
subgroups of `L`, and the `i`-th smoothing minimum `𝔰_i(L)`
(`Cslib.ForMathlib.ZLattice.smoothingMinimum`) is the infimum of positive widths for which `L_(s)`
has rank at least `i`. The rank is the dimension of the real span
(`Cslib.ForMathlib.ZLattice.spanRank`), which agrees with lattice rank for a discrete subgroup.

The basic comparison with the successive minima goes through lines: a line `ℤ ∙ x` is smooth at
every width `s ≥ η_ε(ℤ) · ‖x‖` (`Cslib.ForMathlib.ZLattice.isSmooth_span_singleton`), where
`η_ε(ℤ)` is the smoothing parameter of `ℤ ⊂ ℝ`
(`ZLattice.smoothingParameter ZLattice.intLatticeReal ε`). Hence every lattice vector `x` lies in
`L_(s)` once `s ≥ η_ε(ℤ) · ‖x‖` (`Cslib.ForMathlib.ZLattice.mem_smoothTerm`), and
`𝔰_i(L) ≤ η_ε(ℤ) · λ_i(L)` (`Cslib.ForMathlib.ZLattice.smoothingMinimum_le`). At the other end, a
full-rank lattice is its own filtration term from its smoothing parameter on
(`Cslib.ForMathlib.ZLattice.smoothTerm_eq_self`).

## Main definitions

* `Cslib.ForMathlib.ZLattice.spanDual`: the dual of a lattice inside its real span.
* `Cslib.ForMathlib.ZLattice.spanRank`: the dimension of the real span of a subgroup.
* `Cslib.ForMathlib.ZLattice.IsSmooth`: smoothness of a lattice at width `s` relative to `ε`
  (Definition 3.1).
* `Cslib.ForMathlib.ZLattice.smoothTerm`: the term `L_(s)` of the smoothing filtration
  (Definition 3.4).
* `Cslib.ForMathlib.ZLattice.smoothingMinimum`: the smoothing minimum `𝔰_i(L)` (Definition 3.6).

## Main results

* `Cslib.ForMathlib.ZLattice.spanDual_eq_dualSubmodule`: on full-rank lattices `spanDual` is
  `dualSubmodule`.
* `Cslib.ForMathlib.ZLattice.isSmooth_span_singleton`: `ℤ ∙ x` is smooth at every
  `s ≥ η_ε(ℤ) · ‖x‖`.
* `Cslib.ForMathlib.ZLattice.mem_smoothTerm`: `x ∈ L_(s)` for `x ∈ L` and `s ≥ η_ε(ℤ) · ‖x‖`.
* `Cslib.ForMathlib.ZLattice.smoothTerm_eq_self`: `L_(s) = L` for a full-rank lattice and
  `s ≥ η_ε(L)`.
* `Cslib.ForMathlib.ZLattice.smoothingMinimum_le`: `𝔰_i(L) ≤ η_ε(ℤ) · λ_i(L)` for `i ≤ rk L`.
* `Cslib.ForMathlib.ZLattice.smoothingMinimum_le_smoothingParameter`: `𝔰_n(L) ≤ η_ε(L)` for
  `n = rk L`.

## References

* The second paper of the `anthropics/formal-math/lattices` collection, *Approximate search SVP
  reduces to SIS and SIVP and, quantumly, to LWE and GapSVP* (Section 3), and its Lean statements
  [P02.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P02.lean)
  (Apache-2.0); the definitions here are restated on this library's lattice and Gaussian API, and
  the proofs are new.
* [MicciancioRegev2007] for the smoothing parameter.
-/

public section

open Module ProbabilityTheory ZLattice
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

/-- The rank of a subgroup `W`, measured as the dimension of its real span. For a discrete
subgroup of a finite-dimensional space this is its rank as a lattice. -/
@[expose] noncomputable def spanRank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℤ E) : ℕ :=
  finrank ℝ (Submodule.span ℝ (W : Set E))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual of `Λ` inside its real span: the vectors `y` of `span ℝ Λ` whose inner product with
every `x ∈ Λ` is an integer. -/
@[expose] noncomputable def spanDual (Λ : Submodule ℤ E) : Submodule ℤ E :=
  (Submodule.span ℝ (Λ : Set E)).restrictScalars ℤ ⊓
    LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ

theorem mem_spanDual {Λ : Submodule ℤ E} {y : E} :
    y ∈ spanDual Λ ↔
      y ∈ Submodule.span ℝ (Λ : Set E) ∧ ∀ x ∈ Λ, ∃ n : ℤ, (n : ℝ) = ⟪y, x⟫ := by
  simp [spanDual, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one]

/-- On a full-rank lattice the dual inside the span is the whole dual. -/
theorem spanDual_eq_dualSubmodule (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    spanDual L = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
  rw [spanDual, IsZLattice.span_top, Submodule.restrictScalars_top, top_inf_eq]

/-- `Λ` is smooth at positive width `s` relative to `ε`: every subgroup `W` of the dual of `Λ`
inside its span has Gaussian mass `ρ_{1/s}(W) ≤ (1 + ε)^{rk W}`. -/
@[expose] def IsSmooth (ε s : ℝ) (Λ : Submodule ℤ E) : Prop :=
  0 < s ∧ ∀ W ≤ spanDual Λ, gaussianMass W (1 / s) 0 ≤ (1 + ε) ^ spanRank W

/-- The term `L_(s)` of the smoothing filtration: the supremum of the subgroups of `L` that are
smooth at width `s` relative to `ε`. -/
@[expose] noncomputable def smoothTerm (ε : ℝ) (L : Submodule ℤ E) (s : ℝ) : Submodule ℤ E :=
  sSup {Λ | Λ ≤ L ∧ IsSmooth ε s Λ}

-- Nonpositive widths admit no smooth subgroup, so the filtration term is trivial.
private example (ε : ℝ) (L : Submodule ℤ E) {s : ℝ} (hs : s ≤ 0) :
    smoothTerm ε L s = ⊥ := by
  apply le_bot_iff.mp
  unfold smoothTerm
  exact sSup_le fun _ h => (hs.not_gt h.2.1).elim

/-- The `i`-th smoothing minimum is the infimum of positive widths at which `L_(s)` has
rank at least `i`. It is zero for `i = 0` and also when no width qualifies, by the empty
real infimum convention. Attainment is a separate question. -/
@[expose] noncomputable def smoothingMinimum (ε : ℝ) (L : Submodule ℤ E) (i : ℕ) : ℝ :=
  sInf {s | 0 < s ∧ i ≤ spanRank (smoothTerm ε L s)}

theorem smoothTerm_le (ε : ℝ) (L : Submodule ℤ E) (s : ℝ) : smoothTerm ε L s ≤ L :=
  sSup_le fun _ h ↦ h.1

theorem le_smoothTerm {ε s : ℝ} {Λ L : Submodule ℤ E} (hΛ : Λ ≤ L) (h : IsSmooth ε s Λ) :
    Λ ≤ smoothTerm ε L s :=
  le_sSup ⟨hΛ, h⟩

private theorem smoothingMinimum_zero (ε : ℝ) (L : Submodule ℤ E) :
    smoothingMinimum ε L 0 = 0 := by
  have h : {s : ℝ | 0 < s ∧ 0 ≤ spanRank (smoothTerm ε L s)} = Set.Ioi 0 := by
    ext s
    simp
  rw [smoothingMinimum, h, csInf_Ioi]

omit [InnerProductSpace ℝ E] in
private theorem gaussianMass_bot (t : ℝ) : gaussianMass (⊥ : Submodule ℤ E) t 0 = 1 := by
  rw [gaussianMass, tsum_eq_single 0 fun w hw ↦ absurd (Subsingleton.elim w 0) hw]
  simp [gaussianWeight]

/-- Gaussian mass is monotone along an inclusion into a discrete subgroup. -/
private theorem gaussianMass_mono_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W D : Submodule ℤ E} [DiscreteTopology D] (hWD : W ≤ D)
    {t : ℝ} (ht : 0 < t) : gaussianMass W t 0 ≤ gaussianMass D t 0 :=
  tsum_comp_le_tsum_of_inj (summable_gaussianWeight D t ht 0)
    (fun _ ↦ (gaussianWeight_pos _ _).le) (Submodule.inclusion_injective hWD)

/-- Within the real line through `x ≠ 0`, a vector is the multiple `⟪w, x⟫ / ‖x‖²` of `x`. -/
private theorem eq_smul_of_mem_span_singleton {x w : E} (hx : x ≠ 0)
    (hw : w ∈ Submodule.span ℝ {x}) : w = (⟪w, x⟫ / ‖x‖ ^ 2) • x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ c hx2]

/-- At or above the smoothing parameter of `ℤ`, the integer theta sum `∑ₖ exp(-π t² k²)`
is at most `1 + ε`. -/
private theorem tsum_gaussianWeight_int_le {ε t : ℝ} (hε : 0 < ε)
    (ht : smoothingParameter intLatticeReal ε ≤ t) :
    ∑' k : ℤ, gaussianWeight (1 / t) (k : ℝ) ≤ 1 + ε := by
  have htpos : 0 < t := (smoothingParameter_pos intLatticeReal hε).trans_le ht
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal
  have : DiscreteTopology D := discreteTopology_dualSubmodule intLatticeReal
  have hD := (smoothingParameter_le_iff intLatticeReal htpos hε).1 ht
  have hZ : ∑' k : ℤ, gaussianWeight (1 / t) (k : ℝ) = gaussianMass intLatticeReal (1 / t) 0 := by
    rw [gaussianMass, ← intLatticeRealEquiv.toEquiv.tsum_eq]
    simp
  rw [hZ]
  linarith [gaussianMass_mono_submodule dualSubmodule_intLatticeReal.ge (one_div_pos.2 htpos)]

/-- A line `ℤ ∙ x` is smooth at every width `s ≥ η_ε(ℤ) · ‖x‖`. -/
theorem isSmooth_span_singleton {ε s : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0)
    (hs : smoothingParameter intLatticeReal ε * ‖x‖ ≤ s) :
    IsSmooth ε s (Submodule.span ℤ {x}) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ht : smoothingParameter intLatticeReal ε ≤ s / ‖x‖ := (le_div_iff₀ hxpos).2 hs
  refine ⟨(mul_pos (smoothingParameter_pos intLatticeReal hε) hxpos).trans_le hs, ?_⟩
  intro W hW
  rcases eq_or_ne W ⊥ with rfl | hW0
  · rw [gaussianMass_bot]
    exact one_le_pow₀ (by linarith)
  have hspan : Submodule.span ℝ ((Submodule.span ℤ {x} : Submodule ℤ E) : Set E) =
      Submodule.span ℝ {x} := Submodule.span_span_of_tower ℤ ℝ {x}
  have hmem (w : W) : (w : E) ∈ Submodule.span ℝ {x} ∧ ∃ n : ℤ, (n : ℝ) = ⟪(w : E), x⟫ := by
    obtain ⟨h₁, h₂⟩ := mem_spanDual.1 (hW w.property)
    exact ⟨hspan ▸ h₁, h₂ x (Submodule.mem_span_singleton_self x)⟩
  have hWspan : Submodule.span ℝ (W : Set E) = Submodule.span ℝ {x} := by
    refine le_antisymm (Submodule.span_le.2 fun w hw ↦ (hmem ⟨w, hw⟩).1) ?_
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := (Submodule.ne_bot_iff W).1 hW0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hmem ⟨w₀, hw₀⟩).1
    have hc0 : c ≠ 0 := fun h ↦ hw₀_ne (by simpa [h] using hc.symm)
    rw [Submodule.span_singleton_le_iff_mem]
    have hx_eq : x = c⁻¹ • w₀ := (inv_smul_smul₀ hc0 x).symm.trans (congrArg (c⁻¹ • ·) hc)
    exact hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span hw₀)
  rw [show spanRank W = 1 by rw [spanRank, hWspan, finrank_span_singleton hx], pow_one]
  let g : W → ℤ := fun w ↦ ⌊⟪(w : E), x⟫⌋
  have hg (w : W) : (g w : ℝ) = ⟪(w : E), x⟫ := by
    obtain ⟨n, hn⟩ := (hmem w).2
    simp [g, ← hn]
  have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ Subtype.ext <| by
    rw [eq_smul_of_mem_span_singleton hx (hmem w₁).1, eq_smul_of_mem_span_singleton hx (hmem w₂).1,
      ← hg, ← hg, h]
  have hweight (w : W) : gaussianWeight (1 / s) ((w : E) - 0) =
      gaussianWeight (1 / (s / ‖x‖)) (g w : ℝ) := by
    have hnorm : ‖(w : E)‖ = |(g w : ℝ)| / ‖x‖ := by
      conv_lhs => rw [eq_smul_of_mem_span_singleton hx (hmem w).1]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hxpos 2), hg]
      field_simp
    rw [sub_zero, gaussianWeight, gaussianWeight, hnorm, Real.norm_eq_abs, div_pow, sq_abs]
    field_simp
  have hsum : Summable fun k : ℤ ↦ gaussianWeight (1 / (s / ‖x‖)) (k : ℝ) := by
    have hpos : 0 < 1 / (s / ‖x‖) :=
      one_div_pos.2 ((smoothingParameter_pos intLatticeReal hε).trans_le ht)
    have := (summable_gaussianWeight intLatticeReal _ hpos 0).comp_injective
      intLatticeRealEquiv.injective
    simpa [Function.comp_def] using this
  calc gaussianMass W (1 / s) 0
      = ∑' w : W, gaussianWeight (1 / (s / ‖x‖)) (g w : ℝ) := tsum_congr hweight
    _ ≤ ∑' k : ℤ, gaussianWeight (1 / (s / ‖x‖)) (k : ℝ) :=
        tsum_comp_le_tsum_of_inj hsum (fun _ ↦ (gaussianWeight_pos _ _).le) hg_inj
    _ ≤ 1 + ε := tsum_gaussianWeight_int_le hε ht

/-- Every lattice vector `x` lies in the filtration term `L_(s)` once `s ≥ η_ε(ℤ) · ‖x‖`. -/
theorem mem_smoothTerm {ε s : ℝ} (hε : 0 < ε) {L : Submodule ℤ E} {x : E} (hx : x ∈ L)
    (hs : smoothingParameter intLatticeReal ε * ‖x‖ ≤ s) : x ∈ smoothTerm ε L s := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  exact le_smoothTerm ((Submodule.span_singleton_le_iff_mem x L).2 hx)
    (isSmooth_span_singleton hε hx0 hs) (Submodule.mem_span_singleton_self x)

section FiniteDimensional

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A full-rank lattice is its own smoothing-filtration term at every width `s ≥ η_ε(L)`. -/
theorem smoothTerm_eq_self {ε s : ℝ} (hε : 0 < ε) (hs : smoothingParameter L ε ≤ s) :
    smoothTerm ε L s = L := by
  rcases subsingleton_or_nontrivial E with _ | _
  · ext x
    simp [Subsingleton.elim x 0]
  have hspos : 0 < s := (smoothingParameter_pos L hε).trans_le hs
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :=
    discreteTopology_dualSubmodule L
  refine le_antisymm (smoothTerm_le ε L s) (le_smoothTerm le_rfl ⟨hspos, fun W hW ↦ ?_⟩)
  rcases eq_or_ne W ⊥ with rfl | hW0
  · rw [gaussianMass_bot]
    exact one_le_pow₀ (by linarith)
  have hrank : spanRank W ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW0
    rw [spanRank, ne_eq, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
    exact fun h ↦ hw0 (h w hw)
  rw [spanDual_eq_dualSubmodule] at hW
  have hD := (smoothingParameter_le_iff L hspos hε).1 hs
  have hle : gaussianMass W (1 / s) 0 ≤ 1 + ε := by
    linarith [gaussianMass_mono_submodule hW (one_div_pos.2 hspos)]
  exact hle.trans (le_self_pow₀ (by linarith) hrank)

/-- The `i`-th smoothing minimum of a full-rank lattice is at most `η_ε(ℤ) · λ_i(L)` for
`i ≤ rk L`. -/
theorem smoothingMinimum_le {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i ≤ finrank ℝ E) :
    smoothingMinimum ε L i ≤ smoothingParameter intLatticeReal ε * successiveMinimum L i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [smoothingMinimum_zero, successiveMinimum_zero, mul_zero]
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨u, hu, huL, hun⟩ := exists_linearIndependent_norm_le_successiveMinimum L hi
  have hL : L ≠ ⊥ := (Submodule.ne_bot_iff L).2 ⟨u ⟨0, hi1⟩, huL _, hu.ne_zero _⟩
  have hlam : 0 < successiveMinimum L i :=
    (minimum_pos hL).trans_le (minimum_le_successiveMinimum L hL hi1 hi)
  have hpos := mul_pos (smoothingParameter_pos intLatticeReal hε) hlam
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hpos, ?_⟩
  calc i = finrank ℝ (Submodule.span ℝ (Set.range u)) := by
        rw [finrank_span_eq_card hu, Fintype.card_fin]
    _ ≤ spanRank (smoothTerm ε L _) := Submodule.finrank_mono <| Submodule.span_mono <| by
        rintro _ ⟨j, rfl⟩
        exact mem_smoothTerm hε (huL j)
          (mul_le_mul_of_nonneg_left (hun j) (smoothingParameter_nonneg _ _))

/-- The top smoothing minimum of a full-rank lattice is at most `η_ε(L)`. -/
theorem smoothingMinimum_le_smoothingParameter {ε : ℝ} (hε : 0 < ε) :
    smoothingMinimum ε L (finrank ℝ E) ≤ smoothingParameter L ε := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hn
  · rw [h0, smoothingMinimum_zero]
    exact smoothingParameter_nonneg L ε
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hpos := smoothingParameter_pos L hε
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hpos, ?_⟩
  rw [smoothTerm_eq_self L hε le_rfl, spanRank, IsZLattice.span_top, finrank_top]

end FiniteDimensional

end Cslib.ForMathlib.ZLattice
