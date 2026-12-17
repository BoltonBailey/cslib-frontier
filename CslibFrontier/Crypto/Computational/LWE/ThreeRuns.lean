/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SIVP amplification, rank padding, and three-run LWE inversion

This module formalizes the classical amplification, rank-reduction, secret-padding, and
parameter-regime core of Section 19 and Theorem 20.1(c) of [AnthropicLattices2026P03] (ported from
`anthropics/formal-math`, `QL.P03.Invert.ThreeRuns`), stated natively on
`Cslib.Crypto.SIVP.IsSolution`, `ZLattice.successiveMinimum`, `Cslib.Probability.PMF.iid`, and
`Cslib.Probability.CloseTo`:

1. **SIVP success amplification** (Lemma 19.2(a)): given `j` independent outputs of a randomized
   `SIVP_γ` solver on a lattice `L`, `pickBestSIVP` filters to full linearly independent families
   in `L` and selects one minimizing `⨆ i, ‖v i‖`. If a single run succeeds with probability at
   least `p`, the best of `j` independent runs succeeds with probability at least
   `1 - (1 - p) ^ j` (`prob_pickBestSIVP_ge`, giving `≥ 1 - 1 / 3 ^ j` for `p = 2 / 3` and
   `≥ 26 / 27` for `j = 3`).
2. **Orthogonal lattice padding and rank reduction** (Lemma 19.2(b) and the rank-1 remark after
   Definition 20.2): embedding a full-rank discrete lattice `L' ⊆ ℝ^{n'}` into `ℝ^n` (`n' ≤ n`) as
   `padLattice n hle c L' = L' ⊕ c ℤ^{n - n'}` yields a full-rank discrete lattice with
   `λ_n(L' ⊕ c ℤ^{n - n'}) = λ_{n'}(L')` whenever `0 < c ≤ λ_{n'}(L')`
   (`successiveMinimum_padLattice`). Projecting any `SIVP_γ` solution on the padded lattice back
   to `ℝ^{n'}` contains an `n'`-element subfamily solving `SIVP_γ(L')`
   (`exists_sivp_of_padLattice`). Every lattice with a one-element `ℤ`-basis `b` has `b` as an
   `SIVP_γ` solution for all `γ ≥ 1` (`sivp_of_rank_one`).
3. **Three-run failure transfer** (Lemma 19.3): if a deterministic inversion map `f` recovers `s`
   with probability at least `r` whenever supplied a randomized oracle supported strictly on
   `SIVP_γ` solutions of `L (idx x)`, then plugging in `pickBestSIVP` over `j` independent calls
   to a solver that succeeds with probability at least `p` recovers `some s` with probability at
   least `r - (1 - p) ^ j` (`prob_pickBestSIVP_invert_ge`). For `N ≥ 256`, the combined failure
   budget `1 / 4 + 2 ^ (-N / 8) + 1 / 27 + 1 / 32` is at most `49 / 100`
   (`threeRuns_failure_budget_le`).
4. **Secret-dimension padding** (semantic step of Theorem 20.1(c)): over exact modular additive
   LWE samples `(A, A *ᵥ s + e)` in `ZMod q` (rather than the source's `p`-bit discretized torus
   samples), adjoining `d` uniform columns and secret coordinates `(A₂, s')` via `appendCols` and
   `padSecretSolver` reduces `k`-dimensional search LWE to `(k + d)`-dimensional search LWE,
   losing at most the statistical distance `δ` between the padding law and uniform
   (`prob_padSecretSolver_ge`); the torus model and runtime analysis remain under #16720.
5. **Corollary 19.4 parameter regime**: `RankParams` (setting `N = ⌈2 k ℓ_q / ℓ_α⌉`) implies the
   Theorem C / Lemma 19.3 parameter inequalities `InvertParams` with
   `γ = α ^ (-1 / 2) / (2 ^ 9 √(N log N))` and `ε = 1 / 4` (`RankParams.toInvertParams`).

## Main definitions

* `Cslib.Crypto.LWE.pickBestSIVP`: best-of-`j` selector minimizing `⨆ i, ‖v i‖` over valid lattice
  families.
* `Cslib.Crypto.LWE.padEmbed`, `Cslib.Crypto.LWE.padProj`, `Cslib.Crypto.LWE.padLattice`:
  orthogonal embedding, projection, and padded lattice `L' ⊕ c ℤ^{n - n'}`.
* `Cslib.Crypto.LWE.appendCols`, `Cslib.Crypto.LWE.padSecretSolver`: column-adjoining and
  secret-dimension padding reduction `k → k + d`.
* `Cslib.Crypto.LWE.InvertParams`, `Cslib.Crypto.LWE.RankParams`: Theorem C / Lemma 19.3 and
  Corollary 19.4 parameter regimes.

## Main results

* `Cslib.Crypto.LWE.pickBestSIVP_spec`, `Cslib.Crypto.LWE.prob_pickBestSIVP_ge`: Lemma 19.2(a)
  success amplification for `SIVP_γ`.
* `Cslib.Crypto.LWE.successiveMinimum_padLattice`, `Cslib.Crypto.LWE.exists_sivp_of_padLattice`,
  `Cslib.Crypto.LWE.sivp_of_rank_one`: Lemma 19.2(b) rank reduction and the rank-1 remark.
* `Cslib.Crypto.LWE.prob_pickBestSIVP_invert_ge`, `Cslib.Crypto.LWE.threeRuns_failure_budget_le`:
  Lemma 19.3 failure transfer and numerical budget.
* `Cslib.Crypto.LWE.prob_padSecretSolver_ge`: Theorem 20.1(c) secret-dimension padding.
* `Cslib.Crypto.LWE.RankParams.root_ge`, `Cslib.Crypto.LWE.RankParams.toInvertParams`: Corollary
  19.4 parameter bounds and reduction.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], Lemmas 19.2, 19.3, Corollary 19.4, and Theorem 20.1(c)
-/

public section

noncomputable section

namespace Cslib.Crypto.LWE

open Cslib.Crypto Cslib.Probability Finset Matrix Module Real ZLattice
open scoped ENNReal

/-! ### Section 1: Best-of-`j` SIVP amplification (Lemma 19.2(a)) -/

section Amplification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given `j` candidate outputs for `SIVP` on `L`, filter to those returning a linearly
independent family of `finrank ℤ L` vectors in `L` and choose one minimizing `⨆ i, ‖v i‖`. -/
def pickBestSIVP (L : Submodule ℤ E) {j : ℕ}
    (a : Fin j → Option (Fin (finrank ℤ L) → E)) : Option (Fin (finrank ℤ L) → E) :=
  open scoped Classical in
  let S : Finset (Fin j) := Finset.univ.filter fun i =>
    ∃ v, a i = some v ∧ LinearIndependent ℝ v ∧ ∀ l, v l ∈ L
  if hS : S.Nonempty then
    a (Finset.exists_min_image S (fun i => match a i with | some v => ⨆ l, ‖v l‖ | none => 0)
      hS).choose
  else none

/-- If at least one of the `j` candidates solves `SIVP_γ` on `L`, then `pickBestSIVP L a` returns
a `SIVP_γ` solution on `L`. -/
theorem pickBestSIVP_spec {L : Submodule ℤ E} {γ : ℝ} {j : ℕ}
    {a : Fin j → Option (Fin (finrank ℤ L) → E)} {i : Fin j} {v : Fin (finrank ℤ L) → E}
    (hai : a i = some v) (hv : SIVP.IsSolution γ L v) :
    ∃ w, pickBestSIVP L a = some w ∧ SIVP.IsSolution γ L w := by
  classical
  let S : Finset (Fin j) := Finset.univ.filter fun r =>
    ∃ u, a r = some u ∧ LinearIndependent ℝ u ∧ ∀ l, u l ∈ L
  let score : Fin j → ℝ := fun r => match a r with | some u => ⨆ l, ‖u l‖ | none => 0
  have hiS : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hai, hv.linearIndependent, hv.mem⟩
  have hS : S.Nonempty := ⟨i, hiS⟩
  have hpick : pickBestSIVP L a = a (Finset.exists_min_image S score hS).choose := by
    simp [pickBestSIVP, S, score, hS]
  have hspec := (Finset.exists_min_image S score hS).choose_spec
  obtain ⟨w, hwa, hli, hmem⟩ := (Finset.mem_filter.mp hspec.left).right
  refine ⟨w, hpick.trans hwa, hli, hmem, fun l => ?_⟩
  have : Nonempty (Fin (finrank ℤ L)) := ⟨l⟩
  have hmin := hspec.right i hiS
  simp only [score, hwa, hai] at hmin
  exact (Finite.le_ciSup (fun m => ‖w m‖) l).trans <|
    hmin.trans (ciSup_le fun m => hv.norm_le m)

/-- Paper 3, Lemma 19.2(a): if a single call to `𝒪` solves `SIVP_γ` on `L` with probability at
least `p`, then selecting the shortest valid output among `j` independent calls solves `SIVP_γ`
with probability at least `1 - (1 - p) ^ j`. -/
theorem prob_pickBestSIVP_ge {L : Submodule ℤ E} {γ p : ℝ}
    {𝒪 : PMF (Option (Fin (finrank ℤ L) → E))}
    (h𝒪 : p ≤ (𝒪.toOuterMeasure {o | ∃ v, o = some v ∧ SIVP.IsSolution γ L v}).toReal) (j : ℕ) :
    1 - (1 - p) ^ j ≤
      (((Cslib.Probability.PMF.iid 𝒪 j).map (pickBestSIVP L)).toOuterMeasure
        {o | ∃ v, o = some v ∧ SIVP.IsSolution γ L v}).toReal := by
  let Good : Set (Option (Fin (finrank ℤ L) → E)) :=
    {o | ∃ v, o = some v ∧ SIVP.IsSolution γ L v}
  have hq_le : (𝒪.toOuterMeasure Good).toReal ≤ 1 := by
    ennreal_to_real using Cslib.Probability.PMF.toOuterMeasure_le_one 𝒪 Good
  have hp_le : p ≤ 1 := h𝒪.trans hq_le
  have hsub : {a : Fin j → Option (Fin (finrank ℤ L) → E) | ∃ i, a i ∈ Good} ⊆
      pickBestSIVP L ⁻¹' Good := by
    rintro a ⟨i, v, hai, hv⟩
    exact pickBestSIVP_spec hai hv
  have hmono : (Cslib.Probability.PMF.iid 𝒪 j).toOuterMeasure {a | ∃ i, a i ∈ Good} ≤
      ((Cslib.Probability.PMF.iid 𝒪 j).map (pickBestSIVP L)).toOuterMeasure Good := by
    rw [PMF.toOuterMeasure_map_apply]
    exact (Cslib.Probability.PMF.iid 𝒪 j).toOuterMeasure.mono hsub
  rw [Cslib.Probability.PMF.toOuterMeasure_iid_exists] at hmono
  have h1 : ENNReal.ofReal (1 - (1 - p) ^ j) ≤ 1 - (1 - 𝒪.toOuterMeasure Good) ^ j := by
    have hfail : 1 - 𝒪.toOuterMeasure Good ≤ ENNReal.ofReal (1 - p) := by
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top 𝒪 Good),
        ← ENNReal.ofReal_sub _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpow : (1 - 𝒪.toOuterMeasure Good) ^ j ≤ ENNReal.ofReal ((1 - p) ^ j) := by
      rw [ENNReal.ofReal_pow (by linarith)]
      exact pow_le_pow_left hfail j
    rw [ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) j), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hpow 1
  have hfinal := h1.trans hmono
  ennreal_to_real at hfinal
  exact hfinal

end Amplification

/-! ### Section 2: Orthogonal padding and rank reduction (Lemma 19.2(b)) -/

section RankPadding

/-- Zero-padding embedding `ℝ^{n'} →ₗ[ℝ] ℝ^n`, an isometry when `n' ≤ n` (`norm_padEmbed`). -/
@[expose] def padEmbed (n : ℕ) {n' : ℕ} :
    EuclideanSpace ℝ (Fin n') →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i : Fin n => if h : i.val < n' then v ⟨i.val, h⟩ else 0
  map_add' u v := by
    ext i
    by_cases h : i.val < n' <;> simp [h]
  map_smul' r v := by
    ext i
    by_cases h : i.val < n' <;> simp [h]

/-- Coordinate projection `ℝ^n →ₗ[ℝ] ℝ^{n'}` onto the first `n'` coordinates for `n' ≤ n`. -/
@[expose] def padProj (n : ℕ) {n' : ℕ} (hle : n' ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n') where
  toFun v := WithLp.toLp 2 fun i : Fin n' => v (i.castLE hle)
  map_add' _ _ := by
    ext
    rfl
  map_smul' _ _ := by
    ext
    rfl

@[simp]
theorem padProj_padEmbed (n : ℕ) {n' : ℕ} (hle : n' ≤ n) (v : EuclideanSpace ℝ (Fin n')) :
    padProj n hle (padEmbed n v) = v := by
  ext i
  simp [padProj, padEmbed]

theorem norm_padEmbed (n : ℕ) {n' : ℕ} (hle : n' ≤ n) (v : EuclideanSpace ℝ (Fin n')) :
    ‖padEmbed n v‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, padEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  let f : Fin n → ℝ := fun i => ‖if h : i.val < n' then v ⟨i.val, h⟩ else 0‖ ^ 2
  have hmap : ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle), f i = ∑ i : Fin n', ‖v i‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f]
  rw [← hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hge : ¬ i.val < n' := fun hlt => hi (Finset.mem_map.mpr
    ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [f, hge]

theorem norm_padProj_le (n : ℕ) {n' : ℕ} (hle : n' ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖padProj n hle v‖ ≤ ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, padProj, LinearMap.coe_mk, AddHom.coe_mk]
  refine Real.sqrt_le_sqrt ?_
  have hmap : ∑ i : Fin n', ‖v (i.castLE hle)‖ ^ 2 =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle), ‖v i‖ ^ 2 :=
    (Finset.sum_map Finset.univ (Fin.castLEEmb hle) (fun i : Fin n => ‖v i‖ ^ 2)).symm
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- The orthogonally padded lattice `L' ⊕ c ℤ^{n - n'}` inside `EuclideanSpace ℝ (Fin n)`. -/
def padLattice (n : ℕ) {n' : ℕ} (hle : n' ≤ n) (c : ℝ)
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | padProj n hle v ∈ L' ∧ ∀ i : Fin n, n' ≤ i.val → ∃ k : ℤ, v i = k * c}
  zero_mem' := ⟨by simp, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' {u v} hu hv :=
    ⟨by simpa using L'.add_mem hu.left hv.left, fun i hi => by
      obtain ⟨k₁, h₁⟩ := hu.right i hi
      obtain ⟨k₂, h₂⟩ := hv.right i hi
      exact ⟨k₁ + k₂, by simp [h₁, h₂, add_mul]⟩⟩
  smul_mem' a {v} hv :=
    ⟨by simpa using L'.smul_mem a hv.left, fun i hi => by
      obtain ⟨k, hk⟩ := hv.right i hi
      exact ⟨a * k, by simp [hk, mul_assoc]⟩⟩

theorem mem_padLattice {n n' : ℕ} {hle : n' ≤ n} {c : ℝ}
    {L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ padLattice n hle c L' ↔
      padProj n hle v ∈ L' ∧ ∀ i : Fin n, n' ≤ i.val → ∃ k : ℤ, v i = k * c :=
  Iff.rfl

private theorem padEmbed_mem_padLattice {n n' : ℕ} {hle : n' ≤ n} {c : ℝ}
    {L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))} {v : EuclideanSpace ℝ (Fin n')}
    (hv : v ∈ L') : padEmbed n v ∈ padLattice n hle c L' :=
  ⟨by simpa using hv, fun i hi => ⟨0, by simp [padEmbed, not_lt.mpr hi]⟩⟩

private theorem single_mem_padLattice {n n' : ℕ} {hle : n' ≤ n} {c : ℝ}
    {L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))} {j : Fin n} (hj : n' ≤ j.val) :
    (WithLp.toLp 2 (Pi.single j c) : EuclideanSpace ℝ (Fin n)) ∈ padLattice n hle c L' := by
  refine ⟨?_, fun i _ => ?_⟩
  · have hzero : padProj n hle (WithLp.toLp 2 (Pi.single j c)) = 0 := by
      ext i
      have hne : i.castLE hle ≠ j := fun h => by
        have : i.val = j.val := congrArg Fin.val h
        omega
      simp [padProj, hne]
    rw [hzero]
    exact L'.zero_mem
  · by_cases hij : i = j
    · subst hij
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hij]⟩

/-- Padding a discrete lattice with any step `c` preserves discreteness. -/
instance discreteTopology_padLattice {n n' : ℕ} {hle : n' ≤ n} {c : ℝ}
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))) [DiscreteTopology L'] :
    DiscreteTopology (padLattice n hle c L') := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hopen' : IsOpen ({(0 : L')} : Set L') := isOpen_discrete _
  rw [Metric.isOpen_singleton_iff] at hopen'
  obtain ⟨δ, hδ, hball'⟩ := hopen'
  obtain ⟨ε, hε, hεδ, hεc⟩ : ∃ ε > 0, ε ≤ δ ∧ (c ≠ 0 → ε ≤ |c|) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨δ, hδ, le_rfl, fun h => absurd rfl h⟩
    · exact ⟨min δ |c|, lt_min hδ (abs_pos.mpr hc), min_le_left _ _, fun _ => min_le_right _ _⟩
  rw [Metric.isOpen_singleton_iff]
  refine ⟨ε, hε, fun ⟨v, hv⟩ hlt => Subtype.ext ?_⟩
  rw [dist_zero_right] at hlt
  have hproj0 : padProj n hle v = 0 := by
    have hlt' : dist (⟨padProj n hle v, hv.left⟩ : L') 0 < δ := by
      rw [dist_zero_right]
      exact (norm_padProj_le n hle v).trans_lt (hlt.trans_le hεδ)
    exact congrArg Subtype.val (hball' _ hlt')
  ext i
  by_cases hi : i.val < n'
  · exact congrFun (congrArg WithLp.ofLp hproj0) ⟨i.val, hi⟩
  · obtain ⟨k, hk⟩ := hv.right i (not_lt.mp hi)
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hk]
    have hki : |(k : ℝ)| * |c| < |c| := by
      calc |(k : ℝ)| * |c| = |v i| := by rw [hk, abs_mul]
        _ ≤ ‖v‖ := PiLp.norm_apply_le v i
        _ < |c| := hlt.trans_le (hεc hc)
    have hklt : |(k : ℝ)| < 1 := by nlinarith [abs_pos.mpr hc]
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hklt)
    simp [hk, hk0]

/-- Padding a full-rank discrete lattice with a nonzero step `c ≠ 0` gives a full-rank lattice. -/
theorem isZLattice_padLattice {n n' : ℕ} {hle : n' ≤ n} {c : ℝ} (hc : c ≠ 0)
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))) [DiscreteTopology L'] [IsZLattice ℝ L'] :
    IsZLattice ℝ (padLattice n hle c L') := by
  refine ⟨Submodule.eq_top_iff'.mpr fun v => ?_⟩
  have hhead : padEmbed n (padProj n hle v) ∈
      Submodule.span ℝ (padLattice n hle c L' : Set (EuclideanSpace ℝ (Fin n))) := by
    have hmem' : padProj n hle v ∈ Submodule.span ℝ (L' : Set (EuclideanSpace ℝ (Fin n'))) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L')]
      trivial
    have hmap := Submodule.mem_map_of_mem (f := padEmbed (n' := n') n) hmem'
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono (fun _ hx => ?_) hmap
    obtain ⟨u, hu, rfl⟩ := hx
    exact padEmbed_mem_padLattice hu
  have htail : v - padEmbed n (padProj n hle v) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => n' ≤ j.val),
        (v j / c) • (WithLp.toLp 2 (Pi.single j c) : EuclideanSpace ℝ (Fin n)) := by
    ext i
    simp only [PiLp.sub_apply, padEmbed, padProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n => n' ≤ j.val),
        (v j / c) • (WithLp.toLp 2 (Pi.single j c) : EuclideanSpace ℝ (Fin n))) i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n' ≤ j.val),
          (v j / c) * (Pi.single j c : Fin n → ℝ) i := by
      simp [WithLp.ofLp_sum]
    rw [hsum]
    by_cases hi : i.val < n'
    · rw [dite_eq_left hi, show Fin.castLE hle ⟨i.val, hi⟩ = i from Fin.ext rfl, sub_self]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := fun h => by
        have := (Finset.mem_filter.mp hj).right
        omega
      simp [hne]
    · rw [dite_eq_right hi, sub_zero, Finset.sum_eq_single i]
      · simp [div_mul_cancel₀ _ hc]
      · intro j _ hji
        simp [hji.symm]
      · intro hnot
        simp [not_lt.mp hi] at hnot
  have htail_mem : v - padEmbed n (padProj n hle v) ∈
      Submodule.span ℝ (padLattice n hle c L' : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [htail]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ <|
      Submodule.subset_span (single_mem_padLattice (Finset.mem_filter.mp hj).right)
  simpa using Submodule.add_mem _ hhead htail_mem

/-- From any `n` linearly independent vectors in `ℝ^n`, their `padProj` images span `ℝ^{n'}` and
therefore contain a linearly independent `n'`-element subfamily. -/
private theorem exists_linearIndependent_padProj {n n' : ℕ} (hle : n' ≤ n)
    {w : Fin n → EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ w) :
    ∃ σ : Fin n' → Fin n, LinearIndependent ℝ (fun i => padProj n hle (w (σ i))) := by
  classical
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have honto : LinearMap.range (padProj n hle) = ⊤ :=
    LinearMap.range_eq_top.mpr fun x => ⟨padEmbed n x, padProj_padEmbed n hle x⟩
  have hspan : Submodule.span ℝ (Set.range (fun j => padProj n hle (w j))) = ⊤ := by
    change Submodule.span ℝ (Set.range (padProj n hle ∘ w)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hw_span, Submodule.map_top, honto]
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ
    (Set.range fun j => padProj n hle (w j))
  have : Finite B := hBli.finite
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = n' := by
    have hfr := finrank_span_eq_card hBli
    rw [Subtype.range_coe, hBspan, hspan, finrank_top, finrank_euclideanSpace_fin] at hfr
    exact hfr.symm
  let e : Fin n' ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  choose σ hσ using fun i : Fin n' => hBsub (e i).property
  refine ⟨σ, ?_⟩
  have hfun : (fun i => padProj n hle (w (σ i))) =
      (fun b : B => (b : EuclideanSpace ℝ (Fin n'))) ∘ e :=
    funext fun i => hσ i
  rw [hfun]
  exact hBli.comp e e.injective

/-- Extending a linearly independent family in `ℝ^{n'}` by `c • e_j` (`n' ≤ j < n`, `c ≠ 0`)
preserves linear independence in `ℝ^n`. -/
private theorem linearIndependent_padExtend {n n' : ℕ} (hle : n' ≤ n) {c : ℝ} (hc : c ≠ 0)
    {v : Fin n' → EuclideanSpace ℝ (Fin n')} (hv_li : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun j : Fin n =>
      if hj : j.val < n' then padEmbed n (v ⟨j.val, hj⟩)
      else WithLp.toLp 2 (Pi.single j c)) := by
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun j =>
    if hj : j.val < n' then padEmbed n (v ⟨j.val, hj⟩) else WithLp.toLp 2 (Pi.single j c)
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hproj : ∑ i : Fin n', g (i.castLE hle) • v i = 0 := by
    have h0 := congrArg (padProj n hle) hg
    simp only [map_sum, map_smul, map_zero] at h0
    rw [← h0, show ∑ i : Fin n', g (i.castLE hle) • v i =
        ∑ r ∈ Finset.univ.map (Fin.castLEEmb hle), g r • padProj n hle (w r) from by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by simp [w]]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hge : ¬ r.val < n' := fun hlt => hr (Finset.mem_map.mpr
      ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hzero : padProj n hle (w r) = 0 := by
      ext i
      have hne : i.castLE hle ≠ r := fun h => by
        have : i.val = r.val := congrArg Fin.val h
        omega
      simp [w, hge, padProj, hne]
    simp [hzero]
  by_cases hj : j.val < n'
  · exact Fintype.linearIndependent_iff.mp hv_li (fun i => g (i.castLE hle)) hproj ⟨j.val, hj⟩
  · have hcoord := congrFun (congrArg WithLp.ofLp hg) j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j (fun r _ hrj => by
      dsimp only [w]
      split_ifs with hr <;> simp [padEmbed, hj, hrj.symm]) (by simp)] at hcoord
    exact (mul_eq_zero.mp (by simpa [w, hj] using hcoord)).resolve_right hc

/-- Paper 3, Lemma 19.2(b): for `n' ≤ n` and `0 < c ≤ λ_{n'}(L')` (in particular for
`0 < c ≤ λ₁(L')`), the last successive minimum of `L' ⊕ c ℤ^{n - n'}` equals `λ_{n'}(L')`. -/
theorem successiveMinimum_padLattice {n n' : ℕ} (hle : n' ≤ n) {c : ℝ}
    (hc : 0 < c) {L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))} [DiscreteTopology L']
    [IsZLattice ℝ L'] (hcle : c ≤ successiveMinimum L' n') :
    successiveMinimum (padLattice n hle c L') n = successiveMinimum L' n' := by
  have := isZLattice_padLattice (hle := hle) hc.ne' L'
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_li, hv_mem, hv_norm⟩ :=
      exists_linearIndependent_norm_le_successiveMinimum L' (by rw [finrank_euclideanSpace_fin])
    refine successiveMinimum_le_of_linearIndependent (linearIndependent_padExtend hle hc.ne' hv_li)
      (fun j => by
        split_ifs with hj
        exacts [padEmbed_mem_padLattice (hv_mem _), single_mem_padLattice (not_lt.mp hj)])
      (successiveMinimum_nonneg L' n') fun j => ?_
    split_ifs with hj
    · exact (norm_padEmbed n hle _).trans_le (hv_norm _)
    · have hsing : ‖(WithLp.toLp 2 (Pi.single j c) : EuclideanSpace ℝ (Fin n))‖ = c := by
        rw [EuclideanSpace.norm_eq]
        simp [Pi.single_apply, Real.sqrt_sq hc.le]
      exact hsing.trans_le hcle
  · obtain ⟨w, hw_li, hw_mem, hw_norm⟩ :=
      exists_linearIndependent_norm_le_successiveMinimum (padLattice n hle c L')
        (by rw [finrank_euclideanSpace_fin])
    obtain ⟨σ, hσ_li⟩ := exists_linearIndependent_padProj hle hw_li
    exact successiveMinimum_le_of_linearIndependent hσ_li (fun i => (hw_mem (σ i)).left)
      (successiveMinimum_nonneg _ n) fun i => (norm_padProj_le n hle _).trans (hw_norm (σ i))

/-- Paper 3, Lemma 19.2(b): for `0 < c ≤ λ_{n'}(L')`, any `SIVP_γ` solution on the padded lattice
`L' ⊕ c ℤ^{n - n'}` projects to a subfamily solving `SIVP_γ` on `L'`. -/
theorem exists_sivp_of_padLattice {n n' : ℕ} (hle : n' ≤ n) {c γ : ℝ} (hc : 0 < c)
    {L' : Submodule ℤ (EuclideanSpace ℝ (Fin n'))} [DiscreteTopology L'] [IsZLattice ℝ L']
    (hcle : c ≤ successiveMinimum L' n')
    {w : Fin (finrank ℤ (padLattice n hle c L')) → EuclideanSpace ℝ (Fin n)}
    (hw : SIVP.IsSolution γ (padLattice n hle c L') w) :
    ∃ σ : Fin (finrank ℤ L') → Fin (finrank ℤ (padLattice n hle c L')),
      SIVP.IsSolution γ L' (fun i => padProj n hle (w (σ i))) := by
  have := isZLattice_padLattice (hle := hle) hc.ne' L'
  have hrk : finrank ℤ (padLattice n hle c L') = n := by
    rw [ZLattice.rank ℝ (padLattice n hle c L'), finrank_euclideanSpace_fin]
  have hrk' : finrank ℤ L' = n' := by
    rw [ZLattice.rank ℝ L', finrank_euclideanSpace_fin]
  let e : Fin n ≃ Fin (finrank ℤ (padLattice n hle c L')) := finCongr hrk.symm
  let e' : Fin (finrank ℤ L') ≃ Fin n' := finCongr hrk'
  obtain ⟨σ₀, hσ₀⟩ := exists_linearIndependent_padProj hle (hw.linearIndependent.comp e e.injective)
  refine ⟨fun i => e (σ₀ (e' i)), hσ₀.comp e' e'.injective, fun i => (hw.mem _).left, fun i => ?_⟩
  calc ‖padProj n hle (w (e (σ₀ (e' i))))‖ ≤ ‖w (e (σ₀ (e' i)))‖ := norm_padProj_le n hle _
    _ ≤ γ * successiveMinimum (padLattice n hle c L') (finrank ℤ (padLattice n hle c L')) :=
        hw.norm_le _
    _ = γ * successiveMinimum L' (finrank ℤ L') := by
        rw [hrk, hrk', successiveMinimum_padLattice hle hc hcle]

/-- Remark after Definition 20.2 of [AnthropicLattices2026P03]: if `L` has a one-element `ℤ`-basis
`b`, then `b` solves `SIVP_γ` on `L` for every `γ ≥ 1` (no discreteness or full-rank assumption
is needed; `L` is automatically discrete). -/
theorem sivp_of_rank_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} (b : Module.Basis (Fin 1) ℤ L) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    SIVP.IsSolution γ L (fun i : Fin (finrank ℤ L) =>
      ((b (i.cast (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])) : L) : E)) := by
  have hrk : finrank ℤ L = 1 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have he : ((b 0 : L) : E) ≠ 0 := fun h0 => b.ne_zero 0 (Subtype.ext h0)
  have hmul : ∀ v ∈ L, ∃ c : ℤ, v = c • ((b 0 : L) : E) := fun v hv =>
    ⟨b.repr ⟨v, hv⟩ 0, by
      have hrep := b.sum_repr ⟨v, hv⟩
      rw [Fin.sum_univ_one] at hrep
      exact (congrArg Subtype.val hrep).symm⟩
  have hge : ∀ v ∈ L, v ≠ 0 → ‖((b 0 : L) : E)‖ ≤ ‖v‖ := fun v hv hv0 => by
    obtain ⟨c, rfl⟩ := hmul v hv
    have hc : c ≠ 0 := fun h => hv0 (by simp [h])
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hc)
  have : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
    refine ⟨‖((b 0 : L) : E)‖, norm_pos_iff.mpr he, fun ⟨v, hv⟩ hlt => Subtype.ext ?_⟩
    rw [dist_zero_right] at hlt
    by_contra hv0
    exact (hge v hv hv0).not_gt hlt
  have hL_ne : L ≠ ⊥ := (Submodule.ne_bot_iff L).mpr ⟨_, (b 0).property, he⟩
  have hmin : ‖((b 0 : L) : E)‖ ≤ successiveMinimum L 1 := by
    rw [successiveMinimum_one L hL_ne, le_minimum_iff hL_ne]
    exact hge
  refine ⟨((linearIndependent_unique_iff (R := ℝ) (v := fun j : Fin 1 => ((b j : L) : E))).mpr
    he).comp _ (Fin.cast_injective _), fun i => (b _).property, fun i => ?_⟩
  have hidx : i.cast (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]) = (0 : Fin 1) :=
    Subsingleton.elim _ _
  rw [hidx, hrk]
  exact hmin.trans (le_mul_of_one_le_left (successiveMinimum_nonneg L 1) hγ)

end RankPadding

/-! ### Section 3: Three-run failure transfer (Lemma 19.3) -/

section ThreeRunsTransfer

/-- Paper 3, Lemma 19.3 core transfer: if every guaranteed-valid randomized `SIVP_γ` oracle on
`L` makes `f` recover `s` with probability at least `r`, then plugging `pickBestSIVP` over `j`
independent calls to a `p`-accurate `SIVP_γ` solver `𝒪` recovers `some s` with probability at
least `r - (1 - p) ^ j`. The hypothesis `hsol` (some `SIVP_γ` solution exists on every `L a`)
holds for full-rank discrete lattices whenever `1 ≤ γ`. -/
theorem prob_pickBestSIVP_invert_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X I S : Type*} {L : I → Submodule ℤ E} {γ p r : ℝ}
    (hsol : ∀ a, ∃ v, SIVP.IsSolution γ (L a) v)
    {𝒪 : (a : I) → PMF (Option (Fin (finrank ℤ (L a)) → E))}
    (h𝒪 : ∀ a, p ≤ ((𝒪 a).toOuterMeasure {o | ∃ v, o = some v ∧ SIVP.IsSolution γ (L a) v}).toReal)
    (ν : PMF X) (idx : X → I) (f : (x : X) → (Fin (finrank ℤ (L (idx x))) → E) → S) (s : S)
    (hinverts : ∀ Z : (a : I) → PMF (Fin (finrank ℤ (L a)) → E),
      (∀ a v, v ∈ (Z a).support → SIVP.IsSolution γ (L a) v) →
      r ≤ ((ν.bind fun x => (Z (idx x)).map (f x)).toOuterMeasure {s}).toReal)
    (j : ℕ) :
    r - (1 - p) ^ j ≤
      ((ν.bind fun x =>
          (((Cslib.Probability.PMF.iid (𝒪 (idx x)) j).map (pickBestSIVP (L (idx x)))).map
            (Option.map (f x)))).toOuterMeasure {some s}).toReal := by
  classical
  choose z₀ hz₀ using hsol
  let Good (a : I) : Set (Option (Fin (finrank ℤ (L a)) → E)) :=
    {o | ∃ v, o = some v ∧ SIVP.IsSolution γ (L a) v}
  let fix (a : I) (o : Option (Fin (finrank ℤ (L a)) → E)) : Fin (finrank ℤ (L a)) → E :=
    if h : o ∈ Good a then h.choose else z₀ a
  let chosen (a : I) := (Cslib.Probability.PMF.iid (𝒪 a) j).map (pickBestSIVP (L a))
  let Z (a : I) := (chosen a).map (fix a)
  have hZ_sol : ∀ a v, v ∈ (Z a).support → SIVP.IsSolution γ (L a) v := fun a v hv => by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    dsimp only [fix]
    split_ifs with h
    · exact h.choose_spec.right
    · exact hz₀ a
  have hstep : ∀ x ∈ ν.support, x ∉ (∅ : Set X) →
      ((Z (idx x)).map (f x)).toOuterMeasure {s} ≤
        ((chosen (idx x)).map (Option.map (f x))).toOuterMeasure {some s} +
          ENNReal.ofReal ((1 - p) ^ j) := fun x _ _ => by
    have hfail : (chosen (idx x)).toOuterMeasure (Good (idx x))ᶜ ≤
        ENNReal.ofReal ((1 - p) ^ j) := by
      have hsucc := prob_pickBestSIVP_ge (h𝒪 (idx x)) j
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (chosen (idx x))
        (Good (idx x))
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ((Z (idx x)).map (f x)).toOuterMeasure {s}
        = (chosen (idx x)).toOuterMeasure {o | f x (fix (idx x) o) = s} := by
          simp [Z, PMF.map_comp, PMF.toOuterMeasure_map_apply, Set.preimage]
      _ ≤ (chosen (idx x)).toOuterMeasure
            ({o | Option.map (f x) o = some s} ∪ (Good (idx x))ᶜ) := by
          refine (chosen (idx x)).toOuterMeasure.mono fun o ho => ?_
          by_cases hg : o ∈ Good (idx x)
          · left
            have ho_eq : o = some (fix (idx x) o) := by simpa [fix, hg] using hg.choose_spec.left
            change Option.map (f x) o = some s
            rw [ho_eq]
            exact congrArg some ho
          · exact Or.inr hg
      _ ≤ (chosen (idx x)).toOuterMeasure {o | Option.map (f x) o = some s} +
            (chosen (idx x)).toOuterMeasure (Good (idx x))ᶜ :=
          MeasureTheory.measure_union_le _ _
      _ ≤ _ := add_le_add
            (PMF.toOuterMeasure_map_apply (Option.map (f x)) (chosen (idx x)) {some s}).ge hfail
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le ν
    (fun x => (Z (idx x)).map (f x)) (fun x => (chosen (idx x)).map (Option.map (f x)))
    {s} {some s} ∅ (ENNReal.ofReal ((1 - p) ^ j)) hstep
  simp only [MeasureTheory.measure_empty, add_zero] at hbind
  have hp_le : p ≤ 1 := by
    obtain ⟨x₀, _⟩ := ν.support_nonempty
    exact (h𝒪 (idx x₀)).trans (by ennreal_to_real using
      Cslib.Probability.PMF.toOuterMeasure_le_one (𝒪 (idx x₀)) (Good (idx x₀)))
  ennreal_to_real at hbind
  linarith [hinverts Z hZ_sol]

/-- Numerical failure budget of Paper 3, Lemma 19.3 and Theorem 20.1(c): for `N ≥ 256`,
`1 / 4 + 2 ^ (-N / 8) + 1 / 27 + 1 / 32 ≤ 49 / 100` (leaving success probability `≥ 0.51`). -/
theorem threeRuns_failure_budget_le {N : ℕ} (hN : 256 ≤ N) :
    (1 / 4 : ℝ) + (2 : ℝ) ^ (-(N : ℝ) / 8) + 1 / 27 + 1 / 32 ≤ 49 / 100 := by
  have hle : (2 : ℝ) ^ (-(N : ℝ) / 8) ≤ (2 : ℝ) ^ (-32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith)
  have h32 : (2 : ℝ) ^ (-32 : ℝ) ≤ 1 / 8 := by norm_num
  linarith

end ThreeRunsTransfer

/-! ### Section 4: Secret-dimension padding `k → k + d` (Theorem 20.1(c)) -/

section SecretPadding

/-- Adjoin `d` columns `A₂` to the right of `A₁`. -/
@[expose] def appendCols {N k d : ℕ} {R : Type*}
    (A₁ : Matrix (Fin N) (Fin k) R) (A₂ : Matrix (Fin N) (Fin d) R) :
    Matrix (Fin N) (Fin (k + d)) R :=
  fun i => Fin.append (A₁ i) (A₂ i)

theorem appendCols_mulVec_append {N k d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ : Matrix (Fin N) (Fin k) R) (A₂ : Matrix (Fin N) (Fin d) R)
    (s : Fin k → R) (s' : Fin d → R) :
    appendCols A₁ A₂ *ᵥ Fin.append s s' = A₁ *ᵥ s + A₂ *ᵥ s' := by
  ext i
  simp [appendCols, mulVec, dotProduct, Fin.sum_univ_add]

/-- Splitting a `Fin N × Fin (k + d)` matrix into its first `k` and last `d` columns is a
bijection, so independent uniform blocks form a uniform `N × (k + d)` matrix. -/
theorem uniformOfFintype_appendCols {N k d : ℕ} {R : Type*} [Fintype R] [Inhabited R] :
    (PMF.uniformOfFintype (Matrix (Fin N) (Fin k) R)).bind (fun A₁ =>
      (PMF.uniformOfFintype (Matrix (Fin N) (Fin d) R)).map (fun A₂ => appendCols A₁ A₂)) =
      PMF.uniformOfFintype (Matrix (Fin N) (Fin (k + d)) R) := by
  let e : Matrix (Fin N) (Fin k) R × Matrix (Fin N) (Fin d) R ≃ Matrix (Fin N) (Fin (k + d)) R :=
    { toFun := fun p => appendCols p.fst p.snd
      invFun := fun A => (A.submatrix id (Fin.castAdd d), A.submatrix id (Fin.natAdd k))
      left_inv := fun ⟨A₁, A₂⟩ => by
        ext i j <;> simp [appendCols]
      right_inv := fun A => by
        ext i j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [appendCols] }
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map,
    show (fun p => appendCols p.fst p.snd) = ⇑e from rfl]
  exact PMF.uniformOfFintype_map_equiv e

/-- Secret-dimension padding wrapper: given an LWE sample `(A, b)` of secret dimension `k`, draw
`(A₂, s')` from `padLaw`, invoke a `(k + d)`-dimensional solver on `(appendCols A A₂, b + A₂ s')`,
and project the recovered secret back to `Fin k → ZMod q`. -/
@[expose] def padSecretSolver {N k d q : ℕ}
    (padLaw : PMF (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)))
    (solver : Matrix (Fin N) (Fin (k + d)) (ZMod q) → (Fin N → ZMod q) →
      PMF (Option (Fin (k + d) → ZMod q)))
    (A : Matrix (Fin N) (Fin k) (ZMod q)) (b : Fin N → ZMod q) :
    PMF (Option (Fin k → ZMod q)) :=
  padLaw.bind fun r =>
    (solver (appendCols A r.fst) (b + r.fst *ᵥ r.snd)).map (Option.map (· ∘ Fin.castAdd d))

/-- Semantic secret-padding step behind Paper 3, Theorem 20.1(c), over exact modular additive LWE
samples `(A, A *ᵥ s + e)` in `ZMod q` (the model of `KernelInversion.lean`) rather than the
source's `p`-bit discretized torus samples: if `solver` recovers every extended secret
`Fin.append s s'` on `(A, A *ᵥ Fin.append s s' + e)` with probability at least `r` and `padLaw` is
within statistical distance `δ` of uniform, then `padSecretSolver padLaw solver` recovers `some s`
in dimension `k` with probability at least `r - δ`. The torus model, the concrete `1 / 32` sampler
bound, and the runtime analysis are part of the full Paper 3 assembly tracked in #16720. -/
theorem prob_padSecretSolver_ge {N k d q : ℕ} [NeZero q]
    (err : PMF (Fin N → ZMod q))
    {padLaw : PMF (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q))} {δ r : ℝ}
    (hδ : 0 ≤ δ)
    (hclose : CloseTo padLaw
      (PMF.uniformOfFintype (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)))
      (ENNReal.ofReal δ))
    (solver : Matrix (Fin N) (Fin (k + d)) (ZMod q) → (Fin N → ZMod q) →
      PMF (Option (Fin (k + d) → ZMod q)))
    (s : Fin k → ZMod q)
    (hsolv : ∀ s' : Fin d → ZMod q,
      r ≤ (((PMF.uniformOfFintype (Matrix (Fin N) (Fin (k + d)) (ZMod q))).bind fun A =>
        err.bind fun e => solver A (A *ᵥ Fin.append s s' + e)).toOuterMeasure
          {some (Fin.append s s')}).toReal) :
    r - δ ≤
      (((PMF.uniformOfFintype (Matrix (Fin N) (Fin k) (ZMod q))).bind fun A =>
        err.bind fun e => padSecretSolver padLaw solver A (A *ᵥ s + e)).toOuterMeasure
          {some s}).toReal := by
  let ideal := PMF.uniformOfFintype (Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q))
  let cont (p : Matrix (Fin N) (Fin d) (ZMod q) × (Fin d → ZMod q)) :
      PMF (Option (Fin k → ZMod q)) :=
    (PMF.uniformOfFintype (Matrix (Fin N) (Fin k) (ZMod q))).bind fun A =>
      err.bind fun e =>
        (solver (appendCols A p.fst) (A *ᵥ s + e + p.fst *ᵥ p.snd)).map
          (Option.map (· ∘ Fin.castAdd d))
  have hreal_eq : ((PMF.uniformOfFintype (Matrix (Fin N) (Fin k) (ZMod q))).bind fun A =>
      err.bind fun e => padSecretSolver padLaw solver A (A *ᵥ s + e)) = padLaw.bind cont := by
    simp only [padSecretSolver, cont]
    pmf_swap
  have hdist := (hclose.bind_left cont).abs_toReal_sub_le hδ {some s}
  have hideal_ge : r ≤ ((ideal.bind cont).toOuterMeasure {some s}).toReal := by
    have hideal_split : ideal.bind cont =
        (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun s' =>
          ((PMF.uniformOfFintype (Matrix (Fin N) (Fin (k + d)) (ZMod q))).bind fun A =>
            err.bind fun e => solver A (A *ᵥ Fin.append s s' + e)).map
              (Option.map (· ∘ Fin.castAdd d)) := by
      simp only [ideal, cont, ← PMF.uniformOfFintype_prod, ← uniformOfFintype_appendCols,
        PMF.map_bind]
      pmf_swap
      simp only [appendCols_mulVec_append, add_right_comm]
    rw [hideal_split]
    have hpt : ∀ s' : Fin d → ZMod q, ENNReal.ofReal r ≤
        (((PMF.uniformOfFintype (Matrix (Fin N) (Fin (k + d)) (ZMod q))).bind fun A =>
          err.bind fun e => solver A (A *ᵥ Fin.append s s' + e)).map
            (Option.map (· ∘ Fin.castAdd d))).toOuterMeasure {some s} := fun s' => by
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : {some (Fin.append s s')} ⊆ Option.map (· ∘ Fin.castAdd d) ⁻¹' {some s} := by
        rintro _ rfl
        simp [Function.comp_def]
      refine le_trans ?_ (MeasureTheory.measure_mono hsub)
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hsolv s')
    have havg : ENNReal.ofReal r ≤
        ((PMF.uniformOfFintype (Fin d → ZMod q)).bind fun s' =>
          ((PMF.uniformOfFintype (Matrix (Fin N) (Fin (k + d)) (ZMod q))).bind fun A =>
            err.bind fun e => solver A (A *ᵥ Fin.append s s' + e)).map
              (Option.map (· ∘ Fin.castAdd d))).toOuterMeasure {some s} := by
      rw [PMF.toOuterMeasure_bind_apply]
      calc ENNReal.ofReal r
          = ∑' s', PMF.uniformOfFintype (Fin d → ZMod q) s' * ENNReal.ofReal r := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := tsum_le_tsum fun s' => mul_le_mul_of_nonneg_left (hpt s') zero_le
    ennreal_to_real at havg
    exact havg
  rw [hreal_eq]
  linarith [(abs_le.mp hdist).left]

end SecretPadding

/-! ### Section 5: Corollary 19.4 parameter regime (`RankParams` → `InvertParams`) -/

section Parameters

/-- Parameter regime of Paper 3, Theorem C and Lemma 19.3 (with constant `C = 2 ^ 8`). The source
conditions `1 ≤ k` and `2 ≤ q` follow from `rank` and `root_ge`. -/
structure InvertParams (N k q p : ℕ) (α γ ε : ℝ) : Prop where
  /-- Lattice rank at least `256`. -/
  rank : 256 ≤ N
  /-- Secret dimension at most `3 / 4` of the lattice rank. -/
  dim_le : (k : ℝ) ≤ (3 / 4 : ℝ) * N
  /-- Lower bound `2 ^ 8 √N ≤ q ^ (k / N)` for generic-matrix counting. -/
  root_ge : 2 ^ 8 * √N ≤ (q : ℝ) ^ ((k : ℝ) / N)
  /-- Upper bound `logb 2 q ≤ 2 ^ N`. -/
  log_modulus_le : Real.logb 2 q ≤ 2 ^ N
  /-- Positive LWE noise rate. -/
  rate_pos : 0 < α
  /-- SIVP approximation factor at least `1`. -/
  one_le_gamma : 1 ≤ γ
  /-- Positive wrap-around error budget. -/
  err_pos : 0 < ε
  /-- Error budget strictly below `1`. -/
  err_lt_one : ε < 1
  /-- Noise-rate / approximation-factor tradeoff `2 ^ 8 γ √(N log (N / ε)) q ^ (k / N) ≤ 1 / α`. -/
  noise_le : 2 ^ 8 * γ * √(N * Real.log (N / ε)) * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α
  /-- Truncation precision `logb 2 (2 ^ 8 N / α) ≤ p`. -/
  digits_le : Real.logb 2 (2 ^ 8 * N / α) ≤ p

/-- Parameter regime of Paper 3, Corollary 19.4, setting `N = ⌈2 k ℓ_q / ℓ_α⌉`. The source
condition `1 ≤ k` follows from `rank_eq` and `rank`; the truncation precision `p` is supplied
separately to `RankParams.toInvertParams`. -/
structure RankParams (N k q : ℕ) (α lq lα : ℝ) : Prop where
  /-- Modulus at least `2`. -/
  modulus : 2 ≤ q
  /-- Positive LWE noise rate. -/
  rate_pos : 0 < α
  /-- `lq = logb 2 q`. -/
  lq_eq : lq = Real.logb 2 q
  /-- `lα = logb 2 (1 / α)`. -/
  lα_eq : lα = Real.logb 2 (1 / α)
  /-- Chosen lattice rank `N = ⌈2 k ℓ_q / ℓ_α⌉`. -/
  rank_eq : N = ⌈2 * k * lq / lα⌉₊
  /-- Rank at least `256`. -/
  rank : 256 ≤ N
  /-- Sufficiently small noise rate: `logb 2 (N log N) + 18 ≤ ℓ_α`. -/
  le_lα : Real.logb 2 (N * Real.log N) + 18 ≤ lα
  /-- `ℓ_α ≤ ℓ_q`. -/
  lα_le : lα ≤ lq
  /-- `ℓ_q ≤ 2 ^ N`. -/
  lq_le : lq ≤ 2 ^ N
  /-- `ℓ_α ^ 2 ≤ 2 k ℓ_q`. -/
  sq_le : lα ^ 2 ≤ 2 * k * lq

namespace RankParams

variable {N k q : ℕ} {α lq lα : ℝ}

private theorem rank_pos (H : RankParams N k q α lq lα) : (0 : ℝ) < N := by
  have := H.rank
  cast_linarith

private theorem one_le_log (H : RankParams N k q α lq lα) : 1 ≤ Real.log N :=
  (Real.le_log_iff_exp_le H.rank_pos).mpr <| by
    have hN : (256 : ℝ) ≤ N := Nat.cast_le.mpr H.rank
    linarith [Real.exp_one_lt_d9]

private theorem eighteen_le (H : RankParams N k q α lq lα) : 18 ≤ lα := by
  have hN1 : (1 : ℝ) ≤ N := le_trans (by norm_num) (Nat.cast_le.mpr H.rank)
  have h1 : (1 : ℝ) ≤ N * Real.log N := one_le_mul_of_one_le_of_one_le hN1 H.one_le_log
  linarith [Real.logb_nonneg one_lt_two h1, H.le_lα]

private theorem star_mem (H : RankParams N k q α lq lα) :
    ((N : ℝ) - 1) * lα ≤ 2 * k * lq ∧ 2 * k * lq ≤ N * lα := by
  have hlα : 0 < lα := by linarith [H.eighteen_le]
  have hnn : 0 ≤ 2 * k * lq / lα := div_nonneg ((sq_nonneg _).trans H.sq_le) hlα.le
  rw [← le_div_iff₀ hlα, ← div_le_iff₀ hlα, sub_le_iff_le_add]
  exact ⟨H.rank_eq ▸ (Nat.ceil_lt_add_one hnn).le, H.rank_eq ▸ Nat.le_ceil _⟩

/-- Lower bound `2 ^ 8 √N ≤ q ^ (k / N)` under `RankParams`. -/
theorem root_ge (H : RankParams N k q α lq lα) : 2 ^ 8 * √N ≤ (q : ℝ) ^ ((k : ℝ) / N) := by
  have hN_pos := H.rank_pos
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast H.modulus
  have hlog := H.one_le_log
  have hlα : 0 < lα := by linarith [H.eighteen_le]
  have hprod_pos : 0 < 2 * (k : ℝ) * lq := (pow_pos hlα 2).trans_le H.sq_le
  have hratio : lα / (2 * k * lq / lα) ≤ 1 := by
    rw [div_div_eq_mul_div, ← sq]
    exact (div_le_one hprod_pos).mpr H.sq_le
  have hinv_le : 1 / (N : ℝ) ≤ 1 / (2 * k * lq / lα) :=
    one_div_le_one_div_of_le (div_pos hprod_pos hlα) ((div_le_iff₀ hlα).mpr H.star_mem.right)
  have hexp : (lα - 1) / 2 ≤ (k : ℝ) / N * lq :=
    calc (lα - 1) / 2 ≤ lα / 2 - lα / (2 * k * lq / lα) / 2 := by linarith
      _ = lα / 2 * (1 - 1 / (2 * k * lq / lα)) := by ring
      _ ≤ lα / 2 * (1 - 1 / N) := by gcongr
      _ = ((N : ℝ) - 1) * lα / 2 / N := by field_simp [hN_pos.ne']
      _ ≤ (k : ℝ) / N * lq := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN_pos]
          linarith [H.star_mem.left]
  have h2lα : 2 ^ 18 * (N * Real.log N) ≤ (2 : ℝ) ^ lα := by
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two H.le_lα
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at hpow
    have h18 : (2 : ℝ) ^ (18 : ℝ) = 2 ^ 18 := by norm_num
    linarith
  have h2 : 2 ^ 8 * √N ≤ (2 : ℝ) ^ ((lα - 1) / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq_rhs : ((2 : ℝ) ^ ((lα - 1) / 2)) ^ 2 = (2 : ℝ) ^ lα / 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((lα - 1) / 2)) 2, ← Real.rpow_mul zero_le_two,
        show (lα - 1) / 2 * (2 : ℕ) = lα - 1 by ring, Real.rpow_sub zero_lt_two, Real.rpow_one]
    rw [mul_pow, Real.sq_sqrt hN_pos.le, hsq_rhs]
    nlinarith [mul_le_mul_of_nonneg_left hlog hN_pos.le]
  have h3 : (2 : ℝ) ^ ((lα - 1) / 2) ≤ (q : ℝ) ^ ((k : ℝ) / N) := by
    have hqpow : (q : ℝ) ^ ((k : ℝ) / N) = (2 : ℝ) ^ ((k : ℝ) / N * lq) := by
      rw [H.lq_eq, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) (by linarith)]
    rw [hqpow]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  exact h2.trans h3

/-- Paper 3, Corollary 19.4: `RankParams` together with a truncation precision
`logb 2 (2 ^ 8 N / α) ≤ p` implies `InvertParams` with
`γ = α ^ (-1 / 2) / (2 ^ 9 √(N log N))` and `ε = 1 / 4`. -/
theorem toInvertParams (H : RankParams N k q α lq lα) {p : ℕ}
    (hp : Real.logb 2 (2 ^ 8 * N / α) ≤ p) :
    InvertParams N k q p α (α ^ (-(1 / 2 : ℝ)) / (2 ^ 9 * √(N * Real.log N))) (1 / 4) := by
  have hN : (256 : ℝ) ≤ N := by exact_mod_cast H.rank
  have hN_pos := H.rank_pos
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast H.modulus
  have hα := H.rate_pos
  have hlog := H.one_le_log
  have hlα : 0 < lα := by linarith [H.eighteen_le]
  have h2k : 2 * (k : ℝ) ≤ N :=
    le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left H.lα_le (by positivity)).trans H.star_mem.right) hlα
  have hinv : 2 ^ 18 * (N * Real.log N) ≤ 1 / α := by
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two H.le_lα
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      H.lα_eq, Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at hpow
    have h18 : (2 : ℝ) ^ (18 : ℝ) = 2 ^ 18 := by norm_num
    linarith
  have hroot_le : (q : ℝ) ^ ((k : ℝ) / N) ≤ √(1 / α) := by
    have hexp : (k : ℝ) / N * lq ≤ (1 / 2 : ℝ) * lα := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith [H.star_mem.right]
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    rw [H.lq_eq, H.lα_eq, mul_comm ((k : ℝ) / N), mul_comm (1 / 2 : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_mul zero_le_two,
      Real.rpow_logb zero_lt_two (by norm_num) (by linarith),
      Real.rpow_logb zero_lt_two (by norm_num) (by positivity), ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  have hgamma : 1 ≤ α ^ (-(1 / 2 : ℝ)) / (2 ^ 9 * √(N * Real.log N)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (α ^ _),
      ← Real.rpow_mul hα.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by ring, Real.rpow_neg_one,
      ← one_div]
    linarith
  have hlog4 : Real.log ((N : ℝ) / (1 / 4)) ≤ 2 * Real.log N := by
    rw [show (N : ℝ) / (1 / 4) = 4 * N by ring, Real.log_mul (by norm_num) hN_pos.ne']
    linarith [Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ N)]
  have hnoise : 2 ^ 8 * (α ^ (-(1 / 2 : ℝ)) / (2 ^ 9 * √(N * Real.log N))) *
      √(N * Real.log ((N : ℝ) / (1 / 4))) * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α := by
    have hsq1 : √(N * (2 * Real.log N)) = √2 * √(N * Real.log N) := by
      rw [show (N : ℝ) * (2 * Real.log N) = 2 * (N * Real.log N) by ring,
        Real.sqrt_mul zero_le_two]
    have hsq2 : α ^ (-(1 / 2 : ℝ)) * √(1 / α) = 1 / α := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_eq_rpow,
        one_div (α ^ (1 / 2 : ℝ)), ← Real.rpow_neg hα.le, ← Real.rpow_add hα,
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, one_div]
    have hden : √((N : ℝ) * Real.log N) ≠ 0 := by positivity
    have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    calc _ ≤ 2 ^ 8 * (α ^ (-(1 / 2 : ℝ)) / (2 ^ 9 * √(N * Real.log N))) *
            √(N * (2 * Real.log N)) * √(1 / α) := by gcongr
      _ = (√2 / 2) * (α ^ (-(1 / 2 : ℝ)) * √(1 / α)) := by
          rw [hsq1]
          field_simp [hden]
      _ ≤ 1 / α := by
          rw [hsq2]
          nlinarith [div_nonneg zero_le_one hα.le]
  exact ⟨H.rank, by linarith, H.root_ge, H.lq_eq ▸ H.lq_le, hα, hgamma, by norm_num, by norm_num,
    hnoise, hp⟩

end RankParams

end Parameters

/-! ### Concrete witnesses -/

private example :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
      Submodule.span ℤ {(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))}
    ∃ w, pickBestSIVP L (j := 3)
      ![none, some (fun _ => WithLp.toLp 2 ![3]), some (fun _ => WithLp.toLp 2 ![2])] = some w ∧
      SIVP.IsSolution 2 L w := by
  intro L
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hb_li : LinearIndependent ℤ (fun _ : Fin 1 => (⟨e₀, Submodule.subset_span rfl⟩ : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    have h0 := congrFun (congrArg (WithLp.ofLp ∘ Subtype.val) hg) 0
    simpa [Subsingleton.elim i 0, e₀] using h0
  let b : Module.Basis (Fin 1) ℤ L := Module.Basis.mk hb_li (by
    rintro ⟨v, hv⟩ _
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)))
  have h1 := sivp_of_rank_one b (le_refl (1 : ℝ))
  have hrk : finrank ℤ L = 1 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hmin1 : 1 ≤ successiveMinimum L (finrank ℤ L) := by
    have hnorm := h1.norm_le (⟨0, by omega⟩ : Fin (finrank ℤ L))
    simpa [b, e₀, EuclideanSpace.norm_eq] using hnorm
  have hmem : ∀ i : Fin (finrank ℤ L), (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) ∈ L :=
    fun _ => by
      have : (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) = (2 : ℤ) • e₀ := by
        ext i
        fin_cases i
        norm_num [e₀]
      rw [this]
      exact Submodule.smul_mem L (2 : ℤ) (Submodule.subset_span rfl)
  have hli : LinearIndependent ℝ
      (fun _ : Fin (finrank ℤ L) => (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have : Subsingleton (Fin (finrank ℤ L)) := by
      rw [hrk]
      infer_instance
    have h0 := congrFun (congrArg WithLp.ofLp hg) 0
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i
      (fun j _ hj => absurd (Subsingleton.elim j i) hj) (by simp)] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    linarith
  have hsol : SIVP.IsSolution 2 L
      (fun _ : Fin (finrank ℤ L) => (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))) :=
    ⟨hli, hmem, fun _ => by
      have h2 : ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
        simp [EuclideanSpace.norm_eq]
      linarith⟩
  exact pickBestSIVP_spec (i := 2) rfl hsol

private example :
    RankParams 1024 256 (2 ^ 64) ((2 : ℝ) ^ (-32 : ℤ)) 64 32 ∧
      InvertParams 1024 256 (2 ^ 64) 50 ((2 : ℝ) ^ (-32 : ℤ))
        (((2 : ℝ) ^ (-32 : ℤ)) ^ (-(1 / 2 : ℝ)) / (2 ^ 9 * √((1024 : ℕ) * Real.log 1024)))
        (1 / 4) := by
  have hlq : (64 : ℝ) = Real.logb 2 ((2 ^ 64 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hlα : (32 : ℝ) = Real.logb 2 (1 / (2 : ℝ) ^ (-32 : ℤ)) := by
    rw [show (1 : ℝ) / (2 : ℝ) ^ (-32 : ℤ) = (2 : ℝ) ^ (32 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hlog : Real.logb 2 ((1024 : ℕ) * Real.log 1024) + 18 ≤ 32 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog1024 : Real.log 1024 ≤ 16 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith
    have hprod : ((1024 : ℕ) : ℝ) * Real.log 1024 ≤ 2 ^ (14 : ℕ) := by
      have : (1024 : ℝ) * Real.log 1024 ≤ 1024 * 16 := by gcongr
      norm_num at this ⊢
      linarith
    have hpos : 0 < ((1024 : ℕ) : ℝ) * Real.log 1024 :=
      mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hlb : Real.logb 2 (((1024 : ℕ) : ℝ) * Real.log 1024) ≤ 14 := by
      have h14 : (14 : ℝ) = Real.logb 2 (2 ^ (14 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      rw [h14]
      exact (Real.logb_le_logb one_lt_two hpos (by positivity)).mpr hprod
    linarith
  have hdig : Real.logb 2 (2 ^ 8 * (1024 : ℕ) / (2 : ℝ) ^ (-32 : ℤ)) ≤ (50 : ℕ) := by
    rw [show (2 : ℝ) ^ 8 * (1024 : ℕ) / (2 : ℝ) ^ (-32 : ℤ) = (2 : ℝ) ^ (50 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ 1024 :=
    (by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans (pow_le_pow_right₀ one_le_two (by decide))
  have hr : RankParams 1024 256 (2 ^ 64) ((2 : ℝ) ^ (-32 : ℤ)) 64 32 :=
    ⟨by decide, by positivity, hlq, hlα, by norm_num, by decide, hlog, by norm_num, h64,
      by norm_num⟩
  exact ⟨hr, hr.toInvertParams hdig⟩

end Cslib.Crypto.LWE
