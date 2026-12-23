/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.KakeyaAndMergers
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.Extractor.LeftoverHash
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Concrete-Parameter Curve-Tube Incidence and High-Min-Entropy Curve-Merger Steps

This module does **not** prove the full cited universal parameter-instantiation curve-merger
theorem of [DvirKoppartySarafSudan2013] or a general somewhere-`k`-source merger. Instead,
building on the multivariate Hasse calculus, multiplicity Schwartz–Zippel lemma, and Lagrange
curve merger in `CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod`, it provides
concrete-parameter steps for caller-supplied `CurveTubeParams`:

1. **Curve-tube incidence and high-min-entropy / somewhere-random curve-merger step**: we prove a
   heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves (`curveTubeIncidenceBound_of_le`)
   and deduce a concrete-parameter curve-merger bound (`isSource_curveMerger`) into
   `Cslib.Probability.PMF.IsSource` with exact min-entropy `log₂ K_out` (via
   `Cslib.Probability.PMF.isSource_of_heavy_le_exact`, with zero `log₂(1 - ε)` loss). Because
   `CurveTubeParams` enforces `0 < P.dropOrder` and the hypotheses `P.dropOrder ≤ P.mult` and
   `K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n` force `P.mult ≤ P.polyDeg`
   whenever `1 ≤ n` and `1 ≤ K_out`, the first term of `curveMergerError P k` is at least
   `|F| ^ (n - 1) * 2 ^ (-k)` and hence `1 ≤ curveMergerError P k` whenever
   `k ≤ (n - 1) * log₂ |F|`. The bound is therefore nontrivial only in the high-min-entropy /
   somewhere-random regime `k > (n - 1) * log₂ |F|`. Proving the universal DKSS parameter
   instantiation (`∀ Λ δ ε, ∃ ...`) and verifying primary-source locators remain open in #12425.
2. **Two-universal hashing and seed-majority simulation steps**: composing `curveMergerDist`
   (with the curve seed `t : F` marginalized out) with two-universal hashing
   (`dist_curveMergerTwoUniversal_le`) bounds `(s, output)` statistical distance to uniform on
   `Seed × Output` in terms of `curveMergerError P k`; for any bounded-error predicate
   `V : Output → Bool`, voting over all seed pairs `(t, s)` in `seedMajority` yields a
   failure-probability bound over `x ~ μ`
   (`toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`) and a per-`(V, ans)` support
   witness (`exists_seedMajority_eq_of_curveMergerExtractor`).

## Main definitions

* `Cslib.Combinatorics.FiniteField.CurveTubeParams`,
  `Cslib.Combinatorics.FiniteField.CurveTubeIncidenceBound`: parameter bundle and heavy-tube
  incidence predicate for degree-`(Λ - 1)` Lagrange curves `Kakeya.lagrangeCurveMerger`.
* `Cslib.Combinatorics.FiniteField.curveMergerDist`,
  `Cslib.Combinatorics.FiniteField.curveMergerError`,
  `Cslib.Combinatorics.FiniteField.seedMajority`: Lagrange curve merger distribution,
  concrete-parameter error bound, and strict-majority vote over `F × Seed`.

## Main results

* `Cslib.Combinatorics.FiniteField.CurveTubeParams.card_lt_of_incidence_bound`,
  `Cslib.Combinatorics.FiniteField.curveTubeIncidenceBound_of_le`,
  `Cslib.Combinatorics.FiniteField.isSource_curveMerger`,
  `Cslib.Combinatorics.FiniteField.dist_curveMergerTwoUniversal_le`,
  `Cslib.Combinatorics.FiniteField.toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`,
  `Cslib.Combinatorics.FiniteField.exists_seedMajority_eq_of_curveMergerExtractor`:
  concrete-parameter curve-tube incidence discharge, high-min-entropy (`k > (n - 1) * log₂ |F|`)
  curve-merger step, two-universal hash composition step, seed-majority failure bound, and
  support averaging witness.

## References

* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby, *A Pseudorandom Generator from any One-way
  Function*][HILL1999]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
-/

public section

namespace Cslib.Combinatorics.FiniteField

open Finset MvPolynomial Cslib.Combinatorics.Kakeya Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators NNReal

/-! ### Part 1: Concrete-Parameter Curve-Tube Incidence & High-Min-Entropy Curve-Merger Step -/

/-- Parameter record for DKSS degree-`(Λ - 1)` Lagrange curve incidence in `F ^ n`. -/
structure CurveTubeParams (F : Type*) (n Λ : ℕ) where
  /-- Distinct interpolation nodes in `F`. -/
  nodes : Fin Λ ↪ F
  /-- Vanishing multiplicity `m` enforced on the target set `B`. -/
  mult : ℕ
  /-- Dropped vanishing order `1 ≤ r ≤ m` defining the exceptional set `Z`. -/
  dropOrder : ℕ
  /-- Total degree bound `d` of the interpolating polynomial. -/
  polyDeg : ℕ
  /-- Positive dropped vanishing order (`0 < dropOrder`), preventing the degenerate `dropOrder = 0`
  escape where `Z = Finset.univ` satisfies `CurveTubeIncidenceBound` vacuously and
  `curveMergerError` divides by zero. -/
  dropOrder_pos : 0 < dropOrder

/-- Under `P.polyDeg < P.dropOrder * Fintype.card F` (nontrivial Schwartz–Zippel density
`d / (r |F|) < 1`, relying on `0 < P.dropOrder`), any exceptional set `Z` satisfying the
`CurveTubeIncidenceBound` cardinality bound `#Z * P.dropOrder * |F| ≤ P.polyDeg * |F| ^ n` has
`#Z < |F| ^ n` and is therefore a strict subset of `Finset.univ`. -/
theorem CurveTubeParams.card_lt_of_incidence_bound {F : Type*} [Fintype F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ) (hdeg : P.polyDeg < P.dropOrder * Fintype.card F)
    {Z : Finset (Fin n → F)}
    (hZ : #Z * P.dropOrder * Fintype.card F ≤ P.polyDeg * Fintype.card F ^ n) :
    #Z < Fintype.card F ^ n ∧ Z ≠ Finset.univ := by
  have hpow_pos : 0 < Fintype.card F ^ n :=
    pow_pos (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hdeg)) n
  have hlt : #Z < Fintype.card F ^ n := by
    by_contra hge
    have h1 : Fintype.card F ^ n * (P.dropOrder * Fintype.card F) ≤
        #Z * (P.dropOrder * Fintype.card F) :=
      Nat.mul_le_mul_right _ (not_lt.mp hge)
    have h2 : #Z * (P.dropOrder * Fintype.card F) ≤ P.polyDeg * Fintype.card F ^ n := by
      simpa only [mul_assoc] using hZ
    have h3 : P.polyDeg * Fintype.card F ^ n <
        (P.dropOrder * Fintype.card F) * Fintype.card F ^ n :=
      Nat.mul_lt_mul_of_pos_right hdeg hpow_pos
    rw [mul_comm (Fintype.card F ^ n)] at h1
    exact (lt_of_le_of_lt (h1.trans h2) h3).false
  refine ⟨hlt, fun heq => hlt.ne ?_⟩
  rw [heq, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Pure-math heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves
`Kakeya.lagrangeCurveMerger` hitting a target set `B ⊆ F ^ n`. -/
@[expose] def CurveTubeIncidenceBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ) : Prop :=
  ∀ B : Finset (Fin n → F),
    #B * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n →
    ∃ Z : Finset (Fin n → F),
      #Z * P.dropOrder * Fintype.card F ≤ P.polyDeg * Fintype.card F ^ n ∧
      ∀ (x : Fin Λ → (Fin n → F)) (i₀ : Fin Λ), x i₀ ∉ Z →
        #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1) ≤
          P.polyDeg * (Λ - 1)

/-- Concrete-parameter curve-tube incidence discharge step (for caller-supplied `P`, not the
universal parameter-instantiation theorem of [DvirKoppartySarafSudan2013], tracked in #12425):
holds whenever `P.dropOrder ≤ P.mult` (`0 < P.dropOrder` is bundled in `CurveTubeParams`). -/
theorem curveTubeIncidenceBound_of_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ) (hrm : P.dropOrder ≤ P.mult) :
    CurveTubeIncidenceBound P := by
  classical
  intro B hB
  by_cases hn0 : n = 0
  · subst hn0
    have hBe : B = ∅ := by
      rw [Nat.choose_zero_right, Nat.choose_zero_right, mul_one] at hB
      exact Finset.card_eq_zero.mp (by omega)
    refine ⟨∅, by simp, fun x i₀ _ => ?_⟩
    simp [hBe]
  have hn : 1 ≤ n := by omega
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_van⟩ := exists_ne_zero_forall_vanishesToOrder hn B hB
  set Z : Finset (Fin n → F) := univ.filter fun y => VanishesToOrder Q y P.dropOrder
  refine ⟨Z, ?_, fun x i₀ hx => ?_⟩
  · have hpi : Fintype.piFinset (fun _ : Fin n => (univ : Finset F)) = univ := by
      ext y
      simp only [Fintype.mem_piFinset, mem_univ, implies_true]
    have hsz : ∑ y : Fin n → F, vanishingMult Q y ≤ Q.totalDegree * Fintype.card F ^ (n - 1) := by
      simpa only [hpi, card_univ] using sum_vanishingMult_piFinset_le hn hQ_ne (univ : Finset F)
    have hZ_sum : #Z * P.dropOrder ≤ ∑ y : Fin n → F, vanishingMult Q y :=
      calc #Z * P.dropOrder = ∑ _y ∈ Z, P.dropOrder := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Z, vanishingMult Q y :=
          sum_le_sum fun y hy => (le_vanishingMult_iff hQ_ne y P.dropOrder).mpr (mem_filter.mp hy).2
        _ ≤ ∑ y : Fin n → F, vanishingMult Q y :=
          sum_le_sum_of_subset (subset_univ Z)
    calc #Z * P.dropOrder * Fintype.card F
        ≤ (Q.totalDegree * Fintype.card F ^ (n - 1)) * Fintype.card F :=
          Nat.mul_le_mul_right _ (hZ_sum.trans hsz)
      _ = Q.totalDegree * Fintype.card F ^ n := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ P.polyDeg * Fintype.card F ^ n := Nat.mul_le_mul_right _ hQ_deg
  · have hnot : ¬ VanishesToOrder Q (x i₀) P.dropOrder := fun h =>
      hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold VanishesToOrder at hnot
    push Not at hnot
    obtain ⟨idx, hidx_lt, hidx_ne⟩ := hnot
    set R := mvHasseDeriv idx Q
    set g : Polynomial F := MvPolynomial.aeval (lagrangeCurvePoly P.nodes x) R
    have hg_eval : g.eval (P.nodes i₀) = MvPolynomial.eval (x i₀) R := by
      rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
      exact congrArg (fun a => MvPolynomial.eval a R) (eval_lagrangeCurveMerger_node P.nodes x i₀)
    have hg_ne : g ≠ 0 := fun h => by
      rw [h, Polynomial.eval_zero] at hg_eval
      exact hidx_ne hg_eval.symm
    have hg_deg : g.natDegree ≤ P.polyDeg * (Λ - 1) :=
      (natDegree_aeval_le_mul (fun v => natDegree_lagrangeCurvePoly_le P.nodes x v) R).trans
        (Nat.mul_le_mul_right _ (((totalDegree_mvHasseDeriv_le idx Q).trans (Nat.sub_le _ _)).trans
          hQ_deg))
    have hrm_ge : ∀ t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
        P.mult - P.dropOrder + 1 ≤ g.rootMultiplicity t := by
      intro t ht
      have hVR := vanishesToOrder_mvHasseDeriv (hQ_van _ (mem_filter.mp ht).2) idx
      exact (Polynomial.le_rootMultiplicity_iff hg_ne).mpr
        (pow_X_sub_C_dvd_aeval_of_vanishesToOrder R (lagrangeCurvePoly P.nodes x) t
          (vanishesToOrder_mono (by omega) hVR))
    calc #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1)
        = ∑ _t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
            (P.mult - P.dropOrder + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
            g.rootMultiplicity t := sum_le_sum hrm_ge
      _ ≤ g.natDegree := Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree g _
      _ ≤ P.polyDeg * (Λ - 1) := hg_deg

/-- Output distribution of the DKSS Lagrange curve merger on a joint block source `μ` (sampling
`x ~ μ` and a uniform curve parameter `t : F`, then outputting `lagrangeCurveMerger nodes x t` with
`t` marginalized out). -/
@[expose] noncomputable def curveMergerDist {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (μ : PMF (Fin Λ → (Fin n → F))) : PMF (Fin n → F) :=
  μ.bind fun x => (PMF.uniformOfFintype F).map fun t => lagrangeCurveMerger nodes x t

/-- Concrete-parameter error bound of the Lagrange curve merger at block min-entropy `k` (for
parameters satisfying `1 ≤ P.dropOrder ≤ P.mult`). Whenever `1 ≤ n`, `1 ≤ K_out`, and
`K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n`, the first term is at
least `|F| ^ (n - 1) * 2 ^ (-k)`, so `1 ≤ curveMergerError P k` for all
`k ≤ (n - 1) * log₂ |F|`. -/
@[expose] noncomputable def curveMergerError {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (k : ℝ) : ℝ≥0 :=
  ⟨((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ), by positivity⟩

private theorem curveMergerDist_sum_finset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (nodes : Fin Λ ↪ F) (μ : PMF (Fin Λ → (Fin n → F))) (B : Finset (Fin n → F)) :
    ∑ y ∈ B, (curveMergerDist nodes μ y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger nodes x t ∈ B} : ℝ) / Fintype.card F) := by
  have hout_y : ∀ y : Fin n → F, (curveMergerDist nodes μ y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger nodes x t = y} : ℝ) / Fintype.card F) := fun y => by
    dsimp only [curveMergerDist]
    rw [bind_apply_toReal]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [PMF.map_apply, tsum_fintype]
    simp only [← Finset.sum_filter, PMF.uniformOfFintype_apply]
    ennreal_to_real
    simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv, eq_comm]
  rw [sum_congr rfl fun y _ => hout_y y, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← sum_div]
  congr 2
  norm_cast
  rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
    hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine congrArg Finset.card (Finset.ext fun t => ?_)
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨lagrangeCurveMerger nodes x t, h, rfl⟩⟩

private theorem sum_filter_map_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : PMF α) (f : α → β) (Z : Finset β) :
    ∑ x ∈ univ.filter (fun x => f x ∈ Z), (μ x).toReal =
      ∑ z ∈ Z, ((μ.map f) z).toReal := by
  classical
  have hmap : ∀ z : β, ((μ.map f) z).toReal =
      ∑ x ∈ univ.filter (fun x => f x = z), (μ x).toReal := fun z => by
    rw [PMF.map_apply, tsum_fintype]
    simp only [eq_comm (a := z), ← Finset.sum_filter]
    ennreal_to_real
  rw [sum_congr rfl fun z _ => hmap z, ← Finset.sum_biUnion (fun z₁ _ z₂ _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine sum_congr (by
    ext x
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨f x, h, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩) fun _ _ => rfl

/-- Concrete-parameter curve-merger step (not the full cited universal parameter-instantiation
merger of [DvirKoppartySarafSudan2013] or a general somewhere-`k`-source merger; tracked in
#12425): if `P.dropOrder ≤ P.mult` and the `i₀`-th marginal of `μ` has min-entropy `≥ k`,
then `curveMergerDist P.nodes μ` is a `(Real.logb 2 K_out, curveMergerError P k)`-source (exact
min-entropy via mass redistribution). Because `1 ≤ curveMergerError P k` whenever `1 ≤ n` and
`k ≤ (n - 1) * log₂ |F|`, this bound is nontrivial only in the high-min-entropy /
somewhere-random regime `k > (n - 1) * log₂ |F|`. -/
theorem isSource_curveMerger
    {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    IsSource (curveMergerDist P.nodes μ) (Real.logb 2 K_out) (curveMergerError P k) := by
  classical
  set out := curveMergerDist P.nodes μ
  set B : Finset (Fin n → F) := univ.filter fun y => (K_out : ℝ)⁻¹ < (out y).toReal
  have hK_real_pos : (0 : ℝ) < (K_out : ℝ) := by exact_mod_cast hK_pos
  have hB_lt : #B < K_out := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · rw [hBe, card_empty]
      omega
    · have hlt : (#B : ℝ) * (K_out : ℝ)⁻¹ < 1 :=
        calc (#B : ℝ) * (K_out : ℝ)⁻¹
            = ∑ _y ∈ B, (K_out : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
          _ < ∑ y ∈ B, (out y).toReal :=
              Finset.sum_lt_sum_of_nonempty hBne fun y hy => (mem_filter.mp hy).2
          _ ≤ ∑ y : Fin n → F, (out y).toReal :=
              sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          _ = 1 := sum_toReal out
      have hdiv : (#B : ℝ) / (K_out : ℝ) < 1 := by rwa [div_eq_mul_inv]
      exact_mod_cast (div_lt_one hK_real_pos).mp hdiv
  obtain ⟨Z, hZ_card, hZ_good⟩ := curveTubeIncidenceBound_of_le P hrm B
    ((Nat.mul_le_mul_right _ hB_lt.le).trans_lt hK)
  refine isSource_of_heavy_le_exact out hK_pos
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using hK_le) ?_
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hheavy_eq : (out.toOuterMeasure {y | (K_out : ℝ)⁻¹ < (out y).toReal}).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F) := by
    rw [toOuterMeasure_apply_toReal]
    simpa only [Set.mem_ofPred_eq, ← sum_filter] using curveMergerDist_sum_finset P.nodes μ B
  rw [hheavy_eq, ← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin Λ → Fin n → F))
    (fun x => x i₀ ∈ Z)]
  change _ ≤ ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
  refine add_le_add ?_ ?_
  · have hpart1 :
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z),
          (μ x).toReal * ((#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F) ≤
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z), (μ x).toReal :=
      sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg <|
        (div_le_one hq_pos).mpr (by exact_mod_cast (card_filter_le univ _).trans_eq card_univ)
    have hZ_real : (#Z : ℝ) ≤
        ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos P.dropOrder_pos Fintype.card_pos
      rw [le_div_iff₀ hden]
      exact_mod_cast (show #Z * (P.dropOrder * Fintype.card F) ≤ P.polyDeg * Fintype.card F ^ n by
        simpa only [mul_assoc] using hZ_card)
    calc _ ≤ ∑ z ∈ Z, ((μ.map fun x => x i₀) z).toReal :=
            hpart1.trans_eq (sum_filter_map_toReal μ (fun x => x i₀) Z)
      _ ≤ ∑ _z ∈ Z, (2 : ℝ) ^ (-k) := sum_le_sum fun z _ => (le_minEntropy_iff _).mp hk z
      _ = (#Z : ℝ) * (2 : ℝ) ^ (-k) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ_real (by positivity)
  · set B_err : ℝ := ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
        (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
    have hgood_bound : ∀ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z),
        (#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F ≤ B_err := by
      intro x hx
      have hden : (0 : ℝ) < (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
      rw [div_le_div_iff₀ hq_pos hden]
      have hnat : #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} *
          ((P.mult - P.dropOrder + 1) * Fintype.card F) ≤
          (P.polyDeg * (Λ - 1)) * Fintype.card F := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (hZ_good x i₀ (mem_filter.mp hx).2)
      exact_mod_cast hnat
    calc _ ≤ ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z), (μ x).toReal * B_err :=
            sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (hgood_bound x hx) ENNReal.toReal_nonneg
      _ = (∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z), (μ x).toReal) * B_err := by
            rw [sum_mul]
      _ ≤ (∑ x : Fin Λ → Fin n → F, (μ x).toReal) * B_err :=
            mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg)
              (by positivity)
      _ = B_err := by rw [sum_toReal μ, one_mul]

/-! ### Part 2: Two-Universal Hash Composition and Seed-Majority Simulation Steps -/

/-- Concrete-parameter curve-merger and two-universal hashing composition step (not a general
weak-source extractor; tracked in #12425): composing `curveMergerDist P.nodes μ` (with the curve
seed `t : F` marginalized out) with a two-universal hash family (`IsTwoUniversal`) produces
`(s, hash s y)` (revealing only the hash seed `s : Seed`) within statistical distance
`curveMergerError P k + δ / 2` of uniform on `Seed × Output`. Nontrivial only when
`k > (n - 1) * log₂ |F|` (for `1 ≤ n`, `k ≤ (n - 1) * log₂ |F|` gives
`1 ≤ curveMergerError P k`). -/
theorem dist_curveMergerTwoUniversal_le
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    {hash : Seed → (Fin n → F) → Output}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    {δ : ℝ} (hδ : 0 < δ)
    (hlog : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ Real.logb 2 K_out)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    dist ((curveMergerDist P.nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => (s, hash s y))
      (PMF.uniformOfFintype (Seed × Output)) ≤ (curveMergerError P k : ℝ) + δ / 2 :=
  (hhash.isStrongExtractor_of_logb_le hδ hlog).dist_le_of_isSource
    (isSource_curveMerger P hrm hK_pos hK_le hK μ i₀ hk)

/-- Strict-majority vote of `V : Output → Bool` over all seed pairs `(t, s) : F × Seed` evaluating
`ext (lagrangeCurveMerger nodes x t) s` on a fixed block tuple `x`. -/
@[expose] noncomputable def seedMajority {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (ext : (Fin n → F) → Seed → Output)
    (V : Output → Bool) (x : Fin Λ → (Fin n → F)) : Bool :=
  decide (Fintype.card (F × Seed) <
    2 * #{p : F × Seed | V (ext (lagrangeCurveMerger nodes x p.1) p.2) = true})

private theorem curveMergerExtractor_expect_bool
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (ext : (Fin n → F) → Seed → Output)
    (μ : PMF (Fin Λ → (Fin n → F))) (V : Output → Bool) :
    ∑ y : Output, (((curveMergerDist nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => ext y s) y).toReal *
        (if V y = true then (1 : ℝ) else 0) =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{p : F × Seed | V (ext (lagrangeCurveMerger nodes x p.1) p.2) = true} : ℝ) /
          Fintype.card (F × Seed)) := by
  classical
  set D : PMF Output := (curveMergerDist nodes μ).bind fun y =>
    (PMF.uniformOfFintype Seed).map fun s => ext y s
  have hD_eq : ∀ y : Output, (D y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ) /
          Fintype.card (F × Seed)) := fun y => by
    dsimp only [D, curveMergerDist]
    rw [PMF.bind_bind, bind_apply_toReal]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype,
      ← Finset.sum_filter]
    ennreal_to_real
    simp only [mul_sum, Fintype.card_prod, Nat.cast_mul, sum_filter, mul_ite, mul_zero,
      ← mul_inv, eq_comm]
    rw [← Fintype.sum_prod_type', ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [sum_congr rfl fun y _ => by rw [hD_eq y, sum_mul], Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  have hsum_y : (∑ y : Output,
      (#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ) /
        Fintype.card (F × Seed) * if V y = true then (1 : ℝ) else 0) =
      (∑ y ∈ univ.filter (fun y : Output => V y = true),
        (#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ)) /
        Fintype.card (F × Seed) := by
    rw [sum_div, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hsum_y]
  congr 1
  norm_cast
  rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
    hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨ext (lagrangeCurveMerger nodes x p.1) p.2, h, rfl⟩⟩

private theorem seedMajority_fail_le_two_mul_err {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (μ : PMF α) (f : α → β → Bool) (ans : Bool) :
    (μ.toOuterMeasure {x | decide (Fintype.card β < 2 * #{p : β | f x p = true}) ≠ ans}).toReal ≤
      2 * ∑ x : α, (μ x).toReal *
        (if ans = true then 1 - (#{p : β | f x p = true} : ℝ) / Fintype.card β
         else (#{p : β | f x p = true} : ℝ) / Fintype.card β) := by
  classical
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  rw [toOuterMeasure_apply_toReal, mul_sum]
  refine sum_le_sum fun x _ => ?_
  set k : ℕ := #{p : β | f x p = true}
  have hk_le : (k : ℝ) / Fintype.card β ≤ 1 :=
    (div_le_one hβ_pos).mpr (by exact_mod_cast (card_filter_le univ _).trans_eq card_univ)
  simp only [Set.mem_ofPred_eq]
  cases ans with
  | true =>
    simp only [↓reduceIte]
    by_cases hne : decide (Fintype.card β < 2 * k) ≠ true
    · rw [ite_eq_left hne]
      have hnotlt : ¬ Fintype.card β < 2 * k := by
        simpa only [decide_eq_false_iff_not] using Bool.eq_false_iff.mpr hne
      have hfrac : (k : ℝ) / Fintype.card β ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hβ_pos two_pos]
        cast_linarith [not_lt.mp hnotlt]
      nlinarith [ENNReal.toReal_nonneg (a := μ x)]
    · rw [ite_eq_right hne]
      exact mul_nonneg zero_le_two
        (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hk_le))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hne : decide (Fintype.card β < 2 * k) ≠ false
    · rw [ite_eq_left hne]
      have hlt' : Fintype.card β < 2 * k := by
        simpa only [decide_eq_true_eq] using Bool.eq_true_of_not_eq_false hne
      have hfrac : 1 / 2 ≤ (k : ℝ) / Fintype.card β := by
        rw [div_le_div_iff₀ two_pos hβ_pos]
        cast_linarith [hlt']
      nlinarith [ENNReal.toReal_nonneg (a := μ x)]
    · rw [ite_eq_right hne]
      positivity

/-- Concrete-parameter seed-majority simulation step (nontrivial only in the high-min-entropy /
somewhere-random regime `k > (n - 1) * log₂ |F|`; tracked in #12425): for any predicate
`V : Output → Bool` and target answer `ans : Bool` whose uniform acceptance fraction on `Output`
errs by at most `δ_V` (`1 - δ_V ≤ #{y | V y = true} / card Output` when `ans = true`, and
`#{y | V y = true} / card Output ≤ δ_V` when `ans = false`), drawing `x ~ μ` whose `i₀`-th block
has min-entropy `≥ k` and taking the strict majority vote `seedMajority P.nodes ext V x` over all
seed pairs `(t, s) : F × Seed` disagrees with `ans` with `μ`-probability at most
`2 * (δ_V + curveMergerError P k + ε_ext)`. -/
theorem toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (V : Output → Bool) (ans : Bool) {δ_V : ℝ}
    (hTrue : ans = true →
      1 - δ_V ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ δ_V) :
    (μ.toOuterMeasure {x | seedMajority P.nodes ext V x ≠ ans}).toReal ≤
      2 * (δ_V + (curveMergerError P k : ℝ) + ε_ext) := by
  classical
  set D : PMF Output := (curveMergerDist P.nodes μ).bind fun y =>
    (PMF.uniformOfFintype Seed).map fun s => ext y s
  have hdist : dist D (PMF.uniformOfFintype Output) ≤ (curveMergerError P k : ℝ) + ε_ext :=
    hExt.dist_le_of_isSource (isSource_curveMerger P hrm hK_pos hK_le hK μ i₀ hk)
  set score : Output → ℝ := fun y => (if V y = true then (1 : ℝ) else 0) - 1 / 2
  have hgap := abs_sum_mul_sub_le D (PMF.uniformOfFintype Output) score (bound := 1 / 2) fun y => by
    dsimp only [score]
    split_ifs <;> norm_num
  have hD_score : ∑ y : Output, (D y).toReal * score y =
      (∑ y : Output, (D y).toReal * if V y = true then (1 : ℝ) else 0) - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, sum_toReal_mul_const]
  have hU_score : ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * score y =
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, sum_toReal_mul_const]
    congr 1
    have hterm : ∀ y : Output, ((PMF.uniformOfFintype Output) y).toReal *
        (if V y = true then (1 : ℝ) else 0) =
        if V y = true then (Fintype.card Output : ℝ)⁻¹ else 0 := fun y => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      split_ifs <;> ring
    rw [sum_congr rfl fun y _ => hterm y, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hD_score, hU_score, sub_sub_sub_cancel_right,
    curveMergerExtractor_expect_bool P.nodes ext μ V,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at hgap
  have hgap_le := hgap.trans hdist
  have hmarkov := seedMajority_fail_le_two_mul_err μ
    (fun x (p : F × Seed) => V (ext (lagrangeCurveMerger P.nodes x p.1) p.2)) ans
  refine hmarkov.trans ?_
  cases ans with
  | true =>
    have h1 := (abs_le.mp hgap_le).1
    have ht := hTrue rfl
    simp only [↓reduceIte, sum_toReal_mul_one_sub]
    linarith
  | false =>
    have h2 := (abs_le.mp hgap_le).2
    have hf := hFalse rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith

/-- Concrete-parameter seed-majority averaging witness (only satisfiable in the high-min-entropy /
somewhere-random regime `k > (n - 1) * log₂ |F|` when `0 ≤ ε_ext`, since `1 ≤ curveMergerError P k`
for `1 ≤ n` and `k ≤ (n - 1) * log₂ |F|`; tracked in #12425): for a fixed predicate
`V : Output → Bool` and target `ans : Bool` with `2 / 3` vs `1 / 3` uniform acceptance gap, if
`curveMergerError P k + ε_ext < 1 / 6`, then the `μ`-failure probability of
`seedMajority P.nodes ext V` is strictly `< 1`, so there exists a sample `x ∈ μ.support`
(depending on `V` and `ans`) with `seedMajority P.nodes ext V x = ans`. -/
theorem exists_seedMajority_eq_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (hErr : (curveMergerError P k : ℝ) + ε_ext < 1 / 6)
    (V : Output → Bool) (ans : Bool)
    (hTrue : ans = true →
      (2 / 3 : ℝ) ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ 1 / 3) :
    ∃ x ∈ μ.support, seedMajority P.nodes ext V x = ans := by
  set E : Set (Fin Λ → Fin n → F) := {x | seedMajority P.nodes ext V x = ans}
  have hfail : (μ.toOuterMeasure Eᶜ).toReal ≤
      2 * ((1 / 3 : ℝ) + (curveMergerError P k : ℝ) + ε_ext) :=
    toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor P hrm hK_pos hK_le hK ext hExt
      μ i₀ hk V ans (fun h => by linarith [hTrue h]) hFalse
  have hsum := toOuterMeasure_toReal_add_compl μ E
  have hpos : 0 < (μ.toOuterMeasure E).toReal := by linarith
  obtain ⟨x, hxE, hx_supp⟩ := (toOuterMeasure_toReal_pos_iff μ E).mp hpos
  exact ⟨x, hx_supp, hxE⟩

end Cslib.Combinatorics.FiniteField
