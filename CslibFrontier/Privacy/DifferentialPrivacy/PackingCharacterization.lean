/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Mathlib.Analysis.Convex.Hull
import CslibFrontier.MachineLearning.PACLearning.EpsilonApproximation
import CslibFrontier.Privacy.DifferentialPrivacy.Packing
import CslibFrontier.Privacy.DifferentialPrivacy.Reconstruction
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination

/-!
# Packing lower bounds for non-redundant queries and packing characterization of pure DP

This module formalizes [Vadhan2016, §5.2, Theorems 5.14 and 5.15]:

1. **Packing lower bound for non-redundant counting queries** ([Vadhan2016, §5.2, Theorem 5.14,
   printed p. 43 / PDF p. 44]): given a nonempty finite universe `X` and a family of counting
   queries `q : Q → X → Bool` that distinguishes every pair `w ≠ w'` in `X`, any `(ε, δ)`-DP
   mechanism `M : (ι → X) → PMF (Q → ℝ)` answering every query within additive error `α` with
   probability at least `p` satisfies the exact Hamming-packing bound
   `DifferentiallyPrivate.card_mul_le_of_distinguishing` for `m = ⌊2 α |ι|⌋₊ + 1` whenever
   `α < 1 / 2`.
   - For pure privacy (`δ = 0`, `DifferentiallyPrivate.nonRedundant_pure_error_lower_bound`), this
     yields `α ≥ min (1 / 2) ((log (p |X|) - ε) / (2 ε |ι|))`.
   - For approximate privacy (`0 < δ.toReal`,
     `DifferentiallyPrivate.nonRedundant_approx_error_lower_bound`), using the exact geometric
     group-privacy sum `∑_{i < m} exp (i ε) = (exp (m ε) - 1) / (exp ε - 1)` gives
     `α ≥ min (1 / 2) (min ((log (p |X| / 2) - ε) / (2 ε |ι|))
       (log (p (1 - exp (-ε)) / (2 δ.toReal)) / (2 ε |ι|)))`.
     *(Source erratum note: [Vadhan2016, Theorem 5.13, p. 42] omits the factor `m` on `δ` in its
     statement while deriving `p e^{-mε} - mδ` in its proof, and [Vadhan2016, Theorem 5.14, p. 43]
     inherits the missing factor to claim `Ω(log (1 / δ) / (ε n))` unconditionally. That
     `ε`-free `log (1 / δ)` term fails when `ε ≪ δ`: independently subsampling each row with
     probability `δ` is `(0, δ)`-DP—hence `(ε, δ)`-DP for all `ε > 0`—yet achieves vanishing error
     as `n → ∞` even with `ε = 1 / n`. The corrected factor `1 - exp (-ε)` recovers
     `Ω(log (1 / δ))` whenever `δ ≪ ε`.)*

2. **Packing characterization of pure-DP sample complexity** ([Vadhan2016, §5.2, Theorem 5.15,
   printed pp. 44–45 / PDF pp. 45–46]): for any nonempty universe `X` and finite query family
   `q : Q → X → Bool`, let `queryPolytope q = convexHull ℝ (Set.range (vertexVec q))` be the query
   answer polytope `K ⊆ Q → ℝ`, equipped with the `ℓ∞` sup-metric (`Pi.pseudoMetricSpace`),
   and let `Cslib.Metric.packingNumber (queryPolytope q) β` be its `ℓ∞` `β`-packing number
   `P_β(K)` (the supremum cardinality in `ℕ∞` of a finite subset of `K` with pairwise `ℓ∞`
   distances strictly greater than `β`).
   - **Part 1 (Lower bound, `packingCharacterization_lower_bound`):** for every `β > 0`, there is an
     explicit `α > 0` (independent of `X`, `Q`, `ι`, `q`, `M`, `ε`) such that any `(ε, 0)`-DP
     mechanism (`0 < ε ≤ 1`) answering `q` within `ℓ∞` error `α` with probability at least `4 / 5`
     requires `|ι| ≥ log (P_β(K)) / (β ε)`. The proof combines a direct reconstruction-based VC
     lower bound (`DifferentiallyPrivate.shattered_card_le_of_accurate`, built on
     `DifferentiallyPrivate.mul_card_sub_mul_le_of_subsetCountsWithin` from `Reconstruction.lean`,
     giving the Blum–Ligett–Roth `n = Ω(VC(Q) / α)` bound of [Vadhan2016, §5.1.3, p. 39] without
     requiring partial discrepancy), VC `ε`-approximations of polytope points
     (`exists_dataset_approx_mem_queryPolytope`), and the `m`-row padding-and-packing step
     (`DifferentiallyPrivate.card_mul_le_of_packing_approx`).
   - **Part 2 (Upper bound, `packingCharacterization_upper_bound`):** for every `α > 0` and
     `γ > 0`, there is `β > 0` such that whenever `|ι| ≥ log (P_β(K)) / (β ε)` (for any `ε > 0`),
     the explicit net-based exponential mechanism (`netExponentialMechanism`) over an internal
     `β`-net of `K` (obtained via `Cslib.Metric.internalCoveringNumber_le_packingNumber` and
     `Cslib.Metric.exists_internalCover_of_lt_top`) is `(ε, 0)`-DP
     (`differentiallyPrivate_netExponentialMechanism`) and answers all queries in `Q` within `ℓ∞`
     error `α` with probability at least `1 - γ` (`netExponentialMechanism_accuracy`).

## Scope and model notes

* Mechanisms are discrete (`PMF (Q → ℝ)`) and datasets are fixed-size tuples `ι → X`
  (`[Nonempty ι]`) compared by `HammingAdjacent`, matching the rest of `Cslib.Privacy`.
* Natural logarithms (`Real.log`) are used throughout; [Vadhan2016] writes `log` in base 2 in
  Theorem 5.15 (`2^{(log_2 e) β n ε / 2} ≥ M / 2`), and the `4 / 5` success-probability threshold
  yields `Real.log (P_β(K)) / (β ε) ≤ |ι|` directly for all `β > 0` (not only sufficiently small
  `β`), including constant queries and `P_β(K) = 1`.
* Part 1 fixes the high-probability threshold at `4 / 5` (exceeding `e / (1 + e) < 0.732` at
  `ε = 1` for the reconstruction-based VC bound); Part 2 holds for every `γ > 0` and every `ε > 0`.
* `netExponentialMechanism` models only the output law (`PMF`), not computational sampling cost.

## Main definitions

* `Cslib.Privacy.vertexVec`: the `{0, 1}` answer vector `(q j w)_{j ∈ Q}` of a single universe item.
* `Cslib.Privacy.countingQueryVec`: the empirical counting-query answer vector on a dataset `ι → X`.
* `Cslib.Privacy.queryPolytope`: the convex hull `K = convexHull ℝ {a_w : w ∈ X}`.
* `Cslib.Privacy.linfQueryUtility`: negative `ℓ∞` error score `-dist a (countingQueryVec q x)`.
* `Cslib.Privacy.netExponentialMechanism`: exponential mechanism over a finite candidate net `S`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.card_mul_le_of_distinguishing`,
  `Cslib.Privacy.DifferentiallyPrivate.nonRedundant_pure_error_lower_bound`,
  `Cslib.Privacy.DifferentiallyPrivate.nonRedundant_approx_error_lower_bound`:
  packing lower bounds for non-redundant counting queries ([Vadhan2016, §5.2, Theorem 5.14]).
* `Cslib.Privacy.packingNumber_queryPolytope_lt_top`,
  `Cslib.Privacy.packingNumber_queryPolytope_le_one`:
  finiteness and trivial-scale bound for `Cslib.Metric.packingNumber (queryPolytope q) β`.
* `Cslib.Privacy.DifferentiallyPrivate.shattered_card_le_of_accurate`:
  VC-dimension sample-complexity lower bound via reconstruction ([Vadhan2016, §5.1.3, p. 39]).
* `Cslib.Privacy.exists_dataset_approx_mem_queryPolytope`:
  finite-dataset approximation of any point in `queryPolytope q` via VC `ε`-approximations.
* `Cslib.Privacy.DifferentiallyPrivate.card_mul_le_of_packing_approx`:
  padded-approximation packing step ([Vadhan2016, §5.2, Theorem 5.15(1) proof, p. 45]).
* `Cslib.Privacy.packingCharacterization_lower_bound`:
  packing sample-complexity lower bound ([Vadhan2016, §5.2, Theorem 5.15(1)]).
* `Cslib.Privacy.differentiallyPrivate_netExponentialMechanism`,
  `Cslib.Privacy.netExponentialMechanism_accuracy`,
  `Cslib.Privacy.packingCharacterization_upper_bound`:
  net-based exponential mechanism and packing sample-complexity upper bound
  ([Vadhan2016, §5.2, Theorem 5.15(2)]).

## References

* [Vadhan2016]
-/

open scoped ENNReal BigOperators

public section

namespace Cslib.Privacy

universe u v w

/-! ### Counting query vectors, the query polytope, and dataset padding -/

section QueryPolytope

variable {X : Type u} {Q : Type v} {ι : Type w}

/-- The `{0, 1}` answer vector `a_w = (q j w)_{j ∈ Q}` achieved on a single universe element
`w : X` [Vadhan2016, §5.2, p. 43]. -/
@[expose] def vertexVec (q : Q → X → Bool) (w : X) : Q → ℝ :=
  fun j => if q j w then 1 else 0

/-- The empirical counting-query answer vector `a_x = (q_j(x))_{j ∈ Q}` on a dataset `x : ι → X`
[Vadhan2016, §5.2, pp. 43–44]. -/
@[expose] noncomputable def countingQueryVec [Fintype ι] (q : Q → X → Bool) (x : ι → X) : Q → ℝ :=
  fun j => ((Finset.univ.filter fun i => q j (x i) = true).card : ℝ) / Fintype.card ι

/-- The query answer polytope `K = convexHull ℝ {a_w : w ∈ X} ⊆ Q → ℝ`
[Vadhan2016, §5.2, pp. 43–44]. -/
@[expose] def queryPolytope (q : Q → X → Bool) : Set (Q → ℝ) :=
  convexHull ℝ (Set.range (vertexVec q))

/-- Every empirical counting-query answer vector lies in the query polytope `K`
[Vadhan2016, §5.2, p. 44]. -/
theorem countingQueryVec_mem_queryPolytope [Fintype ι] [Nonempty ι] (q : Q → X → Bool)
    (x : ι → X) : countingQueryVec q x ∈ queryPolytope q := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  have hcm : Finset.univ.centerMass (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (fun i => vertexVec q (x i)) = countingQueryVec q x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, vertexVec, countingQueryVec]
    rw [← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    simp [Finset.sum_boole]
  rw [← hcm]
  exact (convex_convexHull ℝ _).centerMass_mem (fun _ _ => by positivity)
    (hsum ▸ zero_lt_one) (fun i _ => subset_convexHull ℝ _ ⟨x i, rfl⟩)

/-- Every point in `queryPolytope q` has all coordinates in `[0, 1]`. -/
private theorem mem_queryPolytope_Icc {q : Q → X → Bool} {a : Q → ℝ} (ha : a ∈ queryPolytope q)
    (j : Q) : a j ∈ Set.Icc (0 : ℝ) 1 := by
  have hconv : Convex ℝ {v : Q → ℝ | v j ∈ Set.Icc (0 : ℝ) 1} :=
    fun u hu v hv c d hc hd hcd =>
      ⟨by dsimp; nlinarith [hu.1, hv.1], by dsimp; nlinarith [hu.2, hv.2]⟩
  have hsub : queryPolytope q ⊆ {v : Q → ℝ | v j ∈ Set.Icc (0 : ℝ) 1} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨w, rfl⟩
    change vertexVec q w j ∈ Set.Icc (0 : ℝ) 1
    unfold vertexVec
    cases q j w <;> simp
  exact hsub ha

/-- Every point in `queryPolytope q` lies in the closed unit `ℓ∞` ball around `0`. -/
private theorem queryPolytope_subset_closedBall [Fintype Q] (q : Q → X → Bool) :
    queryPolytope q ⊆ Metric.closedBall (0 : Q → ℝ) 1 := fun a ha => by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro j
  have h := mem_queryPolytope_Icc ha j
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg h.1]
  exact h.2

/-- The `ℓ∞` `β`-packing number of `queryPolytope q` is finite for every `β > 0`. -/
theorem packingNumber_queryPolytope_lt_top [Fintype Q] (q : Q → X → Bool) {β : ℝ} (hβ : 0 < β) :
    Cslib.Metric.packingNumber (queryPolytope q) β < ⊤ :=
  (Cslib.Metric.packingNumber_mono (queryPolytope_subset_closedBall q) β).trans_lt
    (Cslib.Metric.packingNumber_closedBall_lt_top (0 : Q → ℝ) zero_le_one hβ)

/-- For `β ≥ 1`, any two points in `queryPolytope q ⊆ [0, 1]^Q` are at `ℓ∞` distance at most
`1 ≤ β`, so `Cslib.Metric.packingNumber (queryPolytope q) β ≤ 1`. -/
theorem packingNumber_queryPolytope_le_one [Fintype Q] (q : Q → X → Bool) {β : ℝ} (hβ : 1 ≤ β) :
    Cslib.Metric.packingNumber (queryPolytope q) β ≤ 1 := by
  refine Cslib.Metric.packingNumber_le_of_forall_card_le fun S hSK hsep => ?_
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hne
    have hle : dist a b ≤ 1 := (dist_pi_le_iff zero_le_one).mpr fun j => by
      have ha' := mem_queryPolytope_Icc (hSK a ha) j
      have hb' := mem_queryPolytope_Icc (hSK b hb) j
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
    linarith [hsep a ha b hb hne]
  exact_mod_cast hcard

/-- For any nonempty universe `X`, `queryPolytope q` is nonempty, so its packing number is at least
`1`. -/
private theorem one_le_packingNumber_queryPolytope [Nonempty X] [Fintype Q] (q : Q → X → Bool)
    (β : ℝ) : (1 : ℕ∞) ≤ Cslib.Metric.packingNumber (queryPolytope q) β := by
  obtain ⟨w₀⟩ := ‹Nonempty X›
  simpa using Cslib.Metric.card_le_packingNumber (P := {vertexVec q w₀}) (ε := β)
    (fun _ h => Finset.mem_singleton.mp h ▸ subset_convexHull ℝ _ ⟨w₀, rfl⟩) (by simp)

private theorem countingQueryVec_padDataset_sub [Fintype ι] {m : ℕ} (hm : 0 < m)
    (pos : Fin m ↪ ι) (q : Q → X → Bool) (w₀ : X) (y₁ y₂ : Fin m → X) (j : Q) :
    countingQueryVec q (padDataset pos w₀ y₁) j - countingQueryVec q (padDataset pos w₀ y₂) j =
      ((m : ℝ) / Fintype.card ι) * (countingQueryVec q y₁ j - countingQueryVec q y₂ j) := by
  classical
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcard (y : Fin m → X) :
      ((Finset.univ.filter fun i => q j (padDataset pos w₀ y i) = true).card : ℝ) =
        ((Finset.univ.filter fun k : Fin m => q j (y k) = true).card : ℝ) +
          ((Finset.univ \ Finset.univ.map pos).filter fun i => q j w₀ = true).card := by
    have hsplit : (Finset.univ.filter fun i => q j (padDataset pos w₀ y i) = true) =
        (Finset.univ.filter fun k : Fin m => q j (y k) = true).map pos ∪
          ((Finset.univ \ Finset.univ.map pos).filter fun i => q j w₀ = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Finset.mem_sdiff]
      by_cases h : i ∈ Set.range pos
      · obtain ⟨k, rfl⟩ := h
        simp [pos.injective.eq_iff]
      · have hnot : ∀ k : Fin m, ¬ pos k = i := fun k hk => h ⟨k, hk⟩
        simp [padDataset_apply_of_notMem_range _ _ _ h, hnot]
    have hdisj : Disjoint ((Finset.univ.filter fun k : Fin m => q j (y k) = true).map pos)
        ((Finset.univ \ Finset.univ.map pos).filter fun i => q j w₀ = true) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi1
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2
          (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Nat.cast_add]
  simp only [countingQueryVec, Fintype.card_fin, ← sub_div, hcard, add_sub_add_right_eq_sub]
  field_simp [hmR]

private theorem countingQueryVec_padDataset_of_false [Fintype ι] {m : ℕ} (hm : 0 < m)
    (pos : Fin m ↪ ι) (q : Q → X → Bool) (w₀ : X) (y : Fin m → X) {j : Q} (hj : q j w₀ = false) :
    countingQueryVec q (padDataset pos w₀ y) j =
      ((m : ℝ) / Fintype.card ι) * countingQueryVec q y j := by
  have hpad0 : padDataset pos w₀ (fun _ => w₀) = fun _ => w₀ :=
    funext fun i => by
      by_cases h : i ∈ Set.range pos
      · obtain ⟨k, rfl⟩ := h
        simp
      · exact padDataset_apply_of_notMem_range pos w₀ _ h
  have hsub := countingQueryVec_padDataset_sub hm pos q w₀ y (fun _ => w₀) j
  rw [hpad0] at hsub
  simpa [countingQueryVec, hj] using hsub

end QueryPolytope

/-! ### Theorem 5.14: Packing lower bound for non-redundant counting queries -/

section NonRedundant

variable {X : Type u} {Q : Type v} {ι : Type w}

namespace DifferentiallyPrivate

/-- **Packing lower bound for non-redundant counting queries, finite-sample form**
([Vadhan2016, §5.2, Theorem 5.14, printed p. 43 / PDF p. 44]): if `q : Q → X → Bool` distinguishes
all pairs of elements in `X` and `M` is `(ε, δ)`-DP under `HammingAdjacent` with `ℓ∞` error at
most `α < 1 / 2` with probability at least `p` on every dataset, then for `m = ⌊2 α |ι|⌋₊ + 1`,
`|X| · p ≤ exp (m ε) + |X| · ∑_{i < m} exp (i ε) · δ`. -/
theorem card_mul_le_of_distinguishing [Fintype ι] [Nonempty ι] [Fintype X]
    {q : Q → X → Bool} (hq : ∀ ⦃w w' : X⦄, w ≠ w' → ∃ j, q j w ≠ q j w')
    {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {δ p : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    {α : ℝ} (hα : α < 1 / 2)
    (hacc : ∀ x, p ≤ (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    Fintype.card X * p ≤
      ENNReal.ofReal (Real.exp ((⌊2 * α * Fintype.card ι⌋₊ + 1 : ℕ) * ε)) +
        Fintype.card X * ∑ i ∈ Finset.range (⌊2 * α * Fintype.card ι⌋₊ + 1),
          ENNReal.ofReal (Real.exp (i * ε)) * δ := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨w₀⟩⟩
  · simp
  set n := Fintype.card ι
  set m := ⌊2 * α * n⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm_le : m ≤ n := by
    have hlt : ⌊2 * α * n⌋₊ < n := by
      rcases lt_or_ge α 0 with hα0 | hα0
      · rw [Nat.floor_eq_zero.mpr (by nlinarith)]
        exact Fintype.card_pos
      · exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    omega
  have hm_gt : 2 * α < (m : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos]
    rcases lt_or_ge α 0 with hα0 | hα0
    · have : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      nlinarith
    · exact_mod_cast Nat.lt_floor_add_one (2 * α * n)
  obtain ⟨pos⟩ : Nonempty (Fin m ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [n] using hm_le)
  let x (w : X) : ι → X := padDataset pos w₀ (fun _ => w)
  have hdisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint
      (fun w => {a : Q → ℝ | ∀ j, |a j - countingQueryVec q (x w) j| ≤ α}) := by
    intro w _ w' _ hne
    obtain ⟨j, hj⟩ := hq hne
    refine Set.disjoint_left.mpr fun a ha ha' => ?_
    have hconst (u : X) : countingQueryVec q (fun _ : Fin m => u) j = if q j u then 1 else 0 := by
      cases hqu : q j u <;> simp [countingQueryVec, hqu, (Nat.cast_ne_zero.mpr hm_pos.ne')]
    have hsep : |countingQueryVec q (x w) j - countingQueryVec q (x w') j| = (m : ℝ) / n := by
      rw [countingQueryVec_padDataset_sub hm_pos pos q w₀ _ _ j, hconst w, hconst w']
      cases h1 : q j w <;> cases h2 : q j w'
      · exact absurd (h1.trans h2.symm) hj
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, mul_one, abs_neg]
        exact abs_of_nonneg (by positivity)
      · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, mul_one]
        exact abs_of_nonneg (by positivity)
      · exact absurd (h1.trans h2.symm) hj
    have htri := abs_sub_le (countingQueryVec q (x w) j) (a j) (countingQueryVec q (x w') j)
    rw [abs_sub_comm (countingQueryVec q (x w) j) (a j)] at htri
    linarith [ha j, ha' j]
  simpa only [Finset.card_univ] using
    hM.card_mul_le_of_hammingDist_le (Finset.univ : Finset X) (fun _ => w₀) x (m := m)
      (fun w _ => by simpa only [Fintype.card_fin] using
        hammingDist_padDataset_le pos w₀ (fun _ => w)) hdisj (fun w _ => hacc _)

/-- **Packing lower bound for non-redundant counting queries, pure DP**
([Vadhan2016, §5.2, Theorem 5.14, printed p. 43 / PDF p. 44]): for pure `(ε, 0)`-DP with `ε > 0`,
any mechanism answering a distinguishing query family `q : Q → X → Bool` on a nonempty finite
universe `X` within error `α ≥ 0` with probability at least `p > 0` satisfies
`min (1 / 2) ((log (p |X|) - ε) / (2 ε |ι|)) ≤ α`. -/
theorem nonRedundant_pure_error_lower_bound [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    {q : Q → X → Bool} (hq : ∀ ⦃w w' : X⦄, w ≠ w' → ∃ j, q j w ≠ q j w')
    {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    {α p : ℝ} (hα0 : 0 ≤ α) (hp : 0 < p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    min (1 / 2) ((Real.log (p * Fintype.card X) - ε) / (2 * ε * Fintype.card ι)) ≤ α := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases le_or_gt (1 / 2 : ℝ) α with hhalf | hhalf
  · exact min_le_of_left_le hhalf
  refine min_le_of_right_le ?_
  have hpack := hM.card_mul_le_of_distinguishing hq hhalf hacc
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at hpack
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs : (Fintype.card X : ℝ≥0∞) * ENNReal.ofReal p =
      ENNReal.ofReal (p * Fintype.card X) := by
    rw [mul_comm, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_natCast]
  rw [hlhs, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hpack
  have hlog : Real.log (p * Fintype.card X) ≤
      ((⌊2 * α * Fintype.card ι⌋₊ + 1 : ℕ) : ℝ) * ε := by real_log [hpack]
  have hfl : ((⌊2 * α * Fintype.card ι⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * α * Fintype.card ι + 1 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * α * Fintype.card ι)
    cast_linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Packing lower bound for non-redundant counting queries, approximate DP**
([Vadhan2016, §5.2, Theorem 5.14, printed p. 43 / PDF p. 44], with the corrected `1 - exp (-ε)`
group-privacy factor): for `(ε, δ)`-DP with `ε > 0` and `0 < δ.toReal`, any mechanism answering a
distinguishing query family `q : Q → X → Bool` on a nonempty finite universe `X` within error
`α ≥ 0` with probability at least `p > 0` satisfies
`min (1 / 2) (min ((log (p |X| / 2) - ε) / (2 ε |ι|))
  (log (p (1 - exp (-ε)) / (2 δ.toReal)) / (2 ε |ι|))) ≤ α`. -/
theorem nonRedundant_approx_error_lower_bound [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    {q : Q → X → Bool} (hq : ∀ ⦃w w' : X⦄, w ≠ w' → ∃ j, q j w ≠ q j w')
    {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 < ε) (hδ : 0 < δ.toReal)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    {α p : ℝ} (hα0 : 0 ≤ α) (hp : 0 < p)
    (hacc : ∀ x, ENNReal.ofReal p ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) :
    min (1 / 2) (min ((Real.log (p * Fintype.card X / 2) - ε) / (2 * ε * Fintype.card ι))
      (Real.log (p * (1 - Real.exp (-ε)) / (2 * δ.toReal)) / (2 * ε * Fintype.card ι))) ≤ α := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases le_or_gt (1 / 2 : ℝ) α with hhalf | hhalf
  · exact min_le_of_left_le hhalf
  refine min_le_of_right_le ?_
  set m := ⌊2 * α * Fintype.card ι⌋₊ + 1
  have hδ_top : δ ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hδ).2.ne
  have hpack := hM.card_mul_le_of_distinguishing hq hhalf hacc
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hsub_pos : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  have hgeom : ∑ i ∈ Finset.range m, Real.exp (i * ε) ≤
      Real.exp (((m : ℝ) - 1) * ε) / (1 - Real.exp (-ε)) := by
    have hsum : (∑ i ∈ Finset.range m, Real.exp ε ^ i) * (Real.exp ε - 1) =
        Real.exp ε ^ m - 1 := geom_sum_mul _ _
    simp_rw [← Real.exp_natCast_mul] at hsum
    have hle1 : ∑ i ∈ Finset.range m, Real.exp (i * ε) ≤ Real.exp (m * ε) / (Real.exp ε - 1) := by
      rw [le_div_iff₀ hexp_sub]
      linarith
    refine hle1.trans_eq ?_
    rw [div_eq_div_iff hexp_sub.ne' hsub_pos.ne', mul_sub, mul_one, mul_sub, mul_one,
      ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  have hle : (Fintype.card X : ℝ) * p ≤ Real.exp (m * ε) +
      (Fintype.card X : ℝ) * (Real.exp (((m : ℝ) - 1) * ε) / (1 - Real.exp (-ε))) * δ.toReal := by
    ennreal_to_real at hpack
    rw [← Finset.sum_mul] at hpack
    have hpack' : (Fintype.card X : ℝ) * p ≤ Real.exp (m * ε) +
        (Fintype.card X : ℝ) * (∑ i ∈ Finset.range m, Real.exp (i * ε)) * δ.toReal := by
      simpa only [m, Nat.cast_add, Nat.cast_one, mul_assoc] using hpack
    exact hpack'.trans (by gcongr)
  have hfl : ((m : ℕ) : ℝ) ≤ 2 * α * Fintype.card ι + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * α * Fintype.card ι)]
  rcases le_or_gt ((Fintype.card X : ℝ) * p / 2) (Real.exp (m * ε)) with h1 | h1
  · refine min_le_of_left_le ?_
    have hlog : Real.log (p * Fintype.card X / 2) ≤ m * ε := by real_log [h1]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · refine min_le_of_right_le ?_
    have h2 : p * (1 - Real.exp (-ε)) / (2 * δ.toReal) ≤ Real.exp (((m : ℝ) - 1) * ε) := by
      have hcancel : p / 2 ≤ Real.exp (((m : ℝ) - 1) * ε) / (1 - Real.exp (-ε)) * δ.toReal :=
        le_of_mul_le_mul_left (by linarith) hX_pos
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hcancel hsub_pos.le
      rw [mul_right_comm, div_mul_cancel₀ _ hsub_pos.ne'] at hmul
      linarith
    have hlog : Real.log (p * (1 - Real.exp (-ε)) / (2 * δ.toReal)) ≤ ((m : ℝ) - 1) * ε := by
      real_log [h2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end DifferentiallyPrivate

end NonRedundant

/-! ### Theorem 5.15 Part 1: Packing sample-complexity lower bound -/

section LowerBound

open Cslib.MachineLearning.PACLearning

variable {X : Type u} {Q : Type v} {ι : Type w}

/-- **VC-dimension sample-complexity lower bound for pure DP** (cf. [Vadhan2016, §5.1.3, p. 39],
Blum–Ligett–Roth): if an `(ε, 0)`-DP mechanism (`ε ≤ 1`) answers a counting query family `q` on
`|ι|` rows within `ℓ∞` error `α < 1 / 64` with probability at least `4 / 5`, then every nonempty
finite set `W ⊆ X` shattered by `Set.range q` satisfies `|W| - 1 ≤ 64 α |ι|`. -/
theorem DifferentiallyPrivate.shattered_card_le_of_accurate [Fintype ι] [Nonempty ι]
    {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} (hε1 : ε ≤ 1)
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    {α : ℝ} (hα : α < 1 / 64)
    (hacc : ∀ x, (4 / 5 : ℝ≥0∞) ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α})
    {W : Finset X} (hW : SetShatters (Set.range q) ↑W) (hWne : W.Nonempty) :
    (W.card : ℝ) - 1 ≤ 64 * α * Fintype.card ι := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hWne)) with hW1 | hW2
  · obtain ⟨w₀, -⟩ := hWne
    obtain ⟨_, ⟨j₀, rfl⟩, _⟩ := hW ∅ (Set.empty_subset _)
    have hα0 : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      have hempty : {a : Q → ℝ | ∀ j, |a j - countingQueryVec q (fun _ : ι => w₀) j| ≤ α} = ∅ :=
        Set.eq_empty_of_forall_notMem fun a ha => (abs_nonneg _).not_gt ((ha j₀).trans_lt hneg)
      have h0 := hacc (fun _ : ι => w₀)
      rw [hempty, MeasureTheory.measure_empty] at h0
      norm_num at h0
    rw [← hW1, Nat.cast_one, sub_self]
    positivity
  set n := Fintype.card ι
  set s := min (W.card - 1) n
  have hs_pos : 0 < s := lt_min (by omega) Fintype.card_pos
  obtain ⟨e⟩ : Nonempty (Option (Fin s) ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (by omega : s + 1 ≤ W.card))
  obtain ⟨pos⟩ : Nonempty (Fin s ↪ ι) := Function.Embedding.nonempty_of_card_le (by simp [s, n])
  let w₀ : X := (e none).val
  let w : Fin s → X := fun k => (e (some k)).val
  have hw_inj : Function.Injective w := fun _ _ h =>
    Option.some_injective _ (e.injective (Subtype.ext h))
  let enc (b : Fin s → Bool) : ι → X := padDataset pos w₀ (fun k => if b k then w k else w₀)
  have henc_adj : ∀ ⦃b b' : Fin s → Bool⦄, HammingAdjacent b b' →
      HammingAdjacent (enc b) (enc b') := fun b b' hbb' =>
    hammingAdjacent_padDataset pos w₀ fun k₁ hk₁ k₂ hk₂ =>
      hbb' (fun h => hk₁ (by simp [h])) (fun h => hk₂ (by simp [h]))
  have hexQ (S : Finset (Fin s)) :
      ∃ j : Q, (∀ k, q j (w k) = decide (k ∈ S)) ∧ q j w₀ = false := by
    obtain ⟨g, ⟨j, rfl⟩, hj⟩ := hW ((S.image w : Finset X) : Set X) fun _ hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (e (some k)).property
    refine ⟨j, fun k => ?_, by_contra fun htrue => ?_⟩
    · have hm : w k ∈ q j ⁻¹' {true} ∩ (W : Set X) ↔
          w k ∈ ((S.image w : Finset X) : Set X) := by rw [hj]
      have hwk : w k ∈ W := (e (some k)).property
      have hiff : q j (w k) = true ↔ k ∈ S := by
        simpa [Set.mem_inter_iff, hwk, hw_inj.eq_iff] using hm
      cases hq : q j (w k) <;> simp_all
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp
        (hj ▸ ⟨Bool.eq_true_of_not_eq_false htrue, (e none).property⟩ :
          w₀ ∈ ((S.image w : Finset X) : Set X)))
      exact Option.some_ne_none k (e.injective (Subtype.ext hk))
  choose qS hqS_w hqS_0 using hexQ
  have hcount (b : Fin s → Bool) (S : Finset (Fin s)) :
      countingQueryVec q (enc b) (qS S) = (subsetCount b S : ℝ) / n := by
    rw [countingQueryVec_padDataset_of_false hs_pos pos q w₀ _ (hqS_0 S)]
    have hset : (Finset.univ.filter fun k : Fin s => q (qS S) (if b k then w k else w₀) = true) =
        S.filter fun k => b k = true := by
      ext k
      cases hbk : b k <;> simp [hbk, hqS_0, hqS_w]
    simp only [countingQueryVec, Fintype.card_fin, hset, subsetCount_apply, n]
    field_simp [(Nat.cast_ne_zero.mpr hs_pos.ne')]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hrec := (hM.comp enc henc_adj).mul_card_sub_mul_le_of_subsetCountsWithin
    ENNReal.zero_ne_top (fun a S => (n : ℝ) * a (qS S)) (E := α * n) (q := 4 / 5) (by norm_num)
    fun b => by
      have h45 : ENNReal.ofReal (4 / 5 : ℝ) = (4 / 5 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      rw [h45]
      refine (hacc (enc b)).trans ((M (enc b)).toOuterMeasure.mono fun a ha =>
        subsetCountsWithin_iff.mpr fun S => ?_)
      have hdiff : (n : ℝ) * a (qS S) - (subsetCount b S : ℝ) =
          (n : ℝ) * (a (qS S) - countingQueryVec q (enc b) (qS S)) := by
        rw [hcount b S]
        field_simp [hn_pos.ne']
      rw [hdiff, abs_mul, abs_of_pos hn_pos, mul_comm α (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (ha (qS S)) hn_pos.le
  simp only [Fintype.card_fin, ENNReal.toReal_zero, add_zero] at hrec
  have hexp3 : Real.exp ε ≤ 3 :=
    (Real.exp_le_exp.mpr hε1).trans (by linarith [Real.exp_one_lt_d9])
  have hs_bound : (s : ℝ) ≤ 64 * α * n := by nlinarith [Real.exp_pos ε]
  have hlt : W.card - 1 < n := by
    by_contra hge
    have : s = n := min_eq_right (Nat.le_of_not_lt hge)
    rw [this] at hs_bound
    nlinarith
  rw [show s = W.card - 1 from min_eq_left hlt.le, Nat.cast_sub (by omega : 1 ≤ W.card),
    Nat.cast_one] at hs_bound
  exact hs_bound

/-- Every point `a ∈ queryPolytope q` can be approximated within `ℓ∞` error `< γ` by an `m`-row
dataset whenever `γ > 0`, `m ≥ (16 / γ²) (2 d log (10 / γ) + log 8)`, and every finite set
shattered by `Set.range q` has cardinality at most `d`
[Vadhan2016, §5.2, Theorem 5.15(1) proof, p. 44]. -/
theorem exists_dataset_approx_mem_queryPolytope {q : Q → X → Bool} {d m : ℕ}
    (hVC : ∀ W : Finset X, SetShatters (Set.range q) ↑W → W.card ≤ d)
    {γ : ℝ} (hγ : 0 < γ)
    (hm : 16 / γ ^ 2 * (2 * d * Real.log (10 / γ) + Real.log 8) ≤ m)
    {a : Q → ℝ} (ha : a ∈ queryPolytope q) :
    ∃ y : Fin m → X, ∀ j : Q, |countingQueryVec q y j - a j| < γ := by
  classical
  rcases lt_or_ge 1 γ with hγ1 | hγ1
  · have hne : (Set.range (vertexVec q)).Nonempty := by
      by_contra h
      rw [queryPolytope, Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at ha
      exact ha
    obtain ⟨_, ⟨w₀, rfl⟩⟩ := hne
    refine ⟨fun _ => w₀, fun j => ?_⟩
    have haI := mem_queryPolytope_Icc ha j
    have hy0 : 0 ≤ countingQueryVec q (fun _ : Fin m => w₀) j := by
      unfold countingQueryVec
      positivity
    have hy1 : countingQueryVec q (fun _ : Fin m => w₀) j ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [countingQueryVec]
      · unfold countingQueryVec
        rw [Fintype.card_fin]
        refine (div_le_one (Nat.cast_pos.mpr hm0)).mpr ?_
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have habs : |countingQueryVec q (fun _ : Fin m => w₀) j - a j| ≤ 1 :=
      abs_le.mpr ⟨by linarith [haI.2], by linarith [haI.1]⟩
    exact habs.trans_lt hγ1
  have haV : ∃ V : Finset (Q → ℝ), (V : Set (Q → ℝ)) ⊆ Set.range (vertexVec q) ∧
      a ∈ convexHull ℝ (V : Set (Q → ℝ)) := by
    rw [queryPolytope, convexHull_eq_union_convexHull_finite_subsets] at ha
    simpa only [Set.mem_iUnion, exists_prop] using ha
  obtain ⟨V, hV, haV⟩ := haV
  rw [Finset.convexHull_eq] at haV
  obtain ⟨w, hw0, hw1, hcm⟩ := haV
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hD0_sum : ∑ v : V, ENNReal.ofReal (w v.val) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hw0 v.val v.property), Finset.sum_coe_sort V w,
      hw1, ENNReal.ofReal_one]
  let D₀ : PMF V := PMF.ofFintype (fun v => ENNReal.ofReal (w v.val)) hD0_sum
  choose pick hpick_eq using fun v : V => hV v.property
  have hpick_inj : Function.Injective pick := fun v₁ v₂ h =>
    Subtype.ext ((hpick_eq v₁).symm.trans ((congrArg (vertexVec q) h).trans (hpick_eq v₂)))
  let qV : Q → V → Bool := fun j v => q j (pick v)
  have hVC_V : ∀ W' : Finset V, SetShatters (Set.range qV) ↑W' → W'.card ≤ d := fun W' hW' => by
    rw [← Finset.card_image_of_injective W' hpick_inj]
    refine hVC (W'.image pick) fun U hU => ?_
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hW' (pick ⁻¹' U ∩ ↑W') Set.inter_subset_right
    refine ⟨q j, ⟨j, rfl⟩, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · obtain ⟨hxq, hximg⟩ := hx
      obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hximg)
      have hv : v ∈ qV j ⁻¹' {true} ∩ (W' : Set V) := ⟨hxq, hvW⟩
      exact (hj ▸ hv).1
    · obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU hx))
      have hv : v ∈ pick ⁻¹' U ∩ (W' : Set V) := ⟨hx, hvW⟩
      exact ⟨(hj.symm ▸ hv).1, Finset.mem_coe.mpr (Finset.mem_image_of_mem pick hvW)⟩
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have hm' : uniformConvergenceSampleSize d γ (1 / 2) ≤ m := by
    simpa only [uniformConvergenceSampleSize, show (4 : ℝ) / (1 / 2) = 8 by norm_num] using hm
  obtain ⟨z, hz⟩ := exists_isEpsApprox_of_uniformConvergenceSampleSize_le D₀.toMeasure hVC_V
    hγ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hm'
  refine ⟨fun k => pick (z k), fun j => ?_⟩
  have hmeas : (D₀.toMeasure {v : V | qV j v = true}).toReal = a j := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply D₀ trivial,
      Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    have hterm (v : V) :
        (D₀ v).toReal * (if v ∈ {v : V | qV j v = true} then (1 : ℝ) else 0) =
          w v.val * v.val j := by
      have hD0v : (D₀ v).toReal = w v.val := ENNReal.toReal_ofReal (hw0 v.val v.property)
      have hv : (if qV j v = true then (1 : ℝ) else 0) = v.val j := by
        simpa [vertexVec, qV] using congrFun (hpick_eq v) j
      simpa [hD0v] using congrArg (w v.val * ·) hv
    calc ∑ v : V, (D₀ v).toReal * (if v ∈ {v : V | qV j v = true} then (1 : ℝ) else 0)
        = ∑ v : V, w v.val * v.val j := Finset.sum_congr rfl fun v _ => hterm v
      _ = ∑ v ∈ V, w v * v j := Finset.sum_coe_sort V (fun v => w v * v j)
      _ = (∑ v ∈ V, w v • v) j := by simp [Finset.sum_apply]
      _ = a j := congrFun hcm j
  simpa only [countingQueryVec, qV, Fintype.card_fin, hmeas] using hz (qV j) ⟨j, rfl⟩

/-- **Padded-approximation packing step** ([Vadhan2016, §5.2, Theorem 5.15(1) proof, p. 45]):
given a finite strictly `β`-separated set `S ⊆ Q → ℝ` where every `a ∈ S` is approximated within
`ℓ∞` error `< β / 3` by an `m`-row dataset (`0 < m ≤ |ι|`), any `(ε, 0)`-DP mechanism answering `q`
on `|ι|` rows within `ℓ∞` error `α` (where `2 α ≤ (m / |ι|) * (β / 3)`) with probability at least
`p` satisfies `|S| · p ≤ exp (m ε)`. -/
theorem DifferentiallyPrivate.card_mul_le_of_packing_approx [Fintype ι] [Nonempty ι] [Fintype Q]
    {q : Q → X → Bool} {M : (ι → X) → PMF (Q → ℝ)} {ε : ℝ} {p : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    {β α : ℝ} {S : Finset (Q → ℝ)}
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → β < dist a b)
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ Fintype.card ι)
    (happrox : ∀ a ∈ S, ∃ y : Fin m → X, ∀ j : Q, |countingQueryVec q y j - a j| < β / 3)
    (hα : 2 * α ≤ ((m : ℝ) / Fintype.card ι) * (β / 3))
    (hacc : ∀ x, p ≤ (M x).toOuterMeasure {v | ∀ j, |v j - countingQueryVec q x j| ≤ α}) :
    S.card * p ≤ ENNReal.ofReal (Real.exp (m * ε)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  choose y hy using fun (a : S) => happrox a.val a.property
  let w₀ : X := y ⟨a₀, ha₀⟩ ⟨0, hm⟩
  obtain ⟨pos⟩ : Nonempty (Fin m ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hmn)
  let x (a : S) : ι → X := padDataset pos w₀ (y a)
  have hdisj : ((Finset.univ : Finset S) : Set S).PairwiseDisjoint
      (fun a => {v : Q → ℝ | ∀ j, |v j - countingQueryVec q (x a) j| ≤ α}) := by
    intro a _ b _ hab
    have hdist : β < dist a.val b.val :=
      hsep a.val a.property b.val b.property (fun h => hab (Subtype.ext h))
    have hexj : ∃ j : Q, β < |a.val j - b.val j| := by
      by_contra hle
      push Not at hle
      obtain ⟨j₀, hj₀⟩ : ∃ j : Q, a.val j ≠ b.val j := by
        by_contra heq
        push Not at heq
        exact hab (Subtype.ext (funext heq))
      have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hle j₀)
      exact hdist.not_ge ((dist_pi_le_iff hβ0).mpr fun j => by simpa [Real.dist_eq] using hle j)
    obtain ⟨j, hj⟩ := hexj
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have hy_sep : β / 3 < |countingQueryVec q (y a) j - countingQueryVec q (y b) j| := by
      have h1 := abs_lt.mp (hy a j)
      have h2 := abs_lt.mp (hy b j)
      rcases lt_or_ge (a.val j - b.val j) 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hj
        rw [abs_sub_comm]
        exact (by linarith : β / 3 < _).trans_le (le_abs_self _)
      · rw [abs_of_nonneg hpos] at hj
        exact (by linarith : β / 3 < _).trans_le (le_abs_self _)
    have hx_sep : 2 * α < |countingQueryVec q (x a) j - countingQueryVec q (x b) j| := by
      rw [countingQueryVec_padDataset_sub hm pos q w₀ (y a) (y b) j, abs_mul,
        abs_of_nonneg (by positivity)]
      have hmn_pos : (0 : ℝ) < (m : ℝ) / Fintype.card ι :=
        div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr Fintype.card_pos)
      exact hα.trans_lt (mul_lt_mul_of_pos_left hy_sep hmn_pos)
    have htri := abs_sub_le (countingQueryVec q (x a) j) (v j) (countingQueryVec q (x b) j)
    rw [abs_sub_comm (countingQueryVec q (x a) j) (v j)] at htri
    linarith [hv₁ j, hv₂ j]
  simpa only [Finset.card_univ, Fintype.card_coe] using
    hM.card_mul_le_of_hammingDist_le_of_pure (Finset.univ : Finset S) (fun _ => w₀) x (m := m)
      (fun a _ => by simpa only [Fintype.card_fin] using
        hammingDist_padDataset_le pos w₀ (y a)) hdisj (fun a _ => hacc (x a))

/-- If a pure `(ε, 0)`-DP mechanism (`ε ≤ 1`) answers a query family containing a nonconstant query
within `α` with probability at least `4 / 5`, then `1 ≤ 2 α |ι|`. -/
private theorem one_le_two_mul_alpha_mul_card [Fintype ι] [Nonempty ι] {q : Q → X → Bool}
    {M : (ι → X) → PMF (Q → ℝ)} {ε α : ℝ} (hε1 : ε ≤ 1)
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    (hacc : ∀ x, (4 / 5 : ℝ≥0∞) ≤
      (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α})
    {j₀ : Q} {w₀ w₁ : X} (hne : q j₀ w₀ ≠ q j₀ w₁) :
    1 ≤ 2 * α * Fintype.card ι := by
  classical
  by_contra! hlt
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x₀ : ι → X := fun _ => w₀
  let x₁ : ι → X := Function.update x₀ i₀ w₁
  have hdisj : Disjoint {a : Q → ℝ | ∀ j, |a j - countingQueryVec q x₁ j| ≤ α}
      {a : Q → ℝ | ∀ j, |a j - countingQueryVec q x₀ j| ≤ α} :=
    Set.disjoint_left.mpr fun a ha₁ ha₀ => by
      have hsep : |countingQueryVec q x₁ j₀ - countingQueryVec q x₀ j₀| = 1 / Fintype.card ι := by
        simp only [countingQueryVec, ← Finset.sum_boole, ← sub_div, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [x₁, hi]) (by simp), abs_div]
        cases h1 : q j₀ w₁ <;> cases h0 : q j₀ w₀ <;> simp_all [x₁, x₀]
      linarith [abs_sub_comm (a j₀) (countingQueryVec q x₁ j₀) ▸ ha₁ j₀, ha₀ j₀,
        abs_sub_le (countingQueryVec q x₁ j₀) (a j₀) (countingQueryVec q x₀ j₀),
        (lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hlt]
  have hsum : (M x₀).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x₁ j| ≤ α} +
      (4 / 5 : ℝ≥0∞) ≤ 1 :=
    (add_le_add ((M x₀).toOuterMeasure.mono hdisj.subset_compl_right) (hacc x₀)).trans_eq
      ((add_comm (G := ℝ≥0∞) _ _).trans
        (Probability.PMF.toOuterMeasure_add_compl_ennreal (M x₀) _))
  have hdp := (hacc x₁).trans (hM (hammingAdjacent_update x₀ i₀ w₁).symm
    {a | ∀ j, |a j - countingQueryVec q x₁ j| ≤ α})
  rw [add_zero] at hdp
  ennreal_to_real at hsum hdp
  nlinarith [Real.exp_pos ε,
    (Real.exp_le_exp.mpr hε1).trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)]

/-- **Packing characterization of pure-DP sample complexity, lower bound**
([Vadhan2016, §5.2, Theorem 5.15(1), printed pp. 44–45 / PDF pp. 45–46]): for every `β > 0`, there
is `α > 0` such that for every nonempty universe `X`, finite query family `q : Q → X → Bool`,
nonempty dataset index `ι`, and `ε ∈ (0, 1]`, any `(ε, 0)`-DP mechanism answering every query in
`q` within error `α` with probability at least `4 / 5` requires
`Real.log (Cslib.Metric.packingNumber (queryPolytope q) β).toNat / (β * ε) ≤ Fintype.card ι`. -/
theorem packingCharacterization_lower_bound {β : ℝ} (hβ : 0 < β) :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X : Type u} {Q : Type v} {ι : Type w}
        [Nonempty X] [Fintype Q] [Fintype ι] [Nonempty ι]
        (q : Q → X → Bool) (M : (ι → X) → PMF (Q → ℝ)) {ε : ℝ},
        0 < ε → ε ≤ 1 →
        DifferentiallyPrivate HammingAdjacent M ε 0 →
        (∀ x, (4 / 5 : ℝ≥0∞) ≤
          (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α}) →
        Real.log (Cslib.Metric.packingNumber (queryPolytope q) β).toNat / (β * ε) ≤
          Fintype.card ι := by
  rcases le_or_gt (1 : ℝ) β with hβ1 | hβ1
  · refine ⟨1, zero_lt_one, fun {X Q ι} _ _ _ _ q _ {ε} _ _ _ _ => ?_⟩
    simp [le_antisymm (packingNumber_queryPolytope_le_one q hβ1)
      (one_le_packingNumber_queryPolytope q β)]
  set L := Real.log (30 / β)
  have hexp3_eq : Real.exp 3 = Real.exp 1 ^ 3 := by simp [← Real.exp_natCast_mul]
  have hL3 : 3 < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr <|
    (hexp3_eq ▸ (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le
      (by norm_num)).trans_eq (by norm_num : (3 : ℝ) ^ 3 = 27)).trans
      ((lt_div_iff₀ hβ).mpr (by nlinarith))
  have hlog8 : Real.log 8 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <|
    hexp3_eq ▸ (by norm_num : (8 : ℝ) = 2 ^ 3).trans_lt
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num : 3 ≠ 0))
  set α := β ^ 3 / (160000 * L)
  have hα_lt_64 : α < 1 / 64 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [sq_nonneg β])
  have hαβ2 : 2 * α ≤ β ^ 2 / 12 := by
    rw [mul_div_assoc']
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [sq_nonneg β])
  refine ⟨α, by positivity, fun {X Q ι} _ _ _ _ q M {ε} hε hε1 hM hacc => ?_⟩
  set n := Fintype.card ι
  set Mcard := (Cslib.Metric.packingNumber (queryPolytope q) β).toNat
  have hlt := packingNumber_queryPolytope_lt_top q hβ
  rcases eq_or_lt_of_le (show 1 ≤ Mcard by
      simpa using ENat.toNat_le_toNat (one_le_packingNumber_queryPolytope q β) hlt.ne) with
    hM1 | hM2
  · simp [← hM1]
  obtain ⟨S, hScard_enat, hSK, hSsep⟩ := Cslib.Metric.exists_packing_of_lt_top hlt
  have hScard : S.card = Mcard := by rw [← ENat.toNat_natCast S.card, hScard_enat]
  have ⟨j₀, w₁, w₂, hne⟩ : ∃ j₀ : Q, ∃ w₁ w₂ : X, q j₀ w₁ ≠ q j₀ w₂ := by
    by_contra! hconst
    have hsub : (Set.range (vertexVec q)).Subsingleton := by
      rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
      exact funext fun j => by simp [vertexVec, hconst j w₁ w₂]
    have : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      ((hsub.convex (𝕜 := ℝ)).convexHull_eq ▸ hsub) (hSK a ha) (hSK b hb)
    omega
  have hα_n : 1 ≤ 2 * α * n := one_le_two_mul_alpha_mul_card hε1 hM hacc hne
  set d := ⌊128 * α * n⌋₊
  have hVC : ∀ W : Finset X, SetShatters (Set.range q) ↑W → W.card ≤ d := fun W hW =>
    W.eq_empty_or_nonempty.elim (fun h => h ▸ Nat.zero_le _) fun hWne =>
      Nat.le_floor (by nlinarith [hM.shattered_card_le_of_accurate hε1 hα_lt_64 hacc hW hWne])
  set m := ⌊β * n / 2⌋₊
  have hm_ge : β * n / 4 ≤ m := by
    linarith [Nat.sub_one_lt_floor (β * n / 2), (by nlinarith : (4 : ℝ) ≤ β * n)]
  have hm_pos : 0 < m := by exact_mod_cast (by nlinarith : (0 : ℝ) < m)
  have hm_le_n : m ≤ n := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans (by nlinarith : β * n / 2 ≤ n)
  have hm_uc : 16 / (β / 3) ^ 2 * (2 * (d : ℝ) * Real.log (10 / (β / 3)) + Real.log 8) ≤ m := by
    have hd : (d : ℝ) ≤ 128 * α * n := Nat.floor_le (by positivity)
    have hsimp : 144 / β ^ 2 * (262 * α * n * L) = (37728 / 160000) * (β * n) := by
      dsimp only [α]
      field_simp [hβ.ne', (by linarith : L ≠ 0)]
      ring
    rw [show 10 / (β / 3) = 30 / β by ring, show 16 / (β / 3) ^ 2 = 144 / β ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 2 * (d : ℝ) * L + Real.log 8 ≤
      262 * α * n * L) (by positivity : (0 : ℝ) ≤ 144 / β ^ 2)]
  have hα_m : 2 * α ≤ (m : ℝ) / Fintype.card ι * (β / 3) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    nlinarith
  have hpack := hM.card_mul_le_of_packing_approx (α := α) hSsep hm_pos hm_le_n
    (fun a ha => exists_dataset_approx_mem_queryPolytope hVC (by positivity) hm_uc (hSK a ha))
    hα_m hacc
  rw [hScard] at hpack
  ennreal_to_real at hpack
  have hM_le : (Mcard : ℝ) ≤ Real.exp (β * n * ε) := by
    have hsq := pow_le_pow_left₀ (by positivity) (hpack.trans (Real.exp_le_exp.mpr
      (by nlinarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ β * n / 2)] :
        (m : ℝ) * ε ≤ β * n * ε / 2))) 2
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hsq
    cast_nlinarith
  have hMpos : (0 : ℝ) < Mcard := Nat.cast_pos.mpr (by omega)
  exact (div_le_iff₀ (by positivity)).mpr (by real_log [hM_le])

end LowerBound

/-! ### Theorem 5.15 Part 2: Net-based exponential mechanism and sample-complexity upper bound -/

section UpperBound

variable {X : Type u} {Q : Type v} {ι : Type w}

/-- Negative `ℓ∞` distance `-dist a (countingQueryVec q x)` between a candidate answer vector `a`
and the empirical counting-query answers on dataset `x`
[Vadhan2016, §5.2, Theorem 5.15(2), p. 45]. -/
@[expose] noncomputable def linfQueryUtility [Fintype ι] [Fintype Q] (q : Q → X → Bool)
    (x : ι → X) (a : Q → ℝ) : ℝ :=
  -dist a (countingQueryVec q x)

/-- `linfQueryUtility q` has pointwise sensitivity at most `1 / |ι|` under `HammingAdjacent`. -/
theorem pointwiseSensitivity_linfQueryUtility [Fintype ι] [Nonempty ι] [Fintype Q]
    (q : Q → X → Bool) :
    PointwiseSensitivity HammingAdjacent (linfQueryUtility (ι := ι) q) (1 / Fintype.card ι) := by
  intro x y hxy a
  rw [linfQueryUtility, linfQueryUtility, neg_sub_neg, abs_sub_comm, dist_comm a, dist_comm a]
  refine (abs_dist_sub_le (countingQueryVec q x) (countingQueryVec q y) a).trans ?_
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have heq : (fun z : ι → X => countingQueryVec q z j) =
      (fun z : ι → X => (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if q j (z i) then (1 : ℝ) else 0) := by
    ext z
    simp [countingQueryVec, Finset.sum_boole, inv_mul_eq_div]
  have havg : Sensitivity HammingAdjacent (fun z : ι → X => countingQueryVec q z j)
      (1 / Fintype.card ι) := by
    rw [heq]
    exact sensitivity_average_unit (f := fun w => if q j w then (1 : ℝ) else 0)
      (fun w => by cases q j w <;> norm_num) (fun w => by cases q j w <;> norm_num)
  simpa only [Real.dist_eq] using havg hxy

/-- The net-based exponential mechanism of [Vadhan2016, §5.2, Theorem 5.15(2), p. 45]: given a
nonempty finite candidate set `S ⊆ Q → ℝ`, it outputs `a ∈ S` with probability proportional to
`exp (-ε |ι| dist a (countingQueryVec q x) / 2)`. -/
@[expose] noncomputable def netExponentialMechanism [Fintype ι] [Fintype Q]
    (q : Q → X → Bool) (S : Finset (Q → ℝ)) (hS : S.Nonempty) (ε : ℝ)
    (x : ι → X) : PMF (Q → ℝ) :=
  haveI : Nonempty S := hS.coe_sort
  (exponentialMechanism (fun y (a : S) => linfQueryUtility q y a.val)
    (1 / Fintype.card ι) ε x).map Subtype.val

/-- The net-based exponential mechanism is `(ε, 0)`-differentially private for all `ε ≥ 0`
[Vadhan2016, §5.2, Theorem 5.15(2), p. 45]. -/
theorem differentiallyPrivate_netExponentialMechanism [Fintype ι] [Nonempty ι] [Fintype Q]
    (q : Q → X → Bool) (S : Finset (Q → ℝ)) (hS : S.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (netExponentialMechanism (ι := ι) q S hS ε) ε 0 := by
  have _ : Nonempty S := hS.coe_sort
  have hΔ : (0 : ℝ) < 1 / Fintype.card ι := by
    have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  exact (differentiallyPrivate_exponentialMechanism
    (u := fun y (a : S) => linfQueryUtility q y a.val) hΔ hε
    (fun x y hxy a => pointwiseSensitivity_linfQueryUtility (ι := ι) q hxy a.val)).map
    Subtype.val

/-- Utility guarantee of `netExponentialMechanism` over a `β`-net `S` of `queryPolytope q`
[Vadhan2016, §5.2, Theorem 5.15(2), p. 45]: for every `x : ι → X`, `ε > 0`, and `γ > 0`, the `ℓ∞`
error exceeds `β + 2 (log |S| + log (1 / γ)) / (ε |ι|)` with probability at most `γ`. -/
theorem netExponentialMechanism_accuracy [Fintype ι] [Nonempty ι] [Fintype Q]
    (q : Q → X → Bool) (S : Finset (Q → ℝ)) (hS : S.Nonempty)
    {β : ℝ} (hnet : ∀ a ∈ queryPolytope q, ∃ b ∈ S, dist a b ≤ β)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (x : ι → X) :
    (netExponentialMechanism q S hS ε x).toOuterMeasure
        {a | ∃ j : Q, β + 2 * (Real.log S.card + Real.log (1 / γ)) / (ε * Fintype.card ι) <
          |a j - countingQueryVec q x j|} ≤
      ENNReal.ofReal γ := by
  have _ : Nonempty S := hS.coe_sort
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ : (0 : ℝ) < 1 / Fintype.card ι := by positivity
  obtain ⟨b, hbS, hb⟩ := hnet (countingQueryVec q x) (countingQueryVec_mem_queryPolytope q x)
  have hopt : -β ≤ optUtility (fun y (a : S) => linfQueryUtility q y a.val) x := by
    refine le_trans ?_ (le_optUtility (fun y (a : S) => linfQueryUtility q y a.val) x ⟨b, hbS⟩)
    rw [linfQueryUtility, neg_le_neg_iff, dist_comm]
    exact hb
  have hexp := exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
    (u := fun y (a : S) => linfQueryUtility q y a.val) hΔ hε x (Real.log (1 / γ))
  have hγ_eq : Real.exp (-Real.log (1 / γ)) = γ := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  rw [hγ_eq, Fintype.card_coe] at hexp
  rw [netExponentialMechanism, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono fun a ha => ?_).trans hexp
  obtain ⟨j, hj⟩ := ha
  have hu : linfQueryUtility q x a.val ≤ -|a.val j - countingQueryVec q x j| := by
    rw [linfQueryUtility, neg_le_neg_iff, ← Real.dist_eq]
    exact dist_le_pi_dist a.val (countingQueryVec q x) j
  have hcoeff : 2 * (1 / (Fintype.card ι : ℝ)) / ε = 2 / (ε * Fintype.card ι) := by
    field_simp [hn_pos.ne', hε.ne']
  change linfQueryUtility q x a.val ≤ _
  rw [hcoeff]
  linarith [show 2 / (ε * Fintype.card ι) * (Real.log S.card + Real.log (1 / γ)) =
    2 * (Real.log S.card + Real.log (1 / γ)) / (ε * Fintype.card ι) by ring]

/-- **Packing characterization of pure-DP sample complexity, upper bound**
([Vadhan2016, §5.2, Theorem 5.15(2), printed pp. 44–45 / PDF pp. 45–46]): for every `α > 0` and
`γ > 0`, there is `β > 0` such that for every nonempty universe `X`, finite query family
`q : Q → X → Bool`, nonempty dataset index `ι`, and `ε > 0`, whenever
`Real.log (Cslib.Metric.packingNumber (queryPolytope q) β).toNat / (β * ε) ≤ Fintype.card ι`,
there is an `(ε, 0)`-DP mechanism answering every query in `q` within error `α` with probability at
least `1 - γ`. -/
theorem packingCharacterization_upper_bound {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧
      ∀ {X : Type u} {Q : Type v} {ι : Type w} [Nonempty X] [Fintype Q] [Fintype ι] [Nonempty ι]
        (q : Q → X → Bool) {ε : ℝ}, 0 < ε →
        Real.log (Cslib.Metric.packingNumber (queryPolytope q) β).toNat / (β * ε) ≤
          Fintype.card ι →
        ∃ M : (ι → X) → PMF (Q → ℝ),
          DifferentiallyPrivate HammingAdjacent M ε 0 ∧
          ∀ x, ENNReal.ofReal (1 - γ) ≤
            (M x).toOuterMeasure {a | ∀ j, |a j - countingQueryVec q x j| ≤ α} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C := 3 + 2 * max 0 (Real.log (1 / γ)) / Real.log 2
  have hC3 : 3 ≤ C := by linarith [show 0 ≤ 2 * max 0 (Real.log (1 / γ)) / Real.log 2 by positivity]
  set β := α / C
  refine ⟨β, by positivity, fun {X Q ι} _ _ _ _ q {ε} hε hn => ?_⟩
  obtain ⟨w₀⟩ := ‹Nonempty X›
  have hpack_lt := packingNumber_queryPolytope_lt_top q (by positivity : 0 < β)
  have hcov_le := Cslib.Metric.internalCoveringNumber_le_packingNumber (queryPolytope q)
    (by positivity : 0 ≤ β)
  obtain ⟨S, hScard_enat, -, hnet⟩ :=
    Cslib.Metric.exists_internalCover_of_lt_top (hcov_le.trans_lt hpack_lt)
  obtain ⟨b₀, hb₀, -⟩ := hnet (vertexVec q w₀) (subset_convexHull ℝ _ ⟨w₀, rfl⟩)
  have hSne : S.Nonempty := ⟨b₀, hb₀⟩
  have hScard_le : S.card ≤ (Cslib.Metric.packingNumber (queryPolytope q) β).toNat := by
    have := ENat.toNat_le_toNat (hScard_enat.symm ▸ hcov_le) hpack_lt.ne
    simpa only [ENat.toNat_natCast] using this
  refine ⟨netExponentialMechanism q S hSne ε,
    differentiallyPrivate_netExponentialMechanism q S hSne hε.le, fun x => ?_⟩
  have hbad_le : (netExponentialMechanism q S hSne ε x).toOuterMeasure
      {a | ∃ j : Q, α < |a j - countingQueryVec q x j|} ≤ ENNReal.ofReal γ := by
    rcases Nat.eq_or_lt_of_le hSne.card_pos with h1 | h2
    · obtain ⟨b₁, rfl⟩ := Finset.card_eq_one.mp h1.symm
      obtain ⟨b, hb, hbd⟩ := hnet (countingQueryVec q x) (countingQueryVec_mem_queryPolytope q x)
      obtain rfl : b = b₁ := Finset.mem_singleton.mp hb
      have hempty : (Subtype.val ⁻¹' {a : Q → ℝ | ∃ j : Q, α < |a j - countingQueryVec q x j|} :
          Set ({b} : Finset (Q → ℝ))) = ∅ := Set.eq_empty_of_forall_notMem fun ⟨a, ha⟩ ⟨j, hj⟩ => by
        obtain rfl : a = b := Finset.mem_singleton.mp ha
        have hle : |a j - countingQueryVec q x j| ≤ β := by
          rw [abs_sub_comm, ← Real.dist_eq]
          exact (dist_le_pi_dist _ _ j).trans hbd
        linarith [div_le_self hα.le (by linarith : (1 : ℝ) ≤ C)]
      simp [netExponentialMechanism, PMF.toOuterMeasure_map_apply, hempty]
    · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hlogS : Real.log S.card ≤ β * ε * Fintype.card ι :=
        (Real.log_le_log (Nat.cast_pos.mpr hSne.card_pos) (Nat.cast_le.mpr hScard_le)).trans
          (by linarith [(div_le_iff₀ (by positivity)).mp hn])
      have hinv : 1 / (ε * Fintype.card ι) ≤ β / Real.log 2 :=
        (div_le_div_iff₀ (by positivity) hlog2).mpr
          (by linarith [(Real.log_le_log two_pos (by exact_mod_cast h2)).trans hlogS])
      have hterm1 : 2 * Real.log S.card / (ε * Fintype.card ι) ≤ 2 * β :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hterm2 : 2 * Real.log (1 / γ) / (ε * Fintype.card ι) ≤
          2 * max 0 (Real.log (1 / γ)) / Real.log 2 * β := by
        calc 2 * Real.log (1 / γ) / (ε * Fintype.card ι)
            ≤ 2 * max 0 (Real.log (1 / γ)) * (1 / (ε * Fintype.card ι)) := by
              rw [mul_one_div]
              gcongr
              exact le_max_right _ _
          _ ≤ 2 * max 0 (Real.log (1 / γ)) * (β / Real.log 2) := by gcongr
          _ = 2 * max 0 (Real.log (1 / γ)) / Real.log 2 * β := by ring
      have htot : β + 2 * (Real.log S.card + Real.log (1 / γ)) / (ε * Fintype.card ι) ≤ α := by
        have hCβ : β * C = α := div_mul_cancel₀ α (by linarith)
        dsimp only [C] at hCβ
        linarith [show 2 * (Real.log S.card + Real.log (1 / γ)) / (ε * Fintype.card ι) =
          2 * Real.log S.card / (ε * Fintype.card ι) +
            2 * Real.log (1 / γ) / (ε * Fintype.card ι) by ring]
      refine (MeasureTheory.measure_mono fun a ha => ?_).trans
        (netExponentialMechanism_accuracy q S hSne hnet hε hγ x)
      obtain ⟨j, hj⟩ := ha
      exact ⟨j, htot.trans_lt hj⟩
  have hcompl : {a : Q → ℝ | ∃ j : Q, α < |a j - countingQueryVec q x j|}ᶜ =
      {a : Q → ℝ | ∀ j : Q, |a j - countingQueryVec q x j| ≤ α} := by
    ext a
    simp [not_lt]
  have htot := Probability.PMF.toOuterMeasure_add_compl_ennreal
    (netExponentialMechanism q S hSne ε x) {a | ∃ j : Q, α < |a j - countingQueryVec q x j|}
  rw [hcompl] at htot
  rcases le_or_gt 1 γ with hγ1 | hγ1
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le
  · rw [ENNReal.ofReal_sub _ hγ.le, ENNReal.ofReal_one]
    exact tsub_le_iff_left.mpr (htot ▸ add_le_add hbad_le le_rfl)

end UpperBound

end Cslib.Privacy
