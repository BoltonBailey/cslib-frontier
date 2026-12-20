/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.L2Uniformity
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Radhakrishnan–Ta-Shma lower bounds for dispersers and seeded extractors

Non-asymptotic lower bounds for dispersers and seeded weak/strong randomness extractors
corresponding to Radhakrishnan and Ta-Shma [RadhakrishnanTaShma2000] (*SIAM J. Discrete Math.*
13(1), 2–24, 2000):

1. **Disperser predicate, seed bounds, and entropy-loss bound (`IsDisperser`,
   `isExtractor_isDisperser`, `disperser_choose_bound`, `disperser_seed_lower_bound_t`,
   `disperser_seed_lower_bound`, `disperser_seed_lower_bound_high_error`,
   `disperser_entropy_loss_lower_bound`):**
   `IsDisperser` uses non-strict `(1 - ε) * M ≤ |Γ(A)|` over `Input → Seed → Output` (`D = |Seed|`,
   `M = |Output|`) to match `Cslib.Probability.IsExtractor`'s non-strict `dist ≤ ε` (whereas
   [RadhakrishnanTaShma2000, Def. 1.2, p. 3] uses strict `>` and [Prop. 1.4, p. 4] sets
   `K = 2 ^ k`). Setting `t = ⌊ε * M⌋₊ + 1` gives `N * C(M - D, t) ≤ (K - 1) * C(M, t)`
   ([eq. (2.2), p. 6]). For [Theorem 1.5(a), p. 4; App. A, pp. 15–16],
   `disperser_seed_lower_bound` gives `D ≥ log (N / K) / (32 * ε)` on the full `1 / M ≤ ε < 1 / 2`
   branch under `2 * D ≤ M` (`disperser_seed_lower_bound_t` keeps the stronger guard
   `2 * (⌊ε * M⌋₊ + 1) ≤ M`, forcing `ε < ⌊M / 2⌋ / M`), and
   `disperser_seed_lower_bound_high_error` gives `D > log (N / K) / log (2 / (1 - ε))` for all
   `0 ≤ ε < 1` under `D ≤ (1 - ε) * M / 2` (covering the entire `1 / 2 ≤ ε < 1` branch, where
   `log (2 / (1 - ε)) ≤ 2 * log (1 / (1 - ε))`). For [Theorem 1.5(b), p. 4; §2.1, p. 6],
   `disperser_entropy_loss_lower_bound` reverses the bipartite graph on the Markov low-degree
   sub-output set `H` (`|H| ≥ M / 2`) to give `D * K / M ≥ log (1 / ε) / 64` under `2 * K ≤ N`
   and `4 * D ≤ M` (`0 < ε` is derived).
2. **Extractor seed lower bound (`extractor_seed_lower_bound`):**
   Formalizes [Theorem 1.9(a), p. 5] over the full open range **`0 < ε < 1 / 2`**: for
   `ε ≤ 1 / 16` via a Rademacher / KL change-of-measure proof, and for `1 / 16 < ε < 1 / 2`
   via `disperser_choose_bound` (showing any `(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`,
   `2 * K ≤ N`, `2 * D ≤ M`, and `ε < 1 / 2` satisfies `D ≥ log (N / K) / (864 * ε²)`; `ε = 1 / 2`
   itself fails under non-strict `IsExtractor`, witnessed by `ext x () = true` with
   `D = 1`, `M = 2`).
3. **Extractor entropy-loss lower bound (`extractor_entropy_loss_lower_bound`,
   `extractor_entropy_loss_log_lower_bound`):**
   Formalizes [Theorem 1.9(b), p. 5] for all **`1 ≤ K`** (`0 ≤ k` in the base-2 logarithmic form)
   under `4 * K ≤ N` (respectively `8 * 2 ^ k ≤ N`), `2 * D ≤ M`, and `ε ≤ 1 / 2`, giving
   `M ≤ 262144 * K * D * ε²` (and `log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19`). For `24 ≤ K`,
   the proof combines Bernoulli symmetrization, Khintchine–Kahane, and the exponential Chernoff
   under-half-mean bound `(2 / e)^K`; for `1 ≤ K < 24`, single-element swaps yield
   `1 / 2 ≤ (2 * K - 1) * ε`.
4. **Strong-extractor corollaries (`strongExtractor_seed_lower_bound`,
   `strongExtractor_entropy_loss_lower_bound`, `strongExtractor_entropy_loss_log_lower_bound`):**
   Immediate corollaries derived from the weak-extractor theorems via the revealed-seed map
   `s ↦ (s, ext x s)` (`[RadhakrishnanTaShma2000]` treats only weak extractors), replacing
   `2 * D ≤ M` by `2 ≤ M` and cancelling `D`.
5. **Seed-length and threshold sharpness (inline boundary examples):**
   `ext x s = s` (`M = D`) is a `(0, 0)`-extractor, showing `D < M` is necessary for weak bounds,
   and `ext x () = true` (`D = 1`, `M = 2`, where `2 * D ≤ M` holds while `D ≤ (1 - ε) * M / 2`
   and `4 * D ≤ M` fail) shows non-strict `ε = 1 / 2` escapes the `2 * D ≤ M` seed bounds.

## Main definitions

* `Cslib.Probability.IsDisperser`: `(K, ε)`-dispersers.

## Main results

* `Cslib.Probability.isExtractor_isDisperser`: every `(k, ε)`-extractor with `k ≤ log₂ K` is a
  `(K, ε)`-disperser.
* `Cslib.Probability.disperser_choose_bound`, `Cslib.Probability.disperser_seed_lower_bound_t`,
  `Cslib.Probability.disperser_seed_lower_bound`,
  `Cslib.Probability.disperser_seed_lower_bound_high_error`: binomial and logarithmic disperser
  seed lower bounds covering both the `1 / M ≤ ε < 1 / 2` and `0 ≤ ε < 1` (`ε ≥ 1 / 2`) regimes
  of Theorem 1.5(a).
* `Cslib.Probability.disperser_entropy_loss_lower_bound`: disperser entropy-loss lower bound
  `D * K / M ≥ log (1 / ε) / 64` (Theorem 1.5(b)).
* `Cslib.Probability.extractor_seed_lower_bound`,
  `Cslib.Probability.strongExtractor_seed_lower_bound`: seed lower bounds for weak extractors
  (`ε < 1 / 2`) and their strong-extractor corollaries.
* `Cslib.Probability.extractor_entropy_loss_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_lower_bound`,
  `Cslib.Probability.extractor_entropy_loss_log_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_log_lower_bound`: polynomial and base-2
  logarithmic entropy-loss lower bounds for all `1 ≤ K` (`0 ≤ k`) and their strong-extractor
  corollaries.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*, SIAM J. Discrete Math. 13(1), 2–24, 2000][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability

open Cslib.BitString Cslib.Probability.PMF Cslib.Probability.RTBounds Finset
open scoped BigOperators

section InternalHelpers

variable {Input Seed Output : Type*}

private def extDeg [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℕ :=
  (Finset.univ.filter fun s : Seed => ext x s = y).card

private noncomputable def extProb [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  (extDeg ext x y : ℝ) / Fintype.card Seed

private noncomputable def extBias [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  extProb ext x y - (Fintype.card Output : ℝ)⁻¹

private noncomputable def radTest [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (r : Output → Bool) : ℝ :=
  ∑ y : Output, extBias ext x y * signVal (r y)

private noncomputable def subsetDev [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) : ℝ :=
  ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) *
    bitVal ℝ (f x)

private lemma extProb_eq_map_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) :
    (((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal = extProb ext x y := by
  classical
  rw [toReal_uniformOfFintype_map_apply, Finset.dens_eq_card_div_card, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, extProb, extDeg]

private lemma sum_extDeg [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extDeg ext x y = Fintype.card Seed := by
  simpa only [extDeg, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := ext x) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm

private lemma sum_extProb [Fintype Seed] [Nonempty Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extProb ext x y = 1 := by
  have hD : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, sum_extDeg, div_self hD]

private lemma sum_extProb_image [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y ∈ Finset.univ.image (ext x), extProb ext x y = 1 := by
  have hD : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ y ∈ Finset.univ.image (ext x), extDeg ext x y = Fintype.card Seed := by
    simpa only [extDeg, Finset.card_univ] using
      (Finset.card_eq_sum_card_image (ext x) Finset.univ).symm
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hD]

private lemma extDist_apply_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (A : Finset Input) (hA : A.Nonempty) (y : Output) :
    (((PMF.uniformOfFinset A hA).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, extProb ext x y := by
  rw [bind_apply_toReal_tsum, tsum_uniformOfFinset_toReal_mul, Finset.expect_eq_sum_div_card,
    div_eq_inv_mul]
  simp_rw [extProb_eq_map_toReal]

private lemma subsetDev_eq_sum_filter [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (f : Input → Bool) :
    subsetDev ext y f = ∑ x ∈ Finset.univ.filter (fun x : Input => f x = true),
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) := by
  simp only [subsetDev, bitVal, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
    add_zero]

private lemma sqrt_extDeg_le_two_mul_centered [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (y : Output) (z : Input → Bool) :
    (1 / 2 : ℝ) * Real.sqrt (∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) ≤
      Real.sqrt (∑ x : Input,
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          bitVal ℝ (z x)) := by
  have : Nonempty Output := ⟨y⟩
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hc_le : (Fintype.card Seed : ℝ) / Fintype.card Output ≤ 1 / 2 := by
    rw [div_le_iff₀ hMpos]
    cast_linarith
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  cases z x
  · simp
  · simp only [bitVal_true, mul_one]
    rcases Nat.eq_zero_or_pos (extDeg ext x y) with h0 | hpos
    · simp only [h0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      positivity
    · cast_nlinarith

private lemma min_ge_sqrt_div_sqrt_two {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.sqrt u / Real.sqrt 2 ≤ min u (Real.sqrt u) := by
  refine le_min ?_ (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by norm_num)))
  rw [div_le_iff₀ (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

private lemma two_mul_card_le_card_prod (Seed Output : Type*) [Fintype Seed] [Fintype Output]
    (hM : 2 ≤ Fintype.card Output) :
    2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
  rw [Fintype.card_prod]
  nlinarith

private lemma extractor_uniformFinset_dist_le [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    {A : Finset Input} (hA : K ≤ A.card)
    (hAne : A.Nonempty := Finset.card_pos.mp (by omega)) :
    dist ((PMF.uniformOfFinset A hAne).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ ε :=
  hext _ <| by
    rw [minEntropy_uniformOfFinset]
    exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
      (by exact_mod_cast hA))

private lemma extractor_uniformFintype_dist_le [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) :
    dist ((PMF.uniformOfFintype Input).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ ε :=
  extractor_uniformFinset_dist_le hext hK hk
    (by simpa only [Finset.card_univ] using hKN) Finset.univ_nonempty

private lemma card_powersetCard_filter_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (k : ℕ) :
    ((Finset.univ.powersetCard k).filter (Disjoint s)).card =
      Nat.choose (Fintype.card α - s.card) k := by
  rw [show (Finset.univ.powersetCard k).filter (Disjoint s) = sᶜ.powersetCard k by
      ext T
      simp [Finset.subset_compl_iff_disjoint_left, and_comm],
    Finset.card_powersetCard, Finset.card_compl]

end InternalHelpers

section Dispersers

variable {Input Seed Output : Type*}

/-- A **`(K, ε)`-disperser** over `Input → Seed → Output` (graph-style non-strict version of
[RadhakrishnanTaShma2000, Def. 1.2, p. 3]): every set `A` of at least `K` inputs has image of size
at least `(1 - ε) * |Output|` under all seeds. -/
@[expose] def IsDisperser [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (disp : Input → Seed → Output) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset Input, K ≤ A.card →
    (1 - ε) * Fintype.card Output ≤ (A.biUnion fun x => Finset.univ.image (disp x)).card

private lemma extractor_eps_nonneg [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) : 0 ≤ ε := by
  have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
  exact dist_nonneg.trans (extractor_uniformFintype_dist_le hext hK hk hKN)

/-- Every `(k, ε)`-extractor with `k ≤ log₂ K` (`1 ≤ K`) is a `(K, ε)`-disperser. -/
theorem isExtractor_isDisperser [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [DecidableEq Output] {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) :
    IsDisperser ext K ε := by
  classical
  intro A hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let outDist := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  let S : Finset Output := A.biUnion fun x => Finset.univ.image (ext x)
  have hzero (y : Output) (hy : y ∉ S) : (outDist y).toReal = 0 := by
    rw [extDist_apply_toReal, Finset.sum_eq_zero fun x hx => ?_, mul_zero]
    simp [extProb, extDeg, Finset.filter_eq_empty_iff.mpr fun s _ hs =>
      hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩⟩)]
  have hsum_out : ∑ y ∈ S, (outDist y).toReal = 1 :=
    (Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hzero y hy).trans (sum_toReal _)
  have hlb := (le_abs_self _).trans ((abs_sum_sub_le_dist_finset outDist
    (PMF.uniformOfFintype Output) S).trans (extractor_uniformFinset_dist_le hext hK hk hA hAne))
  simp only [Finset.sum_sub_distrib, hsum_out, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul] at hlb
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  rw [← div_eq_mul_inv] at hlb
  exact (le_div_iff₀ hMpos).mp (by linarith)

open Classical in
private theorem disperser_avoid_card_lt [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (T : Finset Output)
    (hT : T.card = ⌊ε * Fintype.card Output⌋₊ + 1) :
    (Finset.univ.filter fun x : Input =>
      Disjoint (Finset.univ.image (disp x)) T).card < K := by
  by_contra! hge
  set A := Finset.univ.filter fun x : Input => Disjoint (Finset.univ.image (disp x)) T
  have hdisj : Disjoint (A.biUnion fun x => Finset.univ.image (disp x)) T :=
    (Finset.disjoint_biUnion_left _ _ _).mpr fun x hx => (Finset.mem_filter.mp hx).2
  have hcard_le : (A.biUnion fun x => Finset.univ.image (disp x)).card + T.card ≤
      Fintype.card Output :=
    (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_univ _)
  have hlt_t : ε * Fintype.card Output < T.card := by
    rw [hT]
    push_cast
    exact Nat.lt_floor_add_one _
  cast_linarith [hdisp A hge]

/-- **Exact binomial disperser bound** [RadhakrishnanTaShma2000, §2.1, eq. (2.2), p. 6]:
any `(K, ε)`-disperser satisfies `N * C(M - D, t) ≤ (K - 1) * C(M, t)` where
`t = ⌊ε * M⌋₊ + 1`. -/
theorem disperser_choose_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) :
    Fintype.card Input *
        Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) ≤
      (K - 1) * Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) := by
  classical
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  set P := (Finset.univ : Finset Output).powersetCard t
  calc Fintype.card Input * Nat.choose (Fintype.card Output - Fintype.card Seed) t
      = ∑ _x : Input, Nat.choose (Fintype.card Output - Fintype.card Seed) t := by simp
    _ ≤ ∑ x : Input, (P.filter (Disjoint (Finset.univ.image (disp x)))).card := by
        gcongr with x _
        rw [card_powersetCard_filter_disjoint]
        exact Nat.choose_le_choose t
          (Nat.sub_le_sub_left (Finset.card_image_le.trans (by simp)) _)
    _ = ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
          Disjoint (Finset.univ.image (disp x)) T).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _T ∈ P, (K - 1) := Finset.sum_le_sum fun T hT => by
        have := disperser_avoid_card_lt hdisp T (Finset.mem_powersetCard.mp hT).2
        omega
    _ = (K - 1) * Nat.choose (Fintype.card Output) t := by simp [P, mul_comm]

private lemma disperser_ratio_lt [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε)
    (htD : ⌊ε * Fintype.card Output⌋₊ + 1 ≤ Fintype.card Output - Fintype.card Seed) :
    2 ≤ K ∧ (Fintype.card Input : ℝ) / K <
      (Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) : ℝ) /
        (Nat.choose (Fintype.card Output - Fintype.card Seed)
          (⌊ε * Fintype.card Output⌋₊ + 1) : ℝ) := by
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  have hch := disperser_choose_bound hdisp
  have hden_pos : 1 ≤ Nat.choose (Fintype.card Output - Fintype.card Seed) t := Nat.choose_pos htD
  have hMch_pos : 1 ≤ Nat.choose (Fintype.card Output) t := Nat.choose_pos (by omega)
  have hK_ge2 : 2 ≤ K := by
    by_contra hlt
    have : K - 1 = 0 := by omega
    nlinarith [Fintype.card_pos (α := Input)]
  refine ⟨hK_ge2, ?_⟩
  rw [div_lt_div_iff₀ (by cast_linarith) (by exact_mod_cast hden_pos)]
  have hch_strict : Fintype.card Input * Nat.choose (Fintype.card Output - Fintype.card Seed) t <
      Nat.choose (Fintype.card Output) t * K := by
    have : (K - 1) + 1 = K := by omega
    nlinarith
  exact_mod_cast hch_strict

/-- Non-asymptotic logarithmic seed lower bound for dispersers (`t`-form) for the
`ε < ⌊M / 2⌋ / M` guard of [RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16].
Note that `htM : 2 * (⌊ε * M⌋₊ + 1) ≤ M` requires `ε < ⌊M / 2⌋ / M` (strictly stronger than
`ε < 1 / 2` for odd `M`; `disperser_seed_lower_bound` covers the full `1 / M ≤ ε < 1 / 2`
branch). -/
theorem disperser_seed_lower_bound_t [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (htM : 2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output) :
    Real.log ((Fintype.card Input : ℝ) / K) <
      16 * (Fintype.card Seed : ℝ) * (⌊ε * Fintype.card Output⌋₊ + 1 : ℕ) /
        Fintype.card Output := by
  obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (by omega)
  have hpos : (0 : ℝ) < (Fintype.card Input : ℝ) / K :=
    div_pos (by cast_linarith [Fintype.card_pos (α := Input)]) (by cast_linarith)
  exact (Real.log_lt_iff_lt_exp hpos).mpr (hratio_lt.trans_le (choose_div_choose_le_exp hDM htM))

/-- Explicit non-asymptotic disperser seed lower bound `D ≥ log (N / K) / (32 * ε)` for the full
`1 / M ≤ ε < 1 / 2` branch of [RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16],
assuming `1 ≤ ε * M`, `2 * D ≤ M`, and `ε < 1 / 2` (for the complementary `1 / 2 ≤ ε < 1` regime
under `D ≤ (1 - ε) * M / 2`, see `disperser_seed_lower_bound_high_error`). -/
theorem disperser_seed_lower_bound [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hεM : 1 ≤ ε * Fintype.card Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) ≤ Fintype.card Seed := by
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set t := ⌊ε * M⌋₊ + 1
  have hMpos_nat : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by
    have : (1 : ℝ) ≤ 0 := by simpa [h0] using hεM
    linarith
  have hMpos : (0 : ℝ) < M := by cast_linarith
  have hε0 : 0 < ε := by nlinarith
  have hfl : (⌊ε * M⌋₊ : ℝ) ≤ ε * M := Nat.floor_le (by positivity)
  have ht0_lt : 2 * (t - 1) < M := by
    exact_mod_cast (by nlinarith : (2 : ℝ) * (⌊ε * M⌋₊ : ℝ) < M)
  by_cases htM : 2 * t ≤ M
  · have hlt := disperser_seed_lower_bound_t hdisp hDM htM
    have hupper : 16 * (D : ℝ) * (⌊ε * M⌋₊ + 1 : ℕ) / M ≤ 32 * ε * D :=
      (div_le_iff₀ hMpos).mpr (by cast_nlinarith)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (show t ≤ M - D by omega)
    have ht1 : 1 ≤ ⌊ε * M⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hεM)
    have hε3 : 1 / 3 ≤ ε := by
      have : M ≤ 3 * ⌊ε * M⌋₊ := by omega
      cast_nlinarith
    have hpos : (0 : ℝ) < (Fintype.card Input : ℝ) / K :=
      div_pos (by cast_linarith [Fintype.card_pos (α := Input)]) (by cast_linarith)
    have hlog : Real.log ((Fintype.card Input : ℝ) / K) < 32 * ε * D := by
      refine (Real.log_lt_iff_lt_exp hpos).mpr (hratio_lt.trans_le ?_)
      refine (choose_div_choose_odd_le_exp hDM (not_le.mp htM) ht0_lt).trans ?_
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma disperser_one_sub_mul_le [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hKN : K ≤ Fintype.card Input) :
    (1 - ε) * Fintype.card Output ≤ (K : ℝ) * Fintype.card Seed := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (by simpa only [Finset.card_univ] using hKN : K ≤ (Finset.univ : Finset Input).card)
  refine (hdisp A hAcard.ge).trans ?_
  exact_mod_cast Finset.card_biUnion_le.trans <|
    (Finset.sum_le_card_nsmul _ _ (Fintype.card Seed) fun x _ =>
      Finset.card_image_le.trans (by simp)).trans_eq (by simp [hAcard])

/-- Non-asymptotic disperser seed lower bound `log (N / K) / log (2 / (1 - ε)) < D` for the
`0 ≤ ε < 1` regime under `D ≤ (1 - ε) * M / 2`, covering the `1 / 2 ≤ ε < 1` high-error branch of
[RadhakrishnanTaShma2000, Theorem 1.5(a), p. 4; App. A, pp. 15–16] (where
`log (2 / (1 - ε)) ≤ 2 * log (1 / (1 - ε))`). -/
theorem disperser_seed_lower_bound_high_error [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hDM : (Fintype.card Seed : ℝ) ≤ (1 - ε) * Fintype.card Output / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / Real.log (2 / (1 - ε)) < Fintype.card Seed := by
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set N := Fintype.card Input
  have hMpos : (0 : ℝ) < M := by cast_linarith [Fintype.card_pos (α := Output)]
  have hNpos : (0 : ℝ) < N := by cast_linarith [Fintype.card_pos (α := Input)]
  have h1sub : 0 < 1 - ε := by linarith
  have hden_pos : 0 < Real.log (2 / (1 - ε)) :=
    Real.log_pos ((one_lt_div h1sub).mpr (by linarith))
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · have hNK : N < K := by
      by_contra! hle
      have h := disperser_one_sub_mul_le hdisp hle
      simp only [show Fintype.card Seed = 0 from hD0, Nat.cast_zero, mul_zero] at h
      nlinarith
    rw [hD0, Nat.cast_zero]
    exact div_neg_of_neg_of_pos
      (Real.log_neg (div_pos hNpos (by cast_linarith))
        ((div_lt_one (by cast_linarith)).mpr (by exact_mod_cast hNK))) hden_pos
  · set t := ⌊ε * M⌋₊ + 1
    have hfl_le : (⌊ε * M⌋₊ : ℝ) ≤ ε * M := Nat.floor_le (by positivity)
    have hDtM : D + t ≤ M := by
      exact_mod_cast (by cast_linarith : (D : ℝ) + (⌊ε * M⌋₊ + 1 : ℕ) ≤ M)
    obtain ⟨hK_ge2, hratio_lt⟩ := disperser_ratio_lt hdisp (show t ≤ M - D by omega)
    rw [div_lt_iff₀ hden_pos, ← Real.log_pow]
    refine Real.log_lt_log (div_pos hNpos (by cast_linarith)) <|
      (hratio_lt.trans_le (choose_div_choose_le_pow_of_sub hDtM)).trans_le ?_
    refine pow_le_pow_left₀ (by positivity) ?_ D
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M - t + 1 - D)) h1sub]
    cast_linarith [show (M - t + 1 - D) + ⌊ε * M⌋₊ + D = M by omega]

private lemma disperser_dual_choose_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) :
    Fintype.card Output *
        Nat.choose (Fintype.card Input - 2 * Fintype.card Input * Fintype.card Seed /
          Fintype.card Output) K ≤
      2 * ⌊ε * Fintype.card Output⌋₊ * Nat.choose (Fintype.card Input) K := by
  classical
  set N := Fintype.card Input
  set D := Fintype.card Seed
  set M := Fintype.card Output
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · simp [hM0]
  set D' := 2 * N * D / M
  let nbr : Output → Finset Input := fun y =>
    Finset.univ.filter fun x : Input => y ∈ Finset.univ.image (disp x)
  have hedge : ∑ y : Output, (nbr y).card ≤ N * D := by
    simp only [nbr, Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ D fun x _ => ?_).trans_eq (by simp [N])
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.card_image_le.trans (by simp [D])
  set H := Finset.univ.filter fun y : Output => (nbr y).card ≤ D'
  have hcomp : Hᶜ.card * (D' + 1) ≤ N * D :=
    (Finset.card_nsmul_le_sum Hᶜ (fun y => (nbr y).card) (D' + 1)
      fun y hy => not_le.mp (by simpa [H] using hy)).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hedge)
  have hlt : 2 * N * D < M * (D' + 1) := Nat.lt_mul_div_succ _ hMpos
  have hH_ge : M ≤ 2 * H.card := by nlinarith [Finset.card_add_card_compl H]
  set P := (Finset.univ : Finset Input).powersetCard K
  have hcount : H.card * Nat.choose (N - D') K ≤ ⌊ε * M⌋₊ * Nat.choose N K :=
    calc H.card * Nat.choose (N - D') K
        ≤ ∑ y ∈ H, (P.filter (Disjoint (nbr y))).card := by
          rw [← smul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
          rw [card_powersetCard_filter_disjoint]
          exact Nat.choose_le_choose K (Nat.sub_le_sub_left (Finset.mem_filter.mp hy).2 N)
      _ = ∑ T ∈ P, (H.filter fun y => Disjoint (nbr y) T).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ⌊ε * M⌋₊ * Nat.choose N K := by
          refine (Finset.sum_le_card_nsmul _ _ ⌊ε * M⌋₊ fun T hT => ?_).trans_eq
            (by simp [P, N, mul_comm])
          have hsub : H.filter (fun y => Disjoint (nbr y) T) ⊆
              (T.biUnion fun x => Finset.univ.image (disp x))ᶜ := fun y hy => by
            rw [Finset.mem_compl, Finset.mem_biUnion]
            rintro ⟨x, hxT, hxy⟩
            exact Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩) hxT
          refine ((Finset.card_le_card hsub).trans_eq (Finset.card_compl _)).trans (Nat.le_floor ?_)
          rw [Nat.cast_sub (Finset.card_le_univ _)]
          linarith [hdisp T (Finset.mem_powersetCard.mp hT).2.ge]
  nlinarith

/-- Non-asymptotic disperser entropy-loss lower bound `log (1 / ε) / 64 ≤ D * K / M` for any
`(K, ε)`-disperser with `2 * K ≤ N` and `4 * D ≤ M` ([RadhakrishnanTaShma2000, Theorem 1.5(b),
p. 4; §2.1, p. 6]; `0 < ε` is derived). -/
theorem disperser_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hKN : 2 * K ≤ Fintype.card Input)
    (hDM : 4 * Fintype.card Seed ≤ Fintype.card Output) :
    Real.log (1 / ε) / 64 ≤ (Fintype.card Seed : ℝ) * K / Fintype.card Output := by
  set N := Fintype.card Input
  set D := Fintype.card Seed
  set M := Fintype.card Output
  have hMpos_nat : 1 ≤ M := Fintype.card_pos
  have hMpos : (0 : ℝ) < M := by cast_linarith
  by_cases hε4 : 1 / 4 < ε
  · rcases le_or_gt 1 ε with hε1 | hε1
    · have := Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hε1)
      linarith [show (0 : ℝ) ≤ D * K / M by positivity]
    have h1sub_le : 1 - ε ≤ (D : ℝ) * K / M :=
      (le_div_iff₀ hMpos).mpr (by linarith [disperser_one_sub_mul_le hdisp (by omega)])
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ε by positivity)
    have h2 : 1 / ε - 1 ≤ 4 * (1 - ε) := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hKpos_nat : 1 ≤ K := by
    by_contra h0
    have : (1 - ε) * M ≤ 0 := by simpa using hdisp ∅ (by omega)
    nlinarith
  set D' := 2 * N * D / M
  have hMD' : M * D' ≤ 2 * N * D := Nat.mul_div_le (2 * N * D) M
  have h2D' : 2 * D' ≤ N := Nat.le_of_mul_le_mul_left (by nlinarith) hMpos_nat
  have hdual : (M : ℝ) * Nat.choose (N - D') K ≤ 2 * ⌊ε * M⌋₊ * Nat.choose N K := by
    exact_mod_cast disperser_dual_choose_bound hdisp
  have hden_pos : (0 : ℝ) < Nat.choose (N - D') K := by exact_mod_cast Nat.choose_pos (by omega)
  have hε0 : 0 < ε := by
    by_contra h
    rw [Nat.floor_eq_zero.mpr (by nlinarith)] at hdual
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hdual
    nlinarith [mul_pos hMpos hden_pos]
  have hfl_le : (⌊ε * M⌋₊ : ℝ) ≤ ε * M := Nat.floor_le (by positivity)
  have hlog : Real.log (1 / ε) ≤ 64 * ((D : ℝ) * K / M) := by
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    calc 1 / ε ≤ (1 / (2 * ε)) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hε0 (by positivity)]
          nlinarith
      _ ≤ ((Nat.choose N K : ℝ) / Nat.choose (N - D') K) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose N K)]
      _ ≤ Real.exp (16 * (D' : ℝ) * K / N) ^ 2 := by
          gcongr
          exact choose_div_choose_le_exp h2D' hKN
      _ ≤ Real.exp (32 * (D : ℝ) * K / M) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr ?_) 2
          rw [div_le_div_iff₀ (by cast_linarith) hMpos]
          cast_nlinarith [hMD']
      _ = Real.exp (64 * ((D : ℝ) * K / M)) := by real_log
  linarith

end Dispersers

section SeedLowerBounds

variable {Input Seed Output : Type*}

private noncomputable def tiltedRadCoin [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    Output → unitInterval := fun y =>
  ⟨if y ∈ Finset.univ.image (ext x) then 1 / 2 - 6 * ε else 1 / 2, by
    split_ifs <;> constructor <;> linarith⟩

private lemma extractor_radTest_sum_le [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    {A : Finset Input} (hA : K ≤ A.card) (r : Output → Bool) :
    |∑ x ∈ A, radTest ext x r| ≤ 2 * ε * A.card := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hsum_eq : ∑ x ∈ A, radTest ext x r = (A.card : ℝ) *
      ((∑ y : Output, (qA y).toReal * signVal (r y)) -
        ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * signVal (r y)) := by
    have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
    simp only [qA, radTest, extBias, extDist_apply_toReal, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_sub]
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← mul_assoc, mul_inv_cancel₀ hA0, one_mul]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := A)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hsum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (2 * ε)]
  have habs := abs_sum_mul_sub_le qA (PMF.uniformOfFintype Output) (fun y => signVal (r y))
    (bound := 1) fun y => by simp
  gcongr
  linarith [extractor_uniformFinset_dist_le hext hK hk hA hAne]

private lemma extractor_one_le_mul_eps_sq [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    1 ≤ 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
  classical
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hε_nn : 0 ≤ ε := extractor_eps_nonneg hext hK hk (by omega)
  have havg : (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤
      6 * ε * Fintype.card Input :=
    calc (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹
        = ∑ _x : Input, (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ := by simp
      _ ≤ ∑ x : Input, ∑ r : Output → Bool,
            ((PMF.uniformOfFintype (Output → Bool)) r).toReal * |radTest ext x r| := by
          gcongr with x _
          have hkk := sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq (extBias ext x)
          rw [← sum_uniformOfFintype_toReal_mul] at hkk
          have h2 : (2 * (Fintype.card Seed : ℝ))⁻¹ ≤ ∑ y : Output, (extBias ext x y) ^ 2 := by
            simpa only [extBias, one_div] using inv_two_mul_le_sum_sq_sub_uniform (extProb ext x)
              (Finset.univ.image (ext x)) (sum_extProb ext x) (sum_extProb_image ext x)
              (Finset.card_image_le.trans (by simp)) hDM
          rw [← Real.sqrt_inv]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [show (4 * (Fintype.card Seed : ℝ))⁻¹ = (2 * (Fintype.card Seed : ℝ))⁻¹ / 2 by ring]
          dsimp only [radTest]
          linarith
      _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            ∑ x : Input, |radTest ext x r| := by sum_ring
      _ ≤ ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            (6 * ε * Fintype.card Input) := by
          gcongr with r _
          simpa only [show (3 : ℝ) * (2 * ε) * Fintype.card Input =
              6 * ε * Fintype.card Input by ring] using
            sum_abs_le_three_mul_of_subset_sum_le (u := fun x => radTest ext x r) hKN
              fun A hA => extractor_radTest_sum_le hext hK hk hA r
      _ = 6 * ε * Fintype.card Input := sum_toReal_mul_const _ _
  have hinv_le : (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤ 6 * ε := by nlinarith
  have hsq : (4 * (Fintype.card Seed : ℝ))⁻¹ ≤ (6 * ε) ^ 2 := by
    simpa only [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * Fintype.card Seed)] using
      pow_le_pow_left₀ (by positivity) hinv_le 2
  linarith [(inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < 4 * Fintype.card Seed)).mp hsq]

private lemma radTest_tilted_mean_eq [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    let q := tiltedRadCoin ext x hε0 hε1
    ∑ r : Output → Bool, ((PMF.pi fun y => PMF.coin (q y)) r).toReal * radTest ext x r =
      ∑ y : Output, extBias ext x y * (if y ∈ Finset.univ.image (ext x) then 12 * ε else 0) := by
  intro q
  rw [show (∑ r : Output → Bool, ((PMF.pi fun y => PMF.coin (q y)) r).toReal * radTest ext x r) =
      ∑ y, ∑ b : Bool, (PMF.coin (q y) b).toReal * (extBias ext x y * signVal b) from
    sum_pi_mul_sum (fun y => PMF.coin (q y)) (fun y b => extBias ext x y * signVal b)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Finset.univ.image (ext x) <;>
    simp only [Fintype.sum_bool, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true,
      signVal_false, Bool.false_eq_true, q, tiltedRadCoin] <;>
    ring

private lemma radTest_tilted_mean_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    let q := tiltedRadCoin ext x hε0 hε1
    let Q := PMF.pi fun y => PMF.coin (q y)
    let μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
    6 * ε ≤ μ ∧ ∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2 ≤
      ∑ y : Output, (extBias ext x y) ^ 2 := by
  intro q Q μ
  set Sx : Finset Output := Finset.univ.image (ext x)
  have hμ_sum : μ = ∑ y : Output, extBias ext x y * (if y ∈ Sx then 12 * ε else 0) :=
    radTest_tilted_mean_eq ext x hε0 hε1
  refine ⟨?_, ?_⟩
  · rw [hμ_sum]
    simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, extBias, sub_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
      show ∑ y ∈ Sx, extProb ext x y = 1 from sum_extProb_image ext x]
    have hSx : Sx.card ≤ Fintype.card Seed := Finset.card_image_le.trans (by simp)
    have hfrac : (Sx.card : ℝ) * (Fintype.card Output : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by cast_linarith [Fintype.card_pos (α := Seed)])]
      cast_linarith
    nlinarith
  · let f : Output → Bool → ℝ := fun y b =>
      extBias ext x y * (signVal b - if y ∈ Sx then 12 * ε else 0)
    simp_rw [show ∀ r : Output → Bool, radTest ext x r - μ = ∑ y, f y (r y) from fun r => by
      rw [hμ_sum]
      sum_ring [radTest, f]]
    rw [sum_pi_mul_sum_sq_of_mean_zero (fun y => PMF.coin (q y)) f fun y => by
      by_cases hy : y ∈ Sx <;>
        simp only [f, Sx, hy, ↓reduceIte, Fintype.sum_bool, PMF.coin_apply_toReal, signVal_true,
          signVal_false, Bool.false_eq_true, q, tiltedRadCoin] <;>
        ring]
    gcongr with y _
    by_cases hy : y ∈ Sx <;>
      simp only [f, Sx, hy, ↓reduceIte, Fintype.sum_bool, PMF.coin_apply_toReal, signVal_true,
        signVal_false, q, tiltedRadCoin, Bool.false_eq_true]
    · nlinarith [sq_nonneg (extBias ext x y * ε)]
    · linarith

private lemma radTest_tilted_prob_ge_half [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    let q := tiltedRadCoin ext x hε0.le hε1
    (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
      ((PMF.pi fun y => PMF.coin (q y)) r).toReal := by
  intro q
  set Q := PMF.pi fun y => PMF.coin (q y)
  set μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
  obtain ⟨hmean_ge, hvar⟩ := radTest_tilted_mean_var ext x hDM hε0.le hε1
  have hcheb := sum_mul_ite_le_sum_mul_sq_div Q (radTest ext x) μ (by positivity : (0 : ℝ) < 4 * ε)
    (fun r => ¬ 2 * ε < radTest ext x r) fun r hr => le_trans (by linarith) (neg_le_abs _)
  have hcompl_lt : ∑ r : Output → Bool, (Q r).toReal *
      (if ¬ 2 * ε < radTest ext x r then (1 : ℝ) else 0) < 1 / 2 :=
    hcheb.trans_lt <| (div_lt_div_of_pos_right (hvar.trans_lt hV) (by positivity)).trans_eq <| by
      field_simp
      ring
  have htot : ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
        (Q r).toReal +
      ∑ r : Output → Bool, (Q r).toReal *
        (if ¬ 2 * ε < radTest ext x r then (1 : ℝ) else 0) = 1 := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_filter_add_sum_filter_not, sum_toReal]
  linarith

private lemma radTest_tail_small_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
        ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
  let q := tiltedRadCoin ext x hε0.le hε1
  set Q := PMF.pi fun y => PMF.coin (q y)
  set P := PMF.uniformOfFintype (Output → Bool)
  set E := Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r)
  have hkl : ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal) ≤
      144 * (Fintype.card Seed : ℝ) * ε ^ 2 :=
    calc _ ≤ 4 * (Finset.univ.image (ext x)).card * (6 * ε) ^ 2 :=
          kl_pi_coin_uniform (Finset.univ.image (ext x)) (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ ≤ 4 * (Fintype.card Seed : ℝ) * (6 * ε) ^ 2 := by
          gcongr
          exact_mod_cast Finset.card_image_le.trans (by simp)
      _ = 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by ring
  have hcm := kl_change_of_measure_lower Q P (fun r _ => PMF.mem_support_uniformOfFintype r) E
    (c := 1 / 2) (by norm_num) (radTest_tilted_prob_ge_half ext x hDM hε0 hε1 hV)
  calc (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)
      ≤ (1 / 4 : ℝ) *
          Real.exp (-2 * ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) :=
        mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)
    _ = Real.exp (-((∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) +
          Real.log 2) / (1 / 2)) := by real_log
    _ ≤ _ := hcm

private lemma extractor_double_count_lt [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    (Fintype.card Input : ℝ) *
        ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)) < K := by
  classical
  calc (Fintype.card Input : ℝ) *
          ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2))
      = ∑ _x : Input, (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by simp
    _ ≤ ∑ x : Input, ∑ r ∈ Finset.univ.filter
          (fun r : Output → Bool => 2 * ε < radTest ext x r),
          ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
        gcongr with x _
        by_cases hV : 8 * ε ^ 2 ≤ ∑ y : Output, (extBias ext x y) ^ 2
        · refine (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Seed))
                (sq_nonneg ε)]))).trans ?_
          refine (rademacher_one_sided_tail_ge (extBias ext x) hε0 hV).trans_eq ?_
          rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
          simp only [Finset.sum_const, nsmul_eq_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, div_eq_mul_inv]
          congr 2
        · exact radTest_tail_small_var ext x hDM hε0 hε1 (not_le.mp hV)
    _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
          ((Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r).card : ℝ) := by
        simp_rw [Finset.sum_filter, ← Finset.sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        exact Finset.sum_comm
    _ < ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal * K := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ =>
          mul_lt_mul_of_pos_left ?_ (by simp [PMF.uniformOfFintype_apply])
        set A := Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r
        by_contra! hge
        have hA_nat : K ≤ A.card := by exact_mod_cast hge
        have hlo : 2 * ε * A.card < ∑ x ∈ A, radTest ext x r :=
          (by simp [mul_comm] : 2 * ε * A.card = ∑ _x ∈ A, 2 * ε).trans_lt <|
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun x hx =>
              (Finset.mem_filter.mp hx).2
        linarith [(abs_le.mp (extractor_radTest_sum_le hext hK hk hA_nat r)).2]
    _ = K := sum_toReal_mul_const _ _

private lemma extractor_seed_lower_bound_small_eps [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (h1 : 1 ≤ 144 * (Fintype.card Seed : ℝ) * ε ^ 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  have hdouble := extractor_double_count_lt hext hK hk hDM hε0 hε1
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
  have hlog_lt : Real.log ((Fintype.card Input : ℝ) / K) <
      Real.log 24 + 288 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
    real_log [hdouble]
  have hlog24 : Real.log 24 < 4 := by
    real_log [Real.log_two_lt_d9, show (24 : ℝ) < 2 ^ 5 by norm_num]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma disperser_seed_lower_bound_large_eps [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε16 : 1 / 16 < ε) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  classical
  set M := Fintype.card Output
  set D := Fintype.card Seed
  have hdisp : IsDisperser ext K ε := isExtractor_isDisperser hext hK hk
  by_cases hεM : 1 ≤ ε * M
  · have hlog : Real.log ((Fintype.card Input : ℝ) / K) ≤ D * (32 * ε) :=
      (div_le_iff₀ (by positivity)).mp (disperser_seed_lower_bound hdisp hεM hDM hε1)
    have : 1 / 16 * ε ≤ ε ^ 2 := by nlinarith
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) D])
  · have ht1 : ⌊ε * M⌋₊ + 1 = 1 := by simp [Nat.floor_eq_zero.mpr (not_le.mp hεM)]
    obtain ⟨_, hratio_lt⟩ := disperser_ratio_lt hdisp (by
      change ⌊ε * M⌋₊ + 1 ≤ M - D
      have : 1 ≤ D := Fintype.card_pos
      omega)
    rw [ht1, Nat.choose_one_right, Nat.choose_one_right] at hratio_lt
    have h2 : (M : ℝ) / ((M - D : ℕ) : ℝ) ≤ 2 := by
      have : 1 ≤ D := Fintype.card_pos
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < M - D))]
      cast_linarith [show (M - D) + D = M by omega]
    have hpos : (0 : ℝ) < (Fintype.card Input : ℝ) / K :=
      div_pos (by cast_linarith [Fintype.card_pos (α := Input)]) (by cast_linarith)
    have hlog : Real.log ((Fintype.card Input : ℝ) / K) < 864 * D * ε ^ 2 := by
      refine (Real.log_lt_iff_lt_exp hpos).mpr <| hratio_lt.trans_le <| h2.trans <|
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans ?_
      gcongr
      cast_nlinarith [Fintype.card_pos (α := Seed)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Explicit non-asymptotic seed lower bound `D ≥ log (N / K) / (864 * ε²)` for any
`(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`, `2 * K ≤ N`, `2 * D ≤ M`, and `ε < 1 / 2`
([RadhakrishnanTaShma2000, Theorem 1.9(a), p. 5; §2.2.2, p. 8]; `ε > 0` is derived, and `ε = 1 / 2`
fails under non-strict `IsExtractor`). -/
theorem extractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
  have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
  have h1 := extractor_one_le_mul_eps_sq hext hK hk hKN hDM
  have hε0 : 0 < ε := lt_of_le_of_ne hε_nn fun h0 => by
    rw [← h0] at h1
    norm_num at h1
  by_cases hε16 : ε ≤ 1 / 16
  · exact extractor_seed_lower_bound_small_eps hext hK hk hDM hε0 hε16 h1
  · exact disperser_seed_lower_bound_large_eps hext hK hk hDM (not_le.mp hε16) hε1

/-- **Strong-extractor seed lower bound corollary**: applying `extractor_seed_lower_bound` to the
revealed-seed weak extractor `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `1 ≤ K`, `k ≤ log₂ K`,
`2 * K ≤ N`, `ε < 1 / 2`) gives `D ≥ log (N / K) / (864 * ε²)`. -/
theorem strongExtractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output) (hε1 : ε < 1 / 2) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed :=
  extractor_seed_lower_bound (ext := fun x s => (s, ext x s)) hext hK hk hKN
    (two_mul_card_le_card_prod Seed Output hM) hε1

end SeedLowerBounds

section EntropyLossBounds

variable {Input Seed Output : Type*}

private lemma extractor_output_le_two_mul [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 2 * K * Fintype.card Seed := by
  classical
  have h := disperser_one_sub_mul_le (isExtractor_isDisperser hext hK hk) hKN
  have hMnn : (0 : ℝ) ≤ Fintype.card Output := Nat.cast_nonneg _
  nlinarith

private lemma extractor_one_le_mul_eps_of_small [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K + 1 ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    1 / 2 ≤ (2 * (K : ℝ) - 1) * ε := by
  classical
  have hKpos : (0 : ℝ) < K := by cast_linarith
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (by simpa only [Finset.card_univ] using (by omega : K ≤ Fintype.card Input) :
      K ≤ (Finset.univ : Finset Input).card)
  obtain ⟨x₀, hx₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  set S₀ := Finset.univ.image (ext x₀)
  set g : Input → ℝ := fun x => radTest ext x fun y => decide (y ∉ S₀)
  have hg₀ : 1 ≤ g x₀ := by
    have hpt (y : Output) : extBias ext x₀ y * signVal (decide (y ∉ S₀)) = extProb ext x₀ y +
        if y ∈ S₀ then -(Fintype.card Output : ℝ)⁻¹ else (Fintype.card Output : ℝ)⁻¹ := by
      by_cases hy : y ∈ S₀
      · simp [extBias, hy, sub_eq_add_neg]
      · have h0 : extDeg ext x₀ y = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun s _ h => hy (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)))
        simp [extBias, extProb, h0, hy]
    have hS₀ : S₀.card ≤ Fintype.card Seed := Finset.card_image_le.trans (by simp)
    have hM : (0 : ℝ) ≤ (Fintype.card Output : ℝ)⁻¹ := by positivity
    simp only [g, radTest, hpt, Finset.sum_add_distrib, sum_extProb, Finset.sum_ite,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hsub : S₀.card + (Fintype.card Output - S₀.card) = Fintype.card Output :=
      Nat.add_sub_of_le (Finset.card_le_univ S₀)
    cast_nlinarith
  have hsum {B : Finset Input} (hB : B.card = K) : |∑ x ∈ B, g x| ≤ 2 * ε * K :=
    hB ▸ extractor_radTest_sum_le hext hK hk hB.ge fun y => decide (y ∉ S₀)
  have hpair (x : Input) (hx : x ≠ x₀) : g x₀ - g x ≤ 4 * ε * K := by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
      (show K - 1 ≤ ((Finset.univ.erase x₀).erase x).card by finset_card)
    have hx₀S : x₀ ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
    have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
    have h₁ := hsum ((Finset.card_insert_of_notMem hx₀S).trans (hScard ▸ Nat.sub_add_cancel hK))
    have h₂ := hsum ((Finset.card_insert_of_notMem hxS).trans (hScard ▸ Nat.sub_add_cancel hK))
    simp only [Finset.sum_insert hx₀S, Finset.sum_insert hxS] at h₁ h₂
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have hdiff : (K : ℝ) * g x₀ - ∑ x ∈ A, g x ≤ ((K : ℝ) - 1) * (4 * ε * K) := by
    rw [← hAcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase A _ hx₀A, sub_self, zero_add]
    refine (Finset.sum_le_sum fun x hx => hpair x (Finset.mem_erase.mp hx).1).trans_eq ?_
    simp [Finset.card_erase_of_mem hx₀A, hAcard, Nat.cast_sub hK]
  nlinarith [(abs_le.mp (hsum hAcard)).2]

private lemma mul_two_div_exp_pow_le {K : ℕ} (hK : 24 ≤ K) :
    2 * (K : ℝ) * (2 / Real.exp 1) ^ K ≤ (1 / 128 : ℝ) * Real.sqrt (2 * (K : ℝ)) := by
  have hstep : ∀ n : ℕ, 24 ≤ n → 32768 * (n : ℝ) * (9 / 16 : ℝ) ^ n ≤ 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        rw [pow_succ]
        nlinarith [show ((m + 1 : ℕ) : ℝ) * (9 / 16 : ℝ) ≤ m by cast_linarith,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) m]
  have hpow : ((2 / Real.exp 1) ^ K) ^ 2 ≤ (9 / 16 : ℝ) ^ K := by
    rw [← pow_mul, mul_comm, pow_mul]
    gcongr
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_gt_d9]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow (1 / 128 : ℝ), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (hstep K hK) (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hpow (sq_nonneg (2 * (K : ℝ)))]

private lemma sum_abs_subsetDev_le [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) (hε_nn : 0 ≤ ε)
    (f : Input → Bool) :
    ∑ y : Output, |subsetDev ext y f| ≤
      2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
        (if (Finset.univ.filter fun x => f x = true).card < K then
          2 * (Fintype.card Seed : ℝ) * K else 0) := by
  classical
  set A := Finset.univ.filter fun x : Input => f x = true
  have hAcard : (∑ x : Input, bitVal ℝ (f x)) = (A.card : ℝ) := by
    simp [A, bitVal, Finset.sum_boole]
  by_cases hAne : A.Nonempty
  · set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => ext x s
    have hAD : (0 : ℝ) < (A.card : ℝ) * Fintype.card Seed :=
      mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hsum_dist : ∑ y : Output, |subsetDev ext y f| =
        2 * (A.card : ℝ) * Fintype.card Seed * dist qA (PMF.uniformOfFintype Output) := by
      rw [dist_eq, show 2 * (A.card : ℝ) * Fintype.card Seed *
          ((∑ y, |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal|) / 2) =
          ((A.card : ℝ) * Fintype.card Seed) *
            ∑ y, |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal| by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [subsetDev_eq_sum_filter, extDist_apply_toReal, PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← abs_of_pos hAD, ← abs_mul]
      congr 1
      have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
      have hD0 : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [extProb, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      field_simp
      dsimp only [A]
      ring
    rw [hsum_dist, hAcard]
    by_cases hlt : A.card < K
    · rw [ite_eq_left hlt]
      have := dist_le_one qA (PMF.uniformOfFintype Output)
      cast_nlinarith [hlt.le, hAD.le]
    · rw [ite_eq_right hlt, add_zero]
      have := extractor_uniformFinset_dist_le hext hK hk (Nat.le_of_not_lt hlt) hAne
      nlinarith [hAD.le]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hlt : A.card < K := by
      rw [hA0, Finset.card_empty]
      omega
    simp only [subsetDev_eq_sum_filter,
      show Finset.univ.filter (fun x : Input => f x = true) = ∅ from hA0,
      Finset.sum_empty, abs_zero, Finset.sum_const_zero, ite_eq_left hlt, hAcard]
    positivity

private lemma entropyLoss_upper_expectation [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) :
    let p := halfMeanCoin Input hK hKN
    ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        ∑ y : Output, |subsetDev ext y f| ≤
      4 * ε * Fintype.card Seed * K +
        2 * Fintype.card Seed * K * (2 / Real.exp 1) ^ K := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
  have hmean : ∑ f : Input → Bool, (π f).toReal * ∑ x : Input, bitVal ℝ (f x) = 2 * K := by
    have h := sum_pi_coin_bitVal_mean p (fun _ : Input => (1 : ℝ))
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h.trans (halfMeanCoin_mul_card hK hKN)
  calc ∑ f, (π f).toReal * ∑ y : Output, |subsetDev ext y f|
      ≤ ∑ f, (π f).toReal * (2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
          (if (Finset.univ.filter fun x => f x = true).card < K then
            2 * (Fintype.card Seed : ℝ) * K else 0)) := by
        gcongr with f _
        exact sum_abs_subsetDev_le hext hK hk hε_nn f
    _ = 2 * ε * Fintype.card Seed * (∑ f, (π f).toReal * ∑ x : Input, bitVal ℝ (f x)) +
          (2 * (Fintype.card Seed : ℝ) * K) * ∑ f, (π f).toReal *
            (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · sum_ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    _ ≤ 4 * ε * Fintype.card Seed * K +
          2 * Fintype.card Seed * K * (2 / Real.exp 1) ^ K := by
        rw [hmean]
        have := bernoulli_card_lt_half_mean_prob (Input := Input) hK hKN
        have : (0 : ℝ) ≤ 2 * (Fintype.card Seed : ℝ) * K := by positivity
        nlinarith

private lemma entropyLoss_coord_lower [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (p : unitInterval) (hp_half : (p : ℝ) ≤ 1 / 2) (y : Output) :
    let μ := (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) ≤
      ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro μ
  let c : Input → ℝ := fun x => (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output
  let q2 : unitInterval := ⟨2 * (p : ℝ) * (1 - (p : ℝ)), by
    have := p.property.1
    have := p.property.2
    constructor <;> nlinarith⟩
  have hμ_le : μ ≤ ∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [q2]
    nlinarith [p.property.1]
  refine le_trans ?_ (symmetrize_bernoulli_khintchine p c)
  rw [show (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) =
      (1 / (2 * Real.sqrt 2)) * ((1 / 2 : ℝ) * ((1 / 4 : ℝ) * min μ (Real.sqrt μ))) by ring]
  gcongr
  calc (1 / 2 : ℝ) * ((1 / 4 : ℝ) * min μ (Real.sqrt μ))
      ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
          min (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ))
            (Real.sqrt (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ)))) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
          Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) := by
        gcongr
        exact heavy_light_sqrt_lower q2 (fun x => extDeg ext x y)
    _ = ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
          ((1 / 2 : ℝ) * Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x))) := by
        sum_ring
    _ ≤ _ := by
        gcongr with z _
        exact sqrt_extDeg_le_two_mul_centered ext hDM y z

private lemma entropyLoss_good_outputs [Fintype Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 4) :
    (Fintype.card Output : ℝ) / 2 ≤
      ((Finset.univ.filter fun y : Output =>
        (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
          (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)).card : ℝ) := by
  have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
  set qU := (PMF.uniformOfFintype Input).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  set G := Finset.univ.filter fun y : Output =>
    (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
      (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hbad : (Gᶜ.card : ℝ) / (2 * Fintype.card Output) ≤ ε :=
    calc (Gᶜ.card : ℝ) / (2 * Fintype.card Output)
        = ∑ _y ∈ Gᶜ, (2 * (Fintype.card Output : ℝ))⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ y ∈ Gᶜ, (((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hlt : (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ) <
              (K : ℝ) * Fintype.card Seed / Fintype.card Output := by
            simpa [G] using Finset.mem_compl.mp hy
          have hqU_eq : (qU y).toReal = (∑ x : Input, (extDeg ext x y : ℝ)) /
              ((Fintype.card Input : ℝ) * Fintype.card Seed) := by
            dsimp only [qU]
            rw [PMF.uniformOfFintype, extDist_apply_toReal ext Finset.univ Finset.univ_nonempty y]
            simp only [Finset.card_univ, extProb, div_eq_mul_inv, ← Finset.sum_mul]
            ring
          have hq_lt : (qU y).toReal < (2 * (Fintype.card Output : ℝ))⁻¹ := by
            rw [hqU_eq, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos hMpos] at hlt
            nlinarith
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          rw [mul_inv] at hq_lt ⊢
          linarith
      _ ≤ dist qU (PMF.uniformOfFintype Output) := by
          rw [dist_comm]
          exact (le_abs_self _).trans (abs_sum_sub_le_dist_finset _ _ _)
      _ ≤ ε := extractor_uniformFintype_dist_le hext hK hk hKN
  rw [div_le_iff₀ (by positivity)] at hbad
  cast_nlinarith [Finset.card_add_card_compl G]

private lemma entropyLoss_good_sum_lower [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 4) :
    let p := halfMeanCoin Input hK hKN
    let G := Finset.univ.filter fun y : Output =>
      (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
        (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / 64 : ℝ) * Real.sqrt ((Fintype.card Output : ℝ) * K * Fintype.card Seed) ≤
      ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro p G
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hp_half : (p : ℝ) ≤ 1 / 2 := by
    dsimp [p, halfMeanCoin]
    rw [div_le_iff₀ (by cast_linarith)]
    cast_linarith
  have hM_le_2KD := extractor_output_le_two_mul hext hK hk (by omega) (by linarith)
  have hgood := entropyLoss_good_outputs hext hK hk (by omega) hε1
  set M := (Fintype.card Output : ℝ)
  set D := (Fintype.card Seed : ℝ)
  set KR := (K : ℝ)
  calc (1 / 64 : ℝ) * Real.sqrt (M * KR * D)
      = M / 2 * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) := by real_log
    _ ≤ G.card * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) := by gcongr
    _ = ∑ _y ∈ G, (1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2) := by simp
    _ ≤ ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
          |subsetDev ext y f| := by
        gcongr with y hy
        have hμ_ge : KR * D / M ≤ (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ) :=
          (Finset.mem_filter.mp hy).2
        have hhalf : (1 / 2 : ℝ) ≤ KR * D / M := (le_div_iff₀ hMpos).mpr (by linarith)
        refine le_trans ?_ (entropyLoss_coord_lower ext hDM p hp_half y)
        gcongr
        exact (by gcongr : Real.sqrt (KR * D / M) / Real.sqrt 2 ≤
          Real.sqrt ((p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ)) / Real.sqrt 2).trans
          (min_ge_sqrt_div_sqrt_two (hhalf.trans hμ_ge))

/-- Explicit non-asymptotic entropy-loss lower bound `M ≤ 262144 * K * D * ε²` for any
`(k, ε)`-extractor with `1 ≤ K`, `k ≤ log₂ K`, `4 * K ≤ N`, `2 * D ≤ M`, and `ε ≤ 1 / 2`
([RadhakrishnanTaShma2000, Theorem 1.9(b), p. 5; §2.2.3, pp. 9–10]). -/
theorem extractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * Fintype.card Seed * ε ^ 2 := by
  classical
  have hM_le_2KD := extractor_output_le_two_mul hext hK hk (by omega) hε1
  by_cases hε_big : 1 / 4 < ε
  · have hKD_nn : (0 : ℝ) ≤ K * Fintype.card Seed := by positivity
    nlinarith [show (2 : ℝ) ≤ 262144 * ε ^ 2 by nlinarith]
  · by_cases hK24 : K < 24
    · have hsm := extractor_one_le_mul_eps_of_small hext hK hk (by omega) hDM
      have hε_nn := extractor_eps_nonneg hext hK hk (by omega)
      have h2_le : (2 : ℝ) ≤ 262144 * ε ^ 2 := by cast_nlinarith
      nlinarith [show (0 : ℝ) ≤ K * Fintype.card Seed by positivity]
    · have hε_le : ε ≤ 1 / 4 := not_lt.mp hε_big
      have hMpos : (0 : ℝ) < Fintype.card Output := by
        cast_linarith [Fintype.card_pos (α := Output)]
      have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
      have hKpos : (0 : ℝ) < K := by cast_linarith
      have hup := entropyLoss_upper_expectation hext hK hk hKN
      have hG := entropyLoss_good_sum_lower hext hK hk hKN hDM hε_le
      set p := halfMeanCoin Input hK hKN
      set π := PMF.pi fun _ : Input => PMF.coin p
      set M := (Fintype.card Output : ℝ)
      set D := (Fintype.card Seed : ℝ)
      set KR := (K : ℝ)
      have hlo : (1 / 64 : ℝ) * Real.sqrt (M * KR * D) ≤
          ∑ f : Input → Bool, (π f).toReal * ∑ y : Output, |subsetDev ext y f| := by
        rw [show ∑ f : Input → Bool, (π f).toReal * ∑ y : Output, |subsetDev ext y f| =
            ∑ y : Output, ∑ f : Input → Bool, (π f).toReal * |subsetDev ext y f| by sum_ring]
        exact hG.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
      have habsorb :
          2 * D * KR * (2 / Real.exp 1) ^ K ≤ (1 / 128 : ℝ) * Real.sqrt (M * KR * D) :=
        calc 2 * D * KR * (2 / Real.exp 1) ^ K
            ≤ D * ((1 / 128 : ℝ) * Real.sqrt (2 * KR)) := by
              nlinarith [mul_two_div_exp_pow_le (not_lt.mp hK24)]
          _ ≤ (1 / 128 : ℝ) * Real.sqrt (M * KR * D) := by
              real_log [show (2 : ℝ) * D ≤ M by cast_linarith]
      have hsq_ub : M * KR * D ≤ (512 * ε * D * KR) ^ 2 := by
        simpa only [Real.sq_sqrt (by positivity : 0 ≤ M * KR * D)] using
          pow_le_pow_left₀ (by positivity)
            (by linarith : Real.sqrt (M * KR * D) ≤ 512 * ε * D * KR) 2
      nlinarith [mul_pos hKpos hDpos]

/-- **Strong-extractor entropy-loss lower bound corollary**: applying
`extractor_entropy_loss_lower_bound` to `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `1 ≤ K`,
`k ≤ log₂ K`, `4 * K ≤ N`, `ε ≤ 1 / 2`) gives `M ≤ 262144 * K * ε²`. -/
theorem strongExtractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * ε ^ 2 := by
  have h := extractor_entropy_loss_lower_bound (ext := fun x s => (s, ext x s))
    hext hK hk hKN (two_mul_card_le_card_prod Seed Output hM) hε1
  rw [Fintype.card_prod, Nat.cast_mul] at h
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  nlinarith

/-- Base-2 logarithmic entropy-loss bound for weak extractors (`k : ℝ`):
`log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19` under `0 ≤ k`, `8 * 2 ^ k ≤ N`,
`2 * D ≤ M`, and `ε ≤ 1 / 2` ([RadhakrishnanTaShma2000, Theorem 1.9(b), p. 5]). -/
theorem extractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsExtractor ext k ε) (hk_lo : 0 ≤ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤
      k + Real.logb 2 (Fintype.card Seed) - 2 * Real.logb 2 (1 / ε) + 19 := by
  set K := ⌈(2 : ℝ) ^ k⌉₊
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := Real.one_le_rpow (by norm_num) hk_lo
  have hK_ge : (2 : ℝ) ^ k ≤ K := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
  have hK_nat : 1 ≤ K := by exact_mod_cast h2k_ge1.trans hK_ge
  have hKN : 4 * K ≤ Fintype.card Input := by cast_linarith
  have hk_le : k ≤ Real.logb 2 K :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hK_ge
  have hmul := extractor_entropy_loss_lower_bound hext hK_nat hk_le hKN hDM hε1
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hε0 : 0 < ε :=
    lt_of_le_of_ne (extractor_eps_nonneg hext hK_nat hk_le (by omega)) fun h0 => by
      rw [← h0, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hmul
      linarith
  simp only [Real.logb]
  real_log [hmul, hK_le]

/-- **Strong-extractor logarithmic entropy-loss corollary**: applying
`extractor_entropy_loss_log_lower_bound` to `s ↦ (s, ext x s)` (`2 ≤ |Output|`, `0 ≤ k`,
`8 * 2 ^ k ≤ N`, `ε ≤ 1 / 2`) gives `log₂ M ≤ k - 2 log₂ (1 / ε) + 19`. -/
theorem strongExtractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsStrongExtractor ext k ε) (hk_lo : 0 ≤ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤ k - 2 * Real.logb 2 (1 / ε) + 19 := by
  have h := extractor_entropy_loss_log_lower_bound (ext := fun x s => (s, ext x s))
    hext hk_lo hk_hi (two_mul_card_le_card_prod Seed Output hM) hε1
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hDpos.ne' hMpos.ne'] at h
  linarith

end EntropyLossBounds

section BoundaryExamples

/-- Sharpness: outputting the seed (`M = D`) is a `(0, 0)`-extractor for any input space. -/
example (Input Seed : Type*) [Fintype Seed] [Nonempty Seed] :
    IsExtractor (fun (_ : Input) (s : Seed) => s) 0 0 := by
  intro source _
  have heq : (source.bind fun _ => (PMF.uniformOfFintype Seed).map fun s => s) =
      PMF.uniformOfFintype Seed := by
    rw [show (fun s : Seed => s) = id from rfl, PMF.map_id, PMF.bind_const]
  rw [heq, dist_self]

/-- At `K = 1`, a constant map can still be a `(1, 1 / 2)`-disperser (`M = 2`), so
`htD : t ≤ M - D` in `disperser_ratio_lt` cannot be dropped (here `t = 2 > 2 - 1 = 1` lets
`K = 1` satisfy `IsDisperser`). -/
example : IsDisperser (fun (_ : Bool) (_ : Unit) => true) 1 (1 / 2) := by
  intro A hA
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hsub : ({true} : Finset Bool) ⊆
      A.biUnion fun _ => Finset.univ.image (fun _ : Unit => true) := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(), Finset.mem_univ _, rfl⟩⟩
  have hcard : (1 : ℝ) ≤ (A.biUnion fun _ => Finset.univ.image (fun _ : Unit => true)).card := by
    exact_mod_cast (by simpa only [Finset.card_singleton] using Finset.card_le_card hsub)
  exact (by norm_num : (1 - 1 / 2 : ℝ) * Fintype.card Bool ≤ 1).trans hcard

/-- Constant maps fail `IsDisperser` at `ε = 0` (`M = 2`): `A = {true}` has image `{true}` of
size `1 < 2`. -/
example : ¬ IsDisperser (fun (_ : Bool) (_ : Unit) => true) 1 0 := by
  intro hdisp
  have h := hdisp {true} (by norm_num)
  norm_num at h

/-- Sharpness at `ε = 1 / 2`: under non-strict `IsExtractor` / `IsDisperser`, the constant map
`ext _ () = true` (`D = 1`, `M = 2`) is both a `(0, 1 / 2)`-extractor and a `(1, 1 / 2)`-disperser
while violating `log (N / 1) / (864 * (1 / 2) ^ 2) ≤ 1`. -/
example :
    let ext : Fin (2 ^ 400) → Unit → Bool := fun _ _ => true
    IsExtractor ext 0 (1 / 2) ∧ IsDisperser ext 1 (1 / 2) ∧
      (Fintype.card Unit : ℝ) <
        Real.log ((Fintype.card (Fin (2 ^ 400)) : ℝ) / 1) / (864 * (1 / 2 : ℝ) ^ 2) := by
  intro ext
  have hext : IsExtractor ext 0 (1 / 2) := by
    intro source _
    have hbind : (source.bind fun _ => (PMF.uniformOfFintype Unit).map fun _ => true) =
        PMF.pure true := by
      rw [show (fun (_ : Unit) => true) = Function.const Unit true from rfl, PMF.map_const,
        PMF.bind_const]
    rw [hbind, dist_eq, Fintype.sum_bool]
    simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_one, ENNReal.toReal_zero]
    norm_num
  refine ⟨hext, isExtractor_isDisperser hext le_rfl (by norm_num), ?_⟩
  rw [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow]
  linarith [Real.log_two_gt_d9]

end BoundaryExamples

end Cslib.Probability
