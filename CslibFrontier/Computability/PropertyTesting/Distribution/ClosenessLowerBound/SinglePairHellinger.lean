/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessLowerBound.Poissonization
public import CslibFrontier.Probability.Hellinger
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-pair CDVV χ²/Hellinger bound

Internal module under `Cslib.DistributionTesting.ClosenessLowerBound.Internal` providing:

* The per-pair heavy–light prior `pairPrior`, weights `pairW₁`/`pairW₂`, and single-pair
  Poissonized 4-tuple kernel `pairPoissonKernel` and marginal `singlePairHist`.
* The closed-form single-pair Hellinger/χ² bound `two_mul_hellingerSq_singlePairHist_le`:
  under `k * a = 1` and `0 < r ≤ 1`, `2 * hellingerSq P₀ P₁ ≤ 220 * (k * ℓ) ^ 4 / r`. For
  `k * ℓ > 1` this follows from `hellingerSq_le_one`; for `k * ℓ ≤ 1` the heavy component cancels
  identically in `P₀ - P₁` and the remaining cross-collision ratio factors pointwise into a
  product of two identical `ℕ × ℕ` terms.

## Main definitions

* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.pairPrior`: per-pair heavy–light prior
  on `Option Bool`.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.pairW₁`,
  `Cslib.DistributionTesting.ClosenessLowerBound.Internal.pairW₂`: per-pair unnormalized weights
  for the two distributions under `H₀` and `H₁`.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.pairPoissonKernel`: single-pair
  Poissonized 4-tuple count kernel.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.singlePairHist`: single-pair marginal
  Poissonized 4-tuple distribution under `pairPrior`.

## Main results

* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.two_mul_hellingerSq_singlePairHist_le`:
  single-pair squared Hellinger upper bound `2 * h² ≤ 220 * (k * ℓ) ^ 4 / r`.
-/

public section

namespace Cslib.DistributionTesting.ClosenessLowerBound.Internal

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

/-! ### Pointwise χ² bound on squared Hellinger distance -/

/-- Pointwise χ² upper bound on squared Hellinger distance for arbitrary types. -/
private theorem two_mul_hellingerSq_le_tsum_sq_div {α : Type*} (p q : PMF α)
    (hq : ∀ a, (p a).toReal ≠ 0 → 0 < (q a).toReal)
    (hsum : Summable fun a => ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) :
    2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
  have hpt (a : α) : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 ≤
      ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
    by_cases hqa : (q a).toReal = 0
    · have hpa : (p a).toReal = 0 := by_contra fun hne => by linarith [hq a hne]
      simp [hpa, hqa]
    · have hqpos : 0 < (q a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqa)
      rw [le_div_iff₀ hqpos]
      have hdiff : (p a).toReal - (q a).toReal =
          (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) *
            (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := by
        nlinarith [Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
          Real.mul_self_sqrt hqpos.le]
      rw [hdiff, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [Real.sqrt_nonneg (p a).toReal, Real.sqrt_nonneg (q a).toReal,
        Real.mul_self_sqrt hqpos.le]
  rw [hellingerSq_eq_tsum, mul_div_cancel₀ _ two_ne_zero]
  exact (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt).tsum_le_tsum hpt hsum

/-! ### Per-pair heavy–light prior and weights -/

/-- Per-pair prior on `Option Bool`: `none` (heavy) with probability `r`, and `some false` /
`some true` (light) each with probability `(1 - r) / 2`. -/
noncomputable def pairPrior (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF (Option Bool) :=
  PMF.ofFintype
    (fun s => match s with | none => ENNReal.ofReal r | some _ => ENNReal.ofReal ((1 - r) / 2))
    (by
      rw [Fintype.sum_option, Fintype.sum_bool, ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add hr0 (by linarith), show r + ((1 - r) / 2 + (1 - r) / 2) = 1 by ring,
        ENNReal.ofReal_one])

/-- Real-valued probability mass of `pairPrior` on `none` (heavy). -/
theorem pairPrior_none_toReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (pairPrior r hr0 hr1 none).toReal = r := by
  simp [pairPrior, ENNReal.toReal_ofReal hr0]

/-- Real-valued probability mass of `pairPrior` on `some b` (light). -/
theorem pairPrior_some_toReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) :
    (pairPrior r hr0 hr1 (some b)).toReal = (1 - r) / 2 := by
  simp [pairPrior, ENNReal.toReal_ofReal (show 0 ≤ (1 - r) / 2 by linarith)]

/-- Unnormalized weight of the first distribution on one pair `(false, true)`. -/
@[expose] def pairW₁ (a ℓ : ℝ) : Option Bool → Bool → ℝ
  | none, _ => a
  | some σ, b => if b = σ then ℓ else 0

/-- Unnormalized weight of the second distribution on one pair `(false, true)`: equal to `pairW₁`
when `eq = true` (`H₀`), and flipped on light pairs when `eq = false` (`H₁`). -/
@[expose] def pairW₂ (a ℓ : ℝ) (eq : Bool) : Option Bool → Bool → ℝ
  | none, _ => a
  | some σ, b => if b = (if eq then σ else !σ) then ℓ else 0

/-- Nonnegativity of `pairW₁`. -/
theorem pairW₁_nonneg {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (s : Option Bool) (b : Bool) :
    0 ≤ pairW₁ a ℓ s b := by
  cases s with
  | none => exact ha
  | some σ =>
    dsimp only [pairW₁]
    split_ifs <;> linarith

/-- Nonnegativity of `pairW₂`. -/
theorem pairW₂_nonneg {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (eq : Bool)
    (s : Option Bool) (b : Bool) : 0 ≤ pairW₂ a ℓ eq s b := by
  cases s with
  | none => exact ha
  | some σ =>
    dsimp only [pairW₂]
    split_ifs <;> linarith

/-- Under `H₀` (`eq = true`), `pairW₂` agrees identically with `pairW₁`. -/
theorem pairW₂_true_eq (a ℓ : ℝ) (s : Option Bool) (b : Bool) :
    pairW₂ a ℓ true s b = pairW₁ a ℓ s b := by
  cases s <;> simp [pairW₁, pairW₂]

/-- Single-pair Poissonized 4-tuple kernel given pair state `s : Option Bool`. -/
@[expose] noncomputable def pairPoissonKernel (a ℓ k : ℝ) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (eq : Bool) (s : Option Bool) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (poissonPair (k * pairW₁ a ℓ s false) (k * pairW₁ a ℓ s true)
    (mul_nonneg hk (pairW₁_nonneg ha hℓ s false))
    (mul_nonneg hk (pairW₁_nonneg ha hℓ s true))).bind fun x =>
  (poissonPair (k * pairW₂ a ℓ eq s false) (k * pairW₂ a ℓ eq s true)
    (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s false))
    (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s true))).map (x, ·)

/-- Single-pair marginal Poissonized 4-tuple distribution under prior `pairPrior r`. -/
@[expose] noncomputable def singlePairHist (r a ℓ k : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (eq : Bool) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairPrior r hr0 hr1).bind (pairPoissonKernel a ℓ k ha hℓ hk eq)

/-! ### Single-pair Hellinger/χ² bound -/

private noncomputable def heavyPairProb (p : ℕ × ℕ) : ℝ :=
  (poissonPMF 1 zero_le_one p.1).toReal * (poissonPMF 1 zero_le_one p.2).toReal

private noncomputable def lightDiff (δ : ℝ) (hδ : 0 ≤ δ) (p : ℕ × ℕ) : ℝ :=
  (poissonPMF δ hδ p.1).toReal * (if p.2 = 0 then 1 else 0) -
    (if p.1 = 0 then 1 else 0) * (poissonPMF δ hδ p.2).toReal

private theorem singlePairHist_apply_toReal {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (eq : Bool) (x y : ℕ × ℕ) :
    (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk eq (x, y)).toReal =
      r * (heavyPairProb x * heavyPairProb y) +
      ((1 - r) / 2) *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x.1).toReal * (if x.2 = 0 then 1 else 0) *
          (if eq then
            (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.1).toReal * (if y.2 = 0 then 1 else 0)
           else
            (if y.1 = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.2).toReal) +
         (if x.1 = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x.2).toReal *
          (if eq then
            (if y.1 = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.2).toReal
           else
            (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.1).toReal * (if y.2 = 0 then 1 else 0))) := by
  rw [singlePairHist, bind_apply_toReal, Fintype.sum_option, Fintype.sum_bool]
  simp only [pairPrior_none_toReal hr0 hr1, pairPrior_some_toReal hr0 hr1,
    pairPoissonKernel, bind_map_prodMk_apply, poissonPair_apply, ENNReal.toReal_mul,
    pairW₁, pairW₂, heavyPairProb]
  have hzero (n : ℕ) : (poissonPMF (k * 0) (mul_nonneg hk le_rfl) n).toReal =
      if n = 0 then 1 else 0 := by
    simp only [mul_zero, poissonPMF_zero, PMF.pure_apply]
    split_ifs <;> simp
  have hka_fn (n : ℕ) :
      (poissonPMF (k * a) (mul_nonneg hk ha) n).toReal = (poissonPMF 1 zero_le_one n).toReal := by
    simp [hka]
  cases eq <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, hzero, hka_fn] <;> ring

private theorem singlePairHist_false_ge_heavy {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (x y : ℕ × ℕ) :
    r * (heavyPairProb x * heavyPairProb y) ≤
      (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk false (x, y)).toReal := by
  rw [singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlight : 0 ≤ ((1 - r) / 2) *
      ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x.1).toReal * (if x.2 = 0 then (1 : ℝ) else 0) *
        ((if y.1 = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.2).toReal) +
       (if x.1 = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x.2).toReal *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y.1).toReal * (if y.2 = 0 then 1 else 0))) := by
    have h1r : 0 ≤ (1 - r) / 2 := by linarith
    have hite (n : ℕ) : (0 : ℝ) ≤ if n = 0 then 1 else 0 := by split_ifs <;> norm_num
    have hp (n : ℕ) : 0 ≤ (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) n).toReal := ENNReal.toReal_nonneg
    positivity
  linarith

private theorem singlePairHist_sub_eq {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (x y : ℕ × ℕ) :
    (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk true (x, y)).toReal -
      (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk false (x, y)).toReal =
      ((1 - r) / 2) * lightDiff (k * ℓ) (mul_nonneg hk hℓ) x *
        lightDiff (k * ℓ) (mul_nonneg hk hℓ) y := by
  rw [singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka true,
    singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka false]
  simp only [↓reduceIte, Bool.false_eq_true, lightDiff]
  ring

private noncomputable def expSqTerm (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.exp 2 * ((δ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ))

private noncomputable def pairBound (δ : ℝ) (p : ℕ × ℕ) : ℝ :=
  (if p.2 = 0 then expSqTerm δ p.1 else 0) + (if p.1 = 0 then expSqTerm δ p.2 else 0)

private theorem hasSum_expSqTerm (δ : ℝ) :
    HasSum (expSqTerm δ) (Real.exp 2 * (Real.exp (δ ^ 2) - 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, expSqTerm, sub_zero]
  have h1 := ((hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp (δ ^ 2))).mul_left
    (Real.exp 2)
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    ← Real.exp_eq_exp_ℝ] using h1

private theorem pairBound_summable_and_tsum (δ : ℝ) :
    Summable (pairBound δ) ∧
      ∑' p : ℕ × ℕ, pairBound δ p = 2 * Real.exp 2 * (Real.exp (δ ^ 2) - 1) := by
  have hf := hasSum_expSqTerm δ
  have hf_nn (n : ℕ) : 0 ≤ expSqTerm δ n := by
    cases n <;> simp only [expSqTerm] <;> positivity
  have hrow (a : ℕ) : Summable fun b : ℕ => if b = 0 then expSqTerm δ a else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun b hb => ite_eq_right (Finset.mem_singleton.not.1 hb)
  have hslice_sum : Summable fun p : ℕ × ℕ => if p.2 = 0 then expSqTerm δ p.1 else 0 := by
    rw [summable_prod_of_nonneg fun p => by split_ifs <;> [exact hf_nn p.1; exact le_rfl]]
    exact ⟨hrow, by simpa [tsum_ite_eq] using hf.summable⟩
  have hslice_tsum : ∑' p : ℕ × ℕ, (if p.2 = 0 then expSqTerm δ p.1 else 0) =
      Real.exp 2 * (Real.exp (δ ^ 2) - 1) := by
    rw [hslice_sum.tsum_prod' hrow]
    simpa [tsum_ite_eq] using hf.tsum_eq
  have hslice2_sum : Summable fun p : ℕ × ℕ => if p.1 = 0 then expSqTerm δ p.2 else 0 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.1 hslice_sum
  have hslice2_tsum : ∑' p : ℕ × ℕ, (if p.1 = 0 then expSqTerm δ p.2 else 0) =
      Real.exp 2 * (Real.exp (δ ^ 2) - 1) :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans hslice_tsum
  refine ⟨hslice_sum.add hslice2_sum, ?_⟩
  simp_rw [pairBound]
  rw [hslice_sum.tsum_add hslice2_sum, hslice_tsum, hslice2_tsum]
  ring

private theorem sq_poissonPMF_div_heavy_le {δ : ℝ} (hδ : 0 ≤ δ) (u : ℕ) :
    (poissonPMF δ hδ (u + 1)).toReal ^ 2 /
        ((poissonPMF 1 zero_le_one (u + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal) ≤
      expSqTerm δ (u + 1) := by
  have hp_le : (poissonPMF δ hδ (u + 1)).toReal ≤ δ ^ (u + 1) / ((u + 1).factorial : ℝ) := by
    rw [poissonPMF_apply_toReal, mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by linarith))
  have hden : (poissonPMF 1 zero_le_one (u + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal =
      Real.exp (-2) / ((u + 1).factorial : ℝ) := by
    simp only [poissonPMF_apply_toReal, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    norm_num
  have hfu : ((u + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hden]
  calc (poissonPMF δ hδ (u + 1)).toReal ^ 2 / (Real.exp (-2) / ((u + 1).factorial : ℝ))
      ≤ (δ ^ (u + 1) / ((u + 1).factorial : ℝ)) ^ 2 / (Real.exp (-2) / ((u + 1).factorial : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hp_le 2) (by positivity)
    _ = expSqTerm δ (u + 1) := by
        dsimp only [expSqTerm]
        rw [Real.exp_neg 2, ← pow_mul, mul_comm 2 (u + 1), pow_mul]
        field_simp [hfu]

private theorem lightDiff_sq_div_le_pairBound {δ : ℝ} (hδ : 0 ≤ δ) (p : ℕ × ℕ) :
    lightDiff δ hδ p ^ 2 / heavyPairProb p ≤ pairBound δ p := by
  rcases p with ⟨a, b⟩
  rcases a with _ | u <;> rcases b with _ | v
  · simp [lightDiff, pairBound, expSqTerm]
  · simp only [lightDiff, heavyPairProb, pairBound, expSqTerm, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero, one_mul, zero_sub, neg_sq, zero_add]
    rw [mul_comm]
    exact sq_poissonPMF_div_heavy_le hδ v
  · simp only [lightDiff, heavyPairProb, pairBound, expSqTerm, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_one, zero_mul, sub_zero, add_zero]
    exact sq_poissonPMF_div_heavy_le hδ u
  · simp [lightDiff, pairBound]

/-- Single-pair Hellinger/χ² bound: when `k * a = 1` and `0 < r ≤ 1`,
`2 * hellingerSq (singlePairHist ... true) (singlePairHist ... false) ≤ 220 * (k * ℓ) ^ 4 / r`. -/
theorem two_mul_hellingerSq_singlePairHist_le {r a ℓ k : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) :
    2 * hellingerSq (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true)
        (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false) ≤
      220 * (k * ℓ) ^ 4 / r := by
  set P₀ := singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true
  set P₁ := singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false
  set δ := k * ℓ
  by_cases hδ1 : δ ≤ 1
  swap
  · push Not at hδ1
    have h1 : (1 : ℝ) ≤ δ ^ 4 := one_le_pow₀ hδ1.le
    have h2 : (2 : ℝ) ≤ 220 * δ ^ 4 / r := (le_div_iff₀ hr0).2 (by nlinarith)
    linarith [hellingerSq_le_one P₀ P₁]
  have hδ0 : 0 ≤ δ := mul_nonneg hk hℓ
  have hheavy_pos (p : ℕ × ℕ) : 0 < heavyPairProb p :=
    mul_pos (poissonPMF_apply_pos one_pos p.1) (poissonPMF_apply_pos one_pos p.2)
  have hpb_nn (p : ℕ × ℕ) : 0 ≤ pairBound δ p :=
    (div_nonneg (sq_nonneg _) (hheavy_pos p).le).trans (lightDiff_sq_div_le_pairBound hδ0 p)
  have hpt : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
      ((P₀ t).toReal - (P₁ t).toReal) ^ 2 / (P₁ t).toReal ≤
        (1 / (4 * r)) * (pairBound δ t.1 * pairBound δ t.2) := fun ⟨x, y⟩ => by
    have hnum : ((P₀ (x, y)).toReal - (P₁ (x, y)).toReal) ^ 2 ≤
        (1 / 4) * (lightDiff δ hδ0 x ^ 2 * lightDiff δ hδ0 y ^ 2) := by
      rw [singlePairHist_sub_eq hr0.le hr1 ha hℓ hk hka x y, mul_assoc, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum
      (mul_pos hr0 (mul_pos (hheavy_pos x) (hheavy_pos y)))
      (singlePairHist_false_ge_heavy hr0.le hr1 ha hℓ hk hka x y)
    have hbd := mul_le_mul (lightDiff_sq_div_le_pairBound hδ0 x)
      (lightDiff_sq_div_le_pairBound hδ0 y)
      (div_nonneg (sq_nonneg _) (hheavy_pos y).le) (hpb_nn x)
    exact hdiv.trans ((by ring : (1 / 4) * (lightDiff δ hδ0 x ^ 2 * lightDiff δ hδ0 y ^ 2) /
      (r * (heavyPairProb x * heavyPairProb y)) = (1 / (4 * r)) *
      ((lightDiff δ hδ0 x ^ 2 / heavyPairProb x) * (lightDiff δ hδ0 y ^ 2 / heavyPairProb y)))
        ▸ mul_le_mul_of_nonneg_left hbd (by positivity))
  obtain ⟨hpb_sum, hpb_tsum⟩ := pairBound_summable_and_tsum δ
  have hmul_sum := hpb_sum.mul_of_nonneg hpb_sum hpb_nn hpb_nn
  have hsum_chi := Summable.of_nonneg_of_le
    (fun _ => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hpt (hmul_sum.mul_left (1 / (4 * r)))
  have hprod_tsum : ∑' t : (ℕ × ℕ) × (ℕ × ℕ),
      (1 / (4 * r)) * (pairBound δ t.1 * pairBound δ t.2) =
      (Real.exp 2 ^ 2 / r) * (Real.exp (δ ^ 2) - 1) ^ 2 := by
    rw [tsum_mul_left, ← hpb_sum.tsum_mul_tsum hpb_sum hmul_sum, hpb_tsum]
    ring
  have hhell := (two_mul_hellingerSq_le_tsum_sq_div P₀ P₁ (fun t _ =>
      (mul_pos hr0 (mul_pos (hheavy_pos t.1) (hheavy_pos t.2))).trans_le
        (singlePairHist_false_ge_heavy hr0.le hr1 ha hℓ hk hka t.1 t.2)) hsum_chi).trans
    ((hsum_chi.tsum_le_tsum hpt (hmul_sum.mul_left _)).trans_eq hprod_tsum)
  have hexp_δ : Real.exp (δ ^ 2) - 1 ≤ 2 * δ ^ 2 := by
    have h := Real.abs_exp_sub_one_le (x := δ ^ 2) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    rw [abs_of_nonneg (sq_nonneg δ)] at h
    exact (le_abs_self _).trans h
  have hexp2 : Real.exp 2 ≤ 74 / 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hsq : (Real.exp (δ ^ 2) - 1) ^ 2 ≤ (2 * δ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.one_le_exp (sq_nonneg δ)]) hexp_δ 2
  calc 2 * hellingerSq P₀ P₁
      ≤ (Real.exp 2 ^ 2 / r) * (Real.exp (δ ^ 2) - 1) ^ 2 := hhell
    _ ≤ (Real.exp 2 ^ 2 / r) * (2 * δ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 * Real.exp 2 ^ 2) * δ ^ 4 / r := by ring
    _ ≤ 220 * δ ^ 4 / r := by
        gcongr
        nlinarith [Real.exp_pos 2]

end Cslib.DistributionTesting.ClosenessLowerBound.Internal
