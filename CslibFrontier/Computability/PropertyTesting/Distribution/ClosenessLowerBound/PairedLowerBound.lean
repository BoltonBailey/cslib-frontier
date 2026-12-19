/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessLowerBound.SinglePairHellinger
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CDVV closeness testing lower bound on paired domains `Fin m × Bool`

Internal module under `Cslib.DistributionTesting.ClosenessLowerBound.Internal` assembling the
paired heavy–light construction on `Fin m × Bool` to prove
`card_sq_le_of_isClosenessTester_prod`: `(m : ℝ) ^ 2 ≤ 10 ^ 10 * k' ^ 3 * ε ^ 4` for every
`k'`-sample closeness tester at proximity `ε ≤ 1 / 4`.

The proof combines:
* Product factorization of the paired Poissonized mixture via `Cslib.Probability.PMF.piFin_bind`
  and `poissonHist_pair_map_equiv`.
* Chebyshev concentration of the heavy-pair count under `cdvvPrior` via
  `Cslib.Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero` and
  `Cslib.Probability.PMF.sum_mul_ite_le_sum_mul_sq_div`.
* The Poissonized fixed-sample coupling (`abs_poissonClosenessRule_sub_le`) and
  single-pair Hellinger/χ² bound (`two_mul_hellingerSq_singlePairHist_le`).

## Main results

* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.card_sq_le_of_isClosenessTester_prod`:
  the CDVV `m ^ 2 ≤ 10 ^ 10 * k' ^ 3 * ε ^ 4` lower bound on `Fin m × Bool`.
-/

public section

namespace Cslib.DistributionTesting.ClosenessLowerBound.Internal

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

/-! ### Paired heavy–light weights and product factorization -/

private def cdvvW₁ {m : ℕ} (a ℓ : ℝ) (z : Fin m → Option Bool) : Fin m × Bool → ℝ :=
  fun p => pairW₁ a ℓ (z p.1) p.2

private def cdvvW₂ {m : ℕ} (a ℓ : ℝ) (eq : Bool) (z : Fin m → Option Bool) : Fin m × Bool → ℝ :=
  fun p => pairW₂ a ℓ eq (z p.1) p.2

private theorem cdvvW₁_nonneg {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (z : Fin m → Option Bool) (p : Fin m × Bool) : 0 ≤ cdvvW₁ a ℓ z p :=
  pairW₁_nonneg ha hℓ (z p.1) p.2

private theorem cdvvW₂_nonneg {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (eq : Bool)
    (z : Fin m → Option Bool) (p : Fin m × Bool) : 0 ≤ cdvvW₂ a ℓ eq z p :=
  pairW₂_nonneg ha hℓ eq (z p.1) p.2

/-- Number of heavy pairs in `z : Fin m → Option Bool`. -/
private def heavyCount {m : ℕ} (z : Fin m → Option Bool) : ℕ :=
  #{j : Fin m | z j = none}

private theorem card_filter_ne_none {m : ℕ} (z : Fin m → Option Bool) :
    #{j : Fin m | ¬ z j = none} = m - heavyCount z := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => z j = none)
  simp only [card_univ, Fintype.card_fin] at h
  change #{j : Fin m | ¬ z j = none} = m - #{j : Fin m | z j = none}
  omega

private theorem sum_cdvvW₁_eq {m : ℕ} (a ℓ : ℝ) (z : Fin m → Option Bool) :
    ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p =
      (heavyCount z : ℝ) * (2 * a) + ((m - heavyCount z : ℕ) : ℝ) * ℓ := by
  rw [Fintype.sum_prod_type]
  have hpair (j : Fin m) : ∑ b : Bool, cdvvW₁ a ℓ z (j, b) =
      if z j = none then 2 * a else ℓ := by
    rw [Fintype.sum_bool]
    cases hz : z j with
    | none =>
      simp [cdvvW₁, pairW₁, hz]
      ring
    | some σ => cases σ <;> simp [cdvvW₁, pairW₁, hz]
  simp_rw [hpair, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, card_filter_ne_none]
  rfl

private theorem sum_cdvvW₂_eq {m : ℕ} (a ℓ : ℝ) (eq : Bool) (z : Fin m → Option Bool) :
    ∑ p : Fin m × Bool, cdvvW₂ a ℓ eq z p = ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases hz : z j with
  | none => simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]
  | some σ => cases eq <;> cases σ <;> simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]

private theorem dist_normWeightPMF_cdvv_false {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (z : Fin m → Option Bool)
    (hS₁ : 0 < ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p)
    (hS₂ : 0 < ∑ p : Fin m × Bool, cdvvW₂ a ℓ false z p) :
    dist (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) hS₁)
      (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha hℓ false z) hS₂) =
      ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p := by
  set S := ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p
  have hS_eq : ∑ p : Fin m × Bool, cdvvW₂ a ℓ false z p = S := sum_cdvvW₂_eq a ℓ false z
  rw [dist_eq, Fintype.sum_prod_type]
  have hpair (j : Fin m) :
      ∑ b : Bool,
        |(normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) hS₁ (j, b)).toReal -
          (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha hℓ false z) hS₂ (j, b)).toReal| =
        if z j = none then 0 else 2 * (ℓ / S) := by
    have hS₁_eq : ∑ b, cdvvW₁ a ℓ z b = S := rfl
    rw [Fintype.sum_bool]
    simp only [normWeightPMF_apply_toReal, hS_eq, hS₁_eq]
    cases hz : z j with
    | none => simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]
    | some σ =>
      cases σ <;> simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz,
        abs_of_nonneg (div_nonneg hℓ hS₁.le)] <;> ring
  simp_rw [hpair, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add,
    card_filter_ne_none]
  ring

/-- Product prior over `Fin m → Option Bool` via `piFin`. -/
private noncomputable def cdvvPrior (m : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    PMF (Fin m → Option Bool) :=
  piFin fun _ : Fin m => pairPrior r hr0 hr1

private theorem cdvvPrior_bind_poissonHist_eq_piFin (m : ℕ) (r a ℓ k : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (eq : Bool) :
    ((cdvvPrior m r hr0 hr1).bind fun z =>
      (poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) k hk).bind fun c₁ =>
      (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha hℓ eq z) k hk).map fun c₂ =>
        pairHistEquiv m (c₁, c₂)) =
    piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha hℓ hk eq := by
  have hfac (z : Fin m → Option Bool) :
      ((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) k hk).bind fun c₁ =>
        (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha hℓ eq z) k hk).map fun c₂ =>
          pairHistEquiv m (c₁, c₂)) =
      piFin fun j : Fin m => pairPoissonKernel a ℓ k ha hℓ hk eq (z j) :=
    poissonHist_pair_map_equiv (cdvvW₁ a ℓ z) (cdvvW₂ a ℓ eq z)
      (cdvvW₁_nonneg ha hℓ z) (cdvvW₂_nonneg ha hℓ eq z) k hk
  simp_rw [hfac, cdvvPrior, piFin_bind, singlePairHist]

/-! ### Chebyshev concentration of `heavyCount` under `cdvvPrior` -/

private theorem sum_cdvvPrior_bad_le {m : ℕ} {r k : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hk : 0 < k) (hmr : (m : ℝ) * r = k / 2) :
    ∑ z : Fin m → Option Bool,
      (if k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4 then 0
       else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 8 / k := by
  let f : Option Bool → ℝ := fun s => (if s = none then 1 else 0) - r
  have h1 (g : ℝ → ℝ) : ∑ s : Option Bool, (pairPrior r hr0 hr1 s).toReal * g (f s) =
      r * g (1 - r) + (1 - r) * g (-r) := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [f, pairPrior_none_toReal hr0 hr1, pairPrior_some_toReal hr0 hr1, ↓reduceIte,
      reduceCtorEq, zero_sub]
    ring
  have hsum_f (z : Fin m → Option Bool) :
      ∑ j : Fin m, f (z j) = (heavyCount z : ℝ) - (m : ℝ) * r := by
    simp [f, heavyCount, Finset.sum_sub_distrib, Finset.sum_boole]
  have hvar : ∑ z : Fin m → Option Bool,
      (cdvvPrior m r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (m : ℝ) * r) ^ 2 =
      (m : ℝ) * r * (1 - r) := by
    simp_rw [← hsum_f, cdvvPrior, piFin_eq_pi]
    rw [sum_pi_mul_sum_sq_of_mean_zero (fun _ : Fin m => pairPrior r hr0 hr1) (fun _ => f)
      fun _ => by
        have h0 := h1 (fun x => x)
        linarith]
    simp only [h1 (· ^ 2), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  let A (z : Fin m → Option Bool) : Prop :=
    ¬ (k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4)
  have hcheb := sum_mul_ite_le_sum_mul_sq_div (cdvvPrior m r hr0 hr1)
    (fun z => (heavyCount z : ℝ)) ((m : ℝ) * r) (show 0 < k / 4 by positivity) A fun z hz => by
      dsimp only [A] at hz
      rw [hmr, le_abs]
      rcases not_and_or.1 hz with hlt | hgt
      · right
        linarith
      · left
        linarith
  have hlhs : ∑ z : Fin m → Option Bool,
      (if k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4 then 0
       else (cdvvPrior m r hr0 hr1 z).toReal) =
      ∑ z : Fin m → Option Bool, (cdvvPrior m r hr0 hr1 z).toReal * (if A z then 1 else 0) :=
    Finset.sum_congr rfl fun z _ => by
      by_cases h : k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4 <;> simp [A, h]
  rw [hlhs]
  refine hcheb.trans ?_
  rw [hvar, hmr, div_le_div_iff₀ (by positivity) hk]
  nlinarith

/-! ### Good-event coupling and paired-domain lower bound -/

private structure CdvvGoodBounds {m : ℕ} (k' : ℕ) (k ε a ℓ : ℝ)
    (z : Fin m → Option Bool) : Prop where
  sum_ge : (1 / 2 : ℝ) ≤ ∑ p, cdvvW₁ a ℓ z p
  sum_le : ∑ p, cdvvW₁ a ℓ z p ≤ 5 / 2
  k'_le : (k' : ℝ) ≤ k * (∑ p, cdvvW₁ a ℓ z p) / 2
  tail_le : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) + 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 1 / 500
  dist_ge : ε ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p, cdvvW₁ a ℓ z p

private theorem cdvvGoodBounds_of_heavyCount {m k' : ℕ} {ε : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hk'_ge : (2000 : ℝ) ≤ (k' : ℝ)) (hm_large : (20000000 : ℝ) * (k' : ℝ) < (m : ℝ))
    (z : Fin m → Option Bool)
    (hlo : 4 * (k' : ℝ) / 4 ≤ (heavyCount z : ℝ))
    (hhi : (heavyCount z : ℝ) ≤ 3 * (4 * (k' : ℝ)) / 4) :
    CdvvGoodBounds k' (4 * (k' : ℝ)) ε (1 / (4 * (k' : ℝ))) (4 * ε / (m : ℝ)) z := by
  set k : ℝ := 4 * (k' : ℝ)
  set a : ℝ := 1 / k
  set ℓ : ℝ := 4 * ε / (m : ℝ)
  have hk_pos : 0 < k := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hS := sum_cdvvW₁_eq a ℓ z
  have h2a : (heavyCount z : ℝ) * (2 * a) = 2 * (heavyCount z : ℝ) / k := by
    dsimp only [a]
    ring
  have hlight_nn : 0 ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ := by positivity
  have hS_ge : (1 / 2 : ℝ) ≤ ∑ p, cdvvW₁ a ℓ z p := by
    have h1 : (1 / 2 : ℝ) ≤ 2 * (heavyCount z : ℝ) / k := (le_div_iff₀ hk_pos).2 (by linarith)
    linarith
  have hlight_le : ((m - heavyCount z : ℕ) : ℝ) * ℓ ≤ 4 * ε := by
    have hle : ((m - heavyCount z : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m _
    refine (mul_le_mul_of_nonneg_right hle hℓ0).trans_eq ?_
    dsimp only [ℓ]
    field_simp
  have hS_le : ∑ p, cdvvW₁ a ℓ z p ≤ 5 / 2 := by
    have h1 : 2 * (heavyCount z : ℝ) / k ≤ 3 / 2 := (div_le_iff₀ hk_pos).2 (by linarith)
    linarith
  have htail : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) + 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 1 / 500 := by
    have h1 : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 4 / 4000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have hdist_ge : ε ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p, cdvvW₁ a ℓ z p := by
    have hH_le_m : heavyCount z ≤ m := (card_filter_le _ _).trans_eq (by simp)
    rw [le_div_iff₀ (by linarith : 0 < ∑ p, cdvvW₁ a ℓ z p), Nat.cast_sub hH_le_m]
    have h3 : 3 * ε = ((3 / 4 : ℝ) * (m : ℝ)) * ℓ := by
      dsimp only [ℓ]
      field_simp
    have hnum : 3 * ε ≤ ((m : ℝ) - (heavyCount z : ℝ)) * ℓ :=
      h3.trans_le (mul_le_mul_of_nonneg_right (by linarith) hℓ0)
    nlinarith
  exact ⟨hS_ge, hS_le, by nlinarith, htail, hdist_ge⟩

private noncomputable def cdvvPairAccept {m k' : ℕ} (a ℓ k : ℝ) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ)
    (hk0 : 0 ≤ k) (T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool)
    (eq : Bool) (z : Fin m → Option Bool) : ℝ :=
  (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk0).bind fun c₁ =>
    (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha0 hℓ0 eq z) k hk0).bind fun c₂ =>
      poissonClosenessRule T c₁ c₂) true).toReal

private theorem cdvv_mix_bind_eq {m k' : ℕ} {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk0 : 0 ≤ k)
    (T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool) (eq : Bool) :
    ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk0 eq).bind
      (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2) true).toReal =
      ∑ z : Fin m → Option Bool,
        (cdvvPrior m r hr0 hr1 z).toReal * cdvvPairAccept a ℓ k ha0 hℓ0 hk0 T eq z := by
  rw [← cdvvPrior_bind_poissonHist_eq_piFin m r a ℓ k hr0 hr1 ha0 hℓ0 hk0 eq, PMF.bind_bind,
    bind_apply_toReal]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  refine congrArg (fun p : PMF Bool => p true) ?_
  simp only [pmf_norm, Equiv.symm_apply_apply]

private theorem cdvv_good_coup {m k' : ℕ} {ε k a ℓ : ℝ} (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    (T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool)
    (eq : Bool) (z : Fin m → Option Bool) (hb : CdvvGoodBounds k' k ε a ℓ z) :
    ∃ (hS₁ : 0 < ∑ p, cdvvW₁ a ℓ z p) (hS₂ : 0 < ∑ p, cdvvW₂ a ℓ eq z p),
      |cdvvPairAccept a ℓ k ha0 hℓ0 hk.le T eq z -
        acceptProb₂ T
          (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
          (normWeightPMF (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha0 hℓ0 eq z) hS₂)| ≤ 1 / 500 := by
  have hS₁ : 0 < ∑ p, cdvvW₁ a ℓ z p := by linarith [hb.sum_ge]
  have hS₂ : 0 < ∑ p, cdvvW₂ a ℓ eq z p := by rwa [sum_cdvvW₂_eq]
  refine ⟨hS₁, hS₂, ?_⟩
  have hk'_le₂ : (k' : ℝ) ≤ k * (∑ p, cdvvW₂ a ℓ eq z p) / 2 := by
    rw [sum_cdvvW₂_eq]
    exact hb.k'_le
  have hcoup := abs_poissonClosenessRule_sub_le T
    (cdvvW₁ a ℓ z) (cdvvW₂ a ℓ eq z) (cdvvW₁_nonneg ha0 hℓ0 z)
    (cdvvW₂_nonneg ha0 hℓ0 eq z) hS₁ hS₂ hk hb.k'_le hk'_le₂
  rw [sum_cdvvW₂_eq] at hcoup
  exact hcoup.trans hb.tail_le

private theorem cdvv_mix_accept_ge {m k' : ℕ} {r a ℓ k ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool}
    (hT : IsClosenessTester T ε)
    {Good : (Fin m → Option Bool) → Prop} [DecidablePred Good]
    (hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 1 / 1000)
    (hGood : ∀ z, Good z → CdvvGoodBounds k' k ε a ℓ z) :
    2 / 3 - 1 / 100 ≤
      ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk.le true).bind
        (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2)
          true).toReal := by
  rw [cdvv_mix_bind_eq hr0 hr1 ha0 hℓ0 hk.le T true]
  have hpt (z : Fin m → Option Bool) :
      (2 / 3 - 1 / 500) * (cdvvPrior m r hr0 hr1 z).toReal -
        (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤
      (cdvvPrior m r hr0 hr1 z).toReal * cdvvPairAccept a ℓ k ha0 hℓ0 hk.le T true z := by
    by_cases hz : Good z
    · simp only [hz, ↓reduceIte, sub_zero]
      obtain ⟨hS₁, hS₂, hcoup⟩ := cdvv_good_coup ha0 hℓ0 hk T true z (hGood z hz)
      have hnorm_eq :
          normWeightPMF (cdvvW₂ a ℓ true z) (cdvvW₂_nonneg ha0 hℓ0 true z) hS₂ =
            normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁ := by
        ext p
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          normWeightPMF_apply_toReal, normWeightPMF_apply_toReal, sum_cdvvW₂_eq]
        simp [cdvvW₁, cdvvW₂, pairW₂_true_eq]
      have hacc := hT.accept (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
      rw [hnorm_eq, abs_le] at hcoup
      exact (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    · simp only [hz, ↓reduceIte]
      have hnn : 0 ≤ (cdvvPrior m r hr0 hr1 z).toReal := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ cdvvPairAccept a ℓ k ha0 hℓ0 hk.le T true z := ENNReal.toReal_nonneg
      nlinarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt z
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal, mul_one] at hsum
  linarith

private theorem cdvv_mix_accept_le {m k' : ℕ} {r a ℓ k ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool}
    (hT : IsClosenessTester T ε)
    {Good : (Fin m → Option Bool) → Prop} [DecidablePred Good]
    (hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 1 / 1000)
    (hGood : ∀ z, Good z → CdvvGoodBounds k' k ε a ℓ z) :
    ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk.le false).bind
      (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2) true).toReal ≤
      1 / 3 + 1 / 100 := by
  rw [cdvv_mix_bind_eq hr0 hr1 ha0 hℓ0 hk.le T false]
  have hpt (z : Fin m → Option Bool) :
      (cdvvPrior m r hr0 hr1 z).toReal * cdvvPairAccept a ℓ k ha0 hℓ0 hk.le T false z ≤
      (1 / 3 + 1 / 500) * (cdvvPrior m r hr0 hr1 z).toReal +
        (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) := by
    by_cases hz : Good z
    · simp only [hz, ↓reduceIte, add_zero]
      obtain ⟨hS₁, hS₂, hcoup⟩ := cdvv_good_coup ha0 hℓ0 hk T false z (hGood z hz)
      have hfar : ε ≤ dist (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
          (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha0 hℓ0 false z) hS₂) := by
        rw [dist_normWeightPMF_cdvv_false ha0 hℓ0 z hS₁ hS₂]
        exact (hGood z hz).dist_ge
      have hrej := hT.reject _ _ hfar
      rw [abs_le] at hcoup
      exact (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    · simp only [hz, ↓reduceIte]
      have hle1 : cdvvPairAccept a ℓ k ha0 hℓ0 hk.le T false z ≤ 1 := toReal_apply_le_one _ true
      nlinarith [ENNReal.toReal_nonneg (a := cdvvPrior m r hr0 hr1 z)]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal, mul_one] at hsum
  linarith

private theorem card_sq_le_of_isClosenessTester_prod_small {m k' : ℕ} {ε : ℝ}
    (hunif : (2 * m : ℝ) ≤ 810 * (k' : ℝ) ^ 2 * ε ^ 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hk' : k' < 2000) :
    (m : ℝ) ^ 2 ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
  have hm_le2 : (m : ℝ) ≤ 2 * (k' : ℝ) ^ 2 := by
    have hε4 : ε ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hε0.le hε1 4
    nlinarith
  have hk'_le : (k' : ℝ) ≤ 2000 := by exact_mod_cast hk'.le
  calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq (m : ℝ)
    _ ≤ (405 * (k' : ℝ) ^ 2 * ε ^ 4) * (2 * (k' : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hm_le2 (by positivity) (by positivity)
    _ = 810 * (k' : ℝ) * ((k' : ℝ) ^ 3 * ε ^ 4) := by ring
    _ ≤ 810 * 2000 * ((k' : ℝ) ^ 3 * ε ^ 4) := by gcongr
    _ ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
        have : 0 ≤ (k' : ℝ) ^ 3 * ε ^ 4 := by positivity
        nlinarith

private theorem bhattacharyya_piFin {α : Type*} :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      bhattacharyya (piFin p) (piFin q) = ∏ i, bhattacharyya (p i) (q i)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, bhattacharyya_eq_tsum,
      tsum_eq_single Fin.elim0 fun x hx => absurd (Subsingleton.elim x Fin.elim0) hx]
    simp [piFin]
  | m + 1, p, q => by
    rw [Fin.prod_univ_succ, ← bhattacharyya_piFin (fun j => p j.succ) (fun j => q j.succ),
      bhattacharyya_eq_tsum, bhattacharyya_eq_tsum, bhattacharyya_eq_tsum,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq]
    have hpt (x : α × (Fin m → α)) :
        Real.sqrt ((piFin p (Fin.cons x.1 x.2)).toReal * (piFin q (Fin.cons x.1 x.2)).toReal) =
          Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
            Real.sqrt ((piFin (fun j => p j.succ) x.2).toReal *
              (piFin (fun j => q j.succ) x.2).toReal) := by
      simp only [piFin_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1
      ring
    have hprod_sum := (summable_sqrt_toReal_mul (piFin p) (piFin q)).comp_injective
      (Fin.consEquiv fun _ : Fin (m + 1) => α).injective
    simp only [Function.comp_def, Fin.consEquiv_apply, hpt] at hprod_sum ⊢
    exact (Summable.tsum_mul_tsum (summable_sqrt_toReal_mul (p 0) (q 0))
      (summable_sqrt_toReal_mul (piFin fun j => p j.succ) (piFin fun j => q j.succ))
      hprod_sum).symm

private theorem hellingerSq_piFin_le_sum {α : Type*} {m : ℕ} (p q : Fin m → PMF α) :
    hellingerSq (piFin p) (piFin q) ≤ ∑ i, hellingerSq (p i) (q i) := by
  simp_rw [hellingerSq_eq_one_sub_bhattacharyya]
  rw [bhattacharyya_piFin]
  exact Finset.univ.one_sub_prod_le_sum_one_sub (fun i _ => bhattacharyya_nonneg (p i) (q i))
    fun i _ => bhattacharyya_le_one (p i) (q i)

private theorem abs_bind_bool_sub_le_sqrt_hellinger {α : Type*}
    (p q : PMF α) (K : α → PMF Bool) :
    |((p.bind K) true).toReal - ((q.bind K) true).toReal| ≤
      Real.sqrt (2 * hellingerSq p q) := by
  rw [← dist_bool]
  calc dist (p.bind K) (q.bind K)
      ≤ Real.sqrt 2 * hellingerDist (p.bind K) (q.bind K) :=
        dist_le_sqrt_two_mul_hellingerDist _ _
    _ ≤ Real.sqrt 2 * hellingerDist p q :=
        mul_le_mul_of_nonneg_left (hellingerDist_bind_le p q K) (Real.sqrt_nonneg 2)
    _ = Real.sqrt (2 * hellingerSq p q) := by
        rw [hellingerDist_eq_sqrt_hellingerSq, ← Real.sqrt_mul (by norm_num)]

private theorem cdvv_hellinger_lt_one_tenth {m : ℕ} {r a ℓ k : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk0 : 0 ≤ k)
    (hka : k * a = 1) (hlt : 220 * (m : ℝ) * (k * ℓ) ^ 4 / r < (1 / 10 : ℝ) ^ 2) :
    Real.sqrt (2 * hellingerSq
      (piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk0 true)
      (piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk0 false)) <
      1 / 10 := by
  set P₀ := singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk0 true
  set P₁ := singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk0 false
  set M₀ := piFin fun _ : Fin m => P₀
  set M₁ := piFin fun _ : Fin m => P₁
  have hsub : hellingerSq M₀ M₁ ≤ (m : ℝ) * hellingerSq P₀ P₁ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      hellingerSq_piFin_le_sum (fun _ : Fin m => P₀) (fun _ : Fin m => P₁)
  have hsingle := two_mul_hellingerSq_singlePairHist_le hr0 hr1 ha0 hℓ0 hk0 hka
  have hpi : 2 * hellingerSq M₀ M₁ ≤ 220 * (m : ℝ) * (k * ℓ) ^ 4 / r :=
    (by linarith : 2 * hellingerSq M₀ M₁ ≤ (m : ℝ) * (2 * hellingerSq P₀ P₁)).trans
      ((mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg m)).trans_eq (by ring))
  exact (Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (hellingerSq_nonneg M₀ M₁))
    (hpi.trans_lt hlt)).trans_eq (Real.sqrt_sq (by norm_num))

/-- CDVV `n ^ 2 ≤ C * k ^ 3 * ε ^ 4` bound on the paired domain `Fin m × Bool`. -/
theorem card_sq_le_of_isClosenessTester_prod {m k' : ℕ}
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε1 : ε ≤ 1 / 4) :
    (m : ℝ) ^ 2 ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (by positivity : (0 : ℝ) ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4)
  have hε0 : 0 < ε := by_contra fun h => by
    let p : PMF (Fin m × Bool) := PMF.pure (⟨0, hm⟩, false)
    linarith [hT.accept p, hT.reject p p (by simpa [dist_self] using not_lt.1 h)]
  have hunif : (2 * m : ℝ) ≤ 810 * (k' : ℝ) ^ 2 * ε ^ 4 := by
    have h2m : 2 ≤ Fintype.card (Fin m × Bool) := by
      simpa [Fintype.card_prod] using Nat.mul_le_mul_right 2 hm
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm] using
      card_le_of_isClosenessTester (α := Fin m × Bool) h2m hT (by linarith)
  by_cases hk'_small : k' < 2000
  · exact card_sq_le_of_isClosenessTester_prod_small hunif hε0 hε1 hk'_small
  push Not at hk'_small
  by_contra hlt
  push Not at hlt
  have hk'_real : (2000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_small
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_large : (20000000 : ℝ) * (k' : ℝ) < (m : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hunif (show 0 ≤ (10 ^ 10 : ℝ) * (k' : ℝ) by positivity)]
  set k : ℝ := 4 * (k' : ℝ)
  set a : ℝ := 1 / k
  set ℓ : ℝ := 4 * ε / (m : ℝ)
  set r : ℝ := k / (2 * (m : ℝ))
  have hk_pos : 0 < k := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hmr : (m : ℝ) * r = k / 2 := by
    rw [show r = k / (2 * (m : ℝ)) from rfl, ← mul_div_assoc, mul_comm (m : ℝ) k,
      mul_div_mul_right k 2 hm_pos.ne']
  let Good (z : Fin m → Option Bool) : Prop :=
    k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4
  have hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0.le hr1 z).toReal) ≤ 1 / 1000 :=
    (sum_cdvvPrior_bad_le hr0.le hr1 hk_pos hmr).trans
      ((div_le_div_iff₀ hk_pos (by norm_num)).2 (by linarith))
  have hGood (z : Fin m → Option Bool) (hz : Good z) : CdvvGoodBounds k' k ε a ℓ z :=
    cdvvGoodBounds_of_heavyCount hm_pos hε0 hε1 hk'_real hm_large z hz.1 hz.2
  let K : (Fin m → (ℕ × ℕ) × (ℕ × ℕ)) → PMF Bool := fun h =>
    let p := (pairHistEquiv m).symm h
    poissonClosenessRule T p.1 p.2
  let M₀ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true
  let M₁ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false
  have hM₀ := cdvv_mix_accept_ge hr0.le hr1 ha0 hℓ0 hk_pos hT hbad hGood
  have hM₁ := cdvv_mix_accept_le hr0.le hr1 ha0 hℓ0 hk_pos hT hbad hGood
  have hgap := (by linarith : (3 / 10 : ℝ) < (M₀.bind K true).toReal -
    (M₁.bind K true).toReal).trans_le (le_abs_self _)
  have h220_lt : 220 * (m : ℝ) * (k * ℓ) ^ 4 / r < (1 / 10 : ℝ) ^ 2 := by
    rw [show 220 * (m : ℝ) * (k * ℓ) ^ 4 / r = 7208960 * (k' : ℝ) ^ 3 * ε ^ 4 / (m : ℝ) ^ 2 by
        dsimp only [r, ℓ, k]
        field_simp [hm_pos.ne', show (k' : ℝ) ≠ 0 by linarith]
        ring, div_lt_iff₀ (sq_pos_of_pos hm_pos)]
    nlinarith
  linarith [hgap, abs_bind_bool_sub_le_sqrt_hellinger M₀ M₁ K,
    cdvv_hellinger_lt_one_tenth hr0 hr1 ha0 hℓ0 hk_pos.le (mul_one_div_cancel hk_pos.ne') h220_lt]

end Cslib.DistributionTesting.ClosenessLowerBound.Internal
