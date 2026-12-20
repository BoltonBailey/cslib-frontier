/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.AddCircle.Real

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalForm
import CslibFrontier.Foundations.MeasureTheory.Group.UnitAddCircle
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-is-errorless LWE and its distributional reduction from standard LWE

Exact (`noncomputable`) distributional formalization toward Section 4.1 (Definition 4.2 and
Lemma 4.3, pp. 13–14) of Brakerski, Langlois, Peikert, Regev, and Stehlé
([BrakerskiLangloisPeikertRegevStehle2013]), adapted from `anthropics/formal-math`
(`QL.Cited.BLPRS13.First`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`) to `cslib-frontier`'s
`UnitAddCircle`, `SmithNormalForm`, and `MeasureTheory` APIs:

1. **Coprime-gcd bad-event bounds:** `vecGcd a` computes the coordinatewise gcd of
   `a : Fin n → ZMod q`. For uniform `a`, `{a | ¬ Nat.Coprime (vecGcd a) q}` has probability at
   most `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n` (`badVec_prob_le_primeFactors`), bounded for `2 ≤ n`
   by `(2 : ℝ) ^ (-(n : ℤ) + 2)` (`sum_primeFactors_inv_pow_le`).
2. **Modular column extension (`exists_unitDet_firstCol_eq`):** whenever `1 ≤ n` and
   `Nat.Coprime (vecGcd a') q`, `a'` extends to the leftmost column of an invertible matrix over
   `ZMod q`, via `Cslib.Matrix.SmithNormalForm.span_range_eq_top_iff_exists_gl_col`.
3. **First-is-errorless LWE (`Definition 4.2`) and distributional reduction (`Lemma 4.3`):**
   `firstErrorlessUnif` and `firstErrorlessRealAvg` model the uniform and average-secret
   first-is-errorless LWE scenarios (with packed `Fin m` variants `firstErrorlessUnifVec`,
   `firstErrorlessRealVec` for Section 4.2). Given a caller-supplied completion `Ufn` (or the
   noncomputable choice from `exists_unitDet_firstCol_eq` in `firstErrorless_advantage_le`),
   `firstErrorlessReduceDist Ufn A` maps `k`-dimensional LWE samples to `(k + 1)`-dimensional
   first-is-errorless LWE samples, preserving conditioned distributions identically on every coprime
   `a'` (`firstErrorless_cond_unif_eq`, `firstErrorless_cond_real_eq`). These results are exact
   distributional steps toward `#16720` (BLPRS13 Lemma 4.3, without PPT complexity witnesses);
   all bounds hold against arbitrary measurable `[0, 1]`-valued distinguishers.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.vecGcd`: gcd of canonical representatives of `a : Fin n → ZMod q`.
* `Cslib.Crypto.LWE.ExtendedLWE.torusLWELaw`: single-sample continuous LWE measure for arbitrary
  torus error law `φ : Measure UnitAddCircle`.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessUnif`, `firstErrorlessUnifAt`,
  `firstErrorlessReal`, `firstErrorlessRealAvg`, `firstErrorlessRealAvgAt`,
  `firstErrorlessUnifVec`, `firstErrorlessRealVec`: first-is-errorless LWE distributions
  (after BLPRS13 Definition 4.2, p. 13).
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessTransform`, `firstErrorlessRedKernel`,
  `firstErrorlessReduceDist`: distributional reduction transformation and reduced distinguisher
  (after BLPRS13 Lemma 4.3, pp. 13–14).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.badVec_prob_le_primeFactors`, `sum_primeFactors_inv_pow_le`:
  prime-factor and `2 ^ (-n + 2)` bounds on the non-coprime-gcd bad event.
* `Cslib.Crypto.LWE.ExtendedLWE.exists_unitDet_firstCol_eq`: invertible mod-`q` matrix completion
  with given coprime leftmost column.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_cond_unif_eq`, `firstErrorless_cond_real_eq`:
  exact distributional preservation conditioned on coprime `a'`.
* `Cslib.Crypto.LWE.ExtendedLWE.measurable_firstErrorlessReduceDist`,
  `firstErrorlessReduceDist_mem_Icc`: measurability and `[0, 1]`-boundedness of the reduced
  distinguisher.
* `Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_advantage_le_of_completion`,
  `firstErrorless_advantage_le_two_pow_of_completion`,
  `firstErrorless_advantage_le`, `firstErrorless_advantage_le_two_pow`: distributional
  advantage-loss bounds (after BLPRS13 Lemma 4.3, pp. 13–14).

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.1 (Definition 4.2,
  Lemma 4.3, pp. 13–14 of arXiv:1306.0281v1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory _root_.Matrix Cslib.Probability
open scoped _root_.Matrix BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.LWE.ExtendedLWE

private instance instDiscreteMeasurableSpaceZMod (q : ℕ) : DiscreteMeasurableSpace (ZMod q) :=
  ⟨fun _ => trivial⟩

private theorem toAddCircle_dotProduct {ι : Type*} [Fintype ι] (q : ℕ) [NeZero q]
    (a s : ι → ZMod q) :
    ZMod.toAddCircle (a ⬝ᵥ s) =
      ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  have hcast : a ⬝ᵥ s = (((∑ i, (a i).val * (s i).val : ℕ) : ℤ) : ZMod q) := by
    simp [dotProduct]
  rw [hcast, ZMod.toAddCircle_intCast]
  push_cast
  rfl

/-! ### 1. Non-coprime-gcd probability and tail bounds -/

section BadEventBounds

/-- Greatest common divisor of the canonical `ZMod.val` representatives of `a : Fin n → ZMod q`. -/
@[expose] def vecGcd {n q : ℕ} (a : Fin n → ZMod q) : ℕ :=
  Finset.univ.gcd fun i => (a i).val

private theorem dvd_vecGcd_iff {n q p : ℕ} (a : Fin n → ZMod q) :
    p ∣ vecGcd a ↔ ∀ i : Fin n, p ∣ (a i).val := by
  simp [vecGcd, Finset.dvd_gcd_iff]

private theorem not_coprime_vecGcd_iff {n q : ℕ} [NeZero q] (a : Fin n → ZMod q) :
    ¬ Nat.Coprime (vecGcd a) q ↔ ∃ p ∈ q.primeFactors, p ∣ vecGcd a := by
  constructor
  · intro hnot
    obtain ⟨p, hp_prime, hpg⟩ := Nat.exists_prime_and_dvd (fun h => hnot h)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, (Nat.dvd_gcd_iff.mp hpg).2, NeZero.ne q⟩,
      (Nat.dvd_gcd_iff.mp hpg).1⟩
  · rintro ⟨p, hp, hpa⟩
    obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
    intro hcop
    have hpdvd : p ∣ Nat.gcd (vecGcd a) q := Nat.dvd_gcd hpa hpq
    rw [hcop] at hpdvd
    exact hp_prime.not_dvd_one hpdvd

private theorem card_filter_dvd_vecGcd {n q p : ℕ} [NeZero q] (hp : p.Prime) (hpq : p ∣ q) :
    (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card = (q / p) ^ n := by
  let S := Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a
  have hmul : p * (q / p) = q := Nat.mul_div_cancel' hpq
  have hlt_mul {k : Fin (q / p)} : p * k.val < q :=
    (Nat.mul_lt_mul_of_pos_left k.isLt hp.pos).trans_eq hmul
  let heq : S ≃ (Fin n → Fin (q / p)) :=
    { toFun := fun a i =>
        ⟨(a.val i).val / p, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq hmul.symm)⟩
      invFun := fun k => ⟨fun i => ((p * (k i).val : ℕ) : ZMod q), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (dvd_vecGcd_iff _).mpr fun i => by
          rw [ZMod.val_natCast_of_lt hlt_mul]; exact dvd_mul_right p _⟩⟩
      left_inv := fun a => Subtype.ext (funext fun i => by
        have hdvd := (dvd_vecGcd_iff a.val).mp (Finset.mem_filter.mp a.property).2 i
        simp [Nat.mul_div_cancel' hdvd])
      right_inv := fun k => funext fun i => Fin.ext (by
        simp only []; rw [ZMod.val_natCast_of_lt hlt_mul, Nat.mul_div_cancel_left _ hp.pos]) }
  rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Under a uniform `a' : Fin n → ZMod q`, the probability that `vecGcd a'` is not coprime to `q`
is at most `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n`
(BLPRS13, Lemma 4.3 proof, pp. 13–14). -/
theorem badVec_prob_le_primeFactors (n q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
        {a : Fin n → ZMod q | ¬ Nat.Coprime (vecGcd a) q}).toReal ≤
      ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n := by
  let S_bad : Finset (Fin n → ZMod q) := Finset.univ.filter fun a => ¬ Nat.Coprime (vecGcd a) q
  have hsub : S_bad ⊆ q.primeFactors.biUnion fun p =>
      Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a := fun a ha => by
    obtain ⟨p, hp, hpa⟩ := (not_coprime_vecGcd_iff a).mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩
  have hcard_le : (S_bad.card : ℝ) ≤ ∑ p ∈ q.primeFactors, ((q / p : ℕ) : ℝ) ^ n :=
    calc (S_bad.card : ℝ)
        ≤ ((q.primeFactors.biUnion fun p =>
              Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (∑ p ∈ q.primeFactors,
            (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card : ℝ) :=
            by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ q.primeFactors, ((q / p : ℕ) : ℝ) ^ n := Finset.sum_congr rfl fun p hp => by
            obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
            rw [card_filter_dvd_vecGcd hp_prime hpq]; push_cast; rfl
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    show Finset.univ.filter (· ∈ {a : Fin n → ZMod q | ¬ Nat.Coprime (vecGcd a) q}) = S_bad from
      rfl,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) n)]
  refine hcard_le.trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp_prime, hpq, _⟩ := Nat.mem_primeFactors.mp hp
  rw [← mul_pow, inv_mul_eq_div, Nat.cast_div hpq (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]

private theorem sum_Icc_three_inv_pow_le (n M : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rcases lt_or_ge M 3 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  let r := n - 1
  have hr1 : 1 ≤ r := by omega
  let f : ℕ → ℝ := fun j => ((j + 2 : ℕ) : ℝ)⁻¹ ^ r
  have hterm (j : ℕ) : ((j + 3 : ℕ) : ℝ)⁻¹ ^ n ≤ f j - f (j + 1) := by
    have hjp : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hj3p : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
    have hbern := one_add_mul_le_pow
      (le_trans (by norm_num : (-2 : ℝ) ≤ 0) (inv_nonneg.mpr hjp.le)) r
    have h1add : 1 + ((j + 2 : ℕ) : ℝ)⁻¹ = ((j + 3 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) := by
      rw [show ((j + 3 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [hjp.ne']
    have hmul : ((j + 3 : ℕ) : ℝ)⁻¹ ^ r * (1 + (r : ℝ) * ((j + 3 : ℕ) : ℝ)⁻¹) ≤
        ((j + 3 : ℕ) : ℝ)⁻¹ ^ r * (((j + 3 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ r :=
      mul_le_mul_of_nonneg_left (le_trans (by gcongr; norm_num) (hbern.trans_eq (by rw [h1add])))
        (by positivity)
    have hpow : ((j + 3 : ℕ) : ℝ)⁻¹ ^ r * (((j + 3 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) ^ r = f j := by
      rw [div_pow, mul_div_assoc', ← mul_pow, inv_mul_cancel₀ hj3p.ne', one_pow, one_div, ← inv_pow]
    have hlhs : ((j + 3 : ℕ) : ℝ)⁻¹ ^ r * (1 + (r : ℝ) * ((j + 3 : ℕ) : ℝ)⁻¹) =
        f (j + 1) + (r : ℝ) * ((j + 3 : ℕ) : ℝ)⁻¹ ^ n := by
      rw [mul_add, mul_one, show n = r + 1 by omega, pow_succ]
      simp only [f, show j + 1 + 2 = j + 3 by omega]; ring
    have hr_le : ((j + 3 : ℕ) : ℝ)⁻¹ ^ n ≤ (r : ℝ) * ((j + 3 : ℕ) : ℝ)⁻¹ ^ n :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr1)
    linarith [hmul, hpow, hlhs]
  have himg : Finset.Icc 3 M = (Finset.range (M - 2)).image (· + 3) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨k - 3, by omega, by omega⟩, fun ⟨j, hj, hk⟩ => by omega⟩
  calc ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n
      = ∑ j ∈ Finset.range (M - 2), ((j + 3 : ℕ) : ℝ)⁻¹ ^ n := by
          rw [himg, Finset.sum_image fun _ _ _ _ => by omega]
    _ ≤ ∑ j ∈ Finset.range (M - 2), (f j - f (j + 1)) := Finset.sum_le_sum fun j _ => hterm j
    _ = f 0 - f (M - 2) := Finset.sum_range_sub' f (M - 2)
    _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)
    _ = (2 : ℝ) ^ (1 - (n : ℤ)) := by
          rw [show f 0 = ((2 : ℝ) ^ r)⁻¹ by simp [f, inv_pow], ← zpow_natCast, ← _root_.zpow_neg]
          congr 1; omega

/-- Elementary tail bound for `2 ≤ n`: `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ 2 ^ (-n + 2)`
(BLPRS13, p. 14). -/
theorem sum_primeFactors_inv_pow_le (n q : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ (-(n : ℤ) + 2) := by
  let M := max q 2
  have hsub : q.primeFactors ⊆ Finset.Icc 2 M := fun p hp => by
    obtain ⟨hp_prime, hpq, hq0⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨hp_prime.two_le,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hpq).trans (le_max_left q 2)⟩
  have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  calc ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n
      ≤ ∑ k ∈ Finset.Icc 2 M, (k : ℝ)⁻¹ ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (2 : ℝ)⁻¹ ^ n + ∑ k ∈ Finset.Icc 3 M, (k : ℝ)⁻¹ ^ n := by
        rw [hsplit, Finset.sum_insert (by simp)]; norm_num
    _ ≤ (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (1 - (n : ℤ)) := by
        refine add_le_add ?_ (sum_Icc_three_inv_pow_le n M hn)
        rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    _ = (3 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [show (1 - (n : ℤ)) = -(n : ℤ) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_one]; ring
    _ ≤ (4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr; norm_num
    _ = (2 : ℝ) ^ (-(n : ℤ) + 2) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
          mul_comm]

end BadEventBounds

/-! ### 2. Matrix completion modulo `q` from a coprime-gcd vector -/

section ModularExtension

private theorem ideal_span_div_gcd_eq_top {n : ℕ} (v : Fin n → ℕ) (r : ℕ)
    (hr : r = Finset.univ.gcd v) (hr0 : r ≠ 0) :
    Ideal.span (Set.range fun i : Fin n => ((v i / r : ℕ) : ℤ)) = ⊤ := by
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal
    (Ideal.span (Set.range fun i : Fin n => ((v i / r : ℕ) : ℤ)))
  have hd_nat (i : Fin n) : d.natAbs * r ∣ v i := by
    have hmem : ((v i / r : ℕ) : ℤ) ∈
        Ideal.span (Set.range fun j : Fin n => ((v j / r : ℕ) : ℤ)) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd, Ideal.mem_span_singleton] at hmem
    have hdr : r ∣ v i := hr ▸ Finset.gcd_dvd (Finset.mem_univ i)
    simpa [Nat.div_mul_cancel hdr] using
      Nat.mul_dvd_mul_right (Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hmem)) r
  have hgcd : d.natAbs * r ∣ r := hr ▸ Finset.dvd_gcd fun i _ => hr ▸ hd_nat i
  have hunit_nat : d.natAbs = 1 := by
    rcases hgcd with ⟨k, hk⟩
    exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0)
      (by calc r * (d.natAbs * k) = d.natAbs * r * k := by ring
        _ = r * 1 := by rw [← hk, mul_one]))
  have hunit : IsUnit d := Int.natAbs_eq_iff.mp hunit_nat |>.elim
    (fun h => h ▸ isUnit_one) (fun h => h ▸ isUnit_one.neg)
  rwa [hd, Ideal.span_singleton_eq_top]

/-- Any vector `a' : Fin n → ZMod q` (`1 ≤ n`, `NeZero q`) whose coordinate gcd is coprime to `q`
extends to the leftmost column of an invertible matrix `U : Matrix (Fin n) (Fin n) (ZMod q)`
(BLPRS13, Lemma 4.3 proof, pp. 13–14). -/
theorem exists_unitDet_firstCol_eq {n q : ℕ} (hn : 1 ≤ n) [NeZero q] (a' : Fin n → ZMod q)
    (hcop : Nat.Coprime (vecGcd a') q) :
    ∃ U : Matrix (Fin n) (Fin n) (ZMod q), IsUnit U.det ∧ ∀ i : Fin n, U i ⟨0, hn⟩ = a' i := by
  by_cases hq1 : q = 1
  · subst hq1; exact ⟨1, by simp, fun i => Subsingleton.elim _ _⟩
  have hr0 : vecGcd a' ≠ 0 := fun h0 => hq1 (by simpa [h0] using hcop)
  let v : Fin n → ℤ := fun i => (((a' i).val / vecGcd a' : ℕ) : ℤ)
  have htop : Ideal.span (Set.range v) = ⊤ :=
    ideal_span_div_gcd_eq_top (fun i => (a' i).val) (vecGcd a') rfl hr0
  obtain ⟨M, hM, hcol⟩ :=
    Cslib.Matrix.SmithNormalForm.span_range_eq_top_iff_exists_gl_col hn v |>.mp htop
  let D : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.diagonal fun j : Fin n => if j.val = 0 then (vecGcd a' : ZMod q) else 1
  refine ⟨(M.map Int.cast) * D, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, show (M.map Int.cast).det = (M.det : ZMod q) from
      ((Int.castRingHom (ZMod q)).map_det M).symm]
    have hD_det : D.det = (vecGcd a' : ZMod q) := by
      simp only [D, Matrix.det_diagonal]
      rw [Finset.prod_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hj; simp [Fin.ext_iff.not.mp hj]
    exact (hM.map (Int.castRingHom (ZMod q))).mul
      (hD_det ▸ (ZMod.isUnit_iff_coprime _ q).mpr hcop)
  · simp only [D, Matrix.mul_diagonal, ↓reduceIte, Matrix.map_apply, hcol i, v]
    have hdvd : vecGcd a' ∣ (a' i).val := Finset.gcd_dvd (Finset.mem_univ i)
    norm_cast
    rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]

end ModularExtension

/-! ### 3. First-is-errorless LWE and Lemma 4.3 distributional reduction -/

section FirstErrorlessLWE

/-- Single-sample continuous LWE measure on `(Fin n → ZMod q) × UnitAddCircle` with arbitrary
torus error distribution `φ : Measure UnitAddCircle`. -/
@[expose] noncomputable def torusLWELaw {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    (φ : Measure UnitAddCircle) : Measure ((Fin n → ZMod q) × UnitAddCircle) :=
  ((PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod φ).map
    fun p => (p.1, ZMod.toAddCircle (p.1 ⬝ᵥ s) + p.2)

private theorem measurable_torusLWE_map {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) :
    Measurable fun p : (Fin n → ZMod q) × UnitAddCircle =>
      (p.1, ZMod.toAddCircle (p.1 ⬝ᵥ s) + p.2) :=
  measurable_fst.prodMk
    (((measurable_of_countable fun a => ZMod.toAddCircle (a ⬝ᵥ s)).comp measurable_fst).add
      measurable_snd)

instance isProbabilityMeasure_torusLWELaw {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (torusLWELaw q s φ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_torusLWE_map q s).aemeasurable).mpr
    inferInstance

/-- `torusLWELaw q s (torusGaussian β)` coincides identically with `torusLWEMeasure q s β`. -/
theorem torusLWELaw_torusGaussian_eq {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) (β : ℝ) :
    torusLWELaw q s (torusGaussian β) = torusLWEMeasure q s β := by
  unfold torusLWELaw torusLWEMeasure
  have heq : (fun p : (Fin n → ZMod q) × UnitAddCircle =>
      (p.1, ZMod.toAddCircle (p.1 ⬝ᵥ s) + p.2)) =
      (fun p : (Fin n → ZMod q) × UnitAddCircle =>
        (p.1, ((((∑ i, (p.1 i).val * (s i).val : ℕ) : ℝ) / q : ℝ) : UnitAddCircle) + p.2)) :=
    funext fun p => by simp [toAddCircle_dotProduct]
  rw [heq]

/-- Uniform distribution on the errorless first sample `ℤ_q^n × T_q`. -/
@[expose] noncomputable def firstErrorlessFirstUnif (n q : ℕ) [NeZero q] :
    Measure ((Fin n → ZMod q) × UnitAddCircle) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (ZMod.toAddCircle : ZMod q → UnitAddCircle))

instance isProbabilityMeasure_firstErrorlessFirstUnif (n q : ℕ) [NeZero q] :
    IsProbabilityMeasure (firstErrorlessFirstUnif n q) := by
  unfold firstErrorlessFirstUnif
  have _ : IsProbabilityMeasure
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.map
        (ZMod.toAddCircle : ZMod q → UnitAddCircle)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (ZMod.toAddCircle : ZMod q → UnitAddCircle)).aemeasurable).mpr
      inferInstance
  infer_instance

/-- **Definition 4.2** (BLPRS13, p. 13), uniform scenario:
one uniform sample in `ℤ_q^n × T_q` paired with `m` independent uniform samples in `ℤ_q^n × T`. -/
@[expose] noncomputable def firstErrorlessUnif (n m q : ℕ) [NeZero q] :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (firstErrorlessFirstUnif n q).prod
    (Measure.pi fun _ : Fin m =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle))

instance isProbabilityMeasure_firstErrorlessUnif (n m q : ℕ) [NeZero q] :
    IsProbabilityMeasure (firstErrorlessUnif n m q) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  unfold firstErrorlessUnif
  infer_instance

/-- **Definition 4.2** (BLPRS13, p. 13), fixed-secret scenario:
one errorless sample from `torusLWELaw q s (Measure.dirac 0)` paired with `m` independent noisy
samples from `torusLWELaw q s φ`. -/
@[expose] noncomputable def firstErrorlessReal {n : ℕ} (m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (torusLWELaw q s (Measure.dirac 0)).prod (Measure.pi fun _ : Fin m => torusLWELaw q s φ)

instance isProbabilityMeasure_firstErrorlessReal {n : ℕ} (m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (firstErrorlessReal m q s φ) := by
  unfold firstErrorlessReal
  infer_instance

/-- **Definition 4.2** (BLPRS13, p. 13), average-secret real
scenario: first-is-errorless LWE with uniformly random secret `s ← Uniform(Fin n → ZMod q)`. -/
@[expose] noncomputable def firstErrorlessRealAvg (n m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) :
    Measure (((Fin n → ZMod q) × UnitAddCircle) × (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.bind fun s => firstErrorlessReal m q s φ

instance isProbabilityMeasure_firstErrorlessRealAvg (n m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (firstErrorlessRealAvg n m q φ) :=
  isProbabilityMeasure_bind
    (Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _).aemeasurable
    (.of_forall fun _ => inferInstance)

/-- `m`-sample LWE uniform baseline on `Fin m → (Fin k → ZMod q) × UnitAddCircle`. -/
@[expose] noncomputable def lweUnif (k m q : ℕ) [NeZero q] :
    Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle) :=
  Measure.pi fun _ : Fin m =>
    (PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)

instance isProbabilityMeasure_lweUnif (k m q : ℕ) [NeZero q] :
    IsProbabilityMeasure (lweUnif k m q) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  unfold lweUnif
  infer_instance

/-- `m`-sample LWE real distribution with uniformly random secret `s ← Uniform(Fin k → ZMod q)`. -/
@[expose] noncomputable def lweRealAvg (k m q : ℕ) [NeZero q] (φ : Measure UnitAddCircle) :
    Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle) :=
  (PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.bind fun s =>
    Measure.pi fun _ : Fin m => torusLWELaw q s φ

instance isProbabilityMeasure_lweRealAvg (k m q : ℕ) [NeZero q] (φ : Measure UnitAddCircle)
    [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (lweRealAvg k m q φ) :=
  isProbabilityMeasure_bind
    (Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _).aemeasurable
    (.of_forall fun _ => inferInstance)

/-- Packed `Fin m`-tuple uniform first-is-errorless LWE distribution (`1 ≤ m`): coordinate `0` lies
in `ℤ_q^n × T_q` and coordinates `1..m-1` lie in `ℤ_q^n × T`. -/
@[expose] noncomputable def firstErrorlessUnifVec (n m q : ℕ) [NeZero q] [NeZero m] :
    Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle) :=
  (firstErrorlessUnif n (m - 1) q).map fun p =>
    fun j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
      have hm := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩

/-- Packed `Fin m`-tuple fixed-secret first-is-errorless LWE distribution (`1 ≤ m`): coordinate `0`
is errorless over `ℤ_q^n × T_q` and coordinates `1..m-1` carry error `φ`. -/
@[expose] noncomputable def firstErrorlessRealVec {n : ℕ} (m q : ℕ) [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) :
    Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle) :=
  (firstErrorlessReal (m - 1) q s φ).map fun p =>
    fun j => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
      have hm := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩

private theorem measurable_packFirstErrorless (n m q : ℕ) [NeZero m] :
    Measurable fun p : ((Fin n → ZMod q) × UnitAddCircle) ×
        (Fin (m - 1) → (Fin n → ZMod q) × UnitAddCircle) =>
      (fun j : Fin m => if hj : j.val = 0 then p.fst else p.snd ⟨j.val - 1, by
        have hm := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte]; exact measurable_fst
  · simp only [hj, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd

instance isProbabilityMeasure_firstErrorlessUnifVec (n m q : ℕ) [NeZero q] [NeZero m] :
    IsProbabilityMeasure (firstErrorlessUnifVec n m q) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_packFirstErrorless n m q).aemeasurable).mpr inferInstance

instance isProbabilityMeasure_firstErrorlessRealVec {n : ℕ} (m q : ℕ) [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (firstErrorlessRealVec m q s φ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_packFirstErrorless n m q).aemeasurable).mpr inferInstance

/-- Conditional uniform first-is-errorless LWE distribution given first coefficient vector
`a'`. -/
@[expose] noncomputable def firstErrorlessUnifAt {k : ℕ} (m q : ℕ) [NeZero q]
    (a' : Fin (k + 1) → ZMod q) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (fun s₀ => (a', ZMod.toAddCircle s₀))).prod
    (Measure.pi fun _ : Fin m =>
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle))

/-- Conditional real first-is-errorless LWE distribution given first coefficient vector `a'`. -/
@[expose] noncomputable def firstErrorlessRealAvgAt {k : ℕ} (m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) (a' : Fin (k + 1) → ZMod q) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.bind fun s' =>
    (Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
      (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)

private theorem isProbabilityMeasure_firstErrorlessUnifAt {k : ℕ} (m q : ℕ) [NeZero q]
    (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessUnifAt m q a') := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  unfold firstErrorlessUnifAt
  have _ : IsProbabilityMeasure
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (fun s₀ => (a', ZMod.toAddCircle s₀))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (fun s₀ => (a', ZMod.toAddCircle s₀))).aemeasurable).mpr
      inferInstance
  infer_instance

private theorem isProbabilityMeasure_firstErrorlessRealAvgAt {k : ℕ} (m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessRealAvgAt m q φ a') := ⟨by
  have hm : Measurable fun s' : Fin (k + 1) → ZMod q =>
      (Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  rw [firstErrorlessRealAvgAt, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]; simp⟩

/-- Deterministic sample transformation given invertible matrix `U` with first column `a'`,
scalar secret coordinate `s₀`, and random shift vector `d : Fin m → ZMod q` (BLPRS13, Lemma 4.3,
pp. 13–14). -/
@[expose] noncomputable def firstErrorlessTransform {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) (s₀ : ZMod q)
    (d : Fin m → ZMod q) (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) :=
  ((a', ZMod.toAddCircle s₀), fun i => (U *ᵥ Fin.cons (d i) (xs i).1,
    (xs i).2 + ZMod.toAddCircle (s₀ * d i)))

/-- Randomized transformation kernel given `U` and `a'`: draws `s₀ ← ZMod q` and
`d ← Fin m → ZMod q` uniformly and applies `firstErrorlessTransform U a' s₀ d`. -/
@[expose] noncomputable def firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    Measure (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
      (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure).map
    fun sd => firstErrorlessTransform U a' sd.1 sd.2 xs

private theorem measurable_firstErrorlessTransform {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      firstErrorlessTransform U a' p.fst.fst p.fst.snd p.snd := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
  · exact measurable_const.prodMk
      ((measurable_of_countable (ZMod.toAddCircle : ZMod q → UnitAddCircle)).comp
        (measurable_fst.comp measurable_fst))
  · have hp12i : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => p.1.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hp21 : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => (p.2 i).1 :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    have ha_out : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => U *ᵥ Fin.cons (p.1.2 i) (p.2 i).1 :=
      (measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.1 x.2).comp
        (hp12i.prodMk hp21)
    have hab : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => p.1.1 * p.1.2 i :=
      (measurable_fst.comp measurable_fst).mul hp12i
    have hb_shift : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
        (Fin m → (Fin k → ZMod q) × UnitAddCircle) => ZMod.toAddCircle (p.1.1 * p.1.2 i) :=
      (measurable_of_countable (ZMod.toAddCircle : ZMod q → UnitAddCircle)).comp hab
    exact ha_out.prodMk ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).add
      hb_shift)

private theorem measurable_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    Measurable (firstErrorlessRedKernel U a' (k := k) (m := m)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun xs => firstErrorlessRedKernel U a' xs s) =
      fun xs => ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
        (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure)
        {sd | firstErrorlessTransform U a' sd.1 sd.2 xs ∈ s} := by
    funext xs
    have hmt : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' sd.1 sd.2 xs :=
      (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
    rw [firstErrorlessRedKernel, Measure.map_apply hmt hs]
    rfl
  rw [heq]
  exact measurable_measure_prodMk_right ((measurable_firstErrorlessTransform U a') hs)

private theorem isProbabilityMeasure_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (firstErrorlessRedKernel U a' xs) :=
  have hmt : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
      firstErrorlessTransform U a' sd.1 sd.2 xs :=
    (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
  (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr inferInstance

private def prodMulEquiv {k q : ℕ} (M M_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) :
    (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
  (Fin.consEquiv fun _ : Fin (k + 1) => ZMod q).trans
    { toFun := (M *ᵥ ·)
      invFun := (M_inv *ᵥ ·)
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] }

private theorem uniformOfFintype_prod_apply {k q : ℕ} [NeZero q]
    (e : (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q))
    (d : ZMod q) (a : Fin k → ZMod q) :
    (PMF.uniformOfFintype (ZMod q)) d * (PMF.uniformOfFintype (Fin k → ZMod q)) a =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) (e (d, a)) := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_succ, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

private lemma measurable_singleTransform {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (s₀ : ZMod q) :
    Measurable fun ((d, (a, b)) : ZMod q × ((Fin k → ZMod q) × UnitAddCircle)) =>
      (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d)) :=
  ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.fst x.snd).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_snd).add
      ((measurable_of_countable fun d : ZMod q => ZMod.toAddCircle (s₀ * d)).comp measurable_fst))

private theorem singleTransform_pi_sum {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (s₀ : ZMod q)
    (ν : Measure ((Fin k → ZMod q) × UnitAddCircle)) [SFinite ν]
    (ν' : Measure ((Fin (k + 1) → ZMod q) × UnitAddCircle))
    (hsingle : ∀ S, MeasurableSet S →
      ∑ d : ZMod q, (PMF.uniformOfFintype (ZMod q)) d *
        ν {p | (U *ᵥ Fin.cons d p.fst, p.snd + ZMod.toAddCircle (s₀ * d)) ∈ S} = ν' S) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod ν).map
      (fun ((d, (a, b)) : ZMod q × ((Fin k → ZMod q) × UnitAddCircle)) =>
        (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d))) = ν' := by
  have hm := measurable_singleTransform U s₀
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS),
    PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hm hS)), tsum_fintype]
  exact hsingle S hS

private theorem singleTransform_fiber {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det) (s₀ : ZMod q)
    (φ : (Fin (k + 1) → ZMod q) → Measure UnitAddCircle)
    (ν : Measure ((Fin k → ZMod q) × UnitAddCircle)) [SFinite ν]
    (ν' : Measure ((Fin (k + 1) → ZMod q) × UnitAddCircle))
    (hν' : ∀ S, MeasurableSet S →
      ν' S = ∑ a', (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' *
        φ a' {b | (a', b) ∈ S})
    (hrow : ∀ S d, MeasurableSet S →
      ν {p | (U *ᵥ Fin.cons d p.fst, p.snd + ZMod.toAddCircle (s₀ * d)) ∈ S} =
        ∑ a : Fin k → ZMod q, (PMF.uniformOfFintype (Fin k → ZMod q)) a *
          φ (U *ᵥ Fin.cons d a) {b | (U *ᵥ Fin.cons d a, b) ∈ S}) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod ν).map
      (fun ((d, (a, b)) : ZMod q × ((Fin k → ZMod q) × UnitAddCircle)) =>
        (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d))) = ν' := by
  refine singleTransform_pi_sum U s₀ ν ν' fun S hS => ?_
  let e := prodMulEquiv U U⁻¹ (Matrix.nonsing_inv_mul U hU) (Matrix.mul_nonsing_inv U hU)
  simp_rw [hrow S _ hS, Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _ (fun a' =>
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' * φ a' {b | (a', b) ∈ S}) fun p => by
    rw [uniformOfFintype_prod_apply e p.fst p.snd]
    rfl]
  exact (hν' S hS).symm

private lemma singleTransform_unif {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det) (s₀ : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
      ((PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle))).map
      (fun ((d, (a, b)) : ZMod q × ((Fin k → ZMod q) × UnitAddCircle)) =>
        (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d))) =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod
        (volume : Measure UnitAddCircle) := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  refine singleTransform_fiber U hU s₀ (fun _ => volume) _ _ (fun S hS => by
    rw [Measure.prod_apply hS, PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left hS),
      tsum_fintype]; rfl)
    fun S d hS => ?_
  have hm_s : MeasurableSet {p : (Fin k → ZMod q) × UnitAddCircle |
      (U *ᵥ Fin.cons d p.fst, p.snd + ZMod.toAddCircle (s₀ * d)) ∈ S} :=
    ((measurable_singleTransform U s₀) hS).preimage (measurable_const.prodMk measurable_id)
  rw [Measure.prod_apply hm_s, PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left hm_s),
    tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (measure_preimage_add_right
    (volume : Measure UnitAddCircle) (ZMod.toAddCircle (s₀ * d)) {b | (U *ᵥ Fin.cons d a, b) ∈ S})

private lemma singleTransform_real {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (s₀ : ZMod q) (s : Fin k → ZMod q)
    (s' : Fin (k + 1) → ZMod q) (hs' : Uᵀ *ᵥ s' = Fin.cons s₀ s) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusLWELaw q s φ)).map
      (fun ((d, (a, b)) : ZMod q × ((Fin k → ZMod q) × UnitAddCircle)) =>
        (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d))) =
      torusLWELaw q s' φ := by
  refine singleTransform_fiber U hU s₀ (fun a' => φ.map (ZMod.toAddCircle (a' ⬝ᵥ s') + ·))
    _ _ (fun S hS => by
      rw [torusLWELaw, Measure.map_apply (measurable_torusLWE_map q s') hS,
        Measure.prod_apply ((measurable_torusLWE_map q s') hS),
        PMF.lintegral_toMeasure _
          (measurable_measure_prodMk_left ((measurable_torusLWE_map q s') hS)),
        tsum_fintype]
      exact Finset.sum_congr rfl fun a' _ => congrArg _ (by
        have hslice : MeasurableSet {b | (a', b) ∈ S} :=
          hS.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply (measurable_const_add _) hslice]
        rfl))
    fun S d hS => ?_
  have hm_s : MeasurableSet {p : (Fin k → ZMod q) × UnitAddCircle |
      (U *ᵥ Fin.cons d p.fst, p.snd + ZMod.toAddCircle (s₀ * d)) ∈ S} :=
    ((measurable_singleTransform U s₀) hS).preimage (measurable_const.prodMk measurable_id)
  rw [torusLWELaw, Measure.map_apply (measurable_torusLWE_map q s) hm_s,
    Measure.prod_apply ((measurable_torusLWE_map q s) hm_s),
    PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left ((measurable_torusLWE_map q s) hm_s)),
    tsum_fintype]
  have hdot (a : Fin k → ZMod q) :
      ZMod.toAddCircle (a ⬝ᵥ s) + ZMod.toAddCircle (s₀ * d) =
        ZMod.toAddCircle ((U *ᵥ Fin.cons d a) ⬝ᵥ s') := by
    rw [← map_add]; congr 1
    have hheq : (U *ᵥ Fin.cons d a) ⬝ᵥ s' = Fin.cons d a ⬝ᵥ (Uᵀ *ᵥ s') := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hheq, hs']; simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  have hslice : MeasurableSet {b | (U *ᵥ Fin.cons d a, b) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply (measurable_const_add _) hslice]
  congr 1; ext e
  change (U *ᵥ Fin.cons d a, ZMod.toAddCircle (a ⬝ᵥ s) + e + ZMod.toAddCircle (s₀ * d)) ∈ S ↔
    (U *ᵥ Fin.cons d a, ZMod.toAddCircle (U *ᵥ Fin.cons d a ⬝ᵥ s') + e) ∈ S
  rw [add_right_comm _ e, hdot a]

private theorem bind_redKernel_eq_sum {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    μ.bind (firstErrorlessRedKernel U a') =
      ∑ s₀ : ZMod q, ((PMF.uniformOfFintype (ZMod q)) s₀) •
        (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod μ).map
          fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) := by
  let μd := (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure
  have hm_all := measurable_firstErrorlessTransform (k := k) (m := m) U a'
  ext S hS
  rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable,
    FunLike.coe_sum, Finset.sum_apply]
  have heq (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
      firstErrorlessRedKernel U a' xs S =
        ∑ s₀ : ZMod q, (PMF.uniformOfFintype (ZMod q)) s₀ *
          μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S} := by
    have hm1 : Measurable fun p : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' p.1 p.2 xs :=
      hm_all.comp (measurable_id.prodMk measurable_const)
    rw [firstErrorlessRedKernel, Measure.map_apply hm1 hS, Measure.prod_apply (hm1 hS),
      PMF.lintegral_toMeasure _ (measurable_measure_prodMk_left (hm1 hS)), tsum_fintype]
    rfl
  simp_rw [heq]
  have hm_slice (s₀ : ZMod q) :
      Measurable fun xs => μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S} :=
    measurable_measure_prodMk_right
      ((hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hS)
  rw [lintegral_finsetSum Finset.univ
    (f := fun s₀ xs => (PMF.uniformOfFintype (ZMod q)) s₀ *
      μd {d | firstErrorlessTransform U a' s₀ d xs ∈ S})
    fun s₀ _ => Measurable.mul measurable_const (hm_slice s₀)]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [lintegral_const_mul _ (hm_slice s₀), smul_apply, smul_eq_mul]
  have hm_s0 : Measurable fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      firstErrorlessTransform U a' s₀ p.1 p.2 :=
    hm_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [Measure.map_apply hm_s0 hS, Measure.prod_apply_symm (hm_s0 hS)]
  rfl

private theorem map_firstErrorlessTransform_pi {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (s₀ : ZMod q)
    (ν : Measure ((Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure ν]
    (ν' : Measure ((Fin (k + 1) → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure ν']
    (hsingle : ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod ν).map
        (fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
          (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + ZMod.toAddCircle (s₀ * p.fst))) = ν') :
    (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod
        (Measure.pi fun _ : Fin m => ν)).map
      fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) =
      (Measure.dirac (a', ZMod.toAddCircle s₀)).prod (Measure.pi fun _ : Fin m => ν') := by
  let f : Fin m → ZMod q × ((Fin k → ZMod q) × UnitAddCircle) →
      (Fin (k + 1) → ZMod q) × UnitAddCircle :=
    fun _ (d, (a, b)) => (U *ᵥ Fin.cons d a, b + ZMod.toAddCircle (s₀ * d))
  have hf (i : Fin m) : Measurable (f i) := measurable_singleTransform U s₀
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ZMod q)
    ((Fin k → ZMod q) × UnitAddCircle) (Fin m)
  have hpi : ((Measure.pi fun _ : Fin m => (PMF.uniformOfFintype (ZMod q)).toMeasure).prod
      (Measure.pi fun _ : Fin m => ν)).map (fun p i => f i (p.1 i, p.2 i)) =
      Measure.pi fun i => ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod ν).map (f i) := by
    have hm_f : Measurable fun x : Fin m → ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
        fun i => f i (x i) := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
    rw [show (fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
          fun i => f i (p.fst i, p.snd i)) = (fun x i => f i (x i)) ∘ e.symm from rfl,
      ← Measure.map_map hm_f e.symm.measurable,
      (measurePreserving_arrowProdEquivProdArrow _ _ (Fin m) _ _).symm.map_eq,
      Measure.pi_map_pi fun i => (hf i).aemeasurable]
  rw [← PMF.toMeasure_pi, PMF.pi_uniformOfFintype] at hpi
  have hm_pi : Measurable fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
      fun i => f i (p.fst i, p.snd i) :=
    measurable_pi_iff.mpr fun i => by
      have hp1i : Measurable fun p : (Fin m → ZMod q) ×
          (Fin m → (Fin k → ZMod q) × UnitAddCircle) => p.fst i :=
        (measurable_pi_apply i).comp measurable_fst
      have hp2i : Measurable fun p : (Fin m → ZMod q) ×
          (Fin m → (Fin k → ZMod q) × UnitAddCircle) => p.snd i :=
        (measurable_pi_apply i).comp measurable_snd
      exact (hf i).comp (hp1i.prodMk hp2i)
  have hm_outer : Measurable fun xs : Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle =>
      ((a', ZMod.toAddCircle s₀), xs) := measurable_const.prodMk measurable_id
  rw [show (fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
        firstErrorlessTransform U a' s₀ p.fst p.snd) =
      (fun xs => ((a', ZMod.toAddCircle s₀), xs)) ∘ fun p i => f i (p.fst i, p.snd i) from rfl,
    ← Measure.map_map hm_outer hm_pi, hpi,
    congrArg Measure.pi (funext fun _ => hsingle), Measure.dirac_prod]

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14; uniform case
conditioned on invertible `U`): pushing `lweUnif k m q` through `firstErrorlessRedKernel U a'`
gives `firstErrorlessUnifAt m q a'` identically. -/
theorem firstErrorless_cond_unif_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) :
    (lweUnif k m q).bind (firstErrorlessRedKernel U a') = firstErrorlessUnifAt m q a' := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  let νk := (PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)
  let νk1 := (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod
    (volume : Measure UnitAddCircle)
  rw [bind_redKernel_eq_sum]
  have hterm (s₀ : ZMod q) :
      (((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod (lweUnif k m q)).map
        fun p => firstErrorlessTransform U a' s₀ p.fst p.snd) =
      (Measure.dirac (a', ZMod.toAddCircle s₀)).prod (Measure.pi fun _ : Fin m => νk1) :=
    map_firstErrorlessTransform_pi a' U s₀ νk νk1 (singleTransform_unif U hU s₀)
  simp_rw [hterm]
  ext S hS
  rw [FunLike.coe_sum, Finset.sum_apply, firstErrorlessUnifAt, Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hS, lintegral_dirac]

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14; real case
conditioned on coprime `a'`): pushing `lweRealAvg k m q φ` through `firstErrorlessRedKernel U a'`
gives `firstErrorlessRealAvgAt m q φ a'` identically when column `0` of `U` equals `a'`. -/
theorem firstErrorless_cond_real_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) (hcol : ∀ i : Fin (k + 1), U i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    (lweRealAvg k m q φ).bind (firstErrorlessRedKernel U a') =
      firstErrorlessRealAvgAt m q φ a' := by
  have hm_bind : Measurable fun s : Fin k → ZMod q =>
      Measure.pi fun _ : Fin m => torusLWELaw q s φ :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  have hm_real : Measurable fun s' : Fin (k + 1) → ZMod q =>
      (Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) :=
    Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _
  ext S hS
  have hm_coe : Measurable fun xs => firstErrorlessRedKernel U a' xs S :=
    (Measure.measurable_coe hS).comp (measurable_firstErrorlessRedKernel U a')
  rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable, lweRealAvg,
    Measure.lintegral_bind hm_bind.aemeasurable hm_coe.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  let e := prodMulEquiv U⁻¹ᵀ Uᵀ (by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU,
    Matrix.transpose_one]) (by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hU,
    Matrix.transpose_one])
  have hinner (s : Fin k → ZMod q) :
      ∫⁻ xs, firstErrorlessRedKernel U a' xs S ∂(Measure.pi fun _ : Fin m => torusLWELaw q s φ) =
        ∑ s₀ : ZMod q, (PMF.uniformOfFintype (ZMod q)) s₀ *
          ((Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ e (s₀, s)))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q (e (s₀, s)) φ)) S := by
    have hb := congrArg (fun ν => ν S)
      (bind_redKernel_eq_sum (Measure.pi fun _ : Fin m => torusLWELaw q s φ) U a')
    rw [Measure.bind_apply hS (measurable_firstErrorlessRedKernel U a').aemeasurable,
      FunLike.coe_sum, Finset.sum_apply] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [smul_apply, smul_eq_mul]
    congr 1
    let s' := e (s₀, s)
    have hs'_eq : Uᵀ *ᵥ s' = Fin.cons s₀ s := by
      have h := e.symm_apply_apply (s₀, s)
      change ((Uᵀ *ᵥ s') 0, Fin.tail (Uᵀ *ᵥ s')) = (s₀, s) at h
      ext i; exact Fin.cases (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)) i
    have hadot : a' ⬝ᵥ s' = s₀ := by
      rw [show a' = Uᵀ 0 from funext fun i => (hcol i).symm,
        show Uᵀ 0 ⬝ᵥ s' = (Uᵀ *ᵥ s') 0 from rfl, hs'_eq, Fin.cons_zero]
    rw [map_firstErrorlessTransform_pi a' U s₀ (torusLWELaw q s φ) (torusLWELaw q s' φ)
      (singleTransform_real U hU φ s₀ s s' hs'_eq), hadot]
  simp_rw [hinner, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hequiv := Fintype.sum_equiv e (fun p : ZMod q × (Fin k → ZMod q) =>
    (PMF.uniformOfFintype (Fin k → ZMod q)) p.snd * (PMF.uniformOfFintype (ZMod q)) p.fst *
      ((Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ e p))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q (e p) φ)) S) (fun s' =>
    (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) s' *
      ((Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
        (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)) S) fun p => by
    rw [mul_comm ((PMF.uniformOfFintype (Fin k → ZMod q)) p.snd),
      uniformOfFintype_prod_apply e p.fst p.snd]
  rw [hequiv, firstErrorlessRealAvgAt, Measure.bind_apply hS hm_real.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]

private theorem firstErrorlessUnif_eq_sum {k m q : ℕ} [NeZero q] :
    firstErrorlessUnif (k + 1) m q =
      ∑ a' : Fin (k + 1) → ZMod q,
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' • firstErrorlessUnifAt m q a' := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  ext S hS
  let νm : Measure (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) :=
    Measure.pi fun _ => (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod volume
  have hm_prod : Measurable fun p : (Fin (k + 1) → ZMod q) × UnitAddCircle =>
      νm (Prod.mk p ⁻¹' S) := by
    have _ : SFinite νm := inferInstance
    exact measurable_measure_prodMk_left hS
  rw [firstErrorlessUnif, firstErrorlessFirstUnif, Measure.prod_apply hS,
    FunLike.coe_sum, Finset.sum_apply, MeasureTheory.lintegral_prod _ hm_prod.aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hm_y : Measurable fun y : UnitAddCircle => νm (Prod.mk (a', y) ⁻¹' S) :=
    hm_prod.comp (measurable_const.prodMk measurable_id)
  rw [smul_apply, smul_eq_mul, lintegral_map hm_y (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype, firstErrorlessUnifAt,
    Measure.prod_apply hS, lintegral_map hm_prod (measurable_of_countable _),
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]

private theorem firstErrorlessRealAvg_eq_sum {k m q : ℕ} [NeZero q] (φ : Measure UnitAddCircle)
    [IsProbabilityMeasure φ] :
    firstErrorlessRealAvg (k + 1) m q φ =
      ∑ a' : Fin (k + 1) → ZMod q,
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' • firstErrorlessRealAvgAt m q φ a' := by
  ext S hS
  rw [firstErrorlessRealAvg, Measure.bind_apply hS
      (Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _).aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype,
    FunLike.coe_sum, Finset.sum_apply]
  have hterm (s' : Fin (k + 1) → ZMod q) :
      firstErrorlessReal m q s' φ S =
        ∑ a' : Fin (k + 1) → ZMod q, (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a' *
          ((Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)) S := by
    let νm := Measure.pi fun _ : Fin m => torusLWELaw q s' φ
    have hm_t : Measurable fun p : (Fin (k + 1) → ZMod q) × UnitAddCircle =>
        νm (Prod.mk (p.1, ZMod.toAddCircle (p.1 ⬝ᵥ s') + p.2) ⁻¹' S) :=
      (measurable_measure_prodMk_left hS).comp (measurable_torusLWE_map q s')
    rw [firstErrorlessReal, Measure.prod_apply hS, torusLWELaw,
      lintegral_map (measurable_measure_prodMk_left hS) (measurable_torusLWE_map q s'),
      MeasureTheory.lintegral_prod _ hm_t.aemeasurable,
      PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
    exact Finset.sum_congr rfl fun a' _ => congrArg _ (by
      rw [lintegral_dirac, add_zero, Measure.prod_apply hS, lintegral_dirac])
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_apply, smul_eq_mul, firstErrorlessRealAvgAt,
    Measure.bind_apply hS (Measure.measurable_of_measurable_coe _ fun _ _ =>
      measurable_of_countable _).aemeasurable,
    PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- Reduced distinguisher acting on `m` samples from `LWE_{k, m, q, φ}`: averages over
uniform `a' : Fin (k + 1) → ZMod q`, runs `A` through `firstErrorlessRedKernel` when
`Nat.Coprime (vecGcd a') q`, and aborts (`0`) otherwise (after BLPRS13 Lemma 4.3, pp. 13–14). -/
@[expose] noncomputable def firstErrorlessReduceDist {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) : ℝ :=
  ∑ a' : Fin (k + 1) → ZMod q,
    ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal *
      if h : Nat.Coprime (vecGcd a') q then
        ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs)
      else 0

private theorem measurable_integral_redKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) :
    Measurable fun xs : Fin m → (Fin k → ZMod q) × UnitAddCircle =>
      ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) := by
  let μsd : Measure (ZMod q × (Fin m → ZMod q)) :=
    (PMF.uniformOfFintype (ZMod q)).toMeasure.prod (PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure
  have heq (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
      ∫ y, A y ∂(firstErrorlessRedKernel U a' xs) =
        ∑ sd : ZMod q × (Fin m → ZMod q),
          μsd.real {sd} * A (firstErrorlessTransform U a' sd.1 sd.2 xs) := by
    have hm : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' sd.1 sd.2 xs :=
      (measurable_firstErrorlessTransform (m := m) U a').comp
        (measurable_id.prodMk measurable_const)
    rw [firstErrorlessRedKernel, integral_map hm.aemeasurable hA_meas.aestronglyMeasurable,
      MeasureTheory.integral_fintype .of_finite]
    rfl
  simp_rw [heq]
  exact Finset.measurable_sum _ fun sd _ => Measurable.mul measurable_const
    (hA_meas.comp ((measurable_firstErrorlessTransform U a').comp
      (measurable_const.prodMk measurable_id)))

/-- `firstErrorlessReduceDist Ufn A` is measurable whenever `A` is measurable. -/
theorem measurable_firstErrorlessReduceDist {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) :
    Measurable (firstErrorlessReduceDist Ufn A) := by
  refine Finset.measurable_sum Finset.univ fun a' _ => Measurable.mul measurable_const ?_
  by_cases h : Nat.Coprime (vecGcd a') q
  · simp only [dite_eq_left h]; exact measurable_integral_redKernel (Ufn a' h) a' hA_meas
  · simp [dite_eq_right h]

private lemma abs_integral_sub_le_one {α : Type*} [MeasurableSpace α] (ρ₁ ρ₂ : Measure α)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {f : α → ℝ}
    (hf_bd : ∀ a, f a ∈ Set.Icc 0 1) :
    |(∫ a, f a ∂ρ₁) - ∫ a, f a ∂ρ₂| ≤ 1 := by
  have h1 := Cslib.ForMathlib.MeasureTheory.integral_mem_Icc ρ₁ hf_bd
  have h2 := Cslib.ForMathlib.MeasureTheory.integral_mem_Icc ρ₂ hf_bd
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- `firstErrorlessReduceDist` preserves `[0, 1]`-boundedness of `A`. -/
theorem firstErrorlessReduceDist_mem_Icc {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_bd : ∀ y, A y ∈ Set.Icc 0 1)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    firstErrorlessReduceDist Ufn A xs ∈ Set.Icc 0 1 := by
  have hterm (a' : Fin (k + 1) → ZMod q) :
      (if h : Nat.Coprime (vecGcd a') q then
        ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) ∈ Set.Icc 0 1 := by
    by_cases h : Nat.Coprime (vecGcd a') q
    · rw [dite_eq_left h]
      have _ := isProbabilityMeasure_firstErrorlessRedKernel (Ufn a' h) a' xs
      exact Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ hA_bd
    · rw [dite_eq_right h]; norm_num
  have hwsum : ∑ a' : Fin (k + 1) → ZMod q,
      ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal = 1 := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨Finset.sum_nonneg fun a' _ => mul_nonneg ENNReal.toReal_nonneg (hterm a').1, ?_⟩
  exact (Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (hterm a').2
    ENNReal.toReal_nonneg).trans_eq (by simpa only [mul_one] using hwsum)

private lemma firstErrorlessReduceDist_integral {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    ∫ xs, firstErrorlessReduceDist Ufn A xs ∂μ =
      ∑ a' : Fin (k + 1) → ZMod q,
        ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal *
          if h : Nat.Coprime (vecGcd a') q then
            ∫ y, A y ∂(μ.bind (firstErrorlessRedKernel (Ufn a' h) a'))
          else 0 := by
  let w (a' : Fin (k + 1) → ZMod q) : ℝ :=
    ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)) a').toReal
  have hint_term (a' : Fin (k + 1) → ZMod q) :
      Integrable (fun xs => w a' * if h : Nat.Coprime (vecGcd a') q then
        ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) μ := by
    by_cases h : Nat.Coprime (vecGcd a') q
    · simp only [dite_eq_left h]
      refine Integrable.of_bound
        (measurable_const.mul (measurable_integral_redKernel _ _ hA_meas)).aestronglyMeasurable
        (w a') (.of_forall fun xs => ?_)
      have _ := isProbabilityMeasure_firstErrorlessRedKernel (Ufn a' h) a' xs
      have hi := Cslib.ForMathlib.MeasureTheory.integral_mem_Icc
        (firstErrorlessRedKernel (Ufn a' h) a' xs) hA_bd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hi.1]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hi.2
    · simp only [dite_eq_right h, mul_zero]; exact integrable_zero _ _ _
  change (∫ xs, ∑ a', w a' * (if h : Nat.Coprime (vecGcd a') q then
    ∫ y, A y ∂(firstErrorlessRedKernel (Ufn a' h) a' xs) else 0) ∂μ) = _
  rw [integral_finsetSum Finset.univ fun a' _ => hint_term a']
  refine Finset.sum_congr rfl fun a' _ => ?_
  by_cases h : Nat.Coprime (vecGcd a') q
  · simp only [dite_eq_left h]
    let κ : ProbabilityTheory.Kernel (Fin m → (Fin k → ZMod q) × UnitAddCircle)
        (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
          (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
      ⟨firstErrorlessRedKernel (Ufn a' h) a', measurable_firstErrorlessRedKernel _ _⟩
    have _ : IsProbabilityMeasure (μ.bind κ) :=
      isProbabilityMeasure_bind κ.measurable.aemeasurable
        (.of_forall fun xs => isProbabilityMeasure_firstErrorlessRedKernel (Ufn a' h) a' xs)
    have hint_comp : Integrable A ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact Integrable.of_mem_Icc 0 1 hA_meas.aemeasurable (ae_of_all _ hA_bd)
    have hk := ProbabilityTheory.Kernel.integral_comp hint_comp
    rw [← Measure.comp_eq_comp_const_apply] at hk
    rw [integral_const_mul]; exact congrArg (w a' * ·) hk.symm
  · simp only [dite_eq_right h, mul_zero, integral_zero]

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14, without PPT
runtime bounds): given an invertible completion `Ufn` with leftmost column `a'` on coprime inputs
and any measurable `[0, 1]`-valued function `A`, `firstErrorlessReduceDist Ufn A` reduces
`k`-dimensional LWE to `(k + 1)`-dimensional first-is-errorless LWE with error at most
`∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1)`. -/
theorem firstErrorless_advantage_le_of_completion {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU_unit : ∀ a' h, IsUnit (Ufn a' h).det)
    (hU_col : ∀ a' h i, (Ufn a' h) i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) := by
  let w (a' : Fin (k + 1) → ZMod q) : ℝ := ((PMF.uniformOfFintype _ ) a').toReal
  have hsum_int (ν : (Fin (k + 1) → ZMod q) → Measure _) [∀ a', IsProbabilityMeasure (ν a')] :
      ∫ y, A y ∂(∑ a', (PMF.uniformOfFintype _ a') • ν a') = ∑ a', w a' * ∫ y, A y ∂(ν a') := by
    rw [integral_finsetSum_measure fun a' _ =>
      (Integrable.of_mem_Icc 0 1 hA_meas.aemeasurable (ae_of_all _ hA_bd)).smul_measure
        (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun a' _ => by rw [integral_smul_measure, smul_eq_mul]
  have _ (a' : Fin (k + 1) → ZMod q) := isProbabilityMeasure_firstErrorlessRealAvgAt m q φ a'
  have _ (a' : Fin (k + 1) → ZMod q) := isProbabilityMeasure_firstErrorlessUnifAt m q a'
  have hdiff_split :
      (∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
          ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)) =
        (∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
            ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)) +
          ∑ a' : Fin (k + 1) → ZMod q, if Nat.Coprime (vecGcd a') q then 0 else
            w a' * (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') -
              ∫ y, A y ∂(firstErrorlessUnifAt m q a')) := by
    rw [firstErrorlessRealAvg_eq_sum φ, firstErrorlessUnif_eq_sum, hsum_int, hsum_int,
      firstErrorlessReduceDist_integral Ufn _ hA_meas hA_bd,
      firstErrorlessReduceDist_integral Ufn _ hA_meas hA_bd,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h : Nat.Coprime (vecGcd a') q
    · simp only [dite_eq_left h, ite_eq_left h]
      rw [firstErrorless_cond_real_eq a' (Ufn a' h) (hU_unit a' h) (hU_col a' h) φ,
        firstErrorless_cond_unif_eq a' (Ufn a' h) (hU_unit a' h)]
      ring
    · simp [h, mul_sub]
  rw [hdiff_split]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  let d (a' : Fin (k + 1) → ZMod q) : ℝ :=
    w a' * (∫ y, A y ∂(firstErrorlessRealAvgAt m q φ a') - ∫ y, A y ∂(firstErrorlessUnifAt m q a'))
  calc |∑ a' : Fin (k + 1) → ZMod q, if Nat.Coprime (vecGcd a') q then 0 else d a'|
      ≤ ∑ a', |if Nat.Coprime (vecGcd a') q then 0 else d a'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a', if ¬ Nat.Coprime (vecGcd a') q then w a' else 0 := Finset.sum_le_sum fun a' _ => by
        by_cases h : Nat.Coprime (vecGcd a') q
        · simp [h]
        · rw [ite_eq_right h, ite_eq_left h, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_integral_sub_le_one _ _ hA_bd)
    _ = ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toOuterMeasure
          {a' | ¬ Nat.Coprime (vecGcd a') q}).toReal := by
        rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun a' _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _))]
        exact Finset.sum_congr rfl fun a' _ => by
          by_cases h : ¬ Nat.Coprime (vecGcd a') q <;> simp [h, w]
    _ ≤ ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) := badVec_prob_le_primeFactors (k + 1) q

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14, without PPT
runtime bounds; exponential tail with caller-supplied completion): advantage loss is at most
`(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2)` for arbitrary `k : ℕ` (the bound is `≥ 1`, hence trivial,
when `k = 0` (`2`) or `k = 1` (`1`), and nontrivial for `k ≥ 2`). -/
theorem firstErrorless_advantage_le_two_pow_of_completion {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU_unit : ∀ a' h, IsUnit (Ufn a' h).det)
    (hU_col : ∀ a' h i, (Ufn a' h) i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hle := abs_integral_sub_le_one
      (firstErrorlessRealAvg (0 + 1) m q φ) (firstErrorlessUnif (0 + 1) m q) hA_bd
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ) + 2) := by norm_num
    linarith [abs_nonneg (∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg 0 m q φ) -
      ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif 0 m q))]
  · exact (firstErrorless_advantage_le_of_completion Ufn hU_unit hU_col φ hA_meas hA_bd).trans
      (add_le_add le_rfl (sum_primeFactors_inv_pow_le (k + 1) q (by omega)))

/-- Exact `noncomputable` distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14,
without PPT runtime bounds): instantiating `firstErrorlessReduceDist` with
`exists_unitDet_firstCol_eq`. -/
theorem firstErrorless_advantage_le {k m q : ℕ} [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    let Ufn := fun a' h => Classical.choose (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ (k + 1) :=
  firstErrorless_advantage_le_of_completion _
    (fun a' h => (Classical.choose_spec (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)).1)
    (fun a' h => (Classical.choose_spec (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)).2)
    φ hA_meas hA_bd

/-- Exact `noncomputable` distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14,
without PPT runtime bounds): exponential tail form instantiating `firstErrorlessReduceDist` with
`exists_unitDet_firstCol_eq` for arbitrary `k : ℕ` (the bound is `≥ 1`, hence trivial, when
`k = 0` (`2`) or `k = 1` (`1`), and nontrivial for `k ≥ 2`). -/
theorem firstErrorless_advantage_le_two_pow {k m q : ℕ} [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ]
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) (hA_bd : ∀ y, A y ∈ Set.Icc 0 1) :
    let Ufn := fun a' h => Classical.choose (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)
    |∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
        ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)| ≤
      |∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
          ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)| +
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 2) :=
  firstErrorless_advantage_le_two_pow_of_completion _
    (fun a' h => (Classical.choose_spec (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)).1)
    (fun a' h => (Classical.choose_spec (exists_unitDet_firstCol_eq (Nat.succ_pos k) a' h)).2)
    φ hA_meas hA_bd

end FirstErrorlessLWE

end Cslib.Crypto.LWE.ExtendedLWE
