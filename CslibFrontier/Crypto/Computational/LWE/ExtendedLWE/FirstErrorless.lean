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
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Positivity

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

/-! ### 1. Non-coprime-gcd probability and tail bounds -/

section BadEventBounds

/-- Greatest common divisor of the canonical `ZMod.val` representatives of `a : Fin n → ZMod q`. -/
@[expose] def vecGcd {n q : ℕ} (a : Fin n → ZMod q) : ℕ :=
  Finset.univ.gcd fun i => (a i).val

private theorem not_coprime_vecGcd_iff {n q : ℕ} [NeZero q] (a : Fin n → ZMod q) :
    ¬ Nat.Coprime (vecGcd a) q ↔ ∃ p ∈ q.primeFactors, p ∣ vecGcd a := by
  simp only [Nat.mem_primeFactors, ne_eq, NeZero.ne q, not_false_eq_true, and_true]
  refine ⟨fun h => ?_, fun ⟨p, ⟨hp, hpq⟩, hpa⟩ hc => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpa hpq)⟩
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  exact ⟨p, ⟨hp, (Nat.dvd_gcd_iff.mp hpg).2⟩, (Nat.dvd_gcd_iff.mp hpg).1⟩

private theorem card_filter_dvd_vecGcd {n q p : ℕ} [NeZero q] (hp : p.Prime) (hpq : p ∣ q) :
    (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a).card = (q / p) ^ n := by
  have hlt {k : ℕ} (hk : k < q / p) : p * k < q :=
    (Nat.mul_lt_mul_of_pos_left hk hp.pos).trans_eq (Nat.mul_div_cancel' hpq)
  have h1 : (Finset.univ.filter fun x : ZMod q => p ∣ x.val).card = q / p := by
    rw [← Finset.card_range (q / p)]
    refine Finset.card_nbij' (fun x => x.val / p) (fun k => ((p * k : ℕ) : ZMod q))
      (fun x _ => Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul ((ZMod.val_lt x).trans_eq (Nat.mul_div_cancel' hpq).symm)))
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt (hlt (Finset.mem_range.mp hk))]
        exact dvd_mul_right p k⟩)
      (fun x hx => by
        dsimp only
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val])
      (fun k hk => by
        dsimp only
        rw [ZMod.val_natCast_of_lt (hlt (Finset.mem_range.mp hk)),
          Nat.mul_div_cancel_left k hp.pos])
  have hpi : (Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a) =
      Fintype.piFinset fun _ : Fin n => Finset.univ.filter fun x : ZMod q => p ∣ x.val := by
    ext a
    simp [vecGcd, Finset.dvd_gcd_iff]
  rw [hpi, Fintype.card_piFinset_const, h1]

/-- Under a uniform `a' : Fin n → ZMod q`, the probability that `vecGcd a'` is not coprime to `q`
is at most `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n`
(BLPRS13, Lemma 4.3 proof, pp. 13–14). -/
theorem badVec_prob_le_primeFactors (n q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
        {a : Fin n → ZMod q | ¬ Nat.Coprime (vecGcd a) q}).toReal ≤
      ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n := by
  classical
  have hcard : (Finset.univ.filter fun a : Fin n → ZMod q => ¬ Nat.Coprime (vecGcd a) q).card ≤
      ∑ p ∈ q.primeFactors, (q / p) ^ n :=
    (Finset.card_le_card (t := q.primeFactors.biUnion fun p =>
        Finset.univ.filter fun a : Fin n → ZMod q => p ∣ vecGcd a) fun a ha => by
      obtain ⟨p, hp, hpa⟩ := (not_coprime_vecGcd_iff a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩).trans
      (Finset.card_biUnion_le.trans_eq <| Finset.sum_congr rfl fun p hp =>
        card_filter_dvd_vecGcd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) n), Finset.sum_mul]
  refine (Nat.cast_le.mpr hcard).trans_eq ?_
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun p hp => by
    rw [Nat.cast_pow, ← mul_pow, inv_mul_eq_div,
      Nat.cast_div (Nat.dvd_of_mem_primeFactors hp)
        (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]

/-- Elementary tail bound for `2 ≤ n`: `∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ 2 ^ (-n + 2)`
(BLPRS13, p. 14). -/
theorem sum_primeFactors_inv_pow_le (n q : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ (-(n : ℤ) + 2) := by
  have hsub : q.primeFactors ⊆ (Finset.range q).image (fun j : ℕ => j + 2) := fun p hp => by
    obtain ⟨hpr, hdvd, hq0⟩ := Nat.mem_primeFactors.mp hp
    have h2 := hpr.two_le
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd
    exact Finset.mem_image.mpr ⟨p - 2, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹ ^ n
      ≤ ∑ j ∈ Finset.range q, ((j + 2 : ℕ) : ℝ)⁻¹ ^ n := by
        rw [← Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹ ^ n)
          fun _ _ _ _ h => Nat.add_right_cancel h]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (2 : ℝ)⁻¹ ^ (n - 2) * (1 - ((q + 1 : ℕ) : ℝ)⁻¹) := by
        have htel := Finset.sum_range_sub' (fun j => ((j + 1 : ℕ) : ℝ)⁻¹) q
        rw [Nat.cast_one, inv_one] at htel
        rw [← htel, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · gcongr
          exact_mod_cast Nat.le_add_left 2 j
        · rw [inv_sub_inv (by positivity) (by positivity), inv_pow, ← one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
    _ ≤ (2 : ℝ)⁻¹ ^ (n - 2) :=
        mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))
    _ = (2 : ℝ) ^ (-(n : ℤ) + 2) := by
        rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Nat.cast_sub hn]
        congr 1
        omega

end BadEventBounds

/-! ### 2. Matrix completion modulo `q` from a coprime-gcd vector -/

section ModularExtension

/-- Any vector `a' : Fin n → ZMod q` (`1 ≤ n`, `NeZero q`) whose coordinate gcd is coprime to `q`
extends to the leftmost column of an invertible matrix `U : Matrix (Fin n) (Fin n) (ZMod q)`
(BLPRS13, Lemma 4.3 proof, pp. 13–14). -/
theorem exists_unitDet_firstCol_eq {n q : ℕ} (hn : 1 ≤ n) [NeZero q] (a' : Fin n → ZMod q)
    (hcop : Nat.Coprime (vecGcd a') q) :
    ∃ U : Matrix (Fin n) (Fin n) (ZMod q), IsUnit U.det ∧ ∀ i : Fin n, U i ⟨0, hn⟩ = a' i := by
  by_cases hq1 : q = 1
  · subst hq1
    exact ⟨1, by simp, fun i => Subsingleton.elim _ _⟩
  have hr0 : vecGcd a' ≠ 0 := fun h0 => hq1 (by simpa [h0] using hcop)
  have hdvd (i : Fin n) : vecGcd a' ∣ (a' i).val := Finset.gcd_dvd (Finset.mem_univ i)
  have htop : Ideal.span (Set.range fun i : Fin n => (((a' i).val / vecGcd a' : ℕ) : ℤ)) = ⊤ := by
    obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal
      (Ideal.span (Set.range fun i : Fin n => (((a' i).val / vecGcd a' : ℕ) : ℤ)))
    have hgcd : d.natAbs * vecGcd a' ∣ vecGcd a' := Finset.dvd_gcd fun i _ => by
      have hmem : (((a' i).val / vecGcd a' : ℕ) : ℤ) ∈ ℤ ∙ d := hd ▸ Ideal.subset_span ⟨i, rfl⟩
      simpa [Nat.div_mul_cancel (hdvd i)] using
        Nat.mul_dvd_mul_right
          (Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr (Ideal.mem_span_singleton.mp hmem))) (vecGcd a')
    have hunit : d.natAbs = 1 := Nat.dvd_one.mp
      ((Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero hr0)).mp (by simpa using hgcd))
    rwa [hd, Ideal.span_singleton_eq_top, Int.isUnit_iff_natAbs_eq]
  obtain ⟨M, hM, hcol⟩ :=
    (Cslib.Matrix.SmithNormalForm.span_range_eq_top_iff_exists_gl_col hn _).mp htop
  let D : Matrix (Fin n) (Fin n) (ZMod q) :=
    Matrix.diagonal fun j : Fin n => if j = ⟨0, hn⟩ then (vecGcd a' : ZMod q) else 1
  refine ⟨M.map Int.cast * D, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, show D.det = (vecGcd a' : ZMod q) by simp [D, Matrix.det_diagonal],
      show (M.map Int.cast).det = (M.det : ZMod q) from ((Int.castRingHom (ZMod q)).map_det M).symm]
    exact (hM.map (Int.castRingHom (ZMod q))).mul ((ZMod.isUnit_iff_coprime _ q).mpr hcop)
  · simp only [D, Matrix.mul_diagonal, ↓reduceIte, Matrix.map_apply, hcol i]
    norm_cast
    rw [Nat.div_mul_cancel (hdvd i), ZMod.natCast_zmod_val]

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
      (p.1, ZMod.toAddCircle (p.1 ⬝ᵥ s) + p.2) := by
  fun_prop

instance isProbabilityMeasure_torusLWELaw {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    IsProbabilityMeasure (torusLWELaw q s φ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_torusLWE_map q s).aemeasurable).mpr
    inferInstance

/-- `torusLWELaw q s (torusGaussian β)` coincides identically with `torusLWEMeasure q s β`. -/
theorem torusLWELaw_torusGaussian_eq {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) (β : ℝ) :
    torusLWELaw q s (torusGaussian β) = torusLWEMeasure q s β := by
  unfold torusLWELaw torusLWEMeasure
  congr 1
  funext ⟨a, e⟩
  have hcast : a ⬝ᵥ s = (((∑ i, (a i).val * (s i).val : ℕ) : ℤ) : ZMod q) := by simp [dotProduct]
  dsimp only
  rw [hcast, ZMod.toAddCircle_intCast]
  push_cast
  rfl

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
        have hm := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩) :=
  Measurable.of_eval fun j => by split_ifs <;> fun_prop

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

private instance isProbabilityMeasure_firstErrorlessUnifAt {k : ℕ} (m q : ℕ) [NeZero q]
    (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessUnifAt m q a') := by
  have := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  have : IsProbabilityMeasure
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.map (fun s₀ => (a', ZMod.toAddCircle s₀))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  unfold firstErrorlessUnifAt
  infer_instance

private lemma measurable_of_discrete_measure {α β : Type} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (κ : α → Measure β) : Measurable κ :=
  Measure.measurable_of_measurable_coe _ fun _ _ => measurable_of_countable _

private lemma pmf_toMeasure_bind {α β : Type} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (p : PMF α) (κ : α → Measure β) :
    p.toMeasure.bind κ = ∑ a : α, p a • κ a := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_discrete_measure κ).aemeasurable,
    Cslib.Probability.PMF.lintegral_toMeasure_fintype p (f := fun a => κ a s)
      ((Measure.measurable_coe hs).comp (measurable_of_discrete_measure κ))]
  simp

private lemma prod_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {κ : α × β → Measure γ} (hκ : Measurable κ) :
    (μ.prod ν).bind κ = μ.bind fun a => ν.bind fun b => κ (a, b) := by
  rw [Measure.prod_eq_of_sfinite,
    Measure.bind_bind Measurable.map_prodMk_left.aemeasurable hκ.aemeasurable]
  exact Measure.bind_congr_right (.of_forall fun a =>
    Measure.bind_map measurable_prodMk_left.aemeasurable hκ.aemeasurable)

private lemma map_prod_eq_bind_dirac {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ) [SFinite ν]
    {g : α → β} (hg : Measurable g) :
    (μ.map g).prod ν = μ.bind fun a => (Measure.dirac (g a)).prod ν := by
  rw [Measure.prod_eq_of_sfinite,
    Measure.bind_map hg.aemeasurable Measurable.map_prodMk_left.aemeasurable]
  exact Measure.bind_congr_right (.of_forall fun a => (Measure.dirac_prod (g a)).symm)

private lemma uniform_prod_map_equiv {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ] (e : α × β ≃ γ) :
    ((PMF.uniformOfFintype α).toMeasure.prod (PMF.uniformOfFintype β).toMeasure).map e =
      (PMF.uniformOfFintype γ).toMeasure := by
  rw [← Cslib.Probability.PMF.toMeasure_bind_pair, Cslib.Probability.PMF.uniformOfFintype_prod,
    PMF.toMeasure_map _ _ (measurable_of_countable e),
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e]

private instance isProbabilityMeasure_firstErrorlessRealAvgAt {k : ℕ} (m q : ℕ) [NeZero q]
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (a' : Fin (k + 1) → ZMod q) :
    IsProbabilityMeasure (firstErrorlessRealAvgAt m q φ a') :=
  isProbabilityMeasure_bind (measurable_of_discrete_measure _).aemeasurable
    (.of_forall fun _ => inferInstance)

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
  refine (measurable_const.prodMk
      ((measurable_of_countable (ZMod.toAddCircle : ZMod q → UnitAddCircle)).comp
        (measurable_fst.comp measurable_fst))).prodMk
    (Measurable.of_eval fun i => ?_)
  have hp2 : Measurable fun p : (ZMod q × (Fin m → ZMod q)) ×
      (Fin m → (Fin k → ZMod q) × UnitAddCircle) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((measurable_of_countable fun x : (ZMod q × (Fin m → ZMod q)) × (Fin k → ZMod q) =>
      U *ᵥ Fin.cons (x.1.2 i) x.2).comp (measurable_fst.prodMk (measurable_fst.comp hp2))).prodMk
    ((measurable_snd.comp hp2).add ((measurable_of_countable fun sd : ZMod q × (Fin m → ZMod q) =>
      ZMod.toAddCircle (sd.1 * sd.2 i)).comp measurable_fst))

private theorem measurable_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    Measurable (firstErrorlessRedKernel U a' (k := k) (m := m)) :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    have hmt (xs) : Measurable fun sd : ZMod q × (Fin m → ZMod q) =>
        firstErrorlessTransform U a' sd.1 sd.2 xs :=
      (measurable_firstErrorlessTransform U a').comp (measurable_id.prodMk measurable_const)
    simp_rw [firstErrorlessRedKernel, Measure.map_apply (hmt _) hs]
    exact measurable_measure_prodMk_right ((measurable_firstErrorlessTransform U a') hs)

private instance isProbabilityMeasure_firstErrorlessRedKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q)
    (xs : Fin m → (Fin k → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (firstErrorlessRedKernel U a' xs) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_firstErrorlessTransform U a').comp
      (measurable_id.prodMk measurable_const)).aemeasurable).mpr inferInstance

private def prodMulEquiv {k q : ℕ} (M M_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) :
    (ZMod q × (Fin k → ZMod q)) ≃ (Fin (k + 1) → ZMod q) :=
  (Fin.consEquiv fun _ : Fin (k + 1) => ZMod q).trans
    { toFun := (M *ᵥ ·)
      invFun := (M_inv *ᵥ ·)
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] }

private lemma measurable_singleTransform {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (s₀ : ZMod q) :
    Measurable fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
      (U *ᵥ Fin.cons p.1 p.2.1, p.2.2 + ZMod.toAddCircle (s₀ * p.1)) :=
  ((measurable_of_countable fun x : ZMod q × (Fin k → ZMod q) => U *ᵥ Fin.cons x.1 x.2).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_snd).add
      ((measurable_of_countable fun d : ZMod q => ZMod.toAddCircle (s₀ * d)).comp measurable_fst))

private lemma torusLWELaw_volume {n : ℕ} (q : ℕ) [NeZero q] (s : Fin n → ZMod q) :
    torusLWELaw q s (volume : Measure UnitAddCircle) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle) := by
  have := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  rw [torusLWELaw, Measure.map_prod_eq_bind _ _ (measurable_torusLWE_map q s),
    Measure.prod_eq_of_sfinite]
  refine Measure.bind_congr_right (.of_forall fun a => ?_)
  dsimp only
  rw [show (fun x : UnitAddCircle => (a, ZMod.toAddCircle (a ⬝ᵥ s) + x)) =
      Prod.mk a ∘ (ZMod.toAddCircle (a ⬝ᵥ s) + ·) from rfl,
    ← Measure.map_map measurable_prodMk_left (measurable_const_add _),
    (measurePreserving_add_left (volume : Measure UnitAddCircle) _).map_eq]

private lemma transpose_mulVec_invTranspose {n q : ℕ}
    (U : Matrix (Fin n) (Fin n) (ZMod q)) (hU : IsUnit U.det) (v : Fin n → ZMod q) :
    Uᵀ *ᵥ (U⁻¹ᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma singleTransform_real {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] (s₀ : ZMod q) (s : Fin k → ZMod q)
    (s' : Fin (k + 1) → ZMod q) (hs' : Uᵀ *ᵥ s' = Fin.cons s₀ s) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod (torusLWELaw q s φ)).map
      (fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
        (U *ᵥ Fin.cons p.1 p.2.1, p.2.2 + ZMod.toAddCircle (s₀ * p.1))) =
      torusLWELaw q s' φ := by
  let e := prodMulEquiv U U⁻¹ (Matrix.nonsing_inv_mul U hU) (Matrix.mul_nonsing_inv U hU)
  have hm_step : Measurable fun x : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
      (U *ᵥ Fin.cons x.1 x.2.1,
        ZMod.toAddCircle (x.2.1 ⬝ᵥ s) + x.2.2 + ZMod.toAddCircle (s₀ * x.1)) :=
    (measurable_singleTransform U s₀).comp (measurable_id.prodMap (measurable_torusLWE_map q s))
  rw [torusLWELaw, torusLWELaw, ← uniform_prod_map_equiv e,
    Measure.map_map_prod_left _ _ (measurable_of_countable e) (measurable_torusLWE_map q s'),
    Measure.map_map_prod_right _ _ (measurable_torusLWE_map q s) (measurable_singleTransform U s₀),
    ← Measure.prodAssoc_prod]
  dsimp only
  rw [Measure.map_map hm_step MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext ⟨⟨d, a⟩, x⟩
  refine Prod.ext rfl ?_
  change ZMod.toAddCircle (a ⬝ᵥ s) + x + ZMod.toAddCircle (s₀ * d) = _
  rw [add_right_comm, ← map_add]
  congr 2
  rw [show e (d, a) ⬝ᵥ s' = Fin.cons d a ⬝ᵥ (Uᵀ *ᵥ s') from by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rfl,
    hs', dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_comm, mul_comm]

private lemma singleTransform_unif {k q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (hU : IsUnit U.det) (s₀ : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
      ((PMF.uniformOfFintype (Fin k → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle))).map
      (fun p : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
        (U *ᵥ Fin.cons p.1 p.2.1, p.2.2 + ZMod.toAddCircle (s₀ * p.1))) =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod
        (volume : Measure UnitAddCircle) := by
  have := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  simpa only [torusLWELaw_volume] using
    singleTransform_real U hU volume s₀ 0 (U⁻¹ᵀ *ᵥ Fin.cons s₀ 0)
      (transpose_mulVec_invTranspose U hU _)

private theorem bind_redKernel_eq_bind {k m q : ℕ} [NeZero q]
    (μ : Measure (Fin m → (Fin k → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    μ.bind (firstErrorlessRedKernel U a') =
      (PMF.uniformOfFintype (ZMod q)).toMeasure.bind fun s₀ =>
        ((PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure.prod μ).map
          fun p => firstErrorlessTransform U a' s₀ p.fst p.snd := by
  have hm : Measurable fun p : (Fin m → (Fin k → ZMod q) × UnitAddCircle) ×
      (ZMod q × (Fin m → ZMod q)) => firstErrorlessTransform U a' p.2.1 p.2.2 p.1 :=
    (measurable_firstErrorlessTransform (k := k) (m := m) U a').comp measurable_swap
  change μ.bind (fun xs => firstErrorlessRedKernel U a' xs) = _
  simp_rw [firstErrorlessRedKernel]
  rw [← Measure.map_prod_eq_bind _ _ hm, ← Measure.prod_swap,
    Measure.map_map hm measurable_swap,
    ← (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm.map_eq,
    Measure.map_map (hm.comp measurable_swap) MeasurableEquiv.prodAssoc.symm.measurable]
  exact Measure.map_prod_eq_bind _ _
    ((hm.comp measurable_swap).comp MeasurableEquiv.prodAssoc.symm.measurable)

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
  let f : ZMod q × ((Fin k → ZMod q) × UnitAddCircle) → (Fin (k + 1) → ZMod q) × UnitAddCircle :=
    fun p => (U *ᵥ Fin.cons p.fst p.snd.1, p.snd.2 + ZMod.toAddCircle (s₀ * p.fst))
  have hf : Measurable f := measurable_singleTransform U s₀
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ZMod q)
    ((Fin k → ZMod q) × UnitAddCircle) (Fin m)
  have hm_f : Measurable fun x : Fin m → ZMod q × ((Fin k → ZMod q) × UnitAddCircle) =>
      fun i => f (x i) := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hcomp : (fun p : (Fin m → ZMod q) × (Fin m → (Fin k → ZMod q) × UnitAddCircle) =>
        firstErrorlessTransform U a' s₀ p.1 p.2) =
      (Prod.mk (a', ZMod.toAddCircle s₀) ∘ fun x i => f (x i)) ∘ e.symm := rfl
  rw [hcomp, ← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.toMeasure_pi,
    ← Measure.map_map (measurable_prodMk_left.comp hm_f) e.symm.measurable,
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin m) _ _).symm.map_eq,
    ← Measure.map_map measurable_prodMk_left hm_f,
    Measure.pi_map_pi fun _ => hf.aemeasurable, Measure.dirac_prod]
  exact congrArg (Measure.map _) (congrArg Measure.pi (funext fun _ => hsingle))

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14; uniform case
conditioned on invertible `U`): pushing `lweUnif k m q` through `firstErrorlessRedKernel U a'`
gives `firstErrorlessUnifAt m q a'` identically. -/
theorem firstErrorless_cond_unif_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) :
    (lweUnif k m q).bind (firstErrorlessRedKernel U a') = firstErrorlessUnifAt m q a' := by
  have := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  rw [bind_redKernel_eq_bind, firstErrorlessUnifAt,
    map_prod_eq_bind_dirac _ _ (measurable_of_countable _)]
  exact Measure.bind_congr_right (.of_forall fun s₀ =>
    map_firstErrorlessTransform_pi a' U s₀ _ _ (singleTransform_unif U hU s₀))

/-- Exact distributional step toward `#16720` (after BLPRS13 Lemma 4.3, pp. 13–14; real case
conditioned on coprime `a'`): pushing `lweRealAvg k m q φ` through `firstErrorlessRedKernel U a'`
gives `firstErrorlessRealAvgAt m q φ a'` identically when column `0` of `U` equals `a'`. -/
theorem firstErrorless_cond_real_eq {k m q : ℕ} [NeZero q]
    (a' : Fin (k + 1) → ZMod q) (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    (hU : IsUnit U.det) (hcol : ∀ i : Fin (k + 1), U i 0 = a' i)
    (φ : Measure UnitAddCircle) [IsProbabilityMeasure φ] :
    (lweRealAvg k m q φ).bind (firstErrorlessRedKernel U a') =
      firstErrorlessRealAvgAt m q φ a' := by
  let e := (Equiv.prodComm _ _).trans (prodMulEquiv U⁻¹ᵀ Uᵀ
    (by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU, Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hU, Matrix.transpose_one]))
  let κ (s' : Fin (k + 1) → ZMod q) :=
    (Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
      (Measure.pi fun _ : Fin m => torusLWELaw q s' φ)
  rw [lweRealAvg, Measure.bind_bind (measurable_of_discrete_measure _).aemeasurable
      (measurable_firstErrorlessRedKernel U a').aemeasurable,
    firstErrorlessRealAvgAt, ← uniform_prod_map_equiv e,
    Measure.bind_map (measurable_of_countable e).aemeasurable
      (measurable_of_discrete_measure κ).aemeasurable,
    prod_bind _ _ (measurable_of_discrete_measure _)]
  refine Measure.bind_congr_right (.of_forall fun s => ?_)
  dsimp only
  rw [bind_redKernel_eq_bind]
  refine Measure.bind_congr_right (.of_forall fun s₀ => ?_)
  have hs' : Uᵀ *ᵥ e (s, s₀) = Fin.cons s₀ s := transpose_mulVec_invTranspose U hU _
  have hadot : a' ⬝ᵥ e (s, s₀) = s₀ := by
    rw [show a' = Uᵀ 0 from funext fun i => (hcol i).symm,
      show Uᵀ 0 ⬝ᵥ e (s, s₀) = (Uᵀ *ᵥ e (s, s₀)) 0 from rfl, hs', Fin.cons_zero]
  simpa only [κ, hadot] using
    map_firstErrorlessTransform_pi a' U s₀ _ _ (singleTransform_real U hU φ s₀ s _ hs')

private theorem firstErrorlessUnif_eq_bind {k m q : ℕ} [NeZero q] :
    firstErrorlessUnif (k + 1) m q =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.bind
        (firstErrorlessUnifAt m q) := by
  have := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  let νm := Measure.pi fun _ : Fin m =>
    (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.prod (volume : Measure UnitAddCircle)
  change (firstErrorlessFirstUnif (k + 1) q).prod νm = _
  rw [firstErrorlessFirstUnif, Measure.prod_eq_of_sfinite,
    prod_bind _ _ Measurable.map_prodMk_left]
  refine Measure.bind_congr_right (.of_forall fun a' => ?_)
  dsimp only
  rw [firstErrorlessUnifAt, Measure.prod_eq_of_sfinite,
    Measure.bind_map (measurable_of_countable _).aemeasurable
      Measurable.map_prodMk_left.aemeasurable,
    Measure.bind_map (measurable_of_countable _).aemeasurable
      (g := fun y => Measure.map (Prod.mk (a', y)) νm)
      (Measurable.map_prodMk_left.comp measurable_prodMk_left).aemeasurable]

private theorem firstErrorlessRealAvg_eq_bind {k m q : ℕ} [NeZero q] (φ : Measure UnitAddCircle)
    [IsProbabilityMeasure φ] :
    firstErrorlessRealAvg (k + 1) m q φ =
      (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.bind
        (firstErrorlessRealAvgAt m q φ) := by
  have hreal (s' : Fin (k + 1) → ZMod q) :
      firstErrorlessReal m q s' φ =
        (PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toMeasure.bind fun a' =>
          (Measure.dirac (a', ZMod.toAddCircle (a' ⬝ᵥ s'))).prod
            (Measure.pi fun _ : Fin m => torusLWELaw q s' φ) := by
    rw [firstErrorlessReal, torusLWELaw, Measure.prod_dirac,
      Measure.map_map (measurable_torusLWE_map q s') measurable_prodMk_right]
    simpa only [Function.comp_def, add_zero] using
      map_prod_eq_bind_dirac _ _ (measurable_of_countable fun a' : Fin (k + 1) → ZMod q =>
        (a', ZMod.toAddCircle (a' ⬝ᵥ s')))
  unfold firstErrorlessRealAvg firstErrorlessRealAvgAt
  simp_rw [hreal, pmf_toMeasure_bind, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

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

private noncomputable def redKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    ProbabilityTheory.Kernel (Fin m → (Fin k → ZMod q) × UnitAddCircle)
      (((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
        (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle)) :=
  ⟨firstErrorlessRedKernel U a', measurable_firstErrorlessRedKernel U a'⟩

private instance isMarkovKernel_redKernel {k m q : ℕ} [NeZero q]
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q)) (a' : Fin (k + 1) → ZMod q) :
    IsMarkovKernel (redKernel (m := m) U a') :=
  ⟨isProbabilityMeasure_firstErrorlessRedKernel U a'⟩

/-- `firstErrorlessReduceDist Ufn A` is measurable whenever `A` is measurable. -/
theorem measurable_firstErrorlessReduceDist {k m q : ℕ} [NeZero q]
    (Ufn : ∀ a' : Fin (k + 1) → ZMod q, Nat.Coprime (vecGcd a') q →
      Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod q))
    {A : ((Fin (k + 1) → ZMod q) × UnitAddCircle) ×
      (Fin m → (Fin (k + 1) → ZMod q) × UnitAddCircle) → ℝ}
    (hA_meas : Measurable A) :
    Measurable (firstErrorlessReduceDist Ufn A) :=
  Finset.measurable_sum Finset.univ fun a' _ => Measurable.mul measurable_const <| by
    split_ifs with h
    · exact (hA_meas.stronglyMeasurable.integral_kernel (κ := redKernel (Ufn a' h) a')).measurable
    · exact measurable_const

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
    split_ifs with h
    · exact Cslib.ForMathlib.MeasureTheory.integral_mem_Icc _ hA_bd
    · norm_num
  refine ⟨Finset.sum_nonneg fun a' _ => mul_nonneg ENNReal.toReal_nonneg (hterm a').1,
    (Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (hterm a').2
      ENNReal.toReal_nonneg).trans_eq ?_⟩
  simpa only [mul_one] using
    Cslib.Probability.PMF.sum_toReal (PMF.uniformOfFintype (Fin (k + 1) → ZMod q))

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
  unfold firstErrorlessReduceDist
  rw [integral_finsetSum Finset.univ fun a' _ => by
    split_ifs with h
    · exact (Integrable.of_mem_Icc 0 1
        (hA_meas.stronglyMeasurable.integral_kernel
          (κ := redKernel (Ufn a' h) a')).measurable.aemeasurable
        (.of_forall fun xs => Cslib.ForMathlib.MeasureTheory.integral_mem_Icc
          (redKernel (Ufn a' h) a' xs) hA_bd)).const_mul _
    · simp only [mul_zero]
      exact integrable_zero _ _ _]
  refine Finset.sum_congr rfl fun a' _ => ?_
  split_ifs with h
  · have hk := ProbabilityTheory.Kernel.integral_comp (a := ())
      (η := redKernel (m := m) (Ufn a' h) a')
      (κ := ProbabilityTheory.Kernel.const Unit μ)
      (Integrable.of_mem_Icc 0 1 hA_meas.aemeasurable (.of_forall hA_bd))
    rw [← Measure.comp_eq_comp_const_apply] at hk
    rw [integral_const_mul]
    exact congrArg _ hk.symm
  · simp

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
  let w (a' : Fin (k + 1) → ZMod q) : ℝ := ((PMF.uniformOfFintype _) a').toReal
  have hbind_int (ν : (Fin (k + 1) → ZMod q) → Measure _) [∀ a', IsProbabilityMeasure (ν a')] :
      ∫ y, A y ∂((PMF.uniformOfFintype _).toMeasure.bind ν) = ∑ a', w a' * ∫ y, A y ∂(ν a') := by
    rw [pmf_toMeasure_bind, integral_finsetSum_measure fun a' _ =>
      (Integrable.of_mem_Icc 0 1 hA_meas.aemeasurable (.of_forall hA_bd)).smul_measure
        (PMF.apply_ne_top _ _)]
    simp [integral_smul_measure, w]
  let L := ∫ y, A y ∂(firstErrorlessRealAvg (k + 1) m q φ) -
    ∫ y, A y ∂(firstErrorlessUnif (k + 1) m q)
  let R := ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg k m q φ) -
    ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif k m q)
  refine (show |L| ≤ |R| + |L - R| by
    simpa [add_sub_cancel] using abs_add_le R (L - R)).trans (add_le_add le_rfl ?_)
  dsimp only [L, R]
  rw [firstErrorlessRealAvg_eq_bind φ, firstErrorlessUnif_eq_bind, hbind_int, hbind_int,
    firstErrorlessReduceDist_integral Ufn _ hA_meas hA_bd,
    firstErrorlessReduceDist_integral Ufn _ hA_meas hA_bd,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc |∑ a', _| ≤ ∑ a', |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a', if ¬ Nat.Coprime (vecGcd a') q then w a' else 0 := Finset.sum_le_sum fun a' _ => by
        split_ifs with h
        · rw [firstErrorless_cond_real_eq a' (Ufn a' h) (hU_unit a' h) (hU_col a' h) φ,
            firstErrorless_cond_unif_eq a' (Ufn a' h) (hU_unit a' h)]
          simp [w]
        · simp only [w, mul_zero, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_integral_sub_le_one _ _ hA_bd)
    _ = ((PMF.uniformOfFintype (Fin (k + 1) → ZMod q)).toOuterMeasure
          {a' | ¬ Nat.Coprime (vecGcd a') q}).toReal := by
        classical
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ← Finset.sum_filter]
        simp [w, PMF.uniformOfFintype_apply, div_eq_mul_inv]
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
  · have := abs_integral_sub_le_one (firstErrorlessRealAvg 1 m q φ) (firstErrorlessUnif 1 m q) hA_bd
    linarith [abs_nonneg (∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweRealAvg 0 m q φ) -
      ∫ xs, firstErrorlessReduceDist Ufn A xs ∂(lweUnif 0 m q)),
      show (1 : ℝ) ≤ (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ) + 2) by norm_num]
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
