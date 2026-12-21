/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Distributions.Binomial
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.PMFSwap

/-!
# Poisson-binomial distributions

The Poisson-binomial distribution `Cslib.Probability.PMF.poissonBinomial ps` is the law of the
sum of independent Bernoulli random variables with success probabilities `ps : List unitInterval`.

## Main definitions

* `Cslib.Probability.PMF.poissonBinomial`: the Poisson-binomial `PMF ℕ` for a parameter list
  `ps : List unitInterval`.

## Main results

* `Cslib.Probability.PMF.poissonBinomial_cons_zero`,
  `Cslib.Probability.PMF.poissonBinomial_cons_succ`: Pascal recurrence for `poissonBinomial`.
* `Cslib.Probability.PMF.poissonBinomial_append`: convolution identity under list concatenation.
* `Cslib.Probability.PMF.poissonBinomial_perm`: permutation invariance of the parameter list.
* `Cslib.Probability.PMF.poissonBinomial_eq_map_pi`: equivalence with the sum of independent
  `Cslib.Probability.PMF.coin` trials.
* `Cslib.Probability.PMF.toMeasure_poissonBinomial_replicate`: specialization on
  `List.replicate n p` to Mathlib's `ProbabilityTheory.binomial n p`.
* `Cslib.Probability.PMF.tsum_mul_poissonBinomial`: expectation of `poissonBinomial ps`.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory
open scoped BigOperators ENNReal unitInterval

/-- The Poisson-binomial distribution on `ℕ` for independent Bernoulli trials with success
probabilities `ps : List I`. -/
@[expose]
noncomputable def poissonBinomial : List I → PMF ℕ
  | [] => PMF.pure 0
  | p :: ps => (coin p).bind fun b => (poissonBinomial ps).map fun k => if b then k + 1 else k

@[simp]
theorem poissonBinomial_nil : poissonBinomial [] = PMF.pure 0 :=
  rfl

theorem poissonBinomial_cons (p : I) (ps : List I) :
    poissonBinomial (p :: ps) =
      (coin p).bind fun b => (poissonBinomial ps).map fun k => if b then k + 1 else k :=
  rfl

/-- Probability mass of `0` under `poissonBinomial (p :: ps)`. -/
theorem poissonBinomial_cons_zero (p : I) (ps : List I) :
    poissonBinomial (p :: ps) 0 = ENNReal.ofReal (1 - (p : ℝ)) * poissonBinomial ps 0 := by
  simp only [poissonBinomial_cons, bind_bool_apply, ↓reduceIte, Bool.false_eq_true, coin_apply,
    map_apply_eq_zero_of_forall_ne _ fun _ _ => Nat.succ_ne_zero _,
    show (poissonBinomial ps).map (fun k => k) = poissonBinomial ps from PMF.map_id _,
    mul_zero, zero_add]

/-- Probability mass of `k + 1` under `poissonBinomial (p :: ps)`. -/
theorem poissonBinomial_cons_succ (p : I) (ps : List I) (k : ℕ) :
    poissonBinomial (p :: ps) (k + 1) =
      ENNReal.ofReal (1 - (p : ℝ)) * poissonBinomial ps (k + 1) +
        ENNReal.ofReal (p : ℝ) * poissonBinomial ps k := by
  simp only [poissonBinomial_cons, bind_bool_apply, ↓reduceIte, Bool.false_eq_true, coin_apply,
    map_apply_of_injective _ Nat.succ_injective k,
    show (poissonBinomial ps).map (fun k => k) = poissonBinomial ps from PMF.map_id _, add_comm]

/-- Real-valued probability mass of `0` under `poissonBinomial (p :: ps)`. -/
theorem poissonBinomial_cons_zero_toReal (p : I) (ps : List I) :
    (poissonBinomial (p :: ps) 0).toReal = (1 - (p : ℝ)) * (poissonBinomial ps 0).toReal := by
  rw [poissonBinomial_cons_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

/-- Real-valued probability mass of `k + 1` under `poissonBinomial (p :: ps)`. -/
theorem poissonBinomial_cons_succ_toReal (p : I) (ps : List I) (k : ℕ) :
    (poissonBinomial (p :: ps) (k + 1)).toReal =
      (1 - (p : ℝ)) * (poissonBinomial ps (k + 1)).toReal +
        (p : ℝ) * (poissonBinomial ps k).toReal := by
  simp only [poissonBinomial_cons_succ, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
    ENNReal.toReal_ofReal p.property.1]

/-- Any value in the support of `poissonBinomial ps` is at most `ps.length`. -/
theorem mem_support_poissonBinomial_le {ps : List I} {k : ℕ}
    (hk : k ∈ (poissonBinomial ps).support) :
    k ≤ ps.length := by
  induction ps generalizing k with
  | nil => simp_all
  | cons p ps ih =>
    simp only [poissonBinomial_cons, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨b, -, m, hm, rfl⟩ := hk
    have := ih hm
    cases b <;> simp <;> omega

/-- `poissonBinomial ps k = 0` whenever `ps.length < k`. -/
theorem poissonBinomial_eq_zero_of_lt {ps : List I} {k : ℕ} (hk : ps.length < k) :
    poissonBinomial ps k = 0 := by
  by_contra hne
  exact absurd (mem_support_poissonBinomial_le hne) (not_le.mpr hk)

/-- Appending parameter lists corresponds to convolving their Poisson-binomial laws. -/
theorem poissonBinomial_append (ps qs : List I) :
    poissonBinomial (ps ++ qs) =
      (poissonBinomial ps).bind fun a => (poissonBinomial qs).map fun b => a + b := by
  induction ps with
  | nil =>
    simp only [List.nil_append, poissonBinomial_nil, PMF.pure_bind, Nat.zero_add]
    exact (PMF.map_id (poissonBinomial qs)).symm
  | cons p ps ih =>
    simp only [List.cons_append, poissonBinomial_cons, ih]
    pmf_swap with b a c
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_comm]

/-- Reordering the trial probabilities does not change `poissonBinomial`. -/
theorem poissonBinomial_perm {ps qs : List I} (h : ps.Perm qs) :
    poissonBinomial ps = poissonBinomial qs := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [poissonBinomial_cons, ih]
  | swap p q ps =>
    simp only [poissonBinomial_cons]
    pmf_swap with b₂ b₁ k
    cases b₁ <;> cases b₂ <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Equivalence between `poissonBinomial ps` and the sum of independent `coin` indicators. -/
theorem poissonBinomial_eq_map_pi (ps : List I) :
    poissonBinomial ps =
      (pi fun i : Fin ps.length => coin ps[i]).map
        (fun f => ∑ i : Fin ps.length, if f i then 1 else 0) := by
  induction ps with
  | nil =>
    simp only [poissonBinomial_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact (PMF.map_const _ 0).symm
  | cons p ps ih =>
    dsimp only [List.length_cons]
    rw [poissonBinomial_cons, ih,
      pi_fin_succ_dep (fun i : Fin (ps.length + 1) => coin (p :: ps)[i]), PMF.map_bind]
    refine congrArg _ (funext fun b => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun g => ?_)
    simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    cases b <;> simp [add_comm]

/-- Real-valued probability mass function of `poissonBinomial (List.replicate n p)`. -/
theorem poissonBinomial_replicate_apply_toReal (n k : ℕ) (p : I) :
    (poissonBinomial (List.replicate n p) k).toReal =
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [List.replicate_succ, poissonBinomial_cons_zero_toReal, ih 0]
      simp [pow_succ']
    | succ k =>
      rw [List.replicate_succ, poissonBinomial_cons_succ_toReal, ih (k + 1), ih k,
        Nat.choose_succ_succ', Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      by_cases hkn : k + 1 ≤ n
      · rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, pow_succ]
        ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), show n - k = 0 by omega, pow_succ]
        ring

/-- Singletons under `poissonBinomial (List.replicate n p)` equal Mathlib's
`ProbabilityTheory.binomial n p`. -/
theorem poissonBinomial_replicate_apply (n k : ℕ) (p : I) :
    poissonBinomial (List.replicate n p) k = ProbabilityTheory.binomial n p {k} := by
  rw [ProbabilityTheory.binomial_singleton, ← poissonBinomial_replicate_apply_toReal,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- On `List.replicate n p`, `poissonBinomial` induces Mathlib's
`ProbabilityTheory.binomial n p`. -/
theorem toMeasure_poissonBinomial_replicate (n : ℕ) (p : I) :
    (poissonBinomial (List.replicate n p)).toMeasure = ProbabilityTheory.binomial n p := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    poissonBinomial_replicate_apply]

/-- Expectation series identity for `poissonBinomial ps`. -/
theorem tsum_mul_poissonBinomial (ps : List I) :
    ∑' k : ℕ, (k : ℝ) * (poissonBinomial ps k).toReal = (ps.map fun p : I => (p : ℝ)).sum := by
  simp_rw [mul_comm (_ : ℝ) (poissonBinomial ps _).toReal, poissonBinomial_eq_map_pi]
  refine (tsum_toReal_map_mul_natCast _ _ id).trans ?_
  simp_rw [id, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (sum_pi_mul_sum (fun i : Fin ps.length => coin ps[i])
    fun _ b => if b then 1 else 0).trans ?_
  simp [coin_apply_toReal, Fin.sum_univ_fun_getElem]

/-- Finite-range expectation identity for `poissonBinomial ps`. -/
theorem sum_mul_poissonBinomial (ps : List I) :
    ∑ k ∈ Finset.range (ps.length + 1), (k : ℝ) * (poissonBinomial ps k).toReal =
      (ps.map fun p : I => (p : ℝ)).sum := by
  rw [← tsum_mul_poissonBinomial, tsum_eq_sum]
  intro k hk
  rw [poissonBinomial_eq_zero_of_lt (by simpa using hk), ENNReal.toReal_zero, mul_zero]

end Cslib.Probability.PMF
