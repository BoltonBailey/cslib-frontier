/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore.HashPuzzle

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.EntropyExtraction
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.ProductConditioning.SideInformation
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Fixed-`k` Conditioned-KL Distributional-to-Weak OWPuzz Reduction

This module formalizes the fixed-hash-length core of the probability-level distributional-to-weak
one-way puzzle reduction (`Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`):
given any puzzle breaker `B` for `hashWeakOWPuzz S m kMax γ Δ` and a fixed hash length
`k : Fin (kMax + 1)`, the black-box inverter `fixedKInverter hm S k B` plants the challenge `p*`
at a uniform coordinate `j* ~ Fin m`, feeds a **uniform** digest `z ~ BitString k.val` with zero
calls to `Ver`, runs `B`, and outputs coordinate `j*`.

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.fixedKInverter`: fixed-`k`, zero-verifier-call black-box
  distributional inverter.
* `Cslib.Crypto.Quantum.Microcrypt.hashLhlError`: leftover-hash-lemma statistical distance bound
  between real hashed digests and uniform `k`-bit digests (`0` when `k = 0`).

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.distOWPuzz_to_weakOWPuzz_fixedK`: non-asymptotic TV-error
  bound for `fixedKInverter` via conditioned KL divergence, product-reference KL superadditivity
  plus coordinatewise Pinsker, and the leftover hash lemma.

## Implementation notes

* The proof is organized in four layers:
  1. Condition on the acceptance event `Eacc` for fixed `(p⃗, rows)` when uniform-digest failure
     `epsU ≤ 1 / 2`, bounding the filtered marginal's KL divergence against `condProd S ps` via the
     pointwise mass domination `Q̃(a) ≤ 2^{-k} / (1 - epsU)` and the typicality lower bound.
  2. Apply product-reference KL superadditivity and coordinatewise Pinsker
     (`PMF.sum_sq_dist_map_le`) with Cauchy–Schwarz to bound the average coordinate TV distance.
  3. Couple the coordinate-planted `fixedKInverter` to the average over `m` i.i.d. base puzzles
     (`PMF.pi_bind_update_pair`).
  4. Replace the uniform-digest failure expectation by `hashPuzzleFailAt + hashLhlError` via the
     leftover hash lemma (with an exact `0`-distance subsingleton shortcut at `k = 0`) and apply
     Jensen's inequality to `√(epsU / m)`.

## References

* [K.-M. Chung, E. Goldin, M. Gray, *On Central Primitives for Quantum Cryptography with
  Classical Communication*][ChungGoldinGray2024], Section 10.2 (`arXiv:2402.17715v2`).
* [R. Impagliazzo, M. Luby, *One-Way Functions are Essential for Complexity Based
  Cryptography*][ImpagliazzoLuby1989].
-/

set_option autoImplicit false

open Finset
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Quantum.Microcrypt

open Cslib Cslib.Probability

public section

/-- Fixed-`k` black-box distributional inverter: plant challenge `pStar` at a uniform coordinate
`jStar ~ Fin m`, draw the remaining `m - 1` puzzles from `S.map Prod.fst`, draw uniform `rows`
and **uniform** `z ~ BitString k.val` (zero `Ver` calls), run `B`, and output coordinate `jStar`. -/
@[expose] noncomputable def fixedKInverter {P : Type*} [Fintype P] {m kMax : ℕ}
    (hm : 0 < m) (S : PMF (P × Bool)) (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m)) (pStar : P) : PMF Bool :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
    (PMF.pi (Function.update (fun _ : Fin m => S.map Prod.fst) jStar (PMF.pure pStar))).bind
      fun ps =>
        (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
          (PMF.uniformOfFintype (BitString k.val)).bind fun z =>
            (B ⟨ps, k, rows, z⟩).map fun a' => a' jStar

/-- Leftover-hash-lemma statistical distance bound between real hashed digests and uniform `k`-bit
digests (`0` unconditionally when `k = 0`). -/
noncomputable abbrev hashLhlError {P : Type*} [Fintype P]
    (S : PMF (P × Bool)) (m kMax : ℕ) (γ Δ : ℝ) (k : Fin (kMax + 1)) : ℝ :=
  if k.val = 0 then 0 else
    2 * puzzleCompletenessError (hashWeakOWPuzz S m kMax γ Δ) +
      Real.sqrt ((2 : ℝ) ^ k.val *
        (2 * (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ)))) / 2

/-! ### Section 1: Conditioned KL Divergence and Coordinatewise Pinsker -/

section ConditionedKL

variable {P : Type*} [Fintype P] {m kMax : ℕ}

/-- Joint distribution of `(z, B(p⃗, k, rows, z))` for uniform `z ~ BitString k.val`. -/
private noncomputable abbrev unifDigestJoint (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) :
    PMF (BitString k.val × BitString m) :=
  (PMF.uniformOfFintype (BitString k.val)).bind fun z => (B ⟨ps, k, rows, z⟩).map (z, ·)

/-- Marginal output distribution of `B(p⃗, k, rows, z)` for uniform `z ~ BitString k.val`. -/
private noncomputable abbrev unifDigestOutput (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) :
    PMF (BitString m) :=
  (PMF.uniformOfFintype (BitString k.val)).bind fun z => B ⟨ps, k, rows, z⟩

/-- Accepting `(digest, answer)` pairs for fixed `(p⃗, k, rows)`. -/
private abbrev acceptPairSet (S : PMF (P × Bool)) (γ Δ : ℝ) (k : Fin (kMax + 1))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) :
    Set (BitString k.val × BitString m) :=
  {za | prefixLinearHash k rows za.2 = za.1 ∧ IsTypicalAnswer S m γ Δ ps za.2}

/-- Failure probability of `B(p⃗, k, rows, z)` under a uniform digest `z ~ BitString k.val`. -/
private noncomputable abbrev unifFailProb (S : PMF (P × Bool)) (γ Δ : ℝ) (k : Fin (kMax + 1))
    (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) : ℝ :=
  ((unifDigestJoint k B ps rows).toOuterMeasure (acceptPairSet S γ Δ k ps rows)ᶜ).toReal

private theorem filtered_marginal_mass_le (S : PMF (P × Bool)) (γ Δ : ℝ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m)
    (hacc_ex : ∃ za ∈ acceptPairSet S γ Δ k ps rows, za ∈ (unifDigestJoint k B ps rows).support)
    (a : BitString m) :
    ((((unifDigestJoint k B ps rows).filter (acceptPairSet S γ Δ k ps rows) hacc_ex).map Prod.snd)
        a).toReal ≤
      (2 : ℝ) ^ (-(k.val : ℝ)) / (1 - unifFailProb S γ Δ k B ps rows) := by
  let J := unifDigestJoint k B ps rows
  let Eacc := acceptPairSet S γ Δ k ps rows
  let Jtilde := J.filter Eacc hacc_ex
  have hacc_eq : (J.toOuterMeasure Eacc).toReal = 1 - unifFailProb S γ Δ k B ps rows := by
    have hsum := PMF.toOuterMeasure_toReal_add_compl J Eacc
    linarith
  have h1sub : 0 ≤ 1 - unifFailProb S γ Δ k B ps rows := by
    rw [← hacc_eq]
    exact ENNReal.toReal_nonneg
  -- Conditioning on `Eacc` forces the digest `z` to equal `prefixLinearHash k rows a`.
  have hmap :
      ((Jtilde.map Prod.snd) a).toReal = (Jtilde (prefixLinearHash k rows a, a)).toReal := by
    have heq : (Jtilde.map Prod.snd) a = Jtilde (prefixLinearHash k rows a, a) := by
      rw [PMF.map_apply, tsum_eq_single (prefixLinearHash k rows a, a)]
      · simp only [↓reduceIte]
      · rintro ⟨z, a'⟩ hne
        by_cases ha' : a = a'
        · subst ha'
          have hnot : (z, a) ∉ Eacc := fun h => hne (Prod.ext h.1.symm rfl)
          have h0 : Jtilde (z, a) = 0 := by
            rw [PMF.filter_apply]
            simp only [Set.indicator_of_notMem hnot, zero_mul]
          simp only [h0, ite_self]
        · simp only [ha', ↓reduceIte]
    exact congrArg ENNReal.toReal heq
  rw [hmap, PMF.filter_apply_toReal, hacc_eq]
  split_ifs with hmem
  · refine div_le_div_of_nonneg_right ?_ h1sub
    have hJ : (J (prefixLinearHash k rows a, a)).toReal =
        ((2 : ℝ) ^ k.val)⁻¹ * (B ⟨ps, k, rows, prefixLinearHash k rows a⟩ a).toReal := by
      dsimp only [J, unifDigestJoint]
      rw [PMF.bind_map_prodMk_apply]
      simp only [PMF.uniformOfFintype_apply, Cslib.BitString.card]
      ennreal_to_real
      push_cast
      rfl
    rw [hJ, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact mul_le_of_le_one_right (by positivity) (PMF.toReal_apply_le_one _ _)
  · exact div_nonneg (by positivity) h1sub

private theorem condKL_le_of_good_unifFail (S : PMF (P × Bool)) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m)
    (heps : unifFailProb S γ Δ k B ps rows ≤ 1 / 2) :
    ∃ Qtilde : PMF (BitString m),
      dist (unifDigestOutput k B ps rows) Qtilde ≤ unifFailProb S γ Δ k B ps rows ∧
      Qtilde.support ⊆ (condProd S ps).support ∧
      (∑ a : BitString m,
        (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (condProd S ps a).toReal)) ≤
        max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
          2 * unifFailProb S γ Δ k B ps rows := by
  let J := unifDigestJoint k B ps rows
  let Eacc := acceptPairSet S γ Δ k ps rows
  let epsU := unifFailProb S γ Δ k B ps rows
  have hacc_pos : 0 < (J.toOuterMeasure Eacc).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl J Eacc]
  have hacc_ex : ∃ za ∈ Eacc, za ∈ J.support :=
    (PMF.toOuterMeasure_toReal_pos_iff J Eacc).mp hacc_pos
  let Jtilde := J.filter Eacc hacc_ex
  let Qtilde := Jtilde.map Prod.snd
  -- Relate the marginal of `J` to `unifDigestOutput` and bound `dist` via `PMF.dist_filter`.
  have hQ_eq : J.map Prod.snd = unifDigestOutput k B ps rows := by
    simp only [J, unifDigestJoint, unifDigestOutput, PMF.map_bind, PMF.map_comp]
    exact congrArg ((PMF.uniformOfFintype (BitString k.val)).bind ·) (funext fun z => PMF.map_id _)
  have hsupp_T : ∀ a ∈ Qtilde.support, IsTypicalAnswer S m γ Δ ps a := by
    intro a ha
    obtain ⟨⟨z, a'⟩, hza, rfl⟩ := (PMF.mem_support_map_iff Prod.snd Jtilde a).mp ha
    by_contra hnot
    exact (PMF.mem_support_iff Jtilde (z, a')).mp hza <| by
      rw [PMF.filter_apply, Set.indicator_of_notMem (fun h : (z, a') ∈ Eacc => hnot h.2), zero_mul]
  have hdist_QQ : dist (unifDigestOutput k B ps rows) Qtilde ≤ epsU := by
    rw [← hQ_eq]
    exact (PMF.dist_map_le J Jtilde Prod.snd).trans_eq (PMF.dist_filter J Eacc hacc_ex)
  refine ⟨Qtilde, hdist_QQ, fun a ha => typical_mem_support_condProd hγ0 (hsupp_T a ha), ?_⟩
  -- Apply pointwise mass domination to bound `KL(Q̃ ‖ P(· | p⃗)) ≤ log (1 / c)`.
  have h1sub : 0 < 1 - epsU := by linarith
  let c : ℝ := (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ))) * (1 - epsU)
  have hc : 0 < c := by positivity
  have hdom : ∀ a : BitString m, (Qtilde a).toReal ≤ (condProd S ps a).toReal / c := by
    intro a
    by_cases ha : a ∈ Qtilde.support
    · refine (filtered_marginal_mass_le S γ Δ k B ps rows hacc_ex a).trans ?_
      rw [le_div_iff₀ hc]
      calc (2 : ℝ) ^ (-(k.val : ℝ)) / (1 - epsU) * c
          = (2 : ℝ) ^ (-(k.val : ℝ)) *
              (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ))) := by
            dsimp only [c]
            field_simp [h1sub.ne']
        _ = (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S + Δ)) := by
            rw [← Real.rpow_add two_pos]
            ring_nf
        _ ≤ (condProd S ps a).toReal := (typical_condProd_bounds hγ0 (hsupp_T a ha)).1
    · rw [(PMF.apply_eq_zero_iff Qtilde a).mpr ha, ENNReal.toReal_zero]
      exact div_nonneg ENNReal.toReal_nonneg hc.le
  refine (PMF.sum_mul_log_div_le_log_of_le hc hdom).trans ?_
  have hlogc : Real.log (1 / c) =
      ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
        Real.log (1 - epsU)⁻¹ := by
    dsimp only [c]
    rw [one_div, mul_inv, Real.log_mul (by positivity) (inv_ne_zero h1sub.ne'),
      ← Real.rpow_neg two_pos.le, neg_neg, Real.log_rpow two_pos]
  rw [hlogc, Real.log_inv]
  nlinarith [Cslib.ForMathlib.Real.neg_sub_sq_le_log_one_sub heps,
    ENNReal.toReal_nonneg (a := J.toOuterMeasure Eaccᶜ),
    le_max_right (0 : ℝ) ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)),
    Real.log_nonneg one_le_two]

private theorem avg_coord_dist_le_sqrt_kl (hm : 0 < m)
    {Qtilde : PMF (BitString m)} {P : Fin m → PMF Bool}
    (hsupp : Qtilde.support ⊆ (PMF.pi P).support) {Bkl : ℝ}
    (hkl : (∑ a : BitString m,
      (Qtilde a).toReal * Real.log ((Qtilde a).toReal / (PMF.pi P a).toReal)) ≤ Bkl) :
    (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ≤
      Real.sqrt (Bkl / (2 * (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpinsk := (PMF.sum_sq_dist_map_le Qtilde P hsupp).trans
    (div_le_div_of_nonneg_right hkl zero_le_two)
  have hsq : (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun j => dist (Qtilde.map fun a' => a' j) (P j))
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, le_div_iff₀ (by positivity)]
  have hrew : ((m : ℝ) ^ 2)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 *
      (2 * (m : ℝ)) =
      2 * ((m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2) := by
    field_simp [hmpos.ne']
  rw [hrew]
  have hdiv : (m : ℝ)⁻¹ * (∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j)) ^ 2 ≤
      ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (P j) ^ 2 :=
    (inv_mul_le_iff₀ hmpos).mpr hsq
  linarith

private theorem fixedK_pointwise_avg_tv_le (hm : 0 < m) (S : PMF (P × Bool))
    {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m))
    (ps : Fin m → P) (rows : Fin kMax → BitString m) :
    (m : ℝ)⁻¹ * (∑ j : Fin m,
      dist (PMF.conditionalSnd S (ps j)) ((unifDigestOutput k B ps rows).map fun a' => a' j)) ≤
      2 * unifFailProb S γ Δ k B ps rows +
        Real.sqrt (unifFailProb S γ Δ k B ps rows / (m : ℝ)) +
        Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
          (2 * (m : ℝ))) := by
  let Q := unifDigestOutput k B ps rows
  let epsU := unifFailProb S γ Δ k B ps rows
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases heps : epsU ≤ 1 / 2
  · -- Good regime (`epsU ≤ 1 / 2`): condition on `Eacc` and apply Pinsker + triangle inequality.
    obtain ⟨Qtilde, hdist_QQ, hsupp_P, hkl_bd⟩ := condKL_le_of_good_unifFail S hγ0 k B ps rows heps
    have hsqrt := avg_coord_dist_le_sqrt_kl hm hsupp_P hkl_bd
    let klTerm : ℝ := max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
      (2 * (m : ℝ))
    have hsplit_sqrt :
        Real.sqrt ((max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 +
            2 * epsU) / (2 * (m : ℝ))) ≤ Real.sqrt klTerm + Real.sqrt (epsU / (m : ℝ)) := by
      rw [add_div, mul_div_mul_left _ _ two_ne_zero]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ klTerm),
        Real.sq_sqrt (by positivity : 0 ≤ epsU / (m : ℝ)),
        Real.sqrt_nonneg klTerm, Real.sqrt_nonneg (epsU / (m : ℝ))]
    have htri :
        (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤
          epsU + (m : ℝ)⁻¹ *
            ∑ j : Fin m, dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := by
      have hcoord : ∀ j : Fin m,
          dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤
            epsU + dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := fun j => by
        rw [dist_comm (Qtilde.map _)]
        have h2 : dist (Qtilde.map fun a' => a' j) (Q.map fun a' => a' j) ≤ epsU := by
          rw [dist_comm]
          exact (PMF.dist_map_le Q Qtilde _).trans hdist_QQ
        linarith [dist_triangle (PMF.conditionalSnd S (ps j)) (Qtilde.map fun a' => a' j)
          (Q.map fun a' => a' j)]
      calc (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j)
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              (epsU + dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcoord j) (by positivity)
        _ = epsU + (m : ℝ)⁻¹ * ∑ j : Fin m,
              dist (Qtilde.map fun a' => a' j) (PMF.conditionalSnd S (ps j)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
    linarith [ENNReal.toReal_nonneg (a := (unifDigestJoint k B ps rows).toOuterMeasure
      (acceptPairSet S γ Δ k ps rows)ᶜ)]
  · -- Large-failure regime (`epsU > 1 / 2`): `2 * epsU` alone dominates the trivial `≤ 1` bound.
    have hle1 :
        (m : ℝ)⁻¹ * ∑ j : Fin m, dist (PMF.conditionalSnd S (ps j)) (Q.map fun a' => a' j) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => PMF.dist_le_one _ _) (by positivity)).trans_eq ?_
      simp [hmpos.ne']
    linarith [lt_of_not_ge heps, Real.sqrt_nonneg (epsU / (m : ℝ)),
      Real.sqrt_nonneg (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
        (2 * (m : ℝ)))]

end ConditionedKL

/-! ### Section 2: Coordinate Planting, Leftover Hash Lemma & Fixed-`k` Reduction -/

section FixedKReduction

variable {P : Type*} [Fintype P] {m kMax : ℕ}

/-- Real hashed-puzzle law `(p⃗, rows, h_k(a⃗))` induced by `(p⃗, a⃗) ~ S^m` and uniform `rows`. -/
private noncomputable def hashRealLaw (S : PMF (P × Bool)) (m kMax : ℕ) (k : Fin (kMax + 1)) :
    PMF ((Fin m → P) × (Fin kMax → BitString m) × BitString k.val) :=
  (PMF.pi fun _ : Fin m => S).bind fun ω =>
    (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows =>
      (fun j => (ω j).1, rows, prefixLinearHash k rows (fun j => (ω j).2))

/-- Uniform-digest puzzle law `(p⃗, rows, z)` with `p⃗ ~ (S.map Prod.fst)^m`, uniform `rows`, and
uniform `z ~ BitString k.val`. -/
private noncomputable def hashUnifLaw (S : PMF (P × Bool)) (m kMax : ℕ) (k : Fin (kMax + 1)) :
    PMF ((Fin m → P) × (Fin kMax → BitString m) × BitString k.val) :=
  (PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps =>
    ((PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows =>
      (PMF.uniformOfFintype (BitString k.val)).map (rows, ·)).map (ps, ·)

private theorem fixedKInverter_tvError_le_avg_coord (hm : 0 < m) (S : PMF (P × Bool))
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    distInverterTVError S (fixedKInverter hm S k B) ≤
      ∑ ps : Fin m → P, ((PMF.pi fun _ : Fin m => S.map Prod.fst) ps).toReal *
        ∑ rows : Fin kMax → BitString m,
          ((PMF.uniformOfFintype (Fin kMax → BitString m)) rows).toReal *
            ((m : ℝ)⁻¹ * ∑ j : Fin m,
              dist (PMF.conditionalSnd S (ps j))
                ((unifDigestOutput k B ps rows).map fun a' => a' j)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [distInverterTVError_eq_sum_dist]
  let Pmarg := S.map Prod.fst
  let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
  -- Push `dist` inside the draws of `jStar`, `ps`, and `rows` for each fixed challenge `pStar`.
  have hper_p : ∀ pStar : P,
      dist (PMF.conditionalSnd S pStar) (fixedKInverter hm S k B pStar) ≤
        (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ ps : Fin m → P,
          (PMF.pi (Function.update (fun _ : Fin m => Pmarg) jStar (PMF.pure pStar)) ps).toReal *
            ∑ rows, (Urows rows).toReal *
              dist (PMF.conditionalSnd S pStar)
                ((unifDigestOutput k B ps rows).map fun a' => a' jStar) := by
    intro pStar
    rw [dist_comm]
    refine (PMF.dist_bind_left_le (PMF.uniformOfFintype (Fin m)) _ _).trans ?_
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jStar _ => ?_) (by positivity)
    refine (PMF.dist_bind_left_le _ _ _).trans
      (Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    refine (PMF.dist_bind_left_le Urows _ _).trans
      (Finset.sum_le_sum fun rows _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    rw [dist_comm, unifDigestOutput, PMF.map_bind]
  -- Couple coordinate planting to the i.i.d. base-puzzle average via `PMF.pi_bind_update_pair`.
  calc ∑ pStar : P, (Pmarg pStar).toReal *
          dist (PMF.conditionalSnd S pStar) (fixedKInverter hm S k B pStar)
      ≤ (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ pStar : P, (Pmarg pStar).toReal * ∑ ps : Fin m → P,
          (PMF.pi (Function.update (fun _ : Fin m => Pmarg) jStar (PMF.pure pStar)) ps).toReal *
            ∑ rows, (Urows rows).toReal *
              dist (PMF.conditionalSnd S pStar)
                ((unifDigestOutput k B ps rows).map fun a' => a' jStar) := by
        refine (Finset.sum_le_sum fun pStar _ =>
          mul_le_mul_of_nonneg_left (hper_p pStar) ENNReal.toReal_nonneg).trans_eq ?_
        simp_rw [← mul_assoc, mul_comm _ (m : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = (m : ℝ)⁻¹ * ∑ jStar : Fin m, ∑ ps : Fin m → P, (PMF.pi (fun _ : Fin m => Pmarg) ps).toReal *
          ∑ rows, (Urows rows).toReal *
            dist (PMF.conditionalSnd S (ps jStar))
              ((unifDigestOutput k B ps rows).map fun a' => a' jStar) := by
        congr 1
        refine Finset.sum_congr rfl fun jStar _ => ?_
        have hup := congrArg (fun law : PMF (P × (Fin m → P)) =>
          ∑ pair : P × (Fin m → P), (law pair).toReal * ∑ rows, (Urows rows).toReal *
            dist (PMF.conditionalSnd S pair.1)
              ((unifDigestOutput k B pair.2 rows).map fun a' => a' jStar))
          (PMF.pi_bind_update_pair (fun _ : Fin m => Pmarg) jStar)
        simpa only [PMF.sum_bind_mul, PMF.sum_map_mul] using hup
    _ = ∑ ps : Fin m → P, (PMF.pi (fun _ : Fin m => Pmarg) ps).toReal *
          ∑ rows, (Urows rows).toReal *
            ((m : ℝ)⁻¹ * ∑ j : Fin m,
              dist (PMF.conditionalSnd S (ps j))
                ((unifDigestOutput k B ps rows).map fun a' => a' j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ps _ => ?_
        simp_rw [← mul_assoc, mul_comm (m : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun rows _ => Finset.sum_congr rfl fun j _ => by ring

/-- Leftover Hash Lemma bound on the distance between real hashed puzzles `(p⃗, rows, h_k(a⃗))` and
uniform-digest puzzles `(p⃗, rows, z)` (yielding `0` unconditionally at `k = 0`). -/
private theorem hashReal_dist_hashUnif_le (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) :
    dist (hashRealLaw S m kMax k) (hashUnifLaw S m kMax k) ≤
      hashLhlError S m kMax γ Δ k := by
  let Urows := PMF.uniformOfFintype (Fin kMax → BitString m)
  let joint := (PMF.pi fun _ : Fin m => S).map fun ω => (fun j => (ω j).1, fun j => (ω j).2)
  have hDreal : hashRealLaw S m kMax k =
      joint.bind fun p => Urows.map fun rows => (p.1, rows, prefixLinearHash k rows p.2) := by
    simp only [hashRealLaw, Urows, joint, PMF.bind_map, Function.comp_def]
  have hmarg : joint.map Prod.fst = PMF.pi fun _ : Fin m => S.map Prod.fst := by
    dsimp only [joint]
    rw [PMF.pi_joint_eq_bind_conditionalSnd, PMF.map_fst_bind_pair]
  by_cases hk0 : k.val = 0
  · -- At `k = 0`, `BitString 0` is a subsingleton so real and uniform digest laws coincide.
    simp only [hashLhlError, hk0, ↓reduceIte]
    have : Subsingleton (BitString k.val) :=
      ⟨fun _ _ => funext fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hk0) (Nat.not_lt_zero _)⟩
    suffices hashRealLaw S m kMax k = hashUnifLaw S m kMax k by rw [this, dist_self]
    rw [hDreal, ← PMF.bind_conditionalSnd joint, hmarg]
    simp only [hashUnifLaw, Urows, pmf_norm]
    congr 1
    funext ps
    have hs := seededHash_eq_uniform_of_subsingleton Urows (PMF.conditionalSnd joint ps)
      (prefixLinearHash k)
    rw [seededHash_eq_bind] at hs
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using congrArg (PMF.map (ps, ·)) hs
  · -- For `k > 0`, apply the 2-universal leftover hash lemma and bound heavy outcomes by atypicals.
    simp only [hashLhlError, hk0, ↓reduceIte]
    rw [hashWeakOWPuzz_completeness_eq_not_typical]
    let mass : ℝ := (2 : ℝ) ^ (-((m : ℝ) * PMF.conditionalEntropy S - Δ))
    have h2u : IsTwoUniversal Urows (prefixLinearHash (kMax := kMax) k) :=
      BitString.LinearHash.isTwoUniversal_prefix (Nat.lt_succ_iff.mp k.isLt)
    have hlhl := h2u.leftover_hash_joint_of_heavy_probability joint (by positivity : 0 ≤ mass)
    rw [hmarg, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hlhl
    rw [hDreal]
    refine hlhl.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
    dsimp only [joint]
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((PMF.pi fun _ : Fin m => S).toOuterMeasure_mono fun ω ⟨hheavy, hω⟩ htyp => ?_)
    have hobs : (fun j => (ω j).1) ∈ (PMF.pi fun _ : Fin m => S.map Prod.fst).support := by
      rw [PMF.pi_map]
      exact (PMF.mem_support_map_iff (fun o : Fin m → P × Bool => fun j => (o j).1) _ _).mpr
        ⟨ω, hω, rfl⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      PMF.conditionalSnd_pi_joint (fun _ : Fin m => S) _ hobs] at hheavy
    exact not_lt_of_ge (typical_condProd_bounds hγ0 htyp).2 hheavy

private theorem avg_unifFail_le_realFail_add_lhl (S : PMF (P × Bool))
    (m kMax : ℕ) {γ Δ : ℝ} (hγ0 : 0 < γ)
    (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    (∑ pr : (Fin m → P) × (Fin kMax → BitString m),
      (((PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps =>
          (PMF.uniformOfFintype (Fin kMax → BitString m)).map (ps, ·)) pr).toReal *
        unifFailProb S γ Δ k B pr.1 pr.2) ≤
      hashPuzzleFailAt S m kMax γ Δ B k + hashLhlError S m kMax γ Δ k := by
  let score : (Fin m → P) × (Fin kMax → BitString m) × BitString k.val → ℝ := fun t =>
    ((B ⟨t.1, k, t.2.1, t.2.2⟩).toOuterMeasure
      {a' | ¬ hashPuzzleVer S m kMax γ Δ ⟨t.1, k, t.2.1, t.2.2⟩ a'}).toReal
  have hdiff := PMF.abs_sum_mul_sub_le_of_nonneg (hashUnifLaw S m kMax k)
    (hashRealLaw S m kMax k) score (bound := 1)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => PMF.toOuterMeasure_toReal_le_one _ _)
  rw [dist_comm, one_mul] at hdiff
  have hunif_eq : (∑ t, (hashUnifLaw S m kMax k t).toReal * score t) =
      ∑ pr : (Fin m → P) × (Fin kMax → BitString m),
        (((PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps =>
            (PMF.uniformOfFintype (Fin kMax → BitString m)).map (ps, ·)) pr).toReal *
          unifFailProb S γ Δ k B pr.1 pr.2 := by
    simp only [hashUnifLaw, unifFailProb, unifDigestJoint, acceptPairSet, PMF.sum_bind_mul,
      PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun ps _ => congrArg _ (Finset.sum_congr rfl fun rows _ => ?_)
    simp only [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]
    rfl
  have hreal_eq : (∑ t, (hashRealLaw S m kMax k t).toReal * score t) =
      hashPuzzleFailAt S m kMax γ Δ B k := by
    simp only [hashRealLaw, hashPuzzleFailAt, PMF.sum_bind_mul, PMF.sum_map_mul,
      PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]
    rfl
  have hlhl := hashReal_dist_hashUnif_le S m kMax (γ := γ) (Δ := Δ) hγ0 k
  linarith [(abs_le.mp hdiff).2]

/-- Intermediate probability-level step (after [ChungGoldinGray2024] and [ImpagliazzoLuby1989];
unbounded `PMF` maps with no uniform machine-class efficiency certificate yet, tracked in #12301):
for any `m ≥ 1`, `0 < γ`, hash length `k ≤ kMax`, and breaker `B`, the fixed-`k` black-box inverter
`fixedKInverter hm S k B` (which feeds uniform `z ~ U_k` and makes `0` calls to `Ver`) achieves
expected conditional TV error at most
`2 * ε̄_tot + √(ε̄_tot / m) + √(max 0 (m H̄ + Δ - k) * log 2 / (2 m))`,
where `ε̄_tot = hashPuzzleFailAt B k + hashLhlError S m kMax γ Δ k`. -/
theorem distOWPuzz_to_weakOWPuzz_fixedK (hm : 0 < m) (S : PMF (P × Bool))
    {γ Δ : ℝ} (hγ0 : 0 < γ) (k : Fin (kMax + 1)) (B : HashPuzzle P m kMax → PMF (BitString m)) :
    distInverterTVError S (fixedKInverter hm S k B) ≤
      2 * (hashPuzzleFailAt S m kMax γ Δ B k + hashLhlError S m kMax γ Δ k) +
        Real.sqrt ((hashPuzzleFailAt S m kMax γ Δ B k + hashLhlError S m kMax γ Δ k) / (m : ℝ)) +
        Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
          (2 * (m : ℝ))) := by
  let pairLaw := (PMF.pi fun _ : Fin m => S.map Prod.fst).bind fun ps =>
    (PMF.uniformOfFintype (Fin kMax → BitString m)).map (ps, ·)
  let epsU : (Fin m → P) × (Fin kMax → BitString m) → ℝ := fun pr =>
    unifFailProb S γ Δ k B pr.1 pr.2
  let εtot := hashPuzzleFailAt S m kMax γ Δ B k + hashLhlError S m kMax γ Δ k
  have havg_epsU : (∑ pr, (pairLaw pr).toReal * epsU pr) ≤ εtot :=
    avg_unifFail_le_realFail_add_lhl S m kMax hγ0 k B
  -- Average the pointwise conditioned-KL + Pinsker bound over `(p⃗, rows) ~ pairLaw`.
  have hpair_sum :
      distInverterTVError S (fixedKInverter hm S k B) ≤
      ∑ pr, (pairLaw pr).toReal *
        (2 * epsU pr + Real.sqrt (epsU pr / (m : ℝ)) +
          Real.sqrt (max 0 ((m : ℝ) * PMF.conditionalEntropy S + Δ - (k.val : ℝ)) * Real.log 2 /
            (2 * (m : ℝ)))) := by
    refine (fixedKInverter_tvError_le_avg_coord hm S k B).trans ?_
    simp only [pairLaw, PMF.sum_bind_mul, PMF.sum_map_mul]
    exact Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun rows _ => mul_le_mul_of_nonneg_left
        (fixedK_pointwise_avg_tv_le hm S hγ0 k B ps rows) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  refine hpair_sum.trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  -- Bound the linear term `2 * E[epsU]` and apply Jensen's inequality to `E[√(epsU / m)]`.
  have hterm1 : (∑ pr, (pairLaw pr).toReal * (2 * epsU pr)) ≤ 2 * εtot := by
    calc ∑ pr, (pairLaw pr).toReal * (2 * epsU pr)
        = 2 * ∑ pr, (pairLaw pr).toReal * epsU pr := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * εtot := mul_le_mul_of_nonneg_left havg_epsU zero_le_two
  have hterm2 : (∑ pr, (pairLaw pr).toReal * Real.sqrt (epsU pr / (m : ℝ))) ≤
      Real.sqrt (εtot / (m : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hjensen := PMF.sq_tsum_le_tsum_sq pairLaw
      (g := fun pr => Real.sqrt (epsU pr / (m : ℝ))) (fun _ => Real.sqrt_nonneg _)
      fun pr => Real.sqrt_le_one.mpr ((div_le_one (Nat.cast_pos.mpr hm)).mpr
        ((PMF.toOuterMeasure_toReal_le_one _ _).trans (by exact_mod_cast hm)))
    simp only [tsum_fintype] at hjensen
    have hsq : ∀ pr, Real.sqrt (epsU pr / (m : ℝ)) ^ 2 = epsU pr / (m : ℝ) := fun pr =>
      Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg m))
    simp_rw [hsq] at hjensen
    calc (∑ pr, (pairLaw pr).toReal * Real.sqrt (epsU pr / (m : ℝ))) ^ 2
        ≤ ∑ pr, (pairLaw pr).toReal * (epsU pr / (m : ℝ)) := hjensen
      _ = (∑ pr, (pairLaw pr).toReal * epsU pr) / (m : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ εtot / (m : ℝ) := div_le_div_of_nonneg_right havg_epsU (Nat.cast_nonneg m)
  linarith

end FixedKReduction

end

end Cslib.Crypto.Quantum.Microcrypt
