/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Tribes
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.ComputeDegree -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minsky–Papert threshold degree lower bounds

This file formalizes multi-block Minsky–Papert symmetrization and the Minsky–Papert (1969) exact
`Ω(n ^ (1 / 3))` polynomial threshold function (PTF) degree lower bound for depth-2 monotone DNFs
(`BitString.tribes`) [MinskyPapert1969], [ODonnell2014]. (The exact PTF degree of parity is proved
separately in `CslibFrontier.Foundations.BooleanAnalysis.ParityPTF`.)

## Overview

1. **Multi-block Minsky–Papert symmetrization:** averaging `f ∈ lowDegree ℝ (Fin (s * w)) D` over
   the product of Hamming-weight layers `blockLayer w s k` (`multiLayerAverage w s f k`) is
   interpolated on all `k : Fin s → ℕ` with `∀ j, k j ≤ w` by an `s`-variate polynomial
   `Q : MvPolynomial (Fin s) ℝ` of total degree at most `D`
   (`exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage`).
2. **Exact threshold degree of `tribes (4 * m ^ 2) m` (`4 * m ^ 3` variables):**
   * **Upper bound:** `tribes w s` is always a degree-`s` PTF (`isPTF_tribes`), witnessed by
     `(∏ j, (w - weight_j x)) - 1 / 2`.
   * **Lower bound:** substituting the quadratic curve `u_j(t) = w - (t - (2 j + 1)) ^ 2` into the
     multi-block symmetrized polynomial `Q` produces a univariate polynomial `R` of degree at most
     `2 d` that strictly alternates sign at the `2 m + 1` integers `t = 0, 1, …, 2 m` whenever
     `m ≤ s` and `(2 m - 1) ^ 2 ≤ w`. By the Intermediate Value Theorem and
     `Polynomial.card_roots'`, `2 m ≤ R.natDegree ≤ 2 d`, yielding `m ≤ d` (`le_of_isPTF_tribes`,
     `min_sqrt_le_of_isPTF_tribes`).
   * In particular, for every `m : ℕ`, `tribes (4 * m ^ 2) m` has exact threshold degree `m`
     (`isPTF_tribes (4 * m ^ 2) m` and `not_isPTF_minskyPapert_of_lt`).
3. **Depth-2 AC⁰ separations:** packaging `tribes (4 * m ^ 2) m` into `minskyPapertLang` yields a
   language in `AC0GateDepth 2` (`minskyPapertLang_mem_AC0GateDepth_two`, using `tribesCircuit`)
   that is not computed by any `o(n ^ (1 / 3))`-degree PTF family
   (`not_forall_isPTF_minskyPapertLang`, `not_forall_isPTF_minskyPapertLang_of_littleO`), as well
   as a strict constant-degree PTF hierarchy inside `AC0GateDepth 2`
   (`exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF`).

## Main definitions

* `Cslib.BitString.blockLayer`: the strings of `s * w` bits whose `j`-th block has Hamming weight
  `k j`.
* `Cslib.BitString.multiLayerAverage`: the average of a function over `blockLayer w s k`.
* `Cslib.BitString.minskyPapertLang`: the depth-2 monotone DNF language encoding
  `tribes (4 * m ^ 2) m` at input lengths `4 * m ^ 3`.

## Main results

* `Cslib.BitString.exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage`: multi-block
  Minsky–Papert symmetrization.
* `Cslib.BitString.isPTF_tribes`, `Cslib.BitString.le_of_isPTF_tribes`,
  `Cslib.BitString.min_sqrt_le_of_isPTF_tribes`, `Cslib.BitString.not_isPTF_minskyPapert_of_lt`:
  general and exact Minsky–Papert PTF degree bounds for `tribes w s` and `tribes (4 * m ^ 2) m`.
* `Cslib.BitString.minskyPapertLang_slice_cube`,
  `Cslib.BitString.minskyPapertLang_mem_AC0GateDepth_two`,
  `Cslib.BitString.not_forall_isPTF_minskyPapertLang`,
  `Cslib.BitString.not_forall_isPTF_minskyPapertLang_of_littleO`,
  `Cslib.BitString.exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF`: depth-2 AC⁰ separations
  against `o(n ^ (1 / 3))`-degree PTFs and strict constant-degree PTF hierarchy inside
  `AC0GateDepth 2`.

## References

* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Cslib.Circuits Cslib.Circuits.Boolean Finset Polynomial
open scoped BigOperators

/-! ### Sign-change root counting for univariate real polynomials -/

/-- A real polynomial with `r` strict sign alternations along a strictly increasing sequence of
`r + 1` points has degree at least `r`. -/
private theorem le_natDegree_of_alt_sign {r : ℕ} {q : ℝ[X]} {pts : Fin (r + 1) → ℝ}
    (hmono : StrictMono pts)
    (halt : ∀ i : Fin r, q.eval (pts i.castSucc) * q.eval (pts i.succ) < 0) :
    r ≤ q.natDegree := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  have hq0 : q ≠ 0 := fun h => by simpa [h] using halt ⟨0, hr⟩
  choose z hzIoo hzroot using fun i =>
    Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg (hmono Fin.castSucc_lt_succ) (halt i)
  have hzmono : StrictMono z := fun i j hij =>
    ((hzIoo i).2.trans_le (hmono.monotone (by fin_index))).trans (hzIoo j).1
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (s := (univ : Finset (Fin r))) hq0
      hzmono.injective.injOn fun i _ => hzroot i

/-! ### Multi-block Minsky–Papert symmetrization -/

/-- The strings of `s * w` bits whose `j`-th block of `w` bits has Hamming weight `k j`. -/
@[expose] def blockLayer (w s : ℕ) (k : Fin s → ℕ) : Finset (BitString (s * w)) :=
  {x | ∀ j : Fin s, weight (fun i : Fin w => x (finProdFinEquiv (j, i))) = k j}

/-- The average of `f : BitString (s * w) → ℝ` over the block-weight layer `blockLayer w s k`. -/
@[expose] noncomputable def multiLayerAverage (w s : ℕ) (f : BitString (s * w) → ℝ)
    (k : Fin s → ℕ) : ℝ :=
  𝔼 x ∈ blockLayer w s k, f x

/-- Equivalence between `BitString (s * w)` and `Fin s → Fin w → Bool`. -/
private def blockEquiv (w s : ℕ) : (Fin s → Fin w → Bool) ≃ BitString (s * w) :=
  (Equiv.curry (Fin s) (Fin w) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

private theorem blockEquiv_apply {w s : ℕ} (y : Fin s → Fin w → Bool) (j : Fin s) (i : Fin w) :
    blockEquiv w s y (finProdFinEquiv (j, i)) = y j i := by
  simp [blockEquiv]

/-- The block-weight layer corresponds to the product of single-block weight layers. -/
private theorem blockLayer_eq_map (w s : ℕ) (k : Fin s → ℕ) :
    blockLayer w s k =
      (Fintype.piFinset fun j : Fin s => weightLayer w (k j)).map
        (blockEquiv w s).toEmbedding := by
  ext x
  simp only [blockLayer, mem_filter, mem_univ, true_and, mem_map_equiv, Fintype.mem_piFinset,
    mem_weightLayer]
  rfl

/-- Whenever every block weight `k j` is at most `w`, the layer `blockLayer w s k` is nonempty. -/
theorem blockLayer_nonempty {w s : ℕ} {k : Fin s → ℕ} (hk : ∀ j, k j ≤ w) :
    (blockLayer w s k).Nonempty := by
  rw [blockLayer_eq_map, map_nonempty]
  exact Fintype.piFinset_nonempty.2 fun j => weightLayer_nonempty (hk j)

/-- Product-expectation identity for `multiLayerAverage` of a product of block functions. -/
private theorem multiLayerAverage_prod {w s : ℕ} (k : Fin s → ℕ)
    (g : Fin s → (Fin w → Bool) → ℝ) :
    multiLayerAverage w s (fun x => ∏ j, g j (fun i => x (finProdFinEquiv (j, i)))) k =
      ∏ j : Fin s, layerAverage (g j) (k j) := by
  rw [multiLayerAverage, blockLayer_eq_map, expect_eq_sum_div_card, sum_map, card_map]
  simp only [Equiv.toEmbedding_apply, blockEquiv_apply, layerAverage, expect_eq_sum_div_card,
    weightLayer, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib]
  rw [Finset.prod_univ_sum]

/-- A monomial on `Fin (s * w)` factors across the `s` tribes. -/
private theorem monomial_eq_prod_tribePart {w s : ℕ} (T : Finset (Fin (s * w)))
    (x : BitString (s * w)) :
    monomial ℝ T x =
      ∏ j : Fin s, monomial ℝ (tribePart T j) (fun i => x (finProdFinEquiv (j, i))) := by
  conv_lhs => rw [monomial, ← univ_inter T, ← prod_ite_mem]
  rw [Fintype.prod_equiv finProdFinEquiv.symm _ (fun p : Fin s × Fin w =>
      if finProdFinEquiv p ∈ T then bitVal ℝ (x (finProdFinEquiv p)) else 1)
      (fun _ => by rw [Equiv.apply_symm_apply]),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  rw [monomial, ← univ_inter (tribePart T j), ← prod_ite_mem]
  exact prod_congr rfl fun i _ => by simp [mem_tribePart]

/-- **Multi-block Minsky–Papert symmetrization**: the block-layer averages of any function
`f ∈ lowDegree ℝ (Fin (s * w)) D` are interpolated at all block-weight vectors `k : Fin s → ℕ`
with `∀ j, k j ≤ w` by an `s`-variate real polynomial of total degree at most `D`
[MinskyPapert1969]. -/
theorem exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage {w s D : ℕ}
    {f : BitString (s * w) → ℝ} (hf : f ∈ lowDegree ℝ (Fin (s * w)) D) :
    ∃ Q : MvPolynomial (Fin s) ℝ, Q.totalDegree ≤ D ∧
      ∀ k : Fin s → ℕ, (∀ j, k j ≤ w) →
        MvPolynomial.eval (fun j => (k j : ℝ)) Q = multiLayerAverage w s f k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, hT, rfl⟩ := hf
    let q : Fin s → ℝ[X] := fun j =>
      Polynomial.C ((w.choose #(tribePart T j) : ℕ) : ℝ)⁻¹ *
        Polynomial.binomPoly ℝ #(tribePart T j)
    refine ⟨∏ j : Fin s, Polynomial.aeval (MvPolynomial.X j) (q j), ?_, fun k hk => ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ j : Fin s, (Polynomial.aeval (MvPolynomial.X j) (q j)).totalDegree
          ≤ ∑ j : Fin s, #(tribePart T j) := sum_le_sum fun j _ =>
            (show (Polynomial.aeval (MvPolynomial.X j) (q j)).totalDegree ≤ (q j).natDegree by
              rw [Polynomial.aeval_eq_sum_range]
              total_degree).trans <|
              (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_binomPoly_le ℝ _)
        _ = #T := (card_eq_sum_card_tribePart T).symm
        _ ≤ D := hT
    · rw [show monomial ℝ T = _ from funext (monomial_eq_prod_tribePart T),
        multiLayerAverage_prod, map_prod]
      refine prod_congr rfl fun j _ => ?_
      rw [show MvPolynomial.eval (fun j => (k j : ℝ)) (Polynomial.aeval (MvPolynomial.X j) (q j)) =
          (q j).eval (k j : ℝ) by
            simpa using (Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun j => (k j : ℝ))
              (MvPolynomial.X j) (q j)).symm,
        layerAverage_monomial (tribePart T j) (by simpa using hk j), Fintype.card_fin]
      simp [q, Polynomial.eval_binomPoly_natCast_of_charZero, div_eq_inv_mul]
  | zero => exact ⟨0, by simp, fun _ _ => by simp [multiLayerAverage]⟩
  | add _ _ _ _ hf hg =>
    obtain ⟨P, hP, hPf⟩ := hf
    obtain ⟨Q, hQ, hQg⟩ := hg
    exact ⟨P + Q, by total_degree, fun k hk => by
      simp [hPf k hk, hQg k hk, multiLayerAverage, expect_add_distrib]⟩
  | smul a _ _ hf =>
    obtain ⟨P, hP, hPf⟩ := hf
    exact ⟨a • P, by total_degree, fun k hk => by
      simp [hPf k hk, multiLayerAverage, mul_expect]⟩

/-! ### Exact Minsky–Papert threshold degree bounds for `tribes` -/

private theorem tribes_eq_true_iff_exists_weight {w s : ℕ} {x : BitString (s * w)} :
    tribes w s x = true ↔
      ∃ j : Fin s, weight (fun i : Fin w => x (finProdFinEquiv (j, i))) = w := by
  have h (z : BitString w) : (∀ i, z i = true) ↔ weight z = Fintype.card (Fin w) := by
    rw [weight, card_eq_iff_eq_univ, eq_univ_iff_forall]
    simp
  simpa [tribes_eq_true_iff, Fintype.card_fin] using exists_congr fun j => h _

/-- **PTF degree upper bound for Tribes**: `tribes w s` is a polynomial threshold function of
degree at most `s`, witnessed by `(∏ j, (w - weight_j x)) - 1 / 2` [MinskyPapert1969]. -/
theorem isPTF_tribes (w s : ℕ) : IsPTF s (tribes w s) := by
  let blockGap : Fin s → BitString (s * w) → ℝ := fun j x =>
    (w : ℝ) - (weight (fun i : Fin w => x (finProdFinEquiv (j, i))) : ℝ)
  let p : BitString (s * w) → ℝ := fun x => (∏ j : Fin s, blockGap j x) - 1 / 2
  have hgap_deg (j : Fin s) : blockGap j ∈ lowDegree ℝ (Fin (s * w)) 1 :=
    sub_mem (const_mem_lowDegree 1 (w : ℝ))
      (comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (finProdFinEquiv (j, i)))
        weight_mem_lowDegree)
  have hp_deg : p ∈ lowDegree ℝ (Fin (s * w)) s := by
    have hfun : p = (∏ j : Fin s, blockGap j) - fun _ => (1 / 2 : ℝ) :=
      funext fun x => by simp [p, Finset.prod_apply]
    rw [hfun]
    refine sub_mem ?_ (const_mem_lowDegree s (1 / 2))
    simpa only [card_univ, Fintype.card_fin, mul_one] using
      prod_mem_lowDegree (univ : Finset (Fin s)) fun j _ => hgap_deg j
  refine isPTF_iff.2 ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp_deg, fun x => ?_⟩
  by_cases h : tribes w s x = true
  · obtain ⟨j₀, hj₀⟩ := tribes_eq_true_iff_exists_weight.1 h
    have hprod : ∏ j : Fin s, blockGap j x = 0 :=
      prod_eq_zero (mem_univ j₀) (by simp [blockGap, hj₀])
    simp [h, p, hprod]
  · have hge1 : ∀ j : Fin s, (1 : ℝ) ≤ blockGap j x := fun j => by
      have hne : weight (fun i : Fin w => x (finProdFinEquiv (j, i))) ≠ w := fun heq =>
        h (tribes_eq_true_iff_exists_weight.2 ⟨j, heq⟩)
      have hle : weight (fun i : Fin w => x (finProdFinEquiv (j, i))) + 1 ≤ w :=
        lt_of_le_of_ne (weight_le_length _) hne
      have hle' : (weight (fun i : Fin w => x (finProdFinEquiv (j, i))) : ℝ) + 1 ≤ w := by
        exact_mod_cast hle
      dsimp only [blockGap]
      linarith
    have hprod : (1 : ℝ) ≤ ∏ j : Fin s, blockGap j x := Finset.one_le_prod₀ fun j _ => hge1 j
    simp only [Bool.eq_false_iff.2 h, signVal_false, one_mul, p]
    linarith

/-- On any block-weight vector `k` with `∀ j, k j ≤ w` and some full block `k j = w`, every string
in `blockLayer w s k` satisfies `tribes w s x = true`, so any PTF polynomial `p` for `tribes w s`
has strictly negative average over `blockLayer w s k`. -/
private theorem multiLayerAverage_neg_of_eq_width {w s : ℕ} {p : BitString (s * w) → ℝ}
    (hpsign : ∀ x, 0 < signVal (tribes w s x) * p x) {k : Fin s → ℕ} (hk : ∀ j, k j ≤ w)
    (hex : ∃ j, k j = w) : multiLayerAverage w s p k < 0 := by
  rw [multiLayerAverage, ← neg_pos, ← expect_neg_distrib]
  have hpt : ∀ x ∈ blockLayer w s k, 0 < -p x := fun x hx => by
    have ht : tribes w s x = true :=
      tribes_eq_true_iff_exists_weight.2 (hex.elim fun j hj => ⟨j, hj ▸ (mem_filter.1 hx).2 j⟩)
    simpa [ht] using hpsign x
  obtain ⟨x₀, hx₀⟩ := blockLayer_nonempty hk
  exact expect_pos' (fun x hx => (hpt x hx).le) ⟨x₀, hx₀, hpt x₀ hx₀⟩

/-- On any block-weight vector `k` with `∀ j, k j < w`, every string in `blockLayer w s k`
satisfies `tribes w s x = false`, so any PTF polynomial `p` for `tribes w s` has strictly positive
average over `blockLayer w s k`. -/
private theorem multiLayerAverage_pos_of_lt_width {w s : ℕ} {p : BitString (s * w) → ℝ}
    (hpsign : ∀ x, 0 < signVal (tribes w s x) * p x) {k : Fin s → ℕ} (hk : ∀ j, k j < w) :
    0 < multiLayerAverage w s p k := by
  rw [multiLayerAverage]
  have hpt : ∀ x ∈ blockLayer w s k, 0 < p x := fun x hx => by
    have hf : tribes w s x = false := Bool.eq_false_iff.2 fun h =>
      let ⟨j, hj⟩ := tribes_eq_true_iff_exists_weight.1 h
      (hk j).ne ((mem_filter.1 hx).2 j ▸ hj)
    simpa [hf] using hpsign x
  obtain ⟨x₀, hx₀⟩ := blockLayer_nonempty fun j => (hk j).le
  exact expect_pos' (fun x hx => (hpt x hx).le) ⟨x₀, hx₀, hpt x₀ hx₀⟩

/-- Parabolic curve `u_j(t) = w - (t - (2 j + 1)) ^ 2` for `j < m`, `0` for `m ≤ j`. -/
private noncomputable def mpParabola (w s m : ℕ) (j : Fin s) : ℝ[X] :=
  if j.val < m then
    Polynomial.C (w : ℝ) - (Polynomial.X - Polynomial.C ((2 * j.val + 1 : ℕ) : ℝ)) ^ 2
  else 0

private theorem natDegree_mpParabola_le (w s m : ℕ) (j : Fin s) :
    (mpParabola w s m j).natDegree ≤ 2 := by
  dsimp only [mpParabola]
  split_ifs <;> compute_degree!

private theorem eval_mpParabola_natCast {w s m t : ℕ} (hmw : (2 * m - 1) ^ 2 ≤ w)
    (ht : t ≤ 2 * m) (j : Fin s) :
    (mpParabola w s m j).eval (t : ℝ) =
      ((if j.val < m then w - ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 else 0 : ℕ) : ℝ) := by
  dsimp only [mpParabola]
  split_ifs with hjm
  · have hsq_le : ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 ≤ w :=
      (Nat.pow_le_pow_left (by omega : _ ≤ 2 * m - 1) 2).trans hmw
    simp only [eval_sub, eval_C, eval_pow, eval_X, Nat.cast_sub hsq_le, Nat.cast_pow]
    have hz := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq ((t : ℤ) - (2 * j.val + 1 : ℕ)))
    simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_sub] using congrArg ((w : ℝ) - ·) hz.symm
  · simp

/-- **Minsky–Papert (1969) parabolic-substitution lower bound**: if `m ≤ s` and
`(2 * m - 1) ^ 2 ≤ w`, then any polynomial threshold function computing `tribes w s` has degree
at least `m` [MinskyPapert1969], [ODonnell2014]. -/
theorem le_of_isPTF_tribes {w s m d : ℕ} (hms : m ≤ s) (hmw : (2 * m - 1) ^ 2 ≤ w)
    (hptf : IsPTF d (tribes w s)) : m ≤ d := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Nat.zero_le _
  have hwpos : 1 ≤ w := (one_le_pow₀ (by omega : 1 ≤ 2 * m - 1)).trans hmw
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 hptf
  obtain ⟨Q, hQdeg, hQeval⟩ :=
    exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (w := w) (s := s)
      (mem_lowDegree_iff_fourierCoeff_eq_zero.2 hpdeg)
  let R : ℝ[X] := MvPolynomial.aeval (mpParabola w s m) Q
  have hRdeg : R.natDegree ≤ 2 * d :=
    (MvPolynomial.natDegree_aeval_le_mul (natDegree_mpParabola_le w s m) Q).trans
      ((Nat.mul_le_mul_right 2 hQdeg).trans_eq (mul_comm d 2))
  let kVec (t : ℕ) (j : Fin s) : ℕ :=
    if j.val < m then w - ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 else 0
  have hReval (t : ℕ) (ht : t ≤ 2 * m) :
      R.eval (t : ℝ) = MvPolynomial.eval (fun j : Fin s => (kVec t j : ℝ)) Q := by
    rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
    exact congrArg (fun v => MvPolynomial.eval v Q)
      (funext fun j => eval_mpParabola_natCast hmw ht j)
  have hRodd (t : ℕ) (ht : t ≤ 2 * m) (hodd : t % 2 = 1) : R.eval (t : ℝ) < 0 := by
    have hkle : ∀ j, kVec t j ≤ w := fun j => by
      dsimp only [kVec]
      split_ifs <;> omega
    rw [hReval t ht, hQeval (kVec t) hkle]
    refine multiLayerAverage_neg_of_eq_width hpsign hkle ⟨⟨t / 2, by omega⟩, ?_⟩
    simp only [kVec, show t / 2 < m by omega, ↓reduceIte,
      show (t : ℤ) - (2 * (t / 2) + 1 : ℕ) = 0 by omega, Int.natAbs_zero, zero_pow two_ne_zero,
      Nat.sub_zero]
  have hReven (t : ℕ) (ht : t ≤ 2 * m) (heven : t % 2 = 0) : 0 < R.eval (t : ℝ) := by
    have hklt : ∀ j, kVec t j < w := fun j => by
      dsimp only [kVec]
      split_ifs
      · have : 1 ≤ ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 :=
          one_le_pow₀ (by omega : 1 ≤ ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs)
        omega
      · omega
    rw [hReval t ht, hQeval (kVec t) fun j => (hklt j).le]
    exact multiLayerAverage_pos_of_lt_width hpsign hklt
  have halt : ∀ i : Fin (2 * m),
      R.eval ((i.castSucc : Fin (2 * m + 1)).val : ℝ) *
        R.eval ((i.succ : Fin (2 * m + 1)).val : ℝ) < 0 := fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · nlinarith [hReven i.val (by omega) h, hRodd (i.val + 1) (by omega) (by omega)]
    · nlinarith [hRodd i.val (by omega) h, hReven (i.val + 1) (by omega) (by omega)]
  have := le_natDegree_of_alt_sign (fun _ _ hij => Nat.cast_lt.2 hij) halt
  omega

/-- General `min s ((Nat.sqrt w + 1) / 2)` PTF degree lower bound for `tribes w s`
[MinskyPapert1969]. -/
theorem min_sqrt_le_of_isPTF_tribes {w s d : ℕ} (hptf : IsPTF d (tribes w s)) :
    min s ((Nat.sqrt w + 1) / 2) ≤ d := by
  refine le_of_isPTF_tribes (min_le_left _ _) ?_ hptf
  have : 2 * min s ((Nat.sqrt w + 1) / 2) - 1 ≤ Nat.sqrt w := by omega
  exact ((Nat.pow_le_pow_left this 2).trans_eq (sq _)).trans (Nat.sqrt_le w)

/-- **Minsky–Papert (1969) exact `Ω(n ^ (1 / 3))` lower bound**: for every `m : ℕ` and `d < m`,
no polynomial threshold function of degree `d` computes `tribes (4 * m ^ 2) m` (which has
`4 * m ^ 3` variables and depth-2 monotone DNF size `m + 1`) [MinskyPapert1969],
[ODonnell2014]. -/
theorem not_isPTF_minskyPapert_of_lt {m d : ℕ} (hd : d < m) :
    ¬ IsPTF d (tribes (4 * m ^ 2) m) := fun hptf =>
  hd.not_ge (le_of_isPTF_tribes le_rfl
    ((Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans_eq (by ring)) hptf)

/-! ### Depth-2 AC⁰ separations against sub-`n ^ (1 / 3)` PTFs -/

/-- The `n`-th slice of the Minsky–Papert language: `tribes (4 * m ^ 2) m` when
`n = m * (4 * m ^ 2)` and constant `false` otherwise. -/
private noncomputable def minskyPapertSlice (n : ℕ) : BitString n → Bool :=
  open scoped Classical in
  if h : ∃ m : ℕ, m * (4 * m ^ 2) = n then
    fun x => tribes (4 * (Nat.find h) ^ 2) (Nat.find h)
      (fun i => x (Fin.cast (Nat.find_spec h) i))
  else fun _ => false

/-- The Minsky–Papert language: a monotone depth-2 DNF language in `AC0GateDepth 2` whose slices
at length `n = 4 * m ^ 3` require PTF degree `m = (n / 4) ^ (1 / 3)`. -/
noncomputable def minskyPapertLang : Language Bool :=
  Language.ofSlices minskyPapertSlice

private theorem minskyPapert_inj {m₁ m₂ : ℕ} (h : m₁ * (4 * m₁ ^ 2) = m₂ * (4 * m₂ ^ 2)) :
    m₁ = m₂ := by
  have hcube : m₁ ^ 3 = m₂ ^ 3 := by
    have : 4 * m₁ ^ 3 = 4 * m₂ ^ 3 := by linarith
    omega
  exact (Nat.pow_left_strictMono (by decide : 3 ≠ 0)).injective hcube

private theorem tribes_cast_eq {m m' : ℕ} (hm : m' = m)
    (hspec : m' * (4 * m' ^ 2) = m * (4 * m ^ 2)) :
    (fun x : BitString (m * (4 * m ^ 2)) =>
      tribes (4 * m' ^ 2) m' (fun i => x (Fin.cast hspec i))) = tribes (4 * m ^ 2) m := by
  subst hm
  rfl

/-- At input length `m * (4 * m ^ 2) = 4 * m ^ 3`, `minskyPapertLang` evaluates to
`tribes (4 * m ^ 2) m`. -/
theorem minskyPapertLang_slice_cube (m : ℕ) :
    minskyPapertLang.slice (m * (4 * m ^ 2)) = tribes (4 * m ^ 2) m := by
  classical
  rw [minskyPapertLang, Language.slice_ofSlices, minskyPapertSlice]
  have hex : ∃ m' : ℕ, m' * (4 * m' ^ 2) = m * (4 * m ^ 2) := ⟨m, rfl⟩
  rw [dite_eq_left hex]
  exact tribes_cast_eq (minskyPapert_inj (Nat.find_spec hex)) (Nat.find_spec hex)

/-- Identity homomorphism on `Unbounded.signature`, used for constant-`false` circuits. -/
private def unboundedIdHom : Unbounded.signature.Hom Unbounded.signature :=
  ⟨id, fun _ => rfl⟩

private instance : unboundedIdHom.Preserves Unbounded.interpretation Unbounded.interpretation :=
  ⟨fun _ _ => rfl⟩

private theorem exists_tribesCircuit_cast {m n : ℕ} (hspec : m * (4 * m ^ 2) = n) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation
        (single fun x : BitString n => tribes (4 * m ^ 2) m (fun i => x (Fin.cast hspec i))) ∧
      C.depth ≤ 2 ∧ C.size ≤ n + 1 := by
  subst hspec
  refine ⟨tribesCircuit (4 * m ^ 2) m, fun x => funext fun j => ?_, depth_tribesCircuit_le, ?_⟩
  · rw [Fin.eq_zero j, eval_tribesCircuit, single]
    rfl
  · rw [size_tribesCircuit]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact Nat.add_le_add_right (Nat.le_mul_of_pos_right m (by positivity)) 1

private theorem exists_constFalseCircuit (n : ℕ) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single fun _ : BitString n => false) ∧
      C.depth ≤ 2 ∧ C.size ≤ n + 1 :=
  ⟨Unbounded.constCircuit unboundedIdHom false,
    fun _ => funext fun _ => by rw [Unbounded.eval_constCircuit, single],
    (Unbounded.depth_constCircuit_le (φ := unboundedIdHom) false).trans (by omega),
    (Unbounded.size_constCircuit (φ := unboundedIdHom) false).le.trans (Nat.le_add_left 1 n)⟩

/-- `minskyPapertLang` is decided by linear-size depth-2 unbounded fan-in circuits
(`AC0GateDepth 2`). -/
theorem minskyPapertLang_mem_AC0GateDepth_two : minskyPapertLang ∈ AC0GateDepth 2 := by
  classical
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  rw [minskyPapertLang, Language.slice_ofSlices, minskyPapertSlice]
  split_ifs with h
  · exact exists_tribesCircuit_cast (Nat.find_spec h)
  · exact exists_constFalseCircuit n

/-- If `D (m * (4 * m ^ 2)) < m` for some `m`, then `minskyPapertLang` is not computed by
degree-`D n` polynomial threshold functions. -/
theorem not_forall_isPTF_minskyPapertLang {D : ℕ → ℕ}
    (hD : ∃ m : ℕ, D (m * (4 * m ^ 2)) < m) :
    ¬ ∀ n, IsPTF (D n) (minskyPapertLang.slice n) := fun hall =>
  let ⟨m, hm⟩ := hD
  not_isPTF_minskyPapert_of_lt hm (minskyPapertLang_slice_cube m ▸ hall (m * (4 * m ^ 2)))

/-- **AC⁰ depth-2 separation from `o(n ^ (1 / 3))`-degree PTFs**: no degree envelope `D` satisfying
`D n = o(n ^ (1 / 3))` suffices to represent `minskyPapertLang ∈ AC0GateDepth 2` as polynomial
threshold functions [MinskyPapert1969]. -/
theorem not_forall_isPTF_minskyPapertLang_of_littleO {D : ℕ → ℕ}
    (hD : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) < c * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ ∀ n, IsPTF (D n) (minskyPapertLang.slice n) := by
  obtain ⟨N, hN⟩ := hD (1 / 2) (by norm_num)
  set m := max N 1
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hlt_real := hN (m * (4 * m ^ 2))
    ((le_max_left N 1).trans (Nat.le_mul_of_pos_right m (by positivity)))
  have hrpow : ((m * (4 * m ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (m : ℝ) := by
    have h8 : ((m * (4 * m ^ 2) : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ (3 : ℕ) := by
      push_cast
      nlinarith [sq_nonneg (m : ℝ)]
    real_log [h8]
  exact not_forall_isPTF_minskyPapertLang ⟨m, by exact_mod_cast (by linarith : (D _ : ℝ) < m)⟩

/-- **Strict constant-degree PTF hierarchy inside `AC0GateDepth 2`**: for every `d : ℕ`, there is
a depth-2 monotone DNF language in `AC0GateDepth 2` whose every slice is a degree-`(d + 1)` PTF
but not every slice is a degree-`d` PTF [MinskyPapert1969]. -/
theorem exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF (d : ℕ) :
    ∃ L ∈ AC0GateDepth 2,
      (∀ n, IsPTF (d + 1) (L.slice n)) ∧ ¬ (∀ n, IsPTF d (L.slice n)) := by
  let m := d + 1
  let sliceFn : ∀ n, BitString n → Bool := fun n =>
    if h : m * (4 * m ^ 2) = n then
      fun x => tribes (4 * m ^ 2) m (fun i => x (Fin.cast h i))
    else fun _ => false
  refine ⟨Language.ofSlices sliceFn, ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩, fun n => ?_, ?_⟩
  · rw [Language.slice_ofSlices]
    dsimp only [sliceFn]
    split_ifs with h
    · exact exists_tribesCircuit_cast h
    · exact exists_constFalseCircuit n
  · rw [Language.slice_ofSlices]
    dsimp only [sliceFn]
    by_cases h : m * (4 * m ^ 2) = n
    · rw [dite_eq_left h]
      subst h
      exact isPTF_tribes (4 * m ^ 2) m
    · rw [dite_eq_right h]
      exact isPTF_iff.2 ⟨fun _ => 1, fun S hS =>
        fourierCoeff_eq_zero_of_mem_lowDegree (const_mem_lowDegree (d + 1) 1) hS,
        fun _ => by simp⟩
  · intro hall
    have hslice := hall (m * (4 * m ^ 2))
    rw [Language.slice_ofSlices] at hslice
    dsimp only [sliceFn] at hslice
    rw [dite_eq_left rfl] at hslice
    exact not_isPTF_minskyPapert_of_lt (Nat.lt_succ_self d) hslice

end Cslib.BitString
