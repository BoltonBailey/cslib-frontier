/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.FleckWeisman
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.TwoPowWalsh
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit-Exact Block-`AND` Optimality over `ZMod (2 ^ e)`

This module certifies unit-exact `2`-adic valuation attainment for the unsigned Boolean zero-count
divisibility theorem `two_pow_dvd_card_bool_common_zeros` across all `(e ≥ 1, d ≥ 1, n)`, strictly
without `Real` or analytic imports:

* Generating-function residue sums `polyResSum M q c : ℤ[X] →+ ℤ`, relating `(X - 1) ^ L` to
  `fleckSum q L c` (`polyResSum_X_sub_one_pow`) and products `∏ (C (a t) + X)` to weighted
  Boolean cube counts (`polyResSum_prod_C_add_X`).
* Exact zero-count formula `card_block_and_zeros` for sums of disjoint block-`AND` polynomials
  `-c + ∑ t, ∏_{v ∈ B t} X v`.
* Four-regime unit-exact construction `exists_bool_zeros_two_pow_exact_valuation` covering small
  `⌈n / d⌉ ≤ 2 ^ e - 1`, linear `d = 1`, dropped-singleton blocks (`r = 1 ∧ 2 ^ (e - 1) ∣ m`),
  and full `m`-block partitions.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.exists_bool_zeros_two_pow_exact_valuation`: for all `e ≥ 1`,
  `d ≥ 1`, and `n : ℕ`, there exists `P : MvPolynomial (Fin n) (ZMod (2 ^ e))` of total degree at
  most `d` with nonempty zero set attaining exact `2`-adic valuation
  `(n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)`.

## Implementation notes

Expanding `∏_t (C (2 ^ |B t| - 1) + X) = ∏_t (C (2 ^ |B t|) + (X - 1))` around `X - 1` exposes a
dominant `j = 0` term whose `polyResSum` equals `± fleckSum (2 ^ e) m c`, while every higher `j ≥ 1`
term carries an extra power of `2` beyond `μ + 1` via `prime_pow_dvd_fleckSum`.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Polynomial residue sums and disjoint block-`AND` zero counts -/

private noncomputable def polyResSum (M q c : ℕ) : Polynomial ℤ →+ ℤ where
  toFun f := ∑ w ∈ (range (M + 1)).filter (fun w => w % q = c % q), f.coeff w
  map_zero' := by simp
  map_add' f g := by simp only [Polynomial.coeff_add, sum_add_distrib]

section PolyResSum

variable (M q c : ℕ)

private theorem polyResSum_C_mul (a : ℤ) (f : Polynomial ℤ) :
    polyResSum M q c (Polynomial.C a * f) = a * polyResSum M q c f := by
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_C_mul, mul_sum]

private theorem polyResSum_X_pow {M q c w : ℕ} (hw : w ≤ M) :
    polyResSum M q c (Polynomial.X ^ w) = if w % q = c % q then 1 else 0 := by
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_X_pow,
    sum_ite_eq', mem_filter, mem_range, Nat.lt_succ_of_le hw, true_and]

private theorem polyResSum_X_sub_one_pow (L : ℕ) (hLM : L ≤ M) :
    polyResSum M q c ((Polynomial.X - 1 : Polynomial ℤ) ^ L) = (-1 : ℤ) ^ L * fleckSum q L c := by
  have hbin : (Polynomial.X - 1 : Polynomial ℤ) ^ L =
      ∑ w ∈ range (L + 1),
        Polynomial.C ((-1 : ℤ) ^ (L - w) * (L.choose w : ℤ)) * Polynomial.X ^ w := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun w _ => ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, map_one, Polynomial.C_eq_natCast]
    ring
  rw [hbin, map_sum, fleckSum, mul_sum, sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hwL : w ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hw)
  rw [polyResSum_C_mul, polyResSum_X_pow (hwL.trans hLM)]
  by_cases hwq : w % q = c % q
  · rw [ite_eq_left hwq, ite_eq_left hwq, ← neg_one_pow_eq_ite, mul_one, ← mul_assoc, ← pow_add,
      show L + w = L - w + 2 * w by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · rw [ite_eq_right hwq, ite_eq_right hwq, mul_zero]

private theorem polyResSum_prod_C_add_X {k : ℕ} (hkM : k ≤ M) (a : Fin k → ℤ) :
    polyResSum M q c (∏ t : Fin k, (Polynomial.C (a t) + Polynomial.X)) =
      ∑ y ∈ (univ : Finset (Fin k → Bool)).filter (fun y => boolCubeWeight y % q = c % q),
        ∏ t : Fin k, if y t = true then (1 : ℤ) else a t := by
  have hfac (t : Fin k) : Polynomial.C (a t) + Polynomial.X =
      ∑ b : Bool, Polynomial.C (if b = true then (1 : ℤ) else a t) *
        Polynomial.X ^ (if b = true then 1 else 0) := by
    simp [add_comm]
  simp_rw [hfac]
  rw [Fintype.prod_sum, map_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, ← card_filter, ← boolCubeWeight,
    polyResSum_C_mul, polyResSum_X_pow ((boolCubeWeight_le y).trans hkM)]
  split_ifs <;> ring

end PolyResSum

private theorem evalOnBool_block_and_sum_eq_zero_iff {n k q : ℕ} (c : ℕ)
    (B : Fin k → Finset (Fin n)) (x : Fin n → Bool) :
    evalOnBool (-C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v) x = 0 ↔
      boolCubeWeight (fun t : Fin k => decide (∀ v ∈ B t, x v = true)) % q = c % q := by
  have hPev : evalOnBool (-C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v) x =
      ((boolCubeWeight (fun t : Fin k => decide (∀ v ∈ B t, x v = true)) : ℕ) : ZMod q) -
        (c : ZMod q) := by
    simp only [evalOnBool, map_add, map_neg, eval_C, map_sum]
    rw [sub_eq_neg_add, sum_congr rfl fun t _ => eval_block_and (B t) x,
      boolCubeWeight, card_filter, Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun t _ => by by_cases h : ∀ v ∈ B t, x v = true <;> simp [h]
  rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']

private theorem card_block_and_zeros {n k q : ℕ} (c : ℕ) (B : Fin k → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂)) :
    ((univ.filter fun x : Fin n → Bool =>
        evalOnBool (-C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v) x = 0).card : ℤ) =
      (2 : ℤ) ^ (n - (univ.biUnion B).card) *
        polyResSum k q c
          (∏ t : Fin k, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X)) := by
  set covered := univ.biUnion B
  let rest := (univ : Finset (Fin n)) \ covered
  set P : MvPolynomial (Fin n) (ZMod q) := -C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v
  rw [polyResSum_prod_C_add_X k q c le_rfl]
  let proj : (Fin n → Bool) → (Fin k → Bool) := fun x t => decide (∀ v ∈ B t, x v = true)
  let B' : Fin (k + 1) → Finset (Fin n) := Fin.lastCases rest B
  have hdisj' : ∀ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ → Disjoint (B' i₁) (B' i₂) :=
    Fin.lastCases
      (Fin.lastCases (fun h => absurd rfl h) fun t₂ _ => by
        simp only [B', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact Disjoint.mono_right (subset_biUnion_of_mem B (mem_univ t₂)) disjoint_sdiff_self_left)
      (fun t₁ => Fin.lastCases
        (fun _ => by
          simp only [B', Fin.lastCases_last, Fin.lastCases_castSucc]
          exact Disjoint.mono_left (subset_biUnion_of_mem B (mem_univ t₁))
            disjoint_sdiff_self_right)
        (fun t₂ h => by
          simp only [B', Fin.lastCases_castSucc]
          exact hdisj t₁ t₂ fun heq => h (heq ▸ rfl)))
  have hcov' : ∀ v : Fin n, ∃ i : Fin (k + 1), v ∈ B' i := fun v => by
    by_cases hv : v ∈ covered
    · obtain ⟨t, -, hvt⟩ := mem_biUnion.mp hv
      exact ⟨t.castSucc, by simp [B', hvt]⟩
    · exact ⟨Fin.last k, by simp [B', rest, hv]⟩
  have hfib_card (y : Fin k → Bool) :
      ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ) =
        (2 : ℤ) ^ (n - covered.card) *
          ∏ t : Fin k, if y t = true then (1 : ℤ) else (2 : ℤ) ^ (B t).card - 1 := by
    let F : (i : Fin (k + 1)) → ({v : Fin n // v ∈ B' i} → Bool) → ℤ :=
      Fin.lastCases (fun _ => (1 : ℤ))
        (fun t g => if decide (∀ v, g v = true) = y t then 1 else 0)
    have hpt (x : Fin n → Bool) (t : Fin k) :
        proj x t = decide (∀ v : {v : Fin n // v ∈ B' t.castSucc},
          partitionBoolEquiv B' hdisj' hcov' x t.castSucc v = true) :=
      decide_eq_decide.mpr
        ⟨fun h1 v => h1 v.val (by simpa [B'] using v.property),
          fun h1 v hv => h1 ⟨v, by simpa [B'] using hv⟩⟩
    have hterm (x : Fin n → Bool) :
        (if proj x = y then (1 : ℤ) else 0) =
          ∏ i : Fin (k + 1), F i (partitionBoolEquiv B' hdisj' hcov' x i) := by
      rw [Fin.prod_univ_castSucc]
      simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, ← hpt]
      by_cases h : proj x = y
      · rw [ite_eq_left h]
        exact (prod_eq_one fun t _ => ite_eq_left (congr_fun h t)).symm
      · rw [ite_eq_right h]
        obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp h
        exact (prod_eq_zero (mem_univ t₀) (ite_eq_right ht₀)).symm
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_congr rfl fun x _ => hterm x,
      Fintype.sum_equiv (partitionBoolEquiv B' hdisj' hcov') _ (fun f => ∏ i, F i (f i))
        (fun _ => rfl)]
    have hps := Finset.prod_univ_sum
      (fun i : Fin (k + 1) => (univ : Finset ({v : Fin n // v ∈ B' i} → Bool))) F
    rw [Fintype.piFinset_univ] at hps
    rw [← hps, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · simp only [F, B', Fin.lastCases_last, rest, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, card_sdiff_of_subset (subset_univ covered),
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · refine prod_congr rfl fun t _ => ?_
      classical
      simp only [F, Fin.lastCases_castSucc]
      have hall (g : {v : Fin n // v ∈ B' t.castSucc} → Bool) :
          (∀ v, g v = true) ↔ g = fun _ => true :=
        ⟨funext, fun h v => congr_fun h v⟩
      cases hyt : y t
      · simp_rw [decide_eq_false_iff_not, hall]
        have htot : (∑ g : {v : Fin n // v ∈ B' t.castSucc} → Bool,
            ((if g ≠ fun _ => true then (1 : ℤ) else 0) + if g = fun _ => true then 1 else 0)) =
            (2 : ℤ) ^ (B t).card := by
          rw [sum_congr rfl fun g _ =>
            show _ = (1 : ℤ) by by_cases h : g = fun _ => true <;> simp [h]]
          simp [B']
        rw [sum_add_distrib, sum_ite_eq'] at htot
        simp only [mem_univ, ↓reduceIte] at htot
        simp only [reduceCtorEq, ↓reduceIte]
        linarith
      · simp_rw [decide_eq_true_eq, hall]
        simp
  rw [filter_congr fun x _ => evalOnBool_block_and_sum_eq_zero_iff c B x, card_filter,
    Nat.cast_sum, ← sum_fiberwise (g := proj) univ, mul_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  change ∑ x ∈ univ.filter (proj · = y),
      ((if boolCubeWeight (proj x) % q = c % q then 1 else 0 : ℕ) : ℤ) = _
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
  by_cases hy : boolCubeWeight y % q = c % q
  · simp only [hy, ↓reduceIte, Nat.cast_one, mul_one, hfib_card]
  · simp only [hy, ↓reduceIte, Nat.cast_zero, mul_zero]

private theorem ceil_div_le_sub_add (m j A B : ℕ) (hB : 1 ≤ B) :
    (m - A + B - 1) / B ≤ (m - j - A + B - 1) / B + j := by
  have h2 : j ≤ j * B := Nat.le_mul_of_pos_right j hB
  by_cases hle : m - j ≤ A
  · refine ((Nat.div_le_iff_le_mul_add_pred hB).mpr ?_).trans (Nat.le_add_left _ _)
    have := mul_comm B j
    omega
  · have h3 : m - A + B - 1 ≤ (m - j - A + B - 1) + j * B := by omega
    exact (Nat.div_le_div_right h3).trans_eq (Nat.add_mul_div_right _ _ hB)

private theorem dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck {e m L c k b : ℕ}
    (he : 1 ≤ e) (hLm : L ≤ m) (a : ℤ)
    (hexp : k ≤ b + (L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) :
    (2 : ℤ) ^ k ∣ polyResSum m (2 ^ e) c
      (Polynomial.C (a * (2 : ℤ) ^ b) * (Polynomial.X - 1 : Polynomial ℤ) ^ L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [polyResSum_C_mul, polyResSum_X_sub_one_pow m (2 ^ e) c L hLm]
  have hfl : (2 : ℤ) ^ ((L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) ∣
      fleckSum (2 ^ e) L c := by
    simpa using prime_pow_dvd_fleckSum (p := 2) (e := e) he L c
  refine (pow_dvd_pow (2 : ℤ) hexp).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_right hfl _)

private theorem dvd_fleckSum_of_dvd_polyResSum_zero_term {q m a c d k : ℕ}
    (h : (2 : ℤ) ^ k ∣ polyResSum m q c
      (Polynomial.C ((a.choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
        (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 0))) :
    (2 : ℤ) ^ k ∣ fleckSum q m c := by
  rw [Nat.choose_zero_right, mul_zero, pow_zero, Nat.sub_zero, Nat.cast_one, mul_one,
    polyResSum_C_mul, one_mul, polyResSum_X_sub_one_pow m q c m le_rfl] at h
  have hmul := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ m)
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
  exact hmul

private theorem C_two_pow_add_X_sub_one_pow (d k : ℕ) :
    (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1 : Polynomial ℤ)) ^ k =
      ∑ j ∈ range (k + 1),
        Polynomial.C ((k.choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (k - j) := by
  rw [add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, Polynomial.C_pow, ← pow_mul]
  ring

private theorem dvd_sum_polyResSum_succ {e d m a k c : ℕ} (he : 1 ≤ e) (hd2 : 2 ≤ d) :
    (2 : ℤ) ^ ((m - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1) + 1) ∣
      ∑ j ∈ range k,
        polyResSum m (2 ^ e) c
          (Polynomial.C ((a.choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
            (Polynomial.X - 1 : Polynomial ℤ) ^ (m - (j + 1))) := by
  refine Finset.dvd_sum fun j _ =>
    dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (Nat.sub_le _ _) _ ?_
  have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) (2 ^ (e - 1))
    (pow_pos (by norm_num : 0 < 2) _)
  have h2 : 2 * (j + 1) ≤ d * (j + 1) := Nat.mul_le_mul_right _ hd2
  omega

/-! ### Four-regime construction for exact `2`-adic zero-count valuation -/

private theorem card_filter_div_eq_of_mul_le (n d t : ℕ) (hd : 1 ≤ d) (h : (t + 1) * d ≤ n) :
    (univ.filter fun v : Fin n => v.val / d = t).card = d := by
  have heq : (univ.filter fun v : Fin n => v.val / d = t) =
      univ.filter fun v : Fin n => t * d ≤ v.val ∧ v.val < (t + 1) * d := by
    refine filter_congr fun v _ => ?_
    rw [← Nat.le_div_iff_mul_le hd, ← Nat.div_lt_iff_lt_mul hd]
    omega
  rw [heq, Fin.card_filter_val_Ico h, add_one_mul, Nat.add_sub_cancel_left]

private theorem totalDegree_block_and_sum_le {n k e d : ℕ} (he : 1 ≤ e) (c : ℕ)
    (B : Fin k → Finset (Fin n)) (hBcard : ∀ t : Fin k, (B t).card ≤ d) :
    (-C (c : ZMod (2 ^ e)) + ∑ t : Fin k, ∏ v ∈ B t, X v :
      MvPolynomial (Fin n) (ZMod (2 ^ e))).totalDegree ≤ d := by
  have : Fact (1 < 2 ^ e) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun t _ =>
    (totalDegree_finsetProd _ _).trans (by simpa [totalDegree_X] using hBcard t)))
  rw [totalDegree_neg, totalDegree_C]
  exact Nat.zero_le d

private theorem exists_bool_zeros_two_pow_of_witness {e d n : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) (ZMod (2 ^ e))) (hPdeg : P.totalDegree ≤ d)
    (hndvd : ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have hdvd : 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
    have h := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := 2 ^ (e - 1) * d)
      (Nat.mul_pos (pow_pos (by norm_num) _) hd) (fun _ => e) (fun _ => d) (fun _ => he)
      (fun _ => P) (fun _ => hPdeg) (fun _ => le_rfl)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
      forall_const] using h
  exact ⟨P, hPdeg, Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _), hdvd, hndvd⟩

/-- Regime 1: when `⌈n / d⌉ ≤ 2 ^ e - 1`, `μ = 0` and `-m + ∑ block-AND` vanishes uniquely at
`trueⁿ`. -/
private theorem exists_bool_zeros_two_pow_small {e d n : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (hm_small : (n + d - 1) / d ≤ 2 ^ e - 1) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have hμ0 : (n - (2 ^ e - 1) * d + q * d - 1) / (q * d) = 0 := by
    rw [← ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos, Nat.sub_eq_zero_of_le hm_small, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (m : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
  refine exists_bool_zeros_two_pow_of_witness he hd P
    (totalDegree_block_and_sum_le he m B fun t => Fin.card_filter_div_eq_le (by omega) t.val) ?_
  have hsingle : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) = {fun _ => true} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, P,
      evalOnBool_block_and_sum_eq_zero_iff]
    set y : Fin m → Bool := fun t => decide (∀ v ∈ B t, x v = true)
    have hyle : boolCubeWeight y ≤ m := boolCubeWeight_le y
    have h2epos : 0 < 2 ^ e := pow_pos (by norm_num) e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun hcnt => funext fun v => ?_, fun h => by simp [h, y, boolCubeWeight]⟩
    have hfilt : (univ.filter fun t : Fin m => y t = true) = univ :=
      Finset.eq_univ_of_card _ (by simpa [boolCubeWeight] using hcnt)
    have ht : (⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩ : Fin m) ∈
        univ.filter fun t : Fin m => y t = true := hfilt.symm ▸ mem_univ _
    exact (decide_eq_true_eq.mp (mem_filter.mp ht).2) v (mem_filter.mpr ⟨mem_univ v, rfl⟩)
  rw [hsingle, card_singleton, hμ0]
  decide

/-- Regime 2: when `d = 1`, the linear polynomial `-c + ∑_v X v` has zero count
`± fleckSum (2 ^ e) n c`. -/
private theorem exists_bool_zeros_two_pow_deg_one {e n : ℕ} (he : 1 ≤ e) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ 1 ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * 1 + 2 ^ (e - 1) * 1 - 1) / (2 ^ (e - 1) * 1)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * 1 + 2 ^ (e - 1) * 1 - 1) / (2 ^ (e - 1) * 1) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < 2 ^ e) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  let μ := (n - (2 ^ e - 1) * 1 + 2 ^ (e - 1) * 1 - 1) / (2 ^ (e - 1) * 1)
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he n
  have hμ_n : (n - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ := by
    simp [μ]
  rw [hμ_n] at hc_ndvd
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) := -C (c : ZMod (2 ^ e)) + ∑ v : Fin n, X v
  have hPdeg : P.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun v _ => by
      rw [totalDegree_X]))
    rw [totalDegree_neg, totalDegree_C]
    exact Nat.zero_le 1
  refine exists_bool_zeros_two_pow_of_witness he le_rfl P hPdeg ?_
  have hev (x : Fin n → Bool) :
      evalOnBool P x = 0 ↔ boolCubeWeight x % 2 ^ e = c % 2 ^ e := by
    have hP : P = -C (c : ZMod (2 ^ e)) + ∑ v : Fin n, ∏ u ∈ ({v} : Finset (Fin n)), X u := by
      simp [P]
    have hx : (fun t : Fin n => decide (∀ v ∈ ({t} : Finset (Fin n)), x v = true)) = x :=
      funext fun t => by simp
    rw [hP, evalOnBool_block_and_sum_eq_zero_iff, hx]
  have hcard_abs : ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
      (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c := by
    rw [← sum_ite_boolCubeWeight_mod_eq_fleckSum (2 ^ e) n c, mul_sum, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [if_congr (hev x) rfl rfl]
    by_cases h1 : boolCubeWeight x % 2 ^ e = c % 2 ^ e
    · have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      have hw2 : boolCubeWeight x % 2 = c % 2 := by
        rw [← Nat.mod_mod_of_dvd _ h2dvd, ← Nat.mod_mod_of_dvd c h2dvd, h1]
      rw [ite_eq_left h1, ite_eq_left h1, hw2]
      split_ifs <;> simp
    · simp [h1]
  intro hdvd
  have hZ : (2 : ℤ) ^ (μ + 1) ∣ (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c :=
    hcard_abs ▸ (by exact_mod_cast hdvd)
  have hmul := dvd_mul_of_dvd_right hZ (if c % 2 = 0 then (1 : ℤ) else -1)
  have hsq : (if c % 2 = 0 then (1 : ℤ) else -1) *
      ((if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c) = fleckSum (2 ^ e) n c := by
    split_ifs <;> ring
  exact hc_ndvd (hsq ▸ hmul)

/-- Regime 3a: when `2 ≤ d`, `2 ^ e ≤ m`, the final block has size `r = 1`, and `2 ^ (e - 1) ∣ m`,
dropping the singleton last block leaves `1` free variable and `m - 1` full blocks of size `d`. -/
private theorem exists_bool_zeros_two_pow_drop_last {e d n : ℕ}
    (he : 1 ≤ e) (hd2 : 2 ≤ d)
    (hm_ge : 2 ^ e ≤ (n + d - 1) / d)
    (hr1 : n - ((n + d - 1) / d - 1) * d = 1)
    (hqm : 2 ^ (e - 1) ∣ (n + d - 1) / d) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 1 ≤ d := by omega
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  let m' := m - 1
  let μ := (n - (2 ^ e - 1) * d + q * d - 1) / (q * d)
  let μ' := (m' - (2 ^ e - 1) + q - 1) / q
  change 2 ^ e ≤ m at hm_ge
  change n - m' * d = 1 at hr1
  change q ∣ m at hqm
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h2e : 2 * q = 2 ^ e := mul_pow_sub_one (by omega) 2
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  have hμ_rel : μ = μ' + 1 := by
    obtain ⟨q₀, hq₀⟩ := hqm
    have hq₀_ge : 2 ≤ q₀ := by nlinarith
    have h1 : m - (2 ^ e - 1) + q - 1 = (q₀ - 1) * q := by
      rw [Nat.sub_mul, one_mul, mul_comm]
      omega
    have h2 : m' - (2 ^ e - 1) + q - 1 = (q₀ - 2) * q + (q - 1) := by
      have : (q₀ - 2) * q = q * q₀ - 2 * q := by
        rw [Nat.sub_mul, mul_comm q₀ q, mul_comm 2 q]
      omega
    rw [← hμ_eq, h1, Nat.mul_div_left _ hq_pos]
    simp only [μ', h2, mul_comm (q₀ - 2) q, Nat.mul_add_div hq_pos,
      Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
    omega
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m'
  have hμ'_eq : (m' - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ' := by
    simp [μ', q]
  rw [hμ'_eq] at hc_ndvd
  let B : Fin m' → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBcard (t : Fin m') : (B t).card = d :=
    card_filter_div_eq_of_mul_le n d t.val hd
      ((Nat.mul_le_mul_right d t.isLt).trans (by omega))
  have hBdisj : ∀ t₁ t₂ : Fin m', t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ h =>
    disjoint_filter_div_eq h
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (c : ZMod (2 ^ e)) + ∑ t : Fin m', ∏ v ∈ B t, X v
  refine exists_bool_zeros_two_pow_of_witness he hd P
    (totalDegree_block_and_sum_le he c B fun t => le_of_eq (hBcard t)) ?_
  have hfree : n - (univ.biUnion B).card = 1 := by
    rw [card_biUnion fun t₁ _ t₂ _ h => hBdisj t₁ t₂ h]
    simp only [hBcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hcount := card_block_and_zeros (q := 2 ^ e) c B hBdisj
  simp only [hfree, pow_one, hBcard] at hcount
  intro hdvd
  have hZ : (2 : ℤ) ^ (μ + 1) ∣
      (2 : ℤ) * polyResSum m' (2 ^ e) c
        (∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X)) :=
    hcount ▸ (by exact_mod_cast hdvd)
  rw [show μ + 1 = (μ' + 1) + 1 by omega, pow_succ'] at hZ
  have hres := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hZ
  have hpoly : ∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X) =
      (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ m' := by
    rw [prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [map_sub, map_one]
    ring
  rw [hpoly, C_two_pow_add_X_sub_one_pow, map_sum, sum_range_succ'] at hres
  exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term
    ((dvd_add_right (dvd_sum_polyResSum_succ he hd2)).mp hres))

/-- Expands `∏_{t < m} (C (2 ^ (B t).card - 1) + X)` around `X - 1` when `m - 1` blocks have
size `d` and the final block `tLast` has size `r`. -/
private theorem prod_C_two_pow_sub_one_add_X_eq {n m d r : ℕ} (hm_pos : 1 ≤ m)
    (B : Fin m → Finset (Fin n)) (tLast : Fin m)
    (hBcard_lt : ∀ t : Fin m, t ≠ tLast → (B t).card = d)
    (hBcard_last : (B tLast).card = r) :
    ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
      (∑ j ∈ range ((m - 1) + 1),
        Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (m - j)) +
      ∑ j ∈ range m,
        Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 1 - j) := by
  have hsplit : ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
      (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ (m - 1) *
        (Polynomial.C ((2 : ℤ) ^ r) + (Polynomial.X - 1)) := by
    rw [← mul_prod_erase univ _ (mem_univ tLast), hBcard_last, mul_comm]
    congr 1
    · rw [prod_congr rfl fun t ht => show
          Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X =
            Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1) by
          rw [hBcard_lt t (ne_of_mem_erase ht), map_sub, map_one]
          ring,
        prod_const, card_erase_of_mem (mem_univ tLast), card_univ, Fintype.card_fin]
    · rw [map_sub, map_one]
      ring
  rw [hsplit, C_two_pow_add_X_sub_one_pow, mul_add, sum_mul, sum_mul, add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m - 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [mul_assoc, ← pow_succ, show m - 1 - j + 1 = m - j by omega]
  · rw [Nat.sub_add_cancel hm_pos]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]
    ring

/-- Regime 3b: when `2 ≤ d`, `2 ^ e ≤ m`, and `(r ≥ 2 ∨ ¬ 2 ^ (e - 1) ∣ m)`, using all `m` blocks
(`m - 1` of size `d` plus one final block of size `r`) attains exact `2`-adic valuation `μ`. -/
private theorem exists_bool_zeros_two_pow_full_blocks {e d n : ℕ}
    (he : 1 ≤ e) (hd2 : 2 ≤ d)
    (hm_ge : 2 ^ e ≤ (n + d - 1) / d)
    (hndrop : ¬ (n - ((n + d - 1) / d - 1) * d = 1 ∧ 2 ^ (e - 1) ∣ (n + d - 1) / d)) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 1 ≤ d := by omega
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  let r := n - (m - 1) * d
  let μ := (n - (2 ^ e - 1) * d + q * d - 1) / (q * d)
  change 2 ^ e ≤ m at hm_ge
  change ¬ (r = 1 ∧ q ∣ m) at hndrop
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h2e : 2 * q = 2 ^ e := mul_pow_sub_one (by omega) 2
  have hm_pos : 1 ≤ m := le_trans (pow_pos (by norm_num : 0 < 2) e) hm_ge
  have hn_gt : (m - 1) * d < n := by
    have h1 := (Nat.le_div_iff_mul_le hd).mp (le_refl m)
    have h2 : (m - 1) * d + d = m * d := by rw [← add_one_mul, Nat.sub_add_cancel hm_pos]
    omega
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m
  rw [show (m - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ by
    simpa [q] using hμ_eq] at hc_ndvd
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  let tLast : Fin m := ⟨m - 1, by omega⟩
  have hcov : univ.biUnion B = univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact ⟨⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt hd⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  have hBcard_ne (t : Fin m) (hne : t ≠ tLast) : (B t).card = d :=
    card_filter_div_eq_of_mul_le n d t.val hd
      ((Nat.mul_le_mul_right d
        (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt t.isLt) fun h => hne (Fin.ext h))).trans hn_gt.le)
  have hBcard_last : (B tLast).card = r := by
    have hsum : n = ∑ t : Fin m, (B t).card := by
      rw [← card_biUnion fun _ _ _ _ h => disjoint_filter_div_eq h, hcov, card_univ,
        Fintype.card_fin]
    rw [← add_sum_erase univ _ (mem_univ tLast),
      sum_congr rfl fun t ht => hBcard_ne t (ne_of_mem_erase ht),
      sum_const, card_erase_of_mem (mem_univ tLast), card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    omega
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (c : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
  refine exists_bool_zeros_two_pow_of_witness he hd P
    (totalDegree_block_and_sum_le he c B fun t => Fin.card_filter_div_eq_le hd t.val) ?_
  have hcount := card_block_and_zeros (q := 2 ^ e) c B fun _ _ => disjoint_filter_div_eq
  rw [hcov, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul,
    prod_C_two_pow_sub_one_add_X_eq hm_pos B tLast hBcard_ne hBcard_last,
    map_add, map_sum, map_sum, sum_range_succ'] at hcount
  intro hdvd
  have hall : (2 : ℤ) ^ (μ + 1) ∣
      ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) := by
    exact_mod_cast hdvd
  rw [hcount] at hall
  have hdvd2 : (2 : ℤ) ^ (μ + 1) ∣
      ∑ j ∈ range m, polyResSum m (2 ^ e) c
        (Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
          (Polynomial.X - 1) ^ (m - 1 - j)) := by
    refine Finset.dvd_sum fun j _ =>
      dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ ?_
    change μ + 1 ≤ d * j + r + (m - 1 - j - (2 ^ e - 1) + q - 1) / q
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [mul_zero, zero_add, Nat.sub_zero]
      by_cases hr2 : 2 ≤ r
      · have := ceil_div_le_sub_add m 1 (2 ^ e - 1) q hq_pos
        omega
      · have hndvd_q : ¬ q ∣ m := fun hqm => hndrop ⟨by omega, hqm⟩
        have hmod_pos : 0 < (m - q) % q := Nat.pos_of_ne_zero fun h0 =>
          hndvd_q ((show m = m - q + q by omega) ▸ dvd_add (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
        have hdiv := Nat.div_add_mod (m - q) q
        have hlt := Nat.mod_lt (m - q) hq_pos
        have hμ_same : μ = (m - 1 - (2 ^ e - 1) + q - 1) / q := by
          rw [← hμ_eq, show m - (2 ^ e - 1) + q - 1 = m - q by omega,
            show m - 1 - (2 ^ e - 1) + q - 1 = q * ((m - q) / q) + ((m - q) % q - 1) by omega,
            Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : (m - q) % q - 1 < q), add_zero]
        omega
    · have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) q hq_pos
      have h2 : 2 * j ≤ d * j := Nat.mul_le_mul_right j hd2
      rw [show m - (j + 1) = m - 1 - j by omega] at h1
      omega
  exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term
    ((dvd_add_right (hμ_eq ▸ dvd_sum_polyResSum_succ he hd2)).mp ((dvd_add_left hdvd2).mp hall)))

/-- **Unit-exact block-`AND` optimality of unsigned `ZMod (2 ^ e)` Boolean zero-count
divisibility:** attained with nonempty zero set and exact `2`-adic valuation
`(n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)` for all `e ≥ 1`, `d ≥ 1`, and
`n : ℕ`. -/
theorem exists_bool_zeros_two_pow_exact_valuation {e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  by_cases hm_small : (n + d - 1) / d ≤ 2 ^ e - 1
  · exact exists_bool_zeros_two_pow_small he hd hm_small
  · push Not at hm_small
    by_cases hd1 : d = 1
    · subst hd1
      exact exists_bool_zeros_two_pow_deg_one he
    · have hd2 : 2 ≤ d := by omega
      have hm_ge : 2 ^ e ≤ (n + d - 1) / d := by omega
      by_cases hdrop : n - ((n + d - 1) / d - 1) * d = 1 ∧ 2 ^ (e - 1) ∣ (n + d - 1) / d
      · exact exists_bool_zeros_two_pow_drop_last he hd2 hm_ge hdrop.left hdrop.right
      · exact exists_bool_zeros_two_pow_full_blocks he hd2 hm_ge hdrop

end Cslib.NumberTheory.BooleanAxKatz
