/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Moments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp

/-!
# Sharp central moment bounds and Goldreich's Lemma D.6

This module proves a sharp `2 * t`-th central moment bound for sums of `[0, 1]`-valued random
variables under `2 * t`-wise independence and derives Goldreich's simultaneous bucket-concentration
lemma for `n`-wise independent hash families (`Goldreich2007DraftR6`, Lemma D.6, printed p. 587 /
PDF p. 79).

## Proof overview

1. **Exact fiber-size counting**: Expanding the `2 * t`-th power of a centered `[0, 1]` sum under
   `2 * t`-wise independence discards every tuple having a singleton fiber. Grouping the remaining
   tuples by their `r`-element image (`1 ≤ r ≤ t`) counts surjections `Fin (2 * t) → Fin r` whose
   every fiber has size at least `2`. Using `2 * 6 ^ j ≤ (j + 2)! * (j + 1)` and induction on `r`
   yields the closed-form bound
   `#{f : Fin n → Fin r | ∀ y, 2 ≤ #{j | f j = y}} * 2 ^ r * 6 ^ (n - 2 * r) ≤ n! * C(n-1, 2r-1)`,
   which together with `Cslib.Probability.factorial_mul_sum_powersetCard_prod_le` eliminates the
   `2 * 3 ^ t` slack present in `Cslib.Probability.expect_sum_sub_expect_pow_le`.
2. **Sharp `2 * t`-th moment bound**
   (`IsKWiseIndependentHash.expect_sum_sub_expect_pow_le_mul_pow`):
   When `2 * t ≤ μ`, homogeneity reduces the sum over `r ∈ [1, t]` to `μ = 2 * t`. For `t ≥ 5`,
   setting `u = (7 * t + 4) / 8`, bounding `t ^ r / r! ≤ (t / u) ^ r * (u ^ u / u!)` via
   `Nat.factorial_mul_pow_le`, collapsing the odd binomial sum, and applying monotonicity of
   `Stirling.stirlingSeq` gives `𝔼 [(∑ (g - 𝔼 g)) ^ (2 * t)] ≤ (t * μ) ^ t`.
3. **Goldreich Lemma D.6** (`IsKWiseIndependentHash.dens_exists_bucket_not_mem_Ioo_le`):
   For every `n m : ℕ`, every `n`-wise independent family `h : ι → BitString n → BitString m`,
   every nonempty `S : Finset (BitString n)`, and every `ε ∈ (0, 1]`, at most a
   `2 ^ m * (n * 2 ^ m / (ε ^ 2 * #S)) ^ (n / 2)` fraction of seeds fail Eq. (D.7) for some bucket
   `y : BitString m`. Notice `m ≤ n` is not needed (when `m > n`, the right-hand side is already at
   least `1`). When `n = 2 * t` is even, Markov's inequality on the `2 * t`-th moment applies
   directly; when `n = 2 * t + 1` is odd, restricting to `2 * t`-wise independence and combining
   the sharp `(t * μ) ^ t` moment bound with `ε ^ 2 * μ ≤ #S / 2 ^ m ≤ 2 ^ (2 * t)` (for `m ≥ 1`)
   gives `(t / (ε ^ 2 * μ)) ^ t ≤ ((2 * t + 1) / (ε ^ 2 * μ)) ^ ((2 * t + 1) / 2)`.

## Main results

* `Cslib.Probability.IsKWiseIndependentHash.expect_sum_sub_expect_pow_le_mul_pow`: sharp `2 * t`-th
  central moment bound `𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * t) ≤ (t * μ) ^ t` for
  `2 * t ≤ μ`.
* `Cslib.Probability.IsKWiseIndependentHash.dens_abs_sum_sub_expect_le_mul_pow`: Markov tail bound
  `(t * μ / a ^ 2) ^ t` under `2 * t`-wise independence when `2 * t ≤ μ` and `0 < a`.
* `Cslib.Probability.IsKWiseIndependentHash.dens_exists_bucket_not_mem_Ioo_le`: Goldreich's
  Lemma D.6 simultaneous bucket concentration bound for all `n` (even and odd) and all `m`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Appendices (draft `r6.pdf`,
  May 2007)][Goldreich2007DraftR6], Lemma D.6 (printed p. 587 / PDF p. 79)
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-! ### Combinatorial bound on surjections with fibers of size at least 2 -/

private theorem sum_mul_choose_sub (n q : ℕ) :
    ∑ j ∈ range (n + 1), j * (n - j).choose q = (n + 1).choose (q + 2) := by
  induction n generalizing q with
  | zero => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases q with
    | zero => simp [Nat.choose_two_right, Finset.sum_range_id]
    | succ q =>
      rw [sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero,
        Finset.sum_congr rfl fun j hj => by
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [show n + 1 - j = (n - j) + 1 by omega, Nat.choose_succ_succ', mul_add],
        sum_add_distrib, ih q, ih (q + 1), show q + 1 + 2 = (q + 2) + 1 by omega,
        ← Nat.choose_succ_succ']

private theorem two_mul_six_pow_le_factorial_mul_succ (j : ℕ) :
    2 * 6 ^ j ≤ (j + 2).factorial * (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc 2 * 6 ^ (j + 1) = (2 * 6 ^ j) * 6 := by ring
      _ ≤ ((j + 2).factorial * (j + 1)) * 6 := by gcongr
      _ = (j + 2).factorial * ((j + 1) * 6) := by ring
      _ ≤ (j + 2).factorial * ((j + 3) * (j + 2)) :=
          Nat.mul_le_mul_left _ (by nlinarith [Nat.le_mul_self j])
      _ = (j + 3).factorial * (j + 2) := by
          rw [Nat.factorial_succ (j + 2)]
          ring

/-- Functions `Fin n → Fin r` whose every fiber has size at least `2`. -/
private abbrev validSurj (n r : ℕ) : Finset (Fin n → Fin r) :=
  univ.filter fun f => ∀ y : Fin r, 2 ≤ #{j : Fin n | f j = y}

private theorem card_validSurj_fiber {n r : ℕ} (A : Finset (Fin n)) (hA : 2 ≤ #A) :
    #{f ∈ validSurj n (r + 1) | (univ.filter fun j => f j = Fin.last r) = A} =
      #(validSurj (n - #A) r) := by
  classical
  let e : ↥(Aᶜ) ≃ Fin (n - #A) :=
    Aᶜ.equivFin.trans (finCongr (by rw [card_compl, Fintype.card_fin]))
  let fwd (f : Fin n → Fin (r + 1)) (hf : (univ.filter fun j => f j = Fin.last r) = A)
      (i : Fin (n - #A)) : Fin r :=
    (f (e.symm i).val).castPred fun heq => by
      let j : Fin n := (e.symm i).val
      have hnot : j ∉ A := mem_compl.mp (e.symm i).property
      rw [← hf] at hnot
      exact hnot (mem_filter.mpr ⟨mem_univ _, heq⟩)
  let bwd (g : Fin (n - #A) → Fin r) (j : Fin n) : Fin (r + 1) :=
    if hj : j ∈ A then Fin.last r else (g (e ⟨j, mem_compl.mpr hj⟩)).castSucc
  have hfib_eq (f : Fin n → Fin (r + 1)) (hf : (univ.filter fun j => f j = Fin.last r) = A)
      (y : Fin r) : #{i : Fin (n - #A) | fwd f hf i = y} = #{j : Fin n | f j = y.castSucc} :=
    card_bij (fun i _ => (e.symm i).val)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, by
        simpa [fwd, Fin.castSucc_castPred] using congrArg Fin.castSucc (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
      (fun j hj => by
        have hfj : f j = y.castSucc := (mem_filter.mp hj).2
        have hjc : j ∈ Aᶜ := mem_compl.mpr fun hja => by
          rw [← hf] at hja
          exact Fin.castSucc_ne_last y (hfj.symm.trans (mem_filter.mp hja).2)
        exact ⟨e ⟨j, hjc⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext (by simp [fwd, hfj])⟩, by simp⟩)
  refine card_bij (fun f hf => fwd f (mem_filter.mp hf).2)
    (fun f hf => mem_filter.mpr ⟨mem_univ _, fun y =>
      (hfib_eq f (mem_filter.mp hf).2 y).symm ▸ (mem_filter.mp (mem_filter.mp hf).1).2 y.castSucc⟩)
    (fun f₁ hf₁ f₂ hf₂ heq => funext fun j => by
      by_cases hj : j ∈ A
      · have hj1 : j ∈ univ.filter fun j => f₁ j = Fin.last r := (mem_filter.mp hf₁).2 ▸ hj
        have hj2 : j ∈ univ.filter fun j => f₂ j = Fin.last r := (mem_filter.mp hf₂).2 ▸ hj
        exact (mem_filter.mp hj1).2.trans (mem_filter.mp hj2).2.symm
      · simpa [fwd, Fin.castSucc_castPred] using
          congrArg Fin.castSucc (congrFun heq (e ⟨j, mem_compl.mpr hj⟩)))
    (fun g hg => by
      have hlf : (univ.filter fun j => bwd g j = Fin.last r) = A := by
        ext j
        simp only [mem_filter, mem_univ, true_and, bwd]
        split_ifs with hj
        · simp [hj]
        · simp [hj, Fin.castSucc_ne_last]
      have hfb : fwd (bwd g) hlf = g := funext fun k => Fin.ext <| by
        simp [fwd, bwd, mem_compl.mp (e.symm k).property]
      refine ⟨bwd g, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Fin.lastCases
        (by simpa [hlf] using hA) fun y => by
          rw [← hfib_eq (bwd g) hlf y, hfb]
          exact (mem_filter.mp hg).2 y⟩, hlf⟩, hfb⟩)

private theorem card_validSurj_succ (n r : ℕ) :
    #(validSurj n (r + 1)) = ∑ k ∈ Icc 2 (n - 2 * r), n.choose k * #(validSurj (n - k) r) := by
  classical
  let GoodA : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter fun A => 2 ≤ #A ∧ #A ≤ n - 2 * r
  have hmaps : ∀ f ∈ validSurj n (r + 1), (univ.filter fun j => f j = Fin.last r) ∈ GoodA :=
    fun f hf => by
      have hall := (mem_filter.mp hf).2
      have hsum : ∑ y : Fin (r + 1), #{j : Fin n | f j = y} = n := by
        simpa using (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
          fun _ _ => mem_univ _).symm
      rw [Fin.sum_univ_castSucc] at hsum
      have hinit : 2 * r ≤ ∑ i : Fin r, #{j : Fin n | f j = i.castSucc} :=
        (by simp [mul_comm] : 2 * r = ∑ _i : Fin r, 2).trans_le (sum_le_sum fun i _ => hall _)
      exact mem_filter.mpr ⟨mem_univ _, hall (Fin.last r), by lia⟩
  rw [card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl fun A hA => card_validSurj_fiber A (mem_filter.mp hA).2.1,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 2 (n - 2 * r))
      fun A hA => mem_Icc.mpr (mem_filter.mp hA).2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2], sum_const, smul_eq_mul]
  congr 1
  have hpow : {A ∈ GoodA | #A = k} = (univ : Finset (Fin n)).powersetCard k := by
    ext A
    simp only [GoodA, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun ⟨_, hkA⟩ => hkA, fun hkA => ⟨hkA ▸ mem_Icc.mp hk, hkA⟩⟩
  rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]

private theorem card_validSurj_le {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    #(validSurj n r) * 2 ^ r * 6 ^ (n - 2 * r) ≤ n.factorial * (n - 1).choose (2 * r - 1) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hcard : #(validSurj n 1) ≤ 1 := (card_filter_le _ _).trans_eq (by simp)
      have hbase := two_mul_six_pow_le_factorial_mul_succ (n - 2)
      rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hbase
      rw [Nat.zero_add, mul_one, show 2 - 1 = 1 by rfl, Nat.choose_one_right, pow_one]
      calc #(validSurj n 1) * 2 * 6 ^ (n - 2) ≤ 1 * 2 * 6 ^ (n - 2) := by gcongr
        _ ≤ n.factorial * (n - 1) := by simpa using hbase
    · rw [card_validSurj_succ, sum_mul, sum_mul]
      refine (sum_le_sum (g := fun k => n.factorial * ((k - 1) * (n - k - 1).choose (2 * r - 1)))
        fun k hk => ?_).trans ?_
      · obtain ⟨hk2, hkn⟩ := mem_Icc.mp hk
        have hfac2 := two_mul_six_pow_le_factorial_mul_succ (k - 2)
        rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hfac2
        have hih := ih hrpos (show 2 * r ≤ n - k by omega)
        calc n.choose k * #(validSurj (n - k) r) * 2 ^ (r + 1) * 6 ^ (n - 2 * (r + 1))
            = n.choose k * ((2 * 6 ^ (k - 2)) *
                (#(validSurj (n - k) r) * 2 ^ r * 6 ^ (n - k - 2 * r))) := by
              rw [pow_succ, ← show 6 ^ (k - 2) * 6 ^ (n - k - 2 * r) = 6 ^ (n - 2 * (r + 1)) by
                rw [← pow_add]
                congr 1
                omega]
              ring
          _ ≤ n.choose k * ((k.factorial * (k - 1)) *
                ((n - k).factorial * (n - k - 1).choose (2 * r - 1))) := by gcongr
          _ = n.factorial * ((k - 1) * (n - k - 1).choose (2 * r - 1)) := by
              rw [← Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)]
              ring
      · rw [← mul_sum]
        gcongr
        have hinj : Set.InjOn (· - 1) (Icc 2 (n - 2 * r) : Set ℕ) := by
          intro a ha b hb h
          simp only [mem_coe, mem_Icc] at ha hb
          dsimp only at h
          omega
        calc ∑ k ∈ Icc 2 (n - 2 * r), (k - 1) * (n - k - 1).choose (2 * r - 1)
            = ∑ k ∈ Icc 2 (n - 2 * r), (k - 1) * (n - 2 - (k - 1)).choose (2 * r - 1) :=
              Finset.sum_congr rfl fun k hk => by
                have := (mem_Icc.mp hk).1
                congr 2
                omega
          _ = ∑ j ∈ (Icc 2 (n - 2 * r)).image (· - 1), j * (n - 2 - j).choose (2 * r - 1) :=
              (sum_image (f := fun j => j * (n - 2 - j).choose (2 * r - 1)) hinj).symm
          _ ≤ ∑ j ∈ range (n - 2 + 1), j * (n - 2 - j).choose (2 * r - 1) :=
              sum_le_sum_of_subset fun j hj => by
                obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
                have := mem_Icc.mp hk
                exact mem_range.mpr (by omega)
          _ = (n - 1).choose (2 * (r + 1) - 1) := by
              rw [sum_mul_choose_sub]
              congr 1 <;> omega

/-! ### Analytic evaluation at `μ = 2 * t` -/

private theorem sum_choose_odd (t : ℕ) (ht : 1 ≤ t) (A B : ℝ) :
    ∑ r ∈ Icc 1 t, ((2 * t - 1).choose (2 * r - 1) : ℝ) * A ^ (2 * r - 1) * B ^ (2 * t - 2 * r) =
      ((A + B) ^ (2 * t - 1) + (A - B) ^ (2 * t - 1)) / 2 := by
  have hadd : (A + B) ^ (2 * t - 1) + (A - B) ^ (2 * t - 1) =
      ∑ k ∈ range (2 * t), if k % 2 = 1 then
        2 * (((2 * t - 1).choose k : ℝ) * A ^ k * B ^ (2 * t - 1 - k)) else 0 := by
    rw [sub_eq_add_neg, add_pow, add_pow, show 2 * t - 1 + 1 = 2 * t by omega, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < 2 * t := mem_range.mp hk
    split_ifs with hodd
    · rw [(Nat.even_iff.mpr (by omega : (2 * t - 1 - k) % 2 = 0)).neg_pow]
      ring
    · rw [(Nat.odd_iff.mpr (by omega : (2 * t - 1 - k) % 2 = 1)).neg_pow]
      ring
  rw [hadd, ← sum_filter, ← mul_sum, mul_div_cancel_left₀ _ two_ne_zero]
  refine sum_nbij (fun r => 2 * r - 1)
    (fun r hr => by
      have := mem_Icc.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
    (fun r₁ hr₁ r₂ hr₂ h => by
      have := mem_Icc.mp hr₁
      have := mem_Icc.mp hr₂
      dsimp only at h
      omega)
    (fun k hk => by
      have ⟨h1, h2⟩ := mem_filter.mp hk
      have := mem_range.mp h1
      refine ⟨(k + 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega)
    (fun r hr => by
      have := mem_Icc.mp hr
      congr 2
      omega)

private theorem exp_nine_sixteenths_ge : (351 : ℝ) / 200 ≤ Real.exp (9 / 16) := by
  have h16 : ((351 : ℝ) / 200) ^ 16 ≤ (Real.exp (9 / 16)) ^ 16 := by
    rw [← Real.exp_natCast_mul, show (16 : ℕ) * ((9 : ℝ) / 16) = (9 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    calc ((351 : ℝ) / 200) ^ 16 ≤ (2.7182818283 : ℝ) ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 := by
          gcongr
          exact Real.exp_one_gt_d9.le
  exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (by positivity) h16

private theorem base_le_one {a : ℝ} (ha1 : 4 / 5 ≤ a) (ha2 : a ≤ 11 / 12) :
    2 * Real.exp (a - 2) * (1 / Real.sqrt a + 1 / 6) ^ 2 ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hrt_pos : 0 < Real.sqrt a := by positivity
  have hrt : 1 / Real.sqrt a ≤ 13 / (28 * a) + 7 / 13 := by
    field_simp
    nlinarith [sq_nonneg (14 * Real.sqrt a - 13), hsq]
  have hsqrt2 : Real.sqrt 2 ≤ 99 / 70 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hexp : (351 / 200 : ℝ) * (1 + (7 / 8 - a) / 2) ≤ Real.exp (1 - a / 2) := by
    calc (351 / 200 : ℝ) * (1 + (7 / 8 - a) / 2)
        ≤ Real.exp (9 / 16) * Real.exp ((7 / 8 - a) / 2) := by
          gcongr
          · linarith
          · exact exp_nine_sixteenths_ge
          · linarith [Real.add_one_le_exp ((7 / 8 - a) / 2)]
      _ = Real.exp (1 - a / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hquad : (99 / 70 : ℝ) * (13 / (28 * a) + 7 / 13 + 1 / 6) ≤
      (351 / 200 : ℝ) * (1 + (7 / 8 - a) / 2) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ha2)]
  have hmain : Real.sqrt 2 * (1 / Real.sqrt a + 1 / 6) ≤ Real.exp (1 - a / 2) :=
    (mul_le_mul hsqrt2 (by linarith) (by positivity) (by norm_num)).trans (hquad.trans hexp)
  calc 2 * Real.exp (a - 2) * (1 / Real.sqrt a + 1 / 6) ^ 2
      = Real.exp (a - 2) * (Real.sqrt 2 * (1 / Real.sqrt a + 1 / 6)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        ring
    _ ≤ Real.exp (a - 2) * Real.exp (1 - a / 2) ^ 2 := by gcongr
    _ = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        convert Real.exp_zero
        push_cast
        ring

private theorem stirling_ratio_le {m u : ℕ} (hu : 1 ≤ u) (hum : u ≤ m) :
    (m.factorial : ℝ) * ((u : ℝ) ^ u / u.factorial) ≤
      Real.sqrt ((m : ℝ) / u) * ((m : ℝ) / Real.exp 1) ^ m * (Real.exp 1) ^ u := by
  have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq u := by
    simpa [Function.comp_apply, Nat.sub_add_cancel hu,
      Nat.sub_add_cancel (show 1 ≤ m by omega)] using
      Stirling.stirlingSeq'_antitone (show u - 1 ≤ m - 1 by omega)
  simp only [Stirling.stirlingSeq] at hanti
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hanti
  have hsq_eq : Real.sqrt (2 * (m : ℝ)) / Real.sqrt (2 * (u : ℝ)) = Real.sqrt ((m : ℝ) / u) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show 0 < Real.sqrt (2 * (u : ℝ)) by positivity)
  calc (m.factorial : ℝ) * (u : ℝ) ^ u * Real.sqrt (2 * (u : ℝ))
      = (m.factorial : ℝ) * (Real.sqrt (2 * (u : ℝ)) * ((u : ℝ) / Real.exp 1) ^ u) *
          (Real.exp 1) ^ u := by
        rw [div_pow]
        field_simp
    _ ≤ (u.factorial : ℝ) * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1) ^ u := by gcongr
    _ = Real.sqrt ((m : ℝ) / u) * ((m : ℝ) / Real.exp 1) ^ m * (Real.exp 1) ^ u *
          u.factorial * Real.sqrt (2 * (u : ℝ)) := by
        rw [← hsq_eq]
        field_simp

private theorem sum_sharp_shift_le {t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    let A : ℝ := Real.sqrt ((t : ℝ) / u)
    let B : ℝ := 1 / 6
    ∑ r ∈ Icc 1 t,
        (((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ)) /
          ((r.factorial : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r)) * (2 * (t : ℝ)) ^ r ≤
      ((2 * t).factorial : ℝ) * ((u : ℝ) ^ u / u.factorial) * A *
        (((A + B) ^ (2 * t - 1) + (A - B) ^ (2 * t - 1)) / 2) := by
  intro A B
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hA_sq : A ^ 2 = (t : ℝ) / u := Real.sq_sqrt (by positivity)
  rw [← sum_choose_odd t ht A B, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hfac : (u : ℝ) ^ r / r.factorial ≤ (u : ℝ) ^ u / u.factorial := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat := Nat.factorial_mul_pow_le u r
    rw [mul_comm u.factorial, mul_comm r.factorial] at hnat
    exact_mod_cast hnat
  have hApow : ((t : ℝ) / u) ^ r = A * A ^ (2 * r - 1) := by
    rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega, pow_mul, hA_sq]
  calc (((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ)) /
          ((r.factorial : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r)) * (2 * (t : ℝ)) ^ r
      = ((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ) *
          (((t : ℝ) / u) ^ r * ((u : ℝ) ^ r / r.factorial)) * B ^ (2 * t - 2 * r) := by
        rw [mul_pow, div_pow, show B ^ (2 * t - 2 * r) = 1 / (6 : ℝ) ^ (2 * t - 2 * r) from
          one_div_pow _ _]
        field_simp
    _ ≤ ((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ) *
          (((t : ℝ) / u) ^ r * ((u : ℝ) ^ u / u.factorial)) * B ^ (2 * t - 2 * r) := by gcongr
    _ = ((2 * t).factorial : ℝ) * ((u : ℝ) ^ u / u.factorial) * A *
          (((2 * t - 1).choose (2 * r - 1) : ℝ) * A ^ (2 * r - 1) * B ^ (2 * t - 2 * r)) := by
        rw [hApow]
        ring

private theorem odd_binom_prefactor_le {a : ℝ} (ha1 : 4 / 5 ≤ a) :
    Real.sqrt 2 * (1 / Real.sqrt a) ^ 2 * (91 / 128 : ℝ) / (1 / Real.sqrt a + 1 / 6) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hrt_pos : 0 < Real.sqrt a := by positivity
  have h89 : (8 : ℝ) / 9 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) ha0.le).mpr (by linarith)
  have hsqrt2 : Real.sqrt 2 ≤ 99 / 70 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [div_le_iff₀ (by positivity), one_mul]
  field_simp
  nlinarith [Real.sq_sqrt ha0.le]

private theorem sum_sharp_bound_at_two_mul (t : ℕ) (ht : 1 ≤ t) :
    ∑ r ∈ Icc 1 t,
        (((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ)) /
          ((r.factorial : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r)) * (2 * (t : ℝ)) ^ r ≤
      (2 * (t : ℝ) ^ 2) ^ t := by
  by_cases ht5 : t < 5
  · interval_cases t <;> norm_num [Finset.sum_Icc_succ_top, Nat.factorial, Nat.choose]
  push Not at ht5
  set u : ℕ := (7 * t + 4) / 8
  have hu1 : 1 ≤ u := by omega
  have ht0 : (0 : ℝ) < t := by positivity
  have hu0 : (0 : ℝ) < u := by positivity
  have ha1 : (4 : ℝ) / 5 ≤ (u : ℝ) / t := (div_le_div_iff₀ (by norm_num) ht0).mpr <|
    by exact_mod_cast (show 4 * t ≤ u * 5 by omega)
  have ha2 : (u : ℝ) / t ≤ 11 / 12 := (div_le_div_iff₀ ht0 (by norm_num)).mpr <| by
    have : u ≤ t - 1 := by omega
    exact_mod_cast (show u * 12 ≤ 11 * t by omega)
  set a : ℝ := (u : ℝ) / t
  set A : ℝ := Real.sqrt ((t : ℝ) / u)
  set B : ℝ := 1 / 6
  have hA_eq : A = 1 / Real.sqrt a := by
    dsimp only [A, a]
    rw [Real.sqrt_div ht0.le, Real.sqrt_div hu0.le, one_div_div]
  have hAB_nn : 0 ≤ A - B := by
    have hA_ge : 1 ≤ A := (Real.le_sqrt (by norm_num) (by positivity)).mpr <| by
      rw [one_pow, le_div_iff₀ hu0]
      linarith [(div_le_iff₀ ht0).mp ha2]
    dsimp only [B]
    linarith
  have hodd : ((A + B) ^ (2 * t - 1) + (A - B) ^ (2 * t - 1)) / 2 ≤
      (91 / 128 : ℝ) * (A + B) ^ (2 * t - 1) := by
    have hA_le : A ≤ 7 / 6 := (Real.sqrt_le_left (by norm_num)).mpr <| by
      rw [div_le_iff₀ hu0]
      linarith [(div_le_div_iff₀ (by norm_num) ht0).mp ha1]
    have hrat : (A - B) / (A + B) ≤ 3 / 4 := (div_le_iff₀ (by positivity)).mpr <| by
      dsimp only [B]
      linarith
    have hpow := (pow_le_pow_left₀ (by positivity) hrat (2 * t - 1)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ 2 * t - 1))
    rw [div_pow, div_le_iff₀ (by positivity)] at hpow
    linarith
  have hstirl : ((2 * t).factorial : ℝ) * ((u : ℝ) ^ u / u.factorial) ≤
      Real.sqrt (2 * (t : ℝ) / u) * (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (Real.exp 1) ^ u := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using stirling_ratio_le (m := 2 * t) hu1 (by omega)
  have hpref : Real.sqrt (2 * (t : ℝ) / u) * A * (91 / 128 : ℝ) / (A + B) ≤ 1 := by
    have hsq : Real.sqrt (2 * (t : ℝ) / u) = Real.sqrt 2 * A := by
      dsimp only [A]
      rw [← Real.sqrt_mul (by norm_num), mul_div_assoc]
    rw [hsq, mul_assoc (Real.sqrt 2) A A, ← sq, hA_eq]
    exact odd_binom_prefactor_le ha1
  have hpow_base : (2 * Real.exp (a - 2) * (A + B) ^ 2) ^ t ≤ 1 :=
    pow_le_one₀ (by positivity) (hA_eq ▸ base_le_one ha1 ha2)
  have hexp_comb :
      (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (Real.exp 1) ^ u * (A + B) ^ (2 * t) =
        (2 * (t : ℝ) ^ 2) ^ t * (2 * Real.exp (a - 2) * (A + B) ^ 2) ^ t := by
    have he1 : (Real.exp 1) ^ u / (Real.exp 1) ^ (2 * t) = (Real.exp (a - 2)) ^ t := by
      simp only [← Real.exp_natCast_mul, ← Real.exp_sub]
      congr 1
      dsimp only [a]
      push_cast
      field_simp
    have he2 : (2 * (t : ℝ)) ^ (2 * t) = (2 * (t : ℝ) ^ 2) ^ t * (2 : ℝ) ^ t := by
      rw [← mul_pow, pow_mul]
      congr 1
      ring
    rw [mul_pow (2 * Real.exp (a - 2)), mul_pow 2 (Real.exp (a - 2)), div_pow,
      pow_mul (A + B) 2 t, he2, ← he1]
    ring
  have hodd_nn : 0 ≤ ((A + B) ^ (2 * t - 1) + (A - B) ^ (2 * t - 1)) / 2 := by positivity
  calc ∑ r ∈ Icc 1 t,
          (((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ)) /
            ((r.factorial : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r)) * (2 * (t : ℝ)) ^ r
      ≤ (Real.sqrt (2 * (t : ℝ) / u) * (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (Real.exp 1) ^ u) *
          A * ((91 / 128 : ℝ) * (A + B) ^ (2 * t - 1)) :=
        (sum_sharp_shift_le ht hu1).trans (by gcongr)
    _ = (Real.sqrt (2 * (t : ℝ) / u) * A * (91 / 128 : ℝ) / (A + B)) *
          ((2 * (t : ℝ) ^ 2) ^ t * (2 * Real.exp (a - 2) * (A + B) ^ 2) ^ t) := by
        rw [← hexp_comb, show (A + B) ^ (2 * t) = (A + B) ^ (2 * t - 1) * (A + B) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        have : 0 < A + B := by positivity
        field_simp
    _ ≤ 1 * ((2 * (t : ℝ) ^ 2) ^ t * 1) := by gcongr
    _ = (2 * (t : ℝ) ^ 2) ^ t := by ring

/-- A tuple `f : Fin m → X` whose every image element appears at least twice. -/
private def AllFibersGeTwo {X : Type*} [DecidableEq X] {m : ℕ} (f : Fin m → X) : Prop :=
  ∀ z ∈ univ.image f, 2 ≤ #{j : Fin m | f j = z}

private instance {X : Type*} [DecidableEq X] {m : ℕ} : DecidablePred (@AllFibersGeTwo X _ m) :=
  fun f => Finset.decidableDforallFinset (s := univ.image f)

private theorem card_tuples_image_eq_validSurj {X : Type*} [DecidableEq X] {R T : Finset X}
    {m r : ℕ} (hT : T ∈ R.powersetCard r) :
    #{f ∈ ((Fintype.piFinset fun _ : Fin m => R).filter AllFibersGeTwo).filter
        (fun f => #(univ.image f) = r) | univ.image f = T} = #(validSurj m r) := by
  obtain ⟨hTR, hTc⟩ := mem_powersetCard.mp hT
  let eT : T ≃ Fin r := T.equivFin.trans (finCongr hTc)
  refine card_bij
    (fun f hf j => eT ⟨f j, (mem_filter.mp hf).2 ▸ mem_image_of_mem f (mem_univ j)⟩)
    (fun f hf => by
      refine mem_filter.mpr ⟨mem_univ _, fun y => ?_⟩
      have hfeq :
          (univ.filter fun j : Fin m =>
            eT ⟨f j, (mem_filter.mp hf).2 ▸ mem_image_of_mem f (mem_univ j)⟩ = y) =
          (univ.filter fun j : Fin m => f j = (eT.symm y).val) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, ← eT.eq_symm_apply, Subtype.ext_iff]
      rw [hfeq]
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2 (eT.symm y).val
        ((mem_filter.mp hf).2 ▸ (eT.symm y).property))
    (fun f₁ _ f₂ _ heq => funext fun j => by
      simpa using congrArg (fun u => (eT.symm u).val) (congrFun heq j))
    (fun g hg => by
      let f : Fin m → X := fun j => (eT.symm (g j)).val
      have himg : univ.image f = T := by
        ext z
        simp only [mem_image, mem_univ, true_and, f]
        refine ⟨fun ⟨j, hj⟩ => hj ▸ (eT.symm (g j)).property, fun hz => ?_⟩
        obtain ⟨j, hj⟩ := card_pos.mp
          (lt_of_lt_of_le (by decide) ((mem_filter.mp hg).2 (eT ⟨z, hz⟩)))
        exact ⟨j, by simp [(mem_filter.mp hj).2]⟩
      have hgood : AllFibersGeTwo f := fun z hz => by
        rw [himg] at hz
        have hfeq : (univ.filter fun j : Fin m => f j = z) =
            (univ.filter fun j : Fin m => g j = eT ⟨z, hz⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, f]
          exact ⟨fun h => eT.symm_apply_eq.mp (Subtype.ext h), fun h => by simp [h]⟩
        rw [hfeq]
        exact (mem_filter.mp hg).2 (eT ⟨z, hz⟩)
      exact ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        fun j => hTR (eT.symm (g j)).property, hgood⟩, by rw [himg, hTc]⟩, himg⟩,
        funext fun j => by simp [f]⟩)

namespace IsKWiseIndependentHash

/-- **Sharp `2 * t`-th central moment bound for `[0, 1]`-valued sums under `2 * t`-wise
independence**: when `2 * t ≤ μ` and `∑ z ∈ R, 𝔼 y, g z y ≤ μ`,
`𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * t) ≤ (t * μ) ^ t`.

This sharpens `Cslib.Probability.expect_sum_sub_expect_pow_le` by removing the `2 * 3 ^ t` factor
in the `2 * t ≤ μ` regime. -/
theorem expect_sum_sub_expect_pow_le_mul_pow {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {t : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * t) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (htμ : 2 * (t : ℝ) ≤ μ) :
    𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * t) ≤ ((t : ℝ) * μ) ^ t := by
  classical
  have := hh.nonempty
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hμ0 : 0 ≤ μ := le_trans (by positivity) htμ
  rcases R.eq_empty_or_nonempty with rfl | ⟨z₀, _⟩
  · simp only [Finset.sum_empty, zero_pow (show 2 * t ≠ 0 by omega), Fintype.expect_const]
    positivity
  have : Nonempty Y := ⟨h (Classical.arbitrary ι) z₀⟩
  let p (z : X) : ℝ := 𝔼 y, g z y
  have hp0 : ∀ z ∈ R, 0 ≤ p z := fun z hz => expect_nonneg fun y _ => (hg z hz y).1
  let P := Fintype.piFinset fun _ : Fin (2 * t) => R
  let Valid := P.filter AllFibersGeTwo
  let c (r : ℕ) : ℝ := (((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ)) /
    ((r.factorial : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r))
  have hexp :
      𝔼 i, (∑ z ∈ R, (g z (h i z) - p z)) ^ (2 * t) ≤ ∑ f ∈ Valid, ∏ z ∈ univ.image f, p z := by
    conv_lhs => simp only [sum_pow']
    rw [expect_sum_comm]
    refine (sum_le_sum (g := fun f => if f ∈ Valid then ∏ z ∈ univ.image f, p z else 0)
      fun f hf => ?_).trans_eq
      (by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)])
    have hprod (i : ι) := prod_comp (s := univ) (fun z => g z (h i z) - p z) f
    simp_rw [hprod]
    rw [hh.expect_prod (card_image_le.trans (by simp))
      fun z y => (g z y - p z) ^ #{j : Fin (2 * t) | f j = z}]
    have hfR : univ.image f ⊆ R := image_subset_iff.2 fun j _ => Fintype.mem_piFinset.1 hf j
    split_ifs with hval
    · exact ((le_abs_self _).trans_eq (abs_prod _ _)).trans
        (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z hz =>
          abs_expect_sub_expect_pow_le (g z) (hg z (hfR hz)) ((mem_filter.mp hval).2 z hz))
    · obtain ⟨j, hlt⟩ : ∃ j, #{j' : Fin (2 * t) | f j' = f j} ≤ 1 := by
        simpa [Valid, AllFibersGeTwo, P, hf] using hval
      have hpos : 0 < #{j' : Fin (2 * t) | f j' = f j} := card_pos.mpr ⟨j, by simp⟩
      refine (prod_eq_zero (mem_image_of_mem f (mem_univ j)) ?_).le
      simp_rw [show #{j' : Fin (2 * t) | f j' = f j} = 1 by omega, pow_one]
      exact Fintype.expect_balance _
  have hmaps : ∀ f ∈ Valid, #(univ.image f) ∈ Icc 1 t := fun f hf => by
    have hsum_c : ∑ z ∈ univ.image f, #{j : Fin (2 * t) | f j = z} = 2 * t := by
      simpa using (card_eq_sum_card_image f (univ : Finset (Fin (2 * t)))).symm
    have h2r : 2 * #(univ.image f) ≤ 2 * t :=
      (by simp [mul_comm] : 2 * #(univ.image f) = ∑ _ ∈ univ.image f, 2).trans_le
        ((sum_le_sum (mem_filter.mp hf).2).trans_eq hsum_c)
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨f ⟨0, by omega⟩, mem_image_of_mem f (mem_univ _)⟩, by omega⟩
  have hgroup :
      ∑ f ∈ Valid, ∏ z ∈ univ.image f, p z ≤
        (μ / (2 * (t : ℝ))) ^ t * ∑ r ∈ Icc 1 t, c r * (2 * (t : ℝ)) ^ r := by
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr1, hrt⟩ := mem_Icc.mp hr
    rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f) (t := R.powersetCard r)
      fun f hf => mem_powersetCard.mpr ⟨image_subset_iff.mpr fun j _ =>
        Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hf).1).1 j, (mem_filter.mp hf).2⟩,
      Finset.sum_congr rfl (g := fun T => (#(validSurj (2 * t) r) : ℝ) * ∏ z ∈ T, p z)
        fun T hT => by
        rw [Finset.sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2], sum_const, nsmul_eq_mul]
        exact congrArg (· * _) (by exact_mod_cast card_tuples_image_eq_validSurj hT),
      ← mul_sum]
    have hsurj : (#(validSurj (2 * t) r) : ℝ) ≤ c r * r.factorial := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hreal : (#(validSurj (2 * t) r) : ℝ) * 2 ^ r * 6 ^ (2 * t - 2 * r) ≤
          ((2 * t).factorial : ℝ) * ((2 * t - 1).choose (2 * r - 1) : ℝ) := by
        exact_mod_cast card_validSurj_le (n := 2 * t) hr1 (by omega)
      nlinarith [show (0 : ℝ) < r.factorial by positivity]
    have hsum_le : ∑ T ∈ R.powersetCard r, ∏ z ∈ T, p z ≤ μ ^ r / r.factorial :=
      (le_div_iff₀' (by positivity)).mpr ((factorial_mul_sum_powersetCard_prod_le R p hp0 r).trans
        (pow_le_pow_left₀ (sum_nonneg hp0) hmean r))
    have hμr : μ ^ r ≤ (μ / (2 * (t : ℝ))) ^ t * (2 * (t : ℝ)) ^ r := by
      rw [show μ ^ r = (μ / (2 * (t : ℝ))) ^ r * (2 * (t : ℝ)) ^ r by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]]
      gcongr
      exact (one_le_div (by positivity)).mpr htμ
    have hsum_nn : 0 ≤ ∑ T ∈ R.powersetCard r, ∏ z ∈ T, p z :=
      sum_nonneg fun T hT => prod_nonneg fun z hz => hp0 z ((mem_powersetCard.mp hT).1 hz)
    calc (#(validSurj (2 * t) r) : ℝ) * ∑ T ∈ R.powersetCard r, ∏ z ∈ T, p z
        ≤ (c r * r.factorial) * (μ ^ r / r.factorial) := by gcongr
      _ = c r * μ ^ r := by field_simp
      _ ≤ c r * ((μ / (2 * (t : ℝ))) ^ t * (2 * (t : ℝ)) ^ r) := by gcongr
      _ = (μ / (2 * (t : ℝ))) ^ t * (c r * (2 * (t : ℝ)) ^ r) := by ring
  calc 𝔼 i, (∑ z ∈ R, (g z (h i z) - p z)) ^ (2 * t)
      ≤ (μ / (2 * (t : ℝ))) ^ t * ∑ r ∈ Icc 1 t, c r * (2 * (t : ℝ)) ^ r := hexp.trans hgroup
    _ ≤ (μ / (2 * (t : ℝ))) ^ t * (2 * (t : ℝ) ^ 2) ^ t := by
        gcongr
        exact sum_sharp_bound_at_two_mul t ht
    _ = ((t : ℝ) * μ) ^ t := by
        rw [← mul_pow]
        congr 1
        field_simp

/-- **Sharp `2 * t`-th moment Markov tail bound for `[0, 1]`-valued sums**: under `2 * t`-wise
independence, when `∑ z ∈ R, 𝔼 y, g z y ≤ μ`, `2 * t ≤ μ`, and `0 < a`, the deviation
`|∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)| ≥ a` has seed density at most `(t * μ / a ^ 2) ^ t`. -/
theorem dens_abs_sum_sub_expect_le_mul_pow {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {t : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * t) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (htμ : 2 * (t : ℝ) ≤ μ) (ha : 0 < a) :
    (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ) ≤
      ((t : ℝ) * μ / a ^ 2) ^ t := by
  calc (dens {i | a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|} : ℝ)
      ≤ (𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * t)) / a ^ (2 * t) :=
        dens_le_abs_le_expect_pow_two_mul_div _ t ha
    _ ≤ ((t : ℝ) * μ) ^ t / a ^ (2 * t) := by
        gcongr
        exact hh.expect_sum_sub_expect_pow_le_mul_pow R g hg hmean htμ
    _ = ((t : ℝ) * μ / a ^ 2) ^ t := by rw [div_pow, ← pow_mul]

/-- Parity comparison: `((n / 2) / v) ^ (n / 2) ≤ (n / v) ^ (n / 2 : ℝ)` when
`0 < v ≤ 2 ^ (n - 1)`. -/
private theorem half_div_pow_le_rpow_half {n : ℕ} {v : ℝ} (hv0 : 0 < v)
    (hv : v ≤ (2 : ℝ) ^ (n - 1)) :
    (((n / 2 : ℕ) : ℝ) / v) ^ (n / 2) ≤ ((n : ℝ) / v) ^ ((n : ℝ) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by
        push_cast
        ring,
      Real.rpow_natCast]
    gcongr
    linarith
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hsq : (((k : ℝ) / v) ^ k) ^ 2 ≤ (((2 * k + 1 : ℕ) : ℝ) / v) ^ (2 * k + 1) := by
      have hv_le : v ≤ (2 : ℝ) ^ (2 * k) := by simpa [Nat.add_sub_cancel] using hv
      rw [← pow_mul, mul_comm k 2, div_pow, div_pow,
        div_le_div_iff₀ (by positivity) (by positivity), pow_succ' v, ← mul_assoc]
      gcongr
      calc (k : ℝ) ^ (2 * k) * v ≤ (k : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) := by gcongr
        _ = (2 * (k : ℝ)) ^ (2 * k) := by rw [← mul_pow, mul_comm]
        _ ≤ (2 * (k : ℝ) + 1) ^ (2 * k) * (2 * (k : ℝ) + 1) :=
            (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
              (le_mul_of_one_le_right (by positivity) (by linarith))
        _ = ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
            push_cast
            rw [pow_succ]
    have hrpow_sq : ((((2 * k + 1 : ℕ) : ℝ) / v) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) ^ 2 =
        (((2 * k + 1 : ℕ) : ℝ) / v) ^ (2 * k + 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    exact le_of_sq_le_sq (hrpow_sq ▸ hsq) (by positivity)

/-- **Goldreich's Lemma D.6 (simultaneous bucket concentration under `n`-wise independence)**
[Goldreich2007DraftR6, Lemma D.6, printed p. 587 / PDF p. 79]: for every `n m : ℕ`, every
`n`-wise independent hash family `h : ι → BitString n → BitString m`, every nonempty subset
`S : Finset (BitString n)`, and every `ε ∈ (0, 1]`, at most a
`2 ^ m * (n * 2 ^ m / (ε ^ 2 * #S)) ^ (n / 2)` fraction of seeds `i` fail Eq. (D.7),
`(1 - ε) * (#S / 2 ^ m) < #{x ∈ S | h i x = y} < (1 + ε) * (#S / 2 ^ m)`, for some bucket
`y : BitString m`.

Goldreich states the hypotheses `m ≤ n` and `ε ∈ (0, 1)`; the bound holds unconditionally for all
`m : ℕ` (when `m > n`, the right-hand side is at least `1`) and at the endpoint `ε = 1`. -/
theorem dens_exists_bucket_not_mem_Ioo_le {ι : Type*} [Fintype ι] {n m : ℕ}
    {h : ι → BitString n → BitString m} (hh : IsKWiseIndependentHash n h)
    {S : Finset (BitString n)} (hS : S.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (dens ({i : ι | ¬ ∀ y : BitString m,
      (1 - ε) * ((#S : ℝ) / (2 : ℝ) ^ m) < (#{x ∈ S | h i x = y} : ℝ) ∧
      (#{x ∈ S | h i x = y} : ℝ) < (1 + ε) * ((#S : ℝ) / (2 : ℝ) ^ m)} : Finset ι) : ℝ) ≤
      (2 : ℝ) ^ m * ((n : ℝ) * (2 : ℝ) ^ m / (ε ^ 2 * #S)) ^ ((n : ℝ) / 2) := by
  classical
  set μ : ℝ := (#S : ℝ) / (2 : ℝ) ^ m
  set bad : Finset ι := {i : ι | ¬ ∀ y : BitString m,
    (1 - ε) * μ < (#{x ∈ S | h i x = y} : ℝ) ∧ (#{x ∈ S | h i x = y} : ℝ) < (1 + ε) * μ}
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hμ_pos : 0 < μ := div_pos hSpos (by positivity)
  rw [show (n : ℝ) * (2 : ℝ) ^ m / (ε ^ 2 * #S) = (n : ℝ) / (ε ^ 2 * μ) by
    dsimp only [μ]
    field_simp]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : bad = ∅ := filter_eq_empty_iff.mpr fun i _ => not_not.mpr fun y => by
      rw [filter_true_of_mem fun x _ => Subsingleton.elim (h i x) y, show μ = #S by simp [μ]]
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hemp, dens_empty, NNRat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (by exact_mod_cast dens_le_one : (dens bad : ℝ) ≤ 1).trans
      (by simp [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)])
  by_cases htriv : ε ^ 2 * μ ≤ n
  · have hpow : (1 : ℝ) ≤ ((n : ℝ) / (ε ^ 2 * μ)) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div (by positivity)).mpr htriv) (by positivity)
    exact (by exact_mod_cast dens_le_one : (dens bad : ℝ) ≤ 1).trans
      (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)])
  push Not at htriv
  have hμ_le : μ ≤ (2 : ℝ) ^ (n - 1) := (div_le_iff₀ (by positivity)).mpr <|
    (show (#S : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast (card_le_univ S).trans_eq BitString.card).trans
      ((pow_le_pow_right₀ (by norm_num) (by omega : n ≤ n - 1 + m)).trans_eq (pow_add 2 (n - 1) m))
  have h2t_le_μ : 2 * ((n / 2 : ℕ) : ℝ) ≤ μ := by
    have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    nlinarith [show ε ^ 2 ≤ 1 by nlinarith]
  let ind (y : BitString m) (_ : BitString n) (y' : BitString m) : ℝ := if y' = y then 1 else 0
  have hexp_y (y : BitString m) (x : BitString n) :
      (𝔼 y' : BitString m, ind y x y') = (1 : ℝ) / (2 : ℝ) ^ m := by
    simp only [ind, Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq' univ y,
      ite_eq_left (mem_univ y), BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  let badY (y : BitString m) : Finset ι :=
    {i : ι | ε * μ ≤ |∑ x ∈ S, (ind y x (h i x) - 𝔼 y', ind y x y')|}
  have hbad_sub : bad ⊆ univ.biUnion badY := fun i hi => by
    obtain ⟨y, hy⟩ := not_forall.mp (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨y, mem_univ y, mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
    have hsum : ∑ x ∈ S, (ind y x (h i x) - 𝔼 y', ind y x y') = (#{x ∈ S | h i x = y} : ℝ) - μ := by
      simp_rw [hexp_y, ind, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one_div]
      rfl
    rw [hsum]
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hy ⟨by linarith, by linarith⟩
  have hper_y (y : BitString m) :
      (dens (badY y) : ℝ) ≤ (((n / 2 : ℕ) : ℝ) / (ε ^ 2 * μ)) ^ (n / 2) := by
    have hmean_y : ∑ x ∈ S, (𝔼 y', ind y x y') ≤ μ := by
      simp_rw [hexp_y, sum_const, nsmul_eq_mul, mul_one_div]
      exact le_rfl
    refine ((hh.mono (Nat.mul_div_le n 2)).dens_abs_sum_sub_expect_le_mul_pow S
      (ind y) (fun _ _ y' => by
        dsimp only [ind]
        split_ifs <;> simp)
      hmean_y h2t_le_μ (by positivity)).trans_eq ?_
    congr 1
    field_simp
  have hunion : ((univ.biUnion badY).dens : ℝ) ≤ ∑ y : BitString m, (dens (badY y) : ℝ) := by
    simp_rw [nnratCast_dens, ← sum_div, ← Nat.cast_sum]
    gcongr
    exact_mod_cast card_biUnion_le
  calc (dens bad : ℝ)
      ≤ ((univ.biUnion badY).dens : ℝ) := by exact_mod_cast dens_le_dens hbad_sub
    _ ≤ ∑ y : BitString m, (((n / 2 : ℕ) : ℝ) / (ε ^ 2 * μ)) ^ (n / 2) :=
        hunion.trans (sum_le_sum fun y _ => hper_y y)
    _ = (2 : ℝ) ^ m * (((n / 2 : ℕ) : ℝ) / (ε ^ 2 * μ)) ^ (n / 2) := by
        rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ m * ((n : ℝ) / (ε ^ 2 * μ)) ^ ((n : ℝ) / 2) := by
        gcongr
        exact half_div_pow_le_rpow_half (by positivity) (by nlinarith [show ε ^ 2 ≤ 1 by nlinarith])

/-! ### Non-vacuity and boundary witnesses -/

/-- Even-`n` non-vacuous witness (`n = 6, m = 1, S = univ, ε = 1 / 2`): the Lemma D.6 bound
evaluates to `27 / 32 < 1` while the bad event contains the constant-zero function. -/
private example :
    let h := (id : (BitString 6 → BitString 1) → BitString 6 → BitString 1)
    let bad : Finset (BitString 6 → BitString 1) :=
      {i | ¬ ∀ y : BitString 1,
        (1 - (1 / 2 : ℝ)) * ((#(univ : Finset (BitString 6)) : ℝ) / (2 : ℝ) ^ 1) <
          (#{x ∈ (univ : Finset (BitString 6)) | h i x = y} : ℝ) ∧
        (#{x ∈ (univ : Finset (BitString 6)) | h i x = y} : ℝ) <
          (1 + (1 / 2 : ℝ)) * ((#(univ : Finset (BitString 6)) : ℝ) / (2 : ℝ) ^ 1)}
    0 < (dens bad : ℝ) ∧ (dens bad : ℝ) ≤ (27 : ℝ) / 32 := by
  intro h bad
  refine ⟨?_, ?_⟩
  · have hne : bad.Nonempty := by
      refine ⟨fun _ _ => false, ?_⟩
      simp only [bad, mem_filter, mem_univ, true_and, not_forall, h, id_eq]
      refine ⟨fun _ => true, fun hlt => ?_⟩
      have hemp : ({x ∈ (univ : Finset (BitString 6)) |
          (fun _ : Fin 1 => false) = (fun _ : Fin 1 => true)} : Finset (BitString 6)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro _ _ heq
        exact Bool.false_ne_true (congrFun heq 0)
      rw [hemp, Finset.card_empty, Nat.cast_zero, card_univ, BitString.card] at hlt
      norm_num at hlt
    exact NNRat.cast_pos.mpr hne.dens_pos
  · have hh := isKWiseIndependentHash_id (X := BitString 6) (Y := BitString 1) 6
    have hle := hh.dens_exists_bucket_not_mem_Ioo_le
      (S := univ) univ_nonempty (ε := 1 / 2) (by norm_num) (by norm_num)
    refine hle.trans_eq ?_
    rw [card_univ, BitString.card, show ((6 : ℕ) : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num

/-- Odd-`n` non-vacuous witness (`n = 7, m = 1, S = univ, ε = 1 / 2`): the Lemma D.6 bound is
strictly below `1 / 2 < 1`. -/
private example :
    let h := (id : (BitString 7 → BitString 1) → BitString 7 → BitString 1)
    let bad : Finset (BitString 7 → BitString 1) :=
      {i | ¬ ∀ y : BitString 1,
        (1 - (1 / 2 : ℝ)) * ((#(univ : Finset (BitString 7)) : ℝ) / (2 : ℝ) ^ 1) <
          (#{x ∈ (univ : Finset (BitString 7)) | h i x = y} : ℝ) ∧
        (#{x ∈ (univ : Finset (BitString 7)) | h i x = y} : ℝ) <
          (1 + (1 / 2 : ℝ)) * ((#(univ : Finset (BitString 7)) : ℝ) / (2 : ℝ) ^ 1)}
    (dens bad : ℝ) < (1 : ℝ) / 2 := by
  intro h bad
  have hh := isKWiseIndependentHash_id (X := BitString 7) (Y := BitString 1) 7
  have hle := hh.dens_exists_bucket_not_mem_Ioo_le
    (S := univ) univ_nonempty (ε := 1 / 2) (by norm_num) (by norm_num)
  refine hle.trans_lt ?_
  rw [card_univ, BitString.card]
  have hbase : ((7 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / ((1 / 2 : ℝ) ^ 2 * ((2 ^ 7 : ℕ) : ℝ)) = 7 / 16 := by
    norm_num
  rw [hbase]
  have hpow : ((7 : ℝ) / 16) ^ (((7 : ℕ) : ℝ) / 2) ≤ ((7 : ℝ) / 16) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  linarith [show (2 : ℝ) ^ 1 * ((7 : ℝ) / 16) ^ 3 < 1 / 2 by norm_num]

/-- Counterexample showing `ε ≤ 1` cannot be dropped from `dens_exists_bucket_not_mem_Ioo_le`:
for `n = 5, m = 5, |S| = 1, ε = 31`, every hash puts the unique element of `S` in one bucket
(`count = 1 = (1 + 31) * (1 / 32)`), so `dens = 1`, whereas the Lemma D.6 formula is `< 1`. -/
private example :
    (1 : ℝ) > (2 : ℝ) ^ 5 * ((5 : ℝ) * (2 : ℝ) ^ 5 / ((31 : ℝ) ^ 2 * 1)) ^ ((5 : ℝ) / 2) := by
  set r : ℝ := (5 : ℝ) * (2 : ℝ) ^ 5 / ((31 : ℝ) ^ 2 * 1)
  have hr : 0 ≤ r := by positivity
  have hsq : ((2 : ℝ) ^ 5 * r ^ ((5 : ℝ) / 2)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hr, Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero]
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [r]
    norm_num
  nlinarith [Real.rpow_nonneg hr ((5 : ℝ) / 2)]

end IsKWiseIndependentHash

end Cslib.Probability
