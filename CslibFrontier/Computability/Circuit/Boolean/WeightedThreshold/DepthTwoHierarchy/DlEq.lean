/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoHierarchy.BeigelOmb
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
import CslibFrontier.Computability.Communication.XorSignRank
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chattopadhyay–Mande `DL-EQ` Sign-Rank Lower Bound and `THR_∞ ∘ MAJ ⊂ THR_∞ ∘ THR_∞`

Formalizes the decision list of Equalities (`dlEq`), its `(2 * m + 1)`-gate depth-2 real
threshold circuit, the `2^{Ω(n^{1/4})}` sign-rank lower bound via Krause–Pudlák `NOR_k` fiber
averaging, conjunction approximation, deterministic-`OMB` pair restriction, and Beigel's noisy
jump bound, yielding `¬ ConstDepthAt WeightedThreshold.interpretation 2 ⊆ ThrOfSymClass` and
`ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2` [ChattopadhyayMande2018].
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators Pointwise

/-! ### Decision List of Equalities (`DL-EQ_{m,k}`) and Depth-2 Upper Bound -/

/-- **Decision list of Equalities (`DL-EQ_{m,k}`)** [ChattopadhyayMande2018]: Alice and Bob each
hold `m` bit-strings of width `k`, and the function outputs `omb m (fun i => decide (x i = y i))`.
Equivalently, `dlEq m k x y = omb m (fun i => decide (x i + y i = 0))`. -/
@[expose] def dlEq (m k : ℕ) (x y : Fin m → BitString k) : Bool :=
  omb m (fun i => decide (x i = y i))

/-- Flat `BitString (m * k + m * k)` encoding of `dlEq m k`: the first `m * k` bits encode Alice's
`m` blocks of width `k` via `finProdFinEquiv`, and the second `m * k` bits encode Bob's blocks. -/
@[expose] def dlEqFlat (m k : ℕ) (z : BitString (m * k + m * k)) : Bool :=
  dlEq m k
    (fun i j => z (Fin.castAdd (m * k) (finProdFinEquiv (i, j))))
    (fun i j => z (Fin.natAdd (m * k) (finProdFinEquiv (i, j))))

private theorem decide_eq_from_two_le (a b : ℕ) :
    ((decide ((0 : ℝ) ≤ (a : ℝ) - (b : ℝ))).toNat : ℝ) +
      ((decide ((0 : ℝ) ≤ (b : ℝ) - (a : ℝ))).toNat : ℝ) - 1 =
      ((decide (a = b)).toNat : ℝ) := by
  simp only [sub_nonneg, Nat.cast_le]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.ne, h.le, not_le.mpr h]
  · simp
  · simp [h.ne', h.le, not_le.mpr h]

/-- **`DL-EQ_{m,k}` in depth-2 `THR_∞ ∘ THR_∞` with `2 * m + 1` gates** [ChattopadhyayMande2018]:
each block equality `x_i = y_i` is realized as the sum of two binary-weighted linear thresholds
`1[B(x_i) ≥ B(y_i)] + 1[B(y_i) ≥ B(x_i)] - 1`, and `OMB_m` combines them with weights
`(-1)^i * 2^i`. -/
theorem exists_depthTwo_dlEq (m k : ℕ) :
    ∃ D : Circuit WeightedThreshold.signature (m * k + m * k) 1,
      (∀ z : BitString (m * k + m * k), D.eval interpretation z 0 = dlEqFlat m k z) ∧
      D.depth ≤ 2 ∧
      D.size = 2 * m + 1 := by
  let w_i (i : Fin m) : ℝ := (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val
  let botW (s : ℝ) (i : Fin m) : Fin (m * k + m * k) → ℝ := Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).1 = i then s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
    (fun a => if (finProdFinEquiv.symm a).1 = i then -s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
  let bot (j : Fin (m + m)) : Op := ⟨m * k + m * k, Fin.addCases (botW 1) (botW (-1)) j, 0⟩
  let top : Op := ⟨m + m, Fin.addCases w_i w_i, 1 + ∑ i : Fin m, w_i i⟩
  refine ⟨depthTwo top bot (fun _ => id), fun z => ?_, depth_depthTwo_le _ _ _, by
    rw [size_depthTwo]
    dsimp only [top]
    omega⟩
  let x i j := z (Fin.castAdd (m * k) (finProdFinEquiv (i, j)))
  let y i j := z (Fin.natAdd (m * k) (finProdFinEquiv (i, j)))
  have hsum_block (f : Fin m × Fin k → Bool) (i : Fin m) (s : ℝ) :
      (∑ a : Fin (m * k),
        (if (finProdFinEquiv.symm a).1 = i then s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val else 0)
          * ((f (finProdFinEquiv.symm a)).toNat : ℝ)) =
        s * ((BitString.equivFin k (fun j => f (i, j)) : ℕ) : ℝ) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single_of_mem i (mem_univ i) fun _ _ hne => by simp [hne]]
    simp only [ite_true, BitString.val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hbot_eval (s : ℝ) (i : Fin m) :
      ltfEval (botW s i) 0 z =
        decide ((0 : ℝ) ≤ s * ((BitString.equivFin k (x i) : ℕ) : ℝ) +
          (-s) * ((BitString.equivFin k (y i) : ℕ) : ℝ)) := by
    rw [ltfEval, Fin.sum_univ_add]
    simp only [botW, Fin.addCases_left, Fin.addCases_right]
    have h1 := hsum_block (fun p => z (Fin.castAdd (m * k) (finProdFinEquiv p))) i s
    have h2 := hsum_block (fun p => z (Fin.natAdd (m * k) (finProdFinEquiv p))) i (-s)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]
  rw [eval_depthTwo, interpretation_eq_ltfEval, ltfEval]
  simp only [id_eq, top, bot, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    interpretation_eq_ltfEval, hbot_eval, one_mul, neg_mul, neg_neg, ← sub_eq_add_neg,
    neg_add_eq_sub]
  rw [dlEqFlat, dlEq, omb, ← ltfEval_intCast, ltfEval, Int.cast_one,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    ← le_sub_iff_add_le (α := ℝ), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Iff.of_eq (congrArg (1 ≤ ·) (sum_congr rfl fun i _ => ?_))
  have hdec : decide ((BitString.equivFin k (x i) : ℕ) = (BitString.equivFin k (y i) : ℕ)) =
      decide (x i = y i) :=
    decide_eq_decide.mpr (Fin.val_inj.trans (BitString.equivFin k).injective.eq_iff)
  dsimp only [w_i]
  push_cast
  rw [← hdec, ← decide_eq_from_two_le (BitString.equivFin k (x i)) (BitString.equivFin k (y i))]
  ring

/-! ### Krause–Pudlák `NOR_k` Fiber Averaging and Conjunction Approximation -/

private def ombNorProd (m k : ℕ) (z : Fin m × Fin k → Bool) : Bool :=
  omb m fun i => decide (∀ j : Fin k, z (i, j) = false)

private def norFiber (k : ℕ) (b : Bool) : Finset (BitString k) :=
  if b then {0} else univ.erase 0

private noncomputable def norPhi {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (w : BitString m) : ℝ :=
  ∏ i ∈ T, if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))

private def blockSupp {m k : ℕ} (S : Finset (Fin m × Fin k)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => (univ.filter fun j : Fin k => (i, j) ∈ S).Nonempty

@[local simp]
private theorem card_norFiber (k : ℕ) (b : Bool) :
    #(norFiber k b) = if b then 1 else 2 ^ k - 1 := by
  cases b <;> simp [norFiber]

private theorem card_norFiber_false_real (k : ℕ) :
    (#(norFiber k false) : ℝ) = (2 : ℝ) ^ k - 1 := by
  rw [card_norFiber, ite_eq_right Bool.false_ne_true, Nat.cast_sub Nat.one_le_two_pow]
  norm_cast

private theorem one_le_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast ((by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk : 2 ≤ 2 ^ k)
  linarith

private theorem card_norFiber_pos {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (0 : ℝ) < (#(norFiber k b) : ℝ) := by
  cases b
  · rw [card_norFiber_false_real]
    linarith [one_le_two_pow_sub_one hk]
  · simp

private theorem sum_chi_norFiber {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin k)) (b : Bool) :
    (∑ u ∈ norFiber k b, chi ℝ A u) / (#(norFiber k b) : ℝ) =
      if A.Nonempty then (if b then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))) else 1 := by
  by_cases hA : A.Nonempty
  · rw [ite_eq_left hA]
    cases b with
    | true => simp [norFiber]
    | false =>
      have hadd := Finset.add_sum_erase (univ : Finset (BitString k)) (chi ℝ A) (mem_univ 0)
      rw [chi_zero, sum_chi, ite_eq_right hA.ne_empty] at hadd
      rw [card_norFiber_false_real]
      simp only [norFiber, Bool.false_eq_true, ite_false,
        show ∑ u ∈ univ.erase (0 : BitString k), chi ℝ A u = -1 by linarith, neg_div]
  · rw [ite_eq_right hA, Finset.not_nonempty_iff_eq_empty.mp hA]
    simp only [chi_empty, sum_const, nsmul_eq_mul, mul_one, div_self (card_norFiber_pos hk b).ne']

private theorem avg_chi_piFinset {m k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin m × Fin k))
    (w : BitString m) :
    (∑ z ∈ Fintype.piFinset (fun i : Fin m => norFiber k (w i)),
        chi ℝ S (Function.uncurry z)) /
      (∏ i : Fin m, (#(norFiber k (w i)) : ℝ)) =
      norPhi k (blockSupp S) w := by
  have hchi (z : Fin m → BitString k) : chi ℝ S (Function.uncurry z) =
      ∏ i : Fin m, chi ℝ (univ.filter fun j : Fin k => (i, j) ∈ S) (z i) := by
    rw [show chi ℝ S (Function.uncurry z) =
        ∏ p : Fin m × Fin k, if p ∈ S then (-1 : ℝ) ^ (z p.1 p.2).toNat else 1 by
      simp only [chi, Function.uncurry, Finset.prod_ite_mem, Finset.univ_inter],
      Fintype.prod_prod_type]
    exact prod_congr rfl fun _ _ => by simp only [chi, Finset.prod_filter]
  simp only [hchi]
  rw [← Finset.prod_univ_sum, ← Finset.prod_div_distrib]
  simp only [sum_chi_norFiber hk, norPhi, blockSupp, Finset.prod_filter]

private theorem abs_norPhi_sub_monomial_le {m k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Fin m)) (w : BitString m) :
    |norPhi k T w - monomial ℝ T w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
  have hden1 : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := one_le_two_pow_sub_one hk
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith
  have hinv_le1 : 1 / ((2 : ℝ) ^ k - 1) ≤ 1 := div_le_one_of_le₀ hden1 hden_pos.le
  by_cases hall : ∀ i ∈ T, w i = true
  · rw [norPhi, Finset.prod_eq_one fun i hi => by simp [hall i hi], monomial_apply,
      ite_eq_left hall, sub_self, abs_zero]
    positivity
  · rw [monomial_apply, ite_eq_right hall, sub_zero]
    push Not at hall
    obtain ⟨i₀, hi₀T, hi₀ne⟩ := hall
    rw [norPhi, Finset.abs_prod, ← Finset.mul_prod_erase T _ hi₀T]
    simp only [Bool.eq_false_iff.mpr hi₀ne, Bool.false_eq_true, ite_false, abs_neg,
      abs_of_pos (div_pos one_pos hden_pos)]
    have hrest : (∏ i ∈ T.erase i₀, |if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))|) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
        cases w i <;> simp only [ite_true, Bool.false_eq_true, ite_false, abs_one, le_refl, abs_neg,
          abs_of_pos (div_pos one_pos hden_pos), hinv_le1]
    nlinarith [div_pos one_pos hden_pos]

private theorem signRank_ombNorProd_eq_dlEq (m k : ℕ) :
    signRank (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) = signRank (dlEq m k) := by
  have heq (x y : Fin m × Fin k → Bool) :
      ombNorProd m k (x + y) = dlEq m k (Function.curry x) (Function.curry y) := by
    have hxor (a b : Bool) : (a + b = false) ↔ a = b := by cases a <;> cases b <;> decide
    unfold ombNorProd dlEq
    congr 1
    funext i
    simp only [Pi.add_apply, hxor, Function.curry, funext_iff]
  exact le_antisymm
    ((show (fun x y => ombNorProd m k (x + y)) =
        fun x y => dlEq m k (Function.curry x) (Function.curry y) from
      funext fun x => funext fun y => heq x y) ▸
        signRank_comap_le (dlEq m k) Function.curry Function.curry)
    ((show dlEq m k = fun x y => ombNorProd m k (Function.uncurry x + Function.uncurry y) from
      funext fun x => funext fun y => (heq (Function.uncurry x) (Function.uncurry y)).symm) ▸
        signRank_comap_le (fun x y => ombNorProd m k (x + y)) Function.uncurry Function.uncurry)

private theorem norFiber_eval_ombNorProd {m k : ℕ} (w : BitString m) {z : Fin m → BitString k}
    (hz : z ∈ Fintype.piFinset fun i : Fin m => norFiber k (w i)) :
    ombNorProd m k (Function.uncurry z) = omb m w := by
  unfold ombNorProd
  congr 1
  funext i
  have hzi : z i ∈ norFiber k (w i) := Fintype.mem_piFinset.mp hz i
  cases hw : w i with
  | true =>
    simp only [hw, norFiber, ite_true, mem_singleton] at hzi
    exact decide_eq_true fun j => congrFun hzi j
  | false =>
    simp only [hw, norFiber, Bool.false_eq_true, ite_false, mem_erase] at hzi
    exact decide_eq_false fun hall => hzi.1 (funext hall)

/-- Bernoulli-inequality lower bound on the `0`-fiber average `q 0` from global correlation. -/
private theorem norAvg_zero_ge {m k : ℕ} (hk : 1 ≤ k) {p : (Fin m × Fin k → Bool) → ℝ} {γ : ℝ}
    (hp_bounds : ∀ z, 0 ≤ signVal (ombNorProd m k z) * p z ∧ signVal (ombNorProd m k z) * p z ≤ 1)
    (hp_corr : γ ≤ 𝔼 z, signVal (ombNorProd m k z) * p z) :
    let fib0 : Finset (Fin m → BitString k) := Fintype.piFinset fun _ : Fin m => norFiber k false
    γ - (m : ℝ) / (2 : ℝ) ^ k ≤ (∑ z ∈ fib0, p (Function.uncurry z)) / (#fib0 : ℝ) := by
  intro fib0
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith [one_le_two_pow_sub_one hk]
  set q0 : ℝ := (∑ z ∈ fib0, p (Function.uncurry z)) / (#fib0 : ℝ)
  have hfib0_card : (#fib0 : ℝ) = ((2 : ℝ) ^ k - 1) ^ m := by
    simp only [fib0, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
      card_norFiber_false_real]
  have hgood : (∑ z ∈ fib0,
      signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) =
      ((2 : ℝ) ^ k - 1) ^ m * q0 := by
    dsimp only [q0]
    rw [← hfib0_card, mul_div_cancel₀ _ (hfib0_card ▸ pow_pos hden_pos m).ne']
    exact sum_congr rfl fun z hz => by
      rw [norFiber_eval_ombNorProd 0 hz, omb_zero, signVal_false, one_mul]
  have hbad : (∑ z ∈ univ \ fib0,
      signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) ≤
      ((2 : ℝ) ^ k) ^ m - ((2 : ℝ) ^ k - 1) ^ m :=
    (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq <| by
      rw [sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Nat.cast_sub (Finset.card_le_univ _), hfib0_card, Fintype.card_fun,
        BitString.card, Fintype.card_fin]
      norm_cast
  have hq0_nn : 0 ≤ q0 :=
    nonneg_of_mul_nonneg_right (hgood ▸ sum_nonneg fun z _ => (hp_bounds _).1) (pow_pos hden_pos m)
  rw [Fintype.expect_eq_sum_div_card,
    show (Fintype.card (Fin m × Fin k → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ m by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm, pow_mul]
      norm_cast,
    ← ((Equiv.curry (Fin m) (Fin k) Bool).symm.sum_comp _)] at hp_corr
  simp only [Equiv.curry_symm_apply] at hp_corr
  rw [← Finset.sum_sdiff (subset_univ fib0), add_comm, hgood] at hp_corr
  have hstep : γ ≤ (1 - 1 / (2 : ℝ) ^ k) ^ m * q0 + (1 - (1 - 1 / (2 : ℝ) ^ k) ^ m) :=
    hp_corr.trans <| (div_le_div_of_nonneg_right (add_le_add le_rfl hbad) (by positivity)).trans_eq
      (by rw [show 1 - 1 / (2 : ℝ) ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k by field_simp, div_pow]
          field_simp)
  have h1_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hbern : 1 - (m : ℝ) / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ m := by
    simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using
      one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ k)) (by linarith) m
  nlinarith [pow_le_one₀ (by linarith : 0 ≤ 1 - 1 / (2 : ℝ) ^ k)
    (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ k by positivity] : 1 - 1 / (2 : ℝ) ^ k ≤ 1) (n := m)]

private theorem exists_nor_averaged_poly {m k : ℕ} (hk : 1 ≤ k) :
    ∃ (q : BitString m → ℝ) (c : Finset (Fin m) → ℝ),
      (∀ w, q w = ∑ T : Finset (Fin m), c T * norPhi k T w) ∧
      (∑ T : Finset (Fin m), |c T|) ≤ 1 ∧
      (∀ w, 0 ≤ signVal (omb m w) * q w ∧ signVal (omb m w) * q w ≤ 1) ∧
      1 / (signRank (dlEq m k) : ℝ) - (m : ℝ) / (2 : ℝ) ^ k ≤ q 0 := by
  classical
  obtain ⟨p, hpL1, hp_bounds, hp_corr⟩ := exists_fourierL1_primal_of_signRank (ombNorProd m k)
  rw [signRank_ombNorProd_eq_dlEq] at hp_corr
  let fib (w : BitString m) := Fintype.piFinset fun i : Fin m => norFiber k (w i)
  have hfib_card w : (#(fib w) : ℝ) = ∏ i : Fin m, (#(norFiber k (w i)) : ℝ) := by
    simp only [fib, Fintype.card_piFinset, Nat.cast_prod]
  have hfib_pos w : (0 : ℝ) < (#(fib w) : ℝ) :=
    hfib_card w ▸ Finset.prod_pos fun i _ => card_norFiber_pos hk (w i)
  let q (w : BitString m) : ℝ := (∑ z ∈ fib w, p (Function.uncurry z)) / (#(fib w) : ℝ)
  let c (T : Finset (Fin m)) : ℝ :=
    ∑ S : Finset (Fin m × Fin k) with blockSupp S = T, fourierCoeff p S
  refine ⟨q, c, fun w => ?_, ?_, fun w => ?_, norAvg_zero_ge hk hp_bounds hp_corr⟩
  · dsimp only [q]
    have hswap : (∑ z ∈ fib w, p (Function.uncurry z)) =
        ∑ S : Finset (Fin m × Fin k),
          fourierCoeff p S * ∑ z ∈ fib w, chi ℝ S (Function.uncurry z) := by
      simp_rw [← sum_fourierCoeff_mul_chi p, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_div]
    simp_rw [mul_div_assoc, hfib_card w]
    dsimp only [fib]
    simp_rw [avg_chi_piFinset hk _ w]
    rw [← Finset.sum_fiberwise_of_maps_to (g := blockSupp)
      (fun _ _ => mem_univ _) (fun S => fourierCoeff p S * norPhi k (blockSupp S) w)]
    exact sum_congr rfl fun T _ => by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  · exact (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans_le hpL1
  · rw [show signVal (omb m w) * q w =
        (∑ z ∈ fib w, signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) /
          (#(fib w) : ℝ) by
      dsimp only [q]
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / _) (sum_congr rfl fun z hz => by rw [norFiber_eval_ombNorProd w hz])]
    exact ⟨div_nonneg (sum_nonneg fun z _ => (hp_bounds _).1) (hfib_pos w).le,
      (div_le_one (hfib_pos w)).mpr <| (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq (by simp)⟩

/-! ### Deterministic-`OMB` Pair Restriction and `2^{Ω(n^{1/4})}` Sign-Rank Lower Bound -/

private def pairSlot (m' : ℕ) (j : Fin m') (b : Bool) : Fin (4 * m') :=
  ⟨4 * j.val + 2 * b.toNat + j.val % 2, by cases b <;> simp <;> omega⟩

@[local grind =]
private theorem pairSlot_mod_two (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val % 2 = j.val % 2 := by
  dsimp only [pairSlot]
  cases b <;> simp <;> omega

private theorem pairSlot_lt_of_lt {m' : ℕ} {j₁ j₂ : Fin m'} (h : j₁ < j₂) (b₁ b₂ : Bool) :
    pairSlot m' j₁ b₁ < pairSlot m' j₂ b₂ := by
  rw [Fin.lt_def]
  dsimp only [pairSlot]
  have : j₁.val < j₂.val := h
  cases b₁ <;> cases b₂ <;> simp <;> omega

private theorem pairSlot_inj {m' : ℕ} {j₁ j₂ : Fin m'} {b₁ b₂ : Bool}
    (h : pairSlot m' j₁ b₁ = pairSlot m' j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hval := congrArg Fin.val h
  cases b₁ <;> cases b₂ <;> simp only [pairSlot, Bool.toNat_false, Bool.toNat_true] at hval <;>
    exact ⟨Fin.ext (by omega), by first | rfl | omega⟩

private def pairEmbed (m' : ℕ) (π u : BitString m') (i : Fin (4 * m')) : Bool :=
  let j : Fin m' := ⟨i.val / 4, by omega⟩
  if pairSlot m' j (π j) = i then u j else false

@[local simp]
private theorem pairEmbed_slot (m' : ℕ) (π u : BitString m') (j : Fin m') :
    pairEmbed m' π u (pairSlot m' j (π j)) = u j := by
  dsimp only [pairEmbed]
  have hj : (⟨(pairSlot m' j (π j)).val / 4, by omega⟩ : Fin m') = j := Fin.ext <| by
    dsimp only [pairSlot]
    cases π j <;> simp <;> omega
  simp only [hj, ite_true]

private theorem pairEmbed_zero (m' : ℕ) (π : BitString m') : pairEmbed m' π 0 = 0 := by
  funext i
  dsimp only [pairEmbed]
  split_ifs <;> rfl

private theorem omb_pairEmbed (m' : ℕ) (π u : BitString m') :
    omb (4 * m') (pairEmbed m' π u) = omb m' u := by
  rw [Bool.eq_iff_iff, omb_eq_true_iff, omb_eq_true_iff]
  constructor
  · rintro ⟨h, htrue, hmod, hmax⟩
    let j : Fin m' := ⟨h.val / 4, by omega⟩
    have hslot : pairSlot m' j (π j) = h := by
      dsimp only [pairEmbed] at htrue
      by_contra hne
      simp only [j, hne, ite_false] at htrue
      exact Bool.false_ne_true htrue
    refine ⟨j, (pairEmbed_slot m' π u j).symm.trans (hslot ▸ htrue), by grind, fun j' hj' => ?_⟩
    rw [← pairEmbed_slot m' π u j']
    exact hmax _ (hslot ▸ pairSlot_lt_of_lt hj' (π j) (π j'))
  · rintro ⟨j, huj, hmod, hmax⟩
    refine ⟨pairSlot m' j (π j), by simp [huj], by grind, fun i hi => ?_⟩
    dsimp only [pairEmbed]
    split_ifs with hslot
    · let j' : Fin m' := ⟨i.val / 4, by omega⟩
      refine hmax j' (lt_of_not_ge fun hle => ?_)
      rcases eq_or_lt_of_le hle with hjj | hlt
      · exact lt_irrefl _ (hjj ▸ hslot ▸ hi)
      · exact lt_asymm (hslot ▸ hi) (pairSlot_lt_of_lt hlt (π j') (π j))
    · rfl

private abbrev pairSurvives (m' : ℕ) (π : BitString m') (T : Finset (Fin (4 * m'))) : Prop :=
  ∀ i ∈ T, pairSlot m' ⟨i.val / 4, by omega⟩ (π ⟨i.val / 4, by omega⟩) = i

private theorem monomial_pairEmbed_eq_zero_of_not_survives {m' : ℕ} {π : BitString m'}
    {T : Finset (Fin (4 * m'))} (hnot : ¬ pairSurvives m' π T) (u : BitString m') :
    monomial ℝ T (pairEmbed m' π u) = 0 := by
  unfold pairSurvives at hnot
  push Not at hnot
  obtain ⟨i, hiT, hne⟩ := hnot
  rw [monomial_apply, ite_eq_right]
  intro hall
  have := hall i hiT
  simp only [pairEmbed, hne, ite_false] at this
  exact Bool.false_ne_true this

private theorem monomial_pairEmbed_mem_lowDegree {m' d : ℕ} (π : BitString m')
    {T : Finset (Fin (4 * m'))} (hT : #T ≤ d) :
    (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) ∈ lowDegree ℝ (Fin m') d := by
  classical
  by_cases hs : pairSurvives m' π T
  · let J : Finset (Fin m') := T.image fun i => ⟨i.val / 4, by omega⟩
    have heq : (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) = monomial ℝ J := by
      funext u
      rw [monomial_apply, monomial_apply]
      congr 1
      refine propext ⟨fun h j hj => ?_, fun h i hiT => ?_⟩
      · obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
        rw [← pairEmbed_slot m' π u ⟨i.val / 4, by omega⟩, hs i hiT]
        exact h i hiT
      · rw [← hs i hiT, pairEmbed_slot]
        exact h _ (mem_image.mpr ⟨i, hiT, rfl⟩)
    exact heq ▸ monomial_mem_lowDegree (Finset.card_image_le.trans hT)
  · exact (show (fun u => monomial ℝ T (pairEmbed m' π u)) = 0 from
      funext fun u => monomial_pairEmbed_eq_zero_of_not_survives hs u) ▸ Submodule.zero_mem _

private theorem card_filter_pairSurvives_le (m' : ℕ) (T : Finset (Fin (4 * m'))) :
    (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) ≤
      (2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ #T := by
  classical
  by_cases hex : ∃ π₀ : BitString m', pairSurvives m' π₀ T
  · obtain ⟨π₀, hπ₀⟩ := hex
    let J : Finset (Fin m') := T.image fun i => ⟨i.val / 4, by omega⟩
    have hJ_card : #J = #T := Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq =>
      (hπ₀ i₁ hi₁).symm.trans ((congrArg (fun j => pairSlot m' j (π₀ j)) heq).trans (hπ₀ i₂ hi₂))
    have hT_le : #T ≤ m' := hJ_card ▸ (Finset.card_le_univ J).trans_eq (Fintype.card_fin m')
    let S := univ.filter fun π : BitString m' => pairSurvives m' π T
    have hcard_le : #S ≤ 2 ^ (m' - #J) := by
      have hcard_inj : #S ≤ #(univ : Finset ((univ \ J : Finset (Fin m')) → Bool)) := by
        refine Finset.card_le_card_of_injOn (fun π j => π j.val) (fun _ _ => mem_univ _) ?_
        intro π₁ hπ₁ π₂ hπ₂ heq
        funext j
        by_cases hj : j ∈ J
        · obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
          exact (pairSlot_inj (((mem_filter.mp hπ₁).2 i hiT).trans (hπ₀ i hiT).symm)).2.trans
            (pairSlot_inj (((mem_filter.mp hπ₂).2 i hiT).trans (hπ₀ i hiT).symm)).2.symm
        · exact congrFun heq ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff, Finset.inter_univ, Fintype.card_fin] using hcard_inj
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast (hJ_card ▸ Nat.mul_le_mul_right _ hcard_le).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hT_le])
  · rw [Finset.filter_eq_empty_iff.mpr fun π _ hsurv => hex ⟨π, hsurv⟩, card_empty, Nat.cast_zero]
    positivity

/-- Given a `norPhi` combination `q` with `ℓ₁` weight `≤ 1`, averaging over pair restrictions `π`
produces a degree-`d` polynomial `P` uniformly approximating `q ∘ pairEmbed m' π` within
`1 / (2^k - 1) + (1 / 2)^(d + 1)`. -/
private theorem exists_pairRestriction_lowDegree_approx {m' k d : ℕ} (hk1 : 1 ≤ k)
    {q : BitString (4 * m') → ℝ} {c : Finset (Fin (4 * m')) → ℝ}
    (hq_exp : ∀ w, q w = ∑ T : Finset (Fin (4 * m')), c T * norPhi k T w)
    (hc_L1 : ∑ T : Finset (Fin (4 * m')), |c T| ≤ 1) :
    ∃ (π : BitString m') (P : BitString m' → ℝ),
      P ∈ lowDegree ℝ (Fin m') d ∧
      ∀ u : BitString m', |q (pairEmbed m' π u) - P u| ≤
        1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1) := by
  classical
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith [one_le_two_pow_sub_one hk1]
  let Q (w : BitString (4 * m')) : ℝ := ∑ T : Finset (Fin (4 * m')), c T * monomial ℝ T w
  have hqQ w : |q w - Q w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
    rw [hq_exp w, show ∑ T, c T * norPhi k T w - Q w =
        ∑ T, c T * (norPhi k T w - monomial ℝ T w) by
      simp only [Q, ← Finset.sum_sub_distrib, mul_sub]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun T _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_norPhi_sub_monomial_le hk1 T w) (abs_nonneg _)).trans
        ((Finset.sum_mul _ _ _).symm.trans_le <|
          (mul_le_mul_of_nonneg_right hc_L1 (by positivity)).trans_eq (one_mul _))
  let tailW (π : BitString m') : ℝ :=
    ∑ T : Finset (Fin (4 * m')) with d < #T, if pairSurvives m' π T then |c T| else 0
  have htail_sum : (∑ π : BitString m', tailW π) ≤ (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m' := by
    rw [show (∑ π : BitString m', tailW π) = ∑ T : Finset (Fin (4 * m')) with d < #T,
        (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) * |c T| by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun T _ => by simp [Finset.sum_ite]]
    refine (sum_le_sum fun T hT => mul_le_mul_of_nonneg_right
      ((card_filter_pairSurvives_le m' T).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hT).2)
        (by positivity)).trans_eq (mul_comm _ _)) (abs_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans
      hc_L1) (by positivity)).trans_eq (mul_one _)
  obtain ⟨π, -, hπ_tail⟩ := Finset.exists_le_of_sum_le (f := tailW)
    (g := fun _ => (1 / 2 : ℝ) ^ (d + 1)) univ_nonempty <|
    htail_sum.trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_comm])
  let P (u : BitString m') : ℝ :=
    ∑ T : Finset (Fin (4 * m')) with #T ≤ d, c T * monomial ℝ T (pairEmbed m' π u)
  refine ⟨π, P, ?_, fun u => (abs_sub_le _ (Q (pairEmbed m' π u)) _).trans (add_le_add (hqQ _) ?_)⟩
  · rw [show P = ∑ T : Finset (Fin (4 * m')) with #T ≤ d,
        c T • (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) from
      funext fun u => by simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ (c T) (monomial_pairEmbed_mem_lowDegree π (mem_filter.mp hT).2)
  · dsimp only [Q, P]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (4 * m'))))
      (fun T => #T ≤ d), add_sub_cancel_left]
    simp_rw [not_le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun T _ => ?_).trans hπ_tail
    by_cases hs : pairSurvives m' π T
    · rw [ite_eq_left hs, abs_mul]
      have hmon : |monomial ℝ T (pairEmbed m' π u)| ≤ 1 := by
        rw [monomial_apply]
        split_ifs <;> norm_num
      nlinarith [abs_nonneg (c T)]
    · rw [ite_eq_right hs, monomial_pairEmbed_eq_zero_of_not_survives hs u, mul_zero, abs_zero]

/-- Explicit block count `m = 8 * (t + 3) * (12 * (t + 5) ^ 2 + 1) = Θ(t^3)` for `DL-EQ`. -/
@[expose] def dlEqBlocks (t : ℕ) : ℕ :=
  8 * (t + 3) * (12 * (t + 5) ^ 2 + 1)

/-- Explicit Equality block width `k = t + Nat.clog 2 (dlEqBlocks t + 1) + 6 = Θ(t)` for `DL-EQ`. -/
@[expose] def dlEqWidth (t : ℕ) : ℕ :=
  t + Nat.clog 2 (dlEqBlocks t + 1) + 6

/-- Total flat input bit-length `2 * dlEqBlocks t * dlEqWidth t = Θ(t^4)` for `DL-EQ`. -/
@[expose] def dlEqTotalLen (t : ℕ) : ℕ :=
  dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t

/-- Pure real-arithmetic contradiction closing Beigel's noisy bound for `DL-EQ` parameters. -/
private theorem dlEq_param_contradiction {t d r m' k : ℕ} {R : ℝ}
    (hd : d = t + 5) (hr : r = t + 3) (hk : k = t + Nat.clog 2 (4 * m' + 1) + 6)
    (hR_pos : 0 < R) (hR_le : R ≤ (2 : ℝ) ^ t)
    (hbeigel : (2 : ℝ) ^ r *
      (1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k -
        4 * (1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1))) ≤
      1 + (1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1))) : False := by
  set u : ℝ := 1 / (64 * (2 : ℝ) ^ t)
  have h1 : 64 * 2 ^ t ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t + 6 ≤ k)
    rw [pow_add, show 2 ^ 6 = 64 by decide] at this
    omega
  have hm_div : ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ u := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hclog := Nat.le_pow_clog one_lt_two (4 * m' + 1)
    have := Nat.two_pow_pos t
    exact_mod_cast (by
      rw [hk, pow_add, pow_add, show 2 ^ 6 = 64 by decide]
      nlinarith : (4 * m') * (64 * 2 ^ t) ≤ 1 * 2 ^ k)
  have hinv2k : 1 / ((2 : ℝ) ^ k - 1) ≤ 2 * u := by
    have := Nat.one_le_two_pow (n := t)
    refine (one_div_le_one_div_of_le (by positivity) (show 32 * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ k - 1 by
      linarith [show 32 * (2 : ℝ) ^ t + 1 ≤ (2 : ℝ) ^ k by
        exact_mod_cast (by omega : 32 * 2 ^ t + 1 ≤ 2 ^ k)])).trans_eq ?_
    dsimp only [u]
    field_simp
    norm_num
  have hinv2d : (1 / 2 : ℝ) ^ (d + 1) = u := by
    rw [show d + 1 = t + 6 by omega, one_div, inv_pow, pow_add,
      show (2 : ℝ) ^ 6 = 64 by norm_num, mul_comm, ← one_div]
  have hinvR64 : 64 * u ≤ 1 / R := (show 64 * u = 1 / (2 : ℝ) ^ t by
    dsimp only [u]
    field_simp).symm ▸ one_div_le_one_div_of_le hR_pos hR_le
  have hu_le : u ≤ 1 / 64 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := t)])
  have h4_eq : (4 : ℝ) = (2 : ℝ) ^ r * (32 * u) := by
    rw [hr, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
    dsimp only [u]
    field_simp
    ring
  linarith [h4_eq.trans_le (mul_le_mul_of_nonneg_left
    (show 32 * u ≤ 1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k -
        4 * (1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1)) by
      linarith [show (0 : ℝ) < u by positivity]) (by positivity))]

/-- **Chattopadhyay–Mande (FOCS 2018) `2^{Ω(n^{1/4})}` sign-rank lower bound on `DL-EQ`**
[ChattopadhyayMande2018]: for every `t : ℕ`,
`2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))` (on `dlEqTotalLen t = Θ(t^4)` input bits).
Combines robust Forster XOR duality (`exists_fourierL1_primal_of_signRank`), Krause–Pudlák
`NOR_k` fiber averaging, conjunction-basis approximation, deterministic-`OMB` pair restriction, and
our noisy Beigel jump bound (`beigel_omb_noisy_bound`). -/
theorem two_pow_lt_signRank_dlEq (t : ℕ) :
    2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t)) := by
  classical
  set d := t + 5
  set r := t + 3
  set m' := 2 * r * (12 * d ^ 2 + 1)
  have hm_eq : dlEqBlocks t = 4 * m' := by
    unfold dlEqBlocks
    dsimp only [m', r, d]
    ring
  set k := dlEqWidth t
  have hk_eq : k = t + Nat.clog 2 (4 * m' + 1) + 6 := by
    dsimp only [k]
    unfold dlEqWidth
    rw [hm_eq]
  have hk1 : 1 ≤ k := by omega
  rw [hm_eq]
  by_contra hle
  push Not at hle
  obtain ⟨q, c, hq_exp, hc_L1, hq_bounds, hq_zero⟩ :=
    exists_nor_averaged_poly (m := 4 * m') hk1
  obtain ⟨π, P, hP_deg, hqP⟩ := exists_pairRestriction_lowDegree_approx hk1 hq_exp hc_L1
  set ε : ℝ := 1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith [one_le_two_pow_sub_one hk1]
  have hq_abs w : |q w| ≤ 1 := by
    have h : |signVal (omb (4 * m') w) * q w| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hq_bounds w).1], (hq_bounds w).2⟩
    rwa [abs_mul, abs_signVal, one_mul] at h
  have hbeigel := beigel_omb_noisy_bound hP_deg (M := 1 + ε)
    (A₀ := 1 / (signRank (dlEq (4 * m') k) : ℝ) - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε) (ε := ε)
    (by positivity)
    (fun u => abs_le.mpr <| by
      constructor <;> linarith [(abs_le.mp (hqP u)).1, (abs_le.mp (hqP u)).2,
        (abs_le.mp (hq_abs (pairEmbed m' π u))).1, (abs_le.mp (hq_abs (pairEmbed m' π u))).2])
    (fun u => by
      have hq_nn : 0 ≤ signVal (omb m' u) * q (pairEmbed m' π u) :=
        omb_pairEmbed m' π u ▸ (hq_bounds (pairEmbed m' π u)).1
      have hdiff : |signVal (omb m' u) * (q (pairEmbed m' π u) - P u)| ≤ ε := by
        simpa only [abs_mul, abs_signVal, one_mul] using hqP u
      linarith [(abs_le.mp hdiff).2])
    (by
      have h0 := hqP 0
      rw [pairEmbed_zero] at h0
      linarith [(abs_le.mp h0).2, hq_zero])
    le_rfl
  exact dlEq_param_contradiction (R := (signRank (dlEq (4 * m') k) : ℝ)) rfl rfl hk_eq
    (by exact_mod_cast signRank_pos (dlEq (4 * m') k)) (by exact_mod_cast hle)
    (by
      dsimp only [ε] at hbeigel
      linarith)

/-! ### Language Separation (`ConstDepthAt WeightedThreshold.interpretation 2`) and Hierarchy -/

private theorem dlEqTotalLen_strictMono : StrictMono dlEqTotalLen := by
  have hb : StrictMono dlEqBlocks := fun a b hab =>
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by nlinarith)
  have hw : StrictMono dlEqWidth := fun a b hab => by
    unfold dlEqWidth
    have := Nat.clog_mono_right 2 (Nat.add_le_add_right (hb hab).le 1)
    omega
  intro a b hab
  have := Nat.mul_lt_mul_of_lt_of_lt (hb hab) (hw hab)
  unfold dlEqTotalLen
  omega

private noncomputable def dlEqSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ t : ℕ, dlEqTotalLen t = n then
    dlEqFlat (dlEqBlocks (Nat.find h)) (dlEqWidth (Nat.find h))
      (fun i => z (Fin.cast (Nat.find_spec h) i))
  else false

/-- The padded `DL-EQ` language on `List Bool`. -/
noncomputable def dlEqLang : Language Bool :=
  Language.ofSlices dlEqSlice

private theorem dlEqSlice_at (t : ℕ) (z : BitString (dlEqTotalLen t)) :
    dlEqSlice (dlEqTotalLen t) z = dlEqFlat (dlEqBlocks t) (dlEqWidth t) z := by
  classical
  have hex : ∃ t' : ℕ, dlEqTotalLen t' = dlEqTotalLen t := ⟨t, rfl⟩
  simp only [dlEqSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = t := dlEqTotalLen_strictMono.injective (Nat.find_spec hex)
  generalize_proofs hspec
  revert hspec
  rw [heq]
  exact fun _ => rfl

/-- **`dlEqLang ∈ ConstDepthAt WeightedThreshold.interpretation 2`**: computed by linear-size
depth-2 real threshold circuits (`2 * m + 1 ≤ n + 1` gates). -/
theorem dlEqLang_mem_realThrDepth_two :
    (dlEqLang : Language Bool) ∈ ConstDepthAt WeightedThreshold.interpretation 2 := by
  classical
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  have hcomp (C : Circuit WeightedThreshold.signature n 1)
      (hC : ∀ x : BitString n, C.eval interpretation x 0 = dlEqSlice n x) :
      C.Computes interpretation (single (dlEqLang.slice n)) := fun x => funext fun o => by
    rw [Subsingleton.elim o 0, single_apply]
    change C.eval interpretation x 0 = decide (List.ofFn x ∈ (dlEqLang : Language Bool))
    rw [Bool.eq_iff_iff, decide_eq_true_iff, dlEqLang, Language.ofFn_mem_ofSlices, hC x]
  by_cases h : ∃ t : ℕ, dlEqTotalLen t = n
  · let t := Nat.find h
    have hspec : dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t = n := Nat.find_spec h
    obtain ⟨D, heval, hdepth, hsize⟩ := exists_depthTwo_dlEq (dlEqBlocks t) (dlEqWidth t)
    let inWire := Circuit.wiring WeightedThreshold.signature fun i => Fin.cast hspec i
    refine ⟨D.comp inWire, hcomp _ fun x => ?_, ?_, ?_⟩
    · simp only [dlEqSlice, h, ↓reduceDIte, inWire, Circuit.eval_comp, Circuit.eval_wiring, heval]
      rfl
    · have := Circuit.depth_comp_le D inWire
      have hw : inWire.depth = 0 := Circuit.depth_wiring _
      omega
    · dsimp only [inWire]
      rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hsize]
      have hw_pos : 0 < dlEqWidth t := by
        unfold dlEqWidth
        omega
      have := Nat.le_mul_of_pos_right (dlEqBlocks t) hw_pos
      omega
  · let D0 : Circuit WeightedThreshold.signature n 1 :=
      Circuit.oneGate (σ := WeightedThreshold.signature) ⟨0, Fin.elim0, 1⟩ Fin.elim0
    refine ⟨D0, hcomp D0 fun x => ?_,
      (Circuit.depth_oneGate _ _).le.trans (by decide),
      (Circuit.size_oneGate _ _).le.trans (Nat.le_add_left 1 n)⟩
    simp only [dlEqSlice, h, ↓reduceDIte, D0, Circuit.eval_oneGate, interpretation_eq_ltfEval,
      ltfEval, univ_eq_empty, sum_empty]
    norm_num

/-- **`dlEqLang ∉ ThrOfSymClass`** [ChattopadhyayMande2018]: any `THR_∞ ∘ SYM` family deciding
`dlEqLang` induces sign-rank at most `1 + gateCount * (maxBottomFanIn + 1)`, contradicting the
`2^{Ω(n^{1/4})}` sign-rank lower bound `two_pow_lt_signRank_dlEq`. -/
theorem dlEqLang_notMem_thrOfSymClass : (dlEqLang : Set (List Bool)) ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hL⟩
  have hblocks : PolynomiallyBounded dlEqBlocks := by
    unfold dlEqBlocks
    fun_prop
  have hwidth : PolynomiallyBounded dlEqWidth :=
    (show PolynomiallyBounded (fun t => t + (dlEqBlocks t + 1) + 6) by fun_prop).mono <|
      Filter.Eventually.of_forall fun t => by
        dsimp only
        unfold dlEqWidth
        have := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := dlEqBlocks t + 1)).le
        omega
  have hs_comp : PolynomiallyBounded (fun t => s (dlEqTotalLen t)) :=
    hs.comp (by
      unfold dlEqTotalLen
      fun_prop)
  obtain ⟨t, ht_lt⟩ := ((PolynomiallyBounded.const 1).add
    (hs_comp.mul (hs_comp.add (PolynomiallyBounded.const 1)))).eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hL (dlEqTotalLen t)
  let m := dlEqBlocks t
  let k := dlEqWidth t
  let enc (x : Fin m → BitString k) : BitString (m * k) :=
    fun a => x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hsr_ub : signRank (dlEq m k) ≤ 1 + C.gateCount * (C.maxBottomFanIn + 1) := by
    have hfun : (fun x y : Fin m → BitString k => C.eval (Fin.append (enc x) (enc y))) =
        dlEq m k := funext fun x => funext fun y => by
      let z : BitString (dlEqTotalLen t) := Fin.append (enc x) (enc y)
      change C.eval z = dlEq m k x y
      rw [Bool.eq_iff_iff, ← heval z, ← show dlEqSlice (dlEqTotalLen t) z = dlEq m k x y by
        rw [dlEqSlice_at t]
        simp only [dlEqFlat, z, Fin.append_left, Fin.append_right, enc, Equiv.symm_apply_apply]
        rfl]
      exact Language.ofFn_mem_ofSlices
    exact (hfun ▸ signRank_comap_le (fun x y : BitString (m * k) => C.eval (Fin.append x y))
      enc enc).trans <| (signRank_le_one_add_mul_thrOfSym C).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_self _ 2) 1)) 1)
  have hlb : 2 ^ t < signRank (dlEq m k) := two_pow_lt_signRank_dlEq t
  have hmono : 1 + C.gateCount * (C.maxBottomFanIn + 1) ≤
      1 + s (dlEqTotalLen t) * (s (dlEqTotalLen t) + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul hg (Nat.add_le_add_right hfan 1)) 1
  omega

/-- **`THR_∞ ∘ THR_∞ ⊄ THR_∞ ∘ SYM`** [ChattopadhyayMande2018]: `dlEqLang` lies in
`ConstDepthAt WeightedThreshold.interpretation 2` (linear size) but not in `ThrOfSymClass`. -/
theorem realThrDepth_two_not_subset_thrOfSymClass :
    ¬ (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) ⊆
        ThrOfSymClass :=
  fun h => dlEqLang_notMem_thrOfSymClass (h dlEqLang_mem_realThrDepth_two)

private theorem thrOfPolyThrClass_subset_realThrDepth_two :
    ThrOfPolyThrClass ⊆
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hg, -, heval⟩ := hL n
  let top : Op := ⟨C.gateCount, C.topWeight, C.topThreshold⟩
  let bot : Fin C.gateCount → Op := fun j =>
    ⟨n, fun a => (C.bottomWeight j a : ℝ), (C.bottomThreshold j : ℝ)⟩
  refine ⟨depthTwo top bot (fun _ => id), fun x => funext fun o => ?_, depth_depthTwo_le _ _ _,
    (size_depthTwo top bot _).le.trans (Nat.add_le_add_right hg 1)⟩
  classical
  rw [Subsingleton.elim o 0, single_apply]
  change (depthTwo top bot (fun _ => id)).eval interpretation x 0 = decide (List.ofFn x ∈ L)
  rw [eval_depthTwo, interpretation_eq_ltfEval]
  simp only [id_eq, bot, interpretation_eq_ltfEval, ltfEval_intCast]
  change C.eval x = decide (List.ofFn x ∈ L)
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact (heval x).symm

/-- **Strict inclusion `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2`**
(`THR_∞ ∘ MAJ ⊊ THR_∞ ∘ THR_∞`) [ChattopadhyayMande2018]. -/
theorem thrOfPolyThrClass_ssubset_realThrDepth_two :
    ThrOfPolyThrClass ⊂
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) :=
  Set.ssubset_iff_subset_ne.mpr ⟨thrOfPolyThrClass_subset_realThrDepth_two, fun h =>
    dlEqLang_notMem_thrOfSymClass
      (thrOfPolyThrClass_subset_thrOfSymClass (h.symm ▸ dlEqLang_mem_realThrDepth_two))⟩

end Cslib.Circuits.Boolean.WeightedThreshold
