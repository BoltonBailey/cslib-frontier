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
  simp only [sub_nonneg, Nat.cast_le, le_antisymm_iff]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2]
  omega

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
  let blkW (s : ℝ) (i : Fin m) (a : Fin (m * k)) : ℝ :=
    if (finProdFinEquiv.symm a).1 = i then s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val else 0
  refine ⟨depthTwo ⟨m + m, Fin.addCases w_i w_i, 1 + ∑ i : Fin m, w_i i⟩
      (fun j => ⟨m * k + m * k, Fin.addCases (fun i => Fin.addCases (blkW 1 i) (blkW (-1) i))
        (fun i => Fin.addCases (blkW (-1) i) (blkW 1 i)) j, 0⟩) (fun _ => id),
    fun z => ?_, depth_depthTwo_le _ _ _, by simp only [size_depthTwo]; omega⟩
  have hsum (g : Fin (m * k) → Bool) (i : Fin m) (s : ℝ) :
      (∑ a : Fin (m * k), blkW s i a * ((g a).toNat : ℝ)) =
        s * ((BitString.equivFin k (fun j => g (finProdFinEquiv (i, j))) : ℕ) : ℝ) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      sum_eq_single_of_mem i (mem_univ i) fun _ _ hne => by
        simp only [blkW, Equiv.symm_apply_apply, hne, ite_false, zero_mul, sum_const_zero]]
    simp only [blkW, Equiv.symm_apply_apply, ite_true, BitString.val_equivFin_eq_sum, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => congrArg (s * ·) (mul_comm _ _)
  simp only [eval_depthTwo, interpretation_eq_ltfEval, ltfEval, id_eq, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, hsum, one_mul, neg_mul, ← sub_eq_add_neg, neg_add_eq_sub,
    dlEqFlat, dlEq, omb, ← ltfEval_intCast, Int.cast_one]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← le_sub_iff_add_le (α := ℝ),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine Iff.of_eq <| congrArg (1 ≤ ·) <| sum_congr rfl fun i _ => ?_
  rw [← decide_eq_decide.mpr (Fin.val_inj.trans (BitString.equivFin k).injective.eq_iff),
    ← decide_eq_from_two_le]
  simp only [w_i, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring

/-! ### Krause–Pudlák `NOR_k` Fiber Averaging and Conjunction Approximation -/

private def ombNorProd (m k : ℕ) (z : Fin m × Fin k → Bool) : Bool :=
  omb m fun i => decide (∀ j : Fin k, z (i, j) = false)

private def norFiber (k : ℕ) (b : Bool) : Finset (BitString k) :=
  if b then {0} else univ.erase 0

private noncomputable def norPhi {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (w : BitString m) : ℝ :=
  ∏ i ∈ T, if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))

private def blockSupp {m k : ℕ} (S : Finset (Fin m × Fin k)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => (univ.filter fun j : Fin k => (i, j) ∈ S).Nonempty

private theorem card_norFiber_false_real (k : ℕ) :
    (#(norFiber k false) : ℝ) = (2 : ℝ) ^ k - 1 := by
  simp [norFiber, Nat.cast_sub Nat.one_le_two_pow]

private theorem one_le_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk]

private theorem two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (2 : ℝ) ^ k - 1 :=
  zero_lt_one.trans_le (one_le_two_pow_sub_one hk)

private theorem card_norFiber_pos {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (0 : ℝ) < (#(norFiber k b) : ℝ) := by
  cases b
  · exact card_norFiber_false_real k ▸ two_pow_sub_one_pos hk
  · simp [norFiber]

private theorem sum_chi_norFiber {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin k)) (b : Bool) :
    (∑ u ∈ norFiber k b, chi ℝ A u) / (#(norFiber k b) : ℝ) =
      if A.Nonempty then (if b then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))) else 1 := by
  by_cases hA : A.Nonempty
  · cases b
    · have hadd := add_sum_erase (univ : Finset (BitString k)) (chi ℝ A) (mem_univ 0)
      rw [chi_zero, sum_chi, ite_eq_right hA.ne_empty] at hadd
      rw [card_norFiber_false_real]
      simp only [ite_eq_left hA, norFiber, Bool.false_eq_true, ite_false,
        show ∑ u ∈ univ.erase (0 : BitString k), chi ℝ A u = -1 by linarith, neg_div]
    · simp [hA, norFiber]
  · simp [not_nonempty_iff_eq_empty.mp hA, div_self (card_norFiber_pos hk b).ne']

private theorem avg_chi_piFinset {m k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin m × Fin k))
    (w : BitString m) :
    (∑ z ∈ Fintype.piFinset (fun i : Fin m => norFiber k (w i)),
        chi ℝ S (Function.uncurry z)) /
      (∏ i : Fin m, (#(norFiber k (w i)) : ℝ)) =
      norPhi k (blockSupp S) w := by
  have hchi (z : Fin m → BitString k) : chi ℝ S (Function.uncurry z) =
      ∏ i : Fin m, chi ℝ (univ.filter fun j : Fin k => (i, j) ∈ S) (z i) := by
    simp only [chi, prod_filter]
    exact (congrArg (Finset.prod · _) (univ_inter S).symm).trans <|
      (prod_ite_mem univ S _).symm.trans
        (Fintype.prod_prod_type fun p : Fin m × Fin k =>
          if p ∈ S then (-1 : ℝ) ^ (Function.uncurry z p).toNat else 1)
  simp only [hchi, ← prod_univ_sum, ← prod_div_distrib, sum_chi_norFiber hk, norPhi, blockSupp,
    prod_filter]

private theorem abs_norPhi_sub_monomial_le {m k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Fin m)) (w : BitString m) :
    |norPhi k T w - monomial ℝ T w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
  have hden_pos := two_pow_sub_one_pos hk
  by_cases hall : ∀ i ∈ T, w i = true
  · exact (by rw [norPhi, prod_eq_one fun i hi => by simp [hall i hi], monomial_apply,
      ite_eq_left hall, sub_self, abs_zero] : _ = (0 : ℝ)).trans_le (by positivity)
  · obtain ⟨i₀, hi₀T, hi₀ne⟩ := by simpa only [not_forall, Classical.not_imp] using hall
    rw [monomial_apply, ite_eq_right hall, sub_zero, norPhi, abs_prod, ← mul_prod_erase T _ hi₀T]
    simp only [Bool.eq_false_iff.mpr hi₀ne, Bool.false_eq_true, ite_false, abs_neg,
      abs_of_pos (div_pos one_pos hden_pos)]
    exact mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
        cases w i
        · simp [abs_of_pos hden_pos, inv_le_one_of_one_le₀ (one_le_two_pow_sub_one hk)]
        · simp)

private theorem signRank_ombNorProd_eq_dlEq (m k : ℕ) :
    signRank (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) = signRank (dlEq m k) := by
  have heq : (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) =
      fun x y => dlEq m k (Function.curry x) (Function.curry y) := funext fun x => funext fun y =>
    congrArg (omb m) (funext fun i => decide_eq_decide.mpr <| by
      simp only [Pi.add_apply, Function.curry, funext_iff]
      exact forall_congr' fun j => by cases x (i, j) <;> cases y (i, j) <;> decide)
  exact le_antisymm (heq ▸ signRank_comap_le (dlEq m k) Function.curry Function.curry)
    ((show dlEq m k = fun x y => ombNorProd m k (Function.uncurry x + Function.uncurry y) from
        funext fun x => funext fun y =>
          (congrFun (congrFun heq (Function.uncurry x)) (Function.uncurry y)).symm) ▸
      signRank_comap_le (fun x y => ombNorProd m k (x + y)) Function.uncurry Function.uncurry)

private theorem norFiber_eval_ombNorProd {m k : ℕ} (w : BitString m) {z : Fin m → BitString k}
    (hz : z ∈ Fintype.piFinset fun i : Fin m => norFiber k (w i)) :
    ombNorProd m k (Function.uncurry z) = omb m w := by
  refine congrArg (omb m) (funext fun i => ?_)
  have hzi := Fintype.mem_piFinset.mp hz i
  cases hw : w i <;> simp only [hw, norFiber, ite_true, Bool.false_eq_true, ite_false,
    mem_singleton, mem_erase] at hzi
  · exact decide_eq_false fun hall => hzi.1 (funext hall)
  · exact decide_eq_true fun j => congrFun hzi j

/-- Bernoulli-inequality lower bound on the `0`-fiber average `q 0` from global correlation. -/
private theorem norAvg_zero_ge {m k : ℕ} (hk : 1 ≤ k) {p : (Fin m × Fin k → Bool) → ℝ} {γ : ℝ}
    (hp_bounds : ∀ z, 0 ≤ signVal (ombNorProd m k z) * p z ∧ signVal (ombNorProd m k z) * p z ≤ 1)
    (hp_corr : γ ≤ 𝔼 z, signVal (ombNorProd m k z) * p z) :
    let fib0 : Finset (Fin m → BitString k) := Fintype.piFinset fun _ : Fin m => norFiber k false
    γ - (m : ℝ) / (2 : ℝ) ^ k ≤ (∑ z ∈ fib0, p (Function.uncurry z)) / (#fib0 : ℝ) := by
  intro fib0
  have hfib0_card : (#fib0 : ℝ) = ((2 : ℝ) ^ k - 1) ^ m := by
    simp only [fib0, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
      card_norFiber_false_real]
  have hfib0_pos : (0 : ℝ) < (#fib0 : ℝ) := hfib0_card ▸ pow_pos (two_pow_sub_one_pos hk) m
  have hN : (Fintype.card (Fin m → BitString k) : ℝ) = ((2 : ℝ) ^ k) ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hgood : (∑ z ∈ fib0, signVal (ombNorProd m k (Function.uncurry z)) *
      p (Function.uncurry z)) = ∑ z ∈ fib0, p (Function.uncurry z) :=
    sum_congr rfl fun z hz => by
      rw [norFiber_eval_ombNorProd 0 hz, omb_zero, signVal_false, one_mul]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_congr (Equiv.curry (Fin m) (Fin k) Bool), hN,
    ← (Equiv.curry (Fin m) (Fin k) Bool).symm.sum_comp, ← sum_sdiff (subset_univ fib0),
    add_comm] at hp_corr
  simp only [Equiv.curry_symm_apply, hgood] at hp_corr
  linarith [show 1 - (m : ℝ) / (2 : ℝ) ^ k ≤ (#fib0 : ℝ) / ((2 : ℝ) ^ k) ^ m by
      rw [hfib0_card, ← div_pow, sub_div, div_self (by positivity)]
      simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using
        one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ k))
          (by
            linarith [div_le_one_of_le₀
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)) (by positivity)]) m,
    div_le_div_of_nonneg_left (hgood ▸ sum_nonneg fun _ _ => (hp_bounds _).1) hfib0_pos
      (hN ▸ Nat.cast_le (α := ℝ).mpr (card_le_univ fib0)),
    hp_corr.trans <| (div_le_div_of_nonneg_right (add_le_add le_rfl <|
      (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq <| by
        rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff, inter_univ, card_univ,
          Nat.cast_sub (card_le_univ _), hN]) (by positivity)).trans_eq <| by
      rw [add_div, sub_div, div_self (by positivity)]]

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
  refine ⟨fun w => (∑ z ∈ fib w, p (Function.uncurry z)) / (#(fib w) : ℝ),
    fun T => ∑ S : Finset (Fin m × Fin k) with blockSupp S = T, fourierCoeff p S,
    fun w => ?_, (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans <|
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans_le hpL1,
    fun w => ?_, norAvg_zero_ge hk hp_bounds hp_corr⟩
  · simp_rw [← sum_fourierCoeff_mul_chi p]
    rw [sum_comm, sum_div]
    simp_rw [← mul_sum, mul_div_assoc, hfib_card w, fib, avg_chi_piFinset hk _ w]
    exact (sum_fiberwise_of_maps_to (g := blockSupp) (fun _ _ => mem_univ _) _).symm.trans <|
      sum_congr rfl fun T _ =>
        (sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]).trans (sum_mul ..).symm
  · have hpos : (0 : ℝ) < (#(fib w) : ℝ) :=
      hfib_card w ▸ prod_pos fun i _ => card_norFiber_pos hk (w i)
    rw [mul_div_assoc', mul_sum, sum_congr rfl fun z hz => by rw [← norFiber_eval_ombNorProd w hz]]
    exact ⟨div_nonneg (sum_nonneg fun _ _ => (hp_bounds _).1) hpos.le,
      (div_le_one hpos).mpr <| (sum_le_sum fun _ _ => (hp_bounds _).2).trans_eq (by simp)⟩

/-! ### Deterministic-`OMB` Pair Restriction and `2^{Ω(n^{1/4})}` Sign-Rank Lower Bound -/

private def pairSlot (m' : ℕ) (j : Fin m') (b : Bool) : Fin (4 * m') :=
  ⟨4 * j.val + 2 * b.toNat + j.val % 2, by cases b <;> simp <;> omega⟩

private theorem pairSlot_mod_two (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val % 2 = j.val % 2 := by
  dsimp only [pairSlot]; omega

private theorem pairSlot_lt_of_lt {m' : ℕ} {j₁ j₂ : Fin m'} (h : j₁ < j₂) (b₁ b₂ : Bool) :
    pairSlot m' j₁ b₁ < pairSlot m' j₂ b₂ := by
  have := Bool.toNat_le b₁
  exact Fin.mk_lt_mk.mpr (by omega)

private theorem pairSlot_inj {m' : ℕ} {j₁ j₂ : Fin m'} {b₁ b₂ : Bool}
    (h : pairSlot m' j₁ b₁ = pairSlot m' j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hval := congrArg Fin.val h
  cases b₁ <;> cases b₂ <;> simp only [pairSlot, Bool.toNat_false, Bool.toNat_true] at hval
  all_goals first | omega | exact ⟨Fin.ext (by omega), rfl⟩

private def pairEmbed (m' : ℕ) (π u : BitString m') (i : Fin (4 * m')) : Bool :=
  let j : Fin m' := ⟨i.val / 4, by omega⟩
  if pairSlot m' j (π j) = i then u j else false

private theorem pairEmbed_slot (m' : ℕ) (π u : BitString m') (j : Fin m') :
    pairEmbed m' π u (pairSlot m' j (π j)) = u j := by
  have := Bool.toNat_le (π j)
  simp only [pairEmbed, show (⟨(pairSlot m' j (π j)).val / 4, by omega⟩ : Fin m') = j from
    Fin.ext (by dsimp only [pairSlot]; omega), ite_true]

private theorem omb_pairEmbed (m' : ℕ) (π u : BitString m') :
    omb (4 * m') (pairEmbed m' π u) = omb m' u := by
  rw [Bool.eq_iff_iff, omb_eq_true_iff, omb_eq_true_iff]
  refine ⟨fun ⟨h, htrue, hmod, hmax⟩ => ?_, fun ⟨j, huj, hmod, hmax⟩ => ?_⟩
  · dsimp only [pairEmbed] at htrue
    split_ifs at htrue with hslot
    refine ⟨⟨h.val / 4, by omega⟩, htrue, by rwa [← hslot, pairSlot_mod_two] at hmod, fun j' hj' =>
      pairEmbed_slot m' π u j' ▸ hmax _ (hslot ▸ pairSlot_lt_of_lt hj' _ _)⟩
  · refine ⟨pairSlot m' j (π j), pairEmbed_slot m' π u j ▸ huj,
      by rwa [pairSlot_mod_two], fun i hi => ?_⟩
    dsimp only [pairEmbed]
    split_ifs with hslot
    · exact hmax _ (lt_of_not_ge fun hle => (eq_or_lt_of_le hle).elim
        (fun hjj => lt_irrefl _ (hjj ▸ hslot ▸ hi))
        fun hlt => lt_asymm (hslot ▸ hi) (pairSlot_lt_of_lt hlt _ _))
    · rfl

private abbrev pairSurvives (m' : ℕ) (π : BitString m') (T : Finset (Fin (4 * m'))) : Prop :=
  ∀ i ∈ T, pairSlot m' ⟨i.val / 4, by omega⟩ (π ⟨i.val / 4, by omega⟩) = i

private theorem monomial_pairEmbed_eq_zero_of_not_survives {m' : ℕ} {π : BitString m'}
    {T : Finset (Fin (4 * m'))} (hnot : ¬ pairSurvives m' π T) (u : BitString m') :
    monomial ℝ T (pairEmbed m' π u) = 0 := by
  obtain ⟨i, hiT, hne⟩ := by simpa only [pairSurvives, not_forall] using hnot
  exact (monomial_apply ..).trans <| ite_eq_right fun hall =>
    Bool.false_ne_true (by simpa only [pairEmbed, hne, ite_false] using hall i hiT)

private theorem monomial_pairEmbed_mem_lowDegree {m' d : ℕ} (π : BitString m')
    {T : Finset (Fin (4 * m'))} (hT : #T ≤ d) :
    (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) ∈ lowDegree ℝ (Fin m') d := by
  classical
  by_cases hs : pairSurvives m' π T
  · refine (show (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) =
        monomial ℝ (T.image fun i => ⟨i.val / 4, by omega⟩) from funext fun u => by
      rw [monomial_apply, monomial_apply]
      congr 1
      refine propext ?_
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun i hi => by
        rw [(congrArg (pairEmbed m' π u) (hs i hi).symm).trans (pairEmbed_slot ..)]) ▸
      monomial_mem_lowDegree (card_image_le.trans hT)
  · exact (show (fun u => monomial ℝ T (pairEmbed m' π u)) = 0 from
      funext fun u => monomial_pairEmbed_eq_zero_of_not_survives hs u) ▸ Submodule.zero_mem _

private theorem card_filter_pairSurvives_le (m' : ℕ) (T : Finset (Fin (4 * m'))) :
    (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) ≤
      (2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ #T := by
  classical
  by_cases hex : ∃ π₀ : BitString m', pairSurvives m' π₀ T
  · obtain ⟨π₀, hπ₀⟩ := hex
    let J : Finset (Fin m') := T.image fun i => ⟨i.val / 4, by omega⟩
    have hJ_card : #J = #T := card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq =>
      (hπ₀ i₁ hi₁).symm.trans ((congrArg (fun j => pairSlot m' j (π₀ j)) heq).trans (hπ₀ i₂ hi₂))
    have hcard_le : #(univ.filter fun π : BitString m' => pairSurvives m' π T) ≤ 2 ^ (m' - #J) := by
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_sdiff,
        inter_univ, Fintype.card_fin] using card_le_card_of_injOn
        (s := univ.filter fun π : BitString m' => pairSurvives m' π T)
        (t := (univ : Finset ((univ \ J : Finset (Fin m')) → Bool)))
        (fun π j => π j.val) (fun _ _ => mem_univ _) fun π₁ hπ₁ π₂ hπ₂ heq => funext fun j => by
          by_cases hj : j ∈ J
          · obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
            exact (pairSlot_inj
              (((mem_filter.mp hπ₁).2 i hiT).trans ((mem_filter.mp hπ₂).2 i hiT).symm)).2
          · exact congrFun heq ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast (hJ_card ▸ Nat.mul_le_mul_right _ hcard_le).trans_eq
      (by rw [← pow_add,
        Nat.sub_add_cancel (hJ_card ▸ (card_le_univ J).trans_eq (Fintype.card_fin m'))])
  · rw [filter_eq_empty_iff.mpr fun π _ hsurv => hex ⟨π, hsurv⟩, card_empty, Nat.cast_zero]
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
  let Q (w : BitString (4 * m')) : ℝ := ∑ T : Finset (Fin (4 * m')), c T * monomial ℝ T w
  have hqQ w : |q w - Q w| ≤ 1 / ((2 : ℝ) ^ k - 1) :=
    (show q w - Q w = ∑ T, c T * (norPhi k T w - monomial ℝ T w) by
      simp only [hq_exp w, Q, ← sum_sub_distrib, mul_sub]).symm ▸
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun T _ => (abs_mul ..).trans_le <|
      mul_le_mul_of_nonneg_left (abs_norPhi_sub_monomial_le hk1 T w) (abs_nonneg _)).trans <|
      (sum_mul ..).symm.trans_le <| (mul_le_mul_of_nonneg_right hc_L1
        (div_pos one_pos (two_pow_sub_one_pos hk1)).le).trans_eq (one_mul _)
  obtain ⟨π, -, hπ_tail⟩ := exists_le_of_sum_le
    (f := fun π : BitString m' => ∑ T with d < #T, if pairSurvives m' π T then |c T| else 0)
    (g := fun _ => (1 / 2 : ℝ) ^ (d + 1)) univ_nonempty <| by
    rw [sum_comm]
    exact (sum_le_sum (g := fun T => (2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ (d + 1) * |c T|) fun T hT => by
      simpa only [sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero] using
        mul_le_mul_of_nonneg_right ((card_filter_pairSurvives_le m' T).trans <|
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (mem_filter.mp hT).2) (by positivity)) (abs_nonneg _)).trans <|
      (mul_sum ..).symm.trans_le <| (mul_le_mul_of_nonneg_left
        ((sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hc_L1)
        (by positivity)).trans_eq (by
          rw [mul_one, sum_const, card_univ, BitString.card, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat])
  let P (u : BitString m') : ℝ := ∑ T with #T ≤ d, c T * monomial ℝ T (pairEmbed m' π u)
  refine ⟨π, P, (show P = ∑ T with #T ≤ d, c T • (fun u => monomial ℝ T (pairEmbed m' π u)) from
      funext fun u => by simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) ▸
      Submodule.sum_mem _ fun T hT =>
        Submodule.smul_mem _ (c T) (monomial_pairEmbed_mem_lowDegree π (mem_filter.mp hT).2),
    fun u => (abs_sub_le _ (Q (pairEmbed m' π u)) _).trans (add_le_add (hqQ _) ?_)⟩
  refine (show Q (pairEmbed m' π u) - P u =
      ∑ T with d < #T, c T * monomial ℝ T (pairEmbed m' π u) by
    simp only [Q, P, ← sum_filter_add_sum_filter_not univ (fun T => #T ≤ d),
      add_sub_cancel_left, not_le]).symm ▸
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun T _ => ?_).trans hπ_tail
  by_cases hs : pairSurvives m' π T
  · simpa only [ite_eq_left hs, abs_mul] using mul_le_of_le_one_right (abs_nonneg _)
      ((monomial_apply (R := ℝ) T (pairEmbed m' π u)).symm ▸ by split_ifs <;> norm_num)
  · simp [hs, monomial_pairEmbed_eq_zero_of_not_survives hs u]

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
  set v : ℝ := ((2 : ℝ) ^ t)⁻¹
  have hv1 : (2 : ℝ) ^ t * v = 1 := mul_inv_cancel₀ (by positivity)
  have h2k : (2 : ℝ) ^ k = 64 * (2 : ℝ) ^ t * (2 : ℝ) ^ Nat.clog 2 (4 * m' + 1) := by
    simp only [hk, pow_add]; ring
  have hm_div : ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ v / 64 := (div_le_iff₀ (by positivity)).mpr <| by
    rw [h2k, show v / 64 * (64 * (2 : ℝ) ^ t * (2 : ℝ) ^ Nat.clog 2 (4 * m' + 1)) =
      ((2 : ℝ) ^ t * v) * (2 : ℝ) ^ Nat.clog 2 (4 * m' + 1) by ring, hv1, one_mul]
    exact_mod_cast (Nat.le_succ (4 * m')).trans (Nat.le_pow_clog one_lt_two _)
  have hinv2k : 1 / ((2 : ℝ) ^ k - 1) ≤ v / 32 :=
    (one_div_le_one_div_of_le (by positivity) (by
      linarith [h2k, le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 64 * (2 : ℝ) ^ t)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := Nat.clog 2 (4 * m' + 1))),
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := t)] :
      32 * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ k - 1)).trans_eq
      (by rw [one_div, mul_inv, mul_comm, div_eq_mul_inv])
  have hinv2d : (1 / 2 : ℝ) ^ (d + 1) = v / 64 := by
    simp only [hd, one_div, inv_pow, pow_add, ← div_eq_mul_inv, v]; ring
  have h4 : (4 : ℝ) = (2 : ℝ) ^ r * (v / 2) := by
    rw [hr, pow_add, show (2 : ℝ) ^ t * (2 : ℝ) ^ 3 * (v / 2) = 4 * ((2 : ℝ) ^ t * v) by ring,
      hv1, mul_one]
  linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := t)),
    h4.trans_le <| mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < v by positivity,
      (by simpa only [v, one_div] using one_div_le_one_div_of_le hR_pos hR_le : v ≤ 1 / R)] :
      v / 2 ≤ 1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k -
        4 * (1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1))) (by positivity)]

/-- **Chattopadhyay–Mande (FOCS 2018) `2^{Ω(n^{1/4})}` sign-rank lower bound on `DL-EQ`**
[ChattopadhyayMande2018]: for every `t : ℕ`,
`2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))` (on `dlEqTotalLen t = Θ(t^4)` input bits).
Combines robust Forster XOR duality (`exists_fourierL1_primal_of_signRank`), Krause–Pudlák
`NOR_k` fiber averaging, conjunction-basis approximation, deterministic-`OMB` pair restriction, and
our noisy Beigel jump bound (`beigel_omb_noisy_bound`). -/
theorem two_pow_lt_signRank_dlEq (t : ℕ) :
    2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t)) := by
  classical
  set m' := 2 * (t + 3) * (12 * (t + 5) ^ 2 + 1)
  set k := dlEqWidth t
  have hm_eq : dlEqBlocks t = 4 * m' := by dsimp only [dlEqBlocks, m']; ring
  have hk1 : 1 ≤ k := by dsimp only [k, dlEqWidth]; omega
  rw [hm_eq]
  by_contra! hle
  obtain ⟨q, c, hq_exp, hc_L1, hq_bounds, hq_zero⟩ := exists_nor_averaged_poly (m := 4 * m') hk1
  obtain ⟨π, P, hP_deg, hqP⟩ :=
    exists_pairRestriction_lowDegree_approx (d := t + 5) hk1 hq_exp hc_L1
  set ε : ℝ := 1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (t + 5 + 1)
  have hbeigel := beigel_omb_noisy_bound hP_deg (M := 1 + ε)
    (A₀ := 1 / (signRank (dlEq (4 * m') k) : ℝ) - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε) (ε := ε)
    (add_nonneg (div_nonneg zero_le_one (two_pow_sub_one_pos hk1).le) (by positivity))
    (fun u => by linarith [abs_sub_abs_le_abs_sub (P u) (q (pairEmbed m' π u)),
      abs_sub_comm (P u) (q (pairEmbed m' π u)), hqP u,
      (by simpa only [abs_mul, abs_signVal, one_mul] using
        (abs_of_nonneg (hq_bounds (pairEmbed m' π u)).1).trans_le (hq_bounds _).2 :
        |q (pairEmbed m' π u)| ≤ 1)])
    (fun u => by linarith [(abs_le.mp (by simpa only [abs_mul, abs_signVal, one_mul] using hqP u :
        |signVal (omb m' u) * (q (pairEmbed m' π u) - P u)| ≤ ε)).2,
      omb_pairEmbed m' π u ▸ (hq_bounds (pairEmbed m' π u)).1])
    (by linarith [(abs_le.mp ((funext fun _ => by simp [pairEmbed] :
      pairEmbed m' π 0 = 0) ▸ hqP 0)).2, hq_zero]) le_rfl
  exact dlEq_param_contradiction (R := (signRank (dlEq (4 * m') k) : ℝ)) rfl rfl
    (show k = t + Nat.clog 2 (4 * m' + 1) + 6 from
      congrArg (fun x => t + Nat.clog 2 (x + 1) + 6) hm_eq)
    (by exact_mod_cast signRank_pos (dlEq (4 * m') k)) (by exact_mod_cast hle)
    (by dsimp only [ε] at hbeigel; linarith)

/-! ### Language Separation (`ConstDepthAt WeightedThreshold.interpretation 2`) and Hierarchy -/

private theorem dlEqTotalLen_strictMono : StrictMono dlEqTotalLen := fun a b hab => by
  have hb : dlEqBlocks a < dlEqBlocks b := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by gcongr)
  have hw : dlEqWidth a < dlEqWidth b :=
    Nat.add_lt_add_right
      (Nat.add_lt_add_of_lt_of_le hab (Nat.clog_mono_right 2 (Nat.add_le_add_right hb.le 1))) 6
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_lt_of_lt hb hw) (Nat.mul_lt_mul_of_lt_of_lt hb hw)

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
  generalize_proofs hspec
  revert hspec
  rw [dlEqTotalLen_strictMono.injective (Nat.find_spec hex)]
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
    rw [Subsingleton.elim o 0, single_apply, hC x]
    exact Bool.eq_iff_iff.mpr (Language.ofFn_mem_ofSlices.symm.trans decide_eq_true_iff.symm)
  by_cases h : ∃ t : ℕ, dlEqTotalLen t = n
  · set t := Nat.find h
    have hspec : dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t = n := Nat.find_spec h
    obtain ⟨D, heval, hdepth, hsize⟩ := exists_depthTwo_dlEq (dlEqBlocks t) (dlEqWidth t)
    let inWire := Circuit.wiring WeightedThreshold.signature fun i => Fin.cast hspec i
    refine ⟨D.comp inWire, hcomp _ fun x => ?_,
      (Circuit.depth_comp_le D inWire).trans
        (by simp only [inWire, Circuit.depth_wiring]; omega), ?_⟩
    · simp only [dlEqSlice, h, ↓reduceDIte, inWire, Circuit.eval_comp, Circuit.eval_wiring, heval]
      rfl
    · rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hsize]
      have := Nat.le_mul_of_pos_right (dlEqBlocks t)
        (show 0 < dlEqWidth t by dsimp only [dlEqWidth]; omega)
      dsimp only; omega
  · exact ⟨Circuit.oneGate (σ := WeightedThreshold.signature) ⟨0, Fin.elim0, 1⟩ Fin.elim0,
      hcomp _ fun x => by
        simp [dlEqSlice, h, Circuit.eval_oneGate, interpretation_eq_ltfEval, ltfEval],
      (Circuit.depth_oneGate _ _).le.trans (by decide),
      (Circuit.size_oneGate _ _).le.trans (Nat.le_add_left 1 n)⟩

/-- **`dlEqLang ∉ ThrOfSymClass`** [ChattopadhyayMande2018]: any `THR_∞ ∘ SYM` family deciding
`dlEqLang` induces sign-rank at most `1 + gateCount * (maxBottomFanIn + 1)`, contradicting the
`2^{Ω(n^{1/4})}` sign-rank lower bound `two_pow_lt_signRank_dlEq`. -/
theorem dlEqLang_notMem_thrOfSymClass : (dlEqLang : Set (List Bool)) ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hL⟩
  have hblocks : PolynomiallyBounded dlEqBlocks :=
    (by fun_prop : PolynomiallyBounded fun t => 8 * (t + 3) * (12 * (t + 5) ^ 2 + 1))
  have hwidth : PolynomiallyBounded dlEqWidth :=
    (by fun_prop : PolynomiallyBounded fun t => t + (dlEqBlocks t + 1) + 6).mono <|
      Filter.Eventually.of_forall fun t => Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) t) 6
  have hs_comp : PolynomiallyBounded (fun t => s (dlEqTotalLen t)) :=
    hs.comp ((hblocks.mul hwidth).add (hblocks.mul hwidth))
  obtain ⟨t, ht_lt⟩ := ((PolynomiallyBounded.const 1).add
    (hs_comp.mul (hs_comp.add (PolynomiallyBounded.const 1)))).eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hL (dlEqTotalLen t)
  let m := dlEqBlocks t
  let k := dlEqWidth t
  let enc (x : Fin m → BitString k) : BitString (m * k) :=
    fun a => x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hfun : (fun x y : Fin m → BitString k => C.eval (Fin.append (enc x) (enc y))) = dlEq m k :=
    funext fun x => funext fun y => by
      let z : BitString (dlEqTotalLen t) := Fin.append (enc x) (enc y)
      change C.eval z = dlEq m k x y
      exact Bool.eq_iff_iff.mpr <| (heval z).symm.trans <| Language.ofFn_mem_ofSlices.trans <| by
        rw [dlEqSlice_at t]
        simp only [dlEqFlat, z, Fin.append_left, Fin.append_right, enc, Equiv.symm_apply_apply]
        rfl
  refine (ht_lt.trans (two_pow_lt_signRank_dlEq t)).not_ge ?_
  rw [← hfun]
  exact (signRank_comap_le (fun x y : BitString (m * k) => C.eval (Fin.append x y))
      enc enc).trans <|
    (signRank_le_one_add_mul_thrOfSym (m₁ := m * k) (m₂ := m * k) C).trans <|
      Nat.add_le_add_left
        (Nat.mul_le_mul hg (Nat.add_le_add_right ((Nat.div_le_self _ 2).trans hfan) 1)) 1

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
  exact ⟨depthTwo ⟨C.gateCount, C.topWeight, C.topThreshold⟩
      (fun j => ⟨n, fun a => (C.bottomWeight j a : ℝ), (C.bottomThreshold j : ℝ)⟩) (fun _ => id),
    fun x => funext fun o => by
      classical
      rw [Subsingleton.elim o 0, single_apply]
      change (depthTwo _ _ _).eval interpretation x 0 = decide (List.ofFn x ∈ L)
      simp only [eval_depthTwo, interpretation_eq_ltfEval, id_eq, ltfEval_intCast]
      exact Bool.eq_iff_iff.mpr ((heval x).symm.trans decide_eq_true_iff.symm),
    depth_depthTwo_le _ _ _, (size_depthTwo ..).le.trans (Nat.add_le_add_right hg 1)⟩

/-- **Strict inclusion `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2`**
(`THR_∞ ∘ MAJ ⊊ THR_∞ ∘ THR_∞`) [ChattopadhyayMande2018]. -/
theorem thrOfPolyThrClass_ssubset_realThrDepth_two :
    ThrOfPolyThrClass ⊂
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) :=
  Set.ssubset_iff_subset_ne.mpr ⟨thrOfPolyThrClass_subset_realThrDepth_two, fun h =>
    dlEqLang_notMem_thrOfSymClass
      (thrOfPolyThrClass_subset_thrOfSymClass (h.symm ▸ dlEqLang_mem_realThrDepth_two))⟩

end Cslib.Circuits.Boolean.WeightedThreshold
