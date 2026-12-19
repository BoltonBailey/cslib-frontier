/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.Defs
import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.ParallelRepetition
import CslibFrontier.Probability.PMF.Event

/-!
# Classical vs. entangled parallel repetition on `CHSH`

Computes exact classical values for `chsh.xorProd chsh` (`3 / 4`) and `chsh.pow 2` (`5 / 8`),
proving non-multiplicativity of classical parallel repetition and strict quantum advantage on
`CHSH²`.

## Main results

* `Cslib.PCP.TwoProverGame.winProb_chsh_xorProd_le`,
  `Cslib.PCP.TwoProverGame.value_chsh_xorProd`: classical value `3 / 4` of `CHSH ⊕ CHSH`.
* `Cslib.PCP.TwoProverGame.winProb_chsh_pow_two_le`,
  `Cslib.PCP.TwoProverGame.value_chsh_pow_two`: classical value `5 / 8` of `CHSH²`.
* `Cslib.PCP.TwoProverGame.value_chsh_sq_lt_value_pow_two`,
  `Cslib.PCP.TwoProverGame.value_chsh_pow_two_lt_quantumValue`: classical non-multiplicativity and
  strict entangled advantage on `CHSH²`.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Finset Real

private theorem chsh_xorProd_questions_toReal (x y : Bool × Bool) :
    ((chsh.xorProd chsh).questions (x, y)).toReal = 1 / 16 := by
  rw [xorProd_questions_toReal, chsh_questions_apply, chsh_questions_apply]
  norm_num

private theorem sum_fin2Bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) = ∑ x : Bool × Bool, f ((finTwoArrowEquiv Bool).symm x) :=
  (Fintype.sum_equiv (finTwoArrowEquiv Bool).symm
    (fun p => f ((finTwoArrowEquiv Bool).symm p)) f fun _ => rfl).symm

private theorem sum_chsh_avg_le (ha : Bool × Bool → Bool) (hb : Bool → Bool × Bool → Bool) :
    (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb x.2 y) then (1 / 16 : ℝ) else 0) ≤ 3 / 4 := by
  have h16 (p : Prop) [Decidable p] :
      (if p then (1 / 16 : ℝ) else 0) = (1 / 4 : ℝ) * (if p then (1 / 4 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have heq : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb x.2 y) then (1 / 16 : ℝ) else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, (1 / 4 : ℝ) *
        chsh.winProb (fun x₁ => ha (x₁, x₂)) (fun y₁ => hb x₂ (y₁, y₂)) := by
    simp only [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_questions_apply, Finset.mul_sum, h16]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [heq]
  calc _ ≤ ∑ _x : Bool, ∑ _y : Bool, (1 / 4 : ℝ) * (3 / 4 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (winProb_chsh_le _ _) (by norm_num)
    _ = 3 / 4 := by
        simp
        norm_num

private theorem chsh_decide_true_false (x y : Bool)
    [Decidable (chsh.accepts x y true false)] :
    decide (chsh.accepts x y true false) = (x && y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases x <;> cases y <;> simp [chsh]

private theorem chsh_xorProd_accepts_iff (x y : Bool × Bool) (a b : Bool) :
    (chsh.xorProd chsh).accepts x y a b ↔
      chsh.accepts x.1 y.1 a (b ^^ (x.2 && y.2)) := by
  have hbool : ∀ u v p q : Bool, ((u ^^ v) = (p ^^ q)) ↔ ((u ^^ (v ^^ q)) = p) := by decide
  rw [xorProd_accepts, chsh_decide_true_false, chsh_decide_true_false]
  simpa only [chsh] using hbool a b (x.1 && y.1) (x.2 && y.2)

/-- Every deterministic strategy for `chsh.xorProd chsh` wins with probability at most `3 / 4`,
averaging `winProb_chsh_le` over the second-coordinate questions `(x₂, y₂)`. -/
theorem winProb_chsh_xorProd_le (ha hb : Bool × Bool → Bool) :
    (chsh.xorProd chsh).winProb ha hb ≤ 3 / 4 := by
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type]
  simpa only [Set.mem_ofPred_eq, chsh_xorProd_questions_toReal, chsh_xorProd_accepts_iff] using
    sum_chsh_avg_le ha fun x₂ y => hb y ^^ (x₂ && y.2)

/-- The classical value of `chsh.xorProd chsh` is `3 / 4`, witnessed by `fun p => p.1 && p.2`:
classical XOR bias fails multiplicativity (`(2 * (3/4) - 1)^2 = 1/4 < 1/2`), whereas entangled XOR
bias multiplies exactly (`xorBias_xorProd`). -/
theorem value_chsh_xorProd : (chsh.xorProd chsh).value = 3 / 4 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_xorProd_le ha hb) ?_
  have hw : (chsh.xorProd chsh).winProb (fun p => p.1 && p.2) (fun p => p.1 && p.2) = 3 / 4 := by
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_xorProd_questions_toReal,
      chsh_xorProd_accepts_iff]
    simp [chsh]
    norm_num
  exact hw ▸ (chsh.xorProd chsh).winProb_le_value _ _

private theorem chsh_pow_two_questions_toReal (x y : Fin 2 → Bool) :
    ((chsh.pow 2).questions (x, y)).toReal = 1 / 16 := by
  rw [questions_pow_apply, Fin.prod_univ_two, ENNReal.toReal_mul, chsh_questions_apply,
    chsh_questions_apply]
  norm_num

private theorem indicator_and_eq (P Q : Bool) :
    (if P = true ∧ Q = true then (1 / 16 : ℝ) else 0) =
      ((if P = true then (1 / 16 : ℝ) else 0) + (if Q = true then (1 / 16 : ℝ) else 0) +
        (if (P == Q) = true then (1 / 16 : ℝ) else 0) - 1 / 16) / 2 := by
  cases P <;> cases Q <;> norm_num

/-- Every deterministic strategy for `chsh.pow 2` (`CHSH²`) wins with probability at most
`5 / 8`, combining two marginal `winProb_chsh_le` bounds with `winProb_chsh_xorProd_le`. -/
theorem winProb_chsh_pow_two_le (ha hb : (Fin 2 → Bool) → (Fin 2 → Bool)) :
    (chsh.pow 2).winProb ha hb ≤ 5 / 8 := by
  let e := (finTwoArrowEquiv Bool).symm
  let ha₁ : Bool × Bool → Bool := fun x => ha (e x) 0
  let ha₂ : Bool × Bool → Bool := fun x => ha (e x) 1
  let hb₁ : Bool × Bool → Bool := fun y => hb (e y) 0
  let hb₂ : Bool × Bool → Bool := fun y => hb (e y) 1
  let P (x y : Bool × Bool) : Bool := decide (chsh.accepts x.1 y.1 (ha₁ x) (hb₁ y))
  let Q (x y : Bool × Bool) : Bool := decide (chsh.accepts x.2 y.2 (ha₂ x) (hb₂ y))
  let μ (R : Bool × Bool → Bool × Bool → Bool) : ℝ :=
    ∑ x : Bool × Bool, ∑ y : Bool × Bool, if R x y = true then (1 / 16 : ℝ) else 0
  have hrew : (chsh.pow 2).winProb ha hb =
      ∑ x : Bool × Bool, ∑ y : Bool × Bool,
        if P x y = true ∧ Q x y = true then (1 / 16 : ℝ) else 0 := by
    classical
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Fintype.sum_prod_type]
    simp only [Set.mem_ofPred_eq, chsh_pow_two_questions_toReal]
    simp_rw [sum_fin2Bool]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp [TwoProverGame.pow, Fin.forall_fin_two, P, Q, ha₁, ha₂, hb₁, hb₂, e]
  have hcard : (∑ _x : Bool × Bool, ∑ _y : Bool × Bool, (1 / 16 : ℝ)) = 1 := by
    simp
    norm_num
  have hind : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
        if P x y = true ∧ Q x y = true then (1 / 16 : ℝ) else 0) =
      (μ P + μ Q + μ (fun x y => P x y == Q x y) - 1) / 2 := by
    simp_rw [indicator_and_eq, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hcard]
    rfl
  have hP_le : μ P ≤ 3 / 4 := by
    simpa only [μ, P, decide_eq_true_eq] using sum_chsh_avg_le ha₁ fun _ => hb₁
  have hQ_le : μ Q ≤ 3 / 4 := by
    dsimp only [μ]
    rw [Fintype.sum_equiv (Equiv.prodComm Bool Bool) _
      (fun x => ∑ y : Bool × Bool,
        if chsh.accepts x.1 y.1 (ha₂ x.swap) (hb₂ y.swap) then (1 / 16 : ℝ) else 0)
      fun x => Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun y => by simp [Q]]
    exact sum_chsh_avg_le (fun x => ha₂ x.swap) fun _ y => hb₂ y.swap
  have hPQ_le : μ (fun x y => P x y == Q x y) ≤ 3 / 4 := by
    have hbool : ∀ a₁ a₂ b₁ b₂ p q : Bool,
        (((a₁ ^^ b₁) = p) ↔ ((a₂ ^^ b₂) = q)) ↔ ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = (p ^^ q) := by
      decide
    have hPQ_eq : μ (fun x y => P x y == Q x y) =
        (chsh.xorProd chsh).winProb (fun x => ha₁ x ^^ ha₂ x) (fun y => hb₁ y ^^ hb₂ y) := by
      classical
      conv_rhs =>
        rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Fintype.sum_prod_type]
      simp only [μ, Set.mem_ofPred_eq, chsh_xorProd_questions_toReal]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      rw [xorProd_accepts, chsh_decide_true_false, chsh_decide_true_false, beq_iff_eq,
        Bool.eq_iff_iff]
      dsimp only [P, Q]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact hbool (ha₁ x) (ha₂ x) (hb₁ y) (hb₂ y) (x.1 && y.1) (x.2 && y.2)
    exact hPQ_eq ▸ winProb_chsh_xorProd_le _ _
  linarith [hrew, hind, hP_le, hQ_le, hPQ_le]

/-- The classical value of `CHSH²` (`chsh.pow 2`) is `5 / 8` (strictly exceeding `(3 / 4) ^ 2`). -/
theorem value_chsh_pow_two : (chsh.pow 2).value = 5 / 8 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_pow_two_le ha hb) ?_
  let ha : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x i => if i = 0 then false else x 0 && x 1
  let hb : (Fin 2 → Bool) → (Fin 2 → Bool) := fun y i => if i = 0 then y 0 && y 1 else false
  have hw : (chsh.pow 2).winProb ha hb = 5 / 8 := by
    classical
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_pow_two_questions_toReal]
    simp_rw [sum_fin2Bool]
    simp only [TwoProverGame.pow, chsh, Fin.forall_fin_two, ha, hb, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.one_eq_zero_iff, Bool.false_xor,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  exact hw ▸ (chsh.pow 2).winProb_le_value _ _

/-- Classical parallel repetition is not multiplicative on `CHSH`:
`chsh.value ^ 2 = 9 / 16 < 5 / 8 = (chsh.pow 2).value`, in contrast to CSUU Theorem 2
(`quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2`). -/
theorem value_chsh_sq_lt_value_pow_two : chsh.value ^ 2 < (chsh.pow 2).value := by
  rw [value_chsh, value_chsh_pow_two]
  norm_num

/-- Entanglement strictly increases the winning probability of `CHSH²` (`chsh.pow 2`):
`(chsh.pow 2).value = 5 / 8 < (2 + √2)^2 / 16 = (chsh.pow 2).quantumValue`. -/
theorem value_chsh_pow_two_lt_quantumValue :
    (chsh.pow 2).value < (chsh.pow 2).quantumValue := by
  have hq : chsh.quantumValue = (2 + √2) / 4 := by
    rw [isStrictXORGame_chsh.quantumValue_eq_half_add_half_bias, xorBias_chsh]
    ring
  rw [value_chsh_pow_two, quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2, hq]
  have hsqrt_gt : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  nlinarith [hsqrt_gt, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Cslib.PCP.TwoProverGame
