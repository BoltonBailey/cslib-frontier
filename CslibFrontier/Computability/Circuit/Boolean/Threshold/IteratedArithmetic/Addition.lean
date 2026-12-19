/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Gates
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Fixed-depth `TC⁰` iterated integer addition

Constructs an explicit depth-`≤ 14`, polynomial-size, polynomial-wire threshold circuit
`iteratedAddCircuit m w outW` summing `m` unsigned `w`-bit integers packed into `BitString (m * w)`
and emitting the low `outW` bits of `iteratedAddVal m w x` [ChandraStockmeyerVishkin1984;
Vollmer1999].

Using radix `B = 2 ^ (⌊log₂ m⌋ + 1)`, the four-stage pipeline computes block sums `D_q`, splits
them into radix-`B` digits `ℓ_q, h_q`, runs depth-3 carry lookahead on paired digits
`A_q = ℓ_q + h_{q - 1}`, and extracts every output bit `(A_q + c_q) % B` in depth 4.

## References

* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant Depth Reducibility*]
  [ChandraStockmeyerVishkin1984]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset BitString IteratedArithmetic
open scoped IteratedArithmetic

/-- Exact unsigned integer sum of `m` `w`-bit words packed into `BitString (m * w)`. -/
@[expose] def iteratedAddVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∑ a : Fin m, (BitString.equivFin w (BitString.block x a) : ℕ)

/-- Evaluating `iteratedAddVal` on `packWords word` sums the unsigned values of the individual
word circuits. -/
theorem IteratedArithmetic.iteratedAddVal_eval_packWords {inW m W : ℕ}
    (word : Fin m → Fin W → Circuit signature inW 1) (x : BitString inW) :
    iteratedAddVal m W ((packWords word).eval interpretation x) =
      ∑ i : Fin m, (BitString.equivFin W fun j => (word i j).eval interpretation x 0 : ℕ) := by
  simp [iteratedAddVal]

/-! ### Radix carry lookahead -/

private def blockCarry (B : ℕ) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (A q + blockCarry B A q) / B

private theorem blockCarry_le_one {B : ℕ} (hB : 2 ≤ B) (A : ℕ → ℕ) (K : ℕ)
    (hA : ∀ q < K, A q ≤ 2 * B - 2) :
    ∀ q ≤ K, blockCarry B A q ≤ 1 := by
  intro q hq
  induction q with
  | zero => exact Nat.zero_le 1
  | succ q ih =>
    rw [blockCarry]
    have := ih (Nat.le_of_succ_le hq)
    have := hA q hq
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

private theorem blockCarry_eq_one_iff {B : ℕ} (hB : 2 ≤ B) (A : ℕ → ℕ) (K : ℕ)
    (hA : ∀ q < K, A q ≤ 2 * B - 2) :
    ∀ q ≤ K, blockCarry B A q = 1 ↔
      ∃ q' < q, B ≤ A q' ∧ ∀ j, q' < j → j < q → A j = B - 1 := by
  intro q hq
  induction q with
  | zero => simp [blockCarry]
  | succ q ih =>
    have hcle := blockCarry_le_one hB A K hA q (Nat.le_of_succ_le hq)
    have hAq := hA q hq
    have hih := ih (Nat.le_of_succ_le hq)
    rw [blockCarry]
    have hdiv1 : (A q + blockCarry B A q) / B = 1 ↔ B ≤ A q + blockCarry B A q := by
      have := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega : A q + blockCarry B A q < B * 2))
      have : 1 ≤ (A q + blockCarry B A q) / B ↔ B ≤ A q + blockCarry B A q := by
        simpa using Nat.le_div_iff_mul_le (by omega : 0 < B) (x := 1)
      omega
    rw [hdiv1]
    refine ⟨fun hge => ?_, fun ⟨q', hq'lt, hBq', hprop⟩ => ?_⟩
    · by_cases hBq : B ≤ A q
      · exact ⟨q, Nat.lt_succ_self q, hBq, fun _ _ _ => by omega⟩
      · obtain ⟨q', hq'q, hBq', hprop⟩ := hih.1 (by omega)
        exact ⟨q', Nat.lt_succ_of_lt hq'q, hBq', fun j hj1 hj2 => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hjq | rfl
          · exact hprop j hj1 hjq
          · omega⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq'lt) with hq'q | rfl
      · have := hprop q hq'q (Nat.lt_succ_self q)
        have := hih.2 ⟨q', hq'q, hBq', fun j hj1 hj2 => hprop j hj1 (Nat.lt_succ_of_lt hj2)⟩
        omega
      · omega

private theorem sum_blockCarry_eq (B : ℕ) (A : ℕ → ℕ) (K : ℕ) :
    (∑ q ∈ range K, ((A q + blockCarry B A q) % B) * B ^ q) + blockCarry B A K * B ^ K =
      ∑ q ∈ range K, A q * B ^ q := by
  induction K with
  | zero => simp [blockCarry]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    have hdm : (A K + blockCarry B A K) % B + B * blockCarry B A (K + 1) =
        A K + blockCarry B A K := by
      rw [blockCarry, Nat.mod_add_div]
    have hmul : ((A K + blockCarry B A K) % B) * B ^ K + blockCarry B A (K + 1) * B ^ (K + 1) =
        A K * B ^ K + blockCarry B A K * B ^ K := by
      rw [pow_succ', ← mul_assoc, mul_comm (blockCarry B A (K + 1)) B, ← add_mul, hdm, add_mul]
    linarith

private theorem testBit_sum_radix {b K : ℕ} (hb : 1 ≤ b) (d : ℕ → ℕ)
    (hd : ∀ q < K, d q < 2 ^ b) (j : ℕ) :
    (∑ q ∈ range K, d q * (2 ^ b) ^ q).testBit j =
      if j < K * b then (d (j / b)).testBit (j % b) else false := by
  let x : Fin K → ℕ := fun q => d q.val
  have hx : ∀ q : Fin K, x q < 2 ^ b := fun q => hd q.val q.isLt
  have hsum : ∑ q ∈ range K, d q * (2 ^ b) ^ q = Nat.ofDigits (2 ^ b) (List.ofFn x) := by
    rw [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_eq_sum_range (fun q => d q * (2 ^ b) ^ q)]
  rw [hsum]
  split_ifs with hj
  · let q₀ : Fin K := ⟨j / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    have hdig := Nat.ofDigits_ofFn_div_mod x hx q₀
    change (Nat.ofDigits (2 ^ b) (List.ofFn x)).testBit j = (x q₀).testBit (j % b)
    rw [← hdig, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt j hb), Bool.true_and,
      ← pow_mul, Nat.testBit_div_two_pow]
    congr 1
    dsimp only [q₀]
    rw [Nat.add_comm]
    exact (Nat.div_add_mod j b).symm
  · have hlt := Nat.ofDigits_ofFn_lt x hx
    rw [← pow_mul, Nat.mul_comm] at hlt
    exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-! ### Four-stage block-carry iterated addition circuit -/

private def addBlockBits (m : ℕ) : ℕ := Nat.log 2 m + 1

private def addNumBlocks (m w : ℕ) : ℕ := w / addBlockBits m + 2

private theorem two_le_two_pow_addBlockBits (m : ℕ) : 2 ≤ 2 ^ addBlockBits m := by
  simpa only [addBlockBits, pow_one] using
    Nat.pow_le_pow_right two_pos (Nat.succ_pos (Nat.log 2 m))

private def addBlockWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) (p : Fin (m * w)) : ℕ :=
  let b := addBlockBits m
  let j := (finProdFinEquiv.symm p).2.val
  if q.val * b ≤ j ∧ j < (q.val + 1) * b then 2 ^ (j - q.val * b) else 0

private theorem sum_addBlockWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ p : Fin (m * w), addBlockWeight m w q p ≤ m * (2 ^ addBlockBits m - 1) := by
  let b := addBlockBits m
  rw [sum_finProd]
  refine (Finset.sum_le_card_nsmul univ _ (2 ^ addBlockBits m - 1) fun a _ => ?_).trans_eq
    (by simp only [card_univ, Fintype.card_fin, smul_eq_mul])
  let s := univ.filter fun j : Fin w => q.val * b ≤ j.val ∧ j.val < (q.val + 1) * b
  have heq : ∑ j : Fin w, addBlockWeight m w q (finProdFinEquiv (a, j)) =
      ∑ j ∈ s, 2 ^ (j.val - q.val * b) := by
    simp only [addBlockWeight, Equiv.symm_apply_apply, b, s, ← Finset.sum_filter]
  rw [heq, ← Finset.sum_image (f := fun r => 2 ^ r) (g := fun j : Fin w => j.val - q.val * b)]
  · refine (sum_le_sum_of_subset fun r hr => ?_).trans_eq
      ((Fin.sum_univ_eq_sum_range (fun r => 2 ^ r) b).symm.trans (Nat.sum_fin_two_pow b))
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    have h := (mem_filter.1 hj).2
    rw [Nat.add_mul, one_mul] at h
    exact mem_range.2 (by omega)
  · intro j₁ h₁ j₂ h₂ hsub
    have := (mem_filter.1 h₁).2
    have := (mem_filter.1 h₂).2
    dsimp only at hsub
    exact Fin.ext (by omega)

private theorem addBlockWeight_last (m w : ℕ) (p : Fin (m * w)) :
    addBlockWeight m w (Fin.last (w / addBlockBits m + 1)) p = 0 := by
  have hge : w < (w / addBlockBits m + 1) * addBlockBits m := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ w (Nat.succ_pos _)
  have hlt := (finProdFinEquiv.symm p).2.isLt
  exact ite_eq_right fun h => by
    rw [Fin.val_last] at h
    omega

private theorem sum_addBlockVal_eq (m w : ℕ) (x : BitString (m * w)) :
    ∑ q : Fin (addNumBlocks m w),
        (∑ p : Fin (m * w), addBlockWeight m w q p * (x p).toNat) *
          (2 ^ addBlockBits m) ^ q.val =
      iteratedAddVal m w x := by
  let b := addBlockBits m
  have hb : 0 < b := Nat.succ_pos _
  simp_rw [sum_mul]
  rw [sum_comm, sum_finProd]
  refine sum_congr rfl fun a _ => ?_
  rw [BitString.val_equivFin_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [BitString.block_apply]
  have hq₀ : j.val / addBlockBits m < addNumBlocks m w := by
    have := Nat.div_le_div_right (c := addBlockBits m) j.isLt.le
    dsimp only [addNumBlocks]
    omega
  rw [Finset.sum_eq_single ⟨j.val / b, hq₀⟩]
  · simp only [addBlockWeight, Equiv.symm_apply_apply]
    have hcond : j.val / b * b ≤ j.val ∧ j.val < (j.val / b + 1) * b := by
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ j.val hb
    rw [ite_eq_left hcond]
    have hpow : 2 ^ (j.val - j.val / b * b) * (2 ^ b) ^ (j.val / b) = 2 ^ j.val := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm b, Nat.sub_add_cancel (Nat.div_mul_le_self _ _)]
    rw [mul_right_comm, hpow, mul_comm]
  · intro q _ hqne
    simp only [addBlockWeight, Equiv.symm_apply_apply]
    have hnot : ¬ (q.val * b ≤ j.val ∧ j.val < (q.val + 1) * b) := fun ⟨h1, h2⟩ =>
      hqne (Fin.ext (Nat.div_eq_of_lt_le h1 h2).symm)
    rw [ite_eq_right hnot, zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

private def addStage1 (m w : ℕ) :
    Circuit signature (m * w)
      (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) :=
  let B := 2 ^ addBlockBits m
  (packWords fun q r =>
    weightedSymCircuit (addBlockWeight m w q) fun v => (v % B).testBit r.val).append
  (packWords fun q r =>
    weightedSymCircuit (addBlockWeight m w q) fun v => (v / B).testBit r.val)

private def addPairWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Fin (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl i =>
      let p := finProdFinEquiv.symm i
      if p.1 = q then 2 ^ p.2.val else 0
    | .inr i =>
      let p := finProdFinEquiv.symm i
      if p.1.val + 1 = q.val then 2 ^ p.2.val else 0

private theorem sum_finProd_ite_pred {a b : ℕ} (q : Fin a) (g : Fin (a * b) → ℕ) :
    (∑ p : Fin (a * b), if (finProdFinEquiv.symm p).1.val + 1 = q.val then g p else 0) =
      if h : q.val = 0 then 0 else ∑ j : Fin b, g (finProdFinEquiv (⟨q.val - 1, by omega⟩, j)) := by
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  split_ifs with hq0
  · exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right (by omega)
  · have hprev : q.val - 1 < a := by omega
    rw [Finset.sum_eq_single ⟨q.val - 1, hprev⟩]
    · simp only [show q.val - 1 + 1 = q.val by omega, ↓reduceIte]
    · intro q' _ hne
      exact sum_eq_zero fun _ _ =>
        ite_eq_right fun h => hne (Fin.ext (by grind))
    · intro h
      exact absurd (mem_univ _) h

private theorem sum_addPairWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ idx, addPairWeight m w q idx ≤ 2 * (2 ^ addBlockBits m - 1) := by
  rw [sum_finSum]
  have hL : ∑ i, addPairWeight m w q (finSumFinEquiv (.inl i)) = 2 ^ addBlockBits m - 1 := by
    simp only [addPairWeight, Equiv.symm_apply_apply, sum_finProd_ite_fst, Nat.sum_fin_two_pow]
  have hR : ∑ i, addPairWeight m w q (finSumFinEquiv (.inr i)) ≤ 2 ^ addBlockBits m - 1 := by
    simp only [addPairWeight, Equiv.symm_apply_apply, sum_finProd_ite_pred, Nat.sum_fin_two_pow]
    split_ifs <;> omega
  omega

private def addStage2 (m w : ℕ) :
    Circuit signature
      (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w)) :=
  let B := 2 ^ addBlockBits m
  let K := addNumBlocks m w
  (Circuit.id signature _).append
    ((Circuit.pi fun q : Fin K => weightedGeGate (addPairWeight m w q) B).append
     (Circuit.pi fun q : Fin K => weightedEqCircuit (addPairWeight m w q) (B - 1)))

private def addStage3Carry (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w)) 1 :=
  let N := addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m
  let K := addNumBlocks m w
  orGate fun q' : Fin K =>
    if q'.val < q.val then
      andGate fun j : Fin K =>
        if j = q' then bitWire (Fin.natAdd N (Fin.castAdd K q'))
        else if q'.val < j.val ∧ j.val < q.val then
          bitWire (Fin.natAdd N (Fin.natAdd K j))
        else constGate (N + (K + K)) true
    else constGate (N + (K + K)) false

private def addStage3 (m w : ℕ) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w))
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        addNumBlocks m w) :=
  let K := addNumBlocks m w
  (Circuit.wiring signature (Fin.castAdd (K + K))).append (Circuit.pi (addStage3Carry m w))

private def addFinalWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Fin ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
      addNumBlocks m w) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl i => addPairWeight m w q i
    | .inr q' => if q' = q then 1 else 0

private theorem sum_addFinalWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ idx, addFinalWeight m w q idx ≤ 2 * (2 ^ addBlockBits m - 1) + 1 := by
  rw [sum_finSum]
  simp only [addFinalWeight, Equiv.symm_apply_apply, sum_ite_eq', mem_univ, ↓reduceIte]
  exact Nat.add_le_add_right (sum_addPairWeight_le m w q) 1

private def addStage4 (m w outW : ℕ) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        addNumBlocks m w)
      outW :=
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  Circuit.pi fun j : Fin outW =>
    if hj : j.val < K * b then
      have hq : j.val / b < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      weightedSymCircuit (addFinalWeight m w ⟨j.val / b, hq⟩) fun v => (v % B).testBit (j.val % b)
    else
      constGate _ false

/-- **Fixed-depth threshold circuit for iterated integer addition** [ChandraStockmeyerVishkin1984;
Vollmer1999]: sums `m` unsigned `w`-bit numbers and outputs the low `outW` bits of their sum in
depth `≤ 14` and polynomial gate and wire count. -/
def iteratedAddCircuit (m w outW : ℕ) : Circuit signature (m * w) outW :=
  (addStage4 m w outW).comp ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w)))

/-! ### Correctness of `iteratedAddCircuit` -/

private def addBlockSum (m w : ℕ) (x : BitString (m * w)) (q : ℕ) : ℕ :=
  if hq : q < addNumBlocks m w then
    ∑ p : Fin (m * w), addBlockWeight m w ⟨q, hq⟩ p * (x p).toNat
  else 0

private def addBlockPair (m w : ℕ) (x : BitString (m * w)) (q : ℕ) : ℕ :=
  let B := 2 ^ addBlockBits m
  addBlockSum m w x q % B + if q = 0 then 0 else addBlockSum m w x (q - 1) / B

private theorem addBlockSum_div_le (m w : ℕ) (x : BitString (m * w)) (q : ℕ) :
    addBlockSum m w x q / 2 ^ addBlockBits m ≤ 2 ^ addBlockBits m - 2 := by
  set B := 2 ^ addBlockBits m
  have hB2 : 2 ≤ B := two_le_two_pow_addBlockBits m
  unfold addBlockSum
  split_ifs with hq
  · have h1 := (weightedSum_le (addBlockWeight m w ⟨q, hq⟩) x).trans
      (sum_addBlockWeight_le m w ⟨q, hq⟩)
    have hm : m ≤ B - 1 := Nat.le_pred_of_lt (Nat.lt_pow_succ_log_self one_lt_two m)
    have hlt : ∑ p : Fin (m * w), addBlockWeight m w ⟨q, hq⟩ p * (x p).toNat < B * (B - 1) :=
      (h1.trans (Nat.mul_le_mul_right _ hm)).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    have := Nat.div_lt_of_lt_mul hlt
    omega
  · simp

private theorem addBlockPair_le (m w : ℕ) (x : BitString (m * w)) (q : ℕ) :
    addBlockPair m w x q ≤ 2 * 2 ^ addBlockBits m - 2 := by
  have hB2 := two_le_two_pow_addBlockBits m
  have h1 := Nat.le_pred_of_lt
    (Nat.mod_lt (addBlockSum m w x q) (by omega : 0 < 2 ^ addBlockBits m))
  dsimp only [addBlockPair]
  split_ifs
  · omega
  · have := addBlockSum_div_le m w x (q - 1)
    omega

private theorem eval_addStage1_pair (m w : ℕ) (x : BitString (m * w))
    (q : Fin (addNumBlocks m w)) :
    ∑ idx, addPairWeight m w q idx * ((addStage1 m w).eval interpretation x idx).toNat =
      addBlockPair m w x q.val := by
  let b := addBlockBits m
  let B := 2 ^ b
  have hB2 : 2 ≤ B := two_le_two_pow_addBlockBits m
  set y1 := (addStage1 m w).eval interpretation x
  have hy1_L (q' : Fin (addNumBlocks m w)) (r : Fin b) :
      y1 (finSumFinEquiv (.inl (finProdFinEquiv (q', r)))) =
        (addBlockSum m w x q'.val % B).testBit r.val := by
    simp only [y1, addStage1, circuit_simps, finSumFinEquiv_apply_left, eval_packWords,
      eval_weightedSymCircuit, addBlockSum, q'.isLt, ↓reduceDIte, B, b]
  have hy1_R (q' : Fin (addNumBlocks m w)) (r : Fin b) :
      y1 (finSumFinEquiv (.inr (finProdFinEquiv (q', r)))) =
        (addBlockSum m w x q'.val / B).testBit r.val := by
    simp only [y1, addStage1, circuit_simps, finSumFinEquiv_apply_right, eval_packWords,
      eval_weightedSymCircuit, addBlockSum, q'.isLt, ↓reduceDIte, B, b]
  rw [sum_finSum]
  have hL : ∑ i, addPairWeight m w q (finSumFinEquiv (.inl i)) *
      (y1 (finSumFinEquiv (.inl i))).toNat = addBlockSum m w x q.val % B := by
    simp only [addPairWeight, Equiv.symm_apply_apply, ite_mul, zero_mul, sum_finProd_ite_fst, hy1_L]
    exact Nat.sum_two_pow_mul_testBit (Nat.mod_lt _ (by omega))
  have hR : ∑ i, addPairWeight m w q (finSumFinEquiv (.inr i)) *
      (y1 (finSumFinEquiv (.inr i))).toNat =
      if q.val = 0 then 0 else addBlockSum m w x (q.val - 1) / B := by
    simp only [addPairWeight, Equiv.symm_apply_apply, ite_mul, zero_mul, sum_finProd_ite_pred]
    split_ifs with hq0
    · rfl
    · simp only [hy1_R]
      exact Nat.sum_two_pow_mul_testBit
        ((addBlockSum_div_le m w x (q.val - 1)).trans_lt
          (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))
  rw [hL, hR]
  rfl

private theorem eval_addStage3_carry (m w : ℕ) (x : BitString (m * w))
    (q : Fin (addNumBlocks m w)) :
    ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w))).eval interpretation x
        (finSumFinEquiv (.inr q)) =
      decide (blockCarry (2 ^ addBlockBits m) (addBlockPair m w x) q.val = 1) := by
  let B := 2 ^ addBlockBits m
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := two_le_two_pow_addBlockBits m
  rw [Circuit.eval_comp, Circuit.eval_comp, Bool.eq_iff_iff, decide_eq_true_iff,
    blockCarry_eq_one_iff hB2 _ K (fun q' _ => addBlockPair_le m w x q') q.val q.isLt.le]
  set y1 := (addStage1 m w).eval interpretation x
  set y2 := (addStage2 m w).eval interpretation y1
  simp only [addStage3, addStage3Carry, circuit_simps, finSumFinEquiv_apply_right,
    eval_orGate, decide_eq_true_eq]
  have hgen (q' : Fin (addNumBlocks m w)) :
      y2 (Fin.natAdd (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
          (Fin.castAdd (addNumBlocks m w) q')) =
        decide (B ≤ addBlockPair m w x q'.val) := by
    simp only [y2, addStage2, circuit_simps, eval_weightedGeGate, y1, eval_addStage1_pair, B]
  have hprop (k : Fin (addNumBlocks m w)) :
      y2 (Fin.natAdd (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
          (Fin.natAdd (addNumBlocks m w) k)) =
        decide (addBlockPair m w x k.val = B - 1) := by
    simp only [y2, addStage2, circuit_simps, eval_weightedEqCircuit, y1, eval_addStage1_pair, B]
  refine ⟨fun ⟨q', hq'⟩ => ?_, fun ⟨q', hq'q, hBq', hmid⟩ => ?_⟩
  · split_ifs at hq' with hlt
    · rw [eval_andGate, decide_eq_true_eq] at hq'
      refine ⟨q'.val, hlt,
        by simpa only [↓reduceIte, eval_bitWire, hgen, decide_eq_true_eq] using hq' q',
        fun k hk1 hk2 => ?_⟩
      have hne : (⟨k, hk2.trans q.isLt⟩ : Fin K) ≠ q' := by grind
      simpa only [hne, ↓reduceIte, hk1, hk2, and_self, eval_bitWire, hprop,
        decide_eq_true_eq] using hq' ⟨k, hk2.trans q.isLt⟩
    · simp at hq'
  · refine ⟨⟨q', hq'q.trans q.isLt⟩, ?_⟩
    simp only [hq'q, ↓reduceIte, eval_andGate, decide_eq_true_eq]
    intro k
    split_ifs with hkq hbtw
    · subst hkq
      simpa only [eval_bitWire, hgen, decide_eq_true_eq] using hBq'
    · simpa only [eval_bitWire, hprop, decide_eq_true_eq] using hmid k.val hbtw.1 hbtw.2
    · simp

private theorem sum_addBlockPair_carry_eq (m w : ℕ) (x : BitString (m * w)) :
    let B := 2 ^ addBlockBits m
    ∑ q ∈ range (addNumBlocks m w),
        ((addBlockPair m w x q + blockCarry B (addBlockPair m w x) q) % B) * B ^ q =
      iteratedAddVal m w x := by
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := two_le_two_pow_addBlockBits m
  have hDlast : addBlockSum m w x (w / b + 1) = 0 := by
    rw [addBlockSum, dite_eq_left (show w / b + 1 < addNumBlocks m w from Nat.lt_succ_self _)]
    exact sum_eq_zero fun p _ => by
      change addBlockWeight m w (Fin.last (w / b + 1)) p * _ = 0
      rw [addBlockWeight_last, zero_mul]
  have hcarryK : blockCarry B (addBlockPair m w x) K = 0 := by
    change (addBlockPair m w x (w / b + 1) + blockCarry B (addBlockPair m w x) (w / b + 1)) / B = 0
    have := blockCarry_le_one hB2 _ K (fun q _ => addBlockPair_le m w x q)
      (w / b + 1) (Nat.le_succ _)
    have hAlast : addBlockPair m w x (w / b + 1) ≤ B - 2 := by
      dsimp only [addBlockPair]
      rw [hDlast, Nat.zero_mod, zero_add, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      exact addBlockSum_div_le m w x (w / b)
    exact Nat.div_eq_of_lt (by omega)
  have hsum_A : ∑ q ∈ range K, addBlockPair m w x q * B ^ q = iteratedAddVal m w x := by
    rw [← sum_addBlockVal_eq m w x]
    have hfin : ∑ q : Fin K, (∑ p : Fin (m * w), addBlockWeight m w q p * (x p).toNat) * B ^ q.val =
        ∑ q ∈ range K, addBlockSum m w x q * B ^ q := by
      rw [← Fin.sum_univ_eq_sum_range (fun q => addBlockSum m w x q * B ^ q)]
      exact sum_congr rfl fun q _ => by rw [addBlockSum, dite_eq_left q.isLt]
    have hDsum : ∑ q ∈ range K, addBlockSum m w x q * B ^ q =
        (∑ q ∈ range K, (addBlockSum m w x q % B) * B ^ q) +
        ∑ q ∈ range K, (addBlockSum m w x q / B) * B ^ (q + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by
        rw [pow_succ', ← mul_assoc, mul_comm (addBlockSum m w x q / B) B, ← add_mul,
          Nat.mod_add_div]
    have hshift : ∑ q ∈ range K, (addBlockSum m w x q / B) * B ^ (q + 1) =
        ∑ q ∈ range K, (if q = 0 then 0 else addBlockSum m w x (q - 1) / B) * B ^ q := by
      conv_lhs => rw [show K = (w / b + 1) + 1 from rfl, sum_range_succ]
      conv_rhs => rw [show K = (w / b + 1) + 1 from rfl, sum_range_succ']
      simp only [hDlast, Nat.zero_div, zero_mul, add_zero, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [hfin, hDsum, hshift, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by simp only [addBlockPair, add_mul, B, b]
  simpa only [hcarryK, zero_mul, add_zero, hsum_A] using sum_blockCarry_eq B (addBlockPair m w x) K

/-- `iteratedAddCircuit m w outW` computes the low `outW` bits of `iteratedAddVal m w x`. -/
theorem eval_iteratedAddCircuit (m w outW : ℕ) (x : BitString (m * w)) (j : Fin outW) :
    (iteratedAddCircuit m w outW).eval interpretation x j =
      (iteratedAddVal m w x).testBit j.val := by
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := two_le_two_pow_addBlockBits m
  set y3 := ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w))).eval interpretation x
  rw [← sum_addBlockPair_carry_eq m w x,
    testBit_sum_radix (show 1 ≤ addBlockBits m from Nat.succ_pos _) _
      (fun q _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp only [iteratedAddCircuit, Circuit.eval_comp, addStage4, Circuit.eval_pi]
  split_ifs with hj
  · rw [eval_weightedSymCircuit]
    have hq : j.val / b < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hy3_L (idx : Fin (K * b + K * b)) :
        y3 (finSumFinEquiv (.inl idx)) = (addStage1 m w).eval interpretation x idx := by
      simp only [y3, addStage3, addStage2, circuit_simps, finSumFinEquiv_apply_left]
      rfl
    have hfinW : ∑ idx, addFinalWeight m w ⟨j.val / b, hq⟩ idx * (y3 idx).toNat =
        addBlockPair m w x (j.val / b) + blockCarry B (addBlockPair m w x) (j.val / b) := by
      rw [sum_finSum]
      refine congrArg₂ (· + ·) ?_ ?_
      · simpa only [addFinalWeight, Equiv.symm_apply_apply, hy3_L] using
          eval_addStage1_pair m w x ⟨j.val / b, hq⟩
      · simp only [addFinalWeight, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, ↓reduceIte, y3, eval_addStage3_carry]
        have hle := blockCarry_le_one hB2 _ K (fun q' _ => addBlockPair_le m w x q')
          (j.val / b) hq.le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with hc | hc <;> simp [B, b, hc]
    simp only [y3, Circuit.eval_comp] at hfinW
    rw [hfinW]
  · simp

/-! ### Simultaneous depth, gate-count, and wire-count budget -/

private theorem two_pow_addBlockBits_le (m : ℕ) : 2 ^ addBlockBits m ≤ 2 * (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · rw [addBlockBits, pow_succ']
    have := Nat.pow_log_le_self 2 hm.ne'
    omega

private theorem sum_addBlockWeight_le_sq (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ p : Fin (m * w), addBlockWeight m w q p ≤ 2 * (m + 1) ^ 2 := by
  have hB := two_pow_addBlockBits_le m
  calc ∑ p, addBlockWeight m w q p
      ≤ m * (2 ^ addBlockBits m - 1) := sum_addBlockWeight_le m w q
    _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul (Nat.le_add_right m 1) (by omega)
    _ = 2 * (m + 1) ^ 2 := by ring

private theorem iteratedAddCircuit_budget (m w outW : ℕ) :
    HasBudget (Threshold.iteratedAddCircuit m w outW) 14
      (30 * (w + 2 * m + 2) * (m + 1) ^ 2 + 20 * (w + 2) ^ 3 + 30 * outW * (m + 1) + 20)
      (60 * (w + 2 * m + 2) * (m + 1) ^ 4 + 20 * (w + 2) ^ 3 +
        100 * outW * (m + 1) ^ 2 + 20 * (w + 2) * (m + 1) + 20) := by
  have hB := two_pow_addBlockBits_le m
  have hK : addNumBlocks m w ≤ w + 2 := by
    have := Nat.div_le_self w (addBlockBits m)
    dsimp only [addNumBlocks]
    omega
  have hKb : addNumBlocks m w * addBlockBits m ≤ w + 2 * m + 2 := by
    have := Nat.div_mul_le_self w (addBlockBits m)
    have h2 : addBlockBits m ≤ m + 1 := by
      have := Nat.log_le_self 2 m
      dsimp only [addBlockBits]
      omega
    dsimp only [addNumBlocks]
    rw [Nat.add_mul]
    omega
  have hm2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
  have h1 : HasBudget (addStage1 m w) 4
      (30 * (w + 2 * m + 2) * (m + 1) ^ 2) (60 * (w + 2 * m + 2) * (m + 1) ^ 4) := by
    have hhalf (f : ℕ → Fin (addBlockBits m) → Bool) :=
      HasBudget.packWords fun (q : Fin (addNumBlocks m w)) (r : Fin (addBlockBits m)) =>
        HasBudget.weightedSymCircuit (addBlockWeight m w q) (fun v => f v r)
          (sum_addBlockWeight_le_sq m w q)
    have hfac1 : 2 * (4 * (2 * (m + 1) ^ 2) + 5) ≤ 30 * (m + 1) ^ 2 := by omega
    have hfac2 : 2 * (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2)) ≤ 60 * (m + 1) ^ 4 := by
      have : (m + 1) ^ 4 = ((m + 1) ^ 2) ^ 2 := by ring
      nlinarith
    refine ((hhalf fun v r => (v % 2 ^ addBlockBits m).testBit r.val).append
      (hhalf fun v r => (v / 2 ^ addBlockBits m).testBit r.val)).mono (by omega) ?_ ?_
    · exact ((show _ = (addNumBlocks m w * addBlockBits m) *
          (2 * (4 * (2 * (m + 1) ^ 2) + 5)) by ring).trans_le
        (Nat.mul_le_mul hKb hfac1)).trans_eq (by ring)
    · exact ((show _ = (addNumBlocks m w * addBlockBits m) *
          (2 * (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2))) by ring).trans_le
        (Nat.mul_le_mul hKb hfac2)).trans_eq (by ring)
  have h2 : HasBudget (addStage2 m w) 3 (5 * addNumBlocks m w) (20 * (w + 2) * (m + 1)) := by
    have hpair (q : Fin (addNumBlocks m w)) : ∑ idx, addPairWeight m w q idx ≤ 4 * (m + 1) :=
      (sum_addPairWeight_le m w q).trans (by omega)
    have hge := HasBudget.pi fun q => HasBudget.weightedGeGate _ (2 ^ addBlockBits m) (hpair q)
    have heq := HasBudget.pi fun q =>
      HasBudget.weightedEqCircuit _ (2 ^ addBlockBits m - 1) (hpair q)
    exact ((HasBudget.id _).append (hge.append heq)).mono (by omega) (by omega) (by nlinarith)
  have h3 : HasBudget (addStage3 m w) 3
      (addNumBlocks m w * (addNumBlocks m w * (addNumBlocks m w + 1) + 1))
      (addNumBlocks m w * (addNumBlocks m w * addNumBlocks m w + addNumBlocks m w)) := by
    have hcarry (q : Fin (addNumBlocks m w)) : HasBudget (addStage3Carry m w q) 3
        (addNumBlocks m w * (addNumBlocks m w + 1) + 1)
        (addNumBlocks m w * addNumBlocks m w + addNumBlocks m w) := by
      refine (HasBudget.orGate (d := 2) (s := addNumBlocks m w * 1 + 1) (w := addNumBlocks m w)
        fun q' => ?_).mono le_rfl (by nlinarith) (by nlinarith)
      split_ifs
      · refine (HasBudget.andGate (d := 1) (s := 1) (w := 0) fun j => ?_).mono
          le_rfl le_rfl (by omega)
        split_ifs
        · exact (HasBudget.bitWire _).mono (by omega) (by omega) le_rfl
        · exact (HasBudget.bitWire _).mono (by omega) (by omega) le_rfl
        · exact HasBudget.constGate _ true
      · exact (HasBudget.constGate _ false).mono (by omega) (by omega) (by omega)
    exact ((HasBudget.wiring _).append (HasBudget.pi hcarry)).mono (by omega) (by omega) (by omega)
  have h4 : HasBudget (addStage4 m w outW) 4
      (30 * outW * (m + 1)) (100 * outW * (m + 1) ^ 2) := by
    have hpi : HasBudget (addStage4 m w outW) 4
        (outW * (4 * (4 * (m + 1) + 1) + 5))
        (outW * (2 * (4 * (m + 1) + 2) * (4 * (m + 1) + 3))) :=
      HasBudget.pi fun j => by
        split_ifs with hj
        · have hq : j.val / addBlockBits m < addNumBlocks m w :=
            Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hfw := sum_addFinalWeight_le m w ⟨j.val / addBlockBits m, hq⟩
          exact HasBudget.weightedSymCircuit _ _ (by omega : ∑ idx, _ ≤ 4 * (m + 1) + 1)
        · exact (HasBudget.constGate _ false).mono (by omega) (by omega) (by omega)
    have hw : 2 * (4 * (m + 1) + 2) * (4 * (m + 1) + 3) ≤ 100 * (m + 1) ^ 2 := by nlinarith
    exact hpi.mono le_rfl (by nlinarith) ((Nat.mul_le_mul_left outW hw).trans_eq (by ring))
  have hK2 := Nat.pow_le_pow_left hK 2
  have hK3 := Nat.pow_le_pow_left hK 3
  exact (h4.comp (h3.comp (h2.comp h1))).mono (by omega) (by nlinarith) (by nlinarith)

/-- Coarse symmetric budget for `iteratedAddCircuit m w outW` when `m + 1 ≤ M`, `w + 2 ≤ W`,
and `outW ≤ W`. -/
theorem IteratedArithmetic.iteratedAddCircuit_budget_uniform {m w outW M W : ℕ}
    (hm : m + 1 ≤ M) (hw : w + 2 ≤ W) (ho : outW ≤ W) :
    HasBudget (Threshold.iteratedAddCircuit m w outW) 14
      (60 * (W + 2 * M) * M ^ 4 + 20 * W ^ 3 + 120 * W * M ^ 2 + 20)
      (60 * (W + 2 * M) * M ^ 4 + 20 * W ^ 3 + 120 * W * M ^ 2 + 20) := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have h1 : w + 2 * m + 2 ≤ W + 2 * M := by omega
  have hm24 : (m + 1) ^ 2 ≤ M ^ 4 :=
    (Nat.pow_le_pow_right hm1 (by decide : 2 ≤ 4)).trans (Nat.pow_le_pow_left hm 4)
  have hm12 : m + 1 ≤ M ^ 2 :=
    (pow_one (m + 1)).symm.trans_le
      ((Nat.pow_le_pow_right hm1 (by decide : 1 ≤ 2)).trans (Nat.pow_le_pow_left hm 2))
  have : (w + 2 * m + 2) * (m + 1) ^ 2 ≤ (W + 2 * M) * M ^ 4 := Nat.mul_le_mul h1 hm24
  have : (w + 2 * m + 2) * (m + 1) ^ 4 ≤ (W + 2 * M) * M ^ 4 := by gcongr
  have : (w + 2) ^ 3 ≤ W ^ 3 := by gcongr
  have : outW * (m + 1) ≤ W * M ^ 2 := Nat.mul_le_mul ho hm12
  have : outW * (m + 1) ^ 2 ≤ W * M ^ 2 := by gcongr
  have : (w + 2) * (m + 1) ≤ W * M ^ 2 := Nat.mul_le_mul hw hm12
  exact (iteratedAddCircuit_budget m w outW).mono le_rfl (by nlinarith) (by nlinarith)

/-- `iteratedAddCircuit m w outW` has fixed depth at most `14`. -/
theorem depth_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).depth ≤ 14 :=
  (iteratedAddCircuit_budget m w outW).depth_le

/-- Polynomial gate-count bound for `iteratedAddCircuit m w outW`. -/
theorem size_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).size ≤
      30 * (w + 2 * m + 2) * (m + 1) ^ 2 + 20 * (w + 2) ^ 3 + 30 * outW * (m + 1) + 20 :=
  (iteratedAddCircuit_budget m w outW).size_le

/-- Polynomial wire-count bound for `iteratedAddCircuit m w outW`. -/
theorem totalFanIn_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).totalFanIn ≤
      60 * (w + 2 * m + 2) * (m + 1) ^ 4 + 20 * (w + 2) ^ 3 +
        100 * outW * (m + 1) ^ 2 + 20 * (w + 2) * (m + 1) + 20 :=
  (iteratedAddCircuit_budget m w outW).totalFanIn_le

/-- **Iterated integer addition in fixed-depth `TC⁰`** [ChandraStockmeyerVishkin1984;
Vollmer1999]: `m` unsigned `w`-bit numbers are summed in depth `≤ 14` with polynomial gate and
wire counts. -/
theorem exists_iteratedAdd_circuit (m w outW : ℕ) :
    ∃ C : Circuit signature (m * w) outW,
      (∀ x j, C.eval interpretation x j = (iteratedAddVal m w x).testBit j.val) ∧
      C.depth ≤ 14 ∧
      C.size ≤ 30 * (w + 2 * m + 2) * (m + 1) ^ 2 + 20 * (w + 2) ^ 3 +
        30 * outW * (m + 1) + 20 ∧
      C.totalFanIn ≤ 60 * (w + 2 * m + 2) * (m + 1) ^ 4 + 20 * (w + 2) ^ 3 +
        100 * outW * (m + 1) ^ 2 + 20 * (w + 2) * (m + 1) + 20 :=
  ⟨iteratedAddCircuit m w outW, eval_iteratedAddCircuit m w outW,
    depth_iteratedAddCircuit_le m w outW, size_iteratedAddCircuit_le m w outW,
    totalFanIn_iteratedAddCircuit_le m w outW⟩

end Cslib.Circuits.Boolean.Threshold
