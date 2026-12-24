/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Truncation
public meta import CslibFrontier.Crypto.Protocols.MPC.ABY3.Conversions
import CslibFrontier.Crypto.Protocols.MPC.ABY3.Concrete

/-!
# Checked Non-Vacuity and Boundary Witnesses for ABY3

Evaluates the ABY3 dot-product sharing and fixed-point truncation (`Trunc1` and `Trunc2`) at
concrete parameters (`k = 8, d = 2, x = -20` over `ZMod 256`), checks that each no-wrap
predicate is needed: when it fails, the truncation error exceeds `1`, and verifies 64-bit
`rippleCarryShare`, `rippleAddShare`, and `a2bShare` execution without exponential closure blowup.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ABY3

open Cslib.Crypto.Protocols.MPC.Replicated3PC
open Cslib.Crypto.Protocols.MPC.ABY3

private def witnessDotX : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![10, 20, -29]
  | 1 => ![5, 7, -10]
  | 2 => ![30, 40, -75]
  | 3 => ![12, 13, -26]

private def witnessDotY : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![1, 1, 1]
  | 1 => ![2, 1, 1]
  | 2 => ![2, 2, 2]
  | 3 => ![5, 6, -10]

private def witnessZero256 : RSS3Share (ZMod (2 ^ 8)) := ![17, 29, -46]

private def witnessShareNeg20 : RSS3Share (ZMod (2 ^ 8)) := ![100, 50, 86]

/-- Concrete witness (`k = 8, d = 2, x = -20`): length-4 dot product equals `-20`, `trunc1` has
error `≤ 1`, and the exact wrap probabilities of `trunc1` and `trunc2` equal `20 / 256`. -/
private theorem witness_aby3_k8_d2_neg20 :
    reconstruct (dotProdShare witnessDotX witnessDotY witnessZero256) = (-20 : ZMod (2 ^ 8)) ∧
    |trunc1 8 2 (witnessShareNeg20 0) (witnessShareNeg20 1 + witnessShareNeg20 2) -
      (-20 : ℤ) / (2 ^ 2 : ℤ)| ≤ 1 ∧
    trunc1WrapProb 8 (-20) = (20 : ℝ) / 256 ∧
    trunc2WrapProb 8 (-20) = (20 : ℝ) / 256 := by
  have hzero : reconstruct witnessZero256 = 0 := by
    simp only [reconstruct, witnessZero256, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hshare : reconstruct witnessShareNeg20 = (-20 : ZMod (2 ^ 8)) := by decide
  have hsum : witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
      ((-20 : ℤ) : ZMod (2 ^ 8)) := by
    rw [show witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
        reconstruct witnessShareNeg20 by simp only [reconstruct]; ring, hshare]
    norm_num
  have hbound : |(-20 : ℤ)| ≤ (2 ^ 8 : ℤ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reconstruct_dotProdShare witnessDotX witnessDotY witnessZero256 hzero]
    simp only [Fin.sum_univ_four, reconstruct, witnessDotX, witnessDotY,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · exact trunc1_error_le_one_of_noWrap hsum (Or.inr ⟨by norm_num, by
      have hval : ((100 : ZMod (2 ^ 8)).val : ℤ) = 100 := by
        exact_mod_cast ZMod.val_natCast_of_lt (n := 2 ^ 8) (a := 100) (by norm_num)
      change ((100 : ZMod (2 ^ 8)).val : ℤ) < (2 ^ 8 : ℤ) - |(-20 : ℤ)|
      rw [hval]
      norm_num⟩)
  · rw [trunc1WrapProb_eq hbound]
    norm_num
  · rw [trunc2WrapProb_eq hbound]
    norm_num

/-- Negative boundary witness: when `Trunc1NoWrap` fails (`x = 20`, `u = 10 < 20`, `v = 10`),
`trunc1 8 2 u v` suffers a wrap-around error far exceeding `1` (proving `Trunc1NoWrap` is
essential). -/
theorem witness_trunc1_wrap_error :
    (10 : ZMod (2 ^ 8)) + (10 : ZMod (2 ^ 8)) = ((20 : ℤ) : ZMod (2 ^ 8)) ∧
    ¬ Trunc1NoWrap 8 20 (10 : ZMod (2 ^ 8)) ∧
    1 < |trunc1 8 2 (10 : ZMod (2 ^ 8)) (10 : ZMod (2 ^ 8)) - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h10 : (10 : ZMod (2 ^ 8)).val = 10 := ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    rcases h with ⟨_, hle⟩ | ⟨hneg, _⟩
    · rw [h10] at hle
      norm_num at hle
    · norm_num at hneg
  · simp only [trunc1, h10]
    norm_num

/-- Negative boundary witness: when `Trunc2NoWrap` fails (`x = 20`, `r = 250`,
`x + r.val = 270 ≥ 256`), `trunc2 8 2 (20 + r) r` suffers a wrap-around error far exceeding `1`. -/
theorem witness_trunc2_wrap_error :
    ¬ Trunc2NoWrap 8 20 (250 : ZMod (2 ^ 8)) ∧
    1 < |trunc2 8 2 ((20 : ZMod (2 ^ 8)) + 250) 250 - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h250 : (250 : ZMod (2 ^ 8)).val = 250 := ZMod.val_natCast_of_lt (by norm_num)
  have hsum : ((20 : ZMod (2 ^ 8)) + 250).val = 14 := by
    have heq : (20 : ZMod (2 ^ 8)) + 250 = (14 : ZMod (2 ^ 8)) := by decide
    rw [heq]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := h.2
    rw [h250] at h2
    norm_num at h2
  · simp only [trunc2, h250, hsum]
    norm_num

/-! ### Checked Concrete-Security Regimes and Refutations (`ABY3.Concrete`) -/

section ConcreteExamples

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal NNReal

-- Non-trivial real-vs-real input privacy at `I = {0}` for `dotProdProtocol` (`x0 ≠ x1`, `y0 ≠ y1`).
example :
    let x0 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 2, 0]
    let y0 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 1, 2]
    let x1 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 2, 1]
    let y1 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 1, 1]
    Game.IndistinguishableWithin
      (jointRealGame (dotProdProtocol 1 (ZMod 8)) noOracleWorld ({0} : Finset (Fin 3))
        (fun i => (fun j => partyHold (x0 j) i, fun j => partyHold (y0 j) i)))
      (jointRealGame (dotProdProtocol 1 (ZMod 8)) noOracleWorld ({0} : Finset (Fin 3))
        (fun i => (fun j => partyHold (x1 j) i, fun j => partyHold (y1 j) i)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  dotProdProtocol_inputIndistinguishableWithin ({0} : Finset (Fin 3)) _ _ _ _
    (by
      funext i
      rcases i with ⟨i, hi⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      rfl)
    (by
      simp only [Fin.sum_univ_one, reconstruct]
      decide)
    (fun _ (_ : Unit) _ => True)

-- `t = 1` sharpness for `B2Y`: identical active labels yield `0`-indistinguishability at `I = {1}`,
-- while differing inactive labels yield exact advantage `1` at `I = {1, 2}`.
example :
    let b : RSS3Share (BitString 4) := 0
    let lbl0 : Fin 4 → Bool → ZMod 8 := fun _ _ => 0
    let lbl1 : Fin 4 → Bool → ZMod 8 := fun j bit => if j = 0 ∧ bit = true then 1 else 0
    let perm : BitString 4 := 0
    let inp0 : (i : Fin 3) → B2YIn 4 (ZMod 8) i := fun i => match i with
      | 0 => (partyHold b 0, (lbl0, perm)) | 1 => partyHold b 1 | 2 => partyHold b 2
    let inp1 : (i : Fin 3) → B2YIn 4 (ZMod 8) i := fun i => match i with
      | 0 => (partyHold b 0, (lbl1, perm)) | 1 => partyHold b 1 | 2 => partyHold b 2
    Game.IndistinguishableWithin
        (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ({1} : Finset (Fin 3)) inp0)
        (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ({1} : Finset (Fin 3)) inp1)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.advantage
        (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ({1, 2} : Finset (Fin 3)) inp0
          (b2yTwoPartyDist 4 (ZMod 8) 0 0) 0)
        (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ({1, 2} : Finset (Fin 3)) inp1
          (b2yTwoPartyDist 4 (ZMod 8) 0 0) 0) = 1 := by
  refine ⟨b2yProtocol_inputIndistinguishableWithin _ _ _ _ _ _ ({1} : Finset (Fin 3))
    (by decide) ?_ ?_ _, ?_⟩
  · funext ⟨i, hi⟩
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    rfl
  · intro j
    have hr : reconstruct (0 : RSS3Share (BitString 4)) j = false := rfl
    simp [hr]
  · refine advantage_b2yTwoParty_eq_one 0 _ _ 0 0 (by decide) 0

-- `< 1` truncation slack regime (`B = 2^8`, `k = 16`, bound `2^8 / 2^16 < 1`) paired with
-- concrete admissible adversary `pure 256` and `|x| = 2^8` wrap refutation at `k = 8`.
example :
    let WithinBound : ℕ → Unit → (Unit → ProbComp ℤ) → Prop :=
      fun _ _ adv => ∀ x ∈ (adv ()).eval.support, |x| ≤ (2 ^ 8 : ℤ)
    WithinBound 0 () (fun _ => pure 256) ∧
      ((2 ^ 8 : ℝ≥0) / (2 : ℝ≥0) ^ 16 < 1) ∧
      Game.SuccWithin (trunc1WrapGame fun _ => 16) WithinBound
        (fun _ _ => ((2 ^ 8 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 16) ∧
      Game.SuccWithin (trunc1ErrorGame (fun _ => 16) (fun _ => 2)) WithinBound
        (fun _ _ => ((2 ^ 8 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 16) ∧
      Game.SuccWithin (trunc2ErrorGame (fun _ => 16) (fun _ => 2)) WithinBound
        (fun _ _ => ((2 ^ 8 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 16) ∧
      ¬ Game.SuccWithin (trunc1WrapGame fun _ => 8) WithinBound (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (trunc2WrapGame fun _ => 8) WithinBound (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    norm_num
  · exact trunc1Wrap_succWithin (fun _ => 16) (fun _ => 2 ^ 8) _ fun _ _ _ hw => hw
  · exact trunc1Error_succWithin (fun _ => 16) (fun _ => 2) (fun _ => 2 ^ 8) _
      fun _ _ _ hw => hw
  · exact trunc2Error_succWithin (fun _ => 16) (fun _ => 2) (fun _ => 2 ^ 8) _
      fun _ _ _ hw => hw
  · exact not_trunc1Wrap_succWithin_of_lt (fun _ => 8) _ _ 0 () (2 ^ 8) (by norm_num)
      (fun x hx => by simp_all) (by norm_num)
  · exact not_trunc2Wrap_succWithin_of_lt (fun _ => 8) _ _ 0 () (2 ^ 8) (by norm_num)
      (fun x hx => by simp_all) (by norm_num)

-- Non-uniform concrete coin-sampler witness discharging `hclose` with `ε 0 + ε 1 + ε 2 < 1`
-- for `dotProdProtocol` without `import all` (exercising `sampleCoins_reshareProtocol`).
example (x : Fin 3 → (Fin 1 → ZMod 8 × ZMod 8) × (Fin 1 → ZMod 8 × ZMod 8)) :
    let bad0 : ProbComp (ZMod 8) :=
      ProbComp.uniform (Fin 4) >>= fun b => if b = 0 then pure 0 else ProbComp.uniform (ZMod 8)
    let sampleCoins' : Fin 3 → ProbComp (ZMod 8)
      | 0 => bad0
      | 1 => ProbComp.uniform (ZMod 8)
      | 2 => ProbComp.uniform (ZMod 8)
    let ε : Fin 3 → ℝ≥0
      | 0 => 1 / 4
      | 1 => 0
      | 2 => 0
    (ε 0 + ε 1 + ε 2 < 1) ∧
      (ProbComp.eval ((dotProdProtocol 1 (ZMod 8)).sampleCoins 1) = PMF.uniformOfFintype (ZMod 8)) ∧
      Game.IndistinguishableWithin
        (jointIdealGame (rss3ViewFunctionality fun inp =>
          dotProdLocal (inp 0).fst (inp 0).snd +
          dotProdLocal (inp 1).fst (inp 1).snd +
          dotProdLocal (inp 2).fst (inp 2).snd)
          ({0} : Finset (Fin 3)) (singlePartySim (fun _ => ZMod 8)
            (reshareSimView fun _ p => dotProdLocal p.fst p.snd) ({0} : Finset (Fin 3))) x)
        (jointRealGame { dotProdProtocol 1 (ZMod 8) with sampleCoins := sampleCoins' }
          noOracleWorld ({0} : Finset (Fin 3)) x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => ε 0 + ε 1 + ε 2) := by
  intro bad0 sampleCoins' ε
  have hbad0 :
      CloseTo (ProbComp.eval bad0) (PMF.uniformOfFintype (ZMod 8)) ((ε 0 : ℝ≥0) : ℝ≥0∞) := by
    refine CloseTo.of_one_sub_mul_le fun z => ?_
    dsimp only [bad0]
    rw [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype,
      Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply, Fintype.card_fin, ZMod.card, Nat.cast_ofNat]
    have h4 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
      rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ by ring]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hcoeff : (1 - ((ε 0 : ℝ≥0) : ℝ≥0∞)) * (8 : ℝ≥0∞)⁻¹ =
        4⁻¹ * 8⁻¹ + 4⁻¹ * 8⁻¹ + 4⁻¹ * 8⁻¹ := by
      rw [show ((ε 0 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ by simp [ε], ← h4,
        ENNReal.add_sub_cancel_right (by norm_num), add_mul, add_mul]
    rw [hcoeff]
    exact add_le_add (add_le_add le_add_self le_rfl) le_rfl
  refine ⟨by dsimp only [ε]; norm_num, ?_, ?_⟩
  · simp [dotProdProtocol, sampleCoins_reshareProtocol]
  · refine dotProdProtocol_perturbedCoins_indistinguishableWithin 1 (ZMod 8) ({0} : Finset (Fin 3))
      (by decide) x sampleCoins' ε ?_ _
    intro i
    fin_cases i
    · exact hbad0
    · simp [sampleCoins', ε]
    · simp [sampleCoins', ε]

-- Exact `(1 - 2 ^ (-4))` advantage break for `B2A` zero coins against *every* simulator `S`
-- (separating `zeroCoins` from honest `b2aProtocol 4`, where `b2aProtocol_indistinguishableWithin`
-- achieves advantage `0`).
example :
    let zeroCoins : (i : Fin 3) → ProbComp (B2ACoins (3 + 1) i) := fun i => match i with
      | 0 => pure (0, 0) | 1 => pure 0 | 2 => pure 0
    let bFlip : RSS3Share (BitString (3 + 1)) :=
      fun p j => if p = 1 ∧ j.val = 0 then true else false
    ¬ ∃ (S : CoalitionSimulator (b2aSchedule (3 + 1))
        (fun _ => BitString (3 + 1) × BitString (3 + 1)) (B2ACoins (3 + 1))
        (fun _ => ZMod (2 ^ (3 + 1)) × ZMod (2 ^ (3 + 1))) ({2} : Finset (Fin 3))),
      Game.IndistinguishableWithin
        (jointIdealGame
          (rss3ViewFunctionality fun x : Fin 3 → BitString (3 + 1) × BitString (3 + 1) =>
            bitsToZMod (2 ^ (3 + 1)) (reconstruct fun j => (x j).fst))
          ({2} : Finset (Fin 3)) S (fun p => partyHold bFlip p))
        (jointRealGame { ABY3.b2aProtocol (3 + 1) with sampleCoins := zeroCoins }
          noOracleWorld ({2} : Finset (Fin 3)) (fun p => partyHold bFlip p))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  rintro zeroCoins bFlip ⟨S, hS⟩
  have hbd := hS 0 () (b2aZeroCoinsDist (3 + 1) 1) trivial
  have hle : (1 - (2 : ℝ≥0)⁻¹ ^ (3 + 1) : ℝ≥0) ≤ 1 / 2 := by
    have hadv := (advantage_b2aZeroCoins_eq 3 S 0).symm
    dsimp only at hadv
    dsimp only [zeroCoins, bFlip] at hbd
    convert hbd using 1
    exact hadv
  have hle' := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_sub (pow_le_one₀ (by positivity) (by norm_num))] at hle'
  push_cast at hle'
  norm_num at hle'

/-! ### 64-Bit `rippleCarryShare` / `a2bShare` Runtime Regression and Recurrence Checks -/

private def a2b64Input : RSS3Share (ZMod (2 ^ 64))
  | 0 => (0xffffffffffffffff : ZMod (2 ^ 64))
  | 1 => (0x123456789abcdef0 : ZMod (2 ^ 64))
  | 2 => (0xedcba98765432114 : ZMod (2 ^ 64))

private def a2b64Mask : BitString 64 :=
  fun j => j.val % 2 == 1

private def a2b64CarryZero : Fin 64 → RSS3Share Bool :=
  fun j p =>
    let coin (q : Fin 3) : Bool := (q.val + j.val) % 3 == 1
    coin p + coin (p + 1)

private def a2b64OutZero : RSS3Share (BitString 64) :=
  fun p j =>
    let coin (q : Fin 3) : Bool := (q.val * 2 + j.val) % 3 == 0
    coin p + coin (p + 1)

-- Runtime regression check: full 64-bit `a2bShare` (and `rippleCarryShare` at bit 64 and
-- out-of-range bit 65) evaluates in milliseconds without `Θ(5 ^ k)` closure blowup.
set_option linter.hashCommand false in
#guard
  let out := a2bShare a2b64Input a2b64Mask a2b64CarryZero a2b64OutZero
  let A : RSS3Share (BitString 64) := fun i => match i with
    | 0 => a2b64Mask
    | 1 => zmodToBits (a2b64Input 0 + a2b64Input 1) + a2b64Mask
    | 2 => 0
  let B : RSS3Share (BitString 64) :=
    fun i => match i with | 0 => 0 | 1 => 0 | 2 => zmodToBits (a2b64Input 2)
  bitsToZMod (2 ^ 64) (reconstruct out) == (3 : ZMod (2 ^ 64)) &&
    reconstruct (rippleCarryShare A B a2b64CarryZero 64) == true &&
    List.ofFn (rippleCarryShare A B a2b64CarryZero 65) == [false, false, false]

-- Kernel-checked recurrence equivalence and boundary witness for `rippleCarryShare`.
example :
    let A : RSS3Share (BitString 2) := fun p _ => p == 0
    let B : RSS3Share (BitString 2) := fun p _ => p != 2
    let α : Fin 2 → RSS3Share Bool := fun _ _ => false
    rippleCarryShare A B α 0 = 0 ∧
      rippleCarryShare A B α 1 =
        (let c := rippleCarryShare A B α 0
         rss3MulLocal (fun p => A p 0 + c p) (fun p => B p 0 + c p) (α 0) + c) ∧
      rippleCarryShare A B α 3 = 0 :=
  ⟨rippleCarryShare_zero _ _ _,
   (rippleCarryShare_succ _ _ _ 0).trans (dite_eq_left (by decide)),
   (rippleCarryShare_succ _ _ _ 2).trans (dite_eq_right (by decide))⟩

end ConcreteExamples

end CslibFrontierTests.Crypto.ABY3
