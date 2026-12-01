/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.KP800Layout

/-!
# Concrete tests for KP800 state layout, domain separation, and ideal-permutation bounds

Exercises `Cslib.Crypto.AnonymousToken` KP800 definitions through an ordinary module import:
layout separation between `comSlotState` and `comBudgetState`, domain separation against
`tagState`, concrete `1`-query static hiding bounds, and concrete `1`-forward + `1`-inverse
fixed-target preimage bounds for both in-slot (`kp800ComDefault`, `kp800ComUpgrade20`) and
re-layout (`kp800ComRelayout26`, `kp800ComRelayout32`) parameterizations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenKP800Layout

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.OracleComp Cslib.Probability RandomPermutation
open scoped ENNReal NNReal

private def byteOne (n : ℕ) : FixedBytes n := fun _ => 1

private def testInput : ComInput 16 8 24 where
  ctx := byteOne 16
  t := byteOne 8
  nf := byteOne 24

private lemma kp800Default_r_le : kp800ComDefault.rLen ≤ 25 := by decide
private lemma kp800Default_var_le : kp800ComDefault.variableBytes ≤ 68 := by decide
private lemma kp800Upgrade20_r_le : kp800ComUpgrade20.rLen ≤ 25 := by decide
private lemma kp800Upgrade20_var_le : kp800ComUpgrade20.variableBytes ≤ 68 := by decide

-- Concrete bit-budget checks for draft default and upgraded 20-byte configurations.
example :
    kp800ComDefault.hidingBits = 128 ∧ kp800ComDefault.fixedBits = 288 ∧
      8 * kp800ComDefault.padLen = 232 := by
  decide

example :
    kp800ComUpgrade20.hidingBits = 160 ∧ kp800ComUpgrade20.fixedBits = 256 ∧
      8 * kp800ComUpgrade20.padLen = 200 := by
  decide

-- Draft fixed-slot encoding differs from contiguous-packed encoding whenever rLen < 25 and ctx ≠ 0.
example :
    comSlotState kp800ComDefault kp800Default_r_le kp800Default_var_le
      (byteOne 16) testInput.ctx testInput.t testInput.nf ≠
      comBudgetState kp800ComDefault (byteOne 16) testInput.ctx testInput.t testInput.nf :=
  comSlotState_ne_comBudgetState kp800ComDefault kp800Default_r_le kp800Default_var_le
    (by decide) (by decide) (byteOne 16) testInput.ctx testInput.t testInput.nf (by decide)

-- Both commitment encodings are disjoint from KP800 tag blocks at byte index 5 ('c' ≠ 't').
example (com : FixedBytes 32) :
    comSlotState kp800ComDefault kp800Default_r_le kp800Default_var_le
      (byteOne 16) testInput.ctx testInput.t testInput.nf ≠
      tagState 0 (by decide : 8 ≤ 36) com testInput.t :=
  comSlotState_ne_tagState kp800ComDefault kp800Default_r_le kp800Default_var_le
    (byteOne 16) testInput.ctx testInput.t testInput.nf 0 (by decide) com testInput.t

example (com : FixedBytes 32) :
    comBudgetState kp800ComRelayout26 (byteOne 26) testInput.ctx testInput.t testInput.nf ≠
      tagState 0 (by decide : 8 ≤ 36) com testInput.t :=
  comBudgetState_ne_tagState kp800ComRelayout26 (byteOne 26) testInput.ctx testInput.t testInput.nf
    0 (by decide) com testInput.t

-- Concrete 1-query distinguisher probing forward queries on fixed-length openings.
private noncomputable def kp800ProbeDistinguisher {rLen : ℕ}
    (enc : FixedBytes rLen → FixedBytes 100) :
    FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool := fun c => do
  let r ← ProbOracleComp.sample (ProbComp.uniform (FixedBytes rLen))
  let out ← ProbOracleComp.query (PermQuery.forward (enc r))
  return decide ((kp800StateSplitEquiv out).1 = c)

private lemma kp800ProbeDistinguisher_isQueryBounded {rLen : ℕ}
    (enc : FixedBytes rLen → FixedBytes 100) (c : FixedBytes 32) :
    ProbOracleComp.IsQueryBounded (kp800ProbeDistinguisher enc c) 1 := by
  unfold kp800ProbeDistinguisher
  change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (0 + (1 + 0))
  refine (ProbOracleComp.isCostBounded_sample (cost := fun _ => 1) _).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
  exact IsCostBounded.pure _ 0

-- Deliberately loose 2^(-6) upper bound for applicability testing; for rLen = 16 or rLen = 26,
-- `kp800Com*_idealPerm_hiding_le` yields bounds below `2^(-127)` and `2^(-207)` respectively.
private lemma hiding_pow_bound (k : ℕ) (hk : 1 ≤ k) :
    2 * ((1 : ℕ) : ℝ≥0) * (((2 ^ (8 * k) : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) ≤
      ((2 ^ 6 : ℕ) : ℝ≥0)⁻¹ := by
  have h8 : 8 ≤ 8 * k := by omega
  have hk1 : ((2 ^ 8 : ℕ) : ℝ≥0) ≤ ((2 ^ (8 * k) : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) h8)
  have hk2 : ((2 ^ 8 : ℕ) : ℝ≥0) ≤ ((2 ^ 544 : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide : 8 ≤ 544))
  have hinv1 : ((2 ^ (8 * k) : ℕ) : ℝ≥0)⁻¹ ≤ ((2 ^ 8 : ℕ) : ℝ≥0)⁻¹ :=
    inv_anti₀ (by norm_num) hk1
  have hinv2 : ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹ ≤ ((2 ^ 8 : ℕ) : ℝ≥0)⁻¹ :=
    inv_anti₀ (by norm_num) hk2
  calc 2 * ((1 : ℕ) : ℝ≥0) * (((2 ^ (8 * k) : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹)
      ≤ 2 * ((1 : ℕ) : ℝ≥0) * (((2 ^ 8 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 8 : ℕ) : ℝ≥0)⁻¹) := by gcongr
    _ = ((2 ^ 6 : ℕ) : ℝ≥0)⁻¹ := by norm_num

-- 1-query static hiding bound for kp800ComDefault (draft fixed-slot encoding).
example (m₀ m₁ : ComInput 16 8 24) :
    Game.advantage
      (permComHidingWorld (kp800ComSlotPermSpec kp800ComDefault kp800Default_r_le
        kp800Default_var_le) m₀
        (kp800ProbeDistinguisher (comSlotState kp800ComDefault kp800Default_r_le
          kp800Default_var_le · testInput.ctx testInput.t testInput.nf)))
      (permComHidingWorld (kp800ComSlotPermSpec kp800ComDefault kp800Default_r_le
        kp800Default_var_le) m₁
        (kp800ProbeDistinguisher (comSlotState kp800ComDefault kp800Default_r_le
          kp800Default_var_le · testInput.ctx testInput.t testInput.nf))) ≤
      ((2 ^ 6 : ℕ) : ℝ≥0)⁻¹ := by
  refine (kp800ComSlot_idealPerm_hiding_le kp800ComDefault kp800Default_r_le kp800Default_var_le
    m₀ m₁ _ (kp800ProbeDistinguisher_isQueryBounded _)).trans ?_
  rw [show kp800ComDefault.rLen = 16 from rfl]
  exact hiding_pow_bound 16 (by decide)

-- 1-query static hiding bound for kp800ComRelayout26 (uses comBudgetState).
example (m₀ m₁ : ComInput 16 8 24) :
    Game.advantage
      (permComHidingWorld (kp800ComBudgetPermSpec kp800ComRelayout26) m₀
        (kp800ProbeDistinguisher
          (comBudgetState kp800ComRelayout26 · testInput.ctx testInput.t testInput.nf)))
      (permComHidingWorld (kp800ComBudgetPermSpec kp800ComRelayout26) m₁
        (kp800ProbeDistinguisher
          (comBudgetState kp800ComRelayout26 · testInput.ctx testInput.t testInput.nf))) ≤
      ((2 ^ 6 : ℕ) : ℝ≥0)⁻¹ := by
  refine (kp800ComBudget_idealPerm_hiding_le kp800ComRelayout26 m₀ m₁
    _ (kp800ProbeDistinguisher_isQueryBounded _)).trans ?_
  rw [show kp800ComRelayout26.rLen = 26 from rfl]
  exact hiding_pow_bound 26 (by decide)

-- Concrete 1-forward + 1-inverse fixed-target preimage finder.
private noncomputable def kp800ProbeInverter (cStar : FixedBytes 32) :
    ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100) := do
  let z ← ProbOracleComp.sample (ProbComp.uniform (FixedBytes 68))
  let x ← ProbOracleComp.query (PermQuery.inverse (kp800StateSplitEquiv.symm (cStar, z)))
  let _y ← ProbOracleComp.query (PermQuery.forward x)
  return x

private lemma kp800ProbeInverter_fwd (cStar : FixedBytes 32) :
    IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100)))
      (kp800ProbeInverter cStar) 1 := by
  unfold kp800ProbeInverter
  change IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) _ (0 + (0 + (1 + 0)))
  refine (ProbOracleComp.isCostBounded_sample
    (cost := permFwdCost (FixedBytes 100)) _).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100)))
    (Sum.inr (PermQuery.inverse _))).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100)))
    (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
  exact IsCostBounded.pure _ 0

private lemma kp800ProbeInverter_inv (cStar : FixedBytes 32) :
    IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100)))
      (kp800ProbeInverter cStar) 1 := by
  unfold kp800ProbeInverter
  change IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) _ (0 + (1 + (0 + 0)))
  refine (ProbOracleComp.isCostBounded_sample
    (cost := permInvCost (FixedBytes 100)) _).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100)))
    (Sum.inr (PermQuery.inverse _))).bind fun _ => ?_
  refine (IsCostBounded.query (cost := Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100)))
    (Sum.inr (PermQuery.forward _))).bind fun _ => ?_
  exact IsCostBounded.pure _ 0

private lemma targetPreimage_pow_bound (a : ℕ) (hlow : 544 ≤ a) (hhi : a + 2 ≤ 799) :
    (((1 + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (1 + 1 + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((2 ^ (799 - (a + 2)) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hnum_nat : (1 + 1) * 2 ^ 544 + 1 * 2 ^ a ≤ 2 ^ (a + 2) := by
    have hpow : 2 ^ 544 ≤ 2 ^ a := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hlow
    have h4 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [Nat.pow_add]; ring
    omega
  have hden_nat : 2 ^ 799 ≤ 2 ^ 800 - (1 + 1 + 1) := by
    have h800 : 2 ^ 800 = 2 * 2 ^ 799 := by
      have h1 : (800 : ℕ) = 1 + 799 := by decide
      rw [h1]
      exact (pow_add (2 : ℕ) 1 799).trans (by simp only [pow_one])
    have h3 : 3 ≤ 2 ^ 799 :=
      (by decide : 3 ≤ 2 ^ 2).trans
        (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide : 2 ≤ 799))
    omega
  have hnum : (((1 + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
      ((1 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)) ≤ ((2 ^ (a + 2) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnum_nat
  have hden : ((2 ^ 800 - (1 + 1 + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ 799 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hden_nat)
  calc (((1 + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (1 + 1 + 1) : ℕ) : ℝ≥0∞)⁻¹
      ≤ ((2 ^ (a + 2) : ℕ) : ℝ≥0∞) * ((2 ^ 799 : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul' hnum hden
    _ = ((2 ^ (799 - (a + 2)) : ℕ) : ℝ≥0∞)⁻¹ := by
        have hpow : (2 ^ 799 : ℕ) = 2 ^ (a + 2) * 2 ^ (799 - (a + 2)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hhi]
        rw [hpow, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
          ← mul_assoc]
        have hne0 : ((2 ^ (a + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hnetop : ((2 ^ (a + 2) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

-- 1-fwd + 1-inv fixed-target preimage bound for kp800ComUpgrade20 (draft fixed-slot layout).
example (cStar : FixedBytes 32) :
    (Game.succProbability (permComTargetPreimageGame kp800StateSplitEquiv
      (validComSlotStates kp800ComUpgrade20 kp800Upgrade20_r_le kp800Upgrade20_var_le) cStar
      (kp800ProbeInverter cStar)) : ℝ≥0∞) ≤
      ((2 ^ 253 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kp800ComSlot_idealPerm_targetPreimage_le kp800ComUpgrade20
    kp800Upgrade20_r_le kp800Upgrade20_var_le cStar (kp800ProbeInverter cStar)
    (kp800ProbeInverter_fwd cStar) (kp800ProbeInverter_inv cStar)
  have hexp : 8 * (kp800ComUpgrade20.rLen + kp800ComUpgrade20.variableBytes) = 544 := by decide
  rw [hexp] at h
  have hb := targetPreimage_pow_bound 544 (by decide) (by decide)
  rw [show 799 - (544 + 2) = 253 by decide] at hb
  exact h.trans hb

-- 1-fwd + 1-inv fixed-target preimage bound for kp800ComRelayout32 (budget-family layout).
example (cStar : FixedBytes 32) :
    (Game.succProbability (permComTargetPreimageGame kp800StateSplitEquiv
      (validComBudgetStates kp800ComRelayout32) cStar
      (kp800ProbeInverter cStar)) : ℝ≥0∞) ≤
      ((2 ^ 157 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kp800ComBudget_idealPerm_targetPreimage_le kp800ComRelayout32 cStar
    (kp800ProbeInverter cStar) (kp800ProbeInverter_fwd cStar) (kp800ProbeInverter_inv cStar)
  have hexp : 8 * (kp800ComRelayout32.rLen + kp800ComRelayout32.variableBytes) = 640 := by decide
  rw [hexp] at h
  have hb := targetPreimage_pow_bound 640 (by decide) (by decide)
  rw [show 799 - (640 + 2) = 157 by decide] at hb
  exact h.trans hb

end CslibFrontierTests.Crypto.AnonymousTokenKP800Layout
