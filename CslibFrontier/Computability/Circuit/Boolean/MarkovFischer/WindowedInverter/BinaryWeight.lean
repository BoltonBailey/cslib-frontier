/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Primitives
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.Nat.RecursionTree
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith

/-!
# Exact `⌈log₂ w⌉`-`NOT` binary weight inverter (Stages 2 & 3)

This module implements the negation-limited binary weight inversion core (`binaryWeightInverter`)
of the windowed truncated Markov–Fischer inverter. Given a unary threshold encoding
`g ℓ = decide (ℓ + 1 ≤ u)` for an offset weight `u < w` together with a constant `true` wire,
`binaryWeightInverter w` computes:

* the zero-weight indicator `a0 = decide (u = 0)`, and
* the descending complement unary vector `zDesc idx = decide (idx < (w - 1) - u)`,

using **exactly** `k = Nat.clog 2 w` negation gates, zero constant gates, at most
`(w - 1) * (k + 3)` binary gates, and depth at most `k * (k + 7) / 2`.

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.binaryWeightInverter`: Stage 2 + 3
  negation-limited binary weight inverter on width `w`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.BinaryWeightInverterSpec`: structured
  specification bundling exact `NOT` cost, binary cost, gate size, depth, and output semantics.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.binaryWeightInverter_spec`: proves
  `BinaryWeightInverterSpec w (binaryWeightInverter w)` for every `1 ≤ w`.

## Implementation notes

Stage 2 extracts the binary representation of `u < w` from MSB `k - 1` down to LSB `0` using one
`NOT` gate per round (`stage2Round`). Round `j` maintains the bitwise-submask table
`a[m] = decide (IsSubmask (u / 2 ^ (j + 1)) m)` (`aLen w (j + 1)` wires), computes bit `j` of `u`
monotonely via `stage2Bit` (`OR` over `tLen w j` terms), negates that single bit, and refines the
submask table to level `j`. Stage 3 then converts the final submask table `IsSubmask u m` into the
descending unary complement array `zDesc` via a single `0`-`NOT` Kogge–Stone prefix-OR
(`prefixOrKS`).
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter

open Cslib.BitString Finset

/-! ### Bitwise submask arithmetic -/

private def IsSubmask (a b : ℕ) : Prop := a &&& b = a

private instance (a b : ℕ) : Decidable (IsSubmask a b) :=
  inferInstanceAs (Decidable (a &&& b = a))

section Submask

variable {a b : ℕ}

private theorem isSubmask_iff :
    IsSubmask a b ↔ ∀ i : ℕ, a.testBit i = true → b.testBit i = true := by
  unfold IsSubmask
  constructor
  · intro h i hi
    have := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases ha : a.testBit i with
    | false => rfl
    | true => simp [h i ha]

private theorem isSubmask_refl (x : ℕ) : IsSubmask x x :=
  Nat.and_self x

private theorem isSubmask_le (h : IsSubmask a b) : a ≤ b :=
  h ▸ Nat.and_le_right

private theorem isSubmask_zero_iff (x : ℕ) : IsSubmask x 0 ↔ x = 0 := by
  simp [IsSubmask, eq_comm]

private theorem odd_div_two (m : ℕ) : (2 * m + 1) / 2 = m := by omega

private theorem isSubmask_step_even (u j m : ℕ) :
    IsSubmask (u / 2 ^ j) (2 * m) ↔ IsSubmask (u / 2 ^ (j + 1)) m ∧ u.testBit j = false := by
  rw [isSubmask_iff, isSubmask_iff]
  have hd : (u / 2 ^ j) / 2 = u / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h (i + 1) (by
        rw [Nat.testBit_succ, hd]
        exact hi)
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)] at this
      exact this
    · cases hj : u.testBit j with
      | false => rfl
      | true =>
        have h0 : (u / 2 ^ j).testBit 0 = true := by
          rw [Nat.testBit_div_two_pow, Nat.zero_add]
          exact hj
        have := h 0 h0
        simp [Nat.testBit_zero] at this
  · rintro ⟨hsub, hj⟩ i hi
    cases i with
    | zero =>
      rw [Nat.testBit_div_two_pow, Nat.zero_add] at hi
      rw [hj] at hi
      cases hi
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
      exact hsub i (by rwa [Nat.testBit_succ, hd] at hi)

private theorem isSubmask_step_odd (u j m : ℕ) :
    IsSubmask (u / 2 ^ j) (2 * m + 1) ↔ IsSubmask (u / 2 ^ (j + 1)) m := by
  rw [isSubmask_iff, isSubmask_iff]
  have hd : (u / 2 ^ j) / 2 = u / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  constructor
  · intro h i hi
    have := h (i + 1) (by
      rw [Nat.testBit_succ, hd]
      exact hi)
    rwa [Nat.testBit_succ, odd_div_two] at this
  · intro h i hi
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, odd_div_two]
      exact h i (by rwa [Nat.testBit_succ, hd] at hi)

end Submask

/-! ### Submask table widths and bit-extraction rounds -/

private def aLen (w r : ℕ) : ℕ := (w - 1) / 2 ^ r + 1

private def tLen (w j : ℕ) : ℕ := ((w - 1) + 2 ^ j) / 2 ^ (j + 1)

private theorem tLen_pos {w j : ℕ} (hj : j < Nat.clog 2 w) : 1 ≤ tLen w j := by
  have hlt : 2 ^ j < w := Nat.pow_lt_of_lt_clog hj
  unfold tLen
  rw [pow_succ, Nat.mul_two]
  exact Nat.div_pos (by omega) (by positivity)

private theorem lt_tLen_iff {w j m : ℕ} :
    m < tLen w j ↔ m * 2 ^ (j + 1) + 2 ^ j ≤ w - 1 := by
  unfold tLen
  have hp : 0 < 2 ^ (j + 1) := by positivity
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp]
  have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
  constructor <;> intro h <;> nlinarith

private theorem tLen_le_aLen (w j : ℕ) : tLen w j ≤ aLen w (j + 1) := by
  unfold tLen aLen
  have h : (w - 1) + 2 ^ j < (w - 1) + 2 ^ (j + 1) := by
    have : 0 < 2 ^ j := by positivity
    rw [pow_succ, Nat.mul_two]
    omega
  calc ((w - 1) + 2 ^ j) / 2 ^ (j + 1)
      ≤ ((w - 1) + 2 ^ (j + 1)) / 2 ^ (j + 1) := Nat.div_le_div_right h.le
    _ = (w - 1) / 2 ^ (j + 1) + 1 := Nat.add_div_right _ (by positivity)

private theorem sum_tLen (k m : ℕ) (hm : m < 2 ^ k) :
    ∑ j ∈ Finset.range k, (m + 2 ^ j) / 2 ^ (j + 1) = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    simp only [hm, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range k, (m + 2 ^ (j + 1)) / 2 ^ (j + 1 + 1) =
        ∑ j ∈ Finset.range k, (m / 2 + 2 ^ j) / 2 ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ (2 : ℕ) (j + 1), ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        Nat.mul_comm (2 ^ (j + 1)) 2, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm (2 ^ j) 2]
      omega
    have hhalf : m / 2 < 2 ^ k := by
      rw [pow_succ] at hm
      omega
    rw [hshift, ih (m / 2) hhalf, pow_zero, pow_one]
    omega

private def stage2Bit (w j : ℕ) (hj : j < Nat.clog 2 w) :
    Circuit signature ((w - 1) + aLen w (j + 1)) 1 :=
  let t := tLen w j
  have ht : 1 ≤ t := tLen_pos hj
  have hta : t ≤ aLen w (j + 1) := tLen_le_aLen w j
  let terms : Circuit signature ((w - 1) + aLen w (j + 1)) t :=
    Circuit.pi fun m : Fin t =>
      andGate.comp (Circuit.wiring signature
        ![⟨(w - 1) + m.val, by omega⟩,
          ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by
            have h1 := lt_tLen_iff.1 m.isLt
            have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
            omega⟩])
  ((orTree (t - 1)).comp (Circuit.wiring signature (Fin.cast (by omega)))).comp terms

private theorem clog_tLen_le {w j : ℕ} (hj : j < Nat.clog 2 w) :
    Nat.clog 2 (tLen w j) ≤ Nat.clog 2 w - j - 1 := by
  refine (Nat.clog_le_iff_le_pow (by decide)).2 ?_
  unfold tLen
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  have : w ≤ 2 ^ (j + 1) * 2 ^ (Nat.clog 2 w - j - 1) := by nat_log
  have : 2 ^ j < 2 ^ (j + 1) := by nat_log
  omega

private structure Stage2BitSpec (w j : ℕ)
    (c : Circuit signature ((w - 1) + aLen w (j + 1)) 1) : Prop where
  notCost_eq : c.program.cost notCost = 0
  binaryCost_eq : c.program.cost binaryCost = 2 * tLen w j - 1
  size_eq : c.size = 2 * tLen w j - 1
  depth_le : c.depth ≤ Nat.clog 2 w - j
  eval_eq : ∀ (g : BitString (w - 1)) (a : BitString (aLen w (j + 1))) (u : ℕ),
    u < w →
    (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
    (∀ m : Fin (aLen w (j + 1)), a m = decide (IsSubmask (u / 2 ^ (j + 1)) m.val)) →
    c.eval interpretation (Fin.append g a) 0 = u.testBit j

private theorem stage2Bit_spec {w j : ℕ} (hj : j < Nat.clog 2 w) :
    Stage2BitSpec w j (stage2Bit w j hj) := by
  have ht : 1 ≤ tLen w j := tLen_pos hj
  have hO := orTree_spec (tLen w j - 1)
  have hsO := hO.size_eq
  have hbO := hO.binaryCost_eq
  have hnO := hO.notCost_eq
  have hdO := hO.depth_le
  have hcost (f : Op → ℕ) : (stage2Bit w j hj).program.cost f =
      tLen w j * f .and + (orTree (tLen w j - 1)).program.cost f := by
    simp [stage2Bit, circuit_simps]
  refine
    { notCost_eq := by rw [hcost, notCost_and, Nat.mul_zero, Nat.zero_add, hnO]
      binaryCost_eq := by
        rw [hcost, binaryCost_and, Nat.mul_one, hbO]
        omega
      size_eq := by
        simp [stage2Bit, circuit_simps, hsO]
        omega
      depth_le := by
        have htc := clog_tLen_le hj
        have hdO' : (orTree (tLen w j - 1)).depth ≤ Nat.clog 2 (tLen w j) := by
          simpa only [Nat.sub_add_cancel ht] using hdO
        circuit_bound [stage2Bit, depth_andGate]
      eval_eq := ?_ }
  -- Prove that the OR of all `tLen w j` AND-terms equals `u.testBit j`
  intro g a u hu hg ha
  simp only [stage2Bit, Circuit.eval_comp, Circuit.eval_wiring, hO.eval_eq]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
  have hta := tLen_le_aLen w j
  have hterm (m : Fin (tLen w j)) :
      (andGate.comp (Circuit.wiring signature
        ![(⟨w - 1 + m.val, by omega⟩ : Fin ((w - 1) + aLen w (j + 1))),
          ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by
            have := lt_tLen_iff.1 m.isLt
            omega⟩])).eval interpretation (Fin.append g a) 0 = true ↔
        IsSubmask (u / 2 ^ (j + 1)) m.val ∧ m.val * 2 ^ (j + 1) + 2 ^ j ≤ u := by
    have hm_lt : m.val * 2 ^ (j + 1) + 2 ^ j - 1 < w - 1 := by
      have := lt_tLen_iff.1 m.isLt
      omega
    simp only [circuit_simps, eval_andGate, Matrix.cons_val_fin_one, Bool.and_eq_true]
    change Fin.append g a (Fin.natAdd (w - 1) ⟨m.val, by omega⟩) = true ∧
      Fin.append g a (Fin.castAdd (aLen w (j + 1)) ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, hm_lt⟩) =
        true ↔ _
    rw [Fin.append_right, Fin.append_left, ha, hg, decide_eq_true_eq, decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    dsimp only
    omega
  constructor
  · rintro ⟨idx, hidx⟩
    set m : Fin (tLen w j) := Fin.cast (by omega) idx
    simp only [Function.comp_apply, Circuit.eval_pi] at hidx
    obtain ⟨hsub, hge_m⟩ := (hterm m).1 hidx
    have hmul := Nat.mul_le_mul_right (2 ^ (j + 1)) (isSubmask_le hsub)
    have hrem : u = (u / 2 ^ (j + 1)) * 2 ^ (j + 1) + u % 2 ^ (j + 1) :=
      (Nat.div_add_mod' u (2 ^ (j + 1))).symm
    have hlt : u % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt u (by positivity)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
    have hstep : u / 2 ^ j = 2 * (u / 2 ^ (j + 1)) + 1 := by
      have hp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
      exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    omega
  · intro hbit
    set mv := u / 2 ^ (j + 1)
    have hmod : (u / 2 ^ j) % 2 = 1 := by
      simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
        bne_iff_ne, ne_eq, Nat.mod_two_ne_zero] using hbit
    have hge : mv * 2 ^ (j + 1) + 2 ^ j ≤ u := by
      have hd : u / 2 ^ j = 2 * mv + 1 := by
        have : (u / 2 ^ j) / 2 = mv := by
          dsimp [mv]
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        omega
      have hdm := Nat.div_mul_le_self u (2 ^ j)
      rw [hd] at hdm
      rw [pow_succ]
      nlinarith
    have hmlt : mv < tLen w j := lt_tLen_iff.2 (by omega)
    refine ⟨⟨mv, by omega⟩, ?_⟩
    simp only [Function.comp_apply, Circuit.eval_pi]
    exact (hterm ⟨mv, hmlt⟩).2 ⟨isSubmask_refl _, hge⟩

private theorem div_two_lt_aLen {w j : ℕ} (i : Fin (aLen w j)) :
    i.val / 2 < aLen w (j + 1) := by
  have hlt := i.isLt
  have hdiv : (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  dsimp [aLen] at hlt ⊢
  omega

private def stage2Round (w j : ℕ) (hj : j < Nat.clog 2 w) :
    Circuit signature ((w - 1) + aLen w (j + 1)) (aLen w j) :=
  let vj : Circuit signature ((w - 1) + aLen w (j + 1)) 1 := notGate.comp (stage2Bit w j hj)
  let withV : Circuit signature ((w - 1) + aLen w (j + 1)) (aLen w (j + 1) + 1) :=
    (Circuit.wiring signature fun i : Fin (aLen w (j + 1)) =>
      ⟨(w - 1) + i.val, by omega⟩).append vj
  let update : Circuit signature (aLen w (j + 1) + 1) (aLen w j) :=
    Circuit.pi fun i : Fin (aLen w j) =>
      have hi := div_two_lt_aLen i
      if i.val % 2 = 0 then
        andGate.comp (Circuit.wiring signature ![⟨i.val / 2, by omega⟩, ⟨aLen w (j + 1), by omega⟩])
      else
        Circuit.wiring signature fun _ => ⟨i.val / 2, by omega⟩
  update.comp withV

private theorem card_even_lt (m : ℕ) :
    #{i : Fin m | i.val % 2 = 0} = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← Finset.card_filter, ih]
    by_cases h : m % 2 = 0 <;> simp [h] <;> omega

private structure Stage2RoundSpec (w j : ℕ)
    (c : Circuit signature ((w - 1) + aLen w (j + 1)) (aLen w j)) : Prop where
  notCost_eq : c.program.cost notCost = 1
  binaryCost_eq : c.program.cost binaryCost = 2 * tLen w j + (w - 1) / 2 ^ (j + 1)
  size_eq : c.size = 2 * tLen w j + (w - 1) / 2 ^ (j + 1) + 1
  depth_le : c.depth ≤ Nat.clog 2 w - j + 2
  eval_eq : ∀ (g : BitString (w - 1)) (a : BitString (aLen w (j + 1))) (u : ℕ),
    u < w →
    (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
    (∀ m : Fin (aLen w (j + 1)), a m = decide (IsSubmask (u / 2 ^ (j + 1)) m.val)) →
    ∀ i : Fin (aLen w j),
      c.eval interpretation (Fin.append g a) i = decide (IsSubmask (u / 2 ^ j) i.val)

private theorem stage2Round_spec {w j : ℕ} (hj : j < Nat.clog 2 w) :
    Stage2RoundSpec w j (stage2Round w j hj) := by
  have ht : 1 ≤ tLen w j := tLen_pos hj
  obtain ⟨hnB, hbB, hsB, hdB, heB⟩ := stage2Bit_spec hj
  have hdiv_step : (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hupd_count : (aLen w j + 1) / 2 = aLen w (j + 1) := by
    dsimp [aLen]
    omega
  -- Express any additive gate cost of `stage2Round` via the `AND` count on even indices
  have hcost (f : Op → ℕ) : (stage2Round w j hj).program.cost f =
      (stage2Bit w j hj).program.cost f + f .not + aLen w (j + 1) * f .and := by
    simp only [stage2Round, circuit_simps, cost_notGate, Nat.zero_add]
    congr 1
    trans ∑ i : Fin (aLen w j), if i.val % 2 = 0 then f .and else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [apply_ite (fun c : Circuit signature (aLen w (j + 1) + 1) 1 => c.program.cost f)]
      split_ifs <;> simp [circuit_simps]
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_even_lt, hupd_count]
  refine
    { notCost_eq := by
        rw [hcost, hnB, notCost_not, notCost_and]
        omega
      binaryCost_eq := by
        rw [hcost, hbB, binaryCost_not, binaryCost_and]
        dsimp only [aLen]
        omega
      size_eq := by
        have hsz : (stage2Round w j hj).size = (stage2Round w j hj).program.cost (fun _ => 1) := by
          simp
        have hszB : (stage2Bit w j hj).size = (stage2Bit w j hj).program.cost (fun _ => 1) := by
          simp
        rw [hsz, hcost, ← hszB, hsB]
        dsimp only [aLen]
        omega
      depth_le := by circuit_bound [stage2Round, depth_andGate, depth_notGate]
      eval_eq := ?_ }
  -- Refine the submask table on even vs odd target indices `i`
  intro g a u hu hg ha i
  simp only [stage2Round, Circuit.eval_comp, Circuit.eval_pi]
  have hi := div_two_lt_aLen i
  have hleft : (⟨i.val / 2, by omega⟩ : Fin (aLen w (j + 1) + 1)) =
      Fin.castAdd 1 ⟨i.val / 2, hi⟩ := Fin.ext rfl
  have hga : (⟨w - 1 + i.val / 2, by omega⟩ : Fin ((w - 1) + aLen w (j + 1))) =
      Fin.natAdd (w - 1) ⟨i.val / 2, hi⟩ := Fin.ext rfl
  split_ifs with hpar
  · have hright : (⟨aLen w (j + 1), by omega⟩ : Fin (aLen w (j + 1) + 1)) =
        Fin.natAdd (aLen w (j + 1)) 0 := Fin.ext rfl
    rw [Circuit.eval_comp, eval_andGate, Circuit.eval_wiring, Function.comp_apply,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Circuit.eval_append, hleft, Fin.append_left, hright, Fin.append_right,
      Circuit.eval_comp, eval_notGate, Circuit.eval_wiring, Function.comp_apply, hga,
      Fin.append_right, ha, heB g a u hu hg ha]
    have hi_eq : i.val = 2 * (i.val / 2) := by omega
    have hsub : IsSubmask (u / 2 ^ j) i.val ↔
        IsSubmask (u / 2 ^ (j + 1)) (i.val / 2) ∧ u.testBit j = false := by
      conv_lhs => rw [hi_eq]
      exact isSubmask_step_even u j (i.val / 2)
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact hsub.symm
  · rw [Circuit.eval_wiring, Function.comp_apply, Circuit.eval_append, hleft, Fin.append_left,
      Circuit.eval_wiring, Function.comp_apply, hga, Fin.append_right, ha]
    have hi_eq : i.val = 2 * (i.val / 2) + 1 := by omega
    have hsub : IsSubmask (u / 2 ^ j) i.val ↔ IsSubmask (u / 2 ^ (j + 1)) (i.val / 2) := by
      conv_lhs => rw [hi_eq]
      exact isSubmask_step_odd u j (i.val / 2)
    exact (decide_eq_decide.2 hsub).symm

private def stage2Loop (w : ℕ) : (r : ℕ) → r ≤ Nat.clog 2 w →
    Circuit signature ((w - 1) + aLen w r) (aLen w 0)
  | 0, _ => Circuit.wiring signature fun i => Fin.natAdd (w - 1) i
  | j + 1, hj =>
      let keepG : Circuit signature ((w - 1) + aLen w (j + 1)) (w - 1) :=
        Circuit.wiring signature (Fin.castAdd (aLen w (j + 1)))
      (stage2Loop w j (by omega)).comp (keepG.append (stage2Round w j (by omega)))

private structure Stage2LoopSpec (w r : ℕ)
    (c : Circuit signature ((w - 1) + aLen w r) (aLen w 0)) : Prop where
  notCost_eq : c.program.cost notCost = r
  binaryCost_eq : c.program.cost binaryCost =
    ∑ j ∈ Finset.range r, (2 * tLen w j + (w - 1) / 2 ^ (j + 1))
  size_eq : c.size = (∑ j ∈ Finset.range r, (2 * tLen w j + (w - 1) / 2 ^ (j + 1))) + r
  depth_le : c.depth ≤ ∑ j ∈ Finset.range r, (Nat.clog 2 w - j + 2)
  eval_eq : ∀ (g : BitString (w - 1)) (a : BitString (aLen w r)) (u : ℕ),
    u < w →
    (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
    (∀ m : Fin (aLen w r), a m = decide (IsSubmask (u / 2 ^ r) m.val)) →
    ∀ i : Fin (aLen w 0),
      c.eval interpretation (Fin.append g a) i = decide (IsSubmask u i.val)

private theorem stage2Loop_spec (w r : ℕ) (hr : r ≤ Nat.clog 2 w) :
    Stage2LoopSpec w r (stage2Loop w r hr) := by
  induction r with
  | zero =>
    refine
      { notCost_eq := by simp only [stage2Loop, circuit_simps]
        binaryCost_eq := by
          simp only [stage2Loop, circuit_simps, Finset.range_zero, Finset.sum_empty]
        size_eq := by simp [stage2Loop]
        depth_le := by simp [stage2Loop]
        eval_eq := fun g a u _ _ ha i => ?_ }
    simp only [stage2Loop, circuit_simps, ha, pow_zero, Nat.div_one]
  | succ j ih =>
    obtain ⟨hn, hb, hs, hd, he⟩ := ih (by omega)
    obtain ⟨hnR, hbR, hsR, hdR, heR⟩ := stage2Round_spec (w := w) (j := j) (by omega)
    refine
      { notCost_eq := by
          simp only [stage2Loop, circuit_simps, hn, hnR, Nat.zero_add]
          omega
        binaryCost_eq := by
          simp only [stage2Loop, circuit_simps, hb, hbR, Finset.sum_range_succ, Nat.zero_add]
          omega
        size_eq := by
          simp only [stage2Loop, circuit_simps, hs, hsR, Finset.sum_range_succ, Nat.zero_add]
          omega
        depth_le := by
          rw [Finset.sum_range_succ]
          circuit_bound [stage2Loop]
        eval_eq := ?_ }
    intro g a u hu hg ha i
    simp only [stage2Loop, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    rw [Fin.append_comp_castAdd g a]
    exact he g _ u hu hg (heR g a u hu hg ha) i

private theorem sum_stage2_depth_le (k : ℕ) :
    (∑ j ∈ Finset.range k, (k - j + 2)) + k ≤ k * (k + 7) / 2 := by
  have h : 2 * ((∑ j ∈ Finset.range k, (k - j + 2)) + k) = k * (k + 7) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hs : ∑ j ∈ Finset.range k, (k + 1 - (j + 1) + 2) =
          ∑ j ∈ Finset.range k, (k - j + 2) :=
        Finset.sum_congr rfl fun j _ => by omega
      rw [hs, Nat.sub_zero]
      linarith
  omega

/-! ### Combined Stage 2 + 3 binary weight inverter -/

/-- Stage 2 + 3 binary weight inverter (`1 ≤ w`): takes `(one, g_0, …, g_{w-2})` and outputs
`(a0, zDesc)` where `a0 = [u = 0]` and `zDesc[idx] = [idx < (w - 1) - u]`, using exactly
`Nat.clog 2 w` `NOT` gates and zero constants. -/
def binaryWeightInverter (w : ℕ) :
    Circuit signature (1 + (w - 1)) (1 + (w - 1)) :=
  let k := Nat.clog 2 w
  let init : Circuit signature (1 + (w - 1)) ((w - 1) + aLen w k) :=
    Circuit.wiring signature (Fin.addCases
      (fun i => Fin.natAdd 1 i)
      (fun _ => 0))
  let s2 : Circuit signature (1 + (w - 1)) (aLen w 0) :=
    (stage2Loop w k le_rfl).comp init
  let pref : Circuit signature (aLen w 0) (w - 1) :=
    (prefixOrKS (w - 1)).comp (Circuit.wiring signature fun i : Fin (w - 1) =>
      ⟨i.val, by
        dsimp [aLen]
        omega⟩)
  let out : Circuit signature (aLen w 0) (1 + (w - 1)) :=
    (Circuit.wiring signature fun _ : Fin 1 =>
      (⟨0, by
        dsimp [aLen]
        omega⟩ : Fin (aLen w 0))).append
      ((Circuit.wiring signature fun i : Fin (w - 1) =>
        ⟨w - 1 - 1 - i.val, by omega⟩).comp pref)
  out.comp s2

/-- Specification of the Stage 2 + 3 binary weight inverter `binaryWeightInverter w`. -/
structure BinaryWeightInverterSpec (w : ℕ)
    (c : Circuit signature (1 + (w - 1)) (1 + (w - 1))) : Prop where
  /-- Exact negation count `⌈log₂ w⌉`. -/
  notCost_eq : c.program.cost notCost = Nat.clog 2 w
  /-- Binary-gate upper bound `(w - 1) * (⌈log₂ w⌉ + 3)`. -/
  binaryCost_le : c.program.cost binaryCost ≤ (w - 1) * (Nat.clog 2 w + 3)
  /-- Zero constants: total gate count equals binary gates plus `⌈log₂ w⌉` `NOT` gates. -/
  size_eq : c.size = c.program.cost binaryCost + Nat.clog 2 w
  /-- Quadratic-in-`⌈log₂ w⌉` depth bound `⌈log₂ w⌉ * (⌈log₂ w⌉ + 7) / 2`. -/
  depth_le : c.depth ≤ Nat.clog 2 w * (Nat.clog 2 w + 7) / 2
  /-- Output wire `0` indicates `u = 0`. -/
  eval_zero : ∀ (g : BitString (w - 1)) (u : ℕ), u < w →
    (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
    c.eval interpretation (Fin.append (fun _ => true) g) (Fin.castAdd (w - 1) 0) = decide (u = 0)
  /-- Output wires `1, …, w - 1` hold the descending complement unary code of `u`. -/
  eval_comp : ∀ (g : BitString (w - 1)) (u : ℕ), u < w →
    (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
    ∀ idx : Fin (w - 1),
      c.eval interpretation (Fin.append (fun _ => true) g) (Fin.natAdd 1 idx) =
        decide (idx.val < (w - 1) - u)

/-- Full specification of `binaryWeightInverter w` for every `1 ≤ w`. -/
theorem binaryWeightInverter_spec (w : ℕ) (hw : 1 ≤ w) :
    BinaryWeightInverterSpec w (binaryWeightInverter w) := by
  set k := Nat.clog 2 w
  obtain ⟨hn2, hb2, hs2, hd2, he2⟩ := stage2Loop_spec w k le_rfl
  obtain ⟨hks_eq, hbP, hnP, hdP, heP⟩ := prefixOrKS_spec (w - 1)
  have hpow : w ≤ 2 ^ k := Nat.le_pow_clog (by decide) w
  have haLenK : aLen w k = 1 := by
    dsimp [aLen]
    rw [Nat.div_eq_of_lt (by omega)]
  -- Bound Stage 2 binary gates by `3 * (w - 1)`
  have hbin2_le : ∑ j ∈ Finset.range k, (2 * tLen w j + (w - 1) / 2 ^ (j + 1)) ≤ 3 * (w - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [tLen]
    rw [sum_tLen k (w - 1) (by omega)]
    have hdiv : ∑ j ∈ Finset.range k, (w - 1) / 2 ^ (j + 1) ≤ w - 1 := by
      have hshift : ∑ j ∈ Finset.range k, (w - 1) / 2 ^ (j + 1) =
          ∑ j ∈ Finset.range k, ((w - 1) / 2) / 2 ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hshift]
      exact (Cslib.ForMathlib.Nat.sum_div_two_pow_le ((w - 1) / 2) k).trans (by omega)
    omega
  have hclogP : Nat.clog 2 (w - 1) ≤ k := Nat.clog_mono_right 2 (Nat.sub_le w 1)
  have hcost (f : Op → ℕ) : (binaryWeightInverter w).program.cost f =
      (stage2Loop w k le_rfl).program.cost f + (prefixOrKS (w - 1)).program.cost f := by
    simp only [binaryWeightInverter, circuit_simps, Nat.zero_add, Nat.add_zero]
    rfl
  -- Shared input wiring and Stage 2 evaluation identity
  have hinit (g : BitString (w - 1)) : Fin.append (fun _ : Fin 1 => true) g ∘
      Fin.addCases (fun i : Fin (w - 1) => Fin.natAdd 1 i)
        (fun _ : Fin (aLen w k) => (0 : Fin (1 + (w - 1)))) =
      Fin.append g (fun _ => true) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [circuit_simps, Fin.addCases_left]
    | right i =>
      simp only [circuit_simps, Fin.addCases_right]
      exact Fin.append_left (fun _ : Fin 1 => true) g (0 : Fin 1)
  have hs2 (g : BitString (w - 1)) (u : ℕ) (hu : u < w)
      (hg : ∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) (i : Fin (aLen w 0)) :
      (stage2Loop w k le_rfl).eval interpretation
        (Fin.append (fun _ : Fin 1 => true) g ∘
          Fin.addCases (fun i : Fin (w - 1) => Fin.natAdd 1 i)
            (fun _ : Fin (aLen w k) => (0 : Fin (1 + (w - 1))))) i =
        decide (IsSubmask u i.val) := by
    rw [hinit g]
    refine he2 g (fun _ => true) u hu hg (fun m => ?_) i
    have hm0 : m.val = 0 := by omega
    have hu0 : u / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hm0, hu0, isSubmask_zero_iff]
  refine
    { notCost_eq := by rw [hcost, hn2, hnP, Nat.add_zero]
      binaryCost_le := by
        rw [hcost, hb2]
        have hP' : (prefixOrKS (w - 1)).program.cost binaryCost ≤ (w - 1) * k :=
          hbP.trans (Nat.mul_le_mul_left _ hclogP)
        nlinarith
      size_eq := by
        have hszL := hcost (fun _ => 1)
        simp only [Program.cost_const, one_mul] at hszL
        rw [hcost, hb2]
        omega
      depth_le := by
        have := sum_stage2_depth_le k
        circuit_bound [binaryWeightInverter]
      eval_zero := fun g u hu hg => by
        simp only [binaryWeightInverter, circuit_simps]
        rw [hs2 g u hu hg]
        simp only [isSubmask_zero_iff]
      eval_comp := fun g u hu hg idx => by
        simp only [binaryWeightInverter, circuit_simps, heP]
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        refine ⟨fun ⟨j, hj, hsub⟩ => ?_, fun hlt => ⟨⟨u, by omega⟩, by dsimp only; omega, ?_⟩⟩
        · rw [hs2 g u hu hg, decide_eq_true_eq] at hsub
          dsimp only at hj hsub
          have := isSubmask_le hsub
          have := idx.isLt
          omega
        · rw [hs2 g u hu hg, decide_eq_true_eq]
          exact isSubmask_refl _ }

end Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter
