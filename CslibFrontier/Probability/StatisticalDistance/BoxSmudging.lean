/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.BindBad

/-!
# Bounded interval smudging on finite-dimensional integer boxes

This module provides the bounded uniform integer box sampler `sampleBox` on `[-B, B]^ι`, its
power-of-two dyadic counterpart `sampleDyadicBox` on `[-2^b, 2^b - 1]^ι` (exact uniform over
`2 ^ (b + 1)` points per coordinate, directly realizable by fair-coin strict PPT machines), their
support bounds (`mem_support_eval_sampleBox_iff`, `natAbs_le_of_mem_support_sampleBox`,
`natAbs_le_of_mem_support_sampleDyadicBox`), and the statistical distance smudging bounds
`smudging_closeTo` and `dyadicSmudging_closeTo` (extracted from trapdoor LWE `#13172` for shared
use across lattice PKE and threshold FHE).

Sampling `e ← sampleBox ι B` draws each coordinate uniformly in `[-B, B]` (`(x p).val - B` for
uniform `x : ι → ZMod (2 * B + 1)`), so every supported outcome satisfies `|e p| ≤ B`. Shifting `e`
by an integer vector `t` with `∀ p, (t p).natAbs ≤ T` moves the distribution within
total-variation / `CloseTo` distance `|ι| * T / (2 * B + 1)` via wrap-around coupling on
`ZMod (2 * B + 1)` (`smudging_closeTo`). Similarly, `sampleDyadicBox ι b` draws each coordinate
uniformly in `[-2^b, 2^b - 1]` via `ZMod (2 ^ (b + 1))`, with support bound `|e p| ≤ 2 ^ b` and
smudging distance `|ι| * T / 2 ^ (b + 1)` (`dyadicSmudging_closeTo`).

## Main definitions

* `Cslib.Probability.sampleBox`: uniform integer vector with coordinates in `[-B, B]`.
* `Cslib.Probability.sampleDyadicBox`: uniform integer vector with coordinates in
  `[-2 ^ b, 2 ^ b - 1]`.

## Main results

* `Cslib.Probability.eval_sampleBox_apply`, `Cslib.Probability.mem_support_eval_sampleBox_iff`,
  `Cslib.Probability.natAbs_le_of_mem_support_sampleBox`: exact uniform mass
  `((2 * B + 1) ^ |ι|)⁻¹` and coordinate support bound `[-B, B]`.
* `Cslib.Probability.natAbs_le_of_mem_support_sampleDyadicBox`: coordinate support bound
  `|e p| ≤ 2 ^ b` for `sampleDyadicBox ι b`.
* `Cslib.Probability.smudging_closeTo`, `Cslib.Probability.dyadicSmudging_closeTo`: shifting a box
  sample by `t` with `‖t‖∞ ≤ T` moves it by distance at most `|ι| * T / (2 * B + 1)` or
  `|ι| * T / 2 ^ (b + 1)`.
-/

public section

namespace Cslib.Probability

open Cslib MeasureTheory
open scoped NNReal ENNReal

/-- Uniform integer vector with every coordinate in `[-B, B]`. -/
@[expose] noncomputable def sampleBox (ι : Type*) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - B) <$> ProbComp.uniform (ι → ZMod (2 * B + 1))

/-- Uniform integer vector with every coordinate in `[-2 ^ b, 2 ^ b - 1]` (exact power-of-two
cardinality `2 ^ (b + 1)` per coordinate). -/
@[expose] noncomputable def sampleDyadicBox (ι : Type*) [Fintype ι] [DecidableEq ι] (b : ℕ) :
    ProbComp (ι → ℤ) :=
  (fun x p => ((x p).val : ℤ) - (2 ^ b : ℕ)) <$> ProbComp.uniform (ι → ZMod (2 ^ (b + 1)))

/-- Exact pointwise probability mass of `ProbComp.eval (sampleBox ι B)`: uniform over `[-B, B]^ι`
of cardinality `(2 * B + 1) ^ |ι|`. -/
theorem eval_sampleBox_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (e : ι → ℤ) :
    (ProbComp.eval (sampleBox ι B)) e =
      if ∀ p, |e p| ≤ (B : ℤ) then (((2 * B + 1 : ℕ) ^ Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have : NeZero (2 * B + 1) := ⟨by omega⟩
  let c : (ι → ZMod (2 * B + 1)) → ι → ℤ := fun x p => ((x p).val : ℤ) - B
  have hc : Function.Injective c := fun x y h => funext fun p =>
    ZMod.val_injective _ <| by
      have hp := congrFun h p
      dsimp only [c] at hp
      omega
  have hbox : ProbComp.eval (sampleBox ι B) = (PMF.uniformOfFintype _).map c := by
    simp only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl
  rw [hbox]
  split_ifs with he
  · let x₀ : ι → ZMod (2 * B + 1) := fun p => ((e p + B : ℤ) : ZMod (2 * B + 1))
    have hx₀ : c x₀ = e := funext fun p => by
      have := abs_le.mp (he p)
      simp only [c, x₀, ZMod.val_intCast,
        Int.emod_eq_of_lt (by omega : 0 ≤ e p + B) (by omega : e p + B < ((2 * B + 1 : ℕ) : ℤ))]
      ring
    rw [← hx₀, PMF.map_apply_of_injective _ hc, PMF.uniformOfFintype_apply,
      Fintype.card_fun, ZMod.card]
  · exact (_root_.PMF.apply_eq_zero_iff _ _).2 fun h => by
      obtain ⟨x, -, hcx⟩ := (_root_.PMF.mem_support_map_iff _ _ _).1 h
      exact he fun p => abs_le.mpr <| by
        have hlt := ZMod.val_lt (x p)
        have hp := congrFun hcx p
        dsimp only [c] at hp
        omega

/-- Exact support characterization of `sampleBox ι B`: `e ∈ supp ↔ ∀ p, |e p| ≤ B`. -/
theorem mem_support_eval_sampleBox_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} :
    e ∈ (ProbComp.eval (sampleBox ι B)).support ↔ ∀ p, |e p| ≤ (B : ℤ) := by
  rw [_root_.PMF.mem_support_iff, eval_sampleBox_apply]
  split_ifs with he
  · exact iff_of_true (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) he
  · simp [he]

/-- Every coordinate of a box sample lies in `[-B, B]`. -/
theorem natAbs_le_of_mem_support_sampleBox {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleBox ι B)).support) (p : ι) :
    (e p).natAbs ≤ B := by
  have hp := abs_le.mp ((mem_support_eval_sampleBox_iff.mp he) p)
  omega

/-- Every coordinate of a dyadic box sample lies in `[-2 ^ b, 2 ^ b - 1]`, hence has magnitude at
most `2 ^ b`. -/
theorem natAbs_le_of_mem_support_sampleDyadicBox {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {e : ι → ℤ} (he : e ∈ (ProbComp.eval (sampleDyadicBox ι b)).support) (p : ι) :
    (e p).natAbs ≤ 2 ^ b := by
  simp only [sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform,
    _root_.PMF.mem_support_map_iff] at he
  obtain ⟨x, -, rfl⟩ := he
  have hlt : (x p).val < 2 ^ (b + 1) := ZMod.val_lt (x p)
  have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
  dsimp only
  omega

private theorem card_shift_out_le (N : ℕ) [NeZero N] (t : ℤ) :
    (Finset.univ.filter fun a : ZMod N => ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < N)).card
      ≤ t.natAbs := by
  let lo : ℤ := if 0 ≤ t then (N : ℤ) - t else 0
  let hi : ℤ := if 0 ≤ t then N else -t
  calc _ ≤ (Finset.Ico lo hi).card :=
        Finset.card_le_card_of_injOn (fun a : ZMod N => (a.val : ℤ))
          (fun a ha => by
            have := ZMod.val_lt a
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
              Finset.coe_Ico, Set.mem_Ico] at ha ⊢
            dsimp only [lo, hi]
            split_ifs <;> omega)
          fun a _ b _ h => ZMod.val_injective N (Int.natCast_inj.mp h)
    _ = t.natAbs := by simp only [Int.card_Ico, lo, hi]; split_ifs <;> omega

private theorem val_add_intCast {N : ℕ} [NeZero N] (a : ZMod N) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < N) :
    ((a + t).val : ℤ) = a.val + t := by
  rw [show a + (t : ZMod N) = (((a.val : ℤ) + t : ℤ) : ZMod N) by push_cast; simp,
    ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

private theorem smudging_shift_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (offset : ℤ) (t : ι → ℤ) {T : ℕ} (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo
      (((PMF.uniformOfFintype (ι → ZMod N)).map fun x p => ((x p).val : ℤ) - offset).map (· + t))
      ((PMF.uniformOfFintype (ι → ZMod N)).map fun x p => ((x p).val : ℤ) - offset)
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (N : ℝ≥0) : ℝ≥0) := by
  set μ := PMF.uniformOfFintype (ι → ZMod N)
  let c : (ι → ZMod N) → ι → ℤ := fun x p => ((x p).val : ℤ) - offset
  let tZ : ι → ZMod N := fun p => (t p : ZMod N)
  let bad : Set (ι → ZMod N) := ⋃ p, (fun x => x p) ⁻¹'
    {a | ¬ (0 ≤ (a.val : ℤ) + t p ∧ (a.val : ℤ) + t p < N)}
  have key : CloseTo (μ.map ((· + t) ∘ c)) (μ.map (c ∘ (· + tZ))) (μ.toOuterMeasure bad) :=
    CloseTo.map_of_bad μ bad _ _ fun x _ hx => funext fun p => by
      simp only [bad, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists,
        not_not] at hx
      simp only [Function.comp_apply, Pi.add_apply, c, tZ, val_add_intCast _ _ (hx p).1 (hx p).2]
      ring
  have hbad : μ.toOuterMeasure bad ≤ ∑ _p : ι, (T : ℝ≥0∞) / N := by
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    classical
    rw [← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval,
      PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
    gcongr
    exact (card_shift_out_le N (t p)).trans (ht p)
  have hμ : μ.map (· + tZ) = μ := PMF.uniformOfFintype_map_equiv (Equiv.addRight tZ)
  rw [_root_.PMF.map_comp, show μ.map c = μ.map (c ∘ (· + tZ)) by rw [← _root_.PMF.map_comp, hμ]]
  refine key.mono (hbad.trans_eq ?_)
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  simp [Finset.sum_const, mul_div_assoc]

/-- Interval smudging: shifting a box sample of radius `B` by `t` with `∀ p, (t p).natAbs ≤ T`
moves it within statistical distance `|ι| * T / (2 * B + 1)`. -/
theorem smudging_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleBox ι B)).map (· + t)) (ProbComp.eval (sampleBox ι B))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 * B + 1) : ℝ≥0) := by
  have : NeZero (2 * B + 1) := ⟨by omega⟩
  simpa only [sampleBox, ProbComp.eval_map, ProbComp.eval_uniform, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using
    smudging_shift_closeTo (ι := ι) (2 * B + 1) B t ht

/-- Dyadic interval smudging: shifting a dyadic box sample on `[-2 ^ b, 2 ^ b - 1]^ι` by `t` with
`∀ p, (t p).natAbs ≤ T` moves it within statistical distance `|ι| * T / 2 ^ (b + 1)`. -/
theorem dyadicSmudging_closeTo {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℕ) (t : ι → ℤ) {T : ℕ}
    (ht : ∀ p, (t p).natAbs ≤ T) :
    CloseTo ((ProbComp.eval (sampleDyadicBox ι b)).map (· + t))
      (ProbComp.eval (sampleDyadicBox ι b))
      (((Fintype.card ι * T : ℕ) : ℝ≥0) / (2 ^ (b + 1) : ℕ) : ℝ≥0) := by
  have : NeZero (2 ^ (b + 1)) := ⟨by positivity⟩
  simpa only [sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform] using
    smudging_shift_closeTo (ι := ι) (2 ^ (b + 1)) (2 ^ b : ℕ) t ht

end Cslib.Probability
