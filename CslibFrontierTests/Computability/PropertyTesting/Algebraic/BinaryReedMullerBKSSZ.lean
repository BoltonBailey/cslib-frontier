/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ
import Mathlib.Tactic.NormNum

/-!
# Client tests for binary Reed–Muller distance, AKKLR, and BKSSZ `O(1 / ε + 2 ^ d)` testing

Concrete non-vacuous instantiations of `minDist_and_kwise_reedMuller_zmod2`,
`mem_reedMuller_zmod2_iff_forall_flatSum`, `bkssz_hyperplane_sewing_bound`, and
`bkssz_rmFlatTest_complete_and_sound`.
-/

set_option linter.privateModule false

open Cslib Cslib.PropertyTesting.ReedMuller Finset

namespace CslibFrontierTests.BinaryReedMullerBKSSZ

-- 1. Concrete exact minimum distance and `(2 ^ (d + 1) - 1)`-wise uniformity witnesses.
example :
    Code.minDist (Code.reedMuller (ZMod 2) 4 2 : Set ((Fin 4 → ZMod 2) → ZMod 2)) = (4 : ℕ∞) := by
  simpa using (minDist_and_kwise_reedMuller_zmod2 (n := 4) (d := 2) (by decide)).1

example :
    Code.minDist (Code.reedMuller (ZMod 2) 0 0 : Set ((Fin 0 → ZMod 2) → ZMod 2)) = (1 : ℕ∞) := by
  simpa using (minDist_and_kwise_reedMuller_zmod2 (n := 0) (d := 0) (by decide)).1

example (S : Finset (Fin 4 → ZMod 2)) (hS : #S < 8) :
    Function.Surjective
      (fun (g : Code.reedMuller (ZMod 2) 4 2) (x : S) => g.val x.val) :=
  (minDist_and_kwise_reedMuller_zmod2 (n := 4) (d := 2) (by decide)).2.1 S hS

open scoped Classical in
example (S : Finset (Fin 4 → ZMod 2)) (hS : #S < 8) (y : S → ZMod 2) :
    #{g : Code.reedMuller (ZMod 2) 4 2 | (fun x : S => g.val x.val) = y} * 2 ^ #S =
      Fintype.card (Code.reedMuller (ZMod 2) 4 2) :=
  (minDist_and_kwise_reedMuller_zmod2 (n := 4) (d := 2) (by decide)).2.2 S hS y

-- 2. Concrete AKKLR `(d + 1)`-flat characterization witnesses (positive, negative, and `n ≤ d`).
example (x₀ : Fin 3 → ZMod 2) (v : FlatFrame 3 2) :
    flatSum (fun x : Fin 3 → ZMod 2 => x 0) x₀ v.val = 0 := by
  have hlin : (fun x : Fin 3 → ZMod 2 => x 0) ∈ Code.reedMuller (ZMod 2) 3 1 :=
    Code.mem_reedMuller.2 ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X 0).le,
      funext fun x => MvPolynomial.eval_X 0⟩
  exact (mem_reedMuller_zmod2_iff_forall_flatSum (n := 3) (d := 1) _).1 hlin x₀ v

example : (fun x : Fin 3 → ZMod 2 => x 0 * x 1) ∉ Code.reedMuller (ZMod 2) 3 1 := by
  intro hmem
  let v : FlatFrame 3 2 :=
    ⟨fun j => Pi.single (Fin.castLE (by decide : 2 ≤ 3) j) 1, by decide⟩
  have h0 := (mem_reedMuller_zmod2_iff_forall_flatSum (n := 3) (d := 1) _).1 hmem 0 v
  have h1 : flatSum (fun x : Fin 3 → ZMod 2 => x 0 * x 1) 0 v.val = 1 := by decide
  rw [h1] at h0
  exact one_ne_zero h0

example (f : (Fin 1 → ZMod 2) → ZMod 2) :
    f ∈ Code.reedMuller (ZMod 2) 1 1 :=
  (mem_reedMuller_zmod2_iff_forall_flatSum (n := 1) (d := 1) f).2 fun _ v =>
    absurd v.property ((by decide : ∀ w : Fin 2 → Fin 1 → ZMod 2, ¬ IsFlatFrame w) v.val)

-- 3. Concrete non-vacuous witness for `bkssz_hyperplane_sewing_bound` at `n = 6, d = 0`:
-- `f x = x 0` is at relative distance `1 / 2 ≥ 1 / 8 = 2 ^ (-3)` from `RM(6, 0)`.
private theorem relDistRM_coord0_ge_half :
    (1 / 2 : ℝ) ≤ relDistRM 6 0 (fun x : Fin 6 → ZMod 2 => x 0) := by
  refine (Hamming.le_relDistToProperty_iff _).mpr fun g hg => ?_
  obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hg
  have hPC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)
  rw [hPC, Hamming.relDist_eq]
  have hcard : ∀ c : ZMod 2,
      hammingDist (fun x : Fin 6 → ZMod 2 => x 0)
        (fun x : Fin 6 → ZMod 2 => MvPolynomial.eval x (MvPolynomial.C c)) = 32 := by
    intro c
    simp only [MvPolynomial.eval_C]
    fin_cases c <;> decide
  rw [hcard]
  norm_num [Fintype.card_fun, ZMod.card]

open scoped Classical in
example (b : ZMod 2) :
    #{a : Fin 6 → ZMod 2 | a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) 6 0,
        (#{x : Fin 6 → ZMod 2 | (∑ i, a i * x i) = b ∧ x 0 ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(0 + 5 : ℤ)) * 2 ^ (6 - 1)} < 32 := by
  have hfar : (2 : ℝ) ^ (-(0 + 3 : ℤ)) ≤ relDistRM 6 0 (fun x : Fin 6 → ZMod 2 => x 0) := by
    calc (2 : ℝ) ^ (-(0 + 3 : ℤ)) = 1 / 8 := by norm_num
      _ ≤ 1 / 2 := by norm_num
      _ ≤ relDistRM 6 0 (fun x : Fin 6 → ZMod 2 => x 0) := relDistRM_coord0_ge_half
  simpa using bkssz_hyperplane_sewing_bound (n := 6) (d := 0) (by decide) b hfar

-- 4. Concrete completeness, soundness, and amplification witnesses for `rmFlatTest`.
example (k : ℕ) : ((rmFlatTest 3 1).repeatAll k).acceptProb (fun _ => false) = 1 := by
  have h0 : ofBoolTable (fun _ : Fin 3 → Bool => false) = 0 := by funext x; rfl
  obtain ⟨hcomp, _, _⟩ := bkssz_rmFlatTest_complete_and_sound (n := 3) (d := 1) (by decide)
  refine hcomp _ ?_ k
  rw [h0]
  exact Submodule.zero_mem _

example :
    let k := max ⌈2 / ((2 : ℝ) ^ 0 * (1 / 2))⌉₊ 128
    ((rmFlatTest 6 0).repeatAll k).acceptProb (fun x : Fin 6 → Bool => x 0) ≤ 1 / 3 ∧
    (fun {P R Q Γ : Type} [Fintype Q] (_ : PCP.LocalTest P R Q Γ) => (Fintype.card Q : ℝ))
        ((rmFlatTest 6 0).repeatAll k) ≤ 4 / (1 / 2 : ℝ) + 256 * (2 : ℝ) ^ 0 ∧
    ∀ r, (#(Finset.univ.image (((rmFlatTest 6 0).repeatAll k).query r)) : ℝ) ≤
        4 / (1 / 2 : ℝ) + 256 * (2 : ℝ) ^ 0 := by
  intro _k
  have htbl : ofBoolTable (fun x : Fin 6 → Bool => x 0) = fun x : Fin 6 → ZMod 2 => x 0 := by
    funext x
    change (if decide (x 0 = 1) then (1 : ZMod 2) else 0) = x 0
    generalize x 0 = v
    fin_cases v <;> rfl
  obtain ⟨_, _, hamp, hq⟩ := bkssz_rmFlatTest_complete_and_sound (n := 6) (d := 0) (by decide)
  exact ⟨hamp (fun x : Fin 6 → Bool => x 0) (1 / 2) (by norm_num)
      (by rw [htbl]; exact relDistRM_coord0_ge_half),
    (hq (1 / 2) (by norm_num)).1, fun r => (hq (1 / 2) (by norm_num)).2 r⟩

end CslibFrontierTests.BinaryReedMullerBKSSZ
