/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`

Ordinary-`import` client checks (no `import all`, zero `native_decide`, zero `sorry`) covering:
1. Concrete sparse-exponent cancellation and non-cancellation over `ZMod 5` with huge binary
   exponents (`2^100`, `2^80`) and large unused declared width (`10000`), verifying active-state
   compression (`effWidth = 4`), `encodeModSparseROABP`, algebraic ground truth
   (`toMvPolynomial = 0` / `≠ 0`), and `sparseRazShpilkaDecide`.
2. Empty-layer edge cases (`src ≠ snk` zero vs `src = snk` unit).
3. Boolean-quotient reduction `ModSparseROABP.boolReduce` over `ZMod 2` (`X^2 + X` vanishes on
   `{0, 1}` despite being a nonzero polynomial; `X^2 + 1` does not).
4. Exact hypercube `#SAT` sum contraction (`sum_boolCube_eval_roabpProd`) with an unused ambient
   variable (`n = 3`, `l = [0, 1]`).
5. Certified pre-grouped Word-RAM core execution of `sparseRazShpilkaProgram`
   (`answers_sparseRazShpilkaProgram_fromGroupedStream`) at concrete single-word width `ω = 16` on
   both zero and nonzero instances, plus the arbitrary-exponent / huge-width preprocessing boundary
   witness (`wideExpInst`) showing that `encodeModSparseROABP` decides exponent equality externally
   at constant `ω = 8`.
6. Multi-prime CRT rational PIT (`toRatMvPolynomial_eq_zero_iff_forall_prime_le`,
   `sparseRatROABPPIT_mem_P`) on canceling and mod-2-vanishing-but-rationally-nonzero instances.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.ROABP.SparseRazShpilka

open Cslib.Algorithms.WordRAM.ROABP
open Cslib.Circuits.Arithmetic
open Cslib.Complexity
open Cslib.WordRAM
open MvPolynomial

/-! ### 1. Sparse-exponent cancellation with huge exponents and unused declared width -/

/-- A 2-layer `ZMod 5` sparse ROABP with declared width `10000` and binary exponents `2^100`,
`2^80` whose two paths `(0 → 1 → 3)` and `(0 → 2 → 3)` cancel:
`(1 + 4) x₀^(2^100) x₁^(2^80) + (2 + 3) x₀ x₁^(2^80) = 0 (mod 5)`. -/
def cancelMod5 : ModSparseROABP where
  modulus := 5
  numVars := 2
  width := 10000
  src := 0
  snk := 3
  order := [0, 1]
  layers :=
    [ [ ⟨0, 1, 2 ^ 100, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2 ^ 100, 4⟩, ⟨0, 2, 1, 3⟩ ],
      [ ⟨1, 3, 2 ^ 80, 1⟩, ⟨2, 3, 2 ^ 80, 1⟩ ] ]

/-- Perturbing one coefficient in layer 1 breaks cancellation:
`(1 + 8) x₀^(2^100) x₁^(2^80) + (2 + 6) x₀ x₁^(2^80) ≠ 0 (mod 5)`. -/
private def nonCancelMod5 : ModSparseROABP :=
  { cancelMod5 with
    layers :=
      [ [ ⟨0, 1, 2 ^ 100, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2 ^ 100, 4⟩, ⟨0, 2, 1, 3⟩ ],
        [ ⟨1, 3, 2 ^ 80, 1⟩, ⟨2, 3, 2 ^ 80, 2⟩ ] ] }

private theorem cancelMod5_wf : cancelMod5.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [cancelMod5, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  · intro L hL t ht
    simp only [cancelMod5, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide

private theorem nonCancelMod5_wf : nonCancelMod5.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [nonCancelMod5, cancelMod5, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  · intro L hL t ht
    simp only [nonCancelMod5, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide

private theorem cancelMod5_toMvPolynomial_eq_zero : cancelMod5.toMvPolynomial = 0 := by
  have h01 : (0 : ℕ) < 10000 ∧ (3 : ℕ) < 10000 := by decide
  dsimp only [ModSparseROABP.toMvPolynomial, cancelMod5]
  simp only [h01, and_self, ↓reduceDIte]
  rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, Matrix.mul_apply]
  let q1 : Fin 10000 := ⟨1, by decide⟩
  let q2 : Fin 10000 := ⟨2, by decide⟩
  have hne12 : q1 ≠ q2 := fun h => absurd (congrArg Fin.val h) (by decide)
  have hsub : ∀ q : Fin 10000, q ∉ ({q1, q2} : Finset (Fin 10000)) →
      sparseNatLayerMvMatrix 5 2 10000 0
        [⟨0, 1, 2 ^ 100, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2 ^ 100, 4⟩, ⟨0, 2, 1, 3⟩]
        ⟨0, by decide⟩ q *
      sparseNatLayerMvMatrix 5 2 10000 1
        [⟨1, 3, 2 ^ 80, 1⟩, ⟨2, 3, 2 ^ 80, 1⟩] q ⟨3, by decide⟩ = 0 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    have h1 : (1 : ℕ) ≠ q.val := fun h => hq.left (Fin.ext h.symm)
    have h2 : (2 : ℕ) ≠ q.val := fun h => hq.right (Fin.ext h.symm)
    simp [sparseNatLayerMvMatrix, evalSparseNatLayer, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hsub q hq)]
  rw [Finset.sum_pair hne12]
  simp only [q1, q2, sparseNatLayerMvMatrix, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
    ↓reduceDIte, Matrix.map_apply, evalSparseNatLayer, Matrix.of_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide, and_self, and_false, false_and,
    ↓reduceIte, zero_add, map_add, Polynomial.single_eq_monomial, Polynomial.aeval_monomial,
    algebraMap_eq, Nat.cast_one, Nat.cast_ofNat]
  have h14 : (1 : ZMod 5) + 4 = 0 := by decide
  have h23 : (2 : ZMod 5) + 3 = 0 := by decide
  set a : MvPolynomial (Fin 2) (ZMod 5) := X ⟨0, by decide⟩ ^ 2 ^ 100
  set b : MvPolynomial (Fin 2) (ZMod 5) := X ⟨1, by decide⟩ ^ 2 ^ 80
  set c : MvPolynomial (Fin 2) (ZMod 5) := X ⟨0, by decide⟩ ^ 1
  calc (C (1 : ZMod 5) * a + C 2 * c) * (C 1 * b) +
        (C 4 * a + C 3 * c) * (C 1 * b)
      = C ((1 : ZMod 5) + 4) * a * b + C ((2 : ZMod 5) + 3) * c * b := by
          simp only [map_add, map_one]; ring
    _ = 0 := by rw [h14, h23]; simp

private theorem nonCancelMod5_toMvPolynomial_ne_zero : nonCancelMod5.toMvPolynomial ≠ 0 := by
  intro h0
  have h01 : (0 : ℕ) < 10000 ∧ (3 : ℕ) < 10000 := by decide
  have hev :
      MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 5)) nonCancelMod5.toMvPolynomial = 0 := by
    rw [h0]; exact map_zero _
  dsimp only [ModSparseROABP.toMvPolynomial, nonCancelMod5, cancelMod5] at hev
  simp only [h01, and_self, ↓reduceDIte] at hev
  rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, Matrix.mul_apply, map_sum] at hev
  let q1 : Fin 10000 := ⟨1, by decide⟩
  let q2 : Fin 10000 := ⟨2, by decide⟩
  have hne12 : q1 ≠ q2 := fun h => absurd (congrArg Fin.val h) (by decide)
  have hsub : ∀ q : Fin 10000, q ∉ ({q1, q2} : Finset (Fin 10000)) →
      MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 5))
        (sparseNatLayerMvMatrix 5 2 10000 0
          [⟨0, 1, 2 ^ 100, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2 ^ 100, 4⟩, ⟨0, 2, 1, 3⟩]
          ⟨0, by decide⟩ q *
        sparseNatLayerMvMatrix 5 2 10000 1
          [⟨1, 3, 2 ^ 80, 1⟩, ⟨2, 3, 2 ^ 80, 2⟩] q ⟨3, by decide⟩) = 0 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    have h1 : (1 : ℕ) ≠ q.val := fun h => hq.left (Fin.ext h.symm)
    have h2 : (2 : ℕ) ≠ q.val := fun h => hq.right (Fin.ext h.symm)
    simp [sparseNatLayerMvMatrix, evalSparseNatLayer, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hsub q hq)] at hev
  rw [Finset.sum_pair hne12] at hev
  simp only [q1, q2, sparseNatLayerMvMatrix, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
    ↓reduceDIte, Matrix.map_apply, evalSparseNatLayer, Matrix.of_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide, and_self, and_false, false_and,
    ↓reduceIte, zero_add, map_add, map_mul, Polynomial.single_eq_monomial,
    Polynomial.aeval_monomial, algebraMap_eq,
    eval_C, eval_pow, eval_X, one_pow, mul_one, Nat.cast_one, Nat.cast_ofNat] at hev
  exact absurd hev (by decide)

/-- Active-state compression collapses `width = 10000` to `effWidth = 4` (with an exponent-free
single-word stream encoding), and `sparseRazShpilkaDecide` certifies both instances. -/
example :
    cancelMod5.effWidth = 4 ∧
    nonCancelMod5.effWidth = 4 ∧
    encodeModSparseROABP cancelMod5 =
      [5, 4, 0, 1, 2, 2, 2, 0, 2, 1, 0, 3, 4, 2, 0, 2, 2, 0, 3, 3, 1, 2, 2, 1, 1, 3, 1, 1] ∧
    sparseRazShpilkaDecide cancelMod5 = true ∧
    sparseRazShpilkaDecide nonCancelMod5 = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact (sparseRazShpilkaDecide_eq_true_iff cancelMod5 (by decide) cancelMod5_wf).mpr
      cancelMod5_toMvPolynomial_eq_zero
  · cases hd : sparseRazShpilkaDecide nonCancelMod5 with
    | false => rfl
    | true =>
      exact absurd
        ((sparseRazShpilkaDecide_eq_true_iff nonCancelMod5 (by decide) nonCancelMod5_wf).mp hd)
        nonCancelMod5_toMvPolynomial_ne_zero

/-! ### 2. Empty-layer edge cases (`src ≠ snk` vs `src = snk`) -/

private def emptyZeroMod3 : ModSparseROABP where
  modulus := 3
  numVars := 1
  width := 5
  src := 0
  snk := 1
  order := []
  layers := []

private def emptyUnitMod3 : ModSparseROABP :=
  { emptyZeroMod3 with snk := 0 }

example :
    emptyZeroMod3.toMvPolynomial = 0 ∧
    emptyUnitMod3.toMvPolynomial ≠ 0 ∧
    sparseRazShpilkaDecide emptyZeroMod3 = true ∧
    sparseRazShpilkaDecide emptyUnitMod3 = false := by
  have hwf0 : emptyZeroMod3.WellFormed :=
    ⟨by decide, by decide, rfl, List.nodup_nil, by simp [emptyZeroMod3], by simp [emptyZeroMod3]⟩
  have hwf1 : emptyUnitMod3.WellFormed :=
    ⟨by decide, by decide, rfl, List.nodup_nil,
      by simp [emptyUnitMod3, emptyZeroMod3], by simp [emptyUnitMod3, emptyZeroMod3]⟩
  have hz0 : emptyZeroMod3.toMvPolynomial = 0 := by
    dsimp only [ModSparseROABP.toMvPolynomial, emptyZeroMod3]
    rw [dite_eq_left (by decide)]
    simp
    rfl
  have hnz1 : emptyUnitMod3.toMvPolynomial ≠ 0 := by
    intro h
    have h1 : emptyUnitMod3.toMvPolynomial = 1 := by
      dsimp only [ModSparseROABP.toMvPolynomial, emptyUnitMod3, emptyZeroMod3]
      rw [dite_eq_left (by decide)]
      simp
      rfl
    have h01 : (1 : ZMod 3) = 0 := by
      have hev := congrArg (MvPolynomial.eval (fun _ => (0 : ZMod emptyUnitMod3.modulus))) h
      rw [h1, map_one, map_zero] at hev
      exact hev
    exact absurd h01 (by decide)
  have hd0 : sparseRazShpilkaDecide emptyZeroMod3 = true :=
    (sparseRazShpilkaDecide_eq_true_iff emptyZeroMod3 (by decide) hwf0).mpr hz0
  have hd1 : sparseRazShpilkaDecide emptyUnitMod3 = false := by
    cases h : sparseRazShpilkaDecide emptyUnitMod3 with
    | false => rfl
    | true =>
      exact absurd ((sparseRazShpilkaDecide_eq_true_iff emptyUnitMod3 (by decide) hwf1).mp h) hnz1
  exact ⟨hz0, hnz1, hd0, hd1⟩

/-! ### 3. Boolean-quotient reduction over `ZMod 2` -/

/-- `X₀^2 + X₀` over `ZMod 2`: nonzero as a formal polynomial, identically zero on `{0, 1}`. -/
private def vanishBoolMod2 : ModSparseROABP where
  modulus := 2
  numVars := 1
  width := 2
  src := 0
  snk := 1
  order := [0]
  layers := [ [ ⟨0, 1, 2, 1⟩, ⟨0, 1, 1, 1⟩ ] ]

/-- `X₀^2 + 1` over `ZMod 2`: evaluates to `1` at `X₀ = 0`, so its Boolean reduction is nonzero. -/
private def nonVanishBoolMod2 : ModSparseROABP :=
  { vanishBoolMod2 with layers := [ [ ⟨0, 1, 2, 1⟩, ⟨0, 1, 0, 1⟩ ] ] }

private theorem vanishBoolMod2_wf : vanishBoolMod2.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [vanishBoolMod2, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl; decide
  · intro L hL t ht
    simp only [vanishBoolMod2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide

private theorem nonVanishBoolMod2_wf : nonVanishBoolMod2.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [nonVanishBoolMod2, vanishBoolMod2, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl; decide
  · intro L hL t ht
    simp only [nonVanishBoolMod2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide

/-- `X₀^2 + X₀` is formally nonzero over `ZMod 2` yet vanishes on `{0, 1}` via `boolReduce`,
whereas `X₀^2 + 1` does not vanish on `{0, 1}`. -/
example :
    vanishBoolMod2.toMvPolynomial ≠ 0 ∧
    (∀ b : Fin vanishBoolMod2.numVars → Bool, vanishBoolMod2.evalBool b = 0) ∧
    ¬ (∀ b : Fin nonVanishBoolMod2.numVars → Bool, nonVanishBoolMod2.evalBool b = 0) := by
  have h01 : (0 : ℕ) < 2 ∧ (1 : ℕ) < 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hcoeff :
        vanishBoolMod2.toMvPolynomial.coeff (Finsupp.single (0 : Fin 1) 2) = (0 : ZMod 2) := by
      rw [h0]; rfl
    dsimp only [ModSparseROABP.toMvPolynomial, vanishBoolMod2] at hcoeff
    simp only [h01, and_self, ↓reduceDIte] at hcoeff
    rw [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at hcoeff
    simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
      evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, Nat.cast_one, map_one, one_mul, pow_one] at hcoeff
    change ((X (0 : Fin 1) ^ 2 + X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)).coeff
      (Finsupp.single (0 : Fin 1) 2)) = (0 : ZMod 2) at hcoeff
    rw [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_X] at hcoeff
    have hne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 2 := by
      intro h
      have h0' := congrArg (fun g : Fin 1 →₀ ℕ => g 0) h
      simp only [Finsupp.single_eq_same] at h0'
      exact absurd h0' (by decide)
    simp only [hne.symm, ↓reduceIte, add_zero] at hcoeff
    exact absurd hcoeff (by decide)
  · rw [ModSparseROABP.forall_evalBool_eq_zero_iff_boolReduce_toMvPolynomial_eq_zero
      vanishBoolMod2 (by decide) vanishBoolMod2_wf]
    dsimp only [ModSparseROABP.toMvPolynomial, ModSparseROABP.boolReduce, vanishBoolMod2]
    simp only [h01, and_self, ↓reduceDIte]
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    simp only [boolReduceNatTerm, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
      Matrix.map_apply, evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, and_true, map_add, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, Nat.cast_one, pow_one]
    rw [← add_mul, ← map_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero, zero_mul]
    rfl
  · intro hall
    have h0 := hall (fun _ => false)
    dsimp only [ModSparseROABP.evalBool, ModSparseROABP.toMvPolynomial, nonVanishBoolMod2,
      vanishBoolMod2] at h0
    simp only [h01, and_self, ↓reduceDIte] at h0
    rw [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at h0
    simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
      evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, Nat.cast_one, map_one, one_mul, pow_zero, eval_pow,
      eval_X, Bool.false_eq_true, zero_pow (by decide : 2 ≠ 0), zero_add] at h0
    exact absurd (show (1 : ZMod 2) = 0 from h0) (by decide)

/-! ### 4. Exact hypercube `#SAT` sum contraction with an unused ambient variable -/

/-- A 1×1 ROABP on `n = 3` variables with order `[0, 1]` (leaving variable `2` unused)
representing `(1 + X₀)(1 + 2 X₁)` over `ℚ`: its sum over `{0, 1}^3` is `2^(3-2) * 3 * 4 = 24`. -/
example :
    let M : Fin 3 → Matrix (Fin 1) (Fin 1) (Polynomial ℚ) := fun i =>
      Matrix.of fun _ _ =>
        if i = 0 then Polynomial.C 1 + Polynomial.X
        else if i = 1 then Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
        else 1
    (∑ b : Fin 3 → Bool,
      MvPolynomial.eval (fun i => if b i then (1 : ℚ) else 0)
        (roabpProd M [0, 1] 0 0)) = 24 := by
  intro M
  rw [sum_boolCube_eval_roabpProd M [0, 1] (by decide) 0 0]
  simp only [M, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply]
  norm_num

/-! ### 5. Certified pre-grouped Word-RAM core execution and preprocessing boundary witness -/

/-- At concrete single-word width `ω = 16`, `sparseRazShpilkaProgram` halts within
`modSparseROABPTime` on the pre-grouped streams `encodeModSparseROABP cancelMod5` and
`encodeModSparseROABP nonCancelMod5`, outputting `1` and `0` respectively. -/
example :
    ¬sparseRazShpilkaProgram.ReadsWidth ∧
    sparseRazShpilkaProgram.IsRandFree ∧
    (∃ n ≤ modSparseROABPTime cancelMod5,
      Executes 16 sparseRazShpilkaProgram (State.init (encodeModSparseROABP cancelMod5)) 1 n) ∧
    (∃ n ≤ modSparseROABPTime nonCancelMod5,
      Executes 16 sparseRazShpilkaProgram
        (State.init (encodeModSparseROABP nonCancelMod5)) 0 n) := by
  have hfit0 : FitsModROABPWidth cancelMod5 16 := by
    unfold FitsModROABPWidth
    rw [fits_iff]
    decide
  have hfit1 : FitsModROABPWidth nonCancelMod5 16 := by
    unfold FitsModROABPWidth
    rw [fits_iff]
    decide
  have h0 := answers_sparseRazShpilkaProgram_fromGroupedStream cancelMod5 16 (by decide)
    cancelMod5_wf hfit0
  have h1 := answers_sparseRazShpilkaProgram_fromGroupedStream nonCancelMod5 16 (by decide)
    nonCancelMod5_wf hfit1
  obtain ⟨v0, n0, hex0, hn0, _, hiff0⟩ := h0
  obtain ⟨v1, n1, hex1, hn1, hle1, hiff1⟩ := h1
  have hv0 : v0 = 1 := hiff0.mpr cancelMod5_toMvPolynomial_eq_zero
  have hv1 : v1 = 0 := by
    have hne : v1 ≠ 1 := fun h => nonCancelMod5_toMvPolynomial_ne_zero (hiff1.mp h)
    omega
  exact ⟨not_readsWidth_sparseRazShpilkaProgram, isRandFree_sparseRazShpilkaProgram,
    ⟨n0, hn0, hv0 ▸ hex0⟩, ⟨n1, hn1, hv1 ▸ hex1⟩⟩

/-- Boundary witness documenting the pre-grouped Word-RAM scope: a 1-layer mod-2 ROABP with
arbitrary width `W ≥ 2` and arbitrary exponents `e₁, e₂ : ℕ` (e.g. far exceeding machine word
width) computes `X₀^e₁ + X₀^e₂` over `ZMod 2`. -/
private def wideExpInst (W e₁ e₂ : ℕ) : ModSparseROABP where
  modulus := 2
  numVars := 1
  width := W
  src := 0
  snk := 1
  order := [0]
  layers := [[⟨0, 1, e₁, 1⟩, ⟨0, 1, e₂, 1⟩]]

/-- On `wideExpInst W e₁ e₂`, identity testing over `ZMod 2` is equivalent to deciding `e₁ = e₂`,
yet external preprocessing `encodeModSparseROABP` strips `W`, `e₁`, and `e₂` so constant word
width `ω = 8` (`FitsModROABPWidth ... 8`) and a constant `modSparseROABPTime` bound suffice for
every `W ≥ 2` and every `e₁, e₂ : ℕ`. -/
example (W e₁ e₂ : ℕ) (hW : 2 ≤ W) :
    (wideExpInst W e₁ e₂).WellFormed ∧
    FitsModROABPWidth (wideExpInst W e₁ e₂) 8 ∧
    modSparseROABPTime (wideExpInst W e₁ e₂) ≤ 2500 ∧
    ((wideExpInst W e₁ e₂).toMvPolynomial = 0 ↔ e₁ = e₂) := by
  have hwf : (wideExpInst W e₁ e₂).WellFormed := by
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [wideExpInst]; omega
    · dsimp only [wideExpInst]; omega
    · dsimp only [wideExpInst]; decide
    · intro v hv
      simp only [wideExpInst, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; dsimp only [wideExpInst]; decide
    · intro L hL t ht
      simp only [wideExpInst, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨by dsimp only [wideExpInst]; omega, by dsimp only [wideExpInst]; omega⟩
  have hact : (wideExpInst W e₁ e₂).activeStates = [0, 1] := by
    simp only [wideExpInst, ModSparseROABP.activeStates, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    decide
  have heff : (wideExpInst W e₁ e₂).effWidth = 2 := by
    simp [ModSparseROABP.effWidth, hact]
  have hfit_time : FitsModROABPWidth (wideExpInst W e₁ e₂) 8 ∧
      modSparseROABPTime (wideExpInst W e₁ e₂) ≤ 2500 := by
    by_cases he : e₁ = e₂
    · subst he
      have hexp : layerActiveExps [⟨0, 1, e₁, 1⟩, ⟨0, 1, e₁, 1⟩] = [e₁] := by
        simp [layerActiveExps, List.eraseDupsBy, List.eraseDupsBy.loop]
      have henc : encodeModSparseROABP (wideExpInst W e₁ e₁) =
          [2, 2, 0, 1, 1, 1, 2, 0, 1, 1, 0, 1, 1] := by
        rw [encodeModSparseROABP, hact]
        simp [encodeGroupedLayer, hexp, wideExpInst]
      have hmax : (wideExpInst W e₁ e₁).maxActiveExps = 1 := by
        simp [ModSparseROABP.maxActiveExps, wideExpInst, hexp]
      refine ⟨?_, ?_⟩
      · unfold FitsModROABPWidth
        rw [fits_iff, heff, henc]
        simp only [wideExpInst, List.length_cons, List.length_nil]
        decide
      · unfold modSparseROABPTime
        rw [heff, hmax]
        simp only [wideExpInst, ModSparseROABP.totalTerms, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
        decide
    · have hne' : e₂ ≠ e₁ := Ne.symm he
      have hexp : layerActiveExps [⟨0, 1, e₁, 1⟩, ⟨0, 1, e₂, 1⟩] = [e₁, e₂] := by
        simp [layerActiveExps, List.eraseDupsBy, List.eraseDupsBy.loop, hne']
      have henc : encodeModSparseROABP (wideExpInst W e₁ e₂) =
          [2, 2, 0, 1, 1, 2, 1, 0, 1, 1, 1, 0, 1, 1] := by
        rw [encodeModSparseROABP, hact]
        simp [encodeGroupedLayer, hexp, wideExpInst, he, hne']
      have hmax : (wideExpInst W e₁ e₂).maxActiveExps = 2 := by
        simp [ModSparseROABP.maxActiveExps, wideExpInst, hexp]
      refine ⟨?_, ?_⟩
      · unfold FitsModROABPWidth
        rw [fits_iff, heff, henc]
        simp only [wideExpInst, List.length_cons, List.length_nil]
        decide
      · unfold modSparseROABPTime
        rw [heff, hmax]
        simp only [wideExpInst, ModSparseROABP.totalTerms, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
        decide
  have hpoly : (wideExpInst W e₁ e₂).toMvPolynomial =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ e₁ +
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ e₂ := by
    have h01 : (0 : ℕ) < W ∧ (1 : ℕ) < W := ⟨by omega, by omega⟩
    dsimp only [ModSparseROABP.toMvPolynomial, wideExpInst]
    simp only [h01, and_self, ↓reduceDIte]
    rw [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
      evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, Nat.cast_one, map_one, one_mul]
    rfl
  refine ⟨hwf, hfit_time.1, hfit_time.2, ?_⟩
  rw [hpoly]
  constructor
  · intro h0
    by_contra hne
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 1) (ZMod 2) =>
      f.coeff (Finsupp.single (0 : Fin 1) e₁)) h0
    have hne_fs : Finsupp.single (0 : Fin 1) e₂ ≠ Finsupp.single (0 : Fin 1) e₁ := fun heq =>
      hne (by simpa using congrArg (fun g : Fin 1 →₀ ℕ => g 0) heq.symm)
    simp only [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_zero,
      MvPolynomial.coeff_X_pow, ↓reduceIte, hne_fs.symm, add_zero] at hcoeff
    change (1 : ZMod 2) = 0 at hcoeff
    exact absurd hcoeff (by decide)
  · intro he
    subst he
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have hadd : ∀ a : MvPolynomial (Fin 1) (ZMod 2), a + a = 0 := fun a => by
      calc a + a = MvPolynomial.C ((1 : ZMod 2) + 1) * a := by
            rw [map_add, map_one, add_mul, one_mul]
        _ = 0 := by rw [h2, map_zero, zero_mul]
    exact hadd _

/-! ### 6. Multi-prime CRT and `SparseRatROABPPIT ∈ P` non-vacuity witnesses -/

/-- Signed integer sparse ROABP computing `((-3) + 3) * X₀^100 = 0` over `ℚ`. -/
private def cancelInt : IntSparseROABP where
  numVars := 1
  width := 2
  src := 0
  snk := 1
  order := [0]
  layers := [ [ ⟨0, 1, 100, -3⟩, ⟨0, 1, 100, 3⟩ ] ]

/-- Signed integer sparse ROABP computing `((-3) + 5) * X₀^100 = 2 * X₀^100`: vanishes modulo `2`
but is nonzero modulo `3` (and hence nonzero over `ℚ`). -/
private def evenNonzeroInt : IntSparseROABP :=
  { cancelInt with layers := [ [ ⟨0, 1, 100, -3⟩, ⟨0, 1, 100, 5⟩ ] ] }

private theorem cancelInt_wf : cancelInt.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [cancelInt, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl; decide
  · intro L hL t ht
    simp only [cancelInt, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide

private theorem evenNonzeroInt_wf : evenNonzeroInt.WellFormed := by
  refine ⟨by decide, by decide, rfl, by decide, ?_, ?_⟩
  · intro v hv
    simp only [evenNonzeroInt, cancelInt, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl; decide
  · intro L hL t ht
    simp only [evenNonzeroInt, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide

private theorem evenNonzeroInt_reduceMod_two_three :
    (evenNonzeroInt.reduceMod 2).toMvPolynomial = 0 ∧
      (evenNonzeroInt.reduceMod 3).toMvPolynomial ≠ 0 := by
  have h01 : (0 : ℕ) < 2 ∧ (1 : ℕ) < 2 := by decide
  refine ⟨?_, ?_⟩
  · dsimp only [ModSparseROABP.toMvPolynomial, IntSparseROABP.reduceMod, evenNonzeroInt, cancelInt]
    simp only [h01, and_self, ↓reduceDIte]
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
      evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq]
    rw [← add_mul, ← map_add]
    have h2 : ((((-3 : ℤ) % ((2 : ℕ) : ℤ)).toNat : ℕ) : ZMod 2) +
        ((((5 : ℤ) % ((2 : ℕ) : ℤ)).toNat : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, map_zero, zero_mul]
    rfl
  · intro h0
    have hev : MvPolynomial.eval (fun _ : Fin 1 => (1 : ZMod 3))
        (evenNonzeroInt.reduceMod 3).toMvPolynomial = 0 := by
      rw [h0]
      exact map_zero _
    dsimp only [ModSparseROABP.toMvPolynomial, IntSparseROABP.reduceMod, evenNonzeroInt,
      cancelInt] at hev
    simp only [h01, and_self, ↓reduceDIte] at hev
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at hev
    simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
      evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, map_mul, Polynomial.single_eq_monomial,
      Polynomial.aeval_monomial, algebraMap_eq, eval_C, eval_pow, eval_X, one_pow, mul_one] at hev
    exact absurd hev (by decide)

private theorem cancelInt_reduceMod_eq_zero {p : ℕ} (hp : p.Prime) :
    (cancelInt.reduceMod p).toMvPolynomial = 0 := by
  have h01 : (0 : ℕ) < 2 ∧ (1 : ℕ) < 2 := by decide
  have h3 : ((((-3 : ℤ) % (p : ℤ)).toNat : ℕ) : ZMod p) +
      ((((3 : ℤ) % (p : ℤ)).toNat : ℕ) : ZMod p) = 0 := by
    have hcast : ∀ z : ℤ, ((((z % (p : ℤ)).toNat : ℕ) : ZMod p)) = (z : ZMod p) := fun z => by
      have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hp.pos.ne')
      rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
    rw [hcast (-3), hcast 3]
    norm_num
  dsimp only [ModSparseROABP.toMvPolynomial, IntSparseROABP.reduceMod, cancelInt]
  simp only [h01, and_self, ↓reduceDIte]
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  simp only [sparseNatLayerMvMatrix, show (0 : ℕ) < 1 by decide, ↓reduceDIte, Matrix.map_apply,
    evalSparseNatLayer, Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, and_true, ↓reduceIte, map_add, Polynomial.single_eq_monomial,
    Polynomial.aeval_monomial, algebraMap_eq]
  rw [← add_mul, ← map_add, h3, map_zero, zero_mul]
  rfl

/-- `cancelInt ∈ SparseRatROABPPIT`, `evenNonzeroInt ∉ SparseRatROABPPIT` (despite vanishing
modulo `2`), and `SparseRatROABPPIT ∈ P encIntSparseROABP`. -/
example :
    cancelInt ∈ SparseRatROABPPIT ∧
    evenNonzeroInt ∉ SparseRatROABPPIT ∧
    (evenNonzeroInt.reduceMod 2).toMvPolynomial = 0 ∧
    (evenNonzeroInt.reduceMod 3).toMvPolynomial ≠ 0 ∧
    SparseRatROABPPIT ∈ P encIntSparseROABP := by
  obtain ⟨heven2, heven3⟩ := evenNonzeroInt_reduceMod_two_three
  refine ⟨⟨cancelInt_wf, ?_⟩, ?_, heven2, heven3, sparseRatROABPPIT_mem_P⟩
  · rw [toRatMvPolynomial_eq_zero_iff_forall_prime_le cancelInt cancelInt_wf]
    exact fun _ _ hp => cancelInt_reduceMod_eq_zero hp
  · intro ⟨_, h0⟩
    have hall := (toRatMvPolynomial_eq_zero_iff_forall_prime_le evenNonzeroInt
      evenNonzeroInt_wf).mp h0
    have hle3 : 3 ≤ crtPrimeBound evenNonzeroInt := by
      unfold crtPrimeBound Nat.chebyshevPrimeBound crtNumPrimes
      have : 1 ≤ evenNonzeroInt.layers.length *
          (evenNonzeroInt.width.size + intCoeffBitBudget evenNonzeroInt) + 1 := by omega
      nlinarith
    exact heven3 (hall 3 hle3 (by decide))

end CslibFrontierTests.Algorithms.WordRAM.ROABP.SparseRazShpilka
