/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Defs
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import Mathlib.Algebra.Field.ZMod

/-!
# Doubly-even spans

A binary linear code is *doubly even* when every codeword has Hamming weight divisible by `4`.
This can be checked on a generating set: the span of mutually orthogonal binary words of weight
divisible by `4` is doubly even. The generating set is arbitrary; it may be linearly dependent or
empty.

## Main results

* `Cslib.Code.TietavainenGolay.four_dvd_codeWordWeight_add`: the sum of two orthogonal binary
  words of weight divisible by `4` has weight divisible by `4`.
* `Cslib.Code.TietavainenGolay.four_dvd_codeWordWeight_of_mem_span`: the span of mutually
  orthogonal binary words of weight divisible by `4` is doubly even.

## References

* [MacWilliamsSloane1977], Ch. 1, §8, Problem (38), p. 27 (third printing, 1981): in a binary
  code whose codewords are mutually orthogonal, if each row of a generator matrix has weight
  divisible by `4`, then so does every codeword. Here orthogonality is assumed only on the
  generating words; `Cslib.ForMathlib.dotProduct_eq_zero_of_mem_span` extends it to the span.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

private lemma zmod2_dotProduct_eq_zero_iff {m : ℕ} (x y : Fin m → ZMod 2) :
    dotProduct x y = 0 ↔ 2 ∣ (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card := by
  rw [dotProduct, ForMathlib.sum_zmodTwo_eq_card_filter, ZMod.natCast_eq_zero_iff]
  simp only [mul_ne_zero_iff]

/-- The sum of two orthogonal binary words of weight divisible by `4` has weight divisible by
`4`. -/
theorem four_dvd_codeWordWeight_add {m : ℕ} {x y : Fin m → ZMod 2}
    (hx : 4 ∣ codeWordWeight x) (hy : 4 ∣ codeWordWeight y)
    (hxy : dotProduct x y = 0) :
    4 ∣ codeWordWeight (x + y) := by
  have h2 := (zmod2_dotProduct_eq_zero_iff x y).mp hxy
  have hadd := codeWordWeight_add_zmod2 x y
  omega

/-- The span of mutually orthogonal binary words of weight divisible by `4` is doubly even:
every word of the span has weight divisible by `4`. -/
theorem four_dvd_codeWordWeight_of_mem_span {m : ℕ} {S : Set (Fin m → ZMod 2)}
    (horth : ∀ u ∈ S, ∀ v ∈ S, dotProduct u v = 0)
    (hwt : ∀ u ∈ S, 4 ∣ codeWordWeight u) {x : Fin m → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) S) : 4 ∣ codeWordWeight x := by
  induction hx using Submodule.span_induction with
  | mem u hu => exact hwt u hu
  | zero =>
    rw [codeWordWeight_zero]
    exact dvd_zero 4
  | add u v hu hv hwu hwv =>
    exact four_dvd_codeWordWeight_add hwu hwv
      (ForMathlib.dotProduct_eq_zero_of_mem_span horth hu hv)
  | smul r u _ hwu =>
    rcases ZMod.eq_zero_or_one r with rfl | rfl
    · rw [zero_smul, codeWordWeight_zero]
      exact dvd_zero 4
    · rwa [one_smul]

end Cslib.Code.TietavainenGolay
