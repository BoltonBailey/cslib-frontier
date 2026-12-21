/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import CslibFrontier.Foundations.Data.Fin.Counting
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Multilinearity testing

A function `f : (ι → F) → F` on the points of `F ^ ι` over a field `F` is *multilinear* when its
restriction to every axis-parallel line, `t ↦ f (update x i t)`, is affine
(`Cslib.Code.IsMultilinear`) [Babai, Fortnow, Lund, Definition 5.1][BabaiFortnowLund1991].
Equivalently, `f` evaluates the multilinear extension of its values on the cube `{0, 1} ^ ι`
(`Cslib.Code.isMultilinear_iff_eq_eval_multilinearExtension`), or evaluates some polynomial of
degree at most one in each variable (`Cslib.Code.isMultilinear_iff_exists_mem_restrictDegree`).
The proof of uniqueness pushes zeros off the cube one coordinate at a time: an affine function of
one variable vanishing at `0` and `1` vanishes everywhere.

The *multilinearity test* picks a uniformly random direction `i` and a uniformly random point `x`,
reads `f` on the whole axis-parallel line through `x` in direction `i`, and accepts when that
restriction is affine. Its rejection probability `Cslib.Code.multilinearityTestRejection` is the
average, over the directions, of the proportion of lines in that direction on which `f` is not
affine. In the terms of [Babai, Fortnow, Lund, Definition 5.3][BabaiFortnowLund1991], it accepts
exactly the *correct* lines, those on which `f` is linear; `wrongPoints f i` collects the points
of the lines in direction `i` that are not correct. Their `δ`-wrong lines are those on which `f`
is not `δ`-approximately linear, and since their `δ`-approximation is strict (fewer than `δ |X|`
disagreements, Definition 3.4), for every `δ ∈ (0, 1]` a `δ`-wrong line is not correct. So the
proportion of lines in direction `i` that are not correct bounds their proportion of wrong lines
for every such `δ`. Our test differs from theirs (Section 5.1) in reading whole lines, where their
subtest samples `m₁ + 2` points of a line, and in sampling one random direction, where their test
samples lines in every direction.

* **Completeness and zero-error soundness**: the test rejects with probability zero exactly when
  `f` is multilinear (`Cslib.Code.multilinearityTestRejection_eq_zero_iff`).
* **Quantitative soundness** (`Cslib.Code.exists_isMultilinear_hammingDist_le`): over
  `F ^ n`, some multilinear `g` differs from `f` on at most `∑ i, 2 ^ i * #(wrongPoints f i)`
  points, where `wrongPoints f i` is the set of points whose line in direction `i` is not affine.
  So `f` is within relative distance `n * 2 ^ (n - 1) * ρ` of a multilinear function, where `ρ` is
  the rejection probability (`Cslib.Code.exists_isMultilinear_hammingDist_div_le`).

The quantitative bound is original, and it is weaker than the literature's: its constant is
exponential in the dimension. Its proof adapts the interpolation step in the proof of
[Babai, Fortnow, Lund, Lemma 5.11][BabaiFortnowLund1991] and inducts on the dimension, without
their self-improvement lemma: interpolating multilinear approximations of the two best
slices `x 0 = t₁` and `x 0 = t₂` gives a multilinear function that agrees with `f` on every
direction-`0` line that is affine and on which both slices are correct. Babai, Fortnow and Lund
prove a bound polynomial in the dimension: if in every direction the proportion of `δ`-wrong
lines is less than `ε`, then `f` is `3 n ^ 2 (ε + δ + 1 / N)`-approximately multilinear when
`N ≥ 40 n ^ 2`, `δ ≤ 1 / (400 n ^ 2)` and `ε ≤ 1 / (800 n ^ 3)` [Babai, Fortnow, Lund, Theorem 5.13]
[BabaiFortnowLund1991]. That bound, for the whole-line test, is
`Cslib.Code.exists_isMultilinear_hammingDist_lt`, in the module
`CslibFrontier.Foundations.Data.Code.MultilinearitySoundness`.

## Main definitions

* `Cslib.Code.lineRestrict`: the restriction of a function to an axis-parallel line.
* `Cslib.Code.IsAffineFun`: a function of one variable is affine.
* `Cslib.Code.IsMultilinear`: every axis-parallel restriction is affine.
* `Cslib.Code.wrongPoints`: the points whose line in a given direction is not affine.
* `Cslib.Code.multilinearityTestRejection`: the rejection probability of the multilinearity test.

## Main results

* `Cslib.Code.IsAffineFun.eq_of_eq_of_eq`: affine functions agreeing at two points are equal.
* `Cslib.Code.IsMultilinear.eq_zero_of_forall_bitPoint`: a multilinear function vanishing on the
  cube vanishes.
* `Cslib.Code.isMultilinear_eval_multilinearExtension`,
  `Cslib.Code.isMultilinear_iff_eq_eval_multilinearExtension`: multilinear functions are the
  multilinear extensions of functions on the cube.
* `Cslib.Code.isAffineFun_iff_exists_affineMap`: affine functions of one variable are affine maps.
* `Cslib.Code.isMultilinear_eval_of_mem_restrictDegree`,
  `Cslib.Code.isMultilinear_iff_exists_mem_restrictDegree`: multilinear functions are the
  evaluations of polynomials of degree at most one in each variable.
* `Cslib.Code.multilinearityTestRejection_eq_zero_iff`: completeness and zero-error soundness.
* `Cslib.Code.card_wrongPoints_succ`: the wrong points in direction `j.succ` are those of the
  slices in direction `j`.
* `Cslib.Code.exists_isMultilinear_hammingDist_le_of_slices`: interpolating multilinear
  approximations of two slices.
* `Cslib.Code.exists_isMultilinear_hammingDist_le`,
  `Cslib.Code.exists_isMultilinear_hammingDist_div_le`: quantitative soundness with a constant
  exponential in the dimension.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991], Section 5
-/

@[expose] public section

open Cslib.ForMathlib.Fin (card_filter_zero_tail)

namespace Cslib.Code

open Finset Function MvPolynomial Cslib.BitString
open scoped BigOperators

variable {F ι : Type*} [Field F]

/-! ### Affine functions of one variable -/

/-- A function of one variable over a field is *affine* when it is `t ↦ a * t + b` for some `a`
and `b`, that is, the underlying function of an affine map `F →ᵃ[F] F`
(`Cslib.Code.isAffineFun_iff_exists_affineMap`). Babai, Fortnow and Lund call such functions
linear. This is not `Cslib.BitString.IsAffine`, which asks that a map preserve sums of three
points. -/
def IsAffineFun (g : F → F) : Prop :=
  ∃ a b : F, ∀ t, g t = a * t + b

instance [Fintype F] [DecidableEq F] : DecidablePred (IsAffineFun (F := F)) :=
  fun g => inferInstanceAs (Decidable (∃ a b : F, ∀ t, g t = a * t + b))

/-- An affine function is determined by its values at `0` and `1`. -/
theorem isAffineFun_iff {g : F → F} : IsAffineFun g ↔ ∀ t, g t = (g 1 - g 0) * t + g 0 :=
  ⟨fun ⟨_, _, h⟩ t => by linear_combination h t - t * h 1 + (t - 1) * h 0, fun h => ⟨_, _, h⟩⟩

/-- Affine functions of one variable are the underlying functions of Mathlib's affine maps. -/
theorem isAffineFun_iff_exists_affineMap {g : F → F} :
    IsAffineFun g ↔ ∃ φ : F →ᵃ[F] F, ⇑φ = g :=
  ⟨fun ⟨a, b, h⟩ => ⟨a • AffineMap.id F F + AffineMap.const F F b, funext fun t => by simp [h t]⟩,
    fun ⟨φ, hφ⟩ => ⟨φ.linear 1, φ 0, fun t => by
      have hl : φ.linear t = φ.linear 1 * t := by simpa [mul_comm] using φ.linear.map_smul t (1 : F)
      exact hφ ▸ hl ▸ congrFun φ.decomp t⟩⟩

/-- A constant function is affine. -/
theorem isAffineFun_const (c : F) : IsAffineFun fun _ : F => c :=
  ⟨0, c, fun _ => by ring⟩

/-- The identity is affine. -/
theorem isAffineFun_id : IsAffineFun fun t : F => t :=
  ⟨1, 0, fun _ => by ring⟩

/-- `t ↦ 1 - t` is affine. -/
theorem isAffineFun_one_sub : IsAffineFun fun t : F => 1 - t :=
  ⟨-1, 1, fun _ => by ring⟩

/-- The sum of affine functions is affine. -/
theorem IsAffineFun.add {g h : F → F} (hg : IsAffineFun g) (hh : IsAffineFun h) :
    IsAffineFun fun t => g t + h t :=
  isAffineFun_iff.2 fun t => by linear_combination isAffineFun_iff.1 hg t + isAffineFun_iff.1 hh t

/-- The difference of affine functions is affine. -/
theorem IsAffineFun.sub {g h : F → F} (hg : IsAffineFun g) (hh : IsAffineFun h) :
    IsAffineFun fun t => g t - h t :=
  isAffineFun_iff.2 fun t => by linear_combination isAffineFun_iff.1 hg t - isAffineFun_iff.1 hh t

/-- A constant multiple of an affine function is affine. -/
theorem IsAffineFun.const_mul {g : F → F} (hg : IsAffineFun g) (c : F) :
    IsAffineFun fun t => c * g t :=
  isAffineFun_iff.mpr fun t => by linear_combination c * isAffineFun_iff.mp hg t

/-- An affine function times a constant is affine. -/
theorem IsAffineFun.mul_const {g : F → F} (hg : IsAffineFun g) (c : F) :
    IsAffineFun fun t => g t * c := by
  simpa only [mul_comm _ c] using hg.const_mul c

/-- A finite sum of affine functions is affine. -/
theorem isAffineFun_sum {κ : Type*} (s : Finset κ) {g : κ → F → F}
    (hg : ∀ k ∈ s, IsAffineFun (g k)) :
    IsAffineFun fun t => ∑ k ∈ s, g k t :=
  isAffineFun_iff.mpr fun t => by
    rw [← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => isAffineFun_iff.mp (hg k hk) t

/-- **Affine functions agreeing at two points are equal.** -/
theorem IsAffineFun.eq_of_eq_of_eq {g h : F → F} (hg : IsAffineFun g) (hh : IsAffineFun h) {s u : F}
    (hsu : s ≠ u) (hs : g s = h s) (hu : g u = h u) : g = h := by
  rcases hg, hh with ⟨⟨a, b, hg⟩, ⟨c, d, hh⟩⟩
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination hs - hu - hg s + hh s + hg u - hh u : (a - c) * (s - u) = 0)).resolve_right
      (sub_ne_zero.mpr hsu))
  exact funext fun t => by linear_combination hg t - hh t + (t - s) * hac + (hs - hg s + hh s)

/-! ### Multilinear functions -/

section Multilinear

variable [DecidableEq ι]

/-- The restriction of `f` to the axis-parallel line through `x` in direction `i`:
`t ↦ f (update x i t)`. -/
def lineRestrict (f : (ι → F) → F) (x : ι → F) (i : ι) (t : F) : F :=
  f (update x i t)

/-- A function on `F ^ ι` is *multilinear* when its restriction to every axis-parallel line is
affine [Babai, Fortnow, Lund, Definition 5.1][BabaiFortnowLund1991]. -/
def IsMultilinear (f : (ι → F) → F) : Prop :=
  ∀ x i, IsAffineFun (lineRestrict f x i)

omit [Field F] in
/-- The restriction of `f` to a line, read at the point where the line passes through `x`, is
`f x`. -/
@[simp] theorem lineRestrict_self (f : (ι → F) → F) (x : ι → F) (i : ι) :
    lineRestrict f x i (x i) = f x := by
  simp [lineRestrict]

/-- The difference of multilinear functions is multilinear. -/
theorem IsMultilinear.sub {f g : (ι → F) → F} (hf : IsMultilinear f) (hg : IsMultilinear g) :
    IsMultilinear (f - g) :=
  fun x i => (hf x i).sub (hg x i)

/-- **Uniqueness**: a multilinear function vanishing on the cube `{0, 1} ^ ι` vanishes. -/
theorem IsMultilinear.eq_zero_of_forall_bitPoint [Finite ι] {h : (ι → F) → F}
    (hh : IsMultilinear h) (h0 : ∀ b : ι → Bool, h (bitPoint b) = 0) : h = 0 := by
  classical
  have := Fintype.ofFinite ι
  funext x
  induction hn : #{i | x i ≠ 0 ∧ x i ≠ 1} generalizing x with
  | zero =>
    rw [card_eq_zero, filter_eq_empty_iff] at hn
    rw [Pi.zero_apply, show x = bitPoint fun i => decide (x i = 1) from funext fun i => by
      have : x i = 0 ∨ x i = 1 := by simpa [or_iff_not_imp_left] using hn (mem_univ i)
      rcases this with h | h <;> simp [h, bitPoint, bitVal], h0]
  | succ n ih =>
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #{i | x i ≠ 0 ∧ x i ≠ 1})
    have hc (c : F) (hc : c = 0 ∨ c = 1) : h (update x i c) = 0 :=
      ih _ (by
        rw [show ({j | update x i c j ≠ 0 ∧ update x i c j ≠ 1} : Finset ι) =
            ({j | x j ≠ 0 ∧ x j ≠ 1} : Finset ι).erase i from ext fun j => by
              rcases eq_or_ne j i with rfl | hji
              · rcases hc with rfl | rfl <;> simp
              · simp [hji],
          card_erase_of_mem hi, hn, Nat.add_sub_cancel])
    simpa [lineRestrict, hc 0 (Or.inl rfl), hc 1 (Or.inr rfl)] using
      isAffineFun_iff.mp (hh x i) (x i)

/-- The evaluation of a polynomial of degree at most one in each variable is multilinear. -/
theorem isMultilinear_eval_of_mem_restrictDegree [Finite ι] {P : MvPolynomial ι F}
    (hP : P ∈ restrictDegree ι F 1) : IsMultilinear fun x => eval x P := fun x i => by
  have := Fintype.ofFinite ι
  unfold lineRestrict
  simp only [eval_eq']
  refine isAffineFun_sum _ fun s hs => ?_
  simp only [prod_apply_update_of_mem (mem_univ i) (fun j (y : F) => y ^ s j) x]
  refine (IsAffineFun.mul_const ?_ _).const_mul _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((mem_restrictDegree ι P 1).mp hP s hs i) with h | h
  · simpa [h] using isAffineFun_const (1 : F)
  · simpa [h] using isAffineFun_id

/-- The multilinear extension of a function on the cube is multilinear. -/
theorem isMultilinear_eval_multilinearExtension [Fintype ι] (g : (ι → Bool) → F) :
    IsMultilinear fun x => eval x (multilinearExtension g) :=
  isMultilinear_eval_of_mem_restrictDegree (multilinearExtension_mem_restrictDegree g)

/-- **Multilinear functions are multilinear extensions**: a function on `F ^ ι` is multilinear
exactly when it evaluates the multilinear extension of its values on the cube. -/
theorem isMultilinear_iff_eq_eval_multilinearExtension [Fintype ι] {f : (ι → F) → F} :
    IsMultilinear f ↔ f = fun x => eval x (multilinearExtension fun b => f (bitPoint b)) :=
  ⟨fun hf => sub_eq_zero.mp (IsMultilinear.eq_zero_of_forall_bitPoint
      (hf.sub (isMultilinear_eval_multilinearExtension _))
      fun b => by simp [eval_multilinearExtension]),
    fun h => h ▸ isMultilinear_eval_multilinearExtension _⟩

/-- **Multilinear functions are polynomials of degree at most one in each variable.** -/
theorem isMultilinear_iff_exists_mem_restrictDegree [Finite ι] {f : (ι → F) → F} :
    IsMultilinear f ↔ ∃ P ∈ restrictDegree ι F 1, f = fun x => eval x P := by
  have := Fintype.ofFinite ι
  exact ⟨fun hf => ⟨_, multilinearExtension_mem_restrictDegree _,
      isMultilinear_iff_eq_eval_multilinearExtension.mp hf⟩,
    fun ⟨_, hP, h⟩ => h ▸ isMultilinear_eval_of_mem_restrictDegree hP⟩

end Multilinear

/-! ### The multilinearity test -/

section Test

variable [DecidableEq ι] [Fintype ι] [Fintype F] [DecidableEq F]

/-- The points whose axis-parallel line in direction `i` carries a restriction of `f` that is not
affine. Each wrong line contributes all of its `|F|` points. -/
def wrongPoints (f : (ι → F) → F) (i : ι) : Finset (ι → F) :=
  {x | ¬IsAffineFun (lineRestrict f x i)}

/-- The rejection probability of the multilinearity test on `f`: the probability, over a uniformly
random direction `i` and a uniformly random point `x`, that the restriction of `f` to the
axis-parallel line through `x` in direction `i` is not affine. The test reads `f` on the whole
line. -/
noncomputable def multilinearityTestRejection (f : (ι → F) → F) : ℝ :=
  𝔼 i, 𝔼 x, if IsAffineFun (lineRestrict f x i) then 0 else 1

/-- The rejection probability averages, over the directions, the proportion of wrong points. -/
theorem multilinearityTestRejection_eq (f : (ι → F) → F) :
    multilinearityTestRejection f =
      𝔼 i, (#(wrongPoints f i) : ℝ) / Fintype.card (ι → F) :=
  expect_congr rfl fun _ _ => by
    simp [Fintype.expect_eq_sum_div_card, wrongPoints, Finset.natCast_card_filter, ite_not]

/-- The rejection probability is nonnegative. -/
theorem multilinearityTestRejection_nonneg (f : (ι → F) → F) :
    0 ≤ multilinearityTestRejection f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **Completeness and zero-error soundness of the multilinearity test**: it rejects with
probability zero exactly when `f` is multilinear. -/
theorem multilinearityTestRejection_eq_zero_iff {f : (ι → F) → F} :
    multilinearityTestRejection f = 0 ↔ IsMultilinear f := by
  rw [multilinearityTestRejection_eq, expect_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp only [mem_univ, true_implies, div_eq_zero_iff, Nat.cast_eq_zero, card_eq_zero,
    Fintype.card_ne_zero, or_false, wrongPoints, filter_eq_empty_iff, not_not]
  exact forall_comm

/-- **Completeness of the multilinearity test**: a multilinear function is never rejected. -/
theorem IsMultilinear.multilinearityTestRejection_eq_zero {f : (ι → F) → F}
    (hf : IsMultilinear f) : multilinearityTestRejection f = 0 :=
  multilinearityTestRejection_eq_zero_iff.mpr hf

end Test

/-! ### Quantitative soundness -/

/-- Linear interpolation of `g₁, g₂ : (Fin n → F) → F` along the first coordinate through `t₁` and
`t₂`. -/
def sliceInterpolant {n : ℕ} (t₁ t₂ : F) (g₁ g₂ : (Fin n → F) → F) (x : Fin (n + 1) → F) : F :=
  g₁ (Fin.tail x) + (x 0 - t₁) / (t₂ - t₁) * (g₂ (Fin.tail x) - g₁ (Fin.tail x))

/-- Restricting `sliceInterpolant t₁ t₂ g₁ g₂` along direction `0` gives the affine line through
`(t₁, g₁ (Fin.tail x))` and `(t₂, g₂ (Fin.tail x))` when `t₁ ≠ t₂`. -/
theorem lineRestrict_sliceInterpolant_zero {n : ℕ} (t₁ t₂ : F) (g₁ g₂ : (Fin n → F) → F)
    (x : Fin (n + 1) → F) :
    lineRestrict (sliceInterpolant t₁ t₂ g₁ g₂) x 0 = fun t =>
      g₁ (Fin.tail x) + (t - t₁) / (t₂ - t₁) * (g₂ (Fin.tail x) - g₁ (Fin.tail x)) := by
  classical
  funext t
  simp only [sliceInterpolant, lineRestrict, Fin.tail_update_zero, update_self]

/-- Interpolating two multilinear functions on `F ^ n` along the first coordinate yields a
multilinear function on `F ^ (n + 1)`. -/
theorem isMultilinear_sliceInterpolant {n : ℕ} (t₁ t₂ : F) {g₁ g₂ : (Fin n → F) → F}
    (hg₁ : IsMultilinear g₁) (hg₂ : IsMultilinear g₂) :
    IsMultilinear (sliceInterpolant t₁ t₂ g₁ g₂) := by
  classical
  intro x i
  refine Fin.cases
    (isAffineFun_iff.2 fun t => by simp only [lineRestrict_sliceInterpolant_zero]; ring)
    (fun j => by
      unfold lineRestrict
      simpa only [sliceInterpolant, lineRestrict, Fin.tail_update_succ,
        update_of_ne (Fin.succ_ne_zero j).symm] using
        (hg₁ (Fin.tail x) j).add (((hg₂ (Fin.tail x) j).sub (hg₁ (Fin.tail x) j)).const_mul
          ((x 0 - t₁) / (t₂ - t₁)))) i

section Soundness

variable [Fintype F] [DecidableEq F] {n : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The lines of `f` in direction `j.succ` are the lines of its slices `x 0 = t` in direction
`j`. -/
private theorem lineRestrict_succ (f : (Fin (n + 1) → F) → F) (x : Fin (n + 1) → F) (j : Fin n) :
    lineRestrict f x j.succ = lineRestrict (fun y => f (Fin.cons (x 0) y)) (Fin.tail x) j := by
  funext t
  simp only [lineRestrict, Fin.cons_update, Fin.cons_self_tail]

/-- The wrong points of `f` in direction `j.succ` are those of its slices `x 0 = t` in direction
`j`. -/
theorem card_wrongPoints_succ (f : (Fin (n + 1) → F) → F) (j : Fin n) :
    #(wrongPoints f j.succ) = ∑ t, #(wrongPoints (fun y => f (Fin.cons t y)) j) := by
  simpa only [wrongPoints, lineRestrict_succ] using card_filter_zero_tail
    (fun t y => ¬IsAffineFun (lineRestrict (fun y => f (Fin.cons t y)) y j))

omit [DecidableEq F] in
/-- The sum of the two smallest of `q ≥ 2` natural numbers, times `q`, is at most twice their
total. -/
private theorem exists_two_mul_le_sum (D : F → ℕ) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ Fintype.card F * (D t₁ + D t₂) ≤ 2 * ∑ t, D t := by
  classical
  obtain ⟨t₁, h₁⟩ := Finite.exists_min D
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨t₂, ht₂, h₂⟩ := exists_min_image (univ.erase t₁) D (card_pos.1 (by
    rw [card_erase_of_mem (mem_univ t₁), card_univ]
    omega))
  refine ⟨t₁, t₂, (ne_of_mem_erase ht₂).symm, ?_⟩
  have hsum : D t₁ + (Fintype.card F - 1) * D t₂ ≤ ∑ t, D t := by
    rw [← add_sum_erase _ _ (mem_univ t₁)]
    exact Nat.add_le_add_left
      (by simpa [card_erase_of_mem (mem_univ t₁)] using card_nsmul_le_sum _ D (D t₂) h₂) _
  have h12 : D t₁ ≤ D t₂ := h₁ t₂
  zify [hq.le] at hsum h12 hq ⊢
  nlinarith

/-- General slice-interpolation Hamming bound: if outside a point set `W` and slice sets `B₁`,
`B₂`, every `x` lies on an affine direction-`0` line agreeing with `f` at `x 0` and with `g₁`,
`g₂` at `t₁ ≠ t₂`, then `sliceInterpolant t₁ t₂ g₁ g₂` differs from `f` on at most
`#W + |F| * (#B₁ + #B₂)` points. -/
theorem hammingDist_sliceInterpolant_le (f : (Fin (n + 1) → F) → F) {t₁ t₂ : F} (h12 : t₁ ≠ t₂)
    (g₁ g₂ : (Fin n → F) → F)
    (W : Finset (Fin (n + 1) → F)) (B₁ B₂ : Finset (Fin n → F))
    (hline : ∀ x : Fin (n + 1) → F, x ∉ W → Fin.tail x ∉ B₁ → Fin.tail x ∉ B₂ →
      ∃ l : F → F, IsAffineFun l ∧ l (x 0) = f x ∧
        l t₁ = g₁ (Fin.tail x) ∧ l t₂ = g₂ (Fin.tail x)) :
    hammingDist f (sliceInterpolant t₁ t₂ g₁ g₂) ≤ #W + Fintype.card F * (#B₁ + #B₂) := by
  let g := sliceInterpolant t₁ t₂ g₁ g₂
  have hsub : ({x | f x ≠ g x} : Finset (Fin (n + 1) → F)) ⊆
      W ∪ ({x | Fin.tail x ∈ B₁ ∪ B₂} : Finset (Fin (n + 1) → F)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_contra! hc
    obtain ⟨l, hl, hfx, ht1, ht2⟩ := hline x hc.1 hc.2.1 hc.2.2
    have hlineEq := hl.eq_of_eq_of_eq (h := lineRestrict g x 0)
      (isAffineFun_iff.2 fun t => by simp only [g, lineRestrict_sliceInterpolant_zero]; ring) h12
      (by simp [g, lineRestrict_sliceInterpolant_zero, ht1])
      (by simp [g, lineRestrict_sliceInterpolant_zero, ht2, div_self (sub_ne_zero.mpr h12.symm)])
    exact hx (hfx.symm.trans (by simpa using congrFun hlineEq (x 0)))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (by
    rw [card_filter_zero_tail (fun _ y => y ∈ B₁ ∪ B₂), sum_const, card_univ, smul_eq_mul,
      filter_mem_eq_inter, univ_inter]
    exact Nat.mul_le_mul_left _ (card_union_le _ _)) _))

/-- **Interpolating two slices**: if `g₁` and `g₂` are multilinear functions on `F ^ n` and
`t₁ ≠ t₂`, then interpolating them in the first coordinate gives a multilinear function on
`F ^ (n + 1)` that differs from `f` only at points that are wrong in direction `0` or that lie
over a point where one of the slices `x 0 = t₁`, `x 0 = t₂` of `f` differs from `g₁`, `g₂`. This is
the interpolation step in the proof of [Babai, Fortnow, Lund, Lemma 5.11][BabaiFortnowLund1991],
for lines that are exactly affine. -/
theorem exists_isMultilinear_hammingDist_le_of_slices (f : (Fin (n + 1) → F) → F) {t₁ t₂ : F}
    (h12 : t₁ ≠ t₂) {g₁ g₂ : (Fin n → F) → F} (hg₁ : IsMultilinear g₁) (hg₂ : IsMultilinear g₂) :
    ∃ g, IsMultilinear g ∧ hammingDist f g ≤ #(wrongPoints f 0) +
      Fintype.card F * (hammingDist (fun y => f (Fin.cons t₁ y)) g₁ +
        hammingDist (fun y => f (Fin.cons t₂ y)) g₂) := by
  refine ⟨sliceInterpolant t₁ t₂ g₁ g₂, isMultilinear_sliceInterpolant t₁ t₂ hg₁ hg₂, ?_⟩
  refine hammingDist_sliceInterpolant_le f h12 g₁ g₂ (wrongPoints f 0)
    {y | f (Fin.cons t₁ y) ≠ g₁ y} {y | f (Fin.cons t₂ y) ≠ g₂ y} fun x hW h1 h2 => ?_
  simp only [wrongPoints, mem_filter, mem_univ, true_and, not_not] at hW h1 h2
  have hcons (t : F) : update x 0 t = Fin.cons t (Fin.tail x) := by
    rw [← Fin.update_cons_zero (x 0) (Fin.tail x) t, Fin.cons_self_tail]
  exact ⟨lineRestrict f x 0, hW, by simp [lineRestrict],
    by simp only [lineRestrict, hcons, h1], by simp only [lineRestrict, hcons, h2]⟩

/-- **Quantitative soundness of the multilinearity test**, with a constant exponential in the
dimension (an original bound): some multilinear `g` differs from `f` on at most
`∑ i, 2 ^ i * #(wrongPoints f i)` points of `F ^ n`. The proof interpolates multilinear
approximations of the two best slices `x 0 = t₁` and `x 0 = t₂` and inducts on the dimension.
This adapts the interpolation step in the proof of
[Babai, Fortnow, Lund, Lemma 5.11][BabaiFortnowLund1991], without their self-improvement lemma. -/
theorem exists_isMultilinear_hammingDist_le (f : (Fin n → F) → F) :
    ∃ g, IsMultilinear g ∧ hammingDist f g ≤ ∑ i : Fin n, 2 ^ (i : ℕ) * #(wrongPoints f i) := by
  induction n with
  | zero => exact ⟨f, fun _ i => i.elim0, by simp⟩
  | succ n ih =>
    choose gs hgs hdist using fun t : F => ih fun y => f (Fin.cons t y)
    obtain ⟨t₁, t₂, h12, hD⟩ :=
      exists_two_mul_le_sum fun t => hammingDist (fun y => f (Fin.cons t y)) (gs t)
    obtain ⟨g, hg, hfg⟩ := exists_isMultilinear_hammingDist_le_of_slices f h12 (hgs t₁) (hgs t₂)
    refine ⟨g, hg, hfg.trans ((Nat.add_le_add_left (hD.trans
      (Nat.mul_le_mul_left 2 (sum_le_sum fun t _ => hdist t))) _).trans_eq ?_)⟩
    rw [Fin.sum_univ_succ, sum_comm]
    simp only [card_wrongPoints_succ, mul_sum, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ, pow_succ', mul_assoc]

/-- **Quantitative soundness of the multilinearity test**, as a probability: some multilinear `g`
is within relative distance `n * 2 ^ (n - 1) * ρ` of `f`, where `ρ` is the rejection probability
of the test. The constant is exponential in the dimension; the polynomial bound of
[Babai, Fortnow, Lund, Theorem 5.13][BabaiFortnowLund1991] is
`Cslib.Code.exists_isMultilinear_hammingDist_lt`. -/
theorem exists_isMultilinear_hammingDist_div_le (f : (Fin n → F) → F) :
    ∃ g, IsMultilinear g ∧ (hammingDist f g : ℝ) / Fintype.card (Fin n → F) ≤
      n * 2 ^ (n - 1) * multilinearityTestRejection f := by
  obtain ⟨g, hg, hdist⟩ := exists_isMultilinear_hammingDist_le f
  refine ⟨g, hg, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show hammingDist f g = 0 by simpa [Finset.univ_eq_empty] using hdist]
  have hcard : (0 : ℝ) < Fintype.card (Fin n → F) := by exact_mod_cast Fintype.card_pos
  rw [multilinearityTestRejection_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← sum_div, div_le_iff₀ hcard]
  refine ((by exact_mod_cast hdist : (hammingDist f g : ℝ) ≤
      ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) * #(wrongPoints f i)).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (n := n - 1) (by norm_num) (by omega)) (by positivity))).trans_eq ?_
  rw [← mul_sum]
  field_simp

end Soundness

end Cslib.Code
