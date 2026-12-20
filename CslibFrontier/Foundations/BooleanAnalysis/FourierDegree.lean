/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Functions of low degree: influence and Schwartz–Zippel on the cube

A real function `g` on the cube has *degree at most `d`* when `g ∈ BitString.lowDegree ℝ ι d`,
equivalently when its Fourier coefficients vanish on the sets of more than `d` coordinates
(`BitString.mem_lowDegree_iff_fourierCoeff_eq_zero`), as in
`DecisionTree.comp_eval_mem_lowDegree` and `DecisionTree.fourierCoeff_eq_zero_of_depth_lt`.

By the spectral formula for the total influence, such a function has total influence at most `d`
times its mean square (`BitString.totalInfluence_le_mul_expect_sq_of_degree`), so a Boolean
function of degree at most `d`, read as signs, has total influence at most `d`
(`BitString.totalInfluence_signVal_le_of_degree`) [O'Donnell, Chapter 3][ODonnell2014]. In degree
one, equality holds in the Poincaré inequality if and only if the function has degree at most one
(`BitString.totalInfluence_eq_expect_sub_expect_sq_iff_mem_lowDegree`), and a Boolean function has
degree at most one (equivalently, total influence equal to its variance) if and only if it is
constant or a literal `x ↦ b ^^ x i` (`BitString.mem_lowDegree_one_signVal_iff`,
`BitString.totalInfluence_signVal_eq_expect_sub_expect_sq_iff`); for balanced Boolean functions
this characterizes average sensitivity one
(`BitString.totalInfluence_signVal_eq_one_iff_of_expect_eq_zero`)
[O'Donnell, Exercise 1.19 and Proposition 2.40][ODonnell2014]
[Arora–Barak, Chapter 19, Exercise 5(b)][AroraBarak07].

**Schwartz–Zippel on the cube**: a nonzero function of degree at most `k` is nonzero on at least a
`2 ^ (-k)` fraction of the cube (`BitString.one_le_two_pow_mul_dens_ne_zero`,
`BitString.two_pow_card_le_two_pow_mul_card_ne_zero`) [O'Donnell, Chapter 3][ODonnell2014]. Take a
set `S` of the Fourier support that is maximal for inclusion. Differentiating in a coordinate of
`S` keeps `S` minus that coordinate maximal in the support of the derivative, while a derivative is
nonzero on at most twice as many points as the function (averaging over one bit); after
differentiating in every coordinate of `S`, the derivative is a nonzero constant.

## Main results

* `Cslib.BitString.totalInfluence_le_mul_expect_sq_of_degree`,
  `Cslib.BitString.totalInfluence_le_mul_expect_sq_of_fourierCoeff_eq_zero`,
  `Cslib.BitString.totalInfluence_signVal_le_of_degree`,
  `Cslib.BitString.totalInfluence_signVal_le_of_fourierCoeff_eq_zero`: the total influence is at
  most the degree times the mean square; a Boolean function has total influence at most its degree.
* `Cslib.BitString.totalInfluence_le_expect_sub_expect_sq_iff_fourierCoeff_eq_zero`,
  `Cslib.BitString.totalInfluence_eq_expect_sub_expect_sq_iff_fourierCoeff_eq_zero`,
  `Cslib.BitString.totalInfluence_le_expect_sub_expect_sq_iff_mem_lowDegree`,
  `Cslib.BitString.totalInfluence_eq_expect_sub_expect_sq_iff_mem_lowDegree`: equality in the
  Poincaré inequality holds if and only if the function has degree at most one.
* `Cslib.BitString.mem_lowDegree_one_signVal_iff`,
  `Cslib.BitString.totalInfluence_signVal_le_expect_sub_expect_sq_iff`,
  `Cslib.BitString.totalInfluence_signVal_eq_expect_sub_expect_sq_iff`,
  `Cslib.BitString.totalInfluence_signVal_le_one_iff_of_expect_eq_zero`,
  `Cslib.BitString.totalInfluence_signVal_eq_one_iff_of_expect_eq_zero`: a Boolean function of
  degree at most one (or with equality in the Poincaré inequality) is constant or a literal; a
  balanced Boolean function has average sensitivity at most one (or equal to one) if and only if it
  is a literal.
* `Cslib.BitString.dens_derivative_ne_zero_le`: a derivative is nonzero at most twice as often as
  the function.
* `Cslib.BitString.one_le_two_pow_mul_dens_ne_zero`,
  `Cslib.BitString.one_le_two_pow_mul_dens_ne_zero_of_fourierCoeff_eq_zero`,
  `Cslib.BitString.two_pow_card_le_two_pow_mul_card_ne_zero`,
  `Cslib.BitString.two_pow_card_le_two_pow_mul_card_ne_zero_of_fourierCoeff_eq_zero`:
  Schwartz–Zippel on the cube.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2007 draft)][AroraBarak07]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Total influence at most the degree times the mean square**, Fourier-coefficient form: a real
function whose Fourier coefficients vanish above degree `d` has total influence at most `d` times
its mean square. -/
theorem totalInfluence_le_mul_expect_sq_of_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ) {d : ℕ}
    (hdeg : ∀ S : Finset ι, d < #S → fourierCoeff g S = 0) :
    totalInfluence g ≤ d * 𝔼 x, g x ^ 2 := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq, mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h : #S ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [hdeg S (not_le.1 h)]

/-- **Total influence at most the degree times the mean square**: a real function of degree at most
`d` has total influence at most `d` times its mean square. -/
theorem totalInfluence_le_mul_expect_sq_of_degree (g : (ι → Bool) → ℝ) {d : ℕ}
    (hdeg : g ∈ lowDegree ℝ ι d) :
    totalInfluence g ≤ d * 𝔼 x, g x ^ 2 :=
  totalInfluence_le_mul_expect_sq_of_fourierCoeff_eq_zero g
    (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg)

/-- **Total influence at most the degree**, Fourier-coefficient form: a Boolean function whose
Fourier coefficients, read as signs, vanish above degree `d` has total influence at most `d`
[O'Donnell, Chapter 3][ODonnell2014]. -/
theorem totalInfluence_signVal_le_of_fourierCoeff_eq_zero (f : (ι → Bool) → Bool) {d : ℕ}
    (hdeg : ∀ S : Finset ι, d < #S → fourierCoeff (fun x => signVal (f x)) S = 0) :
    totalInfluence (fun x => signVal (f x)) ≤ d := by
  have h := totalInfluence_le_mul_expect_sq_of_fourierCoeff_eq_zero _ hdeg
  rwa [expect_sq_eq_sum_fourierCoeff_sq, sum_fourierCoeff_sq_signVal, mul_one] at h

/-- **Total influence at most the degree**: a Boolean function of degree at most `d`, read as
signs, has total influence at most `d` [O'Donnell, Chapter 3][ODonnell2014]. -/
theorem totalInfluence_signVal_le_of_degree (f : (ι → Bool) → Bool) {d : ℕ}
    (hdeg : (fun x => signVal (f x)) ∈ lowDegree ℝ ι d) :
    totalInfluence (fun x => signVal (f x)) ≤ d :=
  totalInfluence_signVal_le_of_fourierCoeff_eq_zero f
    (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg)

/-- **A derivative is nonzero at most twice as often as the function**: the density of the points
where the derivative of `h` in `i` is nonzero is at most twice the density of the points where `h`
is nonzero. -/
theorem dens_derivative_ne_zero_le (h : (ι → Bool) → ℝ) (i : ι) :
    (dens {x | derivative i h x ≠ 0} : ℝ) ≤ 2 * (dens {x | h x ≠ 0} : ℝ) := by
  rw [← Fintype.expect_boole, ← Fintype.expect_boole,
    ← expect_update_false_add_update_true (fun x => if h x ≠ 0 then (1 : ℝ) else 0) i]
  refine expect_le_expect fun x _ => ?_
  by_cases ha : h (update x i false) = 0 <;> by_cases hb : h (update x i true) = 0
  · simp [derivative, ha, hb]
  all_goals simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> norm_num

/-- **Schwartz–Zippel on the cube**, counting and Fourier-coefficient form: a nonzero real function
whose Fourier coefficients vanish above degree `k` on `n` coordinates is nonzero on at least
`2 ^ (n - k)` points of the cube. -/
theorem two_pow_card_le_two_pow_mul_card_ne_zero_of_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ)
    {k : ℕ} (hdeg : ∀ S : Finset ι, k < #S → fourierCoeff g S = 0) (hg : g ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * #{x | g x ≠ 0} := by
  have hmax : ∃ S : Finset ι, #S ≤ k ∧ fourierCoeff g S ≠ 0 ∧
      ∀ T, S ⊂ T → fourierCoeff g T = 0 := by
    by_cases h0 : totalDegree g = 0
    · have hT : ∀ T, ∅ ⊂ T → fourierCoeff g T = 0 := fun T hT =>
        totalDegree_le_iff_fourierCoeff_eq_zero.1 h0.le T (by simpa [card_pos] using hT)
      exact ⟨∅, Nat.zero_le k,
        fun h => hg (funext fun x => (apply_eq_fourierCoeff_empty_of_maximal hT x).trans h), hT⟩
    · obtain ⟨S, hSc, hS⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero h0
      exact ⟨S, hSc ▸ totalDegree_le_iff_fourierCoeff_eq_zero.2 hdeg, hS, fun T hT =>
        by_contra fun h =>
          (card_lt_card hT).not_ge (hSc ▸ card_le_totalDegree_of_fourierCoeff_ne_zero h)⟩
  obtain ⟨S, hSk, hS, hT⟩ := hmax
  have hsurj : Set.SurjOn (fun (y : ι → Bool) (i : ↑Sᶜ) => y i)
      (↑({x | g x ≠ 0} : Finset (ι → Bool)) : Set (ι → Bool))
      (↑(univ : Finset (↑Sᶜ → Bool))) := fun z _ => by
    obtain ⟨y, hy, hgy⟩ := exists_ne_zero_on_face_of_fourierCoeff_maximal S g hS hT
      fun i => if hi : i ∈ Sᶜ then z ⟨i, hi⟩ else false
    exact ⟨y, by simpa using hgy, funext fun ⟨i, hi⟩ => by simp [hy i (mem_compl.1 hi), hi]⟩
  have hcard := card_le_card_of_surjOn _ hsurj
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  calc 2 ^ Fintype.card ι = 2 ^ #S * 2 ^ #Sᶜ := by rw [← pow_add, card_add_card_compl]
    _ ≤ 2 ^ k * #{x | g x ≠ 0} := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hSk) hcard

/-- **Schwartz–Zippel on the cube**, counting form: a nonzero real function of degree at most `k`
on `n` coordinates is nonzero on at least `2 ^ (n - k)` points of the cube. -/
theorem two_pow_card_le_two_pow_mul_card_ne_zero (g : (ι → Bool) → ℝ) {k : ℕ}
    (hdeg : g ∈ lowDegree ℝ ι k) (hg : g ≠ 0) :
    2 ^ Fintype.card ι ≤ 2 ^ k * #{x | g x ≠ 0} :=
  two_pow_card_le_two_pow_mul_card_ne_zero_of_fourierCoeff_eq_zero g
    (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg) hg

/-- **Schwartz–Zippel on the cube**, Fourier-coefficient form: a nonzero real function whose
Fourier coefficients vanish above degree `k` is nonzero on at least a `2 ^ (-k)` fraction of the
cube. -/
theorem one_le_two_pow_mul_dens_ne_zero_of_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ) {k : ℕ}
    (hdeg : ∀ S : Finset ι, k < #S → fourierCoeff g S = 0) (hg : g ≠ 0) :
    1 ≤ 2 ^ k * (dens {x | g x ≠ 0} : ℝ) := by
  rw [nnratCast_dens, Fintype.card_fun, Fintype.card_bool, mul_div_assoc',
    le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast two_pow_card_le_two_pow_mul_card_ne_zero_of_fourierCoeff_eq_zero g hdeg hg

/-- **Schwartz–Zippel on the cube**: a nonzero real function of degree at most `k` is nonzero on at
least a `2 ^ (-k)` fraction of the cube. -/
theorem one_le_two_pow_mul_dens_ne_zero (g : (ι → Bool) → ℝ) {k : ℕ}
    (hdeg : g ∈ lowDegree ℝ ι k) (hg : g ≠ 0) :
    1 ≤ 2 ^ k * (dens {x | g x ≠ 0} : ℝ) :=
  one_le_two_pow_mul_dens_ne_zero_of_fourierCoeff_eq_zero g
    (mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg) hg

/-! ### Equality in the Poincaré inequality and degree-one Boolean functions -/

/-- Two bits agree if and only if their real signs agree. -/
private theorem signVal_eq_iff (a b : Bool) : signVal a = signVal b ↔ a = b := by
  cases a <;> cases b <;> norm_num

/-- **Equality in the Poincaré inequality**, Fourier-coefficient form: the total influence equals
the variance if and only if the Fourier coefficients vanish above degree one
[O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_eq_expect_sub_expect_sq_iff_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ) :
    totalInfluence g = 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ↔
      ∀ S : Finset ι, 1 < #S → fourierCoeff g S = 0 := by
  rw [eq_comm, expect_sub_expect_sq_eq_sum_fourierCoeff_sq,
    totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sum_filter, sum_eq_sum_iff_of_le]
  · refine ⟨fun h S hS => ?_, fun hdeg S _ => ?_⟩
    · have hS' := h S (mem_univ S)
      rw [ite_eq_left (card_pos.1 (by omega)).ne_empty] at hS'
      exact sq_eq_zero_iff.1 (by nlinarith [show (1 : ℝ) < #S by exact_mod_cast hS])
    · by_cases h1 : 1 < #S
      · simp [hdeg S h1]
      · rcases eq_or_ne S ∅ with rfl | hS
        · simp
        · simp [hS, le_antisymm (not_lt.1 h1) (card_pos.2 (ne_empty_iff_nonempty.1 hS))]
  · intro S _
    split_ifs with hS
    · exact le_mul_of_one_le_left (sq_nonneg _)
        (Nat.one_le_cast.2 (card_pos.2 (ne_empty_iff_nonempty.1 hS)))
    · positivity

/-- **Equality in the Poincaré inequality**, inequality and Fourier-coefficient form: the total
influence is at most the variance if and only if the Fourier coefficients vanish above degree one
[O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_le_expect_sub_expect_sq_iff_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ) :
    totalInfluence g ≤ 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ↔
      ∀ S : Finset ι, 1 < #S → fourierCoeff g S = 0 := by
  rw [← totalInfluence_eq_expect_sub_expect_sq_iff_fourierCoeff_eq_zero, le_antisymm_iff,
    and_iff_left (expect_sub_expect_sq_le_totalInfluence g)]

/-- **Equality in the Poincaré inequality**: a real function has total influence equal to its
variance if and only if it has degree at most one [O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_eq_expect_sub_expect_sq_iff_mem_lowDegree (g : (ι → Bool) → ℝ) :
    totalInfluence g = 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ↔ g ∈ lowDegree ℝ ι 1 := by
  rw [totalInfluence_eq_expect_sub_expect_sq_iff_fourierCoeff_eq_zero,
    mem_lowDegree_iff_fourierCoeff_eq_zero]

/-- **Equality in the Poincaré inequality**, inequality form: a real function has total influence
at most its variance if and only if it has degree at most one
[O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_le_expect_sub_expect_sq_iff_mem_lowDegree (g : (ι → Bool) → ℝ) :
    totalInfluence g ≤ 𝔼 x, (g x - 𝔼 y, g y) ^ 2 ↔ g ∈ lowDegree ℝ ι 1 := by
  rw [totalInfluence_le_expect_sub_expect_sq_iff_fourierCoeff_eq_zero,
    mem_lowDegree_iff_fourierCoeff_eq_zero]

/-- For a function whose Fourier coefficients vanish above degree one, the derivative in `i` is the
constant `fourierCoeff g {i}`. -/
theorem derivative_eq_fourierCoeff_singleton_of_fourierCoeff_eq_zero (g : (ι → Bool) → ℝ)
    (hdeg : ∀ S : Finset ι, 1 < #S → fourierCoeff g S = 0) (i : ι) (x : ι → Bool) :
    derivative i g x = fourierCoeff g {i} := by
  rw [derivative_eq_sum, sum_eq_single {i} (fun S hS hSi => by
    rw [hdeg S (card_singleton i ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨singleton_subset_iff.2 (mem_filter.1 hS).2, hSi.symm⟩)), zero_mul]) (by simp)]
  simp

/-- If a Boolean function read as signs has squared Fourier coefficient `1` on `S`, then all its
other Fourier coefficients vanish. -/
theorem fourierCoeff_signVal_eq_zero_of_sq_eq_one (f : (ι → Bool) → Bool) {S T : Finset ι}
    (hS : fourierCoeff (fun x => signVal (f x)) S ^ 2 = 1) (hTS : T ≠ S) :
    fourierCoeff (fun x => signVal (f x)) T = 0 := by
  have h := (add_le_sum (f := fun U => fourierCoeff (fun x => signVal (f x)) U ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ S) (mem_univ T) hTS.symm).trans_eq
    (sum_fourierCoeff_sq_signVal f)
  nlinarith

/-- If a Boolean function read as signs has squared Fourier coefficient `1` on `{i}`, then it is the
literal `x ↦ f 0 ^^ x i`. -/
theorem eq_xor_of_fourierCoeff_signVal_singleton_sq_eq_one (f : (ι → Bool) → Bool) {i : ι}
    (hi : fourierCoeff (fun x => signVal (f x)) {i} ^ 2 = 1) (x : ι → Bool) :
    f x = (f 0 ^^ x i) := by
  have hval (y : ι → Bool) :
      signVal (f y) = fourierCoeff (fun x => signVal (f x)) {i} * signVal (y i) := by
    rw [← sum_fourierCoeff_mul_chi (fun x => signVal (f x)) y,
      sum_eq_single {i} (fun T _ hT => by
        rw [fourierCoeff_signVal_eq_zero_of_sq_eq_one f hi hT, zero_mul]) (by simp),
      chi_singleton]
  have h0 : signVal (f 0) = fourierCoeff (fun x => signVal (f x)) {i} := by
    simpa [show (0 : Bool) = false from rfl] using hval 0
  exact (signVal_eq_iff _ _).1 (by rw [hval x, ← h0, signVal_xor])

/-- **Boolean functions of degree at most one are constants or literals**, Fourier-coefficient
form: the Fourier coefficients of `signVal ∘ f` vanish above degree one if and only if `f` is
constant or a literal `x ↦ b ^^ x i` [O'Donnell, Exercise 1.19][ODonnell2014]. -/
theorem fourierCoeff_signVal_eq_zero_iff_eq_const_or_exists_eq_xor (f : (ι → Bool) → Bool) :
    (∀ S : Finset ι, 1 < #S → fourierCoeff (fun x => signVal (f x)) S = 0) ↔
      (∃ b, f = Function.const _ b) ∨ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  refine ⟨fun hdeg => ?_, ?_⟩
  · by_cases hall : ∀ i : ι, fourierCoeff F {i} = 0
    · have h0 : ∀ T, ∅ ⊂ T → fourierCoeff F T = 0 := fun T hT => by
        rcases le_or_gt #T 1 with h1 | h1
        · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 (empty_ssubset.1 hT)))
          exact hall i
        · exact hdeg T h1
      exact Or.inl ⟨f 0, funext fun x => (signVal_eq_iff _ _).1 <|
        (apply_eq_fourierCoeff_empty_of_maximal h0 x).trans
          (apply_eq_fourierCoeff_empty_of_maximal h0 0).symm⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have hsq : fourierCoeff F {i} ^ 2 = |fourierCoeff F {i}| := by
        rw [← derivative_eq_fourierCoeff_singleton_of_fourierCoeff_eq_zero F hdeg i 0,
          sq_derivative_signVal]
      refine Or.inr ⟨i, f 0, funext (eq_xor_of_fourierCoeff_signVal_singleton_sq_eq_one f ?_)⟩
      nlinarith [sq_abs (fourierCoeff F {i}), abs_pos.2 hi]
  · rintro (⟨b, rfl⟩ | ⟨i, b, rfl⟩) S hS
    · dsimp only [F, Function.const_apply]
      rw [fourierCoeff_const, ite_eq_right (card_pos.1 (lt_trans zero_lt_one hS)).ne_empty]
    · dsimp only [F]
      rw [fourierCoeff_signVal_xor, ite_eq_right fun h => absurd (h ▸ hS) (by simp)]

omit [Fintype ι] [DecidableEq ι] in
/-- **Boolean functions of degree at most one are constants or literals**: `signVal ∘ f` has degree
at most one if and only if `f` is constant or a literal `x ↦ b ^^ x i`
[O'Donnell, Exercise 1.19][ODonnell2014]. -/
theorem mem_lowDegree_one_signVal_iff [Finite ι] (f : (ι → Bool) → Bool) :
    (fun x => signVal (f x)) ∈ lowDegree ℝ ι 1 ↔
      (∃ b, f = Function.const _ b) ∨ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  classical
  cases nonempty_fintype ι
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero,
    fourierCoeff_signVal_eq_zero_iff_eq_const_or_exists_eq_xor]

/-- **Equality in the Poincaré inequality for Boolean functions**: a Boolean function read as signs
has total influence equal to its variance if and only if it is constant or a literal
`x ↦ b ^^ x i` [O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_signVal_eq_expect_sub_expect_sq_iff (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) =
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ↔
      (∃ b, f = Function.const _ b) ∨ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  rw [totalInfluence_eq_expect_sub_expect_sq_iff_fourierCoeff_eq_zero,
    fourierCoeff_signVal_eq_zero_iff_eq_const_or_exists_eq_xor]

/-- **Equality in the Poincaré inequality for Boolean functions**, inequality form: a Boolean
function read as signs has total influence at most its variance if and only if it is constant or a
literal `x ↦ b ^^ x i` [O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_signVal_le_expect_sub_expect_sq_iff (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) ≤
      𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ↔
      (∃ b, f = Function.const _ b) ∨ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  rw [totalInfluence_le_expect_sub_expect_sq_iff_fourierCoeff_eq_zero,
    fourierCoeff_signVal_eq_zero_iff_eq_const_or_exists_eq_xor]

/-- **Balanced Boolean functions have variance one**. -/
theorem expect_sub_expect_sq_signVal_of_expect_eq_zero {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 = 1 := by
  simp only [hbal, sub_zero, sq, signVal_mul_self, expect_const univ_nonempty]

/-- **Balanced Boolean functions of average sensitivity one are literals**: for a balanced Boolean
function (`𝔼 x, signVal (f x) = 0`), the total influence (average sensitivity) equals one if and
only if the function is a literal `x ↦ b ^^ x i`
[Arora–Barak, Chapter 19, Exercise 5(b)][AroraBarak07]
[O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_signVal_eq_one_iff_of_expect_eq_zero {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) :
    totalInfluence (fun x => signVal (f x)) = 1 ↔ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  rw [← expect_sub_expect_sq_signVal_of_expect_eq_zero hbal,
    totalInfluence_signVal_eq_expect_sub_expect_sq_iff]
  refine or_iff_right fun ⟨b, hb⟩ => ?_
  simp only [hb, Function.const_apply, expect_const univ_nonempty] at hbal
  cases b <;> norm_num at hbal

/-- **Balanced Boolean functions of average sensitivity at most one are literals**: for a balanced
Boolean function (`𝔼 x, signVal (f x) = 0`), the total influence (average sensitivity) is at most
one if and only if the function is a literal `x ↦ b ^^ x i`
[Arora–Barak, Chapter 19, Exercise 5(b)][AroraBarak07]
[O'Donnell, Proposition 2.40][ODonnell2014]. -/
theorem totalInfluence_signVal_le_one_iff_of_expect_eq_zero {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) :
    totalInfluence (fun x => signVal (f x)) ≤ 1 ↔ ∃ (i : ι) (b : Bool), f = fun x => b ^^ x i := by
  rw [← totalInfluence_signVal_eq_one_iff_of_expect_eq_zero hbal, le_antisymm_iff,
    and_iff_left (expect_sub_expect_sq_signVal_of_expect_eq_zero hbal ▸
      expect_sub_expect_sq_le_totalInfluence _)]

end Cslib.BitString
