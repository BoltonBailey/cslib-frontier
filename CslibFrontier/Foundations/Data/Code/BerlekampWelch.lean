/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Polynomial.FieldDivision
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Hamming

/-!
# The Berlekamp–Welch decoder

Let `w : ι → F` be a received word that differs from the values `i ↦ p (α i)` of a polynomial `p`
of degree less than `k` at no more than `e` of the distinct points `α i`. The Berlekamp–Welch
decoder [WelchBerlekamp1986], [GuruswamiRudraSudan2019] looks for a monic
*error locator* `E` of degree `e` and a polynomial `Q` of degree less than `e + k` with
`Q (α i) = w i * E (α i)` at every point: the *key equations*
(`Cslib.Code.BerlekampWelch.IsSolution`). They have a solution, with `E` vanishing at the errors
and `Q = p * E` (`Cslib.Code.BerlekampWelch.exists_isSolution`). Without assuming a close codeword
exists, if `2 e + k ≤ n` and the points `α i` are distinct, any two solutions `(E₁, Q₁)` and
`(E₂, Q₂)` have the same rational function `Q₁ * E₂ = Q₂ * E₁`
(`Cslib.Code.BerlekampWelch.IsSolution.mul_eq_mul`, and unnormalized
`Cslib.Code.BerlekampWelch.mul_eq_mul_of_eval_eq`). When a polynomial `p` of degree less than `k`
is within distance `e` of `w` and `2 e + k ≤ n`, for every solution `Q - p * E` has degree less
than `e + k` and vanishes at the at least `n - e ≥ e + k` points without errors, so `Q = p * E`
and `p` is the quotient `Q /ₘ E` (`Cslib.Code.BerlekampWelch.IsSolution.divByMonic_eq`). The
argument needs neither monicity nor degree exactly `e`: for any `E` of degree at most `e` it gives
`Q = p * E`, and `p = Q / E` when `E ≠ 0` (`Cslib.Code.BerlekampWelch.eq_mul_of_eval_eq`,
`Cslib.Code.BerlekampWelch.div_eq_of_eval_eq`).

The decoder `Cslib.Code.berlekampWelch` takes a solution `(E, Q)`, and returns the quotient
`Q /ₘ E` after checking, as in [GuruswamiRudraSudan2019], that `E` divides `Q` and that the
values of the quotient are within distance `e` of `w`; it fails, returning `none`, when there is
no solution or a check fails. The checks make it *sound* for every received word: an output `p`
has degree less than `k`, its values are within distance `e` of `w`, and `p * E` solves the key
equations together with `E` (`Cslib.Code.degree_lt_of_berlekampWelch_eq_some`,
`Cslib.Code.hammingDist_le_of_berlekampWelch_eq_some`,
`Cslib.Code.exists_isSolution_mul_of_berlekampWelch_eq_some`). In particular, it fails on a
received word with no polynomial of degree less than `k` within distance `e`
(`Cslib.Code.berlekampWelch_eq_none_of_forall_lt_hammingDist`). With distinct points and
`2 e + k ≤ n` it is also *complete*: it returns `p` whenever the values of `p` are within distance
`e` of `w` (`Cslib.Code.berlekampWelch_eq_some`), so its outputs are exactly those polynomials
(`Cslib.Code.berlekampWelch_eq_some_iff`). Reed–Solomon codes of dimension `k` are therefore
uniquely decoded up to `(n - k) / 2` errors, the largest number below half their minimum distance
`n - k + 1`, and the decoder reports failure beyond that radius when no codeword is close.

The key equations are a system of `n` linear equations in the `2 e + k` unknown coefficients of
`E` and `Q`; in the literature they are solved by Gaussian elimination. This module proves the
correctness of the decoder only: `Cslib.Code.berlekampWelch` chooses a solution noncomputably,
and no running time is formalized.

## Main definitions

* `Cslib.Code.BerlekampWelch.IsSolution`: solutions of the key equations.
* `Cslib.Code.berlekampWelch`: the Berlekamp–Welch decoder.

## Main results

* `Cslib.Code.BerlekampWelch.exists_isSolution`: the key equations have a solution.
* `Cslib.Code.BerlekampWelch.mul_eq_mul_of_eval_eq`,
  `Cslib.Code.BerlekampWelch.IsSolution.mul_eq_mul`: unconditional ratio uniqueness
  `Q₁ * E₂ = Q₂ * E₁` when `2 e + k ≤ n`, without assuming a close codeword.
* `Cslib.Code.BerlekampWelch.IsSolution.eq_mul`,
  `Cslib.Code.BerlekampWelch.IsSolution.divByMonic_eq`: every solution yields the polynomial.
* `Cslib.Code.BerlekampWelch.eq_mul_of_eval_eq`, `Cslib.Code.BerlekampWelch.div_eq_of_eval_eq`:
  the same for unnormalized solutions, with `E` of degree at most `e`.
* `Cslib.Code.degree_lt_of_berlekampWelch_eq_some`,
  `Cslib.Code.hammingDist_le_of_berlekampWelch_eq_some`,
  `Cslib.Code.exists_isSolution_mul_of_berlekampWelch_eq_some`: soundness of the decoder.
* `Cslib.Code.berlekampWelch_eq_none_of_forall_lt_hammingDist`: the decoder fails when no
  polynomial is close.
* `Cslib.Code.berlekampWelch_eq_some`: the decoder corrects up to `e` errors when
  `2 e + k ≤ n`.
* `Cslib.Code.berlekampWelch_eq_some_iff`, `Cslib.Code.berlekampWelch_eq_none_iff`: when
  `2 e + k ≤ n`, the decoder returns exactly the polynomials within distance `e`.
* `Cslib.Code.berlekampWelch_eq_some_of_mem_reedSolomon`: unique decoding of Reed–Solomon codes.

## References

* [L. R. Welch, E. R. Berlekamp, *Error correction for algebraic block codes*][WelchBerlekamp1986]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
-/
@[expose] public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F]

namespace BerlekampWelch

/-- `(E, Q)` solves the *Berlekamp–Welch key equations* for the received word `w` with evaluation
points `α`, `e` errors and dimension `k`: the error locator `E` is monic of degree `e`, `Q` has
degree less than `e + k`, and `Q (α i) = w i * E (α i)` at every point. -/
structure IsSolution (α w : ι → F) (e k : ℕ) (E Q : F[X]) : Prop where
  /-- The error locator `E` is monic. -/
  monic : E.Monic
  /-- The error locator `E` has degree exactly `e`. -/
  natDegree_eq : E.natDegree = e
  /-- The polynomial `Q`, which stands for `p * E`, has degree less than `e + k`. -/
  degree_lt : Q.degree < (e + k : ℕ)
  /-- The key equations: `Q (α i) = w i * E (α i)` at every point. -/
  eval_eq : ∀ i, Q.eval (α i) = w i * E.eval (α i)

variable {α w : ι → F} {e k : ℕ} {p : F[X]}

/-- The quotient `Q /ₘ E` of a solution of the key equations has degree less than `k`. -/
theorem IsSolution.degree_divByMonic_lt {E Q : F[X]} (h : IsSolution α w e k E Q) :
    (Q /ₘ E).degree < k := by
  rcases eq_or_ne (Q /ₘ E) 0 with h0 | h0
  · simp [h0]
  have hlt := (natDegree_lt_iff_degree_lt fun hQ => h0 (hQ ▸ zero_divByMonic E)).2 h.degree_lt
  have hle := natDegree_le_natDegree (not_lt.1 ((divByMonic_eq_zero_iff h.monic).not.1 h0))
  rw [degree_eq_natDegree h0, natDegree_divByMonic _ h.monic, Nat.cast_lt]
  have := h.natDegree_eq
  omega

variable [Fintype ι]

/-- **Unconditional ratio uniqueness of the unnormalized key equations.** With distinct evaluation
points and `2 e + k ≤ n`, any two pairs `(E₁, Q₁)` and `(E₂, Q₂)` with `Eᵢ.natDegree ≤ e`,
`Qᵢ.degree < e + k`, and `Qᵢ (α i) = w i * Eᵢ (α i)` at every point satisfy `Q₁ * E₂ = Q₂ * E₁`,
without assuming that any codeword lies within distance `e` of `w`. -/
theorem mul_eq_mul_of_eval_eq (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    {E₁ Q₁ E₂ Q₂ : F[X]} (hE₁ : E₁.natDegree ≤ e) (hQ₁ : Q₁.degree < (e + k : ℕ))
    (heval₁ : ∀ i, Q₁.eval (α i) = w i * E₁.eval (α i)) (hE₂ : E₂.natDegree ≤ e)
    (hQ₂ : Q₂.degree < (e + k : ℕ)) (heval₂ : ∀ i, Q₂.eval (α i) = w i * E₂.eval (α i)) :
    Q₁ * E₂ = Q₂ * E₁ := by
  classical
  have hdeg : (e + k) + e = 2 * e + k := by omega
  refine sub_eq_zero.1
    (eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ.image α) ?_ fun _ hx => ?_)
  · rw [card_image_of_injective _ hα, card_univ]
    exact (degree_sub_le _ _).trans_lt <| (max_lt
      (hdeg ▸ degree_mul_lt_add_of_lt_of_le hQ₁ (degree_le_natDegree.trans (Nat.cast_le.2 hE₂)))
      (hdeg ▸ degree_mul_lt_add_of_lt_of_le hQ₂ (degree_le_natDegree.trans (Nat.cast_le.2 hE₁)))
      ).trans_le (Nat.cast_le.2 hn)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [eval_sub, eval_mul, eval_mul, heval₁ i, heval₂ i]
    ring

/-- **Unconditional ratio uniqueness of the key equations.** With distinct evaluation points and
`2 e + k ≤ n`, any two solutions `(E₁, Q₁)` and `(E₂, Q₂)` of `IsSolution` satisfy
`Q₁ * E₂ = Q₂ * E₁`, without assuming that a close codeword exists. -/
theorem IsSolution.mul_eq_mul (hα : Function.Injective α)
    (hn : 2 * e + k ≤ Fintype.card ι) {E₁ Q₁ E₂ Q₂ : F[X]}
    (h₁ : IsSolution α w e k E₁ Q₁) (h₂ : IsSolution α w e k E₂ Q₂) :
    Q₁ * E₂ = Q₂ * E₁ :=
  mul_eq_mul_of_eval_eq hα hn h₁.natDegree_eq.le h₁.degree_lt h₁.eval_eq
    h₂.natDegree_eq.le h₂.degree_lt h₂.eval_eq

variable [DecidableEq F]

/-- If the received word `w` is within distance `e` of the values of a polynomial `p` of degree
less than `k`, the key equations have a solution: `E` is the product of `X - α i` over the
points `i` where `w` is wrong, times a power of `X` that brings its degree to `e`, and
`Q = p * E`. -/
theorem exists_isSolution (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) :
    ∃ E Q, IsSolution α w e k E Q := by
  classical
  let errors : Finset ι := {i | p.eval (α i) ≠ w i}
  have hdeg : (Lagrange.nodal errors α * X ^ (e - #errors)).natDegree = e := by
    rw [Lagrange.nodal_monic.natDegree_mul (monic_X_pow _), Lagrange.natDegree_nodal,
      natDegree_X_pow]
    have : #errors ≤ e := he
    omega
  refine ⟨_, _, ⟨Lagrange.nodal_monic.mul (monic_X_pow _), hdeg,
    Nat.add_comm k e ▸ degree_mul_lt_add_of_lt_of_le hp
      (degree_le_natDegree.trans (Nat.cast_le.2 hdeg.le)), fun i => ?_⟩⟩
  by_cases hi : i ∈ errors
  · simp [eval_mul, Lagrange.eval_nodal_at_node hi]
  · simp [show p.eval (α i) = w i by simpa [errors] using hi]

/-- **Correctness of the unnormalized key equations.** With distinct points, if `2 e + k ≤ n` and
the received word `w` is within distance `e` of the values of a polynomial `p` of degree less than
`k`, then any `E` of degree at most `e` and `Q` of degree less than `e + k` with
`Q (α i) = w i * E (α i)` at every point satisfy `Q = p * E`. Neither monicity of `E` nor
`E.natDegree = e` is needed. -/
theorem eq_mul_of_eval_eq (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) {E Q : F[X]}
    (hE : E.natDegree ≤ e) (hQ : Q.degree < (e + k : ℕ))
    (heval : ∀ i, Q.eval (α i) = w i * E.eval (α i)) : Q = p * E := by
  classical
  let correct : Finset ι := {i | p.eval (α i) = w i}
  have hcorrect : #correct + hammingDist (fun i => p.eval (α i)) w = Fintype.card ι :=
    card_filter_eq_add_hammingDist _ _
  refine sub_eq_zero.1
    (eq_zero_of_degree_lt_of_eval_finset_eq_zero (correct.image α) ?_ fun _ hx => ?_)
  · rw [card_image_of_injective _ hα]
    exact (degree_sub_le _ _).trans_lt <| (max_lt hQ
      (Nat.add_comm k e ▸ degree_mul_lt_add_of_lt_of_le hp
        (degree_le_natDegree.trans (Nat.cast_le.2 hE)))).trans_le (by exact_mod_cast (by omega))
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [eval_sub, eval_mul, heval i, (mem_filter.1 hi).2, sub_self]

/-- With distinct points, if `2 e + k ≤ n` and the received word `w` is within distance `e` of the
values of a polynomial `p` of degree less than `k`, then any nonzero `E` of degree at most `e` and
`Q` of degree less than `e + k` with `Q (α i) = w i * E (α i)` at every point give `p = Q / E`. -/
theorem div_eq_of_eval_eq (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) {E Q : F[X]}
    (hE0 : E ≠ 0) (hE : E.natDegree ≤ e) (hQ : Q.degree < (e + k : ℕ))
    (heval : ∀ i, Q.eval (α i) = w i * E.eval (α i)) : Q / E = p := by
  rw [eq_mul_of_eval_eq hα hn hp he hE hQ heval, mul_div_cancel_right₀ _ hE0]

/-- **Correctness of the key equations.** With distinct points, if `2 e + k ≤ n` and the received
word `w` is within distance `e` of the values of a polynomial `p` of degree less than `k`, every
solution `(E, Q)` of the key equations has `Q = p * E`. -/
theorem IsSolution.eq_mul (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) {E Q : F[X]}
    (h : IsSolution α w e k E Q) : Q = p * E :=
  eq_mul_of_eval_eq hα hn hp he h.natDegree_eq.le h.degree_lt h.eval_eq

/-- With distinct points, if `2 e + k ≤ n` and the received word is within distance `e` of the
values of a polynomial `p` of degree less than `k`, every solution `(E, Q)` of the key equations
gives `p = Q /ₘ E`. -/
theorem IsSolution.divByMonic_eq (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) {E Q : F[X]}
    (h : IsSolution α w e k E Q) : Q /ₘ E = p := by
  rw [h.eq_mul hα hn hp he, mul_comm, mul_divByMonic_cancel_left p h.monic]

end BerlekampWelch

variable [Fintype ι] [DecidableEq F]

open BerlekampWelch Classical in
/-- The *Berlekamp–Welch decoder* for `e` errors and dimension `k` with evaluation points `α`:
for a solution `(E, Q)` of the key equations for the received word `w`, the quotient `Q /ₘ E` if
`E` divides `Q` and the values of the quotient are within distance `e` of `w`, and `none` when a
check fails or the key equations have no solution. The solution is chosen noncomputably; this
definition makes no claim about how it is found. -/
noncomputable def berlekampWelch (α : ι → F) (e k : ℕ) (w : ι → F) : Option F[X] :=
  if h : ∃ EQ : F[X] × F[X], IsSolution α w e k EQ.1 EQ.2 then
    if h.choose.1 ∣ h.choose.2 ∧
        hammingDist (fun i => (h.choose.2 /ₘ h.choose.1).eval (α i)) w ≤ e then
      some (h.choose.2 /ₘ h.choose.1)
    else none
  else none

variable {α w : ι → F} {e k : ℕ} {p : F[X]}

open BerlekampWelch in
/-- **Soundness of the Berlekamp–Welch decoder.** Whatever the received word, an output `p` of the
decoder comes with an error locator `E` such that `(E, p * E)` solves the key equations. -/
theorem exists_isSolution_mul_of_berlekampWelch_eq_some (h : berlekampWelch α e k w = some p) :
    ∃ E, IsSolution α w e k E (p * E) := by
  classical
  unfold berlekampWelch at h
  split_ifs at h with hEQ hcheck
  obtain ⟨⟨r, hr⟩, -⟩ := hcheck
  exact ⟨hEQ.choose.1, by
    simpa only [← Option.some_injective _ h, hr, mul_divByMonic_cancel_left _ hEQ.choose_spec.monic,
      mul_comm _ hEQ.choose.1] using hEQ.choose_spec⟩

/-- **Soundness of the Berlekamp–Welch decoder.** Whatever the received word, an output of the
decoder has degree less than `k`. -/
theorem degree_lt_of_berlekampWelch_eq_some (h : berlekampWelch α e k w = some p) :
    p.degree < k :=
  let ⟨E, hE⟩ := exists_isSolution_mul_of_berlekampWelch_eq_some h
  by simpa only [mul_comm p E, mul_divByMonic_cancel_left _ hE.monic] using hE.degree_divByMonic_lt

/-- **Soundness of the Berlekamp–Welch decoder.** Whatever the received word `w`, the values of an
output of the decoder are within distance `e` of `w`. -/
theorem hammingDist_le_of_berlekampWelch_eq_some (h : berlekampWelch α e k w = some p) :
    hammingDist (fun i => p.eval (α i)) w ≤ e := by
  classical
  unfold berlekampWelch at h
  split_ifs at h with _ hcheck
  exact Option.some_injective _ h ▸ hcheck.2

/-- **Failure detection.** If the values of no polynomial of degree less than `k` are within
distance `e` of the received word `w`, the Berlekamp–Welch decoder returns `none`. -/
theorem berlekampWelch_eq_none_of_forall_lt_hammingDist
    (h : ∀ p : F[X], p.degree < k → e < hammingDist (fun i => p.eval (α i)) w) :
    berlekampWelch α e k w = none :=
  Option.eq_none_iff_forall_ne_some.2 fun p hbw =>
    not_le.2 (h p (degree_lt_of_berlekampWelch_eq_some hbw))
      (hammingDist_le_of_berlekampWelch_eq_some hbw)

open BerlekampWelch in
/-- **The Berlekamp–Welch decoder corrects `e` errors** when `2 e + k ≤ n`: with distinct points,
if the received word `w` is within distance `e` of the values of a polynomial `p` of degree less
than `k`, the decoder returns `p`. -/
theorem berlekampWelch_eq_some (hα : Function.Injective α) (hn : 2 * e + k ≤ Fintype.card ι)
    (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) :
    berlekampWelch α e k w = some p := by
  classical
  have h : ∃ EQ : F[X] × F[X], IsSolution α w e k EQ.1 EQ.2 := by
    obtain ⟨E, Q, hEQ⟩ := exists_isSolution hp he
    exact ⟨(E, Q), hEQ⟩
  have hdiv := h.choose_spec.divByMonic_eq hα hn hp he
  rw [berlekampWelch, dite_eq_left h,
    ite_eq_left ⟨⟨p, by rw [h.choose_spec.eq_mul hα hn hp he, mul_comm]⟩, by rwa [hdiv]⟩, hdiv]

/-- **The outputs of the Berlekamp–Welch decoder** when `2 e + k ≤ n`: with distinct points, the
decoder returns `p` exactly when `p` has degree less than `k` and its values are within distance
`e` of the received word. -/
theorem berlekampWelch_eq_some_iff (hα : Function.Injective α)
    (hn : 2 * e + k ≤ Fintype.card ι) :
    berlekampWelch α e k w = some p ↔
      p.degree < k ∧ hammingDist (fun i => p.eval (α i)) w ≤ e :=
  ⟨fun h => ⟨degree_lt_of_berlekampWelch_eq_some h, hammingDist_le_of_berlekampWelch_eq_some h⟩,
    fun h => berlekampWelch_eq_some hα hn h.1 h.2⟩

/-- **Failures of the Berlekamp–Welch decoder** when `2 e + k ≤ n`: with distinct points, the
decoder returns `none` exactly when the values of no polynomial of degree less than `k` are within
distance `e` of the received word. -/
theorem berlekampWelch_eq_none_iff (hα : Function.Injective α)
    (hn : 2 * e + k ≤ Fintype.card ι) :
    berlekampWelch α e k w = none ↔
      ∀ p : F[X], p.degree < k → e < hammingDist (fun i => p.eval (α i)) w :=
  ⟨fun h _ hp => not_le.1 fun he =>
      Option.some_ne_none _ ((berlekampWelch_eq_some hα hn hp he).symm.trans h),
    berlekampWelch_eq_none_of_forall_lt_hammingDist⟩

/-- **Unique decoding of Reed–Solomon codes.** With distinct points, if `2 e + k ≤ n` and the
received word `w` is within distance `e` of a codeword `c` of the Reed–Solomon code of dimension
`k`, the Berlekamp–Welch decoder returns a polynomial of degree less than `k` whose values are
`c`. -/
theorem berlekampWelch_eq_some_of_mem_reedSolomon (hα : Function.Injective α)
    (hn : 2 * e + k ≤ Fintype.card ι) {c : ι → F} (hc : c ∈ reedSolomon α k)
    (he : hammingDist c w ≤ e) :
    ∃ p : F[X], p.degree < k ∧ (fun i => p.eval (α i)) = c ∧ berlekampWelch α e k w = some p := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hc
  exact ⟨p, hp, rfl, berlekampWelch_eq_some hα hn hp he⟩

/-- Unconditional ratio uniqueness without a close codeword: over `ℚ` at `n = 7, e = 3, k = 1`,
the values `w i = i / (i ^ 2 + 1)` are pairwise distinct, so no constant polynomial lies within
distance `3` (`berlekampWelch α 3 1 w = none`), yet `(X * (X ^ 2 + 1), X ^ 2)` and
`((X - 1) * (X ^ 2 + 1), X * (X - 1))` are distinct key-equation solutions whose cross-products
coincide by `BerlekampWelch.IsSolution.mul_eq_mul`. -/
private example :
    let α : Fin 7 → ℚ := fun i => (i : ℚ)
    let w : Fin 7 → ℚ := fun i => (i : ℚ) / ((i : ℚ) ^ 2 + 1)
    let E₁ : ℚ[X] := X * (X ^ 2 + 1)
    let Q₁ : ℚ[X] := X ^ 2
    let E₂ : ℚ[X] := (X - C 1) * (X ^ 2 + 1)
    let Q₂ : ℚ[X] := X * (X - C 1)
    berlekampWelch α 3 1 w = none ∧ E₁ ≠ E₂ ∧ Q₁ * E₂ = Q₂ * E₁ := by
  intro α w E₁ Q₁ E₂ Q₂
  have hpos (i : Fin 7) : (α i) ^ 2 + 1 ≠ 0 := by positivity
  have hw : Function.Injective w := fun i j hij => by
    have hmul : (i : ℚ) * ((j : ℚ) ^ 2 + 1) = (j : ℚ) * ((i : ℚ) ^ 2 + 1) :=
      (div_eq_div_iff (hpos i) (hpos j)).1 hij
    have hfac : ((i : ℚ) - j) * (1 - (i : ℚ) * j) = 0 := by
      rw [show ((i : ℚ) - j) * (1 - (i : ℚ) * j) =
        (i : ℚ) * ((j : ℚ) ^ 2 + 1) - (j : ℚ) * ((i : ℚ) ^ 2 + 1) by ring, hmul, sub_self]
    rcases mul_eq_zero.1 hfac with h | h
    · exact Fin.ext (Nat.cast_injective (sub_eq_zero.1 h))
    · have h1 : (i : ℕ) * (j : ℕ) = 1 := by exact_mod_cast (sub_eq_zero.1 h).symm
      exact Fin.ext ((Nat.eq_one_of_mul_eq_one_right h1).trans
        (Nat.eq_one_of_mul_eq_one_left h1).symm)
  have hnone : berlekampWelch α 3 1 w = none :=
    berlekampWelch_eq_none_of_forall_lt_hammingDist fun p hp => by
      have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero
        (by have := natDegree_le_pred_of_degree_lt hp; omega)
      rw [hpC]
      have hle : #{i : Fin 7 | (C (p.coeff 0)).eval (α i) = w i} ≤ 1 :=
        card_le_one.2 fun _ hi _ hj => by
          simp only [mem_filter, mem_univ, true_and, eval_C] at hi hj
          exact hw (hi.symm.trans hj)
      have := card_filter_eq_add_hammingDist (fun i => (C (p.coeff 0)).eval (α i)) w
      rw [Fintype.card_fin] at this
      omega
  have hE0 : (X ^ 2 + 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 (by decide)
  have hE0d : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
  have h₁ : BerlekampWelch.IsSolution α w 3 1 E₁ Q₁ :=
    ⟨monic_X.mul hE0, by rw [monic_X.natDegree_mul hE0, natDegree_X, hE0d],
      by rw [degree_X_pow]; decide, fun i => by
        simp only [E₁, Q₁, w, α, eval_mul, eval_add, eval_pow, eval_X, eval_one]
        rw [mul_left_comm, div_mul_cancel₀ _ (hpos i), sq]⟩
  have h₂ : BerlekampWelch.IsSolution α w 3 1 E₂ Q₂ :=
    ⟨(monic_X_sub_C 1).mul hE0,
      by rw [(monic_X_sub_C 1).natDegree_mul hE0, natDegree_X_sub_C, hE0d],
      degree_le_natDegree.trans_lt (by
        rw [monic_X.natDegree_mul (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]; decide),
      fun i => by
        simp only [E₂, Q₂, w, α, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_C]
        rw [mul_left_comm, div_mul_cancel₀ _ (hpos i), mul_comm]⟩
  exact ⟨hnone, fun h => by have := congrArg (eval 0) h; norm_num [E₁, E₂] at this,
    h₁.mul_eq_mul (by decide) (by simp) h₂⟩

end Cslib.Code
