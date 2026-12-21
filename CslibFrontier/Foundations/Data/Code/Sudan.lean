/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.Data.Code.SudanInterpolant
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Tactic.NatDegree

/-!
# Sudan's list decoder for Reed–Solomon codes

Let `w : ι → F` be a received word and let `α` be distinct evaluation points. Sudan's algorithm
[Sudan1997], [GuruswamiRudraSudan2019] lists the polynomials `P` of degree less than `k` whose
values agree with `w` at more than `D` points, for a parameter `D`. It interpolates: it finds a
nonzero bivariate polynomial `Q(X, Y)` of `(1, k - 1)`-weighted degree at most `D` that vanishes at
the `n` points `(α i, w i)` (`Cslib.Code.Sudan.IsInterpolant`, `Cslib.Code.Sudan.interpolant`). If
`P` has degree less than `k`, then `Q(X, P(X))` has degree at most `D` and vanishes at every point
where `P` agrees with `w`; when there are more than `D` of them it is zero, so `Y - P(X)` divides
`Q(X, Y)` (`Cslib.Code.Sudan.IsInterpolant.X_sub_C_dvd`): `P` is a root of `Q` viewed as a
polynomial in `Y` over `F[X]`. The number of such roots is at most the `Y`-degree of `Q`, which is
at most `D / (k - 1)` for `k ≥ 2`.

The `noncomputable` decoder specification `Cslib.Code.sudan` takes the roots `P` (via
`Polynomial.roots`) of the `noncomputable` least-`Y`-degree interpolant specification
`Cslib.Code.Sudan.interpolant α w (k - 1) D` that have degree less than `k` and agree with `w` at
more than `D` points. Because `Cslib.Code.Sudan.interpolant` searches `Y`-degrees up to
`D / (k - 1)`, completeness (`Cslib.Code.mem_sudan_iff`) requires positive weight `k - 1 ≥ 1`, that
is `k ≥ 2`: with distinct points, `k ≥ 2` and more than `n` monomials, its list consists of
exactly those polynomials (`Cslib.Code.mem_sudan_iff`), while soundness
(`Cslib.Code.degree_lt_and_lt_card_of_mem_sudan`) and the list-size bound `L * (k - 1) ≤ D`
(`Cslib.Code.card_sudan_mul_le`) hold for all `k`. For `k ≥ 2` and
`2 * (k - 1) * n < (D + 1) * (D + 2)`, this list decodes the Reed–Solomon code of dimension `k`
from agreement `D + 1 ≈ √(2 * (k - 1) * n)` (`Cslib.Code.mem_sudan_iff_of_lt`), and at most
`D / (k - 1)` codewords have that agreement with any word
(`Cslib.Code.ncard_sep_reedSolomon_mul_le`). Unique decoding needs agreement `(n + k) / 2`, so this
goes beyond half the minimum distance when the rate `k / n` is small: asymptotically, below
`3 - 2 * √2 ≈ 0.17`.

This module proves algebraic correctness and list-size bounds for a `noncomputable` mathematical
specification of Sudan's decoder only: `Cslib.Code.sudan` combines the `noncomputable` interpolant
specification `Cslib.Code.Sudan.interpolant` (via `Cslib.Code.Sudan.minDegPoly`) with
noncomputable root extraction (`Polynomial.roots`). Executable interpolation, root finding, and
running-time bounds are open in #13700.

## Main definitions

* `Cslib.Code.sudan`: `noncomputable` mathematical specification of Sudan's list decoder, built
  from `Cslib.Code.Sudan.interpolant` (`Sudan.minDegPoly`) and `Polynomial.roots` (executable root
  finding and running-time bounds are open in #13700).

## Main results

* `Cslib.Code.degree_lt_and_lt_card_of_mem_sudan`: soundness of the listed polynomials.
* `Cslib.Code.mem_sudan_iff`, `Cslib.Code.mem_sudan_iff_of_lt`: the decoder lists exactly the
  polynomials with large agreement.
* `Cslib.Code.card_sudan_mul_le`: the decoder lists at most `D / (k - 1)` polynomials.
* `Cslib.Code.exists_mem_sudan_of_mem_reedSolomon`: list decoding of Reed–Solomon codes.
* `Cslib.Code.ncard_sep_reedSolomon_mul_le`: few Reed–Solomon codewords have large agreement with
  a word.
* `Cslib.Code.card_mul_le_two_mul_of_natDegree_le`,
  `Cslib.Code.ncard_sep_natDegree_le_mul_le_two_mul`,
  `Cslib.Code.ncard_sep_natDegree_le_le_two_div`,
  `Cslib.Code.ncard_sep_natDegree_le_eval_le_two_div`: Johnson list-size bounds `2 * |ι| / a` and
  `2 / ε` for degree-bounded polynomials ([Arora and Barak][AroraBarak07], Chapter 17, Exercise 9).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
-/

@[expose] public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- `noncomputable` mathematical specification of *Sudan's list decoder* for dimension `k` and
weighted degree `D` with evaluation points `α`: the roots `P` (via `Polynomial.roots`) of the
`noncomputable` least-`Y`-degree Sudan interpolant specification `Sudan.interpolant α w (k - 1) D`
(defined via `Sudan.minDegPoly`) for the received word `w`, as a polynomial in `Y`, that have
degree less than `k` and agree with `w` at more than `D` points. Completeness (`mem_sudan_iff`)
assumes `k ≥ 2` so that the weight `k - 1` is positive; executable root finding and running-time
bounds are open in #13700. -/
noncomputable def sudan (α w : ι → F) (k D : ℕ) : Finset F[X] :=
  {P ∈ (Sudan.interpolant α w (k - 1) D).roots.toFinset |
    P.degree < k ∧ D < #{i | P.eval (α i) = w i}}

variable {α w : ι → F} {k D : ℕ} {P : F[X]}

/-- Every polynomial listed by Sudan's decoder has degree less than `k` and agrees with the
received word at more than `D` points. -/
theorem degree_lt_and_lt_card_of_mem_sudan (h : P ∈ sudan α w k D) :
    P.degree < k ∧ D < #{i | P.eval (α i) = w i} :=
  (mem_filter.1 h).2

/-- **The size of the list.** Sudan's decoder lists `L` polynomials with `L * (k - 1) ≤ D`: at most
`D / (k - 1)` of them for `k ≥ 2`. -/
theorem card_sudan_mul_le : #(sudan α w k D) * (k - 1) ≤ D :=
  (Nat.mul_le_mul_right _ <|
    (card_filter_le _ _).trans <| (Multiset.toFinset_card_le _).trans (card_roots' _)).trans
    (Sudan.weightedDegreeLE_interpolant α w (k - 1) D).natDegree_mul_le

/-- **Sudan's list decoder lists the polynomials with large agreement.** With distinct points,
`k ≥ 2` and more than `n` monomials of `(1, k - 1)`-weighted degree at most `D`, Sudan's decoder
lists exactly the polynomials of degree less than `k` that agree with the received word at more than
`D` points. -/
theorem mem_sudan_iff (hα : Function.Injective α) (hk : 2 ≤ k)
    (hn : Fintype.card ι < #(Sudan.monomials (k - 1) D)) :
    P ∈ sudan α w k D ↔ P.degree < k ∧ D < #{i | P.eval (α i) = w i} :=
  ⟨degree_lt_and_lt_card_of_mem_sudan, fun ⟨hP1, hP2⟩ =>
    mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Sudan.isInterpolant_interpolant α w (by omega) hn).mem_roots hα (by nat_degree) hP2),
      hP1, hP2⟩⟩

/-- **Algebraic correctness of Sudan's list-decoding specification** (after [Sudan1997]). With
distinct points, `k ≥ 2` and `2 * (k - 1) * n < (D + 1) * (D + 2)`, the `noncomputable`
specification `sudan` lists exactly the polynomials of degree less than `k` that agree with the
received word at more than `D` points; by `card_sudan_mul_le` there are at most `D / (k - 1)` of
them. This proves algebraic correctness only; executable root finding and running-time bounds are
open in #13700. -/
theorem mem_sudan_iff_of_lt (hα : Function.Injective α) (hk : 2 ≤ k)
    (hn : 2 * (k - 1) * Fintype.card ι < (D + 1) * (D + 2)) :
    P ∈ sudan α w k D ↔ P.degree < k ∧ D < #{i | P.eval (α i) = w i} :=
  mem_sudan_iff hα hk <| Nat.lt_of_mul_lt_mul_left <|
    hn.trans_le (Sudan.add_one_mul_add_two_le_two_mul_mul_card_monomials (w := k - 1) (by omega) D)

/-- **List decoding of Reed–Solomon codes.** With distinct points, `k ≥ 2` and
`2 * (k - 1) * n < (D + 1) * (D + 2)`, every codeword of the Reed–Solomon code of dimension `k`
that agrees with the received word at more than `D` points is the list of values of a polynomial
listed by Sudan's decoder. -/
theorem exists_mem_sudan_of_mem_reedSolomon (hα : Function.Injective α) (hk : 2 ≤ k)
    (hn : 2 * (k - 1) * Fintype.card ι < (D + 1) * (D + 2)) {c : ι → F}
    (hc : c ∈ reedSolomon α k) (hagree : D < #{i | c i = w i}) :
    ∃ P ∈ sudan α w k D, (fun i => P.eval (α i)) = c := by
  obtain ⟨P, hP, rfl⟩ := mem_reedSolomon.1 hc
  exact ⟨P, (mem_sudan_iff_of_lt hα hk hn).2 ⟨hP, hagree⟩, rfl⟩

/-- **List size for Reed–Solomon codes.** With distinct points, `k ≥ 2` and
`2 * (k - 1) * n < (D + 1) * (D + 2)`, the number `L` of codewords of the Reed–Solomon code of
dimension `k` that agree with a word at more than `D` points satisfies `L * (k - 1) ≤ D`. -/
theorem ncard_sep_reedSolomon_mul_le (hα : Function.Injective α) (hk : 2 ≤ k)
    (hn : 2 * (k - 1) * Fintype.card ι < (D + 1) * (D + 2)) (w : ι → F) :
    {c ∈ (reedSolomon α k : Set (ι → F)) | D < #{i | c i = w i}}.ncard * (k - 1) ≤ D :=
  (Nat.mul_le_mul_right _ <|
    (Set.ncard_le_ncard
      (s := {c ∈ (reedSolomon α k : Set (ι → F)) | D < #{i | c i = w i}})
      (t := (fun P : F[X] => fun i => P.eval (α i)) '' (sudan α w k D : Set F[X]))
      (fun _ hc =>
        let ⟨P, hP, hPc⟩ := exists_mem_sudan_of_mem_reedSolomon hα hk hn hc.1 hc.2
        ⟨P, hP, hPc⟩) ((sudan α w k D).finite_toSet.image _)).trans <|
    (Set.ncard_image_le (sudan α w k D).finite_toSet).trans_eq (Set.ncard_coe_finset _)).trans
    (card_sudan_mul_le (α := α) (w := w))

/-! ### Johnson list-size bounds for degree-bounded polynomials -/

private theorem card_inter_filter_eval_eq_le [DecidableEq ι] (hα : Function.Injective α)
    (w : ι → F) {d : ℕ} {P Q : F[X]} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hne : P ≠ Q) :
    #(({i | P.eval (α i) = w i} : Finset ι) ∩ ({i | Q.eval (α i) = w i} : Finset ι)) ≤ d :=
  (card_le_card fun _ hi => by
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1.trans hi.2.symm).trans (card_filter_eval_eq_eval_le hα hP hQ hne)

/-- **The Johnson bound for degree-bounded polynomials**, in agreement form: if each `P ∈ L` has
`natDegree ≤ d` and agrees with `w` at `a` or more of the distinct points `α i`, then
`#L * (a ^ 2 - |ι| * d) ≤ |ι| * (a - d)`. -/
theorem card_mul_sub_le_of_natDegree_le (hα : Function.Injective α) (L : Finset F[X])
    (w : ι → F) {d a : ℕ} (hdeg : ∀ P ∈ L, P.natDegree ≤ d)
    (hagree : ∀ P ∈ L, a ≤ #{i | P.eval (α i) = w i}) :
    #L * (a ^ 2 - Fintype.card ι * d) ≤ Fintype.card ι * (a - d) := by
  classical
  exact card_mul_sub_le_of_le_card_of_card_inter_le L
    (fun P => {i | P.eval (α i) = w i}) hagree fun P hP Q hQ hne =>
      card_inter_filter_eval_eq_le hα w (hdeg P hP) (hdeg Q hQ) hne

/-- **The Johnson bound for degree-bounded polynomials, `2 * |ι| / a` form**: if each `P ∈ L` has
`natDegree ≤ d` and agrees with `w` at `a` or more of the distinct points `α i`, and
`2 * |ι| * d ≤ a ^ 2`, then `#L * a ≤ 2 * |ι|`. -/
theorem card_mul_le_two_mul_of_natDegree_le (hα : Function.Injective α) (L : Finset F[X])
    (w : ι → F) {d a : ℕ} (hdeg : ∀ P ∈ L, P.natDegree ≤ d)
    (hagree : ∀ P ∈ L, a ≤ #{i | P.eval (α i) = w i}) (h : 2 * Fintype.card ι * d ≤ a ^ 2) :
    #L * a ≤ 2 * Fintype.card ι := by
  classical
  exact card_mul_le_two_mul_of_le_card_of_card_inter_le L
    (fun P => {i | P.eval (α i) = w i}) hagree (fun P hP Q hQ hne =>
      card_inter_filter_eval_eq_le hα w (hdeg P hP) (hdeg Q hQ) hne) h

/-- Over any field `F`, when `d < a` and `α` is injective, only finitely many polynomials of
`natDegree ≤ d` agree with `w` at `a` or more points: each such polynomial is determined by its
agreement set `{i | P.eval (α i) = w i}`. -/
theorem finite_sep_natDegree_le (hα : Function.Injective α) (w : ι → F) {d a : ℕ} (hda : d < a) :
    {P : F[X] | P.natDegree ≤ d ∧ a ≤ #{i | P.eval (α i) = w i}}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun P : F[X] => ({i | P.eval (α i) = w i} : Finset ι))
    (fun _ _ => Set.mem_univ _) (fun P hP Q hQ hPQ => by_contra fun hne => ?_) Set.finite_univ
  have hinter := card_inter_filter_eval_eq_le hα w hP.1 hQ.1 hne
  change ({i | P.eval (α i) = w i} : Finset ι) = ({i | Q.eval (α i) = w i} : Finset ι) at hPQ
  rw [← hPQ, inter_self] at hinter
  exact not_le.2 (hda.trans_le hP.2) hinter

/-- **The Johnson bound for the set of degree-bounded polynomials**, `2 * |ι| / a` form: if
`2 * |ι| * d < a ^ 2` (or `d < a` and `2 * |ι| * d ≤ a ^ 2`), the number `L` of polynomials of
`natDegree ≤ d` that agree with `w` at `a` or more of the distinct points `α i` satisfies
`L * a ≤ 2 * |ι|`. -/
theorem ncard_sep_natDegree_le_mul_le_two_mul (hα : Function.Injective α) (w : ι → F) {d a : ℕ}
    (hda : d < a) (h : 2 * Fintype.card ι * d ≤ a ^ 2) :
    {P : F[X] | P.natDegree ≤ d ∧ a ≤ #{i | P.eval (α i) = w i}}.ncard * a ≤
      2 * Fintype.card ι := by
  have hfin := finite_sep_natDegree_le hα w hda
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_mul_le_two_mul_of_natDegree_le hα hfin.toFinset w
    (fun P hP => (hfin.mem_toFinset.1 hP).1) (fun P hP => (hfin.mem_toFinset.1 hP).2) h

/-- **Reed–Solomon list-size bound** ([Arora and Barak][AroraBarak07], Chapter 17, Exercise 9): for
any `w : ι → F` on a nonempty finite set of distinct evaluation points `α : ι → F`, degree bound
`d`, and `ε > 2 * √(d / |ι|)`, at most `2 / ε` polynomials of degree at most `d` agree with `w` on
at least `ε * |ι|` points. -/
theorem ncard_sep_natDegree_le_le_two_div [Nonempty ι] (hα : Function.Injective α) (w : ι → F)
    (d : ℕ) {ε : ℝ} (hε : 2 * Real.sqrt ((d : ℝ) / Fintype.card ι) < ε) :
    ({P : F[X] | P.natDegree ≤ d ∧
      ε * Fintype.card ι ≤ #{i | P.eval (α i) = w i}}.ncard : ℝ) ≤ 2 / ε := by
  set n := Fintype.card ι
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hε0 : 0 < ε := lt_of_le_of_lt (by positivity) hε
  set S : Set F[X] := {P : F[X] | P.natDegree ≤ d ∧ ε * n ≤ #{i | P.eval (α i) = w i}}
  rcases S.eq_empty_or_nonempty with hS | ⟨_, hP₀⟩
  · simpa [hS] using div_nonneg zero_le_two hε0.le
  set a := ⌈ε * n⌉₊
  have han : a ≤ n := (Nat.ceil_le.2 hP₀.2).trans (card_le_univ _)
  have hsqN : 4 * n * d < a ^ 2 := by
    have h1 : (2 * Real.sqrt ((d : ℝ) / n)) ^ 2 < ε ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact_mod_cast calc 4 * (n : ℝ) * d = 2 ^ 2 * ((d : ℝ) / n) * (n : ℝ) ^ 2 := by field_simp; ring
      _ < (ε * n) ^ 2 := by rw [mul_pow]; gcongr
      _ ≤ (a : ℝ) ^ 2 := by gcongr; exact Nat.le_ceil _
  have hda : d < a := by nlinarith [Nat.mul_le_mul_right a han]
  have hcard : S.ncard * a ≤ 2 * n :=
    (Nat.mul_le_mul_right a <| Set.ncard_le_ncard (s := S)
      (t := {P : F[X] | P.natDegree ≤ d ∧ a ≤ #{i | P.eval (α i) = w i}})
      (fun _ hP => ⟨hP.1, Nat.ceil_le.2 hP.2⟩) (finite_sep_natDegree_le hα w hda)).trans
      (ncard_sep_natDegree_le_mul_le_two_mul hα w hda (by nlinarith))
  exact (le_div_iff₀ hε0).2 <| le_of_mul_le_mul_right (by
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hcard : (S.ncard : ℝ) * a ≤ 2 * n)) hnR

/-- **Reed–Solomon list-size bound over a finite field** ([Arora and Barak][AroraBarak07],
Chapter 17, Exercise 9): for any `f : F → F` over a finite field `F`, degree bound `d`, and
`ε > 2 * √(d / |F|)`, at most `2 / ε` polynomials of degree at most `d` agree with `f` on at
least `ε * |F|` inputs. -/
theorem ncard_sep_natDegree_le_eval_le_two_div [Fintype F] (f : F → F) (d : ℕ) {ε : ℝ}
    (hε : 2 * Real.sqrt ((d : ℝ) / Fintype.card F) < ε) :
    ({P : F[X] | P.natDegree ≤ d ∧ ε * Fintype.card F ≤ #{x | P.eval x = f x}}.ncard : ℝ) ≤
      2 / ε :=
  ncard_sep_natDegree_le_le_two_div Function.injective_id f d hε

end Cslib.Code
