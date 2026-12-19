/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Clipping
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.MinorCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PolyhedronHeight
public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Logarithmic Minor Compression (Component of Theorem 4)

This module formalizes the offline existence component of Theorem 4 (Online compression, §4.2,
p. 16; proof in §5, application in §3 of [OpenAI2026StronglyPolynomialLP]): every finite family of
nonzero minors of a pair of matrices `(D, E)` with `rD + rE = N` admits a simultaneous rational
logarithmic assignment `f : NonzeroPairMinor D E → ℚ` of dimension-polynomial binary length
(`≤ 6689 * (N + 1) ^ 21` bits) that preserves every clipped 4-term integer linear combination of
`log₂ |det|` up to `2 ^ (-B)` at dimension-fixed precision.

1. **Signed dissociation and ternary grid approximation** (`isDissociated_iff_signed`,
   `exists_maximal_dissociated`, `exists_simultaneous_ternary_approx`,
   `exists_simultaneous_affine_grid`): any dissociated subset extends to a maximal dissociated
   generator set `I` on which every coordinate is approximated to `1 / D` by a ternary affine
   expression.
2. **Simultaneous representative completion** (`AffineFamily.zeroPad`,
   `exists_completed_affineFamily`): extends accepted rational affine forms on `J` to a maximal
   dissociated superset `I ⊇ J` while preserving all accepted evaluations identically.
3. **Sparse 4-term clipping polyhedron and height budgets** (`BoundedForm`, `ClipRow.halfspace`,
   `clippingMatrix`, `clippingRhs`, `comparisonRows_iff_mulVec_le`, `clipping_entries_bounds`,
   `affine_evalRat_height`, `offlineRowCap`, `offlinePointCap`, `offlineValueCap`,
   `offlineValueBits`): represents all 4-term clipping constraints as a rational matrix system
   whose entry heights depend only on `(B, E, C, D)` and NOT on the number of minors.
4. **Offline compression theorem** (`exists_offline_assignment_of_family`,
   `exists_offline_assignment_of_dissociated_bound`, `exists_bounded_minor_log_assignment`):
   combines `exists_small_rat_feasible` (`PolyhedronHeight`) and
   `dissociated_nonzeroPairMinor_card_le` (`MinorCompression`) to prove the offline existence
   component of Theorem 4 (§4.2, p. 16; proof in §5, application in §3).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.AffineFamily.zeroPad`: zero-padding of an
  affine family onto a larger generator set.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.BoundedForm`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.boundedSum`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ClipRow.halfspace`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clippingMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clippingRhs`: finite rational matrix
  representation of all 4-term clipping constraints.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.offlineRowCap`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.offlinePointCap`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.offlineValueCap`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.offlineValueBits`: explicit
  dimension-polynomial height and bit-length envelopes.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.isDissociated_iff_signed`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_simultaneous_affine_grid`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_completed_affineFamily`:
  simultaneous ternary affine approximation and generator completion.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.comparisonRows_iff_mulVec_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clipping_system_height`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.affine_evalRat_height`:
  sparse rational clipping matrix equivalence and evaluation height bounds.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_offline_assignment_of_family`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_bounded_minor_log_assignment`:
  offline logarithmic minor compression (component of Theorem 4, §4.2, p. 16).

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 4 (Online compression, §4.2, p. 16; proof in §5, application in §3)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{Signed,Representatives}`,
  `OAI.Optimization.LinearProgramming.Compression.{AffineRows,AffineValue}`, and
  `OAI.Optimization.LinearProgramming.Compression.{OfflineBudget,Offline}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open scoped BigOperators Matrix

section SignedDissociation

variable {ι : Type*}

private theorem signed_sum_eq_sub (J : Finset ι) (l : ι → ℝ) (ε : ι → ℤ)
    (hε : ∀ i ∈ J, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) :
    ∑ i ∈ J, (ε i : ℝ) * l i =
      (∑ i ∈ J.filter (fun i => ε i = 1), l i) -
       ∑ i ∈ J.filter (fun i => ε i = -1), l i := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases hε i hi with h | h | h <;> simp [h]

private noncomputable def subsetDiff (A B : Finset ι) (i : ι) : ℤ :=
  open Classical in (if i ∈ A then 1 else 0) - (if i ∈ B then 1 else 0)

private theorem subsetDiff_ternary (A B : Finset ι) (i : ι) :
    subsetDiff A B i = -1 ∨ subsetDiff A B i = 0 ∨ subsetDiff A B i = 1 := by
  classical
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [subsetDiff, ha, hb]

private theorem sum_subsetDiff (J : Finset ι) (l : ι → ℝ) (A B : Finset ι)
    (hA : A ⊆ J) (hB : B ⊆ J) :
    (∑ i ∈ J, (subsetDiff A B i : ℝ) * l i) = (∑ i ∈ A, l i) - ∑ i ∈ B, l i := by
  classical
  have hsum (S : Finset ι) (hS : S ⊆ J) :
      (∑ i ∈ J, if i ∈ S then l i else 0) = ∑ i ∈ S, l i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩
  rw [← hsum A hA, ← hsum B hB, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [subsetDiff, ha, hb]

/-- Dissociation in terms of nonzero ternary linear combinations on `J`. -/
theorem isDissociated_iff_signed (l : ι → ℝ) (J : Finset ι) :
    IsDissociated l J ↔
      ∀ ε : ι → ℤ, (∀ i ∈ J, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) →
        (∃ i ∈ J, ε i ≠ 0) → 2 < |∑ i ∈ J, (ε i : ℝ) * l i| := by
  classical
  constructor
  · intro h ε hε hn
    rw [signed_sum_eq_sub J l ε hε]
    apply h _ (Finset.filter_subset _ _) _ (Finset.filter_subset _ _)
    obtain ⟨i, hi, hn⟩ := hn
    intro heq
    have hmem := Finset.ext_iff.mp heq i
    simp only [Finset.mem_filter, hi, true_and] at hmem
    rcases hε i hi with hc | hc | hc
    · have hpos := hmem.mpr hc; omega
    · exact hn hc
    · have hneg := hmem.mp hc; omega
  · intro h A hA B hB hAB
    let ε := subsetDiff A B
    have hn : ∃ i ∈ J, ε i ≠ 0 := by
      by_contra! hz
      apply hAB
      ext i
      constructor
      · intro hi
        by_contra hni
        simpa [ε, subsetDiff, hi, hni] using hz i (hA hi)
      · intro hi
        by_contra hni
        simpa [ε, subsetDiff, hi, hni] using hz i (hB hi)
    have hform := h ε (fun i _ => subsetDiff_ternary A B i) hn
    rwa [sum_subsetDiff J l A B hA hB] at hform

/-- A small ternary form for a rejected insertion must put nonzero weight on the new index `u`. -/
theorem exists_signed_of_not_isDissociated_insert [DecidableEq ι]
    (l : ι → ℝ) (J : Finset ι) (u : ι) (hu : u ∉ J)
    (hJ : IsDissociated l J) (hJu : ¬ IsDissociated l (insert u J)) :
    ∃ ε : ι → ℤ, (∀ i ∈ insert u J, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧
      ε u ≠ 0 ∧ |∑ i ∈ insert u J, (ε i : ℝ) * l i| ≤ 2 := by
  classical
  rw [isDissociated_iff_signed] at hJ hJu
  push Not at hJu
  obtain ⟨ε, hε, ⟨i, hi, hne⟩, hsmall⟩ := hJu
  refine ⟨ε, hε, ?_, hsmall⟩
  intro hz
  have hi' : i ∈ J := by
    rcases Finset.mem_insert.mp hi with rfl | hj
    · exact (hne hz).elim
    · exact hj
  have hlarge := hJ ε (fun j hj => hε j (Finset.mem_insert_of_mem hj)) ⟨i, hi', hne⟩
  have hsmall' : |∑ j ∈ J, (ε j : ℝ) * l j| ≤ 2 := by
    simpa [Finset.sum_insert hu, hz] using hsmall
  exact (not_lt_of_ge hsmall') hlarge

/-- If adjoining `u` destroys dissociation, `l u` lies within `2` of a signed subset sum on `J`. -/
theorem exists_subsets_approx_of_not_isDissociated_insert [DecidableEq ι]
    (l : ι → ℝ) (J : Finset ι) (u : ι) (hu : u ∉ J)
    (hJ : IsDissociated l J) (hJu : ¬ IsDissociated l (insert u J)) :
    ∃ A ⊆ J, ∃ B ⊆ J, |l u - ((∑ i ∈ A, l i) - ∑ i ∈ B, l i)| ≤ 2 := by
  classical
  obtain ⟨ε, hε, hn, hsmall⟩ :=
    exists_signed_of_not_isDissociated_insert l J u hu hJ hJu
  have hrest := fun j (hj : j ∈ J) => hε j (Finset.mem_insert_of_mem hj)
  rw [Finset.sum_insert hu, signed_sum_eq_sub J l ε hrest] at hsmall
  rcases hε u (Finset.mem_insert_self _ _) with hm | hz | hp
  · refine ⟨J.filter (fun i => ε i = 1), Finset.filter_subset _ _,
           J.filter (fun i => ε i = -1), Finset.filter_subset _ _, ?_⟩
    rw [hm] at hsmall
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hsmall
    rw [← abs_neg]
    convert hsmall using 2
    ring
  · exact (hn hz).elim
  · refine ⟨J.filter (fun i => ε i = -1), Finset.filter_subset _ _,
           J.filter (fun i => ε i = 1), Finset.filter_subset _ _, ?_⟩
    rw [hp] at hsmall
    simp only [Int.cast_one, one_mul] at hsmall
    convert hsmall using 2
    ring

/-- Extend any dissociated subset `J ⊆ U` to an inclusion-maximal dissociated subset `I ⊆ U`. -/
theorem exists_maximal_dissociated [DecidableEq ι] (l : ι → ℝ) (U J : Finset ι) (hJU : J ⊆ U)
    (hJ : IsDissociated l J) :
    ∃ I, J ⊆ I ∧ I ⊆ U ∧ IsDissociated l I ∧
      ∀ u ∈ U, u ∉ I → ¬ IsDissociated l (insert u I) := by
  classical
  let family := U.powerset.filter (fun I => J ⊆ I ∧ IsDissociated l I)
  have mem_family (I : Finset ι) : I ∈ family ↔ I ⊆ U ∧ J ⊆ I ∧ IsDissociated l I := by
    simp [family]
  have hj : J ∈ family := (mem_family J).mpr ⟨hJU, fun _ h => h, hJ⟩
  obtain ⟨I, hI, hmax⟩ := family.exists_max_image Finset.card ⟨J, hj⟩
  obtain ⟨hiu, hji, hd⟩ := (mem_family I).mp hI
  refine ⟨I, hji, hiu, hd, ?_⟩
  intro u hu hnu hins
  have hmem : insert u I ∈ family := (mem_family _).mpr
    ⟨Finset.insert_subset hu hiu, fun i hi => Finset.mem_insert_of_mem (hji hi), hins⟩
  have hcard := hmax _ hmem
  rw [Finset.card_insert_of_notMem hnu] at hcard
  omega

/-- Every point of `U` admits a ternary combination over the same maximal dissociated set `I`,
recovering the standard basis vector on `I`. -/
theorem exists_simultaneous_ternary_approx [DecidableEq ι] (l : ι → ℝ)
    (U J : Finset ι) (hJU : J ⊆ U) (hJ : IsDissociated l J) :
    ∃ I, J ⊆ I ∧ I ⊆ U ∧ IsDissociated l I ∧
      ∃ c : U → ι → ℤ,
        ∀ u, (∀ i, c u i = -1 ∨ c u i = 0 ∨ c u i = 1) ∧
          (∀ i ∉ I, c u i = 0) ∧
          (u.val ∈ I → ∀ i, c u i = if i = u.val then 1 else 0) ∧
          |l u - ∑ i ∈ I, (c u i : ℝ) * l i| ≤ 2 := by
  classical
  obtain ⟨I, hji, hiu, hd, hmax⟩ := exists_maximal_dissociated l U J hJU hJ
  have hrow (u : U) : ∃ row : ι → ℤ,
      (∀ i, row i = -1 ∨ row i = 0 ∨ row i = 1) ∧
      (∀ i ∉ I, row i = 0) ∧
      (u.val ∈ I → ∀ i, row i = if i = u.val then 1 else 0) ∧
      |l u - ∑ i ∈ I, (row i : ℝ) * l i| ≤ 2 := by
    by_cases hu : u.val ∈ I
    · refine ⟨(fun i => if i = u.val then 1 else 0), ?_, ?_, fun _ _ => rfl, ?_⟩
      · intro i; by_cases hi : i = u.val <;> simp [hi]
      · intro i hi
        have hne : i ≠ u.val := fun h => hi (h.symm ▸ hu)
        simp [hne]
      · simp [Int.cast_ite, ite_mul, hu]
    · obtain ⟨A, hA, B, hB, herr⟩ :=
        exists_subsets_approx_of_not_isDissociated_insert l I u hu hd (hmax u u.property hu)
      refine ⟨subsetDiff A B, subsetDiff_ternary A B, ?_, fun h => (hu h).elim, ?_⟩
      · intro i hi
        have hna : i ∉ A := fun ha => hi (hA ha)
        have hnb : i ∉ B := fun hb => hi (hB hb)
        simp [subsetDiff, hna, hnb]
      · rwa [sum_subsetDiff I l A B hA hB]
  choose c hc using hrow
  exact ⟨I, hji, hiu, hd, c, hc⟩

private theorem floor_grid {r : ℝ} (hr : |r| ≤ 2) (D : ℕ) (hD : 0 < D) :
    |⌊(D : ℝ) * r⌋| ≤ 2 * (D : ℤ) ∧
    |r - (⌊(D : ℝ) * r⌋ : ℤ) / (D : ℝ)| < 1 / (D : ℝ) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  have h₁ := Int.floor_le ((D : ℝ) * r)
  have h₂ := Int.lt_floor_add_one ((D : ℝ) * r)
  constructor
  · apply abs_le.mpr
    constructor
    · apply Int.le_floor.mpr
      cast_nlinarith [mul_le_mul_of_nonneg_left hr₁ hd.le]
    · apply Int.floor_le_iff.mpr
      cast_nlinarith [mul_le_mul_of_nonneg_left hr₂ hd.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))),
      sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hd]
    linarith

/-- Simultaneous ternary affine approximation on a grid of mesh `1 / D` with residual numerators
bounded by `2 * D`. -/
theorem exists_simultaneous_affine_grid [DecidableEq ι] (l : ι → ℝ)
    (U J : Finset ι) (hJU : J ⊆ U) (hJ : IsDissociated l J) (D : ℕ) (hD : 0 < D) :
    ∃ I, J ⊆ I ∧ I ⊆ U ∧ IsDissociated l I ∧
      ∃ (c : U → ι → ℤ) (k : U → ℤ),
        ∀ u, (∀ i, c u i = -1 ∨ c u i = 0 ∨ c u i = 1) ∧
          (∀ i ∉ I, c u i = 0) ∧
          (u.val ∈ I → k u = 0 ∧ ∀ i, c u i = if i = u.val then 1 else 0) ∧
          |k u| ≤ 2 * (D : ℤ) ∧
          |l u - ((∑ i ∈ I, (c u i : ℝ) * l i) + (k u : ℝ) / D)| < 1 / (D : ℝ) := by
  classical
  obtain ⟨I, hji, hiu, hd, c, hc⟩ := exists_simultaneous_ternary_approx l U J hJU hJ
  let r (u : U) := l u - ∑ i ∈ I, (c u i : ℝ) * l i
  refine ⟨I, hji, hiu, hd, c, fun u => ⌊(D : ℝ) * r u⌋, ?_⟩
  intro u
  obtain ⟨hcoeff, hsupp, hcoordinate, hres⟩ := hc u
  obtain ⟨hnum, herr⟩ := floor_grid hres D hD
  refine ⟨hcoeff, hsupp, ?_, hnum, ?_⟩
  · intro hu
    refine ⟨?_, hcoordinate hu⟩
    simp [r, hcoordinate hu, Int.cast_ite, ite_mul, hu]
  · rw [← sub_sub]
    exact herr

end SignedDissociation

section RepresentativeCompletion

private theorem sum_zeroPad {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {J I : Finset ι} (hJI : J ⊆ I) (g : J → M) :
    (∑ i : I, if h : i.val ∈ J then g ⟨i.val, h⟩ else 0) = ∑ j, g j := by
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => (⟨j.val, hJI j.property⟩ : I))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ hab
    exact Subtype.ext (congrArg (fun z : I => z.val) hab)
  · intro b _ hne
    by_cases hb : b.val ∈ J
    · exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, by simpa only [dite_eq_left hb] using hne, rfl⟩
    · exact False.elim (hne (dite_eq_right hb))
  · intro a _ _
    simp only [dite_eq_left a.property]

/-- Pad rational affine coefficients by zero on newly added generators `I \ J`. -/
@[expose] def AffineFamily.zeroPad {ι υ : Type*} [DecidableEq ι] {J I : Finset ι}
    (F : AffineFamily υ J) : AffineFamily υ I where
  coefficient u i := if h : i.val ∈ J then F.coefficient u ⟨i.val, h⟩ else 0
  offset := F.offset

/-- Real evaluation of `zeroPad` equals evaluation on the restricted generator coordinates. -/
@[simp, scoped grind =]
theorem AffineFamily.eval_zeroPad {ι υ : Type*} [DecidableEq ι] {J I : Finset ι}
    (F : AffineFamily υ J) (hJI : J ⊆ I) (y : I → ℝ) (u : υ) :
    (F.zeroPad (I := I)).eval y u = F.eval (fun j : J => y ⟨j.val, hJI j.property⟩) u := by
  unfold AffineFamily.eval
  congr 1
  rw [← sum_zeroPad hJI (fun j : J => (F.coefficient u j : ℝ) * y ⟨j.val, hJI j.property⟩)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ∈ J <;> simp [AffineFamily.zeroPad, hi]

/-- Rational evaluation of `zeroPad` equals evaluation on the restricted generator coordinates. -/
@[simp, scoped grind =]
theorem AffineFamily.evalRat_zeroPad {ι υ : Type*} [DecidableEq ι] {J I : Finset ι}
    (F : AffineFamily υ J) (hJI : J ⊆ I) (y : I → ℚ) (u : υ) :
    (F.zeroPad (I := I)).evalRat y u = F.evalRat (fun j : J => y ⟨j.val, hJI j.property⟩) u := by
  unfold AffineFamily.evalRat
  congr 1
  rw [← sum_zeroPad hJI (fun j : J => F.coefficient u j * y ⟨j.val, hJI j.property⟩)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ∈ J <;> simp [AffineFamily.zeroPad, hi]

/-- Extend accepted rational affine forms on `J` to a maximal dissociated set `I ⊇ J`, keeping
all accepted evaluations exact while approximating unseen indices within `1 / D`. -/
theorem exists_completed_affineFamily {ι : Type*}
    (l : ι → ℝ) (U J : Finset ι) (hJU : J ⊆ U) (hJ : IsDissociated l J)
    (D H : ℕ) (hD : 0 < D) (accepted : Finset U) (known : AffineFamily U J)
    (hk : ∀ u ∈ accepted, |known.eval (fun j => l j) u - l u| ≤ 1 / (D : ℝ))
    (hkc : ∀ u ∈ accepted, ∀ j, (known.coefficient u j).num.natAbs ≤ H ∧
      (known.coefficient u j).den ≤ H)
    (hko : ∀ u ∈ accepted, (known.offset u).num.natAbs ≤ H ∧ (known.offset u).den ≤ H) :
    ∃ (I : Finset ι) (hJI : J ⊆ I), I ⊆ U ∧ IsDissociated l I ∧ ∃ F : AffineFamily U I,
      (∀ u, |F.eval (fun i => l i) u - l u| ≤ 1 / (D : ℝ)) ∧
      (∀ u ∈ accepted, ∀ y : I → ℚ,
        F.evalRat y u = known.evalRat (fun j : J => y ⟨j.val, hJI j.property⟩) u) ∧
      (∀ u i, (F.coefficient u i).num.natAbs ≤ max H (2 * D) ∧
        (F.coefficient u i).den ≤ max H (2 * D)) ∧
      (∀ u, (F.offset u).num.natAbs ≤ max H (2 * D) ∧ (F.offset u).den ≤ max H (2 * D)) := by
  classical
  obtain ⟨I, hJI, hIU, hI, c, k, hc⟩ := exists_simultaneous_affine_grid l U J hJU hJ D hD
  let old := known.zeroPad (I := I)
  let F : AffineFamily U I := {
    coefficient := fun u i => if u ∈ accepted then old.coefficient u i else (c u i : ℚ)
    offset := fun u => if u ∈ accepted then old.offset u else (k u : ℚ) / D }
  have hlarge : 1 ≤ max H (2 * D) := by omega
  refine ⟨I, hJI, hIU, hI, F, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ accepted
    · have he : F.eval (fun i => l i) u = old.eval (fun i => l i) u := by
        simp only [AffineFamily.eval, F, ite_eq_left hu]
      rw [he, show old.eval (fun i => l i) u = _ from known.eval_zeroPad hJI _ _]
      exact hk _ hu
    · obtain ⟨_, _, _, _, he⟩ := hc u
      simp only [AffineFamily.eval, F, ite_eq_right hu, Rat.cast_intCast, Rat.cast_div,
        Rat.cast_natCast]
      rw [Finset.sum_coe_sort I (fun i => (c u i : ℝ) * l i), abs_sub_comm]
      exact he.le
  · intro u hu y
    have he : F.evalRat y u = old.evalRat y u := by
      simp only [AffineFamily.evalRat, F, ite_eq_left hu]
    exact he.trans (known.evalRat_zeroPad hJI y u)
  · intro u i
    by_cases hu : u ∈ accepted
    · by_cases hi : i.val ∈ J
      · obtain ⟨hn, hd⟩ := hkc u hu ⟨i.val, hi⟩
        simpa only [F, ite_eq_left hu, old, AffineFamily.zeroPad, dite_eq_left hi] using
          And.intro (hn.trans (le_max_left H (2 * D))) (hd.trans (le_max_left H (2 * D)))
      · simp [F, old, AffineFamily.zeroPad, hu, hi, hlarge]
    · rcases (hc u).1 i with h | h | h <;> simp [F, hu, h, hlarge]
  · intro u
    by_cases hu : u ∈ accepted
    · obtain ⟨hn, hd⟩ := hko u hu
      simpa only [F, ite_eq_left hu, old, AffineFamily.zeroPad] using
        And.intro (hn.trans (le_max_left H (2 * D))) (hd.trans (le_max_left H (2 * D)))
    · obtain ⟨_, _, _, hkn, _⟩ := hc u
      have hkn' : (k u).natAbs ≤ 2 * D := by
        exact_mod_cast (show ((k u).natAbs : ℤ) ≤ 2 * (D : ℤ) by simpa using hkn)
      obtain ⟨hn, hd⟩ := reduced_fraction_height (k u) (D : ℤ) (by exact_mod_cast hD.ne')
      simp only [F, ite_eq_right hu]
      norm_cast at hn hd ⊢
      exact ⟨by omega, by omega⟩

end RepresentativeCompletion

section AffineClippingRows

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Signed integer forms of `ℓ_1` norm at most `4`. -/
abbrev BoundedForm (ι : Type*) [Fintype ι] := {a : ι → ℤ // ∑ i, (a i).natAbs ≤ 4}

private theorem coord_natAbs_le (a : BoundedForm ι) (i : ι) : (a.val i).natAbs ≤ 4 :=
  (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (a.val j).natAbs)
    (Finset.mem_univ i)).trans a.property

noncomputable instance instFintypeBoundedForm : Fintype (BoundedForm ι) := by
  classical
  let encode : BoundedForm ι → ι → Set.Icc (-4 : ℤ) 4 := fun a i =>
    ⟨a.val i, by
      have h := coord_natAbs_le a i
      have hh : |a.val i| ≤ (4 : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast h
      exact abs_le.mp hh⟩
  exact Fintype.ofInjective encode fun a b h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))

/-- Combine rational coefficients along a sparse `BoundedForm`. -/
@[expose] def boundedSum (a : BoundedForm ι) (v : ι → ℚ) : ℚ := ∑ i, (a.val i : ℚ) * v i

/-- Applying a `BoundedForm` commutes with evaluating an `AffineFamily`. -/
theorem intForm_eval_eq (a : BoundedForm ι) (F : AffineFamily ι κ) (y : κ → ℝ) :
    intForm a.val (F.eval y) =
      (∑ j, (boundedSum a (fun i => F.coefficient i j) : ℝ) * y j) + boundedSum a F.offset := by
  simp only [intForm, AffineFamily.eval, boundedSum, mul_add, Finset.sum_add_distrib,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Present a `ClipRow` as two signed halfspaces `(sign, rhs)` with `sign ∈ {-1, 1}`. -/
@[expose] def ClipRow.halfspace (r : ClipRow) (upper : Bool) : ℚ × ℚ :=
  match r with
  | .lower lo => (-1, -lo)
  | .upper hi => (1, hi)
  | .interval lo hi => if upper then (1, hi) else (-1, -lo)

/-- A `ClipRow` holds iff both halfspaces hold. -/
theorem ClipRow.holds_iff_halfspaces (r : ClipRow) (v : ℝ) :
    r.Holds v ↔ ∀ s, ((r.halfspace s).1 : ℝ) * v ≤ (r.halfspace s).2 := by
  cases r <;> simp [ClipRow.Holds, ClipRow.halfspace, Bool.forall_bool]

/-- Every halfspace sign of a `ClipRow` is `1` or `-1`. -/
theorem ClipRow.halfspace_sign (r : ClipRow) (s : Bool) :
    (r.halfspace s).1 = 1 ∨ (r.halfspace s).1 = -1 := by
  cases r <;> cases s <;> simp [ClipRow.halfspace]

/-- Rational matrix encoding all 4-term `comparisonRow` constraints on generator coordinates `κ`. -/
@[expose] noncomputable def clippingMatrix (F : AffineFamily ι κ) (B η : ℚ) (trueLog : ι → ℝ) :
    Matrix (BoundedForm ι × Bool) κ ℚ := fun (a, s) j =>
  ((comparisonRow B η (intForm a.val trueLog)).halfspace s).1 *
    boundedSum a (fun i => F.coefficient i j)

/-- Right-hand side vector for `clippingMatrix`. -/
@[expose] noncomputable def clippingRhs (F : AffineFamily ι κ) (B η : ℚ) (trueLog : ι → ℝ) :
    (BoundedForm ι × Bool) → ℚ := fun (a, s) =>
  let h := (comparisonRow B η (intForm a.val trueLog)).halfspace s
  h.2 - h.1 * boundedSum a F.offset

private theorem abs_sum_cast {a : ι → ℤ} :
    (∑ i, |(a i : ℝ)|) = ((∑ i, (a i).natAbs : ℕ) : ℝ) := by
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs]

/-- Real feasibility of all 4-term `comparisonRow` constraints is equivalent to the finite
rational inequality system `clippingMatrix *ᵥ y ≤ clippingRhs`. -/
theorem comparisonRows_iff_mulVec_le (F : AffineFamily ι κ) (B η : ℚ)
    (trueLog : ι → ℝ) (y : κ → ℝ) :
    (∀ a : ι → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
      (comparisonRow B η (intForm a trueLog)).Holds (intForm a (F.eval y))) ↔
    (clippingMatrix F B η trueLog).map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
      (fun t => (clippingRhs F B η trueLog t : ℝ)) := by
  have row (a : BoundedForm ι) (s : Bool) :
      (let h := (comparisonRow B η (intForm a.val trueLog)).halfspace s
       (h.1 : ℝ) * intForm a.val (F.eval y) ≤ h.2) ↔
      ((clippingMatrix F B η trueLog).map (Rat.cast : ℚ → ℝ) *ᵥ y) (a, s) ≤
        (clippingRhs F B η trueLog (a, s) : ℝ) := by
    dsimp only
    rw [intForm_eval_eq]
    simp only [clippingMatrix, clippingRhs, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Rat.cast_sub, Rat.cast_mul, mul_add, Finset.mul_sum, mul_assoc, le_sub_iff_add_le]
  constructor
  · intro hall ⟨a, s⟩
    apply (row a s).mp
    apply (ClipRow.holds_iff_halfspaces ..).mp
    apply hall
    rw [abs_sum_cast]; exact_mod_cast a.property
  · intro hall w hw
    rw [abs_sum_cast] at hw
    have hnat : (∑ i, (w i).natAbs) ≤ 4 := by exact_mod_cast hw
    apply (ClipRow.holds_iff_halfspaces ..).mpr
    intro s
    exact (row ⟨w, hnat⟩ s).mpr (hall (⟨w, hnat⟩, s))

/-- A `BoundedForm` has support size at most `4`. -/
theorem boundedForm_support_card (a : BoundedForm ι) :
    (Finset.univ.filter fun i => a.val i ≠ 0).card ≤ 4 := by
  let S := Finset.univ.filter fun i => a.val i ≠ 0
  calc
    S.card = ∑ i ∈ S, 1 := by simp
    _ ≤ ∑ i ∈ S, (a.val i).natAbs := Finset.sum_le_sum fun i hi =>
      Int.natAbs_pos.mpr (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, (a.val i).natAbs := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := a.property

/-- Combining rational coefficients along a `BoundedForm` grows magnitude by at most `4` and
denominator by at most `D ^ 4`, independent of `|ι|`. -/
theorem boundedSum_bounds (a : BoundedForm ι) (v : ι → ℚ) {C D : ℕ}
    (hD : 0 < D) (hv : ∀ i, |v i| ≤ (C : ℚ) ∧ (v i).den ≤ D) :
    |boundedSum a v| ≤ 4 * (C : ℚ) ∧ (boundedSum a v).den ≤ D ^ 4 := by
  constructor
  · calc
      |boundedSum a v| ≤ ∑ i, |(a.val i : ℚ) * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |(a.val i : ℚ)| * C := Finset.sum_le_sum fun i _ =>
        (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hv i).1 (abs_nonneg _))
      _ = ((∑ i, (a.val i).natAbs : ℕ) : ℚ) * C := by
        rw [← Finset.sum_mul, Nat.cast_sum]; simp [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast a.property) (by positivity)
  · let S := Finset.univ.filter fun i => a.val i ≠ 0
    have hsum : boundedSum a v = ∑ i ∈ S, (a.val i : ℚ) * v i := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have : a.val i = 0 := by simpa [S] using hi
      simp [this]
    rw [hsum]
    have hp : 0 < ∏ i ∈ S, ((a.val i : ℚ) * v i).den := Finset.prod_pos fun i _ => Rat.den_pos _
    calc
      _ ≤ ∏ i ∈ S, ((a.val i : ℚ) * v i).den :=
        Nat.le_of_dvd hp (Finset.Rat.den_sum_dvd_prod_den _ _)
      _ ≤ ∏ _i ∈ S, D := Finset.prod_le_prod fun i _ => by
        have hd : ((a.val i : ℚ) * v i).den ∣ (v i).den := by
          simpa using Rat.mul_den_dvd (a.val i) (v i)
        exact (Nat.le_of_dvd (Rat.den_pos _) hd).trans (hv i).2
      _ = D ^ S.card := by simp
      _ ≤ D ^ 4 := Nat.pow_le_pow_right hD (boundedForm_support_card a)

/-- Reduced numerator bound from magnitude and denominator bounds. -/
theorem numerator_bound_of_abs_den (q : ℚ) {C D : ℕ} (habs : |q| ≤ (C : ℚ))
    (hden : q.den ≤ D) : q.num.natAbs ≤ C * D := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hq : ((q.num.natAbs : ℕ) : ℚ) / q.den = |q| := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_nonneg hd.le, ← abs_div]
    simp [Rat.num_div_den]
  have hle := (div_le_iff₀ hd).mp (hq.trans_le habs)
  exact_mod_cast hle.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hden : (q.den : ℚ) ≤ D) (by positivity))

omit [Fintype κ] in
/-- Entry height bounds for `clippingMatrix` and `clippingRhs`, independent of `|ι|`. -/
theorem clipping_entries_bounds (F : AffineFamily ι κ) (B η : ℚ) (trueLog : ι → ℝ)
    {C D U E : ℕ} (hD : 0 < D)
    (hc : ∀ i j, |F.coefficient i j| ≤ (C : ℚ) ∧ (F.coefficient i j).den ≤ D)
    (ho : ∀ i, |F.offset i| ≤ (C : ℚ) ∧ (F.offset i).den ≤ D)
    (hend : ∀ (a : BoundedForm ι) (s : Bool),
      let e := ((comparisonRow B η (intForm a.val trueLog)).halfspace s).2
      |e| ≤ (U : ℚ) ∧ e.den ≤ E) :
    (∀ t j, (clippingMatrix F B η trueLog t j).num.natAbs ≤ (4 * C) * (D ^ 4) ∧
      (clippingMatrix F B η trueLog t j).den ≤ D ^ 4) ∧
    (∀ t, (clippingRhs F B η trueLog t).num.natAbs ≤ (U + 4 * C) * (E * D ^ 4) ∧
      (clippingRhs F B η trueLog t).den ≤ E * D ^ 4) := by
  have signed (a : BoundedForm ι) (s : Bool) (v : ι → ℚ)
      (hv : ∀ i, |v i| ≤ (C : ℚ) ∧ (v i).den ≤ D) :
      let x := ((comparisonRow B η (intForm a.val trueLog)).halfspace s).1 * boundedSum a v
      |x| ≤ ((4 * C : ℕ) : ℚ) ∧ x.den ≤ D ^ 4 := by
    dsimp only
    have hb := boundedSum_bounds a v hD hv
    rcases (comparisonRow B η (intForm a.val trueLog)).halfspace_sign s with h | h <;>
      simpa [h] using hb
  constructor
  · intro ⟨a, s⟩ j
    have h := signed a s (fun i => F.coefficient i j) (fun i => hc i j)
    exact ⟨numerator_bound_of_abs_den _ h.1 h.2, h.2⟩
  · intro ⟨a, s⟩
    let e := ((comparisonRow B η (intForm a.val trueLog)).halfspace s).2
    let o := ((comparisonRow B η (intForm a.val trueLog)).halfspace s).1 * boundedSum a F.offset
    have he : |e| ≤ (U : ℚ) ∧ e.den ≤ E := hend a s
    have h₁ : |o| ≤ ((4 * C : ℕ) : ℚ) ∧ o.den ≤ D ^ 4 := signed a s _ ho
    have h₂ : |e - o| ≤ ((U + 4 * C : ℕ) : ℚ) := by
      calc
        _ ≤ |e| + |o| := abs_sub _ _
        _ ≤ U + (4 * C : ℕ) := add_le_add he.1 h₁.1
        _ = _ := by push_cast; rfl
    have h₃ : (e - o).den ≤ E * D ^ 4 :=
      (Nat.le_of_dvd (Nat.mul_pos e.den_pos o.den_pos) (Rat.sub_den_dvd _ _)).trans
        (Nat.mul_le_mul he.2 h₁.2)
    exact ⟨numerator_bound_of_abs_den _ h₂ h₃, h₃⟩

/-- Endpoints of `comparisonRow B (1 / E) v` have magnitude `≤ B + 17` and denominator `≤ E`. -/
theorem comparisonRow_endpoint_bounds (B E : ℕ) (hE : 0 < E) (v : ℝ) (s : Bool) :
    let e := ((comparisonRow (B : ℚ) (1 / (E : ℚ)) v).halfspace s).2
    |e| ≤ ((B + 17 : ℕ) : ℚ) ∧ e.den ≤ E := by
  let η : ℚ := 1 / (E : ℚ)
  have he : (0 : ℚ) < E := by exact_mod_cast hE
  have he₁ : (1 : ℚ) ≤ E := by exact_mod_cast hE
  have hη : 0 < η := div_pos one_pos he
  have hη₁ : η ≤ 1 := (div_le_one he).mpr he₁
  have hηγ : η * E = 1 := div_mul_cancel₀ _ he.ne'
  have denominator (q : ℚ) (z : ℤ) (hz : q * E = z) : q.den ≤ E := by
    rw [(eq_div_iff he.ne').mpr hz, ← Int.cast_natCast E, Rat.intCast_div_eq_divInt]
    exact Nat.le_of_dvd hE (Int.natCast_dvd_natCast.mp (Rat.den_dvd z (E : ℤ)))
  have bound (x : ℚ) (z : ℤ) (hx : |x| ≤ (B : ℚ) + 1) (hz : x * E = z) :
      |x + 16 * η| ≤ ((B + 17 : ℕ) : ℚ) ∧ (x + 16 * η).den ≤ E := by
    constructor
    · apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hη.le)]
      cast_linarith
    · apply denominator _ (z + 16)
      rw [add_mul, mul_assoc, hηγ, mul_one, hz]; push_cast; rfl
  have ext := bound (-(B : ℚ)) (-(B : ℤ) * E) (by simp) (by push_cast; rfl)
  let w := gridFloor η v
  have hw : w * E = (⌊v / (η : ℝ)⌋ : ℤ) := by
    dsimp only [w, gridFloor]; rw [mul_assoc, hηγ, mul_one]
  change let e := ((comparisonRow (B : ℚ) η v).halfspace s).2; _
  dsimp only
  unfold comparisonRow
  split
  · simpa [η, ClipRow.halfspace, neg_sub, sub_eq_add_neg, add_comm] using ext
  · rename_i hlo
    split
    · simpa [η, ClipRow.halfspace] using ext
    · rename_i hhi
      have hboundR : |(w : ℝ)| ≤ (B : ℝ) + 1 := by
        have hg := gridFloor_bounds hη v
        have hηR : (η : ℝ) ≤ 1 := by exact_mod_cast hη₁
        dsimp only [w]
        push_cast at hlo hhi
        exact abs_le.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩
      have hbound : |w| ≤ (B : ℚ) + 1 := by exact_mod_cast hboundR
      cases s
      · have h := bound (-w) (-⌊v / (η : ℝ)⌋) (by simpa using hbound)
          (by simpa using congrArg Neg.neg hw)
        simpa [η, ClipRow.halfspace, w, neg_sub, sub_eq_add_neg, add_comm] using h
      · simpa [η, ClipRow.halfspace, w] using bound w _ hbound hw

omit [Fintype κ] in
/-- Uniform height bound `(B + 17 + 4 * C) * (E * D ^ 4)` for the entire clipping system. -/
theorem clipping_system_height (F : AffineFamily ι κ) (B E : ℕ) (trueLog : ι → ℝ)
    {C D : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hc : ∀ i j, |F.coefficient i j| ≤ (C : ℚ) ∧ (F.coefficient i j).den ≤ D)
    (ho : ∀ i, |F.offset i| ≤ (C : ℚ) ∧ (F.offset i).den ≤ D) :
    let H := (B + 17 + 4 * C) * (E * D ^ 4)
    let A := clippingMatrix F (B : ℚ) (1 / (E : ℚ)) trueLog
    let b := clippingRhs F (B : ℚ) (1 / (E : ℚ)) trueLog
    (∀ t j, (A t j).num.natAbs ≤ H ∧ (A t j).den ≤ H) ∧
      (∀ t, (b t).num.natAbs ≤ H ∧ (b t).den ≤ H) := by
  obtain ⟨ha, hb⟩ := clipping_entries_bounds F (B : ℚ) (1 / (E : ℚ)) trueLog hD hc ho
    (fun a s => comparisonRow_endpoint_bounds B E hE (intForm a.val trueLog) s)
  have hd : D ^ 4 ≤ E * D ^ 4 := Nat.le_mul_of_pos_left _ hE
  have hu : E * D ^ 4 ≤ (B + 17 + 4 * C) * (E * D ^ 4) := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · intro t j
    obtain ⟨hn, hz⟩ := ha t j
    exact ⟨hn.trans (Nat.mul_le_mul (by omega) hd), hz.trans (hd.trans hu)⟩
  · intro t
    exact ⟨(hb t).1, (hb t).2.trans hu⟩

omit [Fintype ι] in
/-- Evaluating `F` at a bounded rational generator vector `y` yields height bounds depending only
on `|κ|`, not on `|ι|`. -/
theorem AffineFamily.evalRat_height (F : AffineFamily ι κ) (y : κ → ℚ) (u : ι)
    {C D H : ℕ} (hc : ∀ j, |F.coefficient u j| ≤ (C : ℚ) ∧ (F.coefficient u j).den ≤ D)
    (ho : |F.offset u| ≤ (C : ℚ) ∧ (F.offset u).den ≤ D)
    (hy : ∀ j, (y j).num.natAbs ≤ H ∧ (y j).den ≤ H) :
    let M := Fintype.card κ * (C * H) + C
    let K := D * (D * H) ^ (Fintype.card κ)
    |F.evalRat y u| ≤ (M : ℚ) ∧ (F.evalRat y u).num.natAbs ≤ M * K ∧
      (F.evalRat y u).den ≤ K := by
  let v (j : κ) := F.coefficient u j * y j
  have term (j : κ) : |v j| ≤ ((C * H : ℕ) : ℚ) ∧ (v j).den ≤ D * H := by
    constructor
    · rw [show v j = _ by rfl, abs_mul, Nat.cast_mul]
      have hyabs : |y j| ≤ (H : ℚ) :=
        (Cslib.ForMathlib.Rat.abs_le_natAbs_num _).trans (by exact_mod_cast (hy j).1)
      exact mul_le_mul (hc j).1 hyabs (abs_nonneg _) (by positivity)
    · exact (Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))
        (Rat.mul_den_dvd _ _)).trans (Nat.mul_le_mul (hc j).2 (hy j).2)
  have hvabs : |∑ j, v j| ≤ ((Fintype.card κ * (C * H) : ℕ) : ℚ) := calc
    _ ≤ ∑ j, |v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, ((C * H : ℕ) : ℚ) := Finset.sum_le_sum fun j _ => (term j).1
    _ = _ := by simp
  have hvden : (∑ j, v j).den ≤ (D * H) ^ (Fintype.card κ) := calc
    _ ≤ ∏ j, (v j).den := Nat.le_of_dvd (Finset.prod_pos fun _ _ => Rat.den_pos _)
      (Finset.Rat.den_sum_dvd_prod_den _ _)
    _ ≤ ∏ _j : κ, D * H := Finset.prod_le_prod fun j _ => (term j).2
    _ = _ := by simp
  have habs : |F.evalRat y u| ≤ ((Fintype.card κ * (C * H) + C : ℕ) : ℚ) :=
    (abs_add_le _ _).trans (by push_cast; simpa using add_le_add hvabs ho.1)
  have hden : (F.evalRat y u).den ≤ D * (D * H) ^ (Fintype.card κ) := calc
    _ ≤ (∑ j, v j).den * (F.offset u).den := Nat.le_of_dvd
      (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.add_den_dvd _ _)
    _ ≤ (D * H) ^ (Fintype.card κ) * D := Nat.mul_le_mul hvden ho.2
    _ = _ := mul_comm ..
  exact ⟨habs, numerator_bound_of_abs_den _ habs hden, hden⟩

/-- Simplified evaluation height envelope `(s + 1) * ((C + 1) * (Y + 1)) ^ (s + 2)` when
`Fintype.card κ ≤ s`. -/
theorem affine_evalRat_height {ι κ : Type*} [Fintype κ] (F : AffineFamily ι κ)
    (y : κ → ℚ) (u : ι) (s C Y : ℕ) (hs : Fintype.card κ ≤ s)
    (hc : ∀ j, (F.coefficient u j).num.natAbs ≤ C ∧ (F.coefficient u j).den ≤ C)
    (ho : (F.offset u).num.natAbs ≤ C ∧ (F.offset u).den ≤ C)
    (hy : ∀ j, (y j).num.natAbs ≤ Y ∧ (y j).den ≤ Y) :
    let P := (C + 1) * (Y + 1)
    (F.evalRat y u).num.natAbs ≤ (s + 1) * P ^ (s + 2) ∧
    (F.evalRat y u).den ≤ (s + 1) * P ^ (s + 2) := by
  let P := (C + 1) * (Y + 1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hC : C ≤ P := by dsimp [P]; nlinarith
  have hCY : C * Y ≤ P := by dsimp [P]; nlinarith
  have habs (q : ℚ) {c : ℕ} (h : q.num.natAbs ≤ c) : |q| ≤ (c : ℚ) :=
    (Cslib.ForMathlib.Rat.abs_le_natAbs_num q).trans (by exact_mod_cast h)
  obtain ⟨_, hn, hd⟩ := F.evalRat_height y u (fun j => ⟨habs _ (hc j).1, (hc j).2⟩)
    ⟨habs _ ho.1, ho.2⟩ hy
  have hm : Fintype.card κ * (C * Y) + C ≤ (s + 1) * P := by
    simpa [add_mul] using Nat.add_le_add (Nat.mul_le_mul hs hCY) hC
  have hk : C * (C * Y) ^ Fintype.card κ ≤ P ^ (s + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hC ((Nat.pow_le_pow_left hCY _).trans (Nat.pow_le_pow_right hp hs))
  constructor
  · calc
      _ ≤ _ := hn
      _ ≤ ((s + 1) * P) * P ^ (s + 1) := Nat.mul_le_mul hm hk
      _ = _ := by change _ = (s + 1) * P ^ (s + 2); ring
  · exact hd.trans (hk.trans ((Nat.pow_le_pow_right hp (by omega : s + 1 ≤ s + 2)).trans
        (Nat.le_mul_of_pos_left _ (by omega))))

end AffineClippingRows

section OfflineBudgets

/-- Uniform coefficient bound for one clipped-form row. -/
@[expose] def offlineRowCap (B E : ℕ) : ℕ :=
  let C := 2 * E
  1 + (4 * C) * C ^ 4 + C ^ 4 + (B + 17 + 4 * C) * (E * C ^ 4) + E * C ^ 4

/-- Cramer numerator and denominator bound for a small rational point in dimension `s`. -/
@[expose] def offlinePointCap (s K : ℕ) : ℕ := s.factorial * (K ^ (s + 2)) ^ s

/-- Height bound for evaluating an affine family at a small rational point. -/
@[expose] def offlineValueCap (s C Y : ℕ) : ℕ := (s + 1) * ((C + 1) * (Y + 1)) ^ (s + 2)

/-- `offlinePointCap` is monotone in the dimension parameter `s`. -/
theorem offlinePointCap_mono {s t K : ℕ} (hst : s ≤ t) (hK : 0 < K) :
    offlinePointCap s K ≤ offlinePointCap t K := by
  unfold offlinePointCap
  apply Nat.mul_le_mul (Nat.factorial_le hst)
  calc
    _ ≤ (K ^ (t + 2)) ^ s :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right hK (Nat.add_le_add_right hst 2)) s
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hK) hst

/-- `offlineValueCap` is monotone in all three arguments. -/
theorem offlineValueCap_mono {s t C D Y Z : ℕ} (hst : s ≤ t) (hCD : C ≤ D) (hYZ : Y ≤ Z) :
    offlineValueCap s C Y ≤ offlineValueCap t D Z := by
  unfold offlineValueCap
  apply Nat.mul_le_mul (Nat.add_le_add_right hst 1)
  calc
    _ ≤ ((D + 1) * (Z + 1)) ^ (s + 2) := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.add_le_add_right hCD 1) (Nat.add_le_add_right hYZ 1)) _
    _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.add_le_add_right hst 2)

/-- Adding `1` to a number at most `2 ^ n` stays within `2 ^ (n + 1)`. -/
theorem add_one_le_next_pow {a n : ℕ} (h : a ≤ 2 ^ n) : a + 1 ≤ 2 ^ (n + 1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos n
  omega

private theorem row_le_envelope (B E Z : ℕ) (hZ : 0 < Z) (he : E ≤ Z)
    (hc : 2 * E ≤ Z) (hb : B + 17 ≤ Z) : offlineRowCap B E ≤ 16 * Z ^ 6 := by
  have hc4 : (2 * E) ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hc 4
  have hec := Nat.mul_le_mul he hc4
  have h4c := Nat.mul_le_mul_left 4 hc
  calc
    _ ≤ 1 + (4 * Z) * Z ^ 4 + Z ^ 4 + (Z + 4 * Z) * (Z * Z ^ 4) + Z * Z ^ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul h4c hc4) 1) hc4)
        (Nat.mul_le_mul (Nat.add_le_add hb h4c) hec)) hec
    _ = 1 + 4 * Z ^ 5 + Z ^ 4 + 5 * Z ^ 6 + Z ^ 5 := by ring
    _ ≤ 16 * Z ^ 6 := by
      have hp : 0 < Z ^ 6 := Nat.pow_pos hZ
      have h4 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by decide)
      have h5 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by decide)
      omega

private theorem row_le_power (B n k : ℕ) (hn : n + 1 ≤ k) (hb : B + 17 ≤ k) :
    offlineRowCap B (2 ^ n) ≤ 2 ^ (4 + k * 6) := by
  have he : (2 : ℕ) ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2 * (2 : ℕ) ^ n ≤ 2 ^ k :=
    (pow_succ' 2 n).symm.le.trans (Nat.pow_le_pow_right (by decide) hn)
  have hcap := row_le_envelope B (2 ^ n) (2 ^ k) (Nat.two_pow_pos _) he hc
    (hb.trans k.lt_two_pow_self.le)
  calc
    _ ≤ (2 : ℕ) ^ 4 * ((2 : ℕ) ^ k) ^ 6 := hcap
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- Power-of-two envelope for `offlineRowCap B (2 ^ (B + 7))`. -/
theorem offlineRowCap_le_two_pow (B : ℕ) :
    offlineRowCap B (2 ^ (B + 7)) ≤ 2 ^ (4 + (B + 17) * 6) :=
  row_le_power B (B + 7) (B + 17) (by omega) (le_refl _)

/-- Power-of-two envelope for `offlinePointCap s K`. -/
theorem offlinePointCap_le_two_pow (s : ℕ) {K k : ℕ} (hK : K ≤ 2 ^ k) :
    offlinePointCap s K ≤ 2 ^ (s * s + k * (s + 2) * s) := by
  have hf : s.factorial ≤ (2 ^ s) ^ s :=
    (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left s.lt_two_pow_self.le s)
  unfold offlinePointCap
  calc
    _ ≤ (2 ^ s) ^ s * ((2 ^ k) ^ (s + 2)) ^ s :=
      Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.pow_le_pow_left hK _) _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc k]

/-- Explicit dimension-polynomial bit-length bound for offline minor-log assignments. -/
@[expose] def offlineValueBits (N : ℕ) : ℕ :=
  let B := 100 * (N + 1) ^ 3
  let s := (N + 1) ^ 6
  let k := 4 + (B + 17) * 6
  let y := s * s + k * (s + 2) * s
  s + 1 + (B + 9 + (y + 1)) * (s + 2)

/-- `offlineValueCap` at the Section 3 parameters is bounded by `2 ^ offlineValueBits N`. -/
theorem offlineValueCap_le_two_pow (N : ℕ) :
    let B := 100 * (N + 1) ^ 3
    let E := 2 ^ (B + 7)
    let s := (N + 1) ^ 6
    let C := 2 * E
    let Y := offlinePointCap s (offlineRowCap B E)
    offlineValueCap s C Y ≤ 2 ^ offlineValueBits N := by
  let B := 100 * (N + 1) ^ 3
  let E := 2 ^ (B + 7)
  let s := (N + 1) ^ 6
  let C := 2 * E
  let k := 4 + (B + 17) * 6
  let Y := offlinePointCap s (offlineRowCap B E)
  let y := s * s + k * (s + 2) * s
  change (s + 1) * ((C + 1) * (Y + 1)) ^ (s + 2) ≤ 2 ^ (s + 1 + (B + 9 + (y + 1)) * (s + 2))
  have hC : C + 1 ≤ 2 ^ (B + 9) := add_one_le_next_pow (pow_succ' 2 (B + 7)).symm.le
  have hY : Y + 1 ≤ 2 ^ (y + 1) :=
    add_one_le_next_pow (offlinePointCap_le_two_pow s (offlineRowCap_le_two_pow B))
  calc
    _ ≤ 2 ^ (s + 1) * ((2 ^ (B + 9)) * (2 ^ (y + 1))) ^ (s + 2) :=
      Nat.mul_le_mul (s + 1).lt_two_pow_self.le (Nat.pow_le_pow_left (Nat.mul_le_mul hC hY) _)
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add]

/-- Single-monomial upper bound `offlineValueBits N ≤ 6689 * (N + 1) ^ 21`. -/
theorem offlineValueBits_le (N : ℕ) : offlineValueBits N ≤ 6689 * (N + 1) ^ 21 := by
  let u := N + 1
  have hu : 0 < u := Nat.succ_pos _
  have hpow (d : ℕ) (hd : d ≤ 21) : u ^ d ≤ u ^ 21 := Nat.pow_le_pow_right hu hd
  have hp : 0 < u ^ 21 := Nat.pow_pos hu
  calc
    offlineValueBits N = 600 * u ^ 21 + 107 * u ^ 18 + 2400 * u ^ 15 + 426 * u ^ 12 +
        2500 * u ^ 9 + 435 * u ^ 6 + 200 * u ^ 3 + 21 := by
      change u ^ 6 + 1 + (100 * u ^ 3 + 9 +
        (u ^ 6 * u ^ 6 + (4 + (100 * u ^ 3 + 17) * 6) * (u ^ 6 + 2) * u ^ 6 + 1)) *
        (u ^ 6 + 2) = _
      ring
    _ ≤ 6689 * u ^ 21 := by
      have h18 := hpow 18 (by decide)
      have h15 := hpow 15 (by decide)
      have h12 := hpow 12 (by decide)
      have h9 := hpow 9 (by decide)
      have h6 := hpow 6 (by decide)
      have h3 := hpow 3 (by decide)
      omega

end OfflineBudgets

section OfflineTheorem

/-- One small rational point of the clipping polyhedron supplies a height-bounded simultaneous
rational assignment for all 4-term clipped comparisons. -/
theorem exists_offline_assignment_of_family {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : AffineFamily ι κ) (l : ι → ℝ) (y : κ → ℝ)
    (B E s : ℕ) (hE : 0 < E) (hs : Fintype.card κ ≤ s)
    (happrox : ∀ u, |F.eval y u - l u| ≤ 1 / (E : ℝ))
    (hc : ∀ u j, (F.coefficient u j).num.natAbs ≤ 2 * E ∧ (F.coefficient u j).den ≤ 2 * E)
    (ho : ∀ u, (F.offset u).num.natAbs ≤ 2 * E ∧ (F.offset u).den ≤ 2 * E) :
    ∃ f : ι → ℚ,
      (∀ i, (f i).num.natAbs ≤ offlineValueCap s (2 * E) (offlinePointCap s (offlineRowCap B E)) ∧
        (f i).den ≤ offlineValueCap s (2 * E) (offlinePointCap s (offlineRowCap B E))) ∧
      ∀ a : ι → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun i => (f i : ℝ))) - clip B (intForm a l)| ≤ 17 * (1 / (E : ℝ)) := by
  classical
  let η := (1 / (E : ℚ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηcast : (η : ℝ) = 1 / (E : ℝ) := by simp [η]
  let A := clippingMatrix F (B : ℚ) η l
  let b := clippingRhs F (B : ℚ) η l
  let K := offlineRowCap B E
  have hK : 0 < K := by simp only [K, offlineRowCap]; omega
  have hC : 0 < 2 * E := by omega
  have abs_from_num (q : ℚ) {c : ℕ} (h : q.num.natAbs ≤ c) : |q| ≤ (c : ℚ) :=
    (Cslib.ForMathlib.Rat.abs_le_natAbs_num q).trans (by exact_mod_cast h)
  have ⟨hA, hb⟩ := clipping_entries_bounds F B η l hC
    (fun u j => ⟨abs_from_num _ (hc u j).1, (hc u j).2⟩)
    (fun u => ⟨abs_from_num _ (ho u).1, (ho u).2⟩)
    (fun a t => comparisonRow_endpoint_bounds B E hE (intForm a.val l) t)
  have hAk (t j) : (A t j).num.natAbs ≤ K ∧ (A t j).den ≤ K := by
    have h := hA t j
    change _ ≤ K ∧ _ ≤ K
    dsimp only [K, offlineRowCap, A]
    omega
  have hbk (t) : (b t).num.natAbs ≤ K ∧ (b t).den ≤ K := by
    have h := hb t
    dsimp only [K, offlineRowCap, b]
    omega
  have hreal := (comparisonRows_iff_mulVec_le F B η l y).mp
    (affineFamily_comparisonRows_feasible F y l l B η hη
      (fun u => (hηcast ▸ happrox u)) (fun u => by simp [hη.le]))
  obtain ⟨v, hv, hheight⟩ := exists_small_rat_feasible A b hK hAk hbk ⟨y, hreal⟩
  have hheight' (j) :
      (v j).num.natAbs ≤ offlinePointCap s K ∧ (v j).den ≤ offlinePointCap s K := by
    obtain ⟨hn, hd⟩ := hheight j
    exact ⟨hn.trans (offlinePointCap_mono hs hK), hd.trans (offlinePointCap_mono hs hK)⟩
  refine ⟨F.evalRat v, fun i => affine_evalRat_height F v i s (2 * E) (offlinePointCap s K) hs
    (hc i) (ho i) hheight', ?_⟩
  have hvr : A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j => (v j : ℝ)) ≤ fun t => (b t : ℝ) := by
    intro t
    change (∑ j, (A t j : ℝ) * (v j : ℝ)) ≤ (b t : ℝ)
    exact_mod_cast (hv t : (∑ j, A t j * v j) ≤ b t)
  have hr := (comparisonRows_iff_mulVec_le F B η l (fun j => (v j : ℝ))).mpr hvr
  intro a ha
  simpa only [AffineFamily.cast_evalRat, hηcast, Rat.cast_natCast] using
    comparisonRow_abs_clip_sub_le (B := (B : ℚ)) (by positivity) hη (hr a ha)

/-- Any dissociation cardinality bound `≤ s` yields a height-bounded simultaneous rational
assignment for all clipped 4-term comparisons. -/
theorem exists_offline_assignment_of_dissociated_bound {ι : Type*} [Fintype ι]
    (l : ι → ℝ) (B E s : ℕ) (hE : 0 < E)
    (hd : ∀ I : Finset ι, IsDissociated l I → I.card ≤ s) :
    ∃ f : ι → ℚ,
      (∀ i, (f i).num.natAbs ≤ offlineValueCap s (2 * E) (offlinePointCap s (offlineRowCap B E)) ∧
        (f i).den ≤ offlineValueCap s (2 * E) (offlinePointCap s (offlineRowCap B E))) ∧
      ∀ a : ι → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun i => (f i : ℝ))) - clip B (intForm a l)| ≤ 17 * (1 / (E : ℝ)) := by
  classical
  let U := (Finset.univ : Finset ι)
  have hnone : IsDissociated l ∅ := by
    intro A hA B hB hne
    exact (hne ((Finset.subset_empty.mp hA).trans (Finset.subset_empty.mp hB).symm)).elim
  let zeroFamily : AffineFamily U (∅ : Finset ι) := ⟨fun _ _ => 0, fun _ => 0⟩
  obtain ⟨I, _, _, hI, F, hF, _, hc, ho⟩ := exists_completed_affineFamily l U ∅
    (Finset.empty_subset _) hnone E 0 hE ∅ zeroFamily (by simp) (by simp) (by simp)
  let lift := fun i : ι => (⟨i, Finset.mem_univ i⟩ : U)
  let G : AffineFamily ι I := ⟨fun i => F.coefficient (lift i), fun i => F.offset (lift i)⟩
  apply exists_offline_assignment_of_family G l (fun i => l i) B E s hE (by simpa using hd I hI)
  · intro i; exact hF (lift i)
  · intro i j; simpa [G] using hc (lift i) j
  · intro i; simpa [G] using ho (lift i)

open scoped Classical in
/-- **Offline Logarithmic Minor Compression (component of Theorem 4, §4.2, p. 16; proof in §5)** of
[OpenAI2026StronglyPolynomialLP]: for any pair of matrices `(D, E)` with `rD + rE = N ≥ 1` over a
ring `R` embedded into `ℝ`, there exists a single rational assignment `f : NonzeroPairMinor D E → ℚ`
of bit-length at most `offlineValueBits N ≤ 6689 * (N + 1) ^ 21` that approximates every clipped
4-term integer combination of `log₂ |det|` within `2 ^ (-B)` at dimension-fixed precision `B`. -/
theorem exists_bounded_minor_log_assignment {R : Type*} [CommRing R] {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) R) (E : Matrix (Fin rE) (Fin N) R)
    (hN : 1 ≤ N) (hrows : rD + rE = N) (v : R →+* ℝ) (hv : Function.Injective v) :
    let B : ℕ := 100 * (N + 1) ^ 3
    let l := fun i : NonzeroPairMinor D E => Real.logb 2 (|v (pairMinorValue D E i.val)|)
    ∃ f : NonzeroPairMinor D E → ℚ,
      (∀ i, |f i| ≤ ((2 : ℕ) ^ offlineValueBits N : ℕ) ∧
        (f i).num.natAbs ≤ 2 ^ offlineValueBits N ∧ (f i).den ≤ 2 ^ offlineValueBits N) ∧
      ∀ a : NonzeroPairMinor D E → ℤ, (∑ i, |(a i : ℝ)|) ≤ 4 →
        |clip B (intForm a (fun i => (f i : ℝ))) - clip B (intForm a l)| ≤ 1 / (2 : ℝ) ^ B := by
  classical
  let B := 100 * (N + 1) ^ 3
  let G := 2 ^ (B + 7)
  let s := (N + 1) ^ 6
  let l := fun i : NonzeroPairMinor D E => Real.logb 2 (|v (pairMinorValue D E i.val)|)
  have hG : 0 < G := by dsimp [G]; positivity
  have hcard (I : Finset (NonzeroPairMinor D E)) (hI : IsDissociated l I) : I.card ≤ s := by
    have h := dissociated_nonzeroPairMinor_card_le D E hN hrows v hv I l
      (fun i _ => by dsimp [l]; simp only [sub_self, abs_zero]; positivity) hI
    have hs : (I.card : ℝ) ≤ ((N : ℝ) + 1) ^ 6 := h.trans (log_bound_lt_cutoff N).le
    exact_mod_cast hs
  obtain ⟨f, hheight, hclip⟩ := exists_offline_assignment_of_dissociated_bound l B G s hG hcard
  refine ⟨f, ?_, ?_⟩
  · intro i
    obtain ⟨hn, hd⟩ := hheight i
    have hpow := offlineValueCap_le_two_pow N
    have hn' : (f i).num.natAbs ≤ 2 ^ offlineValueBits N := hn.trans hpow
    have hd' : (f i).den ≤ 2 ^ offlineValueBits N := hd.trans hpow
    exact ⟨(Cslib.ForMathlib.Rat.abs_le_natAbs_num _).trans (by exact_mod_cast hn'), hn', hd'⟩
  · intro a ha
    apply (hclip a ha).trans
    change 17 * (1 / ((2 ^ (B + 7) : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ B
    push_cast
    rw [pow_add]
    have hp : (0 : ℝ) < 2 ^ B := by positivity
    field_simp
    norm_num

end OfflineTheorem

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
