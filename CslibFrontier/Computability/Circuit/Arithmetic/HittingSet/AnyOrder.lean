/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConcentratingShiftSet
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP.SplitRank
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.HittingSet
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.SetMultilinear

/-!
# Hitting sets for any-order ROABPs (multilinear and bounded individual degree)

Over a field of characteristic zero, this module constructs explicit hitting sets for polynomials
computed by read-once oblivious algebraic branching programs (ROABPs) of width `w` in every
variable order, both in the multilinear setting and for any bounded individual degree `δ`:

1. **Multilinear any-order ROABPs (`anyOrderHittingSet`):** a set of size polynomial in `n` and
   `w` (`card_anyOrderHittingSet_le`) hitting every nonzero multilinear polynomial of split rank
   at most `w` across every variable split (`isHittingSet_anyOrderHittingSet`) and in particular
   every multilinear any-order ROABP of width `w` (`isHittingSet_anyOrderHittingSet_roabp`,
   [Shpilka2026, Theorem 1.1] in characteristic zero). It combines `concentratingShifts` with
   `setPartitionedHittingSetEquiv` along `Equiv.refl (Fin n)` (every variable its own block), with
   exact membership given by `mem_anyOrderHittingSet`.
2. **Bounded individual degree (`boundedDegreeHittingSet`):** for individual degree at most `δ`,
   combining `boundedDegreeShifts`, `Cslib.perfectHashFamily`, `colorHittingSet`, and
   `exists_eval_ne_zero_of_eval_colorComponent_ne_zero` gives a hitting set of size polynomial in
   `n` and `w` for each fixed `δ` (`card_boundedDegreeHittingSet_le`) for split rank at most `w`
   (`isHittingSet_boundedDegreeHittingSet`) and for any-order ROABPs of width `w` and individual
   degree at most `δ` (`isHittingSet_boundedDegreeHittingSet_roabp`). The bounded-degree
   construction here predates [Shpilka2026Rev1]; a bound jointly polynomial in `n`, `w`, and `δ`
   remains open [Shpilka2026Rev1, §5, item 1].

## Main definitions

* `anyOrderHittingSet`: the polynomial-size hitting set for multilinear any-order ROABPs.
* `boundedDegreeHittingSet`: the hitting set for any-order ROABPs of individual degree at most `δ`.

## Main results

* `isHittingSet_anyOrderHittingSet`, `card_anyOrderHittingSet_le`,
  `isHittingSet_anyOrderHittingSet_roabp`: multilinear hitting set and size bound.
* `isHittingSet_boundedDegreeHittingSet`, `card_boundedDegreeHittingSet_le`,
  `isHittingSet_boundedDegreeHittingSet_roabp`: bounded-individual-degree hitting set and size
  bound.

## References

* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], November 9 version, Theorem 1.1, §3, and §4, item 1 (unrefereed preprint)
* [A. Shpilka, *Polynomial-size hitting sets for any-order read-once algebraic branching
  programs with bounded individual degrees*][Shpilka2026Rev1], November 21 revision, abstract,
  Theorem 1.1 (p. 3), and §5, item 1 (p. 14)
* [M. A. Forbes, R. Saptharishi, A. Shpilka, *Pseudorandomness for multilinear read-once
  algebraic branching programs, in any order*][ForbesSaptharishiShpilka2014]
-/

/-! ## Multilinear any-order ROABPs -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

variable (F : Type*) [Field F] [CharZero F] (n w : ℕ)

/-- The hitting set for multilinear polynomials in `n` variables of split rank at most `w`
across every split: the points of `setPartitionedHittingSetEquiv` along `Equiv.refl (Fin n)`, with
every variable a block of its own, built from the concentrating shifts for the perfect hash family
with `⌊lg w⌋ + 1` colours. -/
noncomputable def anyOrderHittingSet : Finset (Fin n → F) :=
  setPartitionedHittingSetEquiv F (Equiv.refl (Fin n)) id
    (concentratingShifts F (perfectHashFamily n (Nat.log 2 w + 1))) (Nat.log 2 w) w

variable {F n w}

/-- Exact membership characterization of `anyOrderHittingSet F n w`. -/
theorem mem_anyOrderHittingSet {x : Fin n → F} :
    x ∈ anyOrderHittingSet F n w ↔
      x ∈ concentratingShifts F (perfectHashFamily n (Nat.log 2 w + 1)) ∨
        ∃ r ≤ Nat.log 2 w,
          ∃ a ∈ concentratingShifts F (perfectHashFamily n (Nat.log 2 w + 1)),
          ∃ h ∈ perfectHashFamily n r,
          ∃ J : Finset (Fin r),
          ∃ b ∈ logHittingSet F n (2 ^ r * w) n,
          ∃ t ≤ n,
          x = fun v => a v + if h v ∈ J then 0 else (t : F) * b v :=
  mem_setPartitionedHittingSetEquiv (e := Equiv.refl (Fin n)) (blk := id)

/-- **Hitting set for multilinear polynomials of small split rank.** Over a field of
characteristic zero, `anyOrderHittingSet F n w` hits every multilinear polynomial in `n`
variables that is a sum of `w` products across every split of its variables. -/
theorem isHittingSet_anyOrderHittingSet :
    IsHittingSet (anyOrderHittingSet F n w)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧
        ∀ U : Finset (Fin n), SplitRankLE (U : Set (Fin n)) w f} := by
  rintro f ⟨hmul, hsplit⟩ hf0
  obtain ⟨a, ha, m, hm, hmL⟩ :=
    exists_mem_concentratingShifts_perfectHashFamily hf0 hmul fun Y _ => hsplit Y
  exact exists_mem_setPartitionedHittingSetEquiv_eval_ne_zero (Equiv.refl (Fin n))
    (isSetPartitioned_id_iff.2 hmul) hsplit ha hm hmL

variable (F n w) in
/-- The hitting set has size polynomial in `n` and `w`: with `L = ⌊lg w⌋`, at most
`(n² 2 ^ (25 (L + 1)) + 1) (n 2 ^ (L + 1) + 1)` shifts, each with at most
`1 + ∑ r ≤ L, n 2 ^ (25 r) 2 ^ r (n (n (2 ^ r w)² + 2 ^ r w) + 1) (n + 1)` points. -/
theorem card_anyOrderHittingSet_le :
    (anyOrderHittingSet F n w).card ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) *
        (1 + ∑ r ∈ range (Nat.log 2 w + 1), n * 2 ^ (25 * r) *
          (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))) :=
  (card_setPartitionedHittingSetEquiv_le _ _ _ _ _).trans
    (Nat.mul_le_mul_right _ (card_concentratingShifts_perfectHashFamily_le n w))

/-! ### Read-once oblivious branching programs -/

section ROABP

variable {F : Type*} [Field F] {n w : ℕ}

/-- **Polynomial-size hitting sets for multilinear any-order ROABPs** ([Shpilka2026],
Theorem 1.1, in characteristic zero). `anyOrderHittingSet F n w` hits every multilinear
polynomial in `n` variables computed by width-`w` read-once oblivious branching programs in
every variable order. -/
theorem isHittingSet_anyOrderHittingSet_roabp [CharZero F] :
    IsHittingSet (anyOrderHittingSet F n w)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧ IsAnyOrderROABP w f} :=
  fun f hf => isHittingSet_anyOrderHittingSet f ⟨hf.1, hf.2.splitRankLE⟩

private example :
    anyOrderHittingSet ℚ 2 1 = (range 5).image (fun (τ : ℕ) (_ : Fin 2) => (τ : ℚ)) ∧
      (fun i : Fin 2 => (logCurve ℚ 2 36 i).eval 1) ∈ anyOrderHittingSet ℚ 2 2 := by
  constructor
  · have hlog : Nat.log 2 1 = 0 := by decide
    have hP : perfectHashFamily 2 1 = {fun _ => 0} := perfectHashFamily_one (by decide)
    have hseed (s τ : ℕ) (j : Fin 2) :
        ((seedPoint ℚ 1 ({fun _ => 0} : Finset (Fin 2 → Fin 1)) j).eval
          (Polynomial.C (s : ℚ))).eval (τ : ℚ) = (τ : ℚ) := by
      rw [eval_eval_C_seedPoint]
      have hc : ({fun _ => 0} : Finset (Fin 2 → Fin 1)).card = 1 := card_singleton _
      let e₀ : Fin ({fun _ => 0} : Finset (Fin 2 → Fin 1)).card := ⟨0, by omega⟩
      rw [Fintype.sum_eq_single e₀ fun e he => absurd (Fin.ext (by omega)) he]
      have her : univ.erase e₀ = ∅ := eq_empty_iff_forall_notMem.2 fun e he =>
        (mem_erase.1 he).1 (Fin.ext (by omega))
      have hz (z : Fin 1) : (z : ℕ) = 0 := by omega
      rw [her, prod_empty, one_mul, hz, pow_zero, pow_one]
    ext x
    rw [mem_anyOrderHittingSet, hlog, zero_add, hP, concentratingShifts_eq,
      mem_boundedDegreeShifts, mem_image]
    constructor
    · rintro (⟨s, -, τ, hτ, rfl⟩ | ⟨r, hr, -, -, h, hh, -⟩)
      · exact ⟨τ, mem_range.2 (by omega), funext fun j => (hseed s τ j).symm⟩
      · rw [perfectHashFamily_eq_empty (.inr (Nat.le_zero.1 hr))] at hh
        exact absurd hh (notMem_empty _)
    · rintro ⟨τ, hτ, rfl⟩
      refine .inl ⟨0, Nat.zero_le _, τ, ?_, funext fun j => (hseed 0 τ j).symm⟩
      have := mem_range.1 hτ
      omega
  · have hlog : Nat.log 2 2 = 1 := by decide
    have h0 : (fun _ : Fin 2 => (0 : ℚ)) ∈
        concentratingShifts ℚ (perfectHashFamily 2 2) := by
      rw [concentratingShifts_eq, mem_boundedDegreeShifts]
      refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, funext fun j => ?_⟩
      rw [eval_eval_C_seedPoint, Nat.cast_zero]
      symm
      exact Finset.sum_eq_zero fun e _ => by
        rw [zero_pow (pow_ne_zero _ (by decide)), mul_zero]
    have hb : (fun i : Fin 2 => (logCurve ℚ 2 36 i).eval 1) ∈ logHittingSet ℚ 2 (2 ^ 1 * 2) 2 := by
      rw [logHittingSet]
      simp only [mem_image]
      refine ⟨1, mem_range.2 (by decide), funext fun i => ?_⟩
      rw [Nat.cast_one]
      rfl
    refine mem_anyOrderHittingSet.2 (.inr ⟨1, hlog.ge, fun _ => 0, by rwa [hlog],
      fun _ => 0, (perfectHashFamily_one (n := 2) (by decide)).symm ▸ mem_singleton_self _,
      ∅, _, hb, 1, by decide, funext fun v => ?_⟩)
    rw [ite_eq_right (notMem_empty _), Nat.cast_one, one_mul, zero_add]

end ROABP

end Cslib.Circuits.Arithmetic

end

/-! ## Any-order ROABPs of bounded individual degree -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

variable (F : Type*) [Field F] [CharZero F] (n w δ : ℕ)

open scoped Classical in
/-- The hitting set for polynomials in `n` variables of individual degree at most `δ` and split
rank at most `w` across every split: the concentrating shifts `a₀`, together with the points
`a₀ + z • y ⊙ x`, where `h` is a colouring with `r ≤ ⌊lg w⌋` colours from the perfect hash
family, `x` is a point of `colorHittingSet F h w (δ * n) δ`, `y` scales the variables of each
colour by `0, …, δ`, and `z = 0, …, δ * n`. -/
noncomputable def boundedDegreeHittingSet : Finset (Fin n → F) :=
  boundedDegreeShifts F δ (perfectHashFamily n (Nat.log 2 w + 1)) ∪
    (range (Nat.log 2 w + 1)).biUnion fun r =>
      (boundedDegreeShifts F δ (perfectHashFamily n (Nat.log 2 w + 1)) ×ˢ
        (perfectHashFamily n r).sigma (fun h => colorHittingSet F h w (δ * n) δ) ×ˢ
        (univ : Finset (Fin r → Fin (δ + 1))) ×ˢ range (δ * n + 1)).image
        fun ⟨a₀, ⟨h, x⟩, y, z⟩ v => a₀ v + (z : F) * ((y (h v) : ℕ) : F) * x v

variable {F n w δ}

/-- **Hitting set for bounded individual degree and small split rank.** Over a field of
characteristic zero, `boundedDegreeHittingSet F n w δ` hits every polynomial in `n` variables
of individual degree at most `δ` that is a sum of `w` products across every split of its
variables. -/
theorem isHittingSet_boundedDegreeHittingSet :
    IsHittingSet (boundedDegreeHittingSet F n w δ)
      {f | (∀ i, f.degreeOf i ≤ δ) ∧
        ∀ U : Finset (Fin n), SplitRankLE (U : Set (Fin n)) w f} := by
  classical
  rintro f ⟨hdeg, hsplit⟩ hf0
  obtain ⟨a₀, ha₀, m, hm, hmL⟩ := exists_mem_boundedDegreeShifts
    (isPerfectHashFamily_perfectHashFamily n _ (Nat.succ_pos _))
    (Nat.lt_pow_succ_log_self (by norm_num) w) hf0 hdeg fun Y _ => hsplit Y
  set G := shift a₀ f with hG
  have hGdeg : ∀ i, G.degreeOf i ≤ δ := fun i => (degreeOf_shift_le a₀ f i).trans (hdeg i)
  have hGtot : G.totalDegree ≤ δ * n := by
    simpa only [Fintype.card_fin, Nat.mul_comm n δ] using
      totalDegree_le_card_mul_of_degreeOf_le hGdeg
  rcases Nat.eq_zero_or_pos m.support.card with h0 | hpos
  · refine ⟨a₀, mem_union_left _ ha₀, ?_⟩
    have hm0 : m = 0 := Finsupp.support_eq_empty.1 (card_eq_zero.1 h0)
    rw [← coeff_zero_shift]
    exact hm0 ▸ mem_support_iff.1 hm
  · obtain ⟨h, hh, hinj⟩ := isPerfectHashFamily_perfectHashFamily n _ hpos m.support rfl
    set ε := Finsupp.weight (colorWeight h) m with hεdef
    -- every colour is the colour of exactly one variable of `m`
    have hε : ∀ i, ε i ≤ δ := by
      intro i
      have hsurj : m.support.image h = univ :=
        eq_univ_of_card _ (by rw [card_image_of_injOn hinj, Fintype.card_fin])
      obtain ⟨v, hv, hvi⟩ := mem_image.1 (hsurj ▸ mem_univ i)
      rw [hεdef, weight_colorWeight_apply, ← Finset.sum_filter, Finset.sum_eq_single_of_mem v
        (mem_filter.2 ⟨hv, hvi⟩) fun u hu hne =>
          absurd (hinj (mem_filter.1 hu).1 hv ((mem_filter.1 hu).2.trans hvi.symm)) hne]
      exact (monomial_le_degreeOf v hm).trans (hGdeg v)
    set g := colorComponent h ε G with hg
    have hsub : g.support ⊆ G.support := fun d hd => by
      rw [hg, colorComponent, support_weightedHomogeneousComponent] at hd
      exact Finset.mem_of_mem_filter d hd
    have hg0 : g ≠ 0 := fun h0 => mem_support_iff.1 hm (by
      have hc : g.coeff m = G.coeff m := by
        rw [hg, colorComponent, coeff_weightedHomogeneousComponent, ite_eq_left rfl]
      rw [← hc, h0]
      rfl)
    have hgsplit : ∀ I : Finset (Fin m.support.card),
        SplitRankLE (h ⁻¹' (I : Set (Fin m.support.card))) w g := fun I => by
      have hI := (hsplit (univ.filter fun v => h v ∈ I)).shift a₀
      have hset : ((univ.filter fun v => h v ∈ I : Finset (Fin n)) : Set (Fin n)) =
          h ⁻¹' (I : Set (Fin m.support.card)) := by
        ext v
        simp
      rw [hset] at hI
      exact splitRankLE_colorComponent h ε I hI
    obtain ⟨x, hx, hxg⟩ := exists_mem_colorHittingSet_eval_ne_zero F h hε hg0
      (weightedHomogeneousComponent_isWeightedHomogeneous ε G) hgsplit
      ((totalDegree_le_of_support_subset hsub).trans hGtot)
    obtain ⟨z, hz, y, hy, hzy⟩ := exists_eval_ne_zero_of_eval_colorComponent_ne_zero h ε
      (Λ := (range (δ * n + 1)).image Nat.cast)
      (by
        rw [card_image_of_injective _ Nat.cast_injective, card_range]
        exact Nat.lt_succ_of_le hGtot) hxg
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    rw [eval_shift] at hzy
    refine ⟨_, mem_union_right _ (mem_biUnion.2 ⟨m.support.card,
      mem_range.2 hmL, mem_image.2
        ⟨(a₀, ⟨h, x⟩, fun i => ⟨y i, Nat.lt_succ_of_le ((hy i).trans (hε i))⟩, z'),
          ?_, rfl⟩⟩), ?_⟩
    · simp only [mem_product, mem_sigma, mem_univ, true_and]
      exact ⟨ha₀, ⟨hh, hx⟩, hz'⟩
    · have hpt : (fun v => a₀ v + (z' : F) * ((y (h v) : ℕ) : F) * x v) =
          fun i => (z' : F) * (y (h i) : F) * x i + a₀ i := funext fun v => add_comm _ _
      rw [hpt]
      exact hzy

variable (F n w δ) in
/-- The size of the hitting set: with `L = ⌊lg w⌋`, the number of shifts times
`1 + ∑ r ≤ L, n 2 ^ (25 r) B(r) ^ δ (δ + 1) ^ r (δ n + 1)`, where
`B(r) = (r (n (2 ^ r w)² + 2 ^ r w) + 1) (δ n + 1) 2 ^ r`. For fixed `δ` this is polynomial in
`n` and `w`. -/
theorem card_boundedDegreeHittingSet_le :
    (boundedDegreeHittingSet F n w δ).card ≤
      (n * δ * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) *
        (n * δ * (δ + 1) ^ (Nat.log 2 w + 1) + 1) *
        (1 + ∑ r ∈ range (Nat.log 2 w + 1), n * 2 ^ (25 * r) *
          ((r * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (δ * n + 1) * 2 ^ r) ^ δ *
            ((δ + 1) ^ r * (δ * n + 1))) := by
  classical
  unfold boundedDegreeHittingSet
  set A := boundedDegreeShifts F δ (perfectHashFamily n (Nat.log 2 w + 1)) with hA
  have hAcard : A.card ≤ (n * δ * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) *
      (n * δ * (δ + 1) ^ (Nat.log 2 w + 1) + 1) :=
    (card_boundedDegreeShifts_le δ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (card_perfectHashFamily_le _ _)) _))
  refine ((card_union_le _ _).trans ?_).trans (Nat.mul_le_mul_right _ hAcard)
  rw [mul_add, mul_one, mul_sum]
  refine add_le_add_right (card_biUnion_le.trans (sum_le_sum fun r _ => card_image_le.trans ?_)) _
  simp only [card_product, card_sigma, card_univ, Fintype.card_fin, card_range, Fintype.card_pi,
    prod_const]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
  calc ∑ h ∈ perfectHashFamily n r, (colorHittingSet F h w (δ * n) δ).card
      ≤ ∑ _h ∈ perfectHashFamily n r,
          ((r * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (δ * n + 1) * 2 ^ r) ^ δ :=
        sum_le_sum fun h _ => card_colorHittingSet_le F h w (δ * n) δ
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_perfectHashFamily_le n r)

/-- **Hitting sets for any-order ROABPs of fixed individual degree.** Over a
field of characteristic zero, `boundedDegreeHittingSet F n w δ` hits every polynomial in `n`
variables of individual degree at most `δ` computed by width-`w` read-once oblivious branching
programs in every variable order. -/
theorem isHittingSet_boundedDegreeHittingSet_roabp :
    IsHittingSet (boundedDegreeHittingSet F n w δ)
      {f | (∀ i, f.degreeOf i ≤ δ) ∧ IsAnyOrderROABP w f} :=
  fun f hf => isHittingSet_boundedDegreeHittingSet f ⟨hf.1, hf.2.splitRankLE⟩

end Cslib.Circuits.Arithmetic

end
