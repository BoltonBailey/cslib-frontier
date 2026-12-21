/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# Pairwise independent hash families

A family of functions `h i : X → Y`, indexed by a seed `i` drawn uniformly from a finite type `ι`,
is *pairwise independent* (`Cslib.Probability.IsPairwiseIndependentHash`) if each value `h i x` is
uniformly distributed on `Y` and the values at any two distinct points are independent
[Arora and Barak, Definition 8.14][AroraBarak09]. Wegman and Carter call such families *strongly
universal₂* [WegmanCarter1981], after the universal families of [CarterWegman1979]. Probabilities
over the seed are densities `Finset.dens` of sets of seeds, and averages are uniform expectations
`𝔼 i`.

Fix a finite set `S ⊆ X` and a target `y : Y`. The size `N i = #{x ∈ S | h i x = y}` of the
*cell* of `y` has mean `μ = #S / |Y|` and second factorial moment
`𝔼 N (N - 1) = #S (#S - 1) / |Y|²`, so its variance is `μ (1 - 1 / |Y|) ≤ μ`, and Chebyshev's
inequality bounds its deviations. For the probability that `S` hits `y`:

* it is at most `μ` (`IsPairwiseIndependentHash.dens_filter_mem_image_le`), so at most `1 / k`
  when `k #S ≤ |Y|`;
* `S` misses `y` with probability at most `1 / μ`
  (`IsPairwiseIndependentHash.dens_filter_notMem_image_le`), so `S` hits `y` with probability at
  least `1 - 1 / k` when `#S ≥ k |Y|`;
* it is at least `μ - #S (#S - 1) / (2 |Y|²)` by inclusion–exclusion, hence at least `3 μ / 4` when
  `2 #S ≤ |Y|`: the analysis of the set lower bound protocol of Goldwasser and Sipser
  [GoldwasserSipser1986] in [Arora and Barak, Section 8.2][AroraBarak09].

The same argument shows that exactly one element of `S` hits `y` with probability at least
`μ - #S (#S - 1) / |Y|²`, hence at least `3 / 16` when `|Y| ≤ 4 #S ≤ 2 |Y|`: the lemma of Valiant
and Vazirani [ValiantVazirani1986] in [Arora and Barak, Section 17.4][AroraBarak09], where the bound
is `1 / 8`.

## Main definitions

* `Cslib.Probability.IsPairwiseIndependentHash`: pairwise independent hash families.

## Main results

* `Cslib.Probability.IsPairwiseIndependentHash.expect_card_filter_apply_eq`,
  `Cslib.Probability.IsPairwiseIndependentHash.expect_card_filter_mul_card_filter_sub_one`: the
  first two factorial moments of the size of a cell.
* `Cslib.Probability.IsPairwiseIndependentHash.expect_card_filter_sub_sq`: its variance.
* `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_le_abs_sub_le`: Chebyshev's inequality.
* `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_mem_image_le`,
  `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_notMem_image_le`: the probability that
  `S` hits a target is at most `μ`, and that it misses it at most `1 / μ`.
* `Cslib.Probability.IsPairwiseIndependentHash.three_quarters_mul_le_dens_filter_mem_image`: the
  hashing bound in the analysis of the set lower bound protocol.
* `Cslib.Probability.IsPairwiseIndependentHash.card_filter_mem_image_mul_le`,
  `Cslib.Probability.IsPairwiseIndependentHash.card_filter_notMem_image_mul_le`: the same two
  bounds in counts.
* `Cslib.Probability.IsPairwiseIndependentHash.four_mul_card_filter_notMem_image_le`,
  `Cslib.Probability.IsPairwiseIndependentHash.four_mul_card_filter_mem_image_le`: in counts, a
  target is missed by at most a quarter of the seeds when `#S ≥ 4 |Y|`, and hit by at most a
  quarter when `4 #S ≤ |Y|`.
* `Cslib.Probability.IsPairwiseIndependentHash.comp_seedEquiv`: relabelling seeds.
* `Cslib.Probability.IsPairwiseIndependentHash.three_sixteenths_le_dens_filter_card_filter_eq_one`:
  the Valiant–Vazirani lemma.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [J. L. Carter, M. N. Wegman, *Universal classes of hash functions*][CarterWegman1979]
* [M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*][WegmanCarter1981]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [L. G. Valiant, V. V. Vazirani, *NP is as easy as detecting unique
  solutions*][ValiantVazirani1986]
-/

@[expose] public section

namespace Cslib.Probability

open Finset
open scoped BigOperators

variable {ι X Y 𝕜 : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- A family of functions `h i : X → Y`, indexed by a seed `i : ι` drawn uniformly at random, is
*pairwise independent* if every value `h i x` is uniformly distributed on `Y`, and the values
`h i x₁` and `h i x₂` at distinct points are independent: a `1 / |Y|` fraction of the seeds sends
`x` to `y`, and a `1 / |Y|²` fraction sends `x₁ ≠ x₂` to `y₁` and `y₂`. The first condition
follows from the second unless `X` has exactly one element. -/
structure IsPairwiseIndependentHash (h : ι → X → Y) : Prop where
  /-- Every value is uniformly distributed. -/
  dens_filter_apply_eq (x : X) (y : Y) : dens {i | h i x = y} = (Fintype.card Y : ℚ≥0)⁻¹
  /-- The values at two distinct points are independent. -/
  dens_filter_apply_eq_and_apply_eq {x₁ x₂ : X} (hx : x₁ ≠ x₂) (y₁ y₂ : Y) :
    dens {i | h i x₁ = y₁ ∧ h i x₂ = y₂} = ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹

omit [Fintype Y] in
/-- `S` hits `y` exactly when the cell of `y` is nonempty. -/
private theorem mem_image_iff_card_filter_pos (f : X → Y) (S : Finset X) (y : Y) :
    y ∈ S.image f ↔ 0 < #{x ∈ S | f x = y} := by
  rw [mem_image, card_pos, filter_nonempty_iff]

/-- Inclusion–exclusion for a count `n`: `n - n (n - 1) / 2` is at most the indicator of `n ≠ 0`. -/
theorem natCast_sub_mul_sub_one_div_two_le [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (n : ℕ) :
    (n : 𝕜) - n * (n - 1) / 2 ≤ if 0 < n then 1 else 0 := by
  rcases n with _ | _ | n <;> simp
  nlinarith

/-- `n - n (n - 1)` is at most the indicator of `n = 1`. -/
private theorem natCast_sub_mul_sub_one_le [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (n : ℕ) : (n : 𝕜) - n * (n - 1) ≤ if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n <;> simp
  nlinarith

namespace IsPairwiseIndependentHash

variable {h : ι → X → Y}

/-- A pairwise independent family with a point `x : X` and a value `y : Y` has a seed. -/
theorem nonempty (hh : IsPairwiseIndependentHash h) (x : X) (y : Y) : Nonempty ι := by
  have : Nonempty Y := ⟨y⟩
  exact (dens_ne_zero (s := ({i | h i x = y} : Finset ι)).1
    (by simp [hh.dens_filter_apply_eq, Fintype.card_ne_zero])).elim fun i _ => ⟨i⟩

/-- Restricting a pairwise independent family along an injective map keeps it pairwise
independent. -/
theorem comp (hh : IsPairwiseIndependentHash h) {X' : Type*} {e : X' → X}
    (he : Function.Injective e) : IsPairwiseIndependentHash fun i => h i ∘ e where
  dens_filter_apply_eq x y := hh.dens_filter_apply_eq (e x) y
  dens_filter_apply_eq_and_apply_eq hx y₁ y₂ :=
    hh.dens_filter_apply_eq_and_apply_eq (he.ne hx) y₁ y₂

/-- **Relabelling seeds**: precomposing the seeds of a pairwise independent family with an
equivalence keeps it pairwise independent. -/
theorem comp_seedEquiv {ι' : Type*} [Fintype ι'] (hh : IsPairwiseIndependentHash h)
    (e : ι' ≃ ι) : IsPairwiseIndependentHash fun i => h (e i) where
  dens_filter_apply_eq x y :=
    (Fintype.dens_filter_comp_equiv e _).trans (hh.dens_filter_apply_eq x y)
  dens_filter_apply_eq_and_apply_eq hx y₁ y₂ :=
    (Fintype.dens_filter_comp_equiv e _).trans (hh.dens_filter_apply_eq_and_apply_eq hx y₁ y₂)

/-- **The mean cell size**: `#{x ∈ S | h i x = y}` has expectation `#S / |Y|`. -/
theorem expect_card_filter_apply_eq [Semifield 𝕜] [CharZero 𝕜] (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) :
    𝔼 i, (#{x ∈ S | h i x = y} : 𝕜) = #S / Fintype.card Y := by
  simp only [← sum_boole]
  rw [expect_sum_comm]
  simp [Fintype.expect_boole, hh.dens_filter_apply_eq, div_eq_mul_inv]

/-- **The second factorial moment of the cell size**: `N (N - 1)`, the number of ordered pairs of
distinct elements of the cell `N = #{x ∈ S | h i x = y}`, has expectation `#S (#S - 1) / |Y|²`. -/
theorem expect_card_filter_mul_card_filter_sub_one [Field 𝕜] [CharZero 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    𝔼 i, (#{x ∈ S | h i x = y} : 𝕜) * (#{x ∈ S | h i x = y} - 1) =
      #S * (#S - 1) / Fintype.card Y ^ 2 := by
  classical
  have hcell (i : ι) : (#{x ∈ S | h i x = y} : 𝕜) * (#{x ∈ S | h i x = y} - 1) =
      ∑ p ∈ S.offDiag, if h i p.1 = y ∧ h i p.2 = y then 1 else 0 := by
    rw [sum_boole, show {p ∈ S.offDiag | h i p.1 = y ∧ h i p.2 = y} = {x ∈ S | h i x = y}.offDiag
      from Finset.ext fun _ => by simp only [mem_offDiag, mem_filter]; tauto,
      offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  simp only [hcell]
  rw [expect_sum_comm, sum_congr rfl (g := fun _ => ((Fintype.card Y : 𝕜) ^ 2)⁻¹) fun p hp => by
      simp [Fintype.expect_boole, hh.dens_filter_apply_eq_and_apply_eq (mem_offDiag.1 hp).2.2],
    sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

private theorem expect_cell_sub_factorialMoment_div [Field 𝕜] [CharZero 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) (d : 𝕜) :
    𝔼 i, ((#{x ∈ S | h i x = y} : 𝕜) -
      #{x ∈ S | h i x = y} * (#{x ∈ S | h i x = y} - 1) / d) =
      #S / Fintype.card Y - #S * (#S - 1) / (d * Fintype.card Y ^ 2) := by
  rw [expect_sub_distrib, ← expect_div, hh.expect_card_filter_apply_eq,
    hh.expect_card_filter_mul_card_filter_sub_one, div_div, mul_comm (_ ^ 2)]

/-- **The variance of the cell size**: `#{x ∈ S | h i x = y}` has variance
`#S / |Y| * (1 - 1 / |Y|)`. -/
theorem expect_card_filter_sub_sq [Field 𝕜] [CharZero 𝕜] (hh : IsPairwiseIndependentHash h)
    (S : Finset X) (y : Y) :
    𝔼 i, ((#{x ∈ S | h i x = y} : 𝕜) - #S / Fintype.card Y) ^ 2 =
      #S / Fintype.card Y * (1 - 1 / Fintype.card Y) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have := hh.nonempty x y
  have : Nonempty Y := ⟨y⟩
  have hq : (Fintype.card Y : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [show ∀ n : 𝕜, (n - #S / Fintype.card Y) ^ 2 =
      n * (n - 1) + (1 - 2 * (#S / Fintype.card Y)) * n + (#S / Fintype.card Y) ^ 2 from
      fun _ => by ring,
    expect_add_distrib, ← mul_expect, Fintype.expect_const,
    hh.expect_card_filter_mul_card_filter_sub_one, hh.expect_card_filter_apply_eq]
  field_simp
  ring

/-- **The variance of the cell size is at most its mean** `#S / |Y|`. -/
theorem expect_card_filter_sub_sq_le [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    𝔼 i, ((#{x ∈ S | h i x = y} : 𝕜) - #S / Fintype.card Y) ^ 2 ≤ #S / Fintype.card Y := by
  rw [hh.expect_card_filter_sub_sq]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- **Chebyshev's inequality for the cell size**: `#{x ∈ S | h i x = y}` is at distance at least
`ε > 0` from its mean `μ = #S / |Y|` with probability at most `μ / ε²`. -/
theorem dens_filter_le_abs_sub_le [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) {ε : 𝕜} (hε : 0 < ε) :
    (dens {i | ε ≤ |(#{x ∈ S | h i x = y} : 𝕜) - #S / Fintype.card Y|} : 𝕜) ≤
      #S / Fintype.card Y / ε ^ 2 :=
  (Fintype.dens_le_abs_le_expect_sq_div_sq
    (fun i => (#{x ∈ S | h i x = y} : 𝕜) - #S / Fintype.card Y) hε).trans
      (div_le_div_of_nonneg_right (hh.expect_card_filter_sub_sq_le S y) (sq_nonneg ε))

/-- **First moment bound**: `S` hits `y` with probability at most the mean cell size
`#S / |Y|`. -/
theorem dens_filter_mem_image_le (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    dens {i | y ∈ S.image (h i)} ≤ #S / Fintype.card Y := by
  rw [← hh.expect_card_filter_apply_eq S y, ← NNRat.cast_id (dens _), ← Fintype.expect_boole]
  refine expect_le_expect fun i _ => ?_
  split_ifs with hi
  · exact Nat.one_le_cast.2 ((mem_image_iff_card_filter_pos _ _ _).1 hi)
  · positivity

/-- **Second moment bound**: a nonempty `S` misses `y` with probability at most the inverse
`|Y| / #S` of the mean cell size. -/
theorem dens_filter_notMem_image_le (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : S.Nonempty) (y : Y) :
    dens {i | y ∉ S.image (h i)} ≤ Fintype.card Y / #S := by
  have : Nonempty Y := ⟨y⟩
  have hμ : (0 : ℚ) < #S / Fintype.card Y :=
    div_pos (Nat.cast_pos.2 hS.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  rw [← NNRat.cast_le (K := ℚ)]
  refine (NNRat.cast_le.2 (dens_le_dens fun i hi => ?_)).trans
    ((hh.dens_filter_le_abs_sub_le S y hμ).trans_eq ?_)
  · rw [mem_filter, mem_image_iff_card_filter_pos, not_lt, Nat.le_zero] at hi
    simp [hi.2, abs_of_pos hμ]
  · push_cast
    field_simp

/-- A nonempty `S` hits `y` with probability at least `1 - |Y| / #S`. -/
theorem one_sub_le_dens_filter_mem_image (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : S.Nonempty) (y : Y) :
    1 - Fintype.card Y / #S ≤ dens {i | y ∈ S.image (h i)} := by
  obtain ⟨x, -⟩ := id hS
  have := hh.nonempty x y
  rw [tsub_le_iff_right, ← dens_univ (α := ι),
    ← dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset ι)) (fun i => y ∈ S.image (h i))]
  exact add_le_add le_rfl (hh.dens_filter_notMem_image_le hS y)

private theorem card_mul_le_of_dens_le {s : Finset ι} {a b : ℕ}
    (hι : 0 < Fintype.card ι) (hb : 0 < b) (hd : dens s ≤ (a : ℚ≥0) / b) :
    #s * b ≤ a * Fintype.card ι := by
  rw [dens_eq_card_div_card, div_le_div_iff₀ (by exact_mod_cast hι) (by exact_mod_cast hb)] at hd
  exact_mod_cast hd

/-- **First moment bound, in counts**: the seeds for which `S` hits `y`, times `|Y|`, number at
most `#S` times all seeds. -/
theorem card_filter_mem_image_mul_le (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    #{i | y ∈ S.image (h i)} * Fintype.card Y ≤ #S * Fintype.card ι := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have := hh.nonempty x y
  exact card_mul_le_of_dens_le Fintype.card_pos (Fintype.card_pos_iff.2 ⟨y⟩)
    (hh.dens_filter_mem_image_le S y)

/-- **Second moment bound, in counts**: for a nonempty `S`, the seeds for which `S` misses `y`,
times `#S`, number at most `|Y|` times all seeds. -/
theorem card_filter_notMem_image_mul_le (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : S.Nonempty) (y : Y) :
    #{i | y ∉ S.image (h i)} * #S ≤ Fintype.card Y * Fintype.card ι := by
  obtain ⟨x, -⟩ := id hS
  have := hh.nonempty x y
  exact card_mul_le_of_dens_le Fintype.card_pos hS.card_pos (hh.dens_filter_notMem_image_le hS y)

/-- **Large sets are hit**: if `#S ≥ 4 |Y|`, at most a quarter of the seeds miss a target, in
counts. -/
theorem four_mul_card_filter_notMem_image_le (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : 4 * Fintype.card Y ≤ #S) (y : Y) :
    4 * #{i | y ∉ S.image (h i)} ≤ Fintype.card ι := by
  have hY : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨y⟩
  nlinarith [hh.card_filter_notMem_image_mul_le (S := S) (card_pos.1 (by omega)) y]

/-- **Small sets are missed**: if `4 #S ≤ |Y|`, at most a quarter of the seeds hit a target, in
counts. -/
theorem four_mul_card_filter_mem_image_le (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : 4 * #S ≤ Fintype.card Y) (y : Y) :
    4 * #{i | y ∈ S.image (h i)} ≤ Fintype.card ι := by
  have hY : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨y⟩
  nlinarith [hh.card_filter_mem_image_mul_le S y]

/-- **Inclusion–exclusion for hitting a target**: `S` hits `y` with probability at least
`#S / |Y| - #S (#S - 1) / (2 |Y|²)`. -/
theorem sub_le_dens_filter_mem_image [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    (#S : 𝕜) / Fintype.card Y - #S * (#S - 1) / (2 * Fintype.card Y ^ 2) ≤
      (dens {i | y ∈ S.image (h i)} : 𝕜) := by
  rw [← hh.expect_cell_sub_factorialMoment_div S y 2, ← Fintype.expect_boole]
  exact expect_le_expect fun i _ => by
    simpa only [mem_image_iff_card_filter_pos] using
      natCast_sub_mul_sub_one_div_two_le (𝕜 := 𝕜) #{x ∈ S | h i x = y}

/-- **The hashing bound in the analysis of the set lower bound protocol** of Goldwasser and Sipser:
if `2 #S ≤ |Y|`, then `S` hits `y` with probability at least three quarters of the mean cell size
`#S / |Y|` [Arora and Barak, Section 8.2][AroraBarak09]. -/
theorem three_quarters_mul_le_dens_filter_mem_image (hh : IsPairwiseIndependentHash h)
    {S : Finset X} (y : Y) (hS : 2 * #S ≤ Fintype.card Y) :
    3 / 4 * (#S / Fintype.card Y : ℚ≥0) ≤ dens {i | y ∈ S.image (h i)} := by
  have : Nonempty Y := ⟨y⟩
  rw [← NNRat.cast_le (K := ℚ)]
  refine le_trans ?_ (hh.sub_le_dens_filter_mem_image S y)
  have hq : (0 : ℚ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hS' : 2 * (#S : ℚ) ≤ Fintype.card Y := by exact_mod_cast hS
  push_cast
  field_simp
  nlinarith [mul_nonneg (#S).cast_nonneg (sub_nonneg.2 hS')]

/-- **Inclusion–exclusion for a unique preimage**: exactly one element of `S` hits `y` with
probability at least `#S / |Y| - #S (#S - 1) / |Y|²`. -/
theorem sub_le_dens_filter_card_filter_eq_one [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hh : IsPairwiseIndependentHash h) (S : Finset X) (y : Y) :
    (#S : 𝕜) / Fintype.card Y - #S * (#S - 1) / Fintype.card Y ^ 2 ≤
      (dens {i | #{x ∈ S | h i x = y} = 1} : 𝕜) := by
  rw [← Fintype.expect_boole]
  simpa only [one_mul, div_one] using
    (hh.expect_cell_sub_factorialMoment_div S y (1 : 𝕜)).symm.trans_le
      (expect_le_expect fun i _ => by simpa only [div_one] using natCast_sub_mul_sub_one_le _)

/-- **The Valiant–Vazirani lemma**: if `|Y| ≤ 4 #S ≤ 2 |Y|`, then exactly one element of `S` hits
`y` with probability at least `3 / 16` [Arora and Barak, Section 17.4][AroraBarak09]. -/
theorem three_sixteenths_le_dens_filter_card_filter_eq_one (hh : IsPairwiseIndependentHash h)
    {S : Finset X} (y : Y) (hS₁ : Fintype.card Y ≤ 4 * #S) (hS₂ : 2 * #S ≤ Fintype.card Y) :
    3 / 16 ≤ dens {i | #{x ∈ S | h i x = y} = 1} := by
  have : Nonempty Y := ⟨y⟩
  rw [← NNRat.cast_le (K := ℚ)]
  refine le_trans ?_ (hh.sub_le_dens_filter_card_filter_eq_one S y)
  have hq : (0 : ℚ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hS₁' : (Fintype.card Y : ℚ) ≤ 4 * #S := by exact_mod_cast hS₁
  have hS₂' : 2 * (#S : ℚ) ≤ Fintype.card Y := by exact_mod_cast hS₂
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.2 hS₁') (sub_nonneg.2 hS₂')]

end IsPairwiseIndependentHash

end Cslib.Probability
