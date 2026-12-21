/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Moments
import CslibFrontier.Probability.Uniform

/-!
# `k`-wise independent hash families

A family of functions `h i : X → Y`, indexed by a seed `i` drawn uniformly from a finite type `ι`,
is *`k`-wise independent* (`Cslib.Probability.IsKWiseIndependentHash`) if for every set `T` of at
most `k` points the restriction of `h i` to `T` is uniformly distributed on `T → Y`: the values at
any `k` distinct points are independent and uniform [Vadhan, Section 3.5.5][Vadhan2012]; Wegman and
Carter call such families *strongly universal_k* [WegmanCarter1981]. For `k ≥ 2` they are pairwise
independent in the sense of `Cslib.Probability.IsPairwiseIndependentHash`, and `2`-wise
independence is exactly pairwise independence with a seed
(`Cslib.Probability.isKWiseIndependentHash_two_iff`). As in the pairwise case,
probabilities over the seed are densities `Finset.dens` and averages are uniform expectations
`𝔼 i`.

Every function of at most `k` values has the same average as for a truly random function
(`Cslib.Probability.IsKWiseIndependentHash.expect_restrict`); in particular the average of a
product of functions of the values at `k` points is the product of their averages
(`Cslib.Probability.IsKWiseIndependentHash.expect_prod`). Expanding the `2 m`-th power of a sum of
centered bounded scores, a tuple of points contributes only when every point occurs at least twice,
so at most `m` distinct points occur. This gives the `2 m`-th moment bound
`𝔼 (∑ x ∈ S, Z x) ^ (2 m) ≤ m ^ (2 m) |S| ^ m`, and Markov's inequality gives the tail bound
`Pr[|∑ x ∈ S, Z x| ≥ a] ≤ (m² |S| / a²) ^ m`. This is the `k`-th moment method for limited
independence of Bellare and Rompel [BellareRompel1994], whose sharper counting of the contributing
tuples gives a better constant.

## Main definitions

* `Cslib.Probability.IsKWiseIndependentHash`: `k`-wise independent hash families.

## Main results

* `Cslib.Probability.IsKWiseIndependentHash.expect_restrict`,
  `Cslib.Probability.IsKWiseIndependentHash.expect_prod`: functions of at most `k` values average
  as for a truly random function.
* `Cslib.Probability.IsKWiseIndependentHash.isPairwiseIndependentHash`,
  `Cslib.Probability.isKWiseIndependentHash_two_iff`: for `k ≥ 2` the family is pairwise
  independent, and `2`-wise independence is pairwise independence with a seed.
* `Cslib.Probability.IsKWiseIndependentHash.comp_seedEquiv`,
  `Cslib.Probability.IsKWiseIndependentHash.comp`,
  `Cslib.Probability.IsKWiseIndependentHash.map_equiv`,
  `Cslib.Probability.IsKWiseIndependentHash.comp_surjective_addMonoidHom`: preservation of
  `k`-wise independence under seed equivalences, injective domain maps, output equivalences, and
  surjective additive group homomorphisms.
* `Cslib.Probability.IsKWiseIndependentHash.pi`,
  `Cslib.Probability.IsKWiseIndependentHash.uncurry`: independent copies of a family read side by
  side are `k`-wise independent, and so are the letters of a family of `k`-wise independent words.
* `Cslib.Probability.isKWiseIndependentHash_of_surjective`: an additive family whose restrictions
  to sets of at most `k` points are onto is `k`-wise independent.
* `Cslib.Probability.isKWiseIndependentHash_id`: a uniformly random function is `k`-wise
  independent for every `k`.
* `Cslib.Probability.card_filter_card_image_le`: cardinality bound for tuples with at most `m`
  distinct entries.
* `Cslib.Probability.IsKWiseIndependentHash.expect_sum_pow_le`: the `2 m`-th moment bound.
* `Cslib.Probability.IsKWiseIndependentHash.dens_filter_le_abs_sum`,
  `Cslib.Probability.IsKWiseIndependentHash.dens_filter_le_abs_sum_sub_expect`: the tail bounds for
  centered scores in `[-1, 1]` and for scores in `[0, 1]`.

## References

* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
* [M. Bellare, J. Rompel, *Randomness-efficient oblivious sampling*][BellareRompel1994]
* [M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*][WegmanCarter1981]
-/

@[expose] public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- A family of functions `h i : X → Y`, indexed by a seed `i : ι` drawn uniformly at random, is
*`k`-wise independent* if for every set `T` of at most `k` points the restriction of `h i` to `T`
is uniformly distributed on `T → Y`: a `1 / |Y| ^ #T` fraction of the seeds restricts to each
`y : T → Y`. Taking `T = ∅` forces a seed to exist.

The usual definition asks this only for sets of exactly `k` points. When `X` has at least `k`
elements the two agree, since a set of fewer points extends to one of `k` points and the
restriction to the smaller set is a marginal; when `X` has fewer than `k` elements the usual
definition is vacuous, while this one still asks for uniformity on all of `X`. -/
structure IsKWiseIndependentHash (k : ℕ) (h : ι → X → Y) : Prop where
  /-- The values at any set of at most `k` points are independent and uniform. -/
  dens_filter_restrict_eq {T : Finset X} (hT : #T ≤ k) (y : T → Y) :
    dens {i | T.restrict (h i) = y} = ((Fintype.card Y : ℚ≥0) ^ #T)⁻¹

namespace IsKWiseIndependentHash

variable {k : ℕ} {h : ι → X → Y}

/-- A `k`-wise independent family has a seed. -/
theorem nonempty (hh : IsKWiseIndependentHash k h) : Nonempty ι :=
  let ⟨i, _⟩ := (dens_ne_zero (s := {i | (∅ : Finset X).restrict (h i) =
    fun x => (notMem_empty _ x.property).elim})).1
    (by simp [hh.dens_filter_restrict_eq (T := ∅) (Nat.zero_le _)])
  ⟨i⟩

/-- A `k`-wise independent family is `k'`-wise independent for every `k' ≤ k`. -/
theorem mono (hh : IsKWiseIndependentHash k h) {k' : ℕ} (hk : k' ≤ k) :
    IsKWiseIndependentHash k' h where
  dens_filter_restrict_eq hT y := hh.dens_filter_restrict_eq (hT.trans hk) y

/-- Relabelling the seed space by an equivalence `e : ι' ≃ ι` preserves `k`-wise independence. -/
theorem comp_seedEquiv {ι' : Type*} [Fintype ι'] (hh : IsKWiseIndependentHash k h)
    (e : ι' ≃ ι) : IsKWiseIndependentHash k (fun i' x => h (e i') x) where
  dens_filter_restrict_eq {T} hT y :=
    (Fintype.dens_filter_comp_equiv e fun i => T.restrict (h i) = y).trans
      (hh.dens_filter_restrict_eq hT y)

/-- Precomposing the input domain with an injective map `e : X' → X` preserves `k`-wise
independence. -/
theorem comp {X' : Type*} (hh : IsKWiseIndependentHash k h) {e : X' → X}
    (he : Function.Injective e) : IsKWiseIndependentHash k (fun i x' => h i (e x')) where
  dens_filter_restrict_eq {T} hT y := by
    let emb : X' ↪ X := ⟨e, he⟩
    rw [← card_map emb, ← hh.dens_filter_restrict_eq ((card_map emb).le.trans hT)
      (y ∘ (T.equivMap emb).symm)]
    exact congrArg dens (filter_congr fun i _ =>
      ((T.equivMap emb).eq_comp_symm ((T.map emb).restrict (h i)) y).symm)

/-- Postcomposing the output values with an equivalence `e : Y ≃ Z` preserves `k`-wise
independence. -/
theorem map_equiv {Z : Type*} [Fintype Z] [DecidableEq Z] (hh : IsKWiseIndependentHash k h)
    (e : Y ≃ Z) : IsKWiseIndependentHash k (fun i x => e (h i x)) where
  dens_filter_restrict_eq {T} hT z := by
    rw [← Fintype.card_congr e, ← hh.dens_filter_restrict_eq hT (e.symm ∘ z)]
    exact congrArg dens (filter_congr fun _ _ => by simp [funext_iff, restrict, e.eq_symm_apply])

section Expect

variable {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜]

/-- **Restrictions are uniform**: a function of the values of a `k`-wise independent family at a
set `T` of at most `k` points has the same average as on a uniformly random `y : T → Y`. -/
theorem expect_restrict [DecidableEq X] (hh : IsKWiseIndependentHash k h) {T : Finset X}
    (hT : #T ≤ k) (F : (T → Y) → 𝕜) :
    𝔼 i, F (T.restrict (h i)) = 𝔼 y, F y := by
  simp_rw [fun i => show F (T.restrict (h i)) =
      ∑ y, (if T.restrict (h i) = y then (1 : 𝕜) else 0) * F y by
    simp only [boole_mul, Fintype.sum_ite_eq]]
  rw [expect_sum_comm, Fintype.expect_eq_sum_div_card, sum_div]
  simp only [← expect_mul, Fintype.expect_boole, hh.dens_filter_restrict_eq hT, NNRat.cast_inv,
    NNRat.cast_pow, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
    inv_mul_eq_div]

/-- **Products of values average to products of averages**: for a `k`-wise independent family and
a set `T` of at most `k` points, the average of `∏ x ∈ T, f x (h i x)` is
`∏ x ∈ T, 𝔼 y, f x y`. -/
theorem expect_prod (hh : IsKWiseIndependentHash k h) {T : Finset X} (hT : #T ≤ k)
    (f : X → Y → 𝕜) :
    𝔼 i, ∏ x ∈ T, f x (h i x) = ∏ x ∈ T, 𝔼 y, f x y := by
  classical
  simp_rw [fun i => (prod_coe_sort T fun x => f x (h i x)).symm]
  refine (hh.expect_restrict hT fun y => ∏ x : T, f x (y x)).trans ?_
  rw [← prod_coe_sort T]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, prod_mul_distrib, prod_const,
    card_univ, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow, inv_pow]

end Expect

/-- **Independent copies read side by side**: if each `i j` is drawn independently, the values
`j ↦ h (i j) x` of finitely many copies of a `k`-wise independent family form a `k`-wise
independent family. -/
theorem pi {J : Type*} [Fintype J] [DecidableEq J] (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependentHash k fun (i : J → ι) x j => h (i j) x where
  dens_filter_restrict_eq {T} hT y := by
    classical
    have hset : ({i : J → ι | T.restrict (fun x j => h (i j) x) = y} : Finset (J → ι)) =
        piFinset fun j => {i | T.restrict (h i) = fun x => y x j} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, restrict]
      exact forall_comm
    simp only [hset, Fintype.dens_piFinset, hh.dens_filter_restrict_eq hT, prod_const, card_univ,
      Fintype.card_fun, Nat.cast_pow, inv_pow, ← pow_mul, mul_comm #T (Fintype.card J)]

/-- Postcomposing the output values with a surjective additive group homomorphism `π : Y →+ Z`
between finite additive groups preserves `k`-wise independence. -/
theorem comp_surjective_addMonoidHom {Z : Type*} [AddGroup Y] [AddGroup Z] [Fintype Z]
    [DecidableEq Z] (hh : IsKWiseIndependentHash k h) (π : Y →+ Z)
    (hπ : Function.Surjective π) : IsKWiseIndependentHash k (fun i x => π (h i x)) where
  dens_filter_restrict_eq {T} hT z := by
    classical
    have hexp := hh.expect_restrict hT
      (fun y : T → Y => if (fun x => π (y x)) = z then (1 : ℚ≥0) else 0)
    simp only [Fintype.expect_boole, NNRat.cast_id] at hexp
    refine (congrArg dens (filter_congr fun _ _ => Iff.rfl)).trans (hexp.trans ?_)
    simpa using dens_filter_eq_of_shift (f := fun (y : T → Y) x => π (y x)) (fun c =>
      ⟨Equiv.addRight fun x => (hπ (c x)).choose,
       fun y => funext fun x => by simp [(hπ (c x)).choose_spec]⟩) z

/-- A `k`-wise independent family with `k ≥ 2` is pairwise independent. -/
theorem isPairwiseIndependentHash (hh : IsKWiseIndependentHash k h)
    (hk : 2 ≤ k) : IsPairwiseIndependentHash h where
  dens_filter_apply_eq x y := by
    classical
    rw [← pow_one (Fintype.card Y : ℚ≥0), ← card_singleton x,
      ← hh.dens_filter_restrict_eq (card_singleton x ▸ Nat.le_of_succ_le hk) fun _ => y]
    exact congrArg dens (filter_congr fun _ _ => by simp [funext_iff, restrict, Subtype.forall])
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    classical
    rw [← card_pair hx, ← hh.dens_filter_restrict_eq (card_pair hx ▸ hk)
      fun z => if z.val = x₁ then y₁ else y₂]
    exact congrArg dens (filter_congr fun _ _ => by
      simp only [funext_iff, restrict, Subtype.forall, mem_insert, mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ _ h => by rcases h with rfl | rfl <;> simp [h₁, h₂, hx.symm],
        fun h => ⟨by simpa using h x₁ (Or.inl rfl), by simpa [hx.symm] using h x₂ (Or.inr rfl)⟩⟩)

/-- **Pairwise independence is `2`-wise independence**: a family is `2`-wise independent exactly
when it is pairwise independent and has a seed. So the pairwise independent families, such as
`Cslib.Probability.isPairwiseIndependentHash_affineHash`, carry the `k`-wise API for `k = 2`. -/
theorem _root_.Cslib.Probability.isKWiseIndependentHash_two_iff :
    IsKWiseIndependentHash 2 h ↔ IsPairwiseIndependentHash h ∧ Nonempty ι := by
  refine ⟨fun hh => ⟨hh.isPairwiseIndependentHash le_rfl, hh.nonempty⟩,
    fun ⟨hh, hι⟩ => ⟨fun {T} hT y => ?_⟩⟩
  classical
  interval_cases hc : #T
  · obtain rfl := card_eq_zero.1 hc
    rw [filter_true_of_mem fun _ _ => funext fun x => (notMem_empty _ x.property).elim, dens_univ]
    simp
  · obtain ⟨x, rfl⟩ := card_eq_one.1 hc
    rw [pow_one, ← hh.dens_filter_apply_eq x (y ⟨x, mem_singleton_self x⟩)]
    exact congrArg dens (filter_congr fun _ _ => by simp [funext_iff, restrict, Subtype.forall])
  · obtain ⟨x₁, x₂, hx, rfl⟩ := card_eq_two.1 hc
    rw [← hh.dens_filter_apply_eq_and_apply_eq hx (y ⟨x₁, by simp⟩) (y ⟨x₂, by simp⟩)]
    exact congrArg dens (filter_congr fun _ _ => by
      simp only [funext_iff, restrict, Subtype.forall, mem_insert, mem_singleton]
      exact ⟨fun hi => ⟨hi x₁ (Or.inl rfl), hi x₂ (Or.inr rfl)⟩,
        fun ⟨h₁, h₂⟩ _ h => by rcases h with rfl | rfl <;> assumption⟩)

/-- Tuples of `n` elements of `S` with at most `m ≤ n` distinct entries factor through `Fin m`, so
there are at most `m ^ n * #S ^ m` of them. -/
theorem _root_.Cslib.Probability.card_filter_card_image_le [DecidableEq X] (S : Finset X) {m n : ℕ}
    (hmn : m ≤ n) :
    #{t ∈ piFinset fun _ : Fin n => S | #(univ.image t) ≤ m} ≤ m ^ n * #S ^ m := by
  classical
  refine (card_le_card (t := ((piFinset fun _ : Fin n => (univ : Finset (Fin m))) ×ˢ
      (piFinset fun _ : Fin m => S)).image fun q => q.2 ∘ q.1) fun t ht => ?_).trans
    (card_image_le.trans (by simp [card_piFinset]))
  obtain ⟨htS, hcard⟩ := (mem_filter.1 ht).imp_left mem_piFinset.1
  let e := (univ.image t).equivFin
  let v (r : Fin m) : X := if hr : r.val < #(univ.image t) then (e.symm ⟨r, hr⟩).val else
    t ⟨0, lt_of_lt_of_le (Nat.zero_lt_of_lt r.isLt) hmn⟩
  refine mem_image.2 ⟨(fun j => Fin.castLE hcard (e ⟨t j, mem_image_of_mem t (mem_univ j)⟩), v),
    mem_product.2 ⟨by simp, mem_piFinset.2 fun r => ?_⟩, funext fun j => by simp [v]⟩
  by_cases hr : r.val < #(univ.image t)
  · simpa only [v, hr, ↓reduceDIte] using
      (image_subset_iff.2 fun j _ => htS j) (e.symm ⟨r, hr⟩).property
  · simpa only [v, hr, ↓reduceDIte] using htS _

/-- **The `2 m`-th moment bound for limited independence**: for a `2 m`-wise independent family and
scores `Z x : Y → ℝ` with average `0` and values in `[-1, 1]` at the points `x` of a finite set
`S`, the `2 m`-th moment of `∑ x ∈ S, Z x (h i x)` is at most `m ^ (2 m) * #S ^ m`. Expanding the
power, only tuples of points in which every point occurs at least twice contribute, and these
tuples have at most `m` distinct entries. -/
theorem expect_sum_pow_le {m : ℕ} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset X) (Z : X → Y → ℝ) (hZ : ∀ x ∈ S, 𝔼 y, Z x y = 0)
    (hZ₁ : ∀ x ∈ S, ∀ y, |Z x y| ≤ 1) :
    𝔼 i, (∑ x ∈ S, Z x (h i x)) ^ (2 * m) ≤ m ^ (2 * m) * #S ^ m := by
  have := hh.nonempty
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [zero_pow (by omega : 2 * m ≠ 0), zero_pow hm.ne']
  have hS1 : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
  refine (expect_sum_pow_two_mul_le S m (fun x i => Z x (h i x)) (fun x c => 𝔼 y, Z x y ^ c)
      (fun _ => 1) 1 (fun _ _ hT c => hh.expect_prod hT fun x y => Z x y ^ c x)
      (fun x hx => by simpa using hZ x hx) fun x hx c hc _ => by
        have : Nonempty Y := ⟨h (Classical.arbitrary ι) x⟩
        exact (abs_expect_pow_le_mul_pow (hZ₁ x hx) hc).trans <| by
          simpa using expect_le univ_nonempty fun y _ =>
            (sq_abs (Z x y)).symm.trans_le (pow_le_one₀ (abs_nonneg _) (hZ₁ x hx y))).trans ?_
  refine (sum_le_sum fun r hr => ?_).trans ((sum_mul ..).symm.trans_le
    (mul_le_mul_of_nonneg_right (sum_pow_div_factorial_le_pow (by omega)) (by positivity)))
  simpa using mul_le_mul_of_nonneg_left (a := (r : ℝ) ^ (2 * m) / r.factorial)
    (pow_le_pow_right₀ hS1 (Nat.lt_succ_iff.1 (mem_range.1 hr))) (by positivity)

/-- **The tail bound for limited independence**: for a `2 m`-wise independent family and scores
`Z x : Y → ℝ` with average `0` and values in `[-1, 1]` at the points of a finite set `S`, the sum
`∑ x ∈ S, Z x (h i x)` has absolute value at least `a > 0` with probability at most
`(m² #S / a²) ^ m`. -/
theorem dens_filter_le_abs_sum {m : ℕ} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset X) (Z : X → Y → ℝ) (hZ : ∀ x ∈ S, 𝔼 y, Z x y = 0)
    (hZ₁ : ∀ x ∈ S, ∀ y, |Z x y| ≤ 1) {a : ℝ} (ha : 0 < a) :
    (dens {i | a ≤ |∑ x ∈ S, Z x (h i x)|} : ℝ) ≤ (m ^ 2 * #S / a ^ 2) ^ m := by
  refine (dens_le_abs_le_expect_pow_two_mul_div _ m ha).trans
    ((div_le_div_of_nonneg_right (hh.expect_sum_pow_le S Z hZ hZ₁) (by positivity)).trans_eq ?_)
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]

/-- **The tail bound for limited independence, for scores in `[0, 1]`**: for a `2 m`-wise
independent family and scores `g x : Y → [0, 1]`, the sum `∑ x ∈ S, g x (h i x)` deviates from its
mean `∑ x ∈ S, 𝔼 y, g x y` by at least `a > 0` with probability at most `(m² #S / a²) ^ m`. -/
theorem dens_filter_le_abs_sum_sub_expect {m : ℕ}
    (hh : IsKWiseIndependentHash (2 * m) h) (S : Finset X) (g : X → Y → ℝ)
    (hg : ∀ x ∈ S, ∀ y, g x y ∈ Set.Icc 0 1) {a : ℝ} (ha : 0 < a) :
    (dens {i | a ≤ |∑ x ∈ S, (g x (h i x) - 𝔼 y, g x y)|} : ℝ) ≤ (m ^ 2 * #S / a ^ 2) ^ m := by
  refine hh.dens_filter_le_abs_sum S (fun x y => g x y - 𝔼 y, g x y)
    (fun x _ => Fintype.expect_balance (g x)) (fun x hx y => ?_) ha
  have : Nonempty Y := ⟨y⟩
  exact abs_le.2 ⟨by linarith [(hg x hx y).1, expect_le univ_nonempty fun y _ => (hg x hx y).2],
    by linarith [(hg x hx y).2, expect_nonneg (s := univ) fun y _ => (hg x hx y).1]⟩

end IsKWiseIndependentHash

/-- **The surjectivity criterion**: let the seeds `ι` form a finite additive group and let the
functions `g i : X → Y` into a finite additive group depend additively on `i`. If for every set
`T` of at most `k` points the restrictions of the `g i` to `T` take every value in `T → Y`, then
the family is `k`-wise independent. -/
theorem isKWiseIndependentHash_of_surjective {k : ℕ} [AddGroup ι] [AddGroup Y]
    (g : ι →+ X → Y)
    (hg : ∀ T : Finset X, #T ≤ k → Function.Surjective fun i => T.restrict (g i)) :
    IsKWiseIndependentHash k fun i => g i where
  dens_filter_restrict_eq {T} hT y := by
    classical
    simpa using dens_filter_eq_of_shift (f := fun i => T.restrict (g i)) (fun c =>
      let ⟨i₀, hi₀⟩ := hg T hT c
      ⟨Equiv.addRight i₀, fun i => funext fun x => by simp [restrict, ← hi₀]⟩) y

/-- **A uniformly random function is `k`-wise independent for every `k`.** The identity family
`id : (X → Y) → X → Y`, whose seed is the whole function, restricts uniformly to every finite set
of points. -/
theorem isKWiseIndependentHash_id [Fintype X] [DecidableEq X] [Nonempty Y] (k : ℕ) :
    IsKWiseIndependentHash k (id : (X → Y) → X → Y) where
  dens_filter_restrict_eq {T} _ y := by
    have h := Fintype.expect_restrict_coordinates (p := (· ∈ T))
      (fun g : T → Y => if g = y then (1 : ℚ≥0) else 0)
    rw [Fintype.expect_boole, NNRat.cast_id] at h
    refine (congrArg dens (filter_congr fun _ _ => Iff.rfl)).trans (h.trans ?_)
    simp [Fintype.card_subtype]

/-- **Independent words give independent letters**: if the values of a family are words
`Z → Y` and any `k` of them are independent and uniform, then so are any `k` of their letters. -/
theorem IsKWiseIndependentHash.uncurry {Z : Type*} [Fintype Z] [DecidableEq Z] {k : ℕ}
    {h : ι → X → Z → Y} (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependentHash k fun i (p : X × Z) => h i p.1 p.2 where
  dens_filter_restrict_eq {T} hT y := by
    classical
    let F (x : X) : Finset Z := {z | (x, z) ∈ T}
    let yx (x : X) (z : F x) : Y := y ⟨(x, z.val), (mem_filter.1 z.property).2⟩
    have hcard : ∑ x ∈ T.image Prod.fst, #(F x) = #T := by
      rw [card_eq_sum_card_image Prod.fst T]
      refine sum_congr rfl fun x _ =>
        (card_image_of_injective _ (Prod.mk_right_injective x)).symm.trans (congrArg card ?_)
      ext ⟨a, b⟩
      simp only [F, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h, hax, hbz⟩ => ⟨hax ▸ hbz ▸ h, hax.symm⟩,
        fun ⟨h, hax⟩ => ⟨b, hax ▸ h, hax.symm, rfl⟩⟩
    have hiff (i : ι) : T.restrict (fun p => h i p.1 p.2) = y ↔
        ∀ x ∈ T.image Prod.fst, (F x).restrict (h i x) = yx x := by
      simp only [funext_iff, restrict, Subtype.forall, Prod.forall, F, yx, mem_filter, mem_univ,
        true_and]
      exact ⟨fun hi _ _ _ hz => hi _ _ hz, fun hi x z hz => hi x (mem_image_of_mem _ hz) z hz⟩
    rw [← NNRat.cast_id (dens _), ← Fintype.expect_boole]
    simp only [hiff, ← Finset.prod_boole]
    rw [hh.expect_prod (card_image_le.trans hT)
        fun x w => if (F x).restrict w = yx x then (1 : ℚ≥0) else 0,
      Finset.prod_congr rfl (g := fun x => ((Fintype.card Y : ℚ≥0) ^ #(F x))⁻¹) fun x hx => by
        have : Nonempty Y := (mem_image.1 hx).elim fun p ⟨hp, _⟩ => ⟨y ⟨p, hp⟩⟩
        simpa [Fintype.expect_boole] using
          (isKWiseIndependentHash_id (X := Z) (Y := Y) #(F x)).dens_filter_restrict_eq le_rfl
            (yx x),
      prod_inv_distrib, prod_pow_eq_pow_sum, hcard]

end Cslib.Probability
