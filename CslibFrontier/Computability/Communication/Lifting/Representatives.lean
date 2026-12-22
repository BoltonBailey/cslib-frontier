/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Computability.Communication.Lifting.SeedList
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Representative rows for a comparison protocol

At each coordinate pair a selector chooses the bit that carries a smaller row bit.
A random offset masks this selected bit. The other bit is free, as is a duplicate
index attached to the entire row. Thus each smaller row has many representatives.

For a finite family of prescribed subsets of large rows, the theorem constructs a
short list of selectors and offsets. Every smaller row has a seed on this list
for which none of the subsets captures too many representatives simultaneously.

## Main definitions

* `fixedRows` fixes an arbitrary set of coordinates and keeps every copy of each row.
* `copyFraction` averages membership over the copies of a row.

## Main results

* `copyFraction_eq_density` computes the density of a set inside a subcube by averaging
  the fraction of copies over the free coordinates.
* `exists_representatives` constructs the list for pair restrictions.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

/-- The fraction of the `2^j` copies of `y` belonging to `T`. -/
@[expose] noncomputable def copyFraction {α : Type*} [DecidableEq α] {j : ℕ}
    (T : Finset (α × Fin (2 ^ j))) (y : α) : ℝ :=
  𝔼 r : Fin (2 ^ j), if (y, r) ∈ T then (1 : ℝ) else 0

/-- The fraction of copies is a probability. -/
theorem copyFraction_mem {α : Type*} [DecidableEq α] {j : ℕ}
    (T : Finset (α × Fin (2 ^ j))) (y : α) : copyFraction T y ∈ Set.Icc 0 1 :=
  ⟨expect_nonneg fun _ _ => by split <;> simp,
    expect_le univ_nonempty fun _ _ => by split <;> simp⟩

/-- A positive fraction of copies gives a representative in `T`. -/
theorem mem_of_copyFraction_pos {α : Type*} [DecidableEq α] {j : ℕ}
    (T : Finset (α × Fin (2 ^ j))) (y : α) (h : 0 < copyFraction T y) : ∃ r, (y, r) ∈ T := by
  by_contra! hn
  simp [copyFraction, hn] at h

/-- If `T` occupies a `2^(-j)` fraction of the product, that is also the mean
fraction of copies of a uniformly random row that belong to `T`. -/
theorem expect_copyFraction {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {j : ℕ}
    (T : Finset (α × Fin (2 ^ j))) (h : #T * 2 ^ j = Fintype.card (α × Fin (2 ^ j))) :
    (𝔼 y, copyFraction T y) = ((2 : ℝ) ^ j)⁻¹ := by
  have ht : 0 < #T * 2 ^ j := h.symm ▸ Fintype.card_pos
  change (𝔼 y, 𝔼 r, if (y, r) ∈ T then (1 : ℝ) else 0) = _
  rw [← Fintype.expect_prod_type (fun p => if p ∈ T then (1 : ℝ) else 0),
    Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter, ← h]
  rw [eq_comm, eq_div_iff (by positivity), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm _ (_ ^ j), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- All copies of rows agreeing with `v` on the coordinate set `J`. -/
@[expose] def fixedRows (J : Finset ι) (v : ι → Bool) (j : ℕ) :
    Finset ((ι → Bool) × Fin (2 ^ j)) :=
  {a | ∀ p ∈ J, a.1 p = v p}

/-- Fixing coordinates leaves at least the row `v` itself. -/
theorem card_fixedRows_pos (J : Finset ι) (v : ι → Bool) (j : ℕ) :
    0 < #(fixedRows J v j) :=
  card_pos.mpr ⟨⟨v, ⟨0, by positivity⟩⟩, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩

/-- Sampling the free coordinates and the copy index independently gives the uniform
distribution on rows whose coordinates in `J` are prescribed by `v`. -/
theorem copyFraction_eq_density (J : Finset ι) (v : ι → Bool)
    (T : Finset ((ι → Bool) × Fin (2 ^ j))) :
    (𝔼 z, copyFraction T (J.piecewise v z)) =
      (#(fixedRows J v j ∩ T) : ℝ) / #(fixedRows J v j) := by
  let free := fun p : ι => p ∉ J
  let fill (z : {p // free p} → Bool) (p : ι) :=
    if h : free p then z ⟨p, h⟩ else v p
  calc
    _ = 𝔼 z : ι → Bool, copyFraction T (fill fun p => z p) := by
      refine expect_congr rfl fun z _ => congrArg _ (funext fun p => ?_)
      by_cases h : p ∈ J <;> simp [piecewise, fill, free, h]
    _ = 𝔼 z, copyFraction T (fill z) :=
      Fintype.expect_restrict_coordinates (p := free) (fun z => copyFraction T (fill z))
    _ = 𝔼 a ∈ fixedRows J v j, if a ∈ T then (1 : ℝ) else 0 := by
      unfold copyFraction
      rw [← Fintype.expect_prod_type
        (fun p => if (fill p.1, p.2) ∈ T then (1 : ℝ) else 0)]
      refine expect_nbij' (fun p => (fill p.1, p.2)) (fun a => (fun p => a.1 p, a.2))
        ?_ (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro p _
        exact mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [fill, free, hi]⟩
      · intro p _
        exact Prod.ext (funext fun i => by simp [fill, i.property]) rfl
      · rintro ⟨y, r⟩ h
        have hy : ∀ i ∈ J, y i = v i := (mem_filter.mp h).2
        refine Prod.ext (funext fun i => ?_) rfl
        by_cases e : i ∈ J
        · simp [fill, free, e, hy i e]
        · simp [fill, free, e]
    _ = _ := by rw [expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter]

/-- A row represents `b` if its selected bit in each pair agrees with `b` after
undoing the offset. The final index numbers the `2^j` identical copies of each row. -/
@[expose] def reps (s : ι → Bool) (x : ι × Bool → Bool) (b : ι → Bool) (j : ℕ) :
    Finset ((ι × Bool → Bool) × Fin (2 ^ j)) :=
  {a | ∀ i, a.1 (i, s i) = (x (i, s i) ^^ b i)}

private theorem reps_eq_fixedRows (s : ι → Bool) (x : ι × Bool → Bool) (b : ι → Bool) (j : ℕ) :
    reps s x b j = fixedRows (selected s) (fun p => x p ^^ b p.1) j := by
  ext a
  simp [reps, fixedRows, selected]

/-- A list of selectors and offsets that works for all smaller rows. For each row,
one list entry supplies representatives of which each member of `L` covers
strictly less than a fraction `u`. -/
theorem exists_representatives (L : Finset (Finset ((ι × Bool → Bool) × Fin (2 ^ j))))
    (hL : ∀ T ∈ L, #T * 2 ^ j = Fintype.card ((ι × Bool → Bool) × Fin (2 ^ j)))
    {u : ℝ} (hu : 0 < u)
    (hcard : 2 * (L.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ ^ (4 / 3 : ℝ) ≤ u ^ 2) :
    ∃ (s : Fin (Fintype.card ι + 1) → ι → Bool)
      (x : Fin (Fintype.card ι + 1) → ι × Bool → Bool),
      ∀ b : ι → Bool, ∃ i, 0 < #(reps (s i) (x i) b j) ∧
        ∀ T ∈ L, (#(reps (s i) (x i) b j ∩ T) : ℝ) < u * #(reps (s i) (x i) b j) := by
  classical
  let U := L.image copyFraction
  have hcard' : 2 * (U.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ ^ (4 / 3 : ℝ) ≤ u ^ 2 := by
    have hc : (U.card : ℝ) ≤ (L.card : ℝ) := by
      exact_mod_cast (show U.card ≤ L.card from card_image_le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
      (by positivity)).trans hcard
  have hf : ∀ f ∈ U, ∀ y, f y ∈ Set.Icc 0 1 := by
    intro f h y
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact copyFraction_mem T y
  have ha : ∀ f ∈ U, 𝔼 y, f y ≤ ((2 : ℝ) ^ j)⁻¹ := by
    intro f h
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h
    exact (expect_copyFraction T (hL _ hT)).le
  obtain ⟨s, x, hs⟩ := exists_seed_list U hu hcard' hf ha
  refine ⟨s, x, fun b => ?_⟩
  obtain ⟨i, hi⟩ := hs b
  refine ⟨i, ?_⟩
  rw [reps_eq_fixedRows]
  have hpos := card_fixedRows_pos (selected (s i)) (fun p => x i p ^^ b p.1) j
  refine ⟨hpos, fun T hT => ?_⟩
  rw [← div_lt_iff₀ (by positivity), ← copyFraction_eq_density]
  exact hi _ (mem_image_of_mem _ hT)

end Cslib.Communication.Lifting
