/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Normalization

/-!
# Coordinate weights and subspace restrictions of blocking systems

Extracts the nonnegative coordinate weights (`Blocking.weight`) and linear expansion
(`Blocking.expand`, `Blocking.local_eq`) of row functionals in a `Cslib.Polyhedra.Hirsch.Blocking`
system, and defines the restriction `Blocking.restriction` to a coordinate subset `usable` keeping
all rows supported inside `usable` (`Blocking.retained`). Shows that every restricted system is
pointed (`Blocking.pointed`) and admits small right-hand side perturbations making a masked
near-feasible point feasible with prescribed nearly tight rows active
(`Blocking.perturb_restriction`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.mask`: zeroes out coordinates outside a subset `usable`, mapping into
  `supported usable`.
* `Cslib.Polyhedra.Hirsch.Blocking.weight`: coefficient of `block.coeff row` on basis vector
  `Pi.single idx 1`.
* `Cslib.Polyhedra.Hirsch.Blocking.retained`: rows whose coordinate support is contained in
  `usable`.
* `Cslib.Polyhedra.Hirsch.Blocking.restriction`: `InequalitySystem` on `supported usable` indexed
  by `block.retained usable` with right-hand side `rhs`.

## Main results

* `Cslib.Polyhedra.Hirsch.Blocking.weight_nonneg`, `Cslib.Polyhedra.Hirsch.Blocking.weight_pos`,
  `Cslib.Polyhedra.Hirsch.Blocking.support_proj`: nonnegativity of weights, strict positivity on
  `support`, and singleton support of scaled projections.
* `Cslib.Polyhedra.Hirsch.Blocking.expand`, `Cslib.Polyhedra.Hirsch.Blocking.local_eq`: finite
  weight expansion of `block.coeff row` and locality on `block.support row`.
* `Cslib.Polyhedra.Hirsch.Blocking.pointed`: every restricted system has trivial lineality space.
* `Cslib.Polyhedra.Hirsch.Blocking.perturb_restriction`: perturbs the time-slice right-hand side
  within `tol` so `mask usable pt.2` is feasible and activates every retained row in `selected`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Restriction` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row : Type*}

/-- Zero out coordinates of `vec` outside `usable` to obtain a vector in `supported usable`. -/
def mask (usable : Set Coord) (vec : Vec Coord) : supported usable :=
  open Classical in
  ⟨fun idx => if idx ∈ usable then vec idx else 0, fun idx hh => by simp [hh]⟩

namespace Blocking

variable (block : Blocking Coord Row)

/-- Coefficient of coordinate `idx` in the linear functional `block.coeff row`. -/
def weight (row : Row) (idx : Coord) : ℝ :=
  open Classical in
  block.coeff row (Pi.single idx 1)

/-- Every coordinate weight of a monotone blocking row is nonnegative. -/
theorem weight_nonneg (row : Row) (idx : Coord) : 0 ≤ block.weight row idx := by
  classical
  unfold weight
  rw [← map_zero (block.coeff row)]
  apply block.monotone
  intro other
  simp only [Pi.zero_apply, Pi.single_apply]
  split <;> norm_num

/-- Coordinates in `block.support row` have strictly positive weight in `row`. -/
theorem weight_pos {row : Row} {idx : Coord} (hi : idx ∈ block.support row) :
    0 < block.weight row idx := lt_of_le_of_ne (block.weight_nonneg row idx) (Ne.symm hi)

/-- A nonzero scalar multiple of `LinearMap.proj idx` has singleton support `{idx}`. -/
theorem support_proj {row : Row} {idx : Coord} {scale : ℝ} (hs : scale ≠ 0)
    (he : block.coeff row = scale • LinearMap.proj idx) : block.support row = {idx} := by
  classical
  ext other
  simp [support, he, hs, Pi.single_apply, eq_comm]

/-- Expands `block.coeff row vec` as the finite weighted sum of coordinates `vec idx`. -/
theorem expand [Fintype Coord] (row : Row) (vec : Vec Coord) :
    block.coeff row vec = ∑ idx, block.weight row idx * vec idx := by
  classical
  nth_rw 1 [← Finset.univ_sum_single vec]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [show Pi.single idx (vec idx) = vec idx • (Pi.single idx 1 : Vec Coord) by
    rw [← Pi.single_smul]
    simp, map_smul, smul_eq_mul, mul_comm]
  rfl

variable [Finite Coord]

/-- `block.coeff row` depends only on coordinates in `block.support row`. -/
theorem local_eq (row : Row) {first last : Vec Coord} (hh : EqOn first last (block.support row)) :
    block.coeff row first = block.coeff row last := by
  let := Fintype.ofFinite Coord
  rw [block.expand row first, block.expand row last]
  apply Finset.sum_congr rfl
  intro idx _
  by_cases hi : idx ∈ block.support row
  · rw [hh hi]
  · have he : block.weight row idx = 0 := not_ne_iff.mp hi
    rw [he, zero_mul, zero_mul]

/-- Masking `vec` onto a superset `usable` of `block.support row` preserves `block.coeff row`. -/
private theorem coeff_mask (row : Row) (vec : Vec Coord) {usable : Set Coord}
    (hh : block.support row ⊆ usable) : block.coeff row (mask usable vec).val =
      block.coeff row vec := by
  apply block.local_eq
  intro idx hi
  simp [mask, hh hi]

/-- The set of rows whose coordinate support is contained in `usable`. -/
def retained (usable : Set Coord) : Set Row := {row | block.support row ⊆ usable}

/-- Spatial inequality system on `supported usable` formed by restricting rows in
`block.retained usable` with right-hand side `rhs`. -/
def restriction (usable : Set Coord) (rhs : Row → ℝ) :
    InequalitySystem (supported usable) (block.retained usable) where
  normal row := (block.coeff row).domRestrict (supported usable)
  rhs row := rhs row

omit [Finite Coord] in
/-- Every restricted inequality system `block.restriction usable rhs` is pointed (its global
lineality space is `⊥`). -/
theorem pointed (usable : Set Coord) (rhs : Row → ℝ) :
    (block.restriction usable rhs).directions univ = ⊥ := by
  apply le_bot_iff.mp
  intro dir hd
  change dir = 0
  ext idx
  by_cases hi : idx ∈ usable
  · obtain ⟨row, scale, hs, he⟩ := block.individual idx
    have hr : row ∈ block.retained usable := by
      change block.support row ⊆ usable
      rw [block.support_proj hs.ne' he]
      exact singleton_subset_iff.mpr hi
    have hz := (InequalitySystem.mem_directions _).mp hd ⟨row, hr⟩ (mem_univ _)
    change block.coeff row dir.val = 0 at hz
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs.ne'
  · exact dir.property idx hi

/-- Perturbs `(block.slice pt.1).rhs` by less than `tol` so `mask usable pt.2` is feasible in
`block.restriction usable rhs` and makes every retained row of `selected` active. -/
theorem perturb_restriction {pt : Timed Coord} {tol : ℝ} (ht : 0 < tol)
    (usable : Set Coord) (selected : Set Row)
    (hf : ∀ row, -tol < block.slack row pt)
    (hs : ∀ row ∈ selected, block.slack row pt < tol) :
    ∃ rhs, (∀ row, |rhs row - (block.slice pt.1).rhs row| < tol) ∧
      mask usable pt.2 ∈ (block.restriction usable rhs).body ∧
      ∀ row : block.retained usable, row.val ∈ selected →
        row ∈ (block.restriction usable rhs).active (mask usable pt.2) := by
  classical
  let rhs := fun row => if row ∈ selected ∨ block.slack row pt < 0
    then block.coeff row pt.2 else (block.slice pt.1).rhs row
  refine ⟨rhs, ?_, ?_, ?_⟩
  · intro row
    unfold rhs
    split
    · rename_i hh
      exact abs_lt.mpr ⟨hf row, hh.elim (hs row) (fun hn => hn.trans ht)⟩
    · simpa using ht
  · intro row
    change rhs row.val ≤ block.coeff row.val (mask usable pt.2).val
    rw [block.coeff_mask _ _ row.property]
    unfold rhs
    split
    · exact le_rfl
    · rename_i hh
      exact sub_nonneg.mp (le_of_not_gt (fun hn => hh (Or.inr hn)))
  · intro row hr
    change block.coeff row.val (mask usable pt.2).val = rhs row.val
    rw [block.coeff_mask _ _ row.property]
    simp [rhs, hr]

end Blocking
end Cslib.Polyhedra.Hirsch
