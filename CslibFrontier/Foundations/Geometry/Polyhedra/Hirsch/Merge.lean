/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Cluster

/-!
# Block partitions, coin zones, and merging covering caps

Partitions board places into uniform blocks `Cslib.Polyhedra.Hirsch.Layer.Board.piece` of width
`width` and associates to each area the coin bits `Cslib.Polyhedra.Hirsch.Layer.Board.zone`
supported inside it, as used in the multiscale coarsening step of [OpenAI2026Hirsch]. Packages
block-wise covering bounds into `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Caps` and proves
`Cslib.Polyhedra.Hirsch.Layer.Board.Round.Caps.merge` to merge `a` adjacent blocks while scaling
the covering probability bound by `a`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.piece`: block `{x | x / width = j}` of board places.
* `Cslib.Polyhedra.Hirsch.Layer.Board.home`: the `width`-block containing `w.place i`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.zone`: coin bits whose nonempty key support lies in `area`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Caps`: uniform covering cap `U` on every `width`-block
  reading its corresponding coin zone.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.home_eq`, `Cslib.Polyhedra.Hirsch.Layer.Board.home_sub`:
  identification of `home` with a matching `piece` and inclusion into coarser blocks.
* `Cslib.Polyhedra.Hirsch.Layer.Board.zone_mono`: monotonicity of `zone` in the place set.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Caps.merge`: merging `a > 0` consecutive blocks scales
  width to `width * a` and the uniform covering cap to `a * U`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Merge` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

open Classical in
/-- Block `{x | x / width = j}` of board places indexed by `j` at scale `width`. -/
def piece (width j : ℕ) : Set ℕ := {x | x / width = j}

open Classical in
/-- Union of `a` consecutive `width`-blocks starting at block index `j`. -/
private def pieces (width j a : ℕ) : Set ℕ := {x | j ≤ x / width ∧ x / width < j + a}

open Classical in
/-- Splits `a + 1` consecutive blocks into the first `a` blocks and the final block `j + a`. -/
private theorem pieces_succ (width j a : ℕ) :
    pieces width j (a + 1) = pieces width j a ∪ piece width (j + a) := by
  ext x
  simp only [pieces, piece, Set.mem_ofPred_eq, Set.mem_union]
  omega

open Classical in
/-- Merging `a > 0` consecutive `width`-blocks starting at `j * a` gives the `(width * a)`-block
at index `j`. -/
private theorem pieces_eq (width j a : ℕ) (ha : 0 < a) :
    pieces width (j * a) a = piece (width * a) j := by
  ext x
  simp only [pieces, piece, Set.mem_ofPred_eq, ← Nat.div_div_eq_div_mul]
  rw [show j * a + a = (j + 1) * a by ring, ← Nat.le_div_iff_mul_le ha, ← Nat.div_lt_iff_lt_mul ha]
  omega

variable {I Bit : Type*} {n : ℕ} (w : Board I n) (keys : Bit → Finset I)

open Classical in
/-- The `width`-block containing the board place of vertex `i`. -/
def home (width : ℕ) (i : I) := piece width (w.place i / width)

open Classical in
/-- If `w.place i` lies in `piece width j`, then `w.home width i` equals `piece width j`. -/
theorem home_eq {width j : ℕ} {i : I} (h : w.place i ∈ piece width j) : w.home width i =
    piece width j :=
  congrArg (piece width) h

open Classical in
/-- A vertex's `width`-block is contained in its coarser `(width * a)`-block. -/
theorem home_sub (width a : ℕ) (i : I) : w.home width i ⊆ w.home (width * a) i := by
  intro x hx
  change x / width = w.place i / width at hx
  change x / (width * a) = w.place i / (width * a)
  simp only [← Nat.div_div_eq_div_mul, hx]

open Classical in
/-- Set of coin bits whose key support is nonempty and lies entirely inside `area`. -/
def zone (area : Set ℕ) : Set Bit :=
  {b | (keys b).Nonempty ∧ ∀ g ∈ keys b, w.place g ∈ area}

open Classical in
/-- Inclusion of place sets induces inclusion of their associated coin zones. -/
theorem zone_mono {area region : Set ℕ} (h : area ⊆ region) : w.zone keys area ⊆ w.zone keys region
    :=
  fun _ hb => ⟨hb.1, fun _ hg => h (hb.2 _ hg)⟩

open Classical in
/-- Disjoint place sets have disjoint coin zones. -/
private theorem zone_disjoint {A B : Set ℕ} (hd : Disjoint A B) : Disjoint (w.zone keys A)
    (w.zone keys B) := by
  apply Set.disjoint_left.mpr
  rintro b ⟨⟨g, hg⟩, hA⟩ ⟨_, hB⟩
  exact Set.disjoint_left.mp hd (hA _ hg) (hB _ hg)

namespace Round

variable {w keys} [Fintype Bit] [DecidableEq Bit] [Finite I] {coin : Coins Bit}
  {r : w.Round} {d : Bool} {R : ℕ} {select : Table Bit → Finset I} {U : ℝ}

open Classical in
/-- Uniform `Cap` of bound `U` on every `width`-block `piece width j`, each reading only its
corresponding coin zone. -/
def Caps (coin : Coins Bit) (keys : Bit → Finset I) (r : w.Round) (d : Bool) (R : ℕ)
    (select : Table Bit → Finset I) (width : ℕ) (U : ℝ) :=
  ∀ j, Cap coin r d R select (piece width j) (w.zone keys (piece width j)) U

open Classical in
/-- Merges `a > 0` adjacent `width`-blocks into `(width * a)`-blocks, multiplying the uniform
covering probability cap by `a`. -/
theorem Caps.merge {width a : ℕ} (h : Caps coin keys r d R select width U) (ha : 0 < a) :
    Caps coin keys r d R select (width * a) (a * U) := by
  have aux : ∀ j k,
    Cap coin r d R select (pieces width j k) (w.zone keys (pieces width j k)) ((k : ℝ) * U) := by
    intro j k
    induction k with
    | zero =>
      have he : pieces width j 0 = ∅ := by ext; simp [pieces]
      rw [he, Nat.cast_zero, zero_mul]
      exact ⟨le_rfl, by simp, by simp⟩
    | succ k ih =>
      rw [pieces_succ, Nat.cast_succ, add_mul, one_mul]
      let A := pieces width j k
      let B := piece width (j + k)
      have ord : Precedes true A B := by
        intro x hx y hy
        have lt : x / width < y / width := hx.2.trans_eq hy.symm
        exact lt_of_not_ge fun hh => lt.not_ge (Nat.div_le_div_right hh)
      have dis := w.zone_disjoint keys ord.disjoint
      have hh : Cap coin r d R select (A ∪ B) (w.zone keys A ∪ w.zone keys B) (k * U + U) := by
        cases d
        · rw [Set.union_comm A, Set.union_comm (w.zone keys A), add_comm]
          exact (h _).join ih (fun x hx y hy => ord y hy x hx) dis.symm
        · exact ih.join (h _) ord dis
      exact ⟨hh.nonneg, fun i hi => (hh.reads i hi).mono (Set.union_subset
        (w.zone_mono keys Set.subset_union_left) (w.zone_mono keys Set.subset_union_right)),
          hh.bound⟩
  intro j
  rw [← pieces_eq width j a ha]
  exact aux _ _

end Round
end Cslib.Polyhedra.Hirsch.Layer.Board
