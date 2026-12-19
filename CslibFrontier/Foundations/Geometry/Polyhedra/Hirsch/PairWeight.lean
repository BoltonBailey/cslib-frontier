/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutOrder

/-!
# Pair-weighted cut families and heavy ordered cuts

Defines the product-weighted pair mass `pairMass` of a binary relation over two families of cut
sets with respect to a `Pins` weight function. Combined with the cut ordering of `CutOrder`, this
bounds the pair mass of non-`Good` cut pairs (`bad_pairs`) and extracts heavy cuts with at least
one-third of the total mass strictly older or newer (`heavy`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Pins.Relation`: binary predicate on finite key sets.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.pairMass`: double sum of `pins.weight s * pins.weight t` over
  pairs `(s, t) ∈ A × B` satisfying a relation.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Pins.pair_mono`: monotonicity of `pairMass` in both families and
  the relation.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.pair_exception`: lower bound on `pairMass` from the subset of
  `A` related to every element of `B`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.bad_pairs`: upper bound on the pair mass of non-`Good`
  pairs in a cut family from size, key-mass, and non-minimality bounds.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.heavy`: existence of cuts whose `Newer`-successors and
  `Newer`-predecessors each carry more than one-third of the family's mass.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.PairWeight` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Pins

variable {Ω I : Type*} [Fintype Ω] {p : Law Ω} (pins : Pins p I)
  {A B C D : Finset (Finset I)}

open Classical in
/-- A binary relation on finite subsets of keys `I`. -/
abbrev Relation (I : Type*) := Finset I → Finset I → Prop

open Classical in
/-- Total product weight of pairs `(s, t) ∈ A × B` satisfying `P s t`. -/
def pairMass (A B : Finset (Finset I)) (P : Relation I) :=
  ∑ s ∈ A, pins.weight s * pins.mass (B.filter (P s))

open Classical in
/-- Pair mass is monotone under enlarging either family or weakening the relation. -/
theorem pair_mono {P Q : Relation I} (ha : A ⊆ C) (hb : B ⊆ D) (hp : ∀ s ∈ A, ∀ t ∈ B, P s t →
    Q s t) :
    pins.pairMass A B P ≤ pins.pairMass C D Q := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ha (f := fun s =>
    pins.weight s *
      pins.mass (D.filter (Q s))) (fun _ _ _ =>
        mul_nonneg (pins.positive _).le (pins.mass_nonneg _)))
  apply Finset.sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (pins.positive s).le
  apply pins.mass_mono
  intro t ht
  obtain ⟨ht', h⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hb ht', hp _ hs _ ht' h⟩

open Classical in
/-- Transposing the relation swaps the two families in `pairMass`. -/
private theorem pair_flip (A B : Finset (Finset I)) (P : Relation I) :
    pins.pairMass A B (fun s t => P t s) = pins.pairMass B A P := by
  simp only [pairMass, mass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [mul_comm]

open Classical in
/-- Pair mass is subadditive under disjunction of relations. -/
private theorem pair_or (A B : Finset (Finset I)) (P Q : Relation I) :
    pins.pairMass A B (fun s t => P s t ∨ Q s t) ≤ pins.pairMass A B P + pins.pairMass A B Q := by
  unfold pairMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pins.positive s).le
  exact (pins.mass_mono (by intro t ht; simpa [and_or_left] using ht)).trans (pins.mass_union ..)

open Classical in
/-- The pair mass of the always-true relation is the product of the two family masses. -/
private theorem pair_full (A B : Finset (Finset I)) :
    pins.pairMass A B (fun _ _ => True) = pins.mass A * pins.mass B := by
  simp [pairMass, mass, Finset.sum_mul]

open Classical in
/-- A uniform upper bound `M` on the slice masses `pins.mass (B.filter (P s))` bounds
`pins.pairMass A B P` by `pins.mass A * M`. -/
private theorem pair_bound {P : Relation I} {M : ℝ} (hh : ∀ s ∈ A, pins.mass (B.filter (P s)) ≤ M) :
    pins.pairMass A B P ≤ pins.mass A * M := by
  rw [mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hh s hs) (pins.positive _).le

open Classical in
/-- Averaging principle: if `pins.pairMass A B P` exceeds `pins.mass A * M`, some `s ∈ A` has
slice mass strictly exceeding `M`. -/
private theorem pair_exists {P : Relation I} {M : ℝ} (hh : pins.mass A * M < pins.pairMass A B P) :
    ∃ s ∈ A, M < pins.mass (B.filter (P s)) := by
  by_contra! hn
  exact hh.not_ge (pins.pair_bound hn)

open Classical in
/-- The mass of elements in `A` related to all of `B`, times `pins.mass B`, is at most
`pins.pairMass A B P`. -/
theorem pair_exception {P : Relation I} (A B : Finset (Finset I)) :
    pins.mass (A.filter fun s => ∀ t ∈ B, P s t) * pins.mass B ≤ pins.pairMass A B P := by
  rw [← pair_full]
  exact pins.pair_mono (Finset.filter_subset ..) Finset.Subset.rfl
    (fun _ hs t ht _ => (Finset.mem_filter.mp hs).2 t ht)

end Cslib.Polyhedra.Hirsch.Layer.Pins

namespace Cslib.Polyhedra.Hirsch.Layer.Trial.Core

variable {Ω I : Type*} [Fintype Ω] {p : Law Ω} (pins : Pins p I)
  {rank : I → ℕ} (core : Core rank) (list : Finset (Finset I))

open Classical in
/-- One-sided failure of `Core.Good`: some key `g ∈ s` either lies in `t` or breaks
`near g`-minimality of `t`. -/
private def Fails (s t : Finset I) := ∃ g ∈ s, g ∈ t ∨ ¬(core.near g).Minimal t

open Classical in
/-- Upper bound on the pair mass of non-`Good` pairs in `list`, given maximum cut size `K`,
per-key mass bound `key`, and per-key non-minimality mass bound `loss`. -/
theorem bad_pairs {K : ℕ} {loss key : ℝ} (hk : 0 ≤ key) (hl : 0 ≤ loss)
    (hsize : ∀ s ∈ list, s.card ≤ K)
    (hkey : ∀ g, pins.mass (list.filter (g ∈ ·)) ≤ key)
    (hloss : ∀ g, (∃ s ∈ list, g ∈ s) → pins.mass (list.filter fun t => ¬(core.near g).Minimal t) ≤
      loss) :
    pins.pairMass list list (fun s t => ¬core.Good s t) ≤ 2 * pins.mass list *
      (K * (key + loss)) := by
  have one : pins.pairMass list list core.Fails ≤ pins.mass list * (K * (key + loss)) := by
    apply pins.pair_bound
    intro s hs
    let f := fun g => list.filter (g ∈ ·) ∪ list.filter (fun t => ¬(core.near g).Minimal t)
    calc
      _ ≤ ∑ g ∈ s, pins.mass (f g) := by
        apply pins.mass_cover
        intro t ht
        obtain ⟨ht, g, hg, hh⟩ := Finset.mem_filter.mp ht
        exact ⟨g, hg, by simpa [f, ht] using hh⟩
      _ ≤ ∑ _ ∈ s, (key + loss) := Finset.sum_le_sum fun g hg =>
        (pins.mass_union ..).trans (add_le_add (hkey g) (hloss g ⟨s, hs, hg⟩))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize s hs)) (add_nonneg hk hl)
  have cover : ∀ s ∈ list, ∀ t ∈ list, ¬core.Good s t → core.Fails s t ∨ core.Fails t s := by
    intro s _ t _ hn
    by_contra! hh
    apply hn
    exact ⟨Finset.disjoint_left.mpr (fun g hg ht => hh.1 ⟨g, hg,.inl ht⟩),
      fun g hg => by_contra (fun ht => hh.1 ⟨g, hg,.inr ht⟩),
      fun g hg => by_contra (fun ht => hh.2 ⟨g, hg,.inr ht⟩)⟩
  have both := (pins.pair_mono Finset.Subset.rfl Finset.Subset.rfl cover).trans
    (pins.pair_or list list core.Fails (fun s t => core.Fails t s))
  rw [pins.pair_flip list list core.Fails] at both
  linarith

open Classical in
/-- If every element of `list` is a `core.Cut` and the non-`Good` pair mass is strictly less than
`(pins.mass list) ^ 2 / 3`, then `list` contains both a cut with heavy `Newer`-successors and a cut
with heavy `Newer`-predecessors. -/
theorem heavy {beta : ℝ} (hc : ∀ s ∈ list, core.Cut s)
    (hb : pins.pairMass list list (fun s t => ¬core.Good s t) ≤ beta)
    (hh : 3 * beta < (pins.mass list) ^ 2) :
    (∃ s ∈ list, pins.mass list / 3 < pins.mass (list.filter (core.Newer s))) ∧
    (∃ t ∈ list, pins.mass list / 3 < pins.mass (list.filter (fun s => core.Newer s t))) := by
  let old := fun s t => core.Newer t s
  let bad := fun s t => ¬core.Good s t
  let good := fun s t => core.Newer s t ∨ old s t
  have sub : ∀ s ∈ list, ∀ t ∈ list, True → bad s t ∨ good s t := by
    intro s hs t ht _
    by_cases hg : core.Good s t
    · exact .inr (hg.order (hc _ hs) (hc _ ht))
    · exact .inl hg
  have bound := (pins.pair_mono Finset.Subset.rfl Finset.Subset.rfl sub).trans
    ((pins.pair_or list list bad good).trans
      (add_le_add hb (pins.pair_or list list core.Newer old)))
  rw [pins.pair_full] at bound
  have he : pins.pairMass list list old = pins.pairMass list list core.Newer :=
    pins.pair_flip list list core.Newer
  have low : pins.mass list * (pins.mass list / 3) < pins.pairMass list list core.Newer := by
    linarith
  exact ⟨pins.pair_exists low, pins.pair_exists (P := old) (low.trans_eq he.symm)⟩

end Cslib.Polyhedra.Hirsch.Layer.Trial.Core
