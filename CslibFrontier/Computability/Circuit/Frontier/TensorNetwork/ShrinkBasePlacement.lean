/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTagScan
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log

/-!
# Offsets and colors of an indexed directed base

The outgoing and incoming slots of a directed base permutation give a two-sided rotation
map. The two incidences of a base arc have the same binary displacement. One color scan
and one offset scan separate the two endpoint mask tests and the tags of opposite roles.
Both scans visit the base vertices in increasing order, and the offset scan compares binary
tags by their little-endian numbers. These choices give explicit color and offset tables, not
only their existence.

## Main definitions

* `incidences` pairs the two ends of each directed arc.
* `baseColor` and `baseOffset` are the colors and tag offsets chosen by the two scans.
* `tagWordOrder` compares binary tags by their numbers under `BitString.zmodEquivFin`.
* `tagBits` is a sufficient width depending only on the degree.

## Main results

* `baseColor_proper`: on a loop-free base, the two ends of each arc get different colors.
* `baseOffset_separates`: on a loop-free base, the chosen offsets separate the packed endpoint
  tags from the tags of either kind of opposite end.

## References

* A step in the shrinking construction of [OpenAI2026EuclideanSpectrum],
  `compressor-appendix.tex` lines 29–37 and 56–72.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {m d : ℕ} (base : Equiv.Perm (Fin m × Fin d))

/-- Two incidences per directed slot, with the inverse permutation at incoming slots. -/
def incidences : RotationMap (Fin m) (Fin d ⊕ Fin d) where
  rot
    | (v, .inl i) => let (w,j) := base (v,i); (w,.inr j)
    | (v, .inr i) => let (w,j) := base.symm (v,i); (w,.inl j)
  rot_involutive := by rintro ⟨v, i | i⟩ <;> simp

/-- Both incidences of a loop-free base have distinct endpoints. -/
theorem incidences_loopless (h : ∀ p, (base p).1 ≠ p.1)
    (v : Fin m) (i : Fin d ⊕ Fin d) : (incidences base).neighbor v i ≠ v := by
  cases i with
  | inl i => exact h (v,i)
  | inr i =>
    intro he
    have hn := h (base.symm (v,i))
    rw [base.apply_symm_apply] at hn
    exact hn he.symm

/-- Read the displacement in the original outgoing numbering at either incidence. -/
def incidenceShift {T : Type*} (shift : Fin m × Fin d → T) : Fin m × (Fin d ⊕ Fin d) → T
  | (v,.inl i) => shift (v,i)
  | (v,.inr i) => shift (base.symm (v,i))

/-- Reversing an incidence preserves the stored tag displacement. -/
theorem incidenceShift_reverse {T : Type*} (shift : Fin m × Fin d → T)
    (p : Fin m × (Fin d ⊕ Fin d)) :
    incidenceShift base shift ((incidences base).rot p) = incidenceShift base shift p := by
  obtain ⟨v, i | i⟩ := p <;> simp [incidences, incidenceShift]

/-- Zero and each outgoing tag displacement are exactly the possible shifts of the
assigned bundle's two endpoints. -/
def localShift {T : Type*} [Zero T] (shift : Fin m × Fin d → T) (v : Fin m) : Fin (d + 1) → T :=
  Fin.cases 0 (fun i => shift (v,i))

/-- The greedy color of each base vertex. The scan avoids the colors of the neighbors along
both outgoing and incoming arcs, so `2 * d + 1` colors suffice. -/
def baseColor (v : Fin m) : Fin (2 * d + 1) :=
  Fin.cast (by simp [two_mul]) (greedyColor (incidences base) v)

/-- On a loop-free base, the two ends of each directed arc get different colors. -/
theorem baseColor_proper (h : ∀ p, (base p).1 ≠ p.1) (a : Fin m × Fin d) :
    baseColor base (base a).1 ≠ baseColor base a.1 :=
  (Fin.cast_injective _).ne (greedyColor_proper _ (incidences_loopless base h) a.1 (.inl a.2)).symm

/-- The numeric order on binary tags: compare their little-endian numbers. -/
@[instance_reducible] def tagWordOrder (k : ℕ) : LinearOrder (Fin k → ZMod 2) :=
  (BitString.zmodEquivFin k).linearOrder

/-- Under `tagWordOrder`, numbering the tags is an order isomorphism. -/
def tagWordOrderIso (k : ℕ) :
    letI := tagWordOrder k
    (Fin k → ZMod 2) ≃o Fin (2 ^ k) :=
  letI := tagWordOrder k
  { toEquiv := BitString.zmodEquivFin k, map_rel_iff' := Iff.rfl }

/-- A tag dimension chosen entirely from the input degree before seeing any base graph. -/
def tagBits (d : ℕ) : ℕ := Nat.log 2 (2 * d * ((d + 1) + (d + 1) ^ 2)) + 1

/-- The public tag space is larger than the greedy scan's forbidden set. -/
theorem tagBits_capacity (d : ℕ) : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ tagBits d :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- The capacity hypothesis of `greedyOffsets` for the incidences of a degree-`d` base and
binary tags of width `k`. -/
theorem baseOffset_capacity {k : ℕ} (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) :
    Fintype.card (Fin d ⊕ Fin d) * ((d + 1) + (d + 1) * (d + 1)) <
      Fintype.card (Fin k → ZMod 2) := by
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, ZMod.card, two_mul, sq]
    using hk

/-- The tag offsets chosen by the greedy scan, with tags compared by `tagWordOrder`. -/
def baseOffset {k : ℕ} (shift : Fin m × Fin d → Fin k → ZMod 2)
    (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) : Fin m → Fin k → ZMod 2 :=
  letI := tagWordOrder k
  greedyOffsets (incidences base) (incidenceShift base shift) (localShift shift)
    (baseOffset_capacity hk)

/-- On a loop-free base, the offsets separate both possible packed endpoint tags from the tag
of a thick opposite end (first conjunct) and from every tag of a thin one (second conjunct). -/
theorem baseOffset_separates {k : ℕ} (h : ∀ p, (base p).1 ≠ p.1)
    (shift : Fin m × Fin d → Fin k → ZMod 2) (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) :
    let t := baseOffset base shift hk
    (∀ v i a, t v + localShift shift v a ≠ incidenceShift base shift (v, i)) ∧
      ∀ v i a b, t v + localShift shift v a ≠ incidenceShift base shift (v, i) +
        t ((incidences base).neighbor v i) + localShift shift ((incidences base).neighbor v i) b :=
  letI := tagWordOrder k
  greedyOffsets_endpoints (fun x => funext fun i => CharTwo.add_self_eq_zero (x i))
    (incidences base) (incidences_loopless base h) (incidenceShift base shift)
    (incidenceShift_reverse base shift) (localShift shift) (baseOffset_capacity hk)

end Cslib.Circuits.Frontier.ShrinkPacking
