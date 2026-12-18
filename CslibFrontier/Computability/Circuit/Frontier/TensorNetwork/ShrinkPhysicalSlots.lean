/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkRoleSites
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOppositeRoles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotBudget

/-!
# Physical slots of the two shrinking layouts

Every retained supply wire has its prescribed number of parallel slots, with the
source and destination placed at actual packed positions. Both incident counts are
uniform and bounded by the output degree.

## Main definitions

* `roleSite` places each motif role. `PhysicalSlot` indexes the retained copies and
  `slotEnd` gives their endpoints.

## Main results

* `card_roleSite` and `card_roleRecords` count preimages of physical positions.
* `card_slotEnd`, `slotDegree_le`, `sum_keptCount_le_out` and `keptCount_le_out` control
  incidence at each end.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- Location of a six-party site in a particular old-arc motif. -/
@[expose] def roleSite (first : Bool) (m : G.Motif) : Site → Position X T L
  | .merged => (G.endSlots first (G.assignedBundle m)).1
  | .opposite => (G.endSlots (!first) (G.assignedBundle m)).1
  | .remote => G.place first (G.otherEnd m)

/-- Each of the three site labels occurs equally often at every packed position. -/
theorem card_roleSite (first : Bool)
    (s : Site) (v : Position X T L) :
    Nat.card {m : G.Motif // G.roleSite first m s = v} = d * (3 * (2 ^ (2 * d + 1) * d / 4)) := by
  cases s with
  | merged => exact G.card_bundleEnd first v
  | opposite => exact G.card_bundleEnd (!first) v
  | remote => exact G.card_otherEnd first v

/-- Absorbed edges have no physical slots. Each retained edge has its own floor allocation. -/
@[expose] def keptCount (d out : ℕ) (first : Bool) (e : Supply) : ℕ :=
  if firstGroup e = first then 0 else slotCount (2 ^ (2 * d + 1) * d) d out e

/-- An allocated subdivision index witnesses that its supply edge survives absorption. -/
theorem retained {out : ℕ} {first : Bool} {e : Supply} (j : Fin (keptCount d out first e)) :
    firstGroup e ≠ first :=
  fun he => by simpa [keptCount, he] using j.isLt

/-- A supply edge, its old-arc motif, and one of the allocated parallel slots. -/
abbrev PhysicalSlot (first : Bool) (out : ℕ) :=
  Σ e : Supply, G.Motif × Fin (keptCount d out first e)

/-- The position that owns a local record, determined by its role and its motif. -/
@[expose] def recordSite {I : Type*} {R : I → Type*} (first : Bool) (label : I → Site) :
    ((i : I) × G.Motif × R i) → Position X T L
  | ⟨i, m, _⟩ => G.roleSite first m (label i)

/-- Source for outgoing incidence counts, or destination for incoming counts. -/
@[expose]
def slotEnd (first outgoing : Bool) {out : ℕ} (a : G.PhysicalSlot first out) : Position X T L :=
  let ⟨e, m, _⟩ := a
  let party := if outgoing then supplySrc e else supplyTgt e
  G.roleSite first m (site first party)

/-- Count records attached to motif roles at a single physical position. The record
type may depend on the role, so this counts both map arguments and parallel slots. -/
theorem card_roleRecords {I : Type*} [Fintype I] (R : I → Type*) [∀ i, Finite (R i)]
    (first : Bool) (label : I → Site)
    (v : Position X T L) :
    Nat.card {a : (i : I) × G.Motif × R i // G.recordSite first label a = v} =
      d * (3 * (2 ^ (2 * d + 1) * d / 4)) * ∑ i, Nat.card (R i) := by
  classical
  let eqv : {a : (i : I) × G.Motif × R i // G.recordSite first label a = v} ≃
      (i : I) × {m : G.Motif // G.roleSite first m (label i) = v} × R i :=
    { toFun := fun ⟨⟨i, m, t⟩, h⟩ => ⟨i, ⟨m, h⟩, t⟩
      invFun := fun ⟨i, ⟨m, h⟩, t⟩ => ⟨⟨i, m, t⟩, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Motif, Dart, ShrinkDart]
  have h4 : 4 ≤ 2 ^ (2 * d + 1) * d :=
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2 * d + 1 by omega)).trans
      (Nat.le_mul_of_pos_right _ hd)
  have hf (i : I) : Finite {m : G.Motif // G.roleSite first m (label i) = v} :=
    Nat.finite_of_card_ne_zero ((G.card_roleSite first (label i) v).trans_ne
      (Nat.mul_pos hd (Nat.mul_pos (by decide) (Nat.div_pos h4 (by decide)))).ne')
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp only [Nat.card_prod, G.card_roleSite, Finset.mul_sum]

/-- Exact common incoming and outgoing physical degree of every packed position. -/
theorem card_slotEnd (first outgoing : Bool)
    (out : ℕ) (v : Position X T L) :
    Nat.card {a : G.PhysicalSlot first out // G.slotEnd first outgoing a = v} =
      d * (3 * (2 ^ (2 * d + 1) * d / 4)) * ∑ e, keptCount d out first e := by
  simpa only [slotEnd, PhysicalSlot, recordSite, Nat.card_fin] using G.card_roleRecords
    (fun e => Fin (keptCount d out first e)) first
    (fun e => site first (if outgoing then supplySrc e else supplyTgt e)) v

/-- The common physical degree of the selected layout fits before zero-width padding. -/
theorem slotDegree_le (first : Bool) (out : ℕ) :
    d * (3 * (2 ^ (2 * d + 1) * d / 4)) * ∑ e, keptCount d out first e ≤ out := by
  apply count_le_degree
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 3 (Nat.mul_div_le _ _)

/-- The retained slots of a motif fit in the output degree. -/
theorem sum_keptCount_le_out (out : ℕ) (first : Bool) :
    ∑ e, keptCount d out first e ≤ out := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [keptCount]
  have four : 4 ≤ 3 * (2 ^ (2 * d + 1) * d) :=
    calc 4 ≤ 3 * (2 ^ 1 * 1) := by decide
      _ ≤ 3 * (2 ^ (2 * d + 1) * d) := by gcongr <;> omega
  exact (Nat.le_mul_of_pos_left _ (by simpa using hd)).trans
    (count_le_degree (q := 1) four out first)

/-- Each supply edge has at most `out` retained slots. -/
theorem keptCount_le_out (out : ℕ) (first : Bool) (e : Supply) : keptCount d out first e ≤ out :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans
    (sum_keptCount_le_out out first)

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
