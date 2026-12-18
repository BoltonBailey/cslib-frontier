/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBasePlacement

/-!
# Distinct base vertices of physical shrinking motifs

The separated tag offsets distinguish the other CD endpoint from either end of
its assigned bundle. A thin opposite endpoint uses the local shift of its own
bundle, including when this bundle differs from the one assigned to the motif.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {T L : Type*} [AddCommGroup T] {n d : ℕ} (G : Geometry (Fin n) T L d)

/-- The new base is the old base paired with the retained tag. -/
def packedBase {X : Type*} : Position X T L → X × T
  | (x, t, _) => (x, t)

private def oldTag (e : Dart (Fin n) T L d) := (packed e).2.1

variable (shift : Fin n × Fin d → T)
    (transport : ∀ a j, G.tags a j = j + shift a)

include transport

private theorem thin_tag (first : Bool) (e : Dart (Fin n) T L d) :
    ∃ i, (G.thinSite first e).2.1 =
      oldTag e + G.offset e.1.1 + localShift shift e.1.1 i := by
  obtain ⟨⟨x, i⟩, u, h, j, g⟩ := e
  cases first with
  | false =>
    refine ⟨h.succ, ?_⟩
    exact transport (x, h) _
  | true => exact ⟨0, (add_zero _).symm⟩

private theorem motif_incidence (binary : ∀ j : T, j + j = 0) (m : G.Motif) :
    let c := G.thinEnd m
    let z := G.otherEnd m
    ∃ i, (incidences G.base).neighbor c.1.1 i = z.1.1 ∧
      oldTag z = oldTag c + incidenceShift G.base shift (c.1.1, i) := by
  obtain ⟨e, hm⟩ := m
  dsimp only
  by_cases h : G.thick e = true
  · simp only [thinEnd, otherEnd, h, ite_true]
    refine ⟨.inr (G.base e.1).2, ?_, ?_⟩
    · exact congrArg Prod.fst (G.base.symm_apply_apply e.1)
    · change oldTag e = G.tags e.1 (oldTag e) + shift (G.base.symm (G.base e.1))
      rw [Equiv.symm_apply_apply, transport, add_assoc, binary, add_zero]
  · simp only [thinEnd, otherEnd, h]
    exact ⟨.inl e.1.2, rfl, transport e.1 (oldTag e)⟩

variable (unary : ∀ x i a, G.offset x + localShift shift x a ≠ incidenceShift G.base shift (x, i))
    (pairwise : ∀ x i a b, G.offset x + localShift shift x a ≠
      incidenceShift G.base shift (x, i) + G.offset ((incidences G.base).neighbor x i) +
        localShift shift ((incidences G.base).neighbor x i) b)

include unary pairwise

private theorem other_tag_ne (binary : ∀ j : T, j + j = 0) (first side : Bool) (m : G.Motif) :
    (G.thinSite side (G.thinEnd m)).2.1 ≠ (G.place first (G.otherEnd m)).2.1 := by
  let c := G.thinEnd m
  let z := G.otherEnd m
  change (G.thinSite side c).2.1 ≠ (G.place first z).2.1
  obtain ⟨i, hn, ht⟩ := G.motif_incidence shift transport binary m
  change (incidences G.base).neighbor c.1.1 i = z.1.1 at hn
  change oldTag z = oldTag c + incidenceShift G.base shift (c.1.1, i) at ht
  obtain ⟨a, ha⟩ := G.thin_tag shift transport side c
  by_cases hz : G.thick z = true
  · rw [place, ite_eq_left hz, ha]
    change _ ≠ oldTag z
    rw [ht, add_assoc]
    exact fun h => unary _ i a (add_left_cancel h)
  · rw [place, ite_eq_right hz, ha]
    obtain ⟨b, hb⟩ := G.thin_tag shift transport first z
    rw [hb, ht, ← hn]
    simpa only [add_assoc, ne_eq, add_right_inj] using pairwise c.1.1 i a b

/-- The three physical site labels in either layout lie at distinct new bases.
The hypotheses on the offsets are the two scan inequalities of `exists_base_placement`. -/
theorem roleSite_injective (binary : ∀ j : T, j + j = 0) (first : Bool) (m : G.Motif) :
    Function.Injective (fun s => packedBase (G.roleSite first m s)) := by
  have ab (b : Bundle (Fin n) T L d) :
      ((G.endSlots true b).1).1 ≠ ((G.endSlots false b).1).1 :=
    fun h => (G.proper b.1) (congrArg G.color h.symm)
  have ar (f : Bool) : packedBase (G.thinSite f (G.thinEnd m)) ≠
      packedBase (G.place first (G.otherEnd m)) :=
    fun h => G.other_tag_ne shift transport unary pairwise binary first f m (congrArg Prod.snd h)
  have sep : packedBase (G.roleSite first m .merged) ≠
      packedBase (G.roleSite first m .opposite) := by
    cases first
    · exact fun h => (ab (G.assignedBundle m)) (congrArg (fun x : Fin n × T => x.1) h.symm)
    · exact fun h => (ab (G.assignedBundle m)) (congrArg (fun x : Fin n × T => x.1) h)
  intro a b h
  cases a <;> cases b
  all_goals first | rfl | exact (sep h).elim | exact (sep h.symm).elim |
    exact (ar _ h).elim | exact (ar _ h.symm).elim

omit transport unary pairwise

/-- Actual retained supply slots join distinct new bases whenever the three site labels
of their own motif are separated. -/
theorem slotEnd_ne_of_injective (first : Bool) {out : ℕ}
    (separated : ∀ m, Function.Injective (fun s => packedBase (G.roleSite first m s)))
    (a : G.PhysicalSlot first out) :
    packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a) := by
  obtain ⟨e, m, j⟩ := a
  exact fun eq => retained j ((internal_iff first e).mp (separated m eq))

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout Geometry

/-- Actual shrinking data for binary tag translations and a chosen offset scan. -/
def translatedGeometry {n d k : ℕ} {L : Type*} (base : Equiv.Perm (Fin n × Fin d))
    (color : Fin n → Fin (2 * d + 1)) (proper : ∀ a, color (base a).1 ≠ color a.1)
    (shift : Fin n × Fin d → Fin k → ZMod 2) (offset : Fin n → Fin k → ZMod 2)
    (mask : Fin n × Fin d → Fin (2 * d + 1) → Bool) (slots : Fin n × Fin d → Equiv.Perm (Fin d))
    (rest : Fin n × Fin d → Equiv.Perm L) : Geometry (Fin n) (Fin k → ZMod 2) L d :=
  ⟨base, color, proper, mask, slots, fun a => Equiv.addRight (shift a), rest, offset⟩

/-- With the greedy colors and tag offsets of a loop-free base, the two ends of every physical
slot have different packed bases, for every choice of masks, slots and lanes. -/
theorem translatedGeometry_slotEnd_ne {n d k : ℕ} {L : Type*} (base : Equiv.Perm (Fin n × Fin d))
    (loopless : ∀ a, (base a).1 ≠ a.1) (shift : Fin n × Fin d → Fin k → ZMod 2)
    (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) (mask : Fin n × Fin d → Fin (2 * d + 1) → Bool)
    (slots : Fin n × Fin d → Equiv.Perm (Fin d)) (rest : Fin n × Fin d → Equiv.Perm L)
    (first : Bool) (out : ℕ) :
    let G := translatedGeometry base (baseColor base) (baseColor_proper base loopless) shift
      (baseOffset base shift hk) mask slots rest
    ∀ a : G.PhysicalSlot first out,
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a) := by
  intro G
  obtain ⟨unary, binary⟩ := baseOffset_separates base loopless shift hk
  exact G.slotEnd_ne_of_injective first fun m => G.roleSite_injective shift (fun _ _ => rfl)
    unary binary (fun j => funext fun i => CharTwo.add_self_eq_zero (j i)) first m

end Cslib.Circuits.Frontier.ShrinkPacking
