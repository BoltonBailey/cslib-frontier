/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLaneSplit
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNextBase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkIdentifierOrder

/-!
# Numbered shrinking levels with a flat binary lane

Split one incoming lane and use its actual shifts in the packing geometry. Number
the packed bases by the old base and its tag. In either chosen layout, the physical
output slots and unused lane form another graph of the same numbered type.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open SixPartyLayout Geometry BitString

/-- A loop-free numbered base with one flat binary displacement per outgoing dart. -/
structure Level (n degree bits : ℕ) where
  /-- Bijection between outgoing and incoming base slots. -/
  base : Equiv.Perm (Fin n × Fin degree)
  /-- The base endpoints of each physical wire are distinct. -/
  loopless : ∀ a, (base a).1 ≠ a.1
  /-- Translation on the full remaining binary lane. -/
  shift : Fin n × Fin degree → BitString bits

/-- The actual physical routing determined by the public level. -/
def Level.route {n degree bits : ℕ} (A : Level n degree bits) :
    Equiv.Perm ((Fin n × Fin degree) × BitString bits) :=
  Equiv.prodShear A.base (fun e => Equiv.addRight (A.shift e))

/-- Rename both base vertices and local slots without changing the physical rotation. -/
def renumber {X D : Type} {n d r : ℕ} (nodes : X ≃ Fin n) (slots : D ≃ Fin d)
    (B : Equiv.Perm (X × D)) (δ : X × D → BitString r) (ne : ∀ a, (B a).1 ≠ a.1) : Level n d r :=
  let ids := nodes.prodCongr slots
  { base := ids.symm.trans (B.trans ids)
    loopless := fun a eq => ne (ids.symm a) (nodes.injective
      (eq.trans (nodes.apply_symm_apply _).symm))
    shift := fun e => δ (ids.symm e) }

/-- Renumbering commutes pointwise with the physical route, including its lane shift. -/
theorem renumber_route {X D : Type} {n d r : ℕ} (nodes : X ≃ Fin n)
    (slots : D ≃ Fin d) (B : Equiv.Perm (X × D)) (δ : X × D → BitString r)
    (ne : ∀ a, (B a).1 ≠ a.1) (b : X × D) (g : BitString r) :
    let ids := (nodes.prodCongr slots).prodCongr (Equiv.refl (BitString r))
    (renumber nodes slots B δ ne).route (ids (b, g)) =
      ids (Equiv.prodShear B (fun e => Equiv.addRight (δ e)) (b, g)) := by
  obtain ⟨x, i⟩ := b
  simp [renumber, Level.route, Equiv.prodShear]

/-- Join the old base number and the tag number in the new base. -/
def packedNumbers (n k : ℕ) : (Fin n × (Fin k → ZMod 2)) ≃ Fin (n * 2 ^ k) :=
  ((Equiv.refl _).prodCongr (BitString.zmodEquivFin k)).trans finProdFinEquiv

/-- Tag displacement of an old directed arc, extracted from its numbered lane. -/
def Level.tagShift {n j r : ℕ} (A : Level n (2 ^ j)
    ((2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + r)))) (a : Fin n × Fin (2 ^ j)) :=
  toZModSpace (Fin (tagBits (2 ^ j))) (fstBits (sndBits (sndBits (A.shift a))))

/-- Concrete shrinking geometry. Both label tables are fixed before choosing a
layout, a summand, or any field widths. -/
noncomputable def Level.shrinkGeometry {n j r : ℕ} (A : Level n (2 ^ j)
    ((2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + r)))) :
    Geometry (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) :=
  translatedGeometry A.base (baseColor A.base) (baseColor_proper A.base A.loopless)
    A.tagShift (baseOffset A.base A.tagShift (tagBits_capacity _)) (fun e => fstBits (A.shift e))
    (fun e => numberedTranslation (fstBits (sndBits (A.shift e))))
    (fun e => Equiv.addRight (sndBits (sndBits (sndBits (A.shift e)))))

private theorem nextLevel {n d k r : ℕ}
    (G : Geometry (Fin n) (Fin k → ZMod 2) (BitString r) d)
    (commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first : Bool) (out : ℕ) [LinearOrder (G.PaddedSlot first out)]
    (size : 2 ≤ 2 ^ k) (real : ∀ a : G.PhysicalSlot first out,
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a)) :
    let ids := ((packedNumbers n k).prodCongr (Equiv.refl (Fin out))).prodCongr
      (Equiv.refl (BitString r))
    ∃ next : Level (n * 2 ^ k) out r, ∀ dart,
      next.route (ids dart) =
        ids (G.inBaseCoordinates commute first (cyclicTag (BitString.zmodEquivFin k)) dart) := by
  let next := cyclicTag (BitString.zmodEquivFin k)
  let B := G.newBase (out := out) commute first next
  let δ := G.newShift (out := out) commute first next
  have proper := G.newBase_loopless (out := out) commute first next (cyclicTag_ne size _) real
  refine ⟨renumber (packedNumbers n k) (Equiv.refl _) B δ proper, ?_⟩
  rintro ⟨b, g⟩
  rw [G.inBaseCoordinates_eq commute first next]
  with_reducible exact renumber_route (packedNumbers n k) (Equiv.refl _) B δ proper b g

/-- Read the old rotation in the four segments of its lane and construct both possible
next levels. The dimensions of the new base and lane were fixed before the graph. -/
theorem Level.canonical_shrink {n j r : ℕ} (supply : Fin 8 ≃ Supply)
    (A : Level n (2 ^ j) ((2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + r)))) :
    let d := 2 ^ j
    let k := tagBits d
    let read := split (2 * d + 1) j k r
    let G := A.shrinkGeometry
    ∃ commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t,
      (∀ a g, G.move (a, read g) = (A.base a, read (g + A.shift a))) ∧
      ∀ first out,
        letI := G.compactIdentifierOrder supply first out
        let ids := ((packedNumbers n k).prodCongr (Equiv.refl (Fin out))).prodCongr
          (Equiv.refl (BitString r))
        ∃ next : Level (n * 2 ^ k) out r, ∀ dart,
          next.route (ids dart) =
            ids (G.inBaseCoordinates commute first (cyclicTag (BitString.zmodEquivFin k))
              dart) := by
  intro d k read G
  let rest (a : Fin n × Fin d) := sndBits (sndBits (sndBits (A.shift a)))
  have commute (a) (g t : BitString r) : G.rest a (g + t) = G.rest a g + t :=
    add_right_comm g t (rest a)
  refine ⟨commute, fun a g => (split_add_eq_oldDartRoute A.base A.shift a g).symm,
    fun first out => ?_⟩
  have hd : 0 < d := Nat.two_pow_pos j
  have size : 2 ≤ 2 ^ k := by
    have cap := tagBits_capacity d
    have width : 0 < 2 * d * ((d + 1) + (d + 1) ^ 2) := by positivity
    exact (Nat.succ_le_succ width).trans cap
  have real (a : G.PhysicalSlot first out) :
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a) :=
    translatedGeometry_slotEnd_ne A.base A.loopless A.tagShift (tagBits_capacity d) _ _ _ first
      out a
  with_reducible
    exact @nextLevel n d k r G commute first out
      (G.compactIdentifierOrder supply first out) size real

open PortRefresh RotationMap

/-- Absorb the port bits into the numbered base. The external slot keeps the suffix
of its old displacement and the internal and cyclic slots have zero displacement. -/
def Level.refresh {n j r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ j) (j + r))
    (ports : RotationMap (Fin (2 ^ j)) D) (hn : 2 ≤ 2 ^ j)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    Level (n * 2 ^ j) d₀ r :=
  let next := finRotate (2 ^ j)
  let B := PortRefresh.route A.base ports next pad
  let δ (e : (Fin n × Fin (2 ^ j)) × Slot D pad) :=
    let (a, slot) := e
    slot.elim (fun _ => sndBits (A.shift a)) (fun _ => 0)
  renumber finProdFinEquiv slots B δ
    (fun a => route_ne A.base ports next pad
      (fun x h => A.loopless x (congrArg Prod.fst h)) nl
      (fun _ => cyclicTag_ne hn (Equiv.refl _)) a.1 a.2)

/-- The new level realizes the physical degree-restoring slot permutation on the same suffix. -/
theorem Level.refresh_route {n j r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ j) (j + r))
    (ports : RotationMap (Fin (2 ^ j)) D) (hn : 2 ≤ 2 ^ j)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (b : (Fin n × Fin (2 ^ j)) × Slot D pad) (g : BitString r) :
    let ids := (finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl (BitString r))
    (A.refresh ports hn nl slots).route (ids (b, g)) =
      ids (laneRoute A.base ports (finRotate _) pad (fun e => sndBits (A.shift e)) (b, g)) := by
  apply renumber_route

/-- Refresh moves the port coordinates from the lane to the base and preserves the
exact total number of positions. -/
theorem refresh_positions (n j r : ℕ) :
    (n * 2 ^ j) * 2 ^ r = n * 2 ^ (j + r) := by rw [pow_add, Nat.mul_assoc]

/-- A shrinking level divides the exact number of positions by its prescribed packing
ratio, independently of the layout, base size and remaining suffix length. -/
theorem shrink_positions (n j r : ℕ) :
    let d := 2 ^ j
    let k := tagBits d
    n * 2 ^ ((2 * d + 1) + (j + (k + r))) =
      ((n * 2 ^ k) * 2 ^ r) * (2 ^ (2 * d + 1) * d) := by
  dsimp only
  simp only [pow_add]
  ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
