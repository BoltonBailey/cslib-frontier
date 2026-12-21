/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Foundations.Data.BitString.Binary.Append
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Physical ordinal and route formulas for the numbered degree refresh

Each external wire groups the consecutive old source-port words. Dropping the
low consumed port bits from one preceding route word yields its new target.
The local routes come from the public port rotation and padding template.

## Main results

* `exists_restoredDart_decode` splits any output ordinal into its vertex, port, slot and suffix.
* `externalRoute_word` computes the new external route from any old representative.
* `localRoute_word` computes an internal or padding route using a single block template.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open BitString PortRefresh RotationMap ShrinkVertexStep

variable {n p r restored pad : ℕ} {D : Type*}

/-- Number of one source position with the port absorbed into its base. -/
@[expose] def positionWord (a : Fin n × Fin (2 ^ p)) (g : BitString r) : ℕ :=
  (finProdFinEquiv a).val * 2 ^ r + (equivFin r g).val

/-- Original physical wire in the bundle at a fixed suffix and source-port index. -/
@[expose] def oldDart (a : Fin n × Fin (2 ^ p)) (g : BitString r) (sourcePort : Fin (2 ^ p)) :
    Arc n (2 ^ p) (p + r) :=
  (a, (portSplit p r).symm (sourcePort, g))

/-- The old wire numbers of one external wire occupy a consecutive physical interval. -/
theorem oldDart_word (a : Fin n × Fin (2 ^ p)) (g : BitString r) (port : Fin (2 ^ p)) :
    (arcNumber _ _ _ (oldDart a g port)).val = positionWord a g * 2 ^ p + port.val := by
  change (equivFin _ (Fin.append ((equivFin p).symm port) g)).val +
    2 ^ (p + r) * (finProdFinEquiv a).val = _
  rw [val_equivFin_append, Equiv.apply_symm_apply, pow_add]
  unfold positionWord
  ring

/-- Drop the consumed port bits from an old dart to obtain its absorbed position and suffix. -/
theorem oldDart_dropPort (e : Arc n (2 ^ p) (p + r)) :
    (arcNumber _ _ _ e).val / 2 ^ p = positionWord e.fst (portSplit p r e.snd).snd := by
  obtain ⟨a, g⟩ := e
  obtain ⟨⟨port, suffix⟩, rfl⟩ := (portSplit p r).symm.surjective g
  rw [Equiv.apply_symm_apply]
  change (arcNumber _ _ _ (oldDart a suffix port)).val / 2 ^ p = _
  rw [oldDart_word, Nat.mul_comm (positionWord a suffix), Nat.mul_add_div (Nat.two_pow_pos p),
    Nat.div_eq_of_lt port.isLt, Nat.add_zero]

/-- The actual numbered dart after absorbing the port prefix. -/
@[expose] def restoredDart (slots : Slot D pad ≃ Fin restored) (a : Fin n × Fin (2 ^ p))
    (g : BitString r) (slot : Slot D pad) : Arc (n * 2 ^ p) restored r :=
  ((finProdFinEquiv a, slots slot), g)

/-- A numbered restored arc is a packed vertex and its restored slot, followed by the suffix. -/
private theorem restoredDart_word (slots : Slot D pad ≃ Fin restored)
    (a : Fin n × Fin (2 ^ p)) (g : BitString r) (slot : Slot D pad) :
    (arcNumber _ _ _ (restoredDart slots a g slot)).val =
      ((finProdFinEquiv a).val * restored + (slots slot).val) * 2 ^ r + (equivFin r g).val := by
  change (equivFin r g).val + 2 ^ r * ((slots slot).val + restored * (finProdFinEquiv a).val) = _
  ring

/-- Decode the retained lane, local slot and vertex from the numbered restored arc. -/
private theorem restoredDart_decode (slots : Slot D pad ≃ Fin restored)
    (a : Fin n × Fin (2 ^ p)) (g : BitString r) (slot : Slot D pad) :
    let i := (arcNumber _ _ _ (restoredDart slots a g slot)).val
    i / 2 ^ r / restored = (finProdFinEquiv a).val ∧
      i / 2 ^ r % restored = (slots slot).val ∧ i % 2 ^ r = (equivFin r g).val := by
  obtain ⟨div, rem, node, slotAt, _⟩ :=
    PlacementTable.Tables.arcNumber_coordinates (finProdFinEquiv a, slots slot) g
  exact ⟨(congrArg (· / restored) div).trans node, (congrArg (· % restored) div).trans slotAt, rem⟩

/-- Every dense output ordinal decodes to one vertex, port, slot and suffix.
The route and width scans read these same three numerical fields. -/
theorem exists_restoredDart_decode (slots : Slot D pad ≃ Fin restored)
    (i : Fin (n * 2 ^ p * restored * 2 ^ r)) :
    ∃ (v : Fin n) (port : Fin (2 ^ p)) (s : Slot D pad) (g : BitString r),
      (arcNumber _ _ _).symm i = restoredDart slots (v, port) g s ∧
      i.val / 2 ^ r / restored = (finProdFinEquiv (v, port)).val ∧
      i.val / 2 ^ r % restored = (slots s).val ∧ i.val % 2 ^ r = (equivFin r g).val := by
  let ord := arcNumber (n * 2 ^ p) restored r
  let numbered := ((finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl _)).trans ord
  obtain ⟨⟨⟨⟨v, port⟩, s⟩, g⟩, eq⟩ := numbered.surjective i
  change ord (restoredDart slots (v, port) g s) = i at eq
  subst i
  exact ⟨v, port, s, g, ord.symm_apply_apply _, restoredDart_decode slots _ _ _⟩

/-- Assemble the restored external route from the old route word. -/
@[expose] def liftRouteWord (p r restored external old : ℕ) : ℕ :=
  let packed := old / 2 ^ p
  (packed / 2 ^ r * restored + external) * 2 ^ r + packed % 2 ^ r

variable {D : Type} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

/-- The external route keeps the preceding base dart and suffix, with one fixed restored slot. -/
private theorem restoredRoute_external (a : Fin n × Fin (2 ^ p)) (g : BitString r) :
    (L.refresh ports hn nl slots).route (restoredDart slots a g (.inl ())) =
      restoredDart slots (L.base a) (g + sndBits (L.shift a)) (.inl ()) :=
  L.refresh_route ports hn nl slots (a, .inl ()) g

/-- The runtime uses any representative of the old bundle's consumed source-port coordinate. -/
theorem externalRoute_word (a : Fin n × Fin (2 ^ p)) (g : BitString r) (port : Fin (2 ^ p)) :
    (arcNumber _ _ _ ((L.refresh ports hn nl slots).route
      (restoredDart slots a g (.inl ())))).val =
      liftRouteWord p r restored (slots (.inl ())).val
        (arcNumber _ _ _ (L.route (oldDart a g port))).val := by
  rw [restoredRoute_external, restoredDart_word, liftRouteWord, oldDart_dropPort]
  have suffix : (portSplit p r (L.route (oldDart a g port)).snd).snd =
      g + sndBits (L.shift a) := by
    change (portSplit p r ((portSplit p r).symm (port, g) + L.shift a)).snd = _
    rw [portSplit_add, Equiv.apply_symm_apply]
  rw [suffix]
  change _ = (positionWord (L.base a) (g + sndBits (L.shift a)) / 2 ^ r * restored +
    (slots (.inl ())).val) * 2 ^ r + positionWord (L.base a) (g + sndBits (L.shift a)) % 2 ^ r
  let s := equivFin r (g + sndBits (L.shift a))
  let b := finProdFinEquiv (L.base a)
  have packed : positionWord (L.base a) (g + sndBits (L.shift a)) =
      (finProdFinEquiv (b, s)).val := by
    change b.val * 2 ^ r + s.val = s.val + 2 ^ r * b.val
    ac_rfl
  rw [packed, finProdFinEquiv_val_div, finProdFinEquiv_val_mod]

/-- The one-block local destination in the restored slot order. -/
private def localRoute (port : Fin (2 ^ p)) : (D ⊕ Fin pad) → Fin (2 ^ p) × Slot D pad
  | .inl edge =>
    let (dest, returnEdge) := ports.rot (port, edge)
    (dest, .inr (.inl returnEdge))
  | .inr padding => (finRotate (2 ^ p) port, .inr (.inr padding))

/-- The internal and dummy arcs follow the fixed local template on every copied block. -/
private theorem restoredRoute_local (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r)
    (slot : D ⊕ Fin pad) :
    let (dest, ret) := localRoute ports port slot
    (L.refresh ports hn nl slots).route (restoredDart slots (x, port) g (.inr slot)) =
      restoredDart slots (x, dest) g ret := by
  have eq := L.refresh_route ports hn nl slots ((x, port), .inr slot) g
  cases slot with
  | inl i =>
    change _ = restoredDart slots (x, (ports.rot (port, i)).fst) (g + 0)
      (.inr (.inl (ports.rot (port, i)).snd)) at eq
    rw [add_zero] at eq
    exact eq
  | inr i =>
    change _ = restoredDart slots (x, finRotate (2 ^ p) port) (g + 0) (.inr (.inr i)) at eq
    rw [add_zero] at eq
    exact eq

/-- Destination of a local arc in the fixed template's packed port-slot order. -/
def localDestination (port : Fin (2 ^ p)) (slot : Fin restored) : ℕ :=
  match slots.symm slot with
  | .inl _ => 0
  | .inr a =>
    let (dest, ret) := localRoute ports port a
    dest.val * restored + (slots ret).val

/-- Every local route word stays in the same block. -/
theorem localDestination_lt (port : Fin (2 ^ p)) (slot : Fin restored) :
    localDestination ports slots port slot < 2 ^ p * restored := by
  unfold localDestination
  split
  · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_of_lt slot.isLt)
  · rename_i s _
    let pair := localRoute ports port s
    change pair.fst.val * restored + (slots pair.snd).val < _
    simpa only [Nat.mul_comm restored] using
      Nat.mul_add_lt_mul_of_lt_of_lt pair.fst.isLt (slots pair.snd).isLt

/-- The packed local route word is relative to the preceding vertex and the fixed template. -/
theorem localRoute_word (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r)
    (slot : D ⊕ Fin pad) :
    (arcNumber _ _ _ ((L.refresh ports hn nl slots).route
      (restoredDart slots (x, port) g (.inr slot)))).val =
      (x.val * (2 ^ p * restored) + localDestination ports slots port (slots (.inr slot))) *
        2 ^ r + (equivFin r g).val := by
  rw [restoredRoute_local, restoredDart_word, localDestination, Equiv.symm_apply_apply]
  change (((localRoute ports port slot).fst.val + 2 ^ p * x.val) * restored +
      (slots (localRoute ports port slot).snd).val) * 2 ^ r + (equivFin r g).val = _
  ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
