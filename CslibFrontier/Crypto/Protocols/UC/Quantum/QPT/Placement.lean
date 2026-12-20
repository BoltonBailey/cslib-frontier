/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed

/-!
# Placing a quantum register among fresh wires

A caller's input may be entangled with a reference register. Moving its wires to
a larger device should preserve the entire joint state, including that correlation.

* `padState_comp` places a register once along the composite of two placements.
* `padState_val` identifies prefix placement with appending zero wires.
* `zeroExtend_padState` enlarges the device after placement.
* `padState_zeroExtend` lets a caller place its input before a link introduces
  a second register. Only the positions of the caller's own wires matter.

These laws let a linked quantum environment use the same initial advice when the
word program changes the wire layout.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

private noncomputable def placedBits (pos : WirePos V) (m : ℕ) (x : Fin (Wires.card V) → Bool)
    (i : Fin m) : Bool :=
  Function.extend pos (x ∘ Wires.equiv) (fun _ => false) i.val

private theorem padState_density (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (padState pos m hm s).density =
      densityConj (embedMatrix (Prod.map (placedBits pos m) (id : Ref → Ref))) s.density := by
  let _ := padWires pos m
  refine relabelState_density_of_embed (padEquiv pos m hm)
    (zeroIndex (Wires.card (PadWire pos m))) (placedBits pos m) s _ rfl ?_
  intro x v
  rcases v with v | ⟨j, hj⟩
  · change Function.extend pos (x ∘ Wires.equiv) (fun _ => false) (pos v) =
      Fin.append x (fun _ => false) (Fin.castAdd _ (Wires.equiv v))
    rw [pos.injective.extend_apply, Fin.append_left]
    rfl
  · change Function.extend pos (x ∘ Wires.equiv) (fun _ => false) j.val =
      Fin.append x (fun _ => false) (Fin.natAdd _ (Wires.equiv (⟨j, hj⟩ : PadWire pos m)))
    rw [Function.extend_apply' _ _ _ hj, Fin.append_right]

variable {T : Type} [Wires T]

private theorem placedBits_comp (e : V ↪ T) (x : Fin (Wires.card V) → Bool) :
    placedBits (e.trans (Wires.equiv.toEmbedding.trans Fin.valEmbedding)) (Wires.card T) x ∘
      Wires.equiv (W := T) =
      Function.extend e (x ∘ Wires.equiv) (fun _ => false) := by
  funext j
  let f := Wires.equiv (W := T) |>.toEmbedding.trans Fin.valEmbedding
  exact (congrFun (e.injective.extend_comp f.injective
    (x ∘ Wires.equiv) (fun _ => false)) (f j)).trans
      (f.injective.extend_apply _ _ j)

/-- Placing the caller in a register and then placing that register on the device
has the same effect as placing the caller along the composite embedding. -/
theorem padState_comp (e : V ↪ T) (q : WirePos T) (m : ℕ) (hm : ∀ i, q i < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    padState q m hm (padState (e.trans (Wires.equiv.toEmbedding.trans Fin.valEmbedding))
      (Wires.card T) (fun v => (Wires.equiv (e v)).isLt) s) =
      padState (e.trans q) m (fun v => hm (e v)) s := by
  let f := e.trans (Wires.equiv.toEmbedding.trans Fin.valEmbedding)
  have heq : Prod.map (placedBits q m) (id : Ref → Ref) ∘
      Prod.map (placedBits f (Wires.card T)) id = Prod.map (placedBits (e.trans q) m) id := by
    funext ⟨x, r⟩
    refine Prod.ext (funext fun j => ?_) rfl
    change Function.extend q (placedBits f _ x ∘ Wires.equiv) (fun _ => false) j.val = _
    unfold f
    rw [placedBits_comp]
    exact (congrFun (e.injective.extend_comp q.injective
      (x ∘ Wires.equiv) (fun _ => false)) j.val).symm
  apply DeviceState.ext
  · have hf : ∀ v, f v < Wires.card T := fun v => (Wires.equiv (e v)).isLt
    refine (padState_density q m hm (padState f _ hf s)).trans ?_
    rw [padState_density, ← densityConj_mul, embedMatrix_mul, heq]
    exact (padState_density _ _ _ _).symm
  · rfl

/-- Placing the wires in their original order on a larger device is zero extension. -/
theorem padState_val (V : Type) [Wires V] (b : ℕ) (s : DeviceState (Wires.card V) Ref Unit) :
    padState (V := V) (Wires.equiv.toEmbedding.trans Fin.valEmbedding) (Wires.card V + b)
      (fun j => (Wires.equiv j).isLt.trans_le (Nat.le_add_right _ _)) s = zeroExtend s b := by
  let f := (Wires.equiv (W := V)).toEmbedding.trans Fin.valEmbedding
  have hbits : placedBits f (Wires.card V + b) = zeroIndex (a := Wires.card V) b := by
    funext x i
    induction i using Fin.addCases with
    | left j =>
      obtain ⟨v, rfl⟩ := (Wires.equiv (W := V)).surjective j
      rw [zeroIndex, Fin.append_left]
      exact f.injective.extend_apply _ _ v
    | right j =>
      have h : ¬∃ v, f v = Wires.card V + j.val := fun ⟨v, hv⟩ =>
        (Wires.equiv v).isLt.not_ge (show Wires.card V ≤ f v from hv.symm ▸ Nat.le_add_right _ _)
      rw [zeroIndex, Fin.append_right, placedBits, Fin.val_natAdd, Function.extend_apply' _ _ _ h]
  apply DeviceState.ext
  · refine (padState_density f _ _ s).trans ?_
    rw [hbits]
    rfl
  · rfl

/-- Increasing the device width appends zero wires without moving the existing state. -/
theorem zeroExtend_padState (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) (b : ℕ) :
    zeroExtend (padState pos m hm s) b =
      padState pos (m + b) (fun v => (hm v).trans_le (Nat.le_add_right _ _)) s := by
  rw [← padState_val (Fin m)]
  exact padState_comp (posFin pos m hm) Fin.valEmbedding (m + b)
    (fun j => j.isLt.trans_le (Nat.le_add_right _ _)) s

variable {O : Type} [Wires O]

/-- If the caller acquires a fresh register before placement, only the original
caller's positions affect the joint state on the device. -/
theorem padState_zeroExtend (pos : WirePos (V ⊕ O)) (m : ℕ) (hm : ∀ v, pos v < m)
    (s : DeviceState (Wires.card V) Ref Unit) :
    padState pos m hm (zeroExtend s (Wires.card O)) =
      padState (Function.Embedding.inl.trans pos) m (fun v => hm (.inl v)) s := by
  rw [← padState_val V]
  exact padState_comp Function.Embedding.inl pos m hm s

end Cslib.Crypto.Protocols.UC.Quantum
