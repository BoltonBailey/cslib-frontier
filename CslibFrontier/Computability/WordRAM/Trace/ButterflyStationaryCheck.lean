/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationary
public import CslibFrontier.Computability.WordRAM.RepeatedWordCheck
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Checking stationary fields across a physical comparator

The stationary schedule carries the tick unchanged and permutes the memory
word. A comparator can therefore check the two fields independently.

## Main results

* `stationary_exec` verifies the unchanged prefix using the physical addresses
  of consecutive layers. It also characterizes the full update by this verdict
  and the remaining suffix equation, for any partner word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare

open Layers

/-- At each comparator position the chosen partner can affect only the suffix.
This splits the complete row equation at the stationary boundary. -/
private theorem update_iff {h low side width n : ℕ} (sched : Schedule h low width n) (l : Lane h)
    (t : Fin n) (o : Offset low) (own other emit : BitString (side + width)) :
    let p := Stationary.schedule side sched
    emit = p.update t l o own other ↔
      (emit ∘ Fin.castAdd width = own ∘ Fin.castAdd width) ∧
        (emit ∘ Fin.natAdd side = p.update t l o own other ∘ Fin.natAdd side) := by
  intro p
  have front : p.update t l o own other ∘ Fin.castAdd width = own ∘ Fin.castAdd width :=
    funext fun _ => Fin.append_left ..
  exact ⟨fun h => ⟨h ▸ front, congrArg (· ∘ Fin.natAdd side) h⟩, fun ⟨left, right⟩ =>
    funext <| Fin.addCases (congrFun (left.trans front.symm)) (congrFun right)⟩

/-- Check the stationary prefix of two consecutive layers on the selected outgoing ports.
The remaining condition for the entire update is exactly the proposed suffix equation.
Only cells actually read need to be addressable. -/
theorem stationary_exec {h low side width m : ℕ}
    (sched : Schedule h low width ((h + low) * (h + low))) (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool)
    (base : Bool → ℕ) :
    let p := Stationary.schedule side sched
    let own := wordBase p v.1 base layer.castSucc o
    let dst := wordBase p v.1 base layer.succ o
    let bits := Butterfly.selected (Neighbors.mask p) v.1 out
    let src := fun b => bits (.inl (layer.castSucc, o, b))
    let emit := fun b => bits (.inl (layer.succ, o, b))
    (∀ i < side, Fits m (dst + i)) → (∀ i < side, Fits m (own + i)) →
    (∀ b s, mem (base b + SlotDirection.ordinal s) = (out b s).toNat) →
    ∃ y, ExecWithin m RepeatedWordCheck.code
        (RepeatedWordCheck.initial side side dst own mem) y (11 * side + 2) ∧
      y.mem = mem ∧ y.regs RepeatedWordCheck.verdict ≤ 1 ∧
      (y.regs RepeatedWordCheck.verdict = 1 ↔ emit ∘ Fin.castAdd width = src ∘ Fin.castAdd width) ∧
      ∀ other, emit = p.update layer v.2 o src other ↔
        y.regs RepeatedWordCheck.verdict = 1 ∧
          emit ∘ Fin.natAdd side = p.update layer v.2 o src other ∘ Fin.natAdd side := by
  intro p own dst bits src emit hd hs ho
  have span : Fits m side := by
    rcases Nat.eq_zero_or_pos side with h | h
    · exact h.symm ▸ fits_zero m
    have pos : 0 < layer.succ.val * 2 ^ low + o.val :=
      (Nat.mul_pos (Nat.succ_pos layer.val) (Nat.two_pow_pos low)).trans_le (Nat.le_add_right ..)
    exact (hd 0 h).of_le ((Nat.le_add_right side width).trans
      ((Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_left ..)))
  obtain ⟨y, he, hm, hb, hv⟩ := RepeatedWordCheck.exec (last := own) mem
    (fun h => h) span hd (fun i hi => by rw [Nat.mod_eq_of_lt hi]; exact hs i hi)
  have verdict : y.regs RepeatedWordCheck.verdict = 1 ↔
      emit ∘ Fin.castAdd width = src ∘ Fin.castAdd width := by
    rw [hv, funext_iff, Fin.forall_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    let j : Fin side := ⟨i, hi⟩
    have read (l : Fin ((h + low) * (h + low) + 1)) :=
      wordBase_read p v.1 base l o mem out ho (Fin.castAdd width j)
    rw [Nat.mod_eq_of_lt hi]
    have hd := read layer.succ
    have hs := read layer.castSucc
    simp only [Fin.val_castAdd, j] at hd hs
    rw [hd, hs]
    exact Bool.toNat_inj
  refine ⟨y, he, hm, hb, verdict, fun other => ?_⟩
  rw [verdict]
  exact update_iff sched v.2 layer o src other emit

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare
