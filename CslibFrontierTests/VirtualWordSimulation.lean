/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines

/-!
# Arbitrary-state virtual-input simulation and native framing-machine tests

Consolidated clients for `VirtualWord.Simulation` (including `Simulation.encState` encoding
preservation) and `VirtualWord.Native` on the framing transducer and left-boundary machine.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.VirtualWordSimulation

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapeTM.Universal VirtualWord

/-! ### Encoding preservation and arbitrary-state copier simulation -/

-- `Simulation.encState` reproduces the exact former pair encoding (`rfl`).
example {σ : Type} (enc : σ ↪ List Bool) (rt : Runtime.State) (s : σ) :
    Simulation.encState enc ⟨rt, s⟩ = encProd Runtime.encState enc (rt, s) :=
  rfl

private def copier : QueryMachine (ℕ × Bool) where
  init := (0, false)
  query := Prod.fst
  next p := (p.1.1 + 1, p.2.isNone)
  emit p := p.2.toList
  halted := Prod.snd
  finish s := encNat s.1

private theorem copier_run (w : List Bool) {k : ℕ} (hk : k ≤ w.length + 1) :
    copier.run w k = (k, decide (w.length < k)) := by
  induction k with
  | zero => simp [QueryMachine.run_zero, copier]
  | succ k ih =>
    rw [QueryMachine.run_succ, ih (by omega)]
    have hle : k ≤ w.length := by omega
    have hnot : ¬w.length < k := by omega
    simp only [QueryMachine.step, copier, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
      QueryMachine.read]
    rcases lt_or_eq_of_le hle with hlt | rfl
    · simp [List.getElem?_eq_getElem hlt, show ¬w.length < k + 1 by omega]
    · simp

example : ∃ time c, ComputableInTimeAndSpace
    (fun p : Simulation.Input =>
      copier.output (word p.val.original p.val.data.cut p.val.data.suffix)
        ((word p.val.original p.val.data.cut p.val.data.suffix).length + 1))
    Simulation.encInput encBits time
    (fun p => c * (2 *
      (Nat.log2 (word p.val.original p.val.data.cut p.val.data.suffix).length + 2) + 2 +
      (encData p.val.data).length + Nat.log2 (Simulation.encInput p).length + 1)) := by
  have hp := fst (encProd encNat encBool) (encSilentOption encBool)
  have hb := snd (encProd encNat encBool) (encSilentOption encBool)
  have hf : ComputableInSpaceWithOutput copier.finish (encProd encNat encBool) encBits
      (fun s => (encProd encNat encBool s).length) :=
    (fst encNat encBool).of_enc_eq (fun _ => rfl)
  refine Simulation.computableInSpace copier (encProd encNat encBool) (fst _ _)
    (budget_prod (budget_natSucc hp.fst') (budget_finite (encC := encBool) Option.isNone hb))
    (budget_finite (encC := encBits) Option.toList hb) (snd _ _) hf encBits
    _ (fun p => (word p.val.original p.val.data.cut p.val.data.suffix).length + 1)
    (fun p => 2 * (Nat.log2 (word p.val.original p.val.data.cut p.val.data.suffix).length + 2) + 2)
    ?_ ?_ (fun _ => rfl) ?_
  · intro p; rw [copier_run _ le_rfl]; simp [copier]
  · intro p k hk; rw [copier_run _ (by omega)]
    simp [copier, show ¬(word p.val.original p.val.data.cut p.val.data.suffix).length < k by omega]
  · intro p k hk
    rw [copier_run _ hk, length_encProd]
    have hb := length_encNat_le_log2_add_two hk
    simp only [encBool_apply, List.length_singleton]
    omega

example :
    (Simulation.machine copier).output
      (Runtime.encInput ⟨⟨2, [true, false], 9⟩, [true, false, false, true, true]⟩)
      (2 * (encData ⟨2, [true, false], 9⟩).length + 2 + 5) =
        [true, false, true, false] ++ encNat 5 ∧
    Simulation.symbol copier
      ⟨Runtime.loaded ⟨⟨1, [], 0⟩, [false, true]⟩, (1, false)⟩ (some true) = none ∧
    Simulation.symbol copier
      ⟨Runtime.loaded ⟨⟨0, [false], 0⟩, []⟩, (0, false)⟩ none = some false ∧
    (Simulation.machine copier).output (Runtime.encInput ⟨⟨0, [], 0⟩, [true]⟩)
      (2 * (encData ⟨0, [], 0⟩).length + 3) = encNat 1 ∧
    ((Simulation.machine copier).step
      (Runtime.encInput ⟨⟨2, [true], 0⟩, [false, false, false]⟩))^[2]
      ⟨Runtime.loaded ⟨⟨2, [true], 0⟩, [false, false, false]⟩, (2, false)⟩ =
        ⟨Runtime.loaded ⟨⟨2, [true], 0⟩, [false, false, false]⟩, (4, true)⟩ ∧
    (Simulation.machine copier).step (Runtime.encInput ⟨⟨0, [], 0⟩, []⟩)
      ⟨Runtime.loaded ⟨⟨0, [], 0⟩, []⟩, (1000, true)⟩ =
        ⟨Runtime.loaded ⟨⟨0, [], 0⟩, []⟩, (1000, true)⟩ := by
  decide

/-! ### Native framing machine on virtual input -/

private noncomputable def control : (Unit × Option Bool × Bool) ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

private def leftBoundary : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨.pos, [], some 0, none⟩)]⟩

example :
    (∃ time c a C, ComputableInTimeAndSpace
      (fun p : Simulation.Input => delimit (word p.val.original p.val.data.cut p.val.data.suffix))
      Simulation.encInput encBits time
      (fun p => c * (C * (a *
        (Nat.log2 (word p.val.original p.val.data.cut p.val.data.suffix).length + 1) +
        Nat.log2 (word p.val.original p.val.data.cut p.val.data.suffix).length + 1) +
        (encData p.val.data).length + Nat.log2 (Simulation.encInput p).length + 1))) ∧
    (∃ t, (Native.machine (desc control eBit Encodings.frameT.toTM)).output
      [false, true] t = [true, false, true, true, false]) ∧
    (∃ t, (Native.machine (desc control eBit Encodings.frameT.toTM)).output [] t = [false]) ∧
    Native.input ⟨some 0, 0, []⟩ (some true) = none ∧
    Universal.moveInput 0 none .pos = 1 ∧
    Universal.moveInput 3 none .pos = 3 ∧
    Native.input ⟨some 0, 3, []⟩ (some false) = some 0 ∧
    Universal.moveInput 3 (some 0) .pos = 4 ∧
    (Native.machine leftBoundary).step [true] ⟨some 0, 0, []⟩ = ⟨none, 1, []⟩ ∧
    (Native.machine leftBoundary).emit (⟨some 0, 0, []⟩, some true) = [false] ∧
    (Native.machine leftBoundary).step [] ⟨none, 1, []⟩ = ⟨none, 1, []⟩ := by
  have hrun (w : List Bool) : ∃ t,
      (Native.machine (desc control eBit Encodings.frameT.toTM)).output w t = delimit w := by
    obtain ⟨t, _, ho⟩ := (Encodings.frameT.computesInTimeAndSpace_toTM w).1
    exact ⟨t, by rw [Native.output_native, ho]; exact Encodings.frameT_run w⟩
  exact ⟨Native.of_logSpace (Encodings.frameT.computableInLogSpace
      (fun w => (Encodings.frameT_run w).symm)),
    hrun [false, true], hrun [], rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

end CslibFrontierTests.VirtualWordSimulation
