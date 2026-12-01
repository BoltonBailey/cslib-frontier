/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Crypto.Protocols.OT.TetrahedralChosen
import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.DealClient
import CslibFrontier.Probability.PMF.Uniform

/-! # Exact regression examples for tetrahedral oblivious transfer -/

open Cslib.Crypto.Protocols.OT.Tetrahedral
open Cslib.Probability.PMF (uniformOfFintype)

-- Figure 4: shuffle 1230, message Y, Alice 01, Bob receives the second bit 1.
example : shuffle 9 = ![1, 2, 3, 0] ∧ message 9 = 1 ∧
    senderOutput 9 = (false, true) ∧ receiverOutput 9 = (true, true) := by decide

-- Receiving the first bit does not determine the other bit: Figure 6, X/0.
example : bobView 10 = bobView 14 ∧ senderOutput 10 ≠ senderOutput 14 := by
  exact ⟨rfl, by decide⟩

-- Chosen input 10, choice 1, and the actual Figure 4 shuffle: Bob recovers 0.
example : choiceOffset 9 true = false ∧
    chosenMasks (senderOutput 9) (true, false) false = (true, true) ∧
    chosenOutput 9 (true, false) true = false := by decide

-- An ordinary importer can inspect both complete views on the same chosen-input run.
example :
    let alice := chosenAliceView 9 (true, false) true
    let bob := chosenBobView 9 (true, false) true
    alice.forward = aliceView 9 ∧ bob.forward = bobView 9 ∧
      alice.offset = false ∧ bob.offset = false ∧
      alice.masks = (true, true) ∧ bob.masks = (true, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The finite table enumerates the same ordered deal as the library's PMF API.
example :
    (uniformOfFintype (Fin 24)).map (fun k => ((shuffle k 0, shuffle k 1), shuffle k 2)) =
      Cslib.Crypto.Protocols.OT.deal211 := by
  let perm (k : Fin 24) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (shuffle k) (Finite.injective_iff_bijective.mp (shuffle_injective k))
  have hinj : Function.Injective perm :=
    fun a b h => shuffle_index_injective (congrArg (fun e : Equiv.Perm (Fin 4) => ⇑e) h)
  have hsurj : Function.Surjective perm := by
    intro e
    obtain ⟨k, hk⟩ := shuffle_complete e e.injective
    exact ⟨k, Equiv.ext (congrFun hk)⟩
  let e := Equiv.ofBijective perm ⟨hinj, hsurj⟩
  rw [Cslib.Crypto.Protocols.OT.deal211,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl
