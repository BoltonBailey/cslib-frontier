/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

/-! Seed preparation for a verifier returning a binary natural. -/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

example : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ComputesWithErrorInPowerExpTime (fun _ : Bool => (7 : ℕ))
      encBool encNat 0 (fun _ => 0) q := by
  have hV : ComputableInPolyTime (fun _ : Bool × List Bool => (7 : ℕ))
      (encPair encBool encBits) encNat := ComputableInPolyTime.const 7
  obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hV
  have hvPower : ComputableInPowerExpTime (fun _ : Bool × List Bool => (7 : ℕ))
      (encPair encBool encBits) encNat (fun _ => 0) 0 :=
    ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩
  obtain ⟨q, _, hq, hq', hsolver⟩ := ComputesWithErrorInPowerExpTime.of_seededVerifier
    (f := fun _ : Bool => (7 : ℕ)) (ε := 0) (ComputableInPolyTime.const 0)
    zero_lt_one hvPower 0 0 (fun _ _ _ => by simp [acceptCount])
  exact ⟨q, hq, hq', hsolver⟩
