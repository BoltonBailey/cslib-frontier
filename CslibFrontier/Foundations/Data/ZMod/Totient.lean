/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient

/-!
# Residues coprime to the modulus

The residues `s : ZMod r` whose value is coprime to `r` number `φ(r)`
(`Cslib.ForMathlib.ZMod.card_filter_coprime_val`). Shor's algorithm uses this count for the
probability that its phase estimate `s / r` is in lowest terms.

## Main results

* `Cslib.ForMathlib.ZMod.card_filter_coprime_val`: `#{s : ZMod r | s.val.Coprime r} = φ(r)`.
-/

public section

namespace Cslib.ForMathlib.ZMod

open Finset

/-- The residues modulo `r` coprime to `r` number `φ(r)`. -/
theorem card_filter_coprime_val (r : ℕ) [NeZero r] :
    #{s : ZMod r | Nat.Coprime s.val r} = Nat.totient r := by
  rw [Nat.totient_eq_card_coprime]
  refine card_bij (fun s _ => s.val) (fun s hs => ?_) (fun s _ s' _ h => ZMod.val_injective r h)
    (fun a ha => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hs
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt s, hs.symm⟩
  · simp only [mem_filter, mem_range] at ha
    refine ⟨(a : ZMod r), ?_, ZMod.val_natCast_of_lt ha.1⟩
    simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt ha.1]
    exact ha.2.symm

end Cslib.ForMathlib.ZMod
