/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time interval operations of wire supports

The conservative support intervals of `WireExpr` (`intervalUnion`, `shiftInterval`) are
polynomial-time on binary endpoints. A union keeps the larger bit size of each endpoint, and a
shift by `c` adds at most one bit to the larger of the bit sizes of `c` and the endpoint.

## Main results

* `Cslib.Circuits.Boolean.intervalUnion_polyTime`, `Cslib.Circuits.Boolean.shiftInterval_polyTime`:
  the interval operations on binary endpoints.
* `Cslib.Circuits.Boolean.size_intervalUnion_le`, `Cslib.Circuits.Boolean.size_shiftInterval_le`:
  bit-size bounds for their endpoints.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_le' binary_min' binary_max'

/-- `intervalUnion` is polynomial-time on binary endpoints. -/
theorem intervalUnion_polyTime {a b : γ → ℕ × ℕ}
    (ha : ComputableInPolyTime a encIn (encProd encNat encNat))
    (hb : ComputableInPolyTime b encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => intervalUnion (a x) (b x)) encIn (encProd encNat encNat) := by
  have := ha.fst'
  have := ha.snd'
  have := hb.fst'
  have := hb.snd'
  polytime [intervalUnion]

/-- `shiftInterval` is polynomial-time on a binary shift and binary endpoints. -/
theorem shiftInterval_polyTime {c : γ → ℕ} {r : γ → ℕ × ℕ}
    (hc : ComputableInPolyTime c encIn encNat)
    (hr : ComputableInPolyTime r encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => shiftInterval (c x) (r x)) encIn (encProd encNat encNat) := by
  have := hr.fst'
  have := hr.snd'
  polytime [shiftInterval]

/-- Each endpoint of `intervalUnion a b` has bit size at most the larger of the bit sizes of the
corresponding endpoints of `a` and `b`. -/
theorem size_intervalUnion_le (a b : ℕ × ℕ) :
    (intervalUnion a b).1.size ≤ max a.1.size b.1.size ∧
    (intervalUnion a b).2.size ≤ max a.2.size b.2.size := by
  unfold intervalUnion
  split_ifs
  · exact ⟨le_max_right _ _, le_max_right _ _⟩
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨(Nat.size_le_size (min_le_left _ _)).trans (le_max_left _ _),
      (Monotone.map_max (f := Nat.size) fun _ _ => Nat.size_le_size).le⟩

/-- Shifting by `c` adds at most one bit to the larger of the bit sizes of `c` and an endpoint. -/
theorem size_shiftInterval_le (c : ℕ) (r : ℕ × ℕ) :
    (shiftInterval c r).1.size ≤ max c.size r.1.size + 1 ∧
    (shiftInterval c r).2.size ≤ max c.size r.2.size + 1 := by
  unfold shiftInterval
  split
  · simp
  · exact ⟨Nat.size_add_le_max _ _, Nat.size_add_le_max _ _⟩

end Cslib.Circuits.Boolean
