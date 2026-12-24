/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time interval operations of wire supports

The conservative support intervals of `WireExpr` (`intervalUnion`, `shiftInterval`) are
polynomial-time on binary endpoints. A union keeps the larger bit size of each endpoint, and a
shift by `c` adds at most one bit to the larger of the bit sizes of `c` and the endpoint.

The stack machines that compute supports and input images of `WireExpr` and `SubstExpr` combine
the intervals of the two branches of a `cond` node in one step, `shiftUnionTop`, which is
polynomial-time and adds at most one bit to the endpoints on the value stack.

## Main definitions

* `Cslib.Circuits.Boolean.shiftUnionTop`: the combining step on a stack of intervals.

## Main results

* `Cslib.Circuits.Boolean.intervalUnion_polyTime`, `Cslib.Circuits.Boolean.shiftInterval_polyTime`:
  the interval operations on binary endpoints.
* `Cslib.Circuits.Boolean.size_intervalUnion_le`, `Cslib.Circuits.Boolean.size_shiftInterval_le`:
  bit-size bounds for their endpoints.
* `Cslib.Circuits.Boolean.shiftUnionTop_polyTime`,
  `Cslib.Circuits.Boolean.stackBounds_shiftUnionTop`: the combining step is polynomial-time and
  keeps a stack machine's bounds.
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

/-- The combining step of the interval stack machines: the top two intervals, `r₂` on top of
`r₁`, become `intervalUnion r₁ (shiftInterval c r₂)`. A stack with fewer than two intervals is
unchanged. -/
@[expose] def shiftUnionTop (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | r₂ :: r₁ :: vs => intervalUnion r₁ (shiftInterval c r₂) :: vs
  | vs => vs

attribute [local fun_prop] intervalUnion_polyTime shiftInterval_polyTime

/-- `shiftUnionTop` is polynomial-time on a binary shift and a list of intervals with binary
endpoints. -/
theorem shiftUnionTop_polyTime {c : γ → ℕ} {vs : γ → List (ℕ × ℕ)}
    (hc : ComputableInPolyTime c encIn encNat)
    (hvs : ComputableInPolyTime vs encIn (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => shiftUnionTop (c x) (vs x)) encIn
      (encList (encProd encNat encNat)) :=
  (optionElimWithInput (encB := encProd encNat encNat) (value := fun x => (vs x).tail.head?)
    (fallback := vs)
    (body := fun x r => intervalUnion r (shiftInterval (c x) ((vs x).headD (0, 0))) ::
      (vs x).tail.tail)
    (by polytime) hvs (by polytime)).of_enc_eq fun x => by
    rcases vs x with _ | ⟨_, _ | _⟩ <;> rfl

/-- A step that pops one command and combines the top two intervals keeps a stack machine's
bounds once the endpoint bound `B'` exceeds the bit sizes of the shift and of the intervals. -/
theorem stackBounds_shiftUnionTop {Cmd : Type*} {C C' V B B' c : ℕ} {cmd' : Cmd → Prop}
    {rest : List Cmd} {vs : List (ℕ × ℕ)} (hC : rest.length + 1 ≤ C) (hroom : C ≤ C')
    (hV : vs.length ≤ V) (hrest : ∀ d ∈ rest, cmd' d)
    (hvs : ∀ r ∈ vs, r.1.size ≤ B ∧ r.2.size ≤ B) (hc : c.size < B') (hB : B < B') :
    StackBounds C' (V + 1) cmd' (fun r => r.1.size ≤ B' ∧ r.2.size ≤ B')
      (rest, shiftUnionTop c vs) :=
  StackBounds.binVal (fun r₁ r₂ => intervalUnion r₁ (shiftInterval c r₂))
    (fun l => (rest, shiftUnionTop c l)) hC hroom hV hrest hvs
    (fun r hr => ⟨(hvs r hr).1.trans hB.le, (hvs r hr).2.trans hB.le⟩) (fun r₁ r₂ h₁ h₂ => by
      have := size_intervalUnion_le r₁ (shiftInterval c r₂)
      have := size_shiftInterval_le c r₂
      omega)

end Cslib.Circuits.Boolean
