/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting

/-! Checked clients for routes and wires on the wrapped de Bruijn graph. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnRouting

open Cslib.PCP

/-- One-bit words and two layers. Routes that follow the zero edge keep the word and move to the
next layer. -/
abbrev V : Type := WrappedDeBruijnVertex 0 1

/-- The switch setting that always takes the zero edge. -/
def zeroDir : V → ZMod 2 := fun _ => 0

/-- The two sources, one for each word, in layer zero. -/
def src : Bool → V := fun b => { word := ![if b then 1 else 0], layer := 0 }

-- A route leaves its layer one step at a time and wraps around after two steps.
example : wrappedDeBruijnRoute zeroDir (src true) 2 = { word := ![1], layer := 0 } := by decide

-- Routes that start in different layers can meet at different steps, so the layer hypothesis of
-- `eq_of_wrappedDeBruijnRoute_eq` cannot be dropped.
example : ∃ v u : V, v.layer ≠ u.layer ∧
    wrappedDeBruijnRoute zeroDir v 1 = wrappedDeBruijnRoute zeroDir u 0 :=
  ⟨src false, { word := ![0], layer := 1 }, by decide, by decide⟩

-- The zero routes from the two sources are injective at every step up to one, so wires on their
-- first step let the two sources take different colors.
example : ∃ color : V → Bool, color (src false) = false ∧ color (src true) = true ∧
    ∀ v, (wrappedDeBruijnWireInstance Bool 0 1 fun v => if v.layer = 0 then some 0 else none).Valid
      color v := by
  obtain ⟨color, hsrc, hvalid⟩ := exists_color_wrappedDeBruijnWireInstance
    (A := Bool) (wire := fun v => if v.layer = 0 then some 0 else none) (dir := zeroDir)
    (src := src) (t := 1) le_rfl (fun _ _ => rfl) (by decide)
    (fun _ s hs => by
      cases Nat.lt_one_iff.mp hs
      rfl) (by decide) id
  exact ⟨color, hsrc false, hsrc true, hvalid⟩

-- Two wires that enter one vertex force equal colors, so source colors are not free without the
-- injectivity hypothesis of `exists_color_wrappedDeBruijnWireInstance`.
example (color : V → Bool)
    (hvalid : ∀ v, (wrappedDeBruijnWireInstance Bool 0 1
      fun v => if v.layer = 0 then some (if v.word 0 = 0 then 0 else 1) else none).Valid color v) :
    color (src false) = color (src true) := by
  have h0 := color_wrappedDeBruijnSuccessor_eq (hvalid (src false)) (d := 0) rfl
  have h1 := color_wrappedDeBruijnSuccessor_eq (hvalid (src true)) (d := 1) (by decide)
  have hmeet : wrappedDeBruijnSuccessor 0 (src false) = wrappedDeBruijnSuccessor 1 (src true) := by
    decide
  rw [← h0, ← h1, hmeet]

/-- One-bit words and two layers. The zero successor of `⟨![0], 0⟩` is `⟨![0], 1⟩` and the one
successor is `⟨![1], 1⟩`. Coloring those three vertices `true`, `true` and `false` makes OR true
and keeps the color along the zero wire. The same colors reject AND, and they reject a wire
along the one edge. An absent gate (`none`) still accepts the zero wire. An absent wire accepts
the asymmetric gate `a && !b`, which reads the zero successor first, and rejects the swapped
gate `b && !a`. -/
example :
    let v : WrappedDeBruijnVertex 0 1 := { word := ![0], layer := 0 }
    let color : WrappedDeBruijnVertex 0 1 → Bool :=
      fun u => decide (u = { word := ![0], layer := 0 } ∨ u = { word := ![0], layer := 1 })
    let orGate : WrappedDeBruijnVertex 0 1 → Option (Bool → Bool → Bool) :=
      fun u => if u = v then some (fun a b => a || b) else none
    let andGate : WrappedDeBruijnVertex 0 1 → Option (Bool → Bool → Bool) :=
      fun u => if u = v then some (fun a b => a && b) else none
    let wire0 : WrappedDeBruijnVertex 0 1 → Option (ZMod 2) :=
      fun u => if u = v then some 0 else none
    let wire1 : WrappedDeBruijnVertex 0 1 → Option (ZMod 2) :=
      fun u => if u = v then some 1 else none
    let noGate : WrappedDeBruijnVertex 0 1 → Option (Bool → Bool → Bool) := fun _ => none
    let noWire : WrappedDeBruijnVertex 0 1 → Option (ZMod 2) := fun _ => none
    let asym : WrappedDeBruijnVertex 0 1 → Option (Bool → Bool → Bool) :=
      fun u => if u = v then some (fun a b => a && !b) else none
    let asymSwap : WrappedDeBruijnVertex 0 1 → Option (Bool → Bool → Bool) :=
      fun u => if u = v then some (fun a b => b && !a) else none
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnWireGateClauses [v] wire0 orGate)).eval color =
        true ∧
      ¬ (wrappedDeBruijnCNFOfClauses
        (wrappedDeBruijnWireGateClauses [v] wire0 andGate)).eval color = true ∧
      ¬ (wrappedDeBruijnCNFOfClauses
        (wrappedDeBruijnWireGateClauses [v] wire1 orGate)).eval color = true ∧
      (wrappedDeBruijnWireGateInstance 0 1 wire0 noGate).Valid color v ∧
      (wrappedDeBruijnWireGateInstance 0 1 noWire asym).Valid color v ∧
      ¬ (wrappedDeBruijnWireGateInstance 0 1 noWire asymSwap).Valid color v := by
  intro v color orGate andGate wire0 wire1 noGate noWire asym asymSwap
  simp only [eval_wrappedDeBruijnWireGateClauses_iff]
  have hsucc0 : wrappedDeBruijnSuccessor 0 v = { word := ![0], layer := 1 } := by decide
  have hsucc1 : wrappedDeBruijnSuccessor 1 v = { word := ![1], layer := 1 } := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [wire0, v, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      rw [hsucc0]
      decide
    · intro f hf
      simp only [orGate, v, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      rw [hsucc0, hsucc1]
      decide
  · intro h
    have hv := h v (List.mem_singleton_self _)
    unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance at hv
    have hf := hv.2 (fun a b => a && b) (by simp only [andGate, v, ↓reduceIte])
    rw [hsucc0, hsucc1] at hf
    exact absurd hf (by decide)
  · intro h
    have hv := h v (List.mem_singleton_self _)
    unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance at hv
    have hwire := (valid_wrappedDeBruijnWireInstance_iff.mp hv.1) 1
      (by simp only [wire1, v, ↓reduceIte])
    rw [hsucc1] at hwire
    exact absurd hwire (by decide)
  · unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [wire0, v, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      rw [hsucc0]
      decide
    · intro _ hf
      nomatch hf
  · unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance
    refine ⟨?_, ?_⟩
    · intro _ hd
      nomatch hd
    · intro f hf
      simp only [asym, v, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      rw [hsucc0, hsucc1]
      decide
  · intro h
    unfold WrappedDeBruijnColoringInstance.Valid wrappedDeBruijnWireGateInstance at h
    have hf := h.2 (fun a b => b && !a) (by simp only [asymSwap, v, ↓reduceIte])
    rw [hsucc0, hsucc1] at hf
    exact absurd hf (by decide)

/-- With the zero wires on the two layer-zero routes and no gates, the route-constant assignment
that paints each route with its source bit is a valid coloring of the combined instance. -/
example : ∃ color : V → Bool, color (src false) = false ∧ color (src true) = true ∧
    ∀ v, (wrappedDeBruijnWireGateInstance 0 1
      (fun v => if v.layer = 0 then some 0 else none) (fun _ => none)).Valid color v := by
  let wire : V → Option (ZMod 2) := fun v => if v.layer = 0 then some 0 else none
  let gate : V → Option (Bool → Bool → Bool) := fun _ => none
  have hon : ∀ a, ∀ s < 1,
      wire (wrappedDeBruijnRoute zeroDir (src a) s) =
        some (zeroDir (wrappedDeBruijnRoute zeroDir (src a) s)) :=
    fun _ s hs => by
      cases Nat.lt_one_iff.mp hs
      rfl
  have hoff : ∀ u, wire u ≠ none →
      ∃ a, ∃ s < 1, wrappedDeBruijnRoute zeroDir (src a) s = u := by
    decide
  let assign : V → Bool := fun u => decide (u.word 0 = 1)
  have hcarry : ∀ a, ∀ s ≤ 1,
      assign (wrappedDeBruijnRoute zeroDir (src a) s) = a := by
    intro a s hs
    cases s with
    | zero => cases a <;> rfl
    | succ s =>
      cases Nat.le_zero.mp (Nat.succ_le_succ_iff.mp hs)
      cases a <;> decide
  obtain ⟨color, hsrc, hvalid⟩ :=
    (exists_color_wrappedDeBruijnWireGateInstance_iff (wire := wire) (gate := gate) (t := 1)
      hon hoff (fun b => b)).mpr ⟨assign, hcarry, fun _ _ hf => nomatch hf⟩
  exact ⟨color, hsrc false, hsrc true, hvalid⟩

/-- A gate that ignores its inputs and returns `false` rejects a source fixed at `true` when
there are no wires. `exists_color_wrappedDeBruijnWireGateInstance_iff` sends the source color
along the empty route and the gate equation then requires `true = false`. -/
example : ¬ ∃ color : V → Bool, color (src true) = true ∧
    ∀ v, (wrappedDeBruijnWireGateInstance 0 1 (fun _ => none)
      (fun u => if u = src true then some (fun _ _ => false) else none)).Valid color v := by
  intro ⟨color, hsrc, hvalid⟩
  let src1 : Unit → V := fun _ => src true
  let wire : V → Option (ZMod 2) := fun _ => none
  let gate : V → Option (Bool → Bool → Bool) :=
    fun u => if u = src true then some (fun _ _ => false) else none
  have hon : ∀ a : Unit, ∀ s < 0,
      wire (wrappedDeBruijnRoute zeroDir (src1 a) s) =
        some (zeroDir (wrappedDeBruijnRoute zeroDir (src1 a) s)) :=
    fun _ s hs => (Nat.not_lt_zero s hs).elim
  have hoff : ∀ u, wire u ≠ none →
      ∃ a, ∃ s < 0, wrappedDeBruijnRoute zeroDir (src1 a) s = u :=
    fun _ hu => (hu rfl).elim
  obtain ⟨assign, hcarry, hgate⟩ :=
    (exists_color_wrappedDeBruijnWireGateInstance_iff (src := src1) (t := 0) hon hoff
      (fun _ => true)).mp ⟨color, fun _ => hsrc, hvalid⟩
  have htrue : assign (src true) = true := hcarry () 0 (Nat.zero_le _)
  have hfalse : assign (src true) = false :=
    hgate (src true) (fun _ _ => false) (by simp only [↓reduceIte])
  exact Bool.noConfusion (htrue.symm.trans hfalse)

end CslibFrontierTests.PCPWrappedDeBruijnRouting
