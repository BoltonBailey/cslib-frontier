/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLaneLevel

/-!
# Recursive physical routing of a binary compressor block

At each shrinking level, the actual graph determines the geometry before the
layout is selected. Both layouts have a continuation. A terminal port refresh
uses the reserved port bits, and the same suffix survives every layout history.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open SixPartyLayout Geometry PortRefresh RotationMap

/-- Reserve a mask, a numbered slot and a tag at each shrink, then one port at refresh. -/
def laneBits (port suffix : ℕ) : List ℕ → ℕ
  | [] => port + suffix
  | j :: js => (2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + laneBits port suffix js))

/-- The number of coordinates consumed by the block is independent of the suffix. -/
theorem laneBits_eq (port suffix : ℕ) (js : List ℕ) :
    laneBits port suffix js = laneBits port 0 js + suffix := by
  induction js with
  | nil => simp [laneBits]
  | cons j js ih => simp only [laneBits, ih, Nat.add_assoc]

/-- New base size at the end of the block. Tags enter at their shrinking steps and
the port enters at refresh. -/
def finalBases (port : ℕ) : List ℕ → ℕ → ℕ
  | [], n => n * 2 ^ port
  | j :: js, n => finalBases port js (n * 2 ^ tagBits (2 ^ j))

/-- Total position divisor from the shrinking steps, excluding the moved tags and ports. -/
def divisor : List ℕ → ℕ
  | [] => 1
  | j :: js => (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) * divisor js

/-- Successive degree lists multiply their exact position divisors. -/
theorem divisor_append (a b : List ℕ) : divisor (a ++ b) = divisor a * divisor b := by
  induction a with
  | nil => simp [divisor]
  | cons j a ih => simp [divisor, ih, Nat.mul_assoc]

/-- Every degree list has a positive position divisor. -/
theorem divisor_pos : ∀ js : List ℕ, 0 < divisor js
  | [] => Nat.zero_lt_one
  | _ :: js => Nat.mul_pos (by positivity) (divisor_pos js)

/-- Every layout history yields the same exact final position count. -/
theorem block_positions (n port suffix : ℕ) (js : List ℕ) :
    n * 2 ^ laneBits port suffix js =
      (finalBases port js n * 2 ^ suffix) * divisor js := by
  induction js generalizing n with
  | nil => simpa only [laneBits, finalBases, divisor, Nat.mul_one] using
      (refresh_positions n port suffix).symm
  | cons j js ih =>
    rw [laneBits, shrink_positions, ih]
    simp only [finalBases, divisor]
    ac_rfl

/-- A complete tree of physical graph transitions. At a shrinking node both choices
use the geometry determined by the incoming route. Leaves have the actual refreshed
slot permutation. -/
def HasRoutingTree {D : Type} {port d₀ pad suffix : ℕ} (supply : Fin 8 ≃ Supply)
    (ports : RotationMap (Fin (2 ^ port)) D) (slots : Slot D pad ≃ Fin d₀) :
    (js : List ℕ) → {n : ℕ} → Level n (2 ^ js.headD port) (laneBits port suffix js) → Prop
  | [], n, A =>
    ∃ last : Level (n * 2 ^ port) d₀ suffix, ∀ b g,
      let ids := (finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl (BitString suffix))
      last.route (ids (b, g)) =
        ids (laneRoute A.base ports (finRotate _) pad
          (fun e => BitString.sndBits (A.shift e)) (b, g))
  | j :: js, n, A =>
    let d := 2 ^ j
    let k := tagBits d
    let r := laneBits port suffix js
    let read := split (2 * d + 1) j k r
    let shift : Fin n × Fin d → BitString ((2 * d + 1) + (j + (k + r))) := A.shift
    ∃ (G : Geometry (Fin n) (Fin k → ZMod 2) (BitString r) d)
      (commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t),
      G = A.shrinkGeometry ∧
      (∀ a g, G.move (a, read g) = (A.base a, read (g + shift a))) ∧
      ∀ first : Bool,
        let out := 2 ^ js.headD port
        letI := G.compactIdentifierOrder supply first out
        let ids := ((packedNumbers n k).prodCongr (Equiv.refl (Fin out))).prodCongr
          (Equiv.refl (BitString r))
        ∃ next : Level (n * 2 ^ k) out r, (∀ dart, next.route (ids dart) =
          ids (G.inBaseCoordinates commute first (cyclicTag (BitString.zmodEquivFin k)) dart)) ∧
          HasRoutingTree supply ports slots js next

/-- Every loop-free flat input level admits the full layout tree for this degree list.
All leaves use the specified port graph and restore the specified degree. -/
theorem hasRoutingTree {D : Type} {port d₀ pad suffix : ℕ} (supply : Fin 8 ≃ Supply)
    (ports : RotationMap (Fin (2 ^ port)) D) (hn : 2 ≤ 2 ^ port)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (js : List ℕ) {n : ℕ} (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) :
    HasRoutingTree supply ports slots js A := by
  induction js generalizing n with
  | nil =>
    exact ⟨A.refresh ports hn nl slots, A.refresh_route ports hn nl slots⟩
  | cons j js ih =>
    obtain ⟨commute, old, layouts⟩ := A.canonical_shrink supply
    refine ⟨A.shrinkGeometry, commute, rfl, old, fun first => ?_⟩
    obtain ⟨next, route⟩ := layouts first (2 ^ js.headD port)
    exact ⟨next, route, ih next⟩

/-- The asserted graph tree covers every input base and suffix with one numbering of
the restored slots, chosen before all the incoming widths and layouts. -/
def RoutesDegrees {D : Type} [Fintype D] {port : ℕ} (ports : RotationMap (Fin (2 ^ port)) D)
    (d₀ : ℕ) (js : List ℕ) : Prop :=
  ∃ slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀, ∀ suffix n
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js)),
    HasRoutingTree supplyOrder ports slots js A

/-- A fixed port graph and restored degree suffice to route every branch of the block. -/
theorem routesDegrees {D : Type} [Fintype D] {port d₀ : ℕ}
    (ports : RotationMap (Fin (2 ^ port)) D) (hn : 2 ≤ 2 ^ port)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀) (js : List ℕ) :
    RoutesDegrees ports d₀ js := by
  let slots := Fintype.equivFinOfCardEq (card_slot hf)
  exact ⟨slots, fun _ _ A => hasRoutingTree supplyOrder ports hn nl slots js A⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
