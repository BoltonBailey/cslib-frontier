/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadExpansion

/-!
# Numbered shrinking steps for a fixed width assignment

A routing tree and the input widths determine a common index, layout and guess decoder.
For each incoming network the same legal rows select its weighted children. Their widths
also depend only on the row and the input widths, so the construction iterates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open BitString (zmodEquivFin)
open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

variable {K : Type*} {D : Type} [CommSemiring K] [Nontrivial K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

/-- Fix the levels, placements, guess index and child widths for all input networks with
widths `w`. Each selected child retains its routing tree and the value and resource bounds. -/
theorem weighted_shrink_widthOnly (S : ShrinkGrid K)
    {n j : ℕ} {js : List ℕ} (A : Level n (2 ^ j) (laneBits port suffix (j :: js)))
    (w : Arc n (2 ^ j) (laneBits port suffix (j :: js)) → ℕ)
    (expands : ∀ {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      (step : ShrinkVertexStep A B), S.Expands (ShrinkVertexStep.relativeBundleOrder step.geometry)
        (fun e => w (step.inputNumbering.edges.symm e)))
    (tree : HasRoutingTree supplyOrder ports slots (j :: js) A)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) (2 ^ j) (2 ^ js.headD port) e)
    {ρ C : ℝ} (rate : BundleOrder.PhysicalBound S.rate S.allowance ρ C (2 ^ j) (js.headD port)) :
    let nextN := n * 2 ^ tagBits (2 ^ j)
    let oldP := n * 2 ^ laneBits port suffix (j :: js)
    let count := ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))
    ∃ (I : Type) (_ : Fintype I)
      (B : I → Level nextN (2 ^ js.headD port) (laneBits port suffix js))
      (placement : (i : I) → ShrinkVertexStep A (B i)) (idx : S.GuessIndex count I)
      (cw : I → Arc nextN (2 ^ js.headD port) (laneBits port suffix js) → ℕ),
      (∀ i, HasRoutingTree supplyOrder ports slots js (B i)) ∧
      Nonempty I ∧
      ∀ N : A.Network K, N.width = w →
      ∃ M : (i : I) → (B i).Network K,
        (∀ i, (M i).width = cw i) ∧
        N.value = ∑ i, (M i).value ∧
        (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelFactor (2 ^ j)))) ∧
        (∀ i, ∃ term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N)
            (placement i).layout (2 ^ js.headD port) (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))),
          M i = (placement i).outputNumbering.network term.network ∧
            term.order = ShrinkVertexStep.relativeBundleOrder (placement i).geometry ∧
            (placement i).layout = cheaperLayout term.width ∧
            ∃ data : S.SelectedGridTerm ((placement i).inputNetwork N) term, ∀ t,
              let m := (placement i).motifAt t
              term.order.demandAt ((placement i).inputNetwork N).width m = idx.demand t ∧
                data.direction m = idx.direction t ∧
                ∀ e, ((data.choice m).val e).val =
                  ((idx.rows i) t).val (supplyOrder.symm e)) ∧
        (∀ i, (M i).energy ≤ ρ * N.energy + C * (oldP : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e ≤ (W + 1) * S.fieldFactor) := by
  classical
  let d := 2 ^ j
  let k := tagBits d
  let r := laneBits port suffix js
  let read := split (2 * d + 1) j k r
  obtain ⟨G, _, canonical, old, layouts⟩ := tree
  choose level routes subtree using layouts
  let atLayout (b : Bool) : ShrinkVertexStep A (level b) := ⟨G, canonical, b, routes b⟩
  let source : ShrinkVertexStep A (level false) := atLayout false
  let input := inputNumbering A G read old
  let wP : Dart (Fin n) (Fin k → ZMod 2) (BitString r) d → ℕ := fun e => w (input.edges.symm e)
  let O := ShrinkVertexStep.relativeBundleOrder G
  let tag := cyclicTag (zmodEquivFin k)
  have hP : Fintype.card (OldPosition (Fin n) (Fin k → ZMod 2) (BitString r) d) =
      n * 2 ^ laneBits port suffix (j :: js) := by
    rw [← Fintype.card_congr input.nodes]
    simp [BitString]
  let num := source.motifAt
  obtain ⟨z, dirs, fi, inhabited, lay, -, spec⟩ :=
    S.physical_children_words_widthOnly O wP (expands source) tag num pos rate
  let I := S.WordAssignments O wP z num
  let width (i : I) (m : G.Motif) := (S.decodeGuesses O wP z num i m).width
  let idx : S.GuessIndex _ I :=
    ⟨fun t => O.demandAt wP (num t), fun t => z (num t), fun t => dirs (num t), Equiv.refl _⟩
  let step (i : I) : ShrinkVertexStep A (level (lay i)) := atLayout (lay i)
  refine ⟨I, fi, fun i => level (lay i), step, idx,
    fun i e => G.paddedWidth (width i) ((step i).outputNumbering.edges.symm e),
    fun i => subtree (lay i), inhabited, ?_⟩
  intro N hN
  subst w
  obtain ⟨physical, physicalWidth, eq, resources, terms, cost, widths⟩ :=
    spec (input.network N) rfl
  let M (i : I) : (level (lay i)).Network K := (step i).outputNumbering.network (physical i)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    funext e
    exact congrFun (physicalWidth i) ((step i).outputNumbering.edges.symm e)
  · apply (input.value N).symm.trans
    apply eq.trans
    apply sum_congr rfl
    intro i _
    exact ((step i).outputNumbering.value (physical i)).symm
  · intro i
    obtain ⟨h⟩ := resources i
    refine ⟨h.reindex input.edges (step i).outputNumbering.edges.symm ?_ (fun _ => rfl)⟩
    intro e
    change N.width (input.edges.symm (input.edges e)) = N.width e
    rw [input.edges.symm_apply_apply]
  · intro i
    obtain ⟨term, h, order, layout, data, payload⟩ := terms i
    refine ⟨term, congrArg ((step i).outputNumbering.network) h, order, layout, data,
      fun t => ⟨?_, ?_, payload t⟩⟩
    · change term.order.demandAt wP (num t) = O.demandAt wP (num t)
      rw [order]
    · funext e
      apply Fin.ext
      change (data.direction (num t) e).val = (z (num t) e).val
      rw [data.direction_eq, dirs, order]
      rfl
  · intro i
    calc
      (M i).energy = (physical i).energy := (step i).outputNumbering.energy (physical i)
      _ ≤ _ := (cost i).trans_eq (by rw [input.energy N, hP])
  · intro W hw i e
    exact widths W (fun a => hw (input.edges.symm a)) i ((step i).outputNumbering.edges.symm e)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
