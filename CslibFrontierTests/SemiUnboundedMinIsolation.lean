/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateAnswer
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.MinIsolation
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery

/-!
# Tests for min-isolation of proof trees in layered semi-unbounded circuits

Checked witnesses exercising:
1. A concrete two-AND-level normal-form circuit with multiple distinct proof trees per true gate,
   a false gate with no proof trees, an explicit isolating seed, and the Justesen-family
   existence and weight bounds.
2. A fan-in-two AND gate with duplicate inputs (`binary c c`), verifying that min-isolation
   still isolates the gate when `c` is isolated.
3. The `x₁ ∨ x₂` counterexample showing that dropping the AND-first-layer normal-form condition
   leaves two distinct weight-0 proof trees under every code and every seed, whereas inserting an
   AND layer above the leaves restores min-isolation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SemiUnboundedMinIsolation

open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ## 1. A two-AND-level normal-form circuit with multiple proof trees and a false gate

Gates on `Fin 9`:
* Layer 0 (leaves): `0 = true`, `1 = true`, `2 = false`.
* Layer 1 (AND-level 0):
  - `3 = AND(0, 1)` (true)
  - `4 = AND(0)` (true, unary)
  - `5 = AND(0, 2)` (false)
* Layer 2 (OR-level 0):
  - `6 = OR(3, 4, 5)` (true, two distinct proof trees via `3` and `4`)
* Layer 3 (AND-level 1):
  - `7 = AND(6, 6)` (true, duplicate-child binary AND gate: 4 distinct proof trees!)
* Layer 4 (OR-level 1):
  - `8 = OR(7)` (true, 4 distinct proof trees)
-/

private def exLayer : Fin 9 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 4

private def exKind : Fin 9 → GateKind (Fin 9)
  | ⟨0, _⟩ => .leaf true
  | ⟨1, _⟩ => .leaf true
  | ⟨2, _⟩ => .leaf false
  | ⟨3, _⟩ => .and (.binary 0 1)
  | ⟨4, _⟩ => .and (.unary 0)
  | ⟨5, _⟩ => .and (.binary 0 2)
  | ⟨6, _⟩ => .or
  | ⟨7, _⟩ => .and (.binary 6 6)
  | ⟨8, _⟩ => .or

private def exOrChild : Fin 9 → Fin 9 → Prop
  | ⟨6, _⟩, c => c = 3 ∨ c = 4 ∨ c = 5
  | ⟨8, _⟩, c => c = 7
  | _, _ => False

private def exCircuit : LayeredSemiUnboundedCircuit (Fin 9) where
  layer := exLayer
  kind := exKind
  orChild := exOrChild
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h
    decide
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h <;> decide
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    · rcases hc with rfl | rfl | rfl <;> decide
    · cases hc; decide

private theorem exCircuit_inNormalForm : exCircuit.InNormalForm where
  leaf_of_layer_zero := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (simp [exCircuit, exLayer] at h)
  and_of_odd := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (exfalso; rcases h with ⟨k, hk⟩; simp only [exCircuit, exLayer] at hk; omega)
  or_of_pos_even := by
    intro g hpos heven
    fin_cases g <;>
      first
      | rfl
      | (exfalso; rcases heven with ⟨k, hk⟩; simp only [exCircuit, exLayer] at hpos hk; omega)

-- Two distinct proof trees for OR gate 6 (via AND gates 3 and 4).
private def pt3 : exCircuit.ProofTree 3 :=
  .andBinary rfl (.leaf rfl) (.leaf rfl)

private def pt4 : exCircuit.ProofTree 4 :=
  .andUnary rfl (.leaf rfl)

private def pt6Via3 : exCircuit.ProofTree 6 :=
  .orChoice rfl (Or.inl rfl) pt3

private def pt6Via4 : exCircuit.ProofTree 6 :=
  .orChoice rfl (Or.inr (Or.inl rfl)) pt4

-- Two distinct proof trees for duplicate-input AND gate 7 (different subtrees on each side).
private def pt7Left : exCircuit.ProofTree 7 :=
  .andBinary rfl pt6Via3 pt6Via3

private def pt7Mixed : exCircuit.ProofTree 7 :=
  .andBinary rfl pt6Via3 pt6Via4

-- The repeated child of this AND gate contributes one OR choice per occurrence.
open Classical in
example :
    exCircuit.replayProofTree (fun _ => 1) (2 ^ (exCircuit.layer 7 + 1) - 1) [7] [3, 3] =
      some (pt7Left.weight (fun _ => 1)) :=
  pt7Left.replay_choices_of_layer (fun _ => 1)

open Classical in
example : exCircuit.replayProofTree (fun _ => 1) 1 [6] [] = none := by
  simp only [replayProofTree]
  rfl

example : pt6Via3 ≠ pt6Via4 := by
  intro h
  cases h

example : pt7Left ≠ pt7Mixed := by
  intro h
  cases h

-- Gate 8 evaluates to `true`, while gate 5 evaluates to `false` and has no proof trees.
example : exCircuit.Eval 8 :=
  (exCircuit.eval_iff_nonempty_proofTree 8).mpr ⟨.orChoice rfl rfl pt7Left⟩

example : ¬exCircuit.Eval 5 ∧ IsEmpty (exCircuit.ProofTree 5) := by
  have h5 : ¬exCircuit.Eval 5 := by
    rw [exCircuit.eval_andBinary (rfl : exCircuit.kind 5 = .and (.binary 0 2))]
    rintro ⟨_, h2⟩
    rw [exCircuit.eval_leaf (rfl : exCircuit.kind 2 = .leaf false)] at h2
    cases h2
  refine ⟨h5, ⟨fun t => h5 ((exCircuit.eval_iff_nonempty_proofTree 5).mpr ⟨t⟩)⟩⟩

-- A concrete 1-bit code and seed isolate `exCircuit`, separating `pt6Via3` (weight 0) from
-- `pt6Via4` (weight 1) and giving `pt7Left` strictly smaller weight than `pt7Mixed`.
private def exCode : Fin 9 → Fin 1 → Bool
  | ⟨4, _⟩, _ => true
  | _, _ => false

private def exSeed : Fin 1 → Bool := fun _ => true

example :
    pt6Via3.weight (exCircuit.seededGateWeight exCode exSeed) = 0 ∧
    pt6Via4.weight (exCircuit.seededGateWeight exCode exSeed) = 1 ∧
    pt7Left.weight (exCircuit.seededGateWeight exCode exSeed) = 0 ∧
    pt7Mixed.weight (exCircuit.seededGateWeight exCode exSeed) = 1 := by
  decide

private theorem exCircuit_isMinIsolating :
    exCircuit.IsMinIsolating (exCircuit.seededGateWeight exCode exSeed) := by
  apply exCircuit.isMinIsolating_of_separated
  intro g hgor u v hcu hcv hne tu tv _ _
  fin_cases g <;> cases hgor
  · have hno5 : ∀ t : exCircuit.ProofTree 5, False := fun t => by
      have h5 : exCircuit.Eval 5 := (exCircuit.eval_iff_nonempty_proofTree 5).mpr ⟨t⟩
      rw [exCircuit.eval_andBinary (rfl : exCircuit.kind 5 = .and (.binary 0 2))] at h5
      rw [exCircuit.eval_leaf (rfl : exCircuit.kind 2 = .leaf false)] at h5
      exact Bool.false_ne_true h5.2
    have huniq3 (t : exCircuit.ProofTree 3) : t = pt3 := by
      cases t with
      | leaf h => cases h
      | andUnary h _ => cases h
      | orChoice h _ _ => cases h
      | andBinary h tl tr =>
        cases h
        cases tl with
        | leaf _ =>
          cases tr with
          | leaf _ => rfl
          | andUnary h _ => cases h
          | andBinary h _ _ => cases h
          | orChoice h _ _ => cases h
        | andUnary h _ => cases h
        | andBinary h _ _ => cases h
        | orChoice h _ _ => cases h
    have huniq4 (t : exCircuit.ProofTree 4) : t = pt4 := by
      cases t with
      | leaf h => cases h
      | andBinary h _ _ => cases h
      | orChoice h _ _ => cases h
      | andUnary h ts =>
        cases h
        cases ts with
        | leaf _ => rfl
        | andUnary h _ => cases h
        | andBinary h _ _ => cases h
        | orChoice h _ _ => cases h
    rcases hcu with rfl | rfl | rfl <;> rcases hcv with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rw [huniq3 tu, huniq4 tv]; decide
    · exact (hno5 tv).elim
    · rw [huniq4 tu, huniq3 tv]; decide
    · exact (hne rfl).elim
    · exact (hno5 tv).elim
    · exact (hno5 tu).elim
    · exact (hno5 tu).elim
    · exact (hno5 tu).elim
  · rcases hcu with rfl; rcases hcv with rfl
    exact (hne rfl).elim

-- Layer 2 contains the OR gate with alternative proof trees. The isolating weight makes the
-- exact tally select a single transcript even though the gate admits multiple valid trees.
open Classical in
example :
    let w := exCircuit.seededGateWeight exCode exSeed
    let trueGates := Finset.univ.filter
      (fun g : {g // exCircuit.layer g = 2} => exCircuit.Eval g.val)
    ∃! t : LayerTranscript exCircuit 2, t.selected.card = trueGates.card ∧
      (∑ g ∈ t.selected, t.weightAt w g) =
        ∑ g ∈ trueGates, (LayerTranscript.minimum exCircuit 2 w).weightAt w g := by
  simpa only [LayerTranscript.selected_minimum] using
    exCircuit.existsUnique_layerTranscript_of_min_isolation 2 _
      (fun g => exCircuit_isMinIsolating g.val)

example :
    let w := exCircuit.seededGateWeight exCode exSeed
    (LayerTranscript.minimum exCircuit 2 w).weightAt w ⟨6, rfl⟩ = 0 := by
  intro w
  have htrue := (exCircuit.eval_iff_nonempty_proofTree 6).mpr ⟨pt6Via3⟩
  obtain ⟨p, hp, heq⟩ := LayerTranscript.weightAt_minimum (k := 2) (w := w) ⟨6, rfl⟩ htrue
  rw [heq]
  exact Nat.eq_zero_of_le_zero (isMinOn_univ_iff.mp hp pt6Via3)

-- This layer contains an OR gate with two valid choice sequences.
open Classical in
example :
    ∃! b : LayerChoices exCircuit 2,
      b.Passes (exCircuit.seededGateWeight exCode exSeed)
        (LayerTranscript.minimum exCircuit 2
          (exCircuit.seededGateWeight exCode exSeed)).selected.card
        (∑ g ∈ (LayerTranscript.minimum exCircuit 2
           (exCircuit.seededGateWeight exCode exSeed)).selected,
          (LayerTranscript.minimum exCircuit 2
            (exCircuit.seededGateWeight exCode exSeed)).weightAt
              (exCircuit.seededGateWeight exCode exSeed) g) :=
  existsUnique_layerChoices_of_min_isolation _ (fun g => exCircuit_isMinIsolating g.val)

open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 1) (fun _ => some [3])
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = some ⟨1, 4, some 4⟩ := by
  have h : replayAtLayerGate (C := exCircuit) (k := 2) (fun _ => 1) ⟨6, rfl⟩ [3] = some 4 :=
    pt6Via3.replay_choices_of_layer (fun _ => 1)
  simp only [LayerChoices.scan, scanWeights, h, Option.map_some]
  rfl

-- A skipped target has no recorded weight.
open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 1) (fun _ => none)
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = some ⟨0, 0, none⟩ := rfl

-- A selected gate whose certificate is missing fails the scan.
open Classical in
example :
    LayerChoices.scan (C := exCircuit) (k := 2) (fun _ => 0) (fun _ => some [])
      ⟨6, rfl⟩ [⟨6, rfl⟩] ⟨0, 0, none⟩ = none := by
  simp only [LayerChoices.scan]
  rfl

private instance : DecidableRel exCircuit.orChild := fun
  | ⟨6, _⟩, c => inferInstanceAs (Decidable (c = 3 ∨ c = 4 ∨ c = 5))
  | ⟨8, _⟩, c => inferInstanceAs (Decidable (c = 7))
  | ⟨0, _⟩, _ | ⟨1, _⟩, _ | ⟨2, _⟩, _ | ⟨3, _⟩, _ | ⟨4, _⟩, _ | ⟨5, _⟩, _ |
    ⟨7, _⟩, _ => inferInstanceAs (Decidable False)

open Cslib.BitString in
-- The stored OR query validates both IDs and returns the child's reversed push word.
example :
    exCircuit.replayOrWords (finWord (N := 9) 6, finWord (N := 9) 3) =
      some (finWord (3 : Fin 9)).reverse ∧
    exCircuit.replayOrWords (finWord (N := 9) 6, finWord (N := 9) 2) = none ∧
    exCircuit.replayOrWords ([], finWord (N := 9) 3) = none ∧
    exCircuit.replayOrWords (finWord (N := 9) 6, [true, true, true, true]) = none := by decide

open Cslib.BitString in
-- AND frames preserve left and right order. A malformed word reads as a false leaf.
example : exCircuit.replayGateKind (finWord (N := 9) 3) =
      .and (.binary (finWord (0 : Fin 9)).reverse (finWord (1 : Fin 9)).reverse) ∧
    exCircuit.replayGateKind [] = .leaf false := by
  refine ⟨?_, rfl⟩
  rw [replayGateKind_binaryWord]
  rfl

-- The online replay chooses one OR child and visits the remaining gates deterministically.
example :
    exCircuit.replayOnlineFrom (fun _ => 1) 7 [6] [some 3, none, none, none] 0 =
      some 4 := rfl

example :
    exCircuit.replayOnlineFrom (fun _ => 1) 7 [6] [some 3, some 0, none, none] 0 =
      none := rfl

-- Fixed-width branch words distinguish a valid index from an unused value and a short word.
example : Cslib.BitString.decodeFinWord (N := 5) [true, false, false] = some 4 := rfl
example : Cslib.BitString.decodeFinWord (N := 5) [true, false, true] = none := rfl
example : Cslib.BitString.decodeFinWord (N := 5) [false, false] = none := rfl

-- A binary AND pushes right then left, so the left child is the top frame.
example :
    exCircuit.replayStackVisit none (pendingGateBits (N := 9) [3, 4]) =
      some (pendingGateBits (N := 9) [0, 1, 4]) := rfl

-- With unit gate weights, the shorter child tree uniquely minimizes the next layer.
example :
    exCircuit.checkNextLayer (k := 1) (fun _ => 1)
      (fun c => if c = 3 then some 3 else if c = 4 then some 2 else none)
      (List.finRange 9) [⟨6, rfl⟩] = some ⟨1, 3, none⟩ := rfl

-- With zero gate weights, both true children minimize the OR tree and the scan rejects.
example :
    exCircuit.checkNextLayer (k := 1) (fun _ => 0)
      (fun c => if c = 3 ∨ c = 4 then some 0 else none)
      (List.finRange 9) [⟨6, rfl⟩] = none := rfl

-- The Justesen family isolates `exCircuit` with explicit seed-length and magnitude bounds.
example :
    ∃ seed : Fin (Cslib.Code.JustesenFamily.codeLength 9 0) → Bool,
      exCircuit.IsMinIsolating (exCircuit.generatedGateWeight seed) ∧
      ∀ g : Fin 9,
        exCircuit.generatedGateWeight seed g <
          6 ^ (1 + Cslib.Code.JustesenFamily.codeLength 9 0) := by
  obtain ⟨seed, hseed⟩ := exCircuit.exists_generatedGateWeight_isMinIsolating exCircuit_inNormalForm
  refine ⟨seed, hseed, fun g => ?_⟩
  have h1 : exCircuit.andLevel g ≤ 1 ∨ g = 8 := by fin_cases g <;> decide
  rcases h1 with hle1 | rfl
  · exact (exCircuit.generatedGateWeight_lt_pow seed g).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · change 0 < _
    positivity

-- The collision bound on the two satisfied AND-level-0 children `3` and `4` of OR gate `6`.
example :
    have h3 : exCircuit.Eval 3 := (exCircuit.eval_iff_nonempty_proofTree 3).mpr ⟨pt3⟩
    have h4 : exCircuit.Eval 4 := (exCircuit.eval_iff_nonempty_proofTree 4).mpr ⟨pt4⟩
    (Finset.univ.filter fun seed =>
      exCircuit.minProofTreeWeight exCode seed h3 =
        exCircuit.minProofTreeWeight exCode seed h4).card ≤ 1 := by
  intro h3 h4
  have h := exCircuit.card_tyingSeeds_le exCircuit_inNormalForm exCode
    (u := 3) (v := 4) rfl rfl rfl h3 h4
  simpa [show hammingDist (exCode 3) (exCode 4) = 1 by decide] using h

-- Uniform polynomial magnitude bound for logarithmic AND-depth circuits (checked at `c = 1`).
example :
    ∃ D : ℕ, ∀ (seed : Fin (Cslib.Code.JustesenFamily.codeLength 9 0) → Bool) (g : Fin 9),
      exCircuit.generatedGateWeight seed g < (2 * (9 + 1)) ^ D := by
  obtain ⟨D, hD⟩ := generatedGateWeight_polynomial_of_log_depth 1
  refine ⟨D, fun seed g => hD 9 exCircuit seed g ?_⟩
  fin_cases g <;> decide

/-! ## 2. Negative test of normal form: `x₁ ∨ x₂` without an AND first layer

Gates on `Fin 3`:
* Layer 0 (leaves): `0 = true` (`x₁`), `1 = true` (`x₂`).
* Layer 1 (OR gate directly above leaves): `2 = OR(0, 1)`.

This violates `InNormalForm` (layer 1 is odd, yet gate `2` is `.or`). Both proof trees of gate `2`
contain no AND gates and therefore have weight `0` under every code and every seed, so no seed
min-isolates `x₁ ∨ x₂`.
-/

private def x1OrX2 : LayeredSemiUnboundedCircuit (Fin 3) where
  layer
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  kind
    | ⟨0, _⟩ => .leaf true
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => .or
  orChild
    | ⟨2, _⟩, c => c = 0 ∨ c = 1
    | _, _ => False
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    rcases hc with rfl | rfl <;> decide

example : ¬x1OrX2.InNormalForm := by
  intro h
  obtain ⟨inp, hinp⟩ := h.and_of_odd (g := 2) (by decide : Odd (x1OrX2.layer 2))
  cases hinp

example : x1OrX2.Eval 2 :=
  (x1OrX2.eval_or rfl).mpr ⟨0, Or.inl rfl, (x1OrX2.eval_leaf rfl).mpr rfl⟩

example (ℓ : ℕ) (code : Fin 3 → Fin ℓ → Bool) (seed : Fin ℓ → Bool) :
    ¬x1OrX2.IsMinIsolating (x1OrX2.seededGateWeight code seed) := by
  intro hiso
  have heval : x1OrX2.Eval 2 :=
    (x1OrX2.eval_or rfl).mpr ⟨0, Or.inl rfl, (x1OrX2.eval_leaf rfl).mpr rfl⟩
  let w := x1OrX2.seededGateWeight code seed
  let t₀ : x1OrX2.ProofTree 0 := .leaf rfl
  let t₁ : x1OrX2.ProofTree 1 := .leaf rfl
  have hle (u : Fin 3) (_ : x1OrX2.orChild 2 u) (p : x1OrX2.ProofTree u) :
      t₀.weight w ≤ p.weight w := Nat.zero_le _
  have huniq (p : x1OrX2.ProofTree 0) (_ : IsMinOn (ProofTree.weight w) Set.univ p) :
      p = t₀ := by
    cases p <;> first | rfl | contradiction
  have hstrict := (x1OrX2.existsUnique_isMinOn_orChoice_iff w (g := 2) rfl
    (Or.inl rfl) t₀ hle huniq).mp (hiso 2 heval)
  exact (Nat.lt_irrefl 0) (hstrict 1 (Or.inr rfl) (by decide) t₁)

-- Inserting a layer of unary AND gates above `x₁, x₂` restores normal form and min-isolation.
private def x1OrX2NormalForm : LayeredSemiUnboundedCircuit (Fin 5) where
  layer
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
  kind
    | ⟨0, _⟩ => .leaf true
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => .and (.unary 0)
    | ⟨3, _⟩ => .and (.unary 1)
    | ⟨4, _⟩ => .or
  orChild
    | ⟨4, _⟩, c => c = 2 ∨ c = 3
    | _, _ => False
  layer_andUnary := by
    intro g c h
    fin_cases g <;> cases h <;> decide
  layer_andBinary := by
    intro g l r h
    fin_cases g <;> cases h
  layer_orChild := by
    intro g c hg hc
    fin_cases g <;> cases hg
    rcases hc with rfl | rfl <;> decide

private theorem x1OrX2NormalForm_inNormalForm : x1OrX2NormalForm.InNormalForm where
  leaf_of_layer_zero := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (simp [x1OrX2NormalForm] at h)
  and_of_odd := by
    intro g h
    fin_cases g <;>
      first
      | exact ⟨_, rfl⟩
      | (exfalso; rcases h with ⟨k, hk⟩; simp only [x1OrX2NormalForm] at hk; omega)
  or_of_pos_even := by
    intro g hp he
    fin_cases g <;>
      first
      | rfl
      | (exfalso; rcases he with ⟨k, hk⟩; simp only [x1OrX2NormalForm] at hp hk; omega)

example :
    ∃ seed, x1OrX2NormalForm.IsMinIsolating (x1OrX2NormalForm.generatedGateWeight seed) :=
  x1OrX2NormalForm.exists_generatedGateWeight_isMinIsolating x1OrX2NormalForm_inNormalForm

open Turing Turing.MultiTapeTM in
-- The buffered answer has different left and right payloads. The decoder delivers both
-- in order while preserving the source and the physical input cursor.
example :
    let kind := GateKind.and (.binary [true, false] [false, true])
    let idTapes := Function.Embedding.refl (Fin 7)
    let input := [true]
    let ws : Fin 7 → List Bool := ![[], [], [], [], [], encGateKind encBits kind, []]
    let tm := decodeGateAnswer idTapes
    let final := tm.runFrom (wordsCfgAt input 1 (some tm.q₀) ws [])
      (30 * (encGateKind encBits kind).length + 80)
    final.Halted ∧ final.inputPos = 1 ∧
      final.workTapes 3 = tapeOfList [true, false] ∧
      final.workTapes 4 = tapeOfList [false, true] ∧
      final.workTapes 5 = tapeOfList (encGateKind encBits kind) := by
  let kind := GateKind.and (.binary [true, false] [false, true])
  let e := Function.Embedding.refl (Fin 7)
  let ws : Fin 7 → List Bool := ![[], [], [], [], [], encGateKind encBits kind, []]
  have hblank (i : Fin 5) : ws (e (i.castAdd 2)) = [] := by
    fin_cases i <;> rfl
  have h := transformsWordsAt_decodeGateAnswer e kind [true] 1 ws rfl rfl hblank
  obtain ⟨pos, _, _, hrun, ⟨_, hpos, rfl, rfl⟩, _⟩ :=
    h [true] (1 : Fin (1 + 2)) ws [] ⟨rfl, rfl, rfl⟩
  have hp : pos = 1 := Fin.ext hpos
  rw [hp, List.append_nil] at hrun
  dsimp only
  rw [hrun]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg tapeOfList (decodedGateAnswerWords_destination e kind ws 3)
  · exact congrArg tapeOfList (decodedGateAnswerWords_destination e kind ws 4)
  · apply congrArg tapeOfList
    exact decodedGateAnswerWords_of_outside e kind ws (fun i h => by
      have he := congrArg Fin.val h
      change 5 = i.val at he
      omega)

-- Two occurrences of the same child both contribute to a binary AND proof tree.
example : andMinimumWeight 1 (fun (_ : Unit) => some 3) (.binary () ()) = some 7 := rfl

example :
    andMinimumWeight 1 (fun b : Bool => if b then some 3 else none) (.binary true false) =
      none := rfl

-- False children never count, including when the least finite weight is zero.
example : ([none, none] : List (Option ℕ)).foldl OrMinimum.step none = none := rfl

example :
    [some 4, some 4, none, some 0].foldl OrMinimum.step none = some ⟨0, false⟩ := rfl

example :
    [some 0, none, some 2, some 0].foldl OrMinimum.step none = some ⟨0, true⟩ := rfl

end CslibFrontierTests.SemiUnboundedMinIsolation
