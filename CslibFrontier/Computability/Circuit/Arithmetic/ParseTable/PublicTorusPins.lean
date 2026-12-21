/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryFrame
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame

/-!
# Public pins for the torus source frame

The encoding keeps fixed-width bit slots at static positions. Its framing
can therefore be precompiled from advice, with separate pins for shared
caller words and independent torus guesses.

## Main results

* `PublicTorusLayout.map_pins` recovers the literal encoding for every assignment.
* `PublicTorusLayout.wordsOfPins_eq_of_mem` identifies the native writer's words.
* `PublicTorusLayout.length_choices` gives the number of fresh choice bits.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.Encoding Turing.MultiTapeTM

/-- The variable words of an axis, in their fixed bit order. -/
structure PublicAxisLayout (σ : Type*) where
  /-- Shifted source coordinate. -/
  source : List σ
  /-- Shifted target coordinate. -/
  target : List σ
  /-- Monomial coordinate. -/
  monomial : List σ
  /-- Prime coordinates of the torus guess. -/
  point : List (List σ)

/-- Use the fixed support parameters and the supplied values of the variable pins. -/
@[expose] def PublicAxisLayout.read {σ : Type*} (layout : PublicAxisLayout σ)
    (fixed : PublicTorusAxis) (v : σ → Bool) : PublicTorusAxis :=
  { fixed with
    source := layout.source.map v
    target := layout.target.map v
    monomial := layout.monomial.map v
    point := layout.point.map (List.map v) }

/-- Axis records with their fixed parameters, and the words outside the axis records. -/
structure PublicTorusLayout (σ : Type*) where
  /-- The fixed part and variable bit locations of each axis. -/
  axes : List (PublicTorusAxis × PublicAxisLayout σ)
  /-- Source basis index. -/
  source : List σ
  /-- Target basis index. -/
  target : List σ
  /-- Comparison guess. -/
  guess : List σ

/-- Interpret the public pin layout as an input to the native raw-frame encoder. -/
@[expose] def PublicTorusLayout.read {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (v : σ → Bool) : PublicTorusEntry :=
  { fixed with
    axes := layout.axes.map fun a => a.2.read a.1 v
    source := layout.source.map v
    target := layout.target.map v
    guess := layout.guess.map v }

/-- Insert the literal delimiters around a symbolic bit word. -/
@[expose] def PublicTorusLayout.frame {σ : Type*} (pins : List (σ ⊕ Bool)) : List (σ ⊕ Bool) :=
  pins.flatMap (fun b => [.inr true, b]) ++ [.inr false]

open PublicTorusLayout

private theorem map_frame {σ : Type*} (v : σ → Bool) (l : List (σ ⊕ Bool)) :
    (frame l).map (Sum.elim v id) = delimit (l.map (Sum.elim v id)) := by
  simp [frame, delimit, List.map_flatMap, List.flatMap_map]

/-- The symbolic encoding of an axis. -/
@[expose] def PublicAxisLayout.pins {σ : Type*} (layout : PublicAxisLayout σ)
    (fixed : PublicTorusAxis) : List (σ ⊕ Bool) :=
  [encNat fixed.power, encNat fixed.width, encNat fixed.unitOrder, encNat fixed.offset].flatMap
      (fun w => frame (w.map Sum.inr)) ++
    [layout.source, layout.target, layout.monomial].flatMap (fun w => frame (w.map Sum.inl)) ++
    layout.point.flatMap (fun w => frame (w.map Sum.inl))

private theorem map_axisPins {σ : Type*} (layout : PublicAxisLayout σ) (fixed : PublicTorusAxis)
    (v : σ → Bool) :
    (layout.pins fixed).map (Sum.elim v id) = encPublicTorusAxis (layout.read fixed v) := by
  simp [PublicAxisLayout.pins, map_frame, encPublicTorusAxis_apply, encPublicTorusAxisFields,
    Cslib.Encoding.encProd_apply, Cslib.Encoding.encList, PublicAxisLayout.read,
    List.map_flatMap, List.flatMap_map, List.append_assoc, Function.comp_def]

/-- The exact encoding pins, separating the literal framing from the variable bit sources. -/
@[expose] def PublicTorusLayout.pins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) : List (σ ⊕ Bool) :=
  frame ((encNat fixed.modulus).map Sum.inr) ++
  frame ((encUnary fixed.digits).map Sum.inr) ++
  frame (layout.axes.flatMap fun a => frame (a.2.pins a.1)) ++
  frame ((encList encNat fixed.one).map Sum.inr) ++
  frame ((encList (encList encNat) fixed.sourceRows).map Sum.inr) ++
  frame ((encList (encList encNat) fixed.targetRows).map Sum.inr) ++
  frame (layout.source.map Sum.inl) ++
  frame (layout.target.map Sum.inl) ++
  frame ((Circuit.encCode (ArithOp.encoding encNat) fixed.code).map Sum.inr) ++
  layout.guess.map Sum.inl

/-- Interpreting the pins yields exactly the framed input of the native encoder. -/
theorem PublicTorusLayout.map_pins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (v : σ → Bool) :
    (layout.pins fixed).map (Sum.elim v id) = encPublicTorusEntry (layout.read fixed v) := by
  simp [PublicTorusLayout.pins, map_frame, map_axisPins, encPublicTorusEntry_apply,
    encPublicTorusEntryFields, Cslib.Encoding.encProd_apply, Cslib.Encoding.encList,
    PublicTorusLayout.read, List.map_flatMap, List.flatMap_map, List.append_assoc,
    Function.comp_def]

/-- Compile each variable pin as a shared read or as a fresh choice. The other
pins, including all encoding markers, are fixed literals. -/
@[expose] def PublicTorusLayout.nativePins {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Cslib.WordRAM.GuessFrame.Pin) :
    List Cslib.WordRAM.GuessFrame.Pin :=
  (layout.pins fixed).map (Sum.elim source Cslib.WordRAM.GuessFrame.Pin.literal)

open Cslib.WordRAM.GuessFrame

/-- Only the names of variable pins that request a fresh bit, in traversal order. -/
@[expose] def PublicTorusLayout.choiceLabel {σ : Type*} (source : σ → Pin) :
    (σ ⊕ Bool) → Option σ
  | .inr _ => none
  | .inl name => if source name = .choose then some name else none

/-- Names for the ordered sequence of binary draws, with repetitions. -/
@[expose] def PublicTorusLayout.choiceLabels {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) : List σ :=
  (layout.pins fixed).filterMap (choiceLabel source)

private theorem wordsOfSymbolicPins {σ : Type*} (source : σ → Pin) (v : σ → Bool)
    (mem : ℕ → ℕ) (pins : List (σ ⊕ Bool))
    (h : ∀ i, Sum.inl i ∈ pins → match source i with
      | .literal b => v i = b
      | .read a => mem a = (v i).toNat
      | .choose => True) :
    wordsOfPins (pins.map (Sum.elim source Pin.literal))
        ((pins.filterMap (choiceLabel source)).map (finTwoEquiv.symm ∘ v)) mem =
      pins.map (Bool.toNat ∘ Sum.elim v id) := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    cases pin with
    | inr b => simp [List.filterMap_cons, choiceLabel, wordsOfPins, ht]
    | inl i =>
      have hi := h i (List.mem_cons_self ..)
      cases hs : source i with
      | literal b =>
        have hv : v i = b := by simpa [hs] using hi
        simp [choiceLabel, wordsOfPins, hs, ht, hv]
      | read a =>
        have hv : mem a = (v i).toNat := by simpa [hs] using hi
        simp [choiceLabel, wordsOfPins, hs, ht, hv]
      | choose =>
        have val (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
        simp [choiceLabel, wordsOfPins, hs, ht, val]

/-- The literal branch bits are taken in the order in which their pins appear. -/
@[expose] def PublicTorusLayout.choices {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) : List (Fin 2) :=
  (layout.choiceLabels fixed source).map (finTwoEquiv.symm ∘ v)

/-- The ordered choice word charges exactly the fresh native pins. -/
theorem PublicTorusLayout.length_choices {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) :
    (layout.choices fixed source v).length = choiceCount (layout.nativePins fixed source) := by
  unfold PublicTorusLayout.nativePins PublicTorusLayout.choices PublicTorusLayout.choiceLabels
  induction layout.pins fixed with
  | nil => rfl
  | cons p pins ih =>
    cases p with
    | inr b =>
      simpa [List.filterMap_cons, choiceLabel, choiceCount] using ih
    | inl i =>
      cases hs : source i <;> simp [choiceLabel, choiceCount, hs] at ih ⊢ <;> omega

/-- The writer only needs consistency of the labels actually present in the layout. -/
theorem PublicTorusLayout.wordsOfPins_eq_of_mem {σ : Type*} (layout : PublicTorusLayout σ)
    (fixed : PublicTorusEntry) (source : σ → Pin) (v : σ → Bool) (mem : ℕ → ℕ)
    (h : ∀ i, Sum.inl i ∈ layout.pins fixed → match source i with
      | .literal b => v i = b
      | .read a => mem a = (v i).toNat
      | .choose => True) :
    wordsOfPins (layout.nativePins fixed source) (layout.choices fixed source v) mem =
      (encPublicTorusEntry (layout.read fixed v)).map Bool.toNat := by
  unfold PublicTorusLayout.nativePins PublicTorusLayout.choices PublicTorusLayout.choiceLabels
  rw [wordsOfSymbolicPins source v mem _ h, ← List.map_map, layout.map_pins]

end Cslib.Circuits.Arithmetic.ParseTable
