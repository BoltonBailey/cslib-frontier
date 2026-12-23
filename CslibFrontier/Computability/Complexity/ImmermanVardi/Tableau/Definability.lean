/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ImmermanVardi.Tableau.FixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint.Definability
public import CslibFrontier.Logics.FirstOrder.Operator.Definability.Finite
public import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Synthesizing a positive native computation tableau

Fixed finite transition tables become fixed finite disjunctions. The three input-symbol
formulas are ordinary first-order formulas; every recursive relation occurrence is certified
positive by the shared synthesis calculus. The row-step synthesis (`numeral_definable`,
`initial_definable`, `rowStep_definable`) is parametric over the operator policy, marking,
interpretation, and row family, so both the time-indexed FO(LFP) tableau and single-configuration
FO(PFP) simulation share one implementation.

## Main results

* `numeral_definable`, `initial_definable`, `rowStep_definable`: operator-generic polarity-certified
  synthesis for numerals, initial rows, and positive local transition steps.
* `traceStep_polarityDefinable`: syntactic positivity and uniform definability of the native
  tableau transformer.
* `trace_lfp_definable`: a single FO(LFP) formula for the native tableau fixed point.
-/

public section

universe u v s t w

namespace Cslib.Complexity.ImmermanVardi.Tableau

open Turing Turing.MultiTapeTM
open FirstOrder Language
open Cslib.Logic Cslib.Logic.FO
open Cslib.Logic.FO.Operator

section GenericSynthesis

variable {L : Language.{u, v}} {O : Type s} {shape : O → Shape} {policy : Policy shape}
  {Γ : List ℕ} {mark : Marking Γ}
  {ι : Type t} {size : ι → ℕ}
  [∀ i, L.Structure (Fin (size i))] [∀ i, Fact (2 ≤ size i)]
  {I : ∀ i, Interpretation shape (Fin (size i))}
  {ρ : ∀ i, RelEnv Γ (Fin (size i))}

/-- Equality of a free variable to a fixed natural numeral is uniformly polarity-definable. -/
theorem numeral_definable {α : Type w} (sign : Bool) (n : ℕ) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark sign
      (fun j => Fin (size j)) I ρ (fun _ v => (v a).val = n) :=
  (PolarityDefinable.ofFO (Ordered.natEq L n (.var a))).congr
    fun _ _ => Ordered.realize_natEq _ _ _

private theorem successor_definable {α : Type w} (sign : Bool) (a b : α) :
    PolarityDefinable (L := Ordered.language L) policy mark sign
      (fun j => Fin (size j)) I ρ (fun _ v => (v a).val + 1 = (v b).val) :=
  (PolarityDefinable.ofFO (Ordered.addEq L (.var a) (Ordered.one L) (.var b))).congr
    fun _ _ => by fo_simp [Ordered.realize_one_val]

private theorem input_definable (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ j s (a : Fin (size j)),
      (inputFormula s).Realize ![a] ↔ inputAt (input j) a.val = s)
    {α : Type w} (sign : Bool) (s : Option Bool) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark sign
      (fun j => Fin (size j)) I ρ (fun j v => inputAt (input j) (v a).val = s) :=
  (PolarityDefinable.ofFO (FO.atVar (inputFormula s) a)).congr fun j v =>
    (FO.realize_atVar (inputFormula s) v a).trans (hinput j s (v a))

variable {m : ℕ} {State : Type}

section RowHelpers

variable {α : Type w} (R : ∀ j, (α → Fin (size j)) → Row m State (size j))
  (hR : ∀ {β : Type w} (f : α → β) (q : Tag m State) (b : β),
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => R j (v ∘ f) q (v b)))

include hR

private theorem read_definable (i : Fin m) (s : Option Bool) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => read (R j v) i s) :=
  PolarityDefinable.ex <|
    ((hR some (.head i true) none).conj (hR some (.cell i true s) none)).disj
      ((hR some (.head i false) none).conj (hR some (.cell i false s) none))

private theorem situation_definable (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ j s (a : Fin (size j)),
      (inputFormula s).Realize ![a] ↔ inputAt (input j) a.val = s)
    (y : Situation m State) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => situation (input j) (R j v) y (v a)) :=
  (hR id (.state (some y.state)) a).conj <|
    (PolarityDefinable.ex <| (hR some .inPos none).conj
      (input_definable input inputFormula hinput true y.inputSymbol none)).conj
      (PolarityDefinable.iAll fun i => read_definable R hR i (y.workTapeSymbols i))

private theorem elsewhere_definable (i : Fin m) (sign : Bool) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => elsewhere (R j v) i sign (v a)) :=
  PolarityDefinable.ex <|
    ((hR some (.head i sign) none).conj (PolarityDefinable.var_eq none (some a)).neg).disj
      ((hR some (.head i (!sign)) none).conj
        ((numeral_definable false 0 none).conj (numeral_definable false 0 (some a))).neg)

private theorem inputPrev_definable (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ j s (a : Fin (size j)),
      (inputFormula s).Realize ![a] ↔ inputAt (input j) a.val = s)
    (d : SignType) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => inputPrev (input j) (R j v) d (v a)) := by
  cases d with
  | zero => exact hR id .inPos a
  | neg_one =>
    exact ((numeral_definable true 0 a).conj (hR id .inPos a)).disj <|
      PolarityDefinable.ex <| (successor_definable true (some a) none).conj (hR some .inPos none)
  | one =>
    exact ((numeral_definable false 0 a).neg.conj
      ((input_definable input inputFormula hinput true none a).conj (hR id .inPos a))).disj <|
      PolarityDefinable.ex <| (successor_definable true none (some a)).conj
        ((hR some .inPos none).conj ((numeral_definable true 0 none).disj
          (input_definable input inputFormula hinput false none none).neg))

private theorem headPrev_definable (i : Fin m) (sign : Bool) (d : SignType) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => headPrev (R j v) i sign d (v a)) := by
  unfold headPrev
  generalize (if sign then d else -d) = e
  cases e with
  | zero => exact hR id (.head i sign) a
  | neg_one =>
    exact PolarityDefinable.ex <|
      (successor_definable true (some a) none).conj (hR some (.head i sign) none)
  | one =>
    exact ((numeral_definable true 0 a).conj <| PolarityDefinable.ex <|
      (numeral_definable true 1 none).conj (hR some (.head i (!sign)) none)).disj <|
      PolarityDefinable.ex <|
        (successor_definable true none (some a)).conj (hR some (.head i sign) none)

end RowHelpers

/-- The initial machine row is uniformly polarity-definable at either polarity. -/
theorem initial_definable (tm : MultiTapeTM m Bool State) {α : Type w} (sign : Bool)
    (q : Tag m State) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark sign
      (fun j => Fin (size j)) I ρ (fun _ v => initial tm q (v a)) := by
  cases q with
  | state q => exact PolarityDefinable.constant (q = some tm.q₀)
  | out o => exact PolarityDefinable.constant (o = .empty)
  | inPos => exact numeral_definable sign 1 a
  | head _ _ => exact numeral_definable sign 0 a
  | cell _ _ s => exact PolarityDefinable.constant (s = none)

/-- One step of the positive local transition rules is uniformly polarity-definable from any
positively definable row family. -/
theorem rowStep_definable [Finite State] (tm : MultiTapeTM m Bool State) (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ j s (a : Fin (size j)),
      (inputFormula s).Realize ![a] ↔ inputAt (input j) a.val = s)
    {α : Type w} (R : ∀ j, (α → Fin (size j)) → Row m State (size j))
    (hR : ∀ {β : Type w} (f : α → β) (q : Tag m State) (b : β),
      PolarityDefinable (L := Ordered.language L) policy mark true
        (fun j => Fin (size j)) I ρ (fun j v => R j (v ∘ f) q (v b)))
    (q : Tag m State) (a : α) :
    PolarityDefinable (L := Ordered.language L) policy mark true
      (fun j => Fin (size j)) I ρ (fun j v => rowStep tm (input j) (R j v) q (v a)) := by
  have hs (y : Situation m State) :=
    situation_definable R hR input inputFormula hinput y a
  have hdone := hR id (.state none) a
  cases q with
  | state q =>
    exact (hdone.conj (.constant (q = none))).disj
      (.iEx fun y => (PolarityDefinable.constant ((tm.actionOf y).state = q)).conj (hs y))
  | out o =>
    exact (hdone.conj (hR id (.out o) a)).disj
      (.iEx fun y => .iEx fun o' =>
        (PolarityDefinable.constant (o'.push (tm.actionOf y).output = o)).conj
          ((hs y).conj (hR id (.out o') a)))
  | inPos =>
    exact (hdone.conj (hR id .inPos a)).disj
      (.iEx fun y => (hs y).conj
        (inputPrev_definable R hR input inputFormula hinput (tm.actionOf y).inputTape a))
  | head i sign =>
    exact (hdone.conj (hR id (.head i sign) a)).disj
      (.iEx fun y => (hs y).conj (headPrev_definable R hR i sign ((tm.actionOf y).workTapes i).2 a))
  | cell i sign s =>
    exact ((hR id (.cell i sign s) a).conj (hdone.disj (elsewhere_definable R hR i sign a))).disj
      (.iEx fun y => .iEx fun s' =>
        (PolarityDefinable.constant (((tm.actionOf y).workTapes i).1.getD s' = s)).conj
          ((hs y).conj ((hR id (.head i sign) a).conj (hR id (.cell i sign s') a))))

end GenericSynthesis

variable {L : Language} {ι : Type} (size : ι → ℕ)
  [∀ i, L.Structure (Fin (size i))] [∀ i, Fact (2 ≤ size i)]

private abbrev Candidate := (i : ι) × Set (Fin 3 → Fin (size i))

private abbrev BodyDefinable {α : Type} (sign : Bool)
    (P : ∀ j : Candidate size, (α → Fin (size j.1)) → Prop) : Prop :=
  PolarityDefinable (L := Ordered.language L) LFP.policy LFP.headMark sign
    (fun j : Candidate size => Fin (size j.1)) (fun _ => LFP.interpretation)
    (fun j => ScopedEnv.cons j.2 ScopedEnv.empty) P

variable {size} {m : ℕ} {State : Type} [Fintype State]

private theorem recursive_atom_definable {α : Type} (a b c : α) :
    BodyDefinable (L := L) size true (fun j v => ![v a, v b, v c] ∈ j.2) :=
  (PolarityDefinable.head_vars LFP.headMark (fun j : Candidate size => j.2)
    ![a, b, c]).congr fun _ v => by
    rw [show v ∘ ![a, b, c] = ![v a, v b, v c] from
      funext fun | 0 => rfl | 1 => rfl | 2 => rfl]

private theorem traceRow_definable {α : Type} (q : Tag m State) (t a : α) :
    BodyDefinable (L := L) size true (fun j v => traceRow j.2 (v t) q (v a)) :=
  PolarityDefinable.ex <| (numeral_definable true (tagIndex q) none).conj
    (recursive_atom_definable none (some t) (some a))

/-- The native tableau transformer has one syntactically positive defining body, uniform over
all input structures and candidate ternary relations. -/
theorem traceStep_polarityDefinable (tm : MultiTapeTM m Bool State) (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ i s (a : Fin (size i)),
      (inputFormula s).Realize ![a] ↔ inputAt (input i) a.val = s)
    {α : Type} (args : Fin 3 → α) :
    PolarityDefinable (L := Ordered.language L) LFP.policy LFP.headMark true
      (fun j : (i : ι) × Set (Fin 3 → Fin (size i)) => Fin (size j.1))
      (fun _ => LFP.interpretation) (fun j => ScopedEnv.cons j.2 ScopedEnv.empty)
      (fun j v => (v ∘ args) ∈ traceStep tm (input j.1) j.2) := by
  change BodyDefinable (L := L) size true _
  simp only [traceStep, OrderHom.coe_mk, Set.mem_ofPred_eq, Function.comp_apply]
  exact .iEx fun q => (numeral_definable true (tagIndex q) (args 0)).conj <|
    ((numeral_definable true 0 (args 1)).conj (initial_definable tm true q (args 2))).disj <|
      .ex <| (successor_definable true none (some (args 1))).conj
        (rowStep_definable (size := fun j : Candidate size => size j.1)
          tm (fun j => input j.1) inputFormula (fun j => hinput j.1)
          (fun j v => traceRow j.2 (v none))
          (fun f q b => traceRow_definable q (f none) b) q (some (args 2)))

/-- The native tableau least fixed point is uniformly FO(LFP)-definable. -/
theorem trace_lfp_definable (tm : MultiTapeTM m Bool State) (input : ι → List Bool)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (hinput : ∀ i s (a : Fin (size i)),
      (inputFormula s).Realize ![a] ↔ inputAt (input i) a.val = s)
    {α : Type} (args : Fin 3 → α) :
    Operator.Definable (L := Ordered.language L) LFP.policy
      (fun i => Fin (size i)) (fun _ => LFP.interpretation) (fun _ => ScopedEnv.empty)
      (fun i v => (v ∘ args) ∈ (traceStep tm (input i)).lfp) := by
  apply LFP.definable_lfp_vars (fun i _ => traceStep tm (input i)) args
  exact traceStep_polarityDefinable tm input inputFormula hinput Sum.inr

end Cslib.Complexity.ImmermanVardi.Tableau
