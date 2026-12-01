/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.Amplification.Iteration
public import CslibFrontier.Computability.PCP.Amplification.Arithmetic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# A concrete executable gap amplifier

Use the certified arithmetic expander, complete constructive enumerations, and fixed numerical
parameters to iterate the normalized amplification round. The program has no unimplemented
expander or enumeration premise. Its asymptotic polynomial-time certificate charges the complete
encoded tables, while its enormous fixed parameters prevent practical execution.

## Main definitions

* `Cslib.PCP.Encoded.Graph.arithmeticAmplify`: logarithmically many concrete amplification rounds.

## Main results

* `Cslib.PCP.Encoded.Graph.isPolyTime_arithmeticAmplify`: the complete construction certificate.
* `Cslib.PCP.Encoded.Graph.satisfiable_arithmeticAmplify_iff`: preservation of satisfiability.
* `Cslib.PCP.Encoded.Graph.gap_le_unsatVal_arithmeticAmplify`: an unconditional fixed soundness gap.
* `Cslib.PCP.Encoded.Graph.exists_edge_bound_arithmeticAmplify`: polynomial edge growth.
* `Cslib.PCP.Encoded.Graph.exists_arithmeticAmplification_of_gap_budget`: amplification with
  fewer rounds when the input already has a suitable gap.
* `Cslib.PCP.Encoded.Graph.exists_nearLinear_arithmeticAmplification_of_gap_budget`: preservation
  of a linear-times-polylogarithmic edge bound for a polylogarithmic gap budget.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
-/

@[expose] public section

namespace Cslib.PCP.Encoded.Graph

open Cslib.PCP.HadamardTester Turing.MultiTapeTM
open ConstraintGraph.Amplification.Arithmetic

local notation "Constraint" => (SelectedAlphabet → SelectedAlphabet → Bool)
local notation "Label" => RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Concrete enumeration of the arithmetic expander's fixed field. -/
local instance instFinEnumZMod257 : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

attribute [local instance] HadamardTester.instFinEnumBool
  Cslib.PCP.HadamardTester.Rand.finEnum SelectedComposeSlot.finEnum

/-- Complete normalized rounds with fixed arithmetic expanders and fixed numerical parameters. -/
@[irreducible]
def arithmeticAmplify (g : Graph Constraint) : Graph Constraint :=
  amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength killRate
    (Nat.clog 2 g.edges.length) g

/-- The full schedule multiplies the edge count by a polynomial in that count. -/
theorem exists_edge_bound_arithmeticAmplify :
    ∃ C d : ℕ, ∀ g : Graph Constraint,
      g.arithmeticAmplify.edges.length ≤ C * (g.edges.length + 1) ^ d := by
  let a := amplifyEdgeFactor SelectedAlphabet Label walkLength killRate
  let d := Nat.clog 2 a
  refine ⟨2 ^ d, d + 1, fun g => ?_⟩
  have ha : g.arithmeticAmplify.edges.length =
      a ^ Nat.clog 2 g.edges.length * g.edges.length := by
    unfold arithmeticAmplify
    exact length_edges_amplifyIter _ _ _ _ _ _
  rw [ha]
  exact (Nat.pow_clog_mul_le (by decide : 1 < 2) a g.edges.length).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

private theorem isPolyTime_arithmeticRounds {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {rounds : Input → ℕ}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hrounds : ComputableInPolyTime rounds input encUnary)
    (hrounds_le : ∀ x, rounds x ≤ Nat.clog 2 (graph x).edges.length) :
    ComputableInPolyTime (fun x => amplifyIter (fun _ _ => true)
      RotationMap.arithmeticExpanderRotate walkLength killRate (rounds x) (graph x))
      input (encoding encConstraintTable) :=
  isPolyTime_amplifyIter hgraph hwellFormed hrounds hrounds_le RotationMap.arithmeticExpander
    RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
    (RotationMap.polytime_arithmeticExpanderRotate (encFinEnum Label)) (fun _ _ => true)
    walkLength killRate

/-- The concrete amplifier is polynomial-time in any efficiently computed well-formed input. -/
@[fun_prop]
theorem isPolyTime_arithmeticAmplify {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed) :
    ComputableInPolyTime (fun x => arithmeticAmplify (graph x))
      input (encoding encConstraintTable) := by
  unfold arithmeticAmplify
  exact isPolyTime_arithmeticRounds hgraph hwellFormed (by fun_prop) (fun _ => le_rfl)

/-- Valid endpoint indices are preserved, including when the program performs no rounds. -/
theorem wellFormed_arithmeticAmplify {g : Graph Constraint} (hg : g.WellFormed) :
    g.arithmeticAmplify.WellFormed := by
  unfold arithmeticAmplify amplifyIter
  cases Nat.clog 2 g.edges.length with
  | zero => exact hg
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact wellFormed_amplify _ id (fun _ _ => true) RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
      walkLength killRate

/- The round's statements count labels with the `Fintype` instance of their enumeration. The
arithmetic constants use the structural instance, so they are transferred by `convert` and
`Nat.card`; both instances give the same values. -/

private noncomputable abbrev arithmeticSpectralBound : ℝ := 1 - 9 / (400 * 257 ^ 16)

private theorem arithmeticRounds_spectralBound (labels : Fintype Label) :
    letI := labels
    (∀ n, (RotationMap.arithmeticExpander n).spectralExpansion ≤ arithmeticSpectralBound) ∧
      arithmeticSpectralBound < 1 :=
  ⟨fun n => by convert RotationMap.spectralExpansion_arithmeticExpander_le n using 2,
    by norm_num [arithmeticSpectralBound]⟩

private theorem satisfiable_arithmeticRounds_iff (k : ℕ) (g : Graph Constraint) :
    ((amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength killRate
      k g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable :=
  satisfiable_amplifyIter_iff (fun _ _ => true) RotationMap.arithmeticExpander
    RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
    walkLength killRate arithmeticSpectralBound
    (arithmeticRounds_spectralBound FinEnum.instFintype).1
    (arithmeticRounds_spectralBound FinEnum.instFintype).2
    one_le_walkLength two_le_killRate k g

/-- The fully specified arithmetic construction preserves satisfiability. -/
theorem satisfiable_arithmeticAmplify_iff (g : Graph Constraint) :
    (g.arithmeticAmplify.toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  unfold arithmeticAmplify
  exact satisfiable_arithmeticRounds_iff _ g

private theorem min_le_unsatVal_arithmeticRounds (k : ℕ) (g : Graph Constraint) :
    min (2 ^ k * (g.toGraph id).unsatVal) gap ≤
      ((amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength killRate
        k g).toGraph id).unsatVal :=
  min_le_unsatVal_amplifyIter (fun _ _ => true) RotationMap.arithmeticExpander
    RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
    walkLength killRate arithmeticSpectralBound
    (arithmeticRounds_spectralBound FinEnum.instFintype).1
    (arithmeticRounds_spectralBound FinEnum.instFintype).2
    two_le_killRate walkLength_eq gap_pos.le
    (by simpa only [Fintype.card_eq_nat_card] using gain) k g

/-- Every unsatisfiable graph reaches the fixed positive gap after logarithmically many rounds. -/
theorem gap_le_unsatVal_arithmeticAmplify {g : Graph Constraint}
    (hunsat : ¬ (g.toGraph id).Satisfiable) :
    gap ≤ (g.arithmeticAmplify.toGraph id).unsatVal := by
  unfold arithmeticAmplify
  exact (g.toGraph id).gap_le_of_min_two_pow_mul_le gap_le_one hunsat
    (by simpa only [Fintype.card_fin] using Nat.le_pow_clog (by decide : 1 < 2) g.edges.length)
    (min_le_unsatVal_arithmeticRounds _ g)

/-- Amplification step for the nearly linear PCP construction. A graph with unsatisfiability
value `u` reaches the fixed gap when its supplied budget `b` satisfies `gap ≤ b * u`. The program
takes the smaller of the ceiling logs of the budget and edge count. For fixed factor `a`, the
output has at most `a ^ ⌈log₂ b⌉` times as many edges. A polylogarithmic budget thus lets
the amplification preserve a nearly linear edge bound. -/
theorem exists_arithmeticAmplification_of_gap_budget {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {budget : Input → ℕ}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hbudget : ComputableInPolyTime budget input encUnary) :
    ∃ (f : Input → Graph Constraint) (a : ℕ),
      ComputableInPolyTime f input (encoding encConstraintTable) ∧
      (∀ x, ((f x).toGraph id).Satisfiable ↔ ((graph x).toGraph id).Satisfiable) ∧
      (∀ x, gap ≤ (budget x : ℝ) * ((graph x).toGraph id).unsatVal →
        gap ≤ ((f x).toGraph id).unsatVal) ∧
      ∀ x, (f x).edges.length ≤ a ^ Nat.clog 2 (budget x) * (graph x).edges.length := by
  let rounds x := min (Nat.clog 2 (budget x)) (Nat.clog 2 (graph x).edges.length)
  let factor := amplifyEdgeFactor SelectedAlphabet Label walkLength killRate
  let f x := amplifyIter (fun _ _ => true) RotationMap.arithmeticExpanderRotate walkLength
    killRate (rounds x) (graph x)
  refine ⟨f, max factor 1, ?_, fun x => satisfiable_arithmeticRounds_iff _ (graph x), ?_, ?_⟩
  · have hrounds : ComputableInPolyTime rounds input encUnary := by
      unfold rounds
      exact ComputableInPolyTime.unary_min' (by fun_prop) (by fun_prop)
    exact isPolyTime_arithmeticRounds hgraph hwellFormed hrounds (fun _ => min_le_right _ _)
  · intro x h
    rcases le_total (Nat.clog 2 (budget x)) (Nat.clog 2 (graph x).edges.length) with hle | hle
    · have hb : (budget x : ℝ) ≤ 2 ^ rounds x := by
        rw [show rounds x = Nat.clog 2 (budget x) from min_eq_left hle]
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (budget x)
      exact (le_min (h.trans (mul_le_mul_of_nonneg_right hb
        ((graph x).toGraph id).unsatVal_nonneg)) le_rfl).trans
        (min_le_unsatVal_arithmeticRounds (rounds x) (graph x))
    · have hunsat : ¬ ((graph x).toGraph id).Satisfiable := by
        intro hs
        rw [((graph x).toGraph id).unsatVal_eq_zero_iff.mpr hs, mul_zero] at h
        exact gap_pos.not_ge h
      have hf : f x = (graph x).arithmeticAmplify := by
        unfold f arithmeticAmplify
        rw [show rounds x = Nat.clog 2 (graph x).edges.length from min_eq_right hle]
      rw [hf]
      exact gap_le_unsatVal_arithmeticAmplify hunsat
  · intro x
    rw [show (f x).edges.length = factor ^ rounds x * (graph x).edges.length from
      length_edges_amplifyIter _ _ _ _ _ _]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_left factor 1) _).trans
      (Nat.pow_le_pow_right (le_max_right factor 1) (min_le_left _ _)))

/-- If the starting graph has nearly linear edge count and its gap budget is polylogarithmic in
the same size measure, amplification preserves a nearly linear edge count. The SAT-to-starting
graph construction is supplied by the caller. -/
theorem exists_nearLinear_arithmeticAmplification_of_gap_budget
    {Input : Type} {input : Input ↪ List Bool} {graph : Input → Graph Constraint}
    {budget size : Input → ℕ} {A B a b : ℕ}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hbudgetSize : ∀ x, budget x ≤ B * ((size x).size + 1) ^ b)
    (hgraphSize : ∀ x, (graph x).edges.length ≤ A * (size x + 1) * ((size x).size + 1) ^ a) :
    ∃ (f : Input → Graph Constraint) (C d : ℕ),
      ComputableInPolyTime f input (encoding encConstraintTable) ∧
      (∀ x, ((f x).toGraph id).Satisfiable ↔ ((graph x).toGraph id).Satisfiable) ∧
      (∀ x, gap ≤ (budget x : ℝ) * ((graph x).toGraph id).unsatVal →
        gap ≤ ((f x).toGraph id).unsatVal) ∧
      ∀ x, (f x).edges.length ≤ C * (size x + 1) * ((size x).size + 1) ^ d := by
  obtain ⟨f, factor, hf, hsat, hgap, hsize⟩ :=
    exists_arithmeticAmplification_of_gap_budget hgraph hwellFormed hbudget
  let k := Nat.clog 2 (max factor 1)
  let K := 2 ^ k * (B + 1) ^ k
  refine ⟨f, K * A, b * k + a, hf, hsat, hgap, fun x => ?_⟩
  let L := (size x).size + 1
  have hmul : factor ^ Nat.clog 2 (budget x) ≤ K * L ^ (b * k) := by
    have hL : 1 ≤ L ^ b := Nat.one_le_pow _ _ (Nat.le_add_left _ _)
    have hb1 : budget x + 1 ≤ (B + 1) * L ^ b := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add (hbudgetSize x) hL
    have hcr : factor ^ Nat.clog 2 (budget x) ≤ 2 ^ k * (budget x + 1) ^ k := by
      calc _ ≤ max factor 1 ^ Nat.clog 2 (budget x) := Nat.pow_le_pow_left (le_max_left _ _) _
        _ ≤ max factor 1 ^ Nat.clog 2 (budget x + 1) :=
          Nat.pow_le_pow_right (Nat.zero_lt_one.trans_le (le_max_right _ _))
            (Nat.clog_mono_right _ (Nat.le_succ _))
        _ ≤ _ := Nat.pow_clog_le_pow_clog_mul_pow_clog Nat.one_lt_two _ (Nat.succ_ne_zero _)
    exact hcr.trans <| (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb1 k)).trans_eq
      (by rw [mul_pow, Nat.pow_mul]; exact (Nat.mul_assoc _ _ _).symm)
  calc (f x).edges.length ≤ (factor ^ Nat.clog 2 (budget x)) * (graph x).edges.length := hsize x
    _ ≤ (K * L ^ (b * k)) * (A * (size x + 1) * L ^ a) := Nat.mul_le_mul hmul (hgraphSize x)
    _ = K * A * (size x + 1) * L ^ (b * k + a) := by rw [pow_add]; ring

end Cslib.PCP.Encoded.Graph
