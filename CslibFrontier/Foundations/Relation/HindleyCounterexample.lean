/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination

/-!
# Hindley's counterexample to Newman's lemma without termination

This module defines the standard four-element abstract rewriting system
`leftNF ← leftLoop ⇄ rightLoop → rightNF` (`HindleyFour`, `HindleyStep`) and proves that it is
locally confluent yet neither confluent nor terminating. Thus the termination hypothesis in
Newman's lemma (`Relation.LocallyConfluent.terminating_toConfluent`) cannot be dropped.

## Main definitions

* `Cslib.ForMathlib.Relation.HindleyFour`: carrier of the four-element rewriting system.
* `Cslib.ForMathlib.Relation.HindleyStep`: single-step relation
  `leftNF ← leftLoop ⇄ rightLoop → rightNF`.

## Main results

* `Cslib.ForMathlib.Relation.hindleyStep_locallyConfluent`: `HindleyStep` is locally confluent.
* `Cslib.ForMathlib.Relation.hindleyStep_not_confluent`: `HindleyStep` is not confluent.
* `Cslib.ForMathlib.Relation.hindleyStep_not_terminating`: `HindleyStep` is not terminating.

## References

* [Baader1998]
-/

public section

assert_not_exists Real

open Relation

namespace Cslib.ForMathlib.Relation

/-- Carrier of the four-element rewriting system `leftNF ← leftLoop ⇄ rightLoop → rightNF`. -/
inductive HindleyFour : Type where
  /-- Left normal form, reachable from `leftLoop`. -/
  | leftNF
  /-- Left state of the two-cycle. -/
  | leftLoop
  /-- Right state of the two-cycle. -/
  | rightLoop
  /-- Right normal form, reachable from `rightLoop`. -/
  | rightNF
  deriving DecidableEq, Repr

/-- Single-step relation for the four-element system `leftNF ← leftLoop ⇄ rightLoop → rightNF`. -/
inductive HindleyStep : HindleyFour → HindleyFour → Prop where
  /-- Exit the cycle on the left to `leftNF`. -/
  | leftExit : HindleyStep .leftLoop .leftNF
  /-- Step across the cycle from `leftLoop` to `rightLoop`. -/
  | leftToRight : HindleyStep .leftLoop .rightLoop
  /-- Step across the cycle from `rightLoop` to `leftLoop`. -/
  | rightToLeft : HindleyStep .rightLoop .leftLoop
  /-- Exit the cycle on the right to `rightNF`. -/
  | rightExit : HindleyStep .rightLoop .rightNF

private theorem rightLoop_to_leftNF : ReflTransGen HindleyStep .rightLoop .leftNF :=
  .head .rightToLeft (.single .leftExit)

private theorem leftLoop_to_rightNF : ReflTransGen HindleyStep .leftLoop .rightNF :=
  .head .leftToRight (.single .rightExit)

private theorem normal_leftNF : Normal HindleyStep .leftNF := by
  rintro ⟨_, h⟩
  cases h

private theorem normal_rightNF : Normal HindleyStep .rightNF := by
  rintro ⟨_, h⟩
  cases h

/-- `HindleyStep` is locally confluent: every pair of one-step divergences joins. -/
theorem hindleyStep_locallyConfluent : LocallyConfluent HindleyStep := by
  intro a b c hab hac
  cases hab <;> cases hac
  · exact ⟨.leftNF, .refl, .refl⟩
  · exact ⟨.leftNF, .refl, rightLoop_to_leftNF⟩
  · exact ⟨.leftNF, rightLoop_to_leftNF, .refl⟩
  · exact ⟨.rightLoop, .refl, .refl⟩
  · exact ⟨.leftLoop, .refl, .refl⟩
  · exact ⟨.rightNF, leftLoop_to_rightNF, .refl⟩
  · exact ⟨.rightNF, .refl, leftLoop_to_rightNF⟩
  · exact ⟨.rightNF, .refl, .refl⟩

/-- `HindleyStep` is not confluent because `leftLoop` reaches both distinct normal forms
`leftNF` and `rightNF`. -/
theorem hindleyStep_not_confluent : ¬ Confluent HindleyStep := by
  intro hconf
  obtain ⟨d, hld, hrd⟩ := hconf (.single .leftExit) leftLoop_to_rightNF
  have hl : HindleyFour.leftNF = d := normal_leftNF.reflTransGen_eq hld
  have hr : HindleyFour.rightNF = d := normal_rightNF.reflTransGen_eq hrd
  cases hl.trans hr.symm

/-- `HindleyStep` is not terminating. -/
theorem hindleyStep_not_terminating : ¬ Terminating HindleyStep := fun ht =>
  hindleyStep_not_confluent (hindleyStep_locallyConfluent.terminating_toConfluent ht)

end Cslib.ForMathlib.Relation
