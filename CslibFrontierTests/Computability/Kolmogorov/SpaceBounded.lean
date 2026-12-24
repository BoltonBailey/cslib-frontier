/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Kolmogorov.SpaceBounded

/-!
# Tests for space-bounded and conditional space-bounded Kolmogorov complexity

Representative `module` client checking computable decidability, zero-step and zero-space
boundaries, antitonicity, additive convergence to plain complexity, two-sided linear-space
invariance against fixed binary multi-tape Turing machines, incompressibility across all space
budgets, exact membership and cardinality bounds for `condSpaceTargetSet`, and negative witnesses
rejecting non-binary-alphabet and over-budget zero-work-tape descriptions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Kolmogorov.SpaceBounded

open Cslib.Encoding Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing Turing.MultiTapeTM.Universal

/-- Computable decidability of the space-bounded threshold predicates. -/
example (s k : ℕ) (x y : List Bool) : Bool :=
  decide (spaceBounded s x ≤ k) && decide (condSpaceBounded s x y ≤ k)

/-- Zero-step boundary: `universalTMRunForSpace s p 0` always returns `none`. -/
example (s : ℕ) (p : List Bool) : universalTMRunForSpace s p 0 = none :=
  universalTMRunForSpace_zero s p

/-- Positive witness at the `s = 0` space boundary: `idDesc` outputs `[true, false]` in `3` steps
within budget `0`. -/
example : [true, false] ∈ universalTMRunForSpace 0 (delimit (eDesc idDesc) ++ [true, false]) 3 :=
  mem_universalTMRunForSpace_zero_idDesc [true, false]

/-- Finiteness and antitonicity at the `s = 0` space boundary. -/
example (s : ℕ) (x : List Bool) :
    plain x ≤ spaceBounded s x ∧ spaceBounded s x ≤ spaceBounded 0 x ∧ spaceBounded 0 x ≠ ⊤ :=
  ⟨plain_le_spaceBounded s x, spaceBounded_antitone x (Nat.zero_le s), spaceBounded_ne_top 0 x⟩

/-- Two-sided linear-space invariance: a single fixed finite-state binary multi-tape Turing machine
simulates `spaceBounded` (and its conditional twin simulates `condSpaceBounded`) within linear
physical space `O(s + 1)`. -/
example :
    (∃ (K : ℕ) (S : Type) (_ : Finite S) (U : MultiTapeTM K Bool S) (c : ℕ),
      ∀ (s : ℕ) (x : List Bool),
        (ofMultiTapeTMInSpace U (c * (s + 1))).ecomplexity x ≤ spaceBounded s x) ∧
    (∃ (K : ℕ) (S : Type) (_ : Finite S) (U : MultiTapeTM K Bool S) (c : ℕ),
      ∀ (s : ℕ) (x y : List Bool),
        (condOfMultiTapeTMInSpace U (c * (s + 1)) y).ecomplexity x ≤
          condSpaceBounded s x y + 1) :=
  ⟨exists_fixed_universalTM_spaceBounded_le, exists_fixed_universalTM_condSpaceBounded_le⟩

/-- Large-space infimum agrees with plain unconditional and conditional complexity up to an
additive constant. -/
example :
    (∃ c : ℕ, ∀ x : List Bool, (⨅ s : ℕ, spaceBounded s x) ≤ plain x + c) ∧
    (∃ c : ℕ, ∀ x y : List Bool, (⨅ s : ℕ, condSpaceBounded s x y) ≤ condPlain x y + c) :=
  ⟨exists_iInf_spaceBounded_le_plain_add, exists_iInf_condSpaceBounded_le_condPlain_add⟩

/-- Concrete 1-tape description writing non-binary work-tape symbol `2` and halting in 1 step with
output `[true]`. -/
private def nonBinaryDesc : Desc :=
  ⟨1, 0, [(⟨0, none, [none]⟩, ⟨0, [(some (some 2), 0)], some 1, none⟩)]⟩

/-- Negative witness (non-binary alphabet rejection): `nonBinaryDesc` halts in 1 step under
unbounded `universalTMRunFor`, yet `universalTMRunForSpace` rejects it at every space budget `s`
and step count `t`. -/
example :
    let p := delimit (eDesc nonBinaryDesc)
    [true] ∈ universalTMRunFor p 1 ∧ ∀ s t : ℕ, universalTMRunForSpace s p t = none := by
  dsimp only
  refine ⟨mem_universalTMRunFor_iff.mpr ⟨[1], ?_, rfl⟩, fun s t => ?_⟩
  · have hdrop : dropDelimited (delimit (eDesc nonBinaryDesc)) = [] := by
      simpa using dropDelimited_delimit_append (eDesc nonBinaryDesc) []
    rw [undelimit_delimit, decodeDesc_eDesc, hdrop]
    rfl
  · rw [Option.eq_none_iff_forall_ne_some]
    intro x hx
    have hbin := (spaceBudgetOk_eq_true_iff.mp (mem_universalTMRunForSpace_iff.mp hx).1).2.1
    rw [undelimit_delimit, decodeDesc_eDesc] at hbin
    exact absurd hbin (by decide)

/-- Concrete binary zero-work-tape description whose encoded description exceeds `idDesc`. -/
private def overBudgetZeroSpaceDesc : Desc :=
  ⟨0, idSpaceOverhead, []⟩

/-- Negative witness (zero-work-tape finite-control budget boundary): `overBudgetZeroSpaceDesc` is a
binary zero-work-tape description halting in 1 step under `universalTMRunFor`, yet it is rejected
at space budget `s = 0` for every step count `t`. -/
example :
    let p := delimit (eDesc overBudgetZeroSpaceDesc)
    [] ∈ universalTMRunFor p 1 ∧ ∀ t : ℕ, universalTMRunForSpace 0 p t = none := by
  dsimp only
  refine ⟨mem_universalTMRunFor_iff.mpr ⟨[], ?_, rfl⟩, fun t => ?_⟩
  · have hdrop : dropDelimited (delimit (eDesc overBudgetZeroSpaceDesc)) = [] := by
      simpa using dropDelimited_delimit_append (eDesc overBudgetZeroSpaceDesc) []
    rw [undelimit_delimit, decodeDesc_eDesc, hdrop]
    rfl
  · rw [Option.eq_none_iff_forall_ne_some]
    intro x hx
    have hbd := (spaceBudgetOk_eq_true_iff.mp (mem_universalTMRunForSpace_iff.mp hx).1).2.2
    rw [undelimit_delimit, decodeDesc_eDesc] at hbd
    have hq : idSpaceOverhead ≤ descLen overBudgetZeroSpaceDesc :=
      q₀_le overBudgetZeroSpaceDesc
    have hmul : descLen overBudgetZeroSpaceDesc + 1 ≤
        (descLen overBudgetZeroSpaceDesc + 1) *
          (simSpace overBudgetZeroSpaceDesc
            ((dropDelimited (delimit (eDesc overBudgetZeroSpaceDesc))).map eBit) t + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

/-- Unconditional incompressibility at length `8` across all space budgets simultaneously. -/
example : ∃ x : List Bool, x.length = 8 ∧ ∀ s : ℕ, (8 : ℕ∞) ≤ spaceBounded s x :=
  exists_length_eq_forall_le_spaceBounded 8

/-- Every 8-bit length admits a string incompressible at all space budgets simultaneously, and
hence excluded from `condSpaceTargetSet s 7 y 8` for every space budget `s`. -/
example (y : List Bool) :
    ∃ x : Cslib.BitString 8, ∀ s : ℕ, x ∉ condSpaceTargetSet s 7 y 8 := by
  obtain ⟨l, hl, hincomp⟩ := exists_length_eq_forall_le_condSpaceBounded y 8
  let x : Cslib.BitString 8 := fun i => l.get (i.cast hl.symm)
  refine ⟨x, fun s hmem => ?_⟩
  have hof : List.ofFn x = l :=
    List.ext_getElem (by simp [hl]) fun i h1 _ => by
      simp only [List.getElem_ofFn, x]
      simp
  have hle : condSpaceBounded s l y ≤ (7 : ℕ) := hof ▸ mem_condSpaceTargetSet_iff.mp hmem
  have h8 : ((8 : ℕ) : ℕ∞) ≤ (7 : ℕ) := (hincomp s).trans hle
  exact absurd (WithTop.coe_le_coe.mp h8) (by decide)

/-- Target-set cardinality is strictly below `2 ^ (k + 1)`. -/
example (s : ℕ) (y : List Bool) : (condSpaceTargetSet s 3 y 5).card < 16 :=
  card_condSpaceTargetSet_lt s 3 y 5

end CslibFrontierTests.Computability.Kolmogorov.SpaceBounded
