/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCases

/-!
# The packed step of the `4n - 9d` refuter

`pApplyStep` performs a step `StepChoice` of the refuter `applyStep`
(`Cslib.Circuits.Boolean.AffineDisperser4n`) on the packed state `PackedState`, dispatching to the
packed steps of `PackedStep`, `PackedAffineRep` and `PackedCases`. On a valid represented state, at
every step that `chooseStep?` takes, it represents `applyStep` (`Rep.pApplyStep`). This is the
packed version of `applyStep` for issue `#4322` (Milestone 4); the choice of the step is not
packed here, and no program and no running time is claimed.

The side conditions of the packed steps (names below `N`, constraints that are deleted being
constraints, the hypotheses of `Valid.step_pairInSystem_of` in Case 4, a fresh first argument in
pair creation, and the deleted constraints of Case 5a) are discharged from the facts of the chosen
step (`chooseStep?_stepFacts`) and validity. In Case 5a, `Hr ≠ .inl G`, `Hw' ≠ .inl G` and, when
`Hr = .inl K`, `Hw' ≠ .inl K` are `State.Valid.child_partner_ne_of_reads` and
`State.Valid.andOnPair_child_ne`, as in `State.Valid.step_andOnPair_of`, and `K ≠ G` is
`Valid.not_reads_self`. The fresh equation name of a move is assumed below `E`, as in
`Rep.applyStep_moveAffine`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.pApplyStep`: a refuter step on the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.StepArgsOK`: the arguments of a step are within range
  (names below `N`, equation names below `E`, and for a move a fresh equation name below `E`).

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.stepArgsOK`: on a valid represented state, the
  arguments of every step chosen by `chooseStep?` are within range.

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pApplyStep`: on a valid represented state, the packed
  step represents `applyStep` at every step chosen by `chooseStep?`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-- The refuter step `c` on the packed state. -/
@[expose] def pApplyStep (N E : ℕ) (P : PackedState) : StepChoice → PackedState
  | .deleteConstantGate J => pDeleteConstraint N P (.inl J)
  | .deleteDeadGate J => P.deleteGate N J 0 0
  | .deleteShortEqn e => pDeleteConstraint N P (.inr e)
  | .deleteUnitParam x e => pUnitDelete N E x e P
  | .moveAffine J => P.moveAffine N J (pFreshEqn N E P)
  | .degeneratePair p => pDegeneratePair N E p P
  | .partnersShareChild p => pPartnersShareChild N E p P
  | .pairInSystem p => pPairInSystem N E p P
  | .andOnPair G p => pAndOnPair N E G p P
  | .swapAuxIn G => pSwapAuxIn N E G P
  | .pairCreation G => pPairCreation N G P

/-- The arguments of the step `c` are within range: gate names and parameters below `N`,
equation names below `E`, and for a move the fresh equation name `pFreshEqn N E P` below `E`.
A step chosen by `chooseStep?` on a valid represented state satisfies them (`Rep.stepArgsOK`). -/
@[expose] def StepArgsOK (N E : ℕ) (P : PackedState) : StepChoice → Prop
  | .deleteConstantGate J => J < N
  | .deleteDeadGate J => J < N
  | .deleteShortEqn e => e < E
  | .deleteUnitParam x e => x < N ∧ e < E
  | .moveAffine J => J < N ∧ pFreshEqn N E P < E
  | .degeneratePair p => p < N
  | .partnersShareChild p => p < N
  | .pairInSystem p => p < N
  | .andOnPair G p => G < N ∧ p < N
  | .swapAuxIn G => G < N
  | .pairCreation G => G < N

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **Case 5a.** On a valid represented state, at a step `.andOnPair G p` with the facts of a
step chosen by `chooseStep?`, the packed Case 5a represents `applyStep`. -/
private theorem applyStep_andOnPair (h : Rep N E P S) (hS : S.Valid f) {G p : ℕ}
    (hc : StepFacts S (.andOnPair G p)) :
    Rep N E (pAndOnPair N E G p P) (applyStep S (.andOnPair G p)) := by
  obtain ⟨hG, hndeg, hnsh, -, hpw, hwpar, hGp, hGw, K, hKm, hKr, hfK⟩ := hc
  rw [h.pAndOnPair_eq hS hG p]
  simp only [applyStep]
  rcases hf : findPair S p with _ | pr
  · exact h
  obtain ⟨hprm, hprp⟩ := findPair_spec hf
  dsimp only
  rcases hl : getChildren S (pr.partner p) with _ | ⟨Hr, l⟩
  · exact h
  dsimp only
  have hHr : Hr ∈ S.children (pr.partner p) := mem_children_of_getChildren_eq_cons hl
  refine h.andOnPairStep hS hG hprm (h.lt_of_mem_params hwpar) (fun q hq => (findPair_spec hq).1)
    _ _ (elim_mem_of_mem_children hHr)
    (State.Valid.child_partner_ne_of_reads hS hnsh hprm hprp hG hGp hHr) ?_
  intro q hq hb
  obtain ⟨hqm, hqw⟩ := findPair_spec hq
  rw [hfK, Option.getD_some]
  refine ⟨hKm, fun he => hS.not_reads_self hKm (he ▸ hKr), fun hHK => ?_⟩
  rw [hq]
  dsimp only
  obtain ⟨H', l', hl', hH'⟩ :=
    exists_getChildren_cons_of_paired hndeg ⟨q, hqm, q.contains_partner hqw⟩
  rw [hl', List.headD_cons]
  obtain ⟨hH'G, hH'K⟩ :=
    State.Valid.andOnPair_child_ne hS hnsh hG hprm hqm hprp hqw hpw hGp hGw hKr hH'
  exact ⟨elim_mem_of_mem_children hH', hH'G, hH'K (hHK ▸ hHr)⟩

/-- On a valid represented state, the arguments of every step `c` chosen by `chooseStep?` are
within range, when the fresh equation name of `S` is below `E` (used only by a move). -/
theorem stepArgsOK (h : Rep N E P S) (hS : S.Valid f) {c : StepChoice}
    (hc : chooseStep? S = some c) (hE : S.freshEqn < E) : StepArgsOK N E P c := by
  have heq : ∀ {e}, e ∈ S.eqns → e < E := fun he => Finset.mem_range.1 (h.eqns he)
  have hfacts := chooseStep?_stepFacts hS hc
  cases c with
  | deleteConstantGate J => exact h.lt_of_mem_gates hfacts
  | deleteDeadGate J => exact h.lt_of_mem_gates hfacts
  | deleteShortEqn e => exact heq hfacts
  | deleteUnitParam x e => exact And.intro (h.lt_of_mem_params hfacts.1) (heq hfacts.2)
  | moveAffine J => exact And.intro (h.lt_of_mem_gates hfacts) (h.pFreshEqn_eq ▸ hE)
  | degeneratePair p => exact h.lt_of_mem_params (hS.mem_params_of_paired hfacts)
  | partnersShareChild p => exact h.lt_of_mem_params (hS.mem_params_of_paired hfacts)
  | pairInSystem p => exact h.lt_of_mem_params (hS.mem_params_of_paired hfacts.1)
  | andOnPair G p =>
    exact And.intro (h.lt_of_mem_gates hfacts.1)
      (h.lt_of_mem_params (hS.mem_params_of_paired hfacts.2.2.2.1))
  | swapAuxIn G => exact h.lt_of_mem_gates hfacts
  | pairCreation G => exact h.lt_of_mem_gates hfacts.1

/-- **The packed step.** On a valid represented state, at every step `c` chosen by
`chooseStep?`, `pApplyStep` represents `applyStep S c`, when the fresh equation name of `S` is
below `E` (used only by a move). The ranges of the arguments are those of `Rep.stepArgsOK`. -/
theorem pApplyStep (h : Rep N E P S) (hS : S.Valid f) {c : StepChoice}
    (hc : chooseStep? S = some c) (hE : S.freshEqn < E) :
    Rep N E (Refuter4n.pApplyStep N E P c) (applyStep S c) := by
  have hB := h.bounded hS
  have hok := h.stepArgsOK hS hc hE
  have hfacts := chooseStep?_stepFacts hS hc
  cases c with
  | deleteConstantGate J => exact h.applyStep_deleteConstantGate hB hfacts
  | deleteDeadGate J => exact h.applyStep_deleteDeadGate hB hfacts
  | deleteShortEqn e => exact h.applyStep_deleteShortEqn hB hfacts
  | deleteUnitParam x e => exact h.applyStep_deleteUnitParam hS hok.1 e
  | moveAffine J => exact h.applyStep_moveAffine hfacts hE
  | degeneratePair p => exact h.applyStep_degeneratePair hS hok
  | partnersShareChild p => exact h.applyStep_partnersShareChild hS hok
  | pairInSystem p =>
    exact h.applyStep_pairInSystem hS hfacts.2.1 hfacts.2.2.1 hok hfacts.2.2.2
  | andOnPair G p => exact h.applyStep_andOnPair hS hfacts
  | swapAuxIn G => exact h.applyStep_swapAuxIn hS hfacts
  | pairCreation G =>
    -- the first argument of the gate is unpaired, so it is the first member of no pair
    exact h.applyStep_pairCreation hB hfacts.1 fun t ht pr hpr hfst =>
      (State.mem_unpaired.1 (hfacts.2 t (Or.inl ht))).2 ⟨pr, hpr, Or.inl hfst⟩

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
