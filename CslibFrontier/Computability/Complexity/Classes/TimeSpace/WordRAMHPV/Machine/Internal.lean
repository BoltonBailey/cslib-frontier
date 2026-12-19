/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.IterateUntil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Shared cross-submodule helpers for `WordRAMHPV.Machine`

Provides the multi-submodule helpers used across `Machine.Base`, `Machine.Oracle`, `Machine.TryC`,
and `Machine.Body`:

* `Cslib.WordRAM.HPV.Internal.runUntil` and its unfolding/space lemmas (`exists_done_of_wf`,
  `runUntil_of_not_done`, `runUntil_term`, `runUntil_inSpace`) shared by `baseAdvRun` and
  `oracleScanRun`.
* `Cslib.WordRAM.HPV.Internal.stepAdvanceTMMin_inSpace`.
* Shared `hpvBody` input/output encodings, named accessors (avoiding positional projection chains),
  context coverage `hpvBodyRegCov`, and `tryC1Start_inSpace`.
-/

public section

namespace Cslib.WordRAM.HPV.Internal

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Well-founded `iterateUntil` runner -/

/-- Any step function strictly decreasing a well-founded relation whenever `done st = false` reaches
a `done` state in finitely many steps. -/
theorem exists_done_of_wf {S : Type*} {step : S → S} {done : S → Bool} {r : S → S → Prop}
    (hr : WellFounded r) (hstep : ∀ st, done st = false → r (step st) st) (st : S) :
    ∃ n, done (step^[n] st) = true := by
  induction st using hr.induction with
  | h st ih =>
    cases hd : done st with
    | true => exact ⟨0, hd⟩
    | false =>
      obtain ⟨n, hn⟩ := ih (step st) (hstep st hd)
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Iterate `step` until the first state satisfying `done`. -/
noncomputable def runUntil {S : Type*} (step : S → S) (done : S → Bool)
    (h : ∀ st, ∃ n, done (step^[n] st) = true) (st : S) : S :=
  step^[Nat.find (h st)] st

private theorem runUntil_of_done {S : Type*} {step : S → S} {done : S → Bool}
    {h : ∀ st, ∃ n, done (step^[n] st) = true} {st : S} (hd : done st = true) :
    runUntil step done h st = st := by
  unfold runUntil
  rw [Nat.eq_zero_of_le_zero (Nat.find_min' (h st) hd)]
  rfl

/-- `runUntil` advances one step on a state not yet satisfying `done`. -/
theorem runUntil_of_not_done {S : Type*} {step : S → S} {done : S → Bool}
    {h : ∀ st, ∃ n, done (step^[n] st) = true} {st : S} (hd : done st = false) :
    runUntil step done h st = runUntil step done h (step st) := by
  unfold runUntil
  have hspec := Nat.find_spec (h st)
  cases hn : Nat.find (h st) with
  | zero =>
    rw [hn] at hspec
    exact absurd (hd.symm.trans hspec) Bool.false_ne_true
  | succ m =>
    rw [Function.iterate_succ_apply]
    have hspec' : done (step^[m] (step st)) = true := by
      rwa [hn, Function.iterate_succ_apply] at hspec
    have hmin' : ∀ j < m, ¬ done (step^[j] (step st)) = true := fun j hj => by
      have hm := Nat.find_min (h st) (show j + 1 < Nat.find (h st) by omega)
      rwa [Function.iterate_succ_apply] at hm
    have hfind : Nat.find (h (step st)) = m := (Nat.find_eq_iff (h (step st))).mpr ⟨hspec', hmin'⟩
    rw [hfind]

/-- One-step termination of `runUntil` when `step st` satisfies `done`. -/
theorem runUntil_term {S : Type*} {step : S → S} {done : S → Bool}
    {h : ∀ st, ∃ n, done (step^[n] st) = true} {st : S}
    (hd0 : done st = false) (hd1 : done (step st) = true) :
    runUntil step done h st = step st :=
  (runUntil_of_not_done hd0).trans (runUntil_of_done hd1)

/-- Space certificate for `runUntil` with linear-space `step` and `done`. -/
theorem runUntil_inSpace {α S : Type} {encIn : α ↪ List Bool} {encS : S ↪ List Bool}
    {init : α → S} {step : S → S} {done : S → Bool} {Si B : α → ℕ}
    (h : ∀ st, ∃ n, done (step^[n] st) = true)
    (hinit : ComputableInSpaceWithOutput init encIn encS Si)
    (hstep : ComputableInSpaceWithOutput step encS encS fun st => (encS st).length)
    (hdone : ComputableInSpaceWithOutput done encS encBool fun st => (encS st).length)
    (hstate : ∀ q j, j ≤ Nat.find (h (init q)) → (encS (step^[j] (init q))).length ≤ B q) :
    ComputableInSpaceWithOutput (fun q => runUntil step done h (init q)) encIn encS
      fun q => Si q + (B q + B q) + B q := by
  have hstep_le (q : α) (j : ℕ) (hj : j ≤ Nat.find (h (init q))) :
      (encS (step^[j] (init q))).length + (encS (step^[j] (init q))).length ≤ B q + B q :=
    Nat.add_le_add (hstate q j hj) (hstate q j hj)
  exact iterateUntil hinit hstep hdone
    (fun q => Nat.find_spec (h (init q)))
    (fun q j hj => Bool.eq_false_iff.mpr (Nat.find_min (h (init q)) hj))
    hstep_le
    hstate

/-! ### Shared `stepAdvanceTMMin_inSpace` -/

/-- `stepAdvanceTMMin p` is computable in linear space for any `LinearSpaceBasis B`. -/
theorem stepAdvanceTMMin_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r : ℕ}
    (p : Program B r) :
    ComputableInSpaceWithOutput (stepAdvanceTMMin p)
      (encProd (encProd encNat encNat) (encProd encTMCPU encNat)) (encProd encTMCPU encWriteInfo)
      fun q => (encProd (encProd encNat encNat) (encProd encTMCPU encNat) q).length := by
  let encIn := encProd (encProd encNat encNat) (encProd encTMCPU encNat)
  have _ : ComputableInSpaceWithOutput
      (fun (((_, twoPowW), _, _) : (ℕ × ℕ) × TMCPU × ℕ) => twoPowW.size) encIn encNat
      fun q => (encIn q).length :=
    (budget_comp_linear natSize (snd' (fst' (budget_id (.refl _))))).of_enc_eq
      fun ⟨⟨_, _⟩, _⟩ => rfl
  have harg : ComputableInSpaceWithOutput
      (fun (((w, twoPowW), cpu, v) : (ℕ × ℕ) × TMCPU × ℕ) =>
        ((min w twoPowW.size, twoPowW), cpu, v)) encIn encIn
      fun q => (encIn q).length := by
    space
  refine (budget_comp (stepAdvanceTM_inSpace hB p) harg ?_).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl
  refine .of_le_linear 16 16 fun ⟨⟨w, twoPowW⟩, _, _⟩ => ?_
  have hmin1 : min w twoPowW.size ≤ twoPowW.size := min_le_right _ _
  have hmin2 : (encNat (min w twoPowW.size)).length ≤ (encNat w).length := by
    rw [length_encNat_eq_size, length_encNat_eq_size]
    exact Nat.size_le_size (min_le_left _ _)
  have hsz : twoPowW.size = (encNat twoPowW).length := (length_encNat_eq_size _).symm
  dsimp only [encIn]
  enc_len

/-! ### Shared `hpvBody` space-certificate context -/

/-- Input type of `hpvBody`. -/
abbrev HPVBodyIn :=
  (((HPVFrame × Option HPVRet) × List HPVFrame) × (ℕ × ℕ)) × (List Bool × ℕ)

/-- Output type of `hpvBody`. -/
abbrev HPVBodyOut := ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)

/-- Encoding of `HPVBodyIn` matching `recWithRuns`. -/
abbrev encHPVBodyIn : HPVBodyIn ↪ List Bool :=
  encProd (encProd (encProd
      (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
    (encProd encNat encNat)) (encProd encBits encNat)

/-- Encoding of `HPVBodyOut` matching `recWithRuns`. -/
abbrev encHPVBodyOut : HPVBodyOut ↪ List Bool :=
  encProd (encSum (encProd encHPVFrame encHPVFrame) encHPVRet) (encProd encNat encNat)

/-- Named frame projection from `HPVBodyIn`. -/
@[expose] def bodyFrame : HPVBodyIn → HPVFrame
  | ((((f, _), _), _), _) => f

/-- Named optional-return projection from `HPVBodyIn`. -/
@[expose] def bodyOptRet : HPVBodyIn → Option HPVRet
  | ((((_, o), _), _), _) => o

/-- Named return projection with default `HPVRet.fail`. -/
@[expose] def bodyRet (q : HPVBodyIn) : HPVRet :=
  (bodyOptRet q).getD HPVRet.fail

/-- Named `(w, 2^w)` scale projection from `HPVBodyIn`. -/
@[expose] def bodyScale : HPVBodyIn → ℕ × ℕ
  | ((_, s), _) => s

/-- `hpvBodyBudget` covers the stored registers and `log2` of the read-only input length. -/
theorem hpvBodyRegCov :
    CoversContext
      (encProd (encProd (encProd encHPVFrame (encSilentOption encHPVRet)) (encList encHPVFrame))
        (encProd encNat encNat))
      (encProd encBits encNat) hpvBodyBudget :=
  .of_le fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by
    dsimp only
    rw [hpvBodyBudget_eq]
    omega

/-- `bodyFrame` is computable within `hpvBodyBudget`. -/
theorem bodyFrame_inSpace :
    ComputableInSpaceWithOutput bodyFrame encHPVBodyIn encHPVFrame hpvBodyBudget := by
  have _ := budget_registers hpvBodyRegCov
  space [bodyFrame]

/-- `bodyOptRet` is computable within `hpvBodyBudget`. -/
theorem bodyOptRet_inSpace :
    ComputableInSpaceWithOutput bodyOptRet encHPVBodyIn (encSilentOption encHPVRet)
      hpvBodyBudget := by
  have _ := budget_registers hpvBodyRegCov
  space [bodyOptRet]

/-- `bodyRet` is computable within `hpvBodyBudget`. -/
theorem bodyRet_inSpace :
    ComputableInSpaceWithOutput bodyRet encHPVBodyIn encHPVRet hpvBodyBudget :=
  budget_optionGetD HPVRet.fail bodyOptRet_inSpace

/-- `bodyScale` is computable within `hpvBodyBudget`. -/
theorem bodyScale_inSpace :
    ComputableInSpaceWithOutput bodyScale encHPVBodyIn (encProd encNat encNat) hpvBodyBudget :=
  (snd' (budget_registers hpvBodyRegCov)).of_enc_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- `tryC1Start` is computable within `hpvBodyBudget`. -/
theorem tryC1Start_inSpace :
    ComputableInSpaceWithOutput (fun q => tryC1Start (bodyFrame q) (bodyScale q))
      encHPVBodyIn encHPVBodyOut hpvBodyBudget := by
  have _ := bodyFrame_inSpace
  have _ := bodyScale_inSpace
  simp only [tryC1Start, tryC1Init, evalFrame_eq]
  space [HPVRet.fail, TMCPU.defaultCPU, WriteInfo.none]

end Cslib.WordRAM.HPV.Internal
