/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp
import CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation
import CslibFrontier.Computability.Complexity.Classes.Space.Randomized
import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix

/-!
# Space-Class Concrete Machine and Boundary Witnesses

Consolidated concrete witnesses for reversible space (LMT), polylog separation, randomized
space, and unambiguous space.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib.Complexity

/-- Concrete 1-state, 0-work-tape machine halting in 1 step with `[true]` on every input. -/
private noncomputable def constTrueTM : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ =>
    { state := none
      output := some true
      inputTape := 0
      workTapes := fun i => Fin.elim0 i }

private theorem constTrueTM_computes (input : List Bool) :
    constTrueTM.ComputesInTimeAndSpace input [true] 1 0 := by
  have h1 : constTrueTM.runFrom (constTrueTM.initCfg input) 1 =
      Cfg.mk none (constTrueTM.initCfg input).inputPos
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) [true] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := ()) rfl, constTrueTM, tr_ofTr]
    refine Cfg.ext rfl (by simp [Action.apply_inputPos])
      (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i) rfl
  refine ⟨⟨1, by rw [h1], by rw [h1]⟩, runsInTime_of_halted (by rw [h1]), fun p => ?_⟩
  simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]

/-- Non-vacuity witness: `Set.univ ∈ RevSPACE encBits (fun _ => 0)` (sub-logarithmic bound). -/
theorem univ_mem_revSPACE_zero :
    (Set.univ : Set (List Bool)) ∈ RevSPACE encBits (fun _ => 0) := by
  rw [RevSPACE_eq_DSPACE]
  refine ⟨0, 0, fun _ => 1, 0, Unit, inferInstance, constTrueTM, fun a => ?_⟩
  simpa [indicator] using constTrueTM_computes (encBits a)

/-- Non-vacuity witnesses for `RevL` and `RevPSPACE`. -/
theorem univ_mem_revL_and_revPSPACE :
    (Set.univ : Set (List Bool)) ∈ RevL encBits ∧
      (Set.univ : Set (List Bool)) ∈ RevPSPACE encBits := by
  have h0 : (Set.univ : Set (List Bool)) ∈ DSPACE encBits (fun _ => 0) :=
    (RevSPACE_eq_DSPACE encBits (fun _ => 0)) ▸ univ_mem_revSPACE_zero
  refine ⟨?_, ?_⟩
  · rw [RevL_eq_L, mem_L_iff_mem_DSPACE]
    exact DSPACE_mono (fun _ => Nat.zero_le _) h0
  · rw [RevPSPACE_eq_PSPACE, mem_PSPACE_iff_exists_mem_DSPACE]
    exact ⟨0, DSPACE_mono (fun _ => Nat.zero_le _) h0⟩

end CslibFrontierTests.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.PolyLogSeparation

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

-- Concrete accepting witness in `circuitValueBits`.
example :
    let constTrue : Circuit signature 0 1 :=
      { size := 1
        program := Program.empty.gate ⟨.const true, Fin.elim0⟩
        outputs := fun _ => .gate ⟨0, Nat.zero_lt_one⟩ }
    encCircuitValue ⟨0, constTrue, Fin.elim0⟩ ∈ circuitValueBits := by
  intro constTrue
  exact ⟨⟨0, constTrue, Fin.elim0⟩, rfl, rfl⟩

-- Concrete rejecting circuit witness outside `circuitValueBits`.
example :
    let constFalse : Circuit signature 0 1 :=
      { size := 1
        program := Program.empty.gate ⟨.const false, Fin.elim0⟩
        outputs := fun _ => .gate ⟨0, Nat.zero_lt_one⟩ }
    encCircuitValue ⟨0, constFalse, Fin.elim0⟩ ∉ circuitValueBits := by
  intro constFalse
  rintro ⟨x, hx, heq⟩
  have h := encCircuitValue.injective heq
  subst h
  cases hx

-- Concrete malformed-word boundary: the empty word is outside `circuitValueBits`.
example : ([] : List Bool) ∉ circuitValueBits := by
  rintro ⟨⟨n, c, x⟩, -, heq⟩
  rw [encCircuitValue_apply, encProd_apply] at heq
  have hlen := congrArg List.length heq
  simp [length_delimit] at hlen

end CslibFrontierTests.Computability.Complexity.Classes.Space.PolyLogSeparation

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized

open Cslib Cslib.Complexity Turing MultiTapeMachine Turing.MultiTapeTM

/-- Concrete zero-work-tape fair-coin `MultiTapePTM` witness reading its input: `{true}` lies in
`RPSPACE encBool (fun _ => 0)`, and by monotonicity and inclusions also in `RL`, `BPL`, and
`NSPACE encBool id`. -/
example :
    ({true} : Set Bool) ∈ RPSPACE encBool (fun _ => 0) ∧
      ({true} : Set Bool) ∈ RL encBool ∧
      ({true} : Set Bool) ∈ BPL encBool ∧
      ({true} : Set Bool) ∈ NSPACE encBool id := by
  let oneBitPTM : MultiTapePTM 0 Bool Unit :=
    { initial := ()
      tr _ sym _ _ coin :=
        .step
          { inputTape := 0
            workTapes := Fin.elim0
            output := some (sym == some true && coin)
            state := none }
          Empty.elim Empty.elim }
  have hstep (b coin : Bool) :
      oneBitPTM.stepCoins [coin] (oneBitPTM.toNTM.initCfg (encBool b)) =
        ⟨none, 1, Fin.elim0, Fin.elim0, [b && coin]⟩ := by
    rw [MultiTapePTM.initCfg_toNTM, ← MultiTapePTM.tapes_runClosedConfigFromCoins]
    cases b <;> cases coin <;> exact Cfg.ext_zero_tapes rfl rfl rfl
  have htime (b : Bool) : oneBitPTM.toNTM.RunsInTime (encBool b) 1 := by
    refine (MultiTapePTM.runsInTime_toNTM_iff _).mpr fun final hfinal => ?_
    rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins] at hfinal
    obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    obtain ⟨coin, rfl⟩ : ∃ coin, coins = [coin] := by
      rw [BitString.mem_support_uniformList_iff, List.length_eq_one_iff] at hcoins
      exact hcoins
    rw [MultiTapePTM.tapes_runClosedConfigFromCoins]
    exact congrArg Cfg.state (hstep b coin)
  have haccT : oneBitPTM.acceptCoins (encBool true) 1 = 1 := by
    rw [MultiTapePTM.acceptCoins, Finset.card_eq_one]
    refine ⟨fun _ => true, Finset.ext fun w => ?_⟩
    have hw : List.ofFn w = [w 0] := by simp
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, hw, hstep true, Bool.true_and]
    refine ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; simpa using h,
      fun h => by subst h; simp⟩
  have haccF : oneBitPTM.acceptCoins (encBool false) 1 = 0 := by
    rw [MultiTapePTM.acceptCoins, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    have hw : List.ofFn w = [w 0] := by simp
    simp only [hw, hstep false, Bool.false_and]
    exact fun h => Bool.noConfusion (List.cons.inj h.2).1
  have hRP0 : ({true} : Set Bool) ∈ RPSPACE encBool (fun _ => 0) := by
    refine ⟨0, Unit, inferInstance, oneBitPTM, 0, fun b => ⟨?_, 1, htime b, ?_, ?_⟩⟩
    · intro cfg
      exact (MultiTapeNTM.RunPath.space_le_sum_card cfg.toRunPath (S := Fin.elim0)
        fun _ _ i => Fin.elim0 i).trans (by simp)
    · rintro rfl
      rw [haccT]
      omega
    · intro hb
      cases b with
      | true => exact (hb rfl).elim
      | false => exact haccF
  have hlog : ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 :=
    RPSPACE_mono (fun _ => Nat.zero_le _) hRP0
  refine ⟨hRP0, ?_, ?_, RPSPACE_subset_NSPACE (RPSPACE_mono (fun _ => Nat.zero_le _) hRP0)⟩
  · rwa [← RPSPACE_log2_eq_RL]
  · rw [← BPSPACE_log2_eq_BPL]
    exact RPSPACE_subset_BPSPACE hlog

/-- Concrete deterministic logspace (`DSPACE encBool Nat.log2`) witness for `{true}` embedded into
`RPSPACE`, `BPSPACE`, and affine-monotone `BPSPACE encBool id`. -/
example :
    ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 ∧
      ({true} : Set Bool) ∈ BPSPACE encBool id := by
  have hL : ({true} : Set Bool) ∈ L encBool :=
    ⟨id, ComputableInLogSpace.id, fun b => by simp⟩
  have hD : ({true} : Set Bool) ∈ DSPACE encBool Nat.log2 :=
    mem_L_iff_mem_DSPACE.mp hL
  have hRP : ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 := DSPACE_subset_RPSPACE hD
  exact ⟨hRP, BPSPACE_mono Nat.log2_le_self (RPSPACE_subset_BPSPACE hRP)⟩

end CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized

namespace CslibFrontierTests.Space.Unambiguous

open Turing MultiTapeCTM
open Cslib.Complexity Turing.MultiTapeTM

private def readBit : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ bit _ _ := [
    .step { inputTape := 0, workTapes := Fin.elim0, output := some (bit.getD false), state := none }
      Empty.elim Empty.elim]

/-- The one-step machine has one accepting branch on `true` and none on `false`, without work
tapes, so it is an unambiguous decider at the zero space bound. -/
private theorem singleton_true_mem_USPACE : ({true} : Set Bool) ∈ USPACE encBool fun _ => 0 := by
  let f (b : Bool) : ℕ := if b then 1 else 0
  refine ⟨0, Unit, inferInstance, readBit, 0, 0, f, fun a => ⟨?_, 1, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
  · apply HaltsWithin.step (by cases a <;> decide)
    intro index
    apply HaltsWithin.halt
    cases a <;> fin_cases index <;> rfl
  · cases a <;> decide
  · intro a
    cases a <;> decide
  · intro a
    cases a <;> decide

/-- Forgetting multiplicity, the same language is in nondeterministic space at the zero bound. -/
example : ({true} : Set Bool) ∈ NSPACE encBool fun _ => 0 :=
  USPACE_subset_NSPACE singleton_true_mem_USPACE

end CslibFrontierTests.Space.Unambiguous

namespace CslibFrontierTests.Space.UnambiguousRadix

open Cslib.Complexity Turing Turing.MultiTapeTM

private def loopAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def cyclicBitRecognizer : MultiTapeNTM 0 Bool Bool :=
  { q₀ := false
    Tr := fun q bit _ act =>
      (q = false ∧ act = loopAction) ∨ (q = false ∧ bit = some true ∧ act = acceptAction) }

private theorem cyclicBitRecognizer_accepts (w : List Bool) :
    cyclicBitRecognizer.Accepts w ↔ w.head? = some true := by
  constructor
  · rintro ⟨p, hhalt, _⟩
    have hinv : ∀ i : Fin (p.toRunPath.length + 1),
        ((p.toRunPath i).state = some false ∧ (p.toRunPath i).inputPos = 1 ∧
          (p.toRunPath i).output = []) ∨
        ((p.toRunPath i).state = none ∧ w.head? = some true ∧
          (p.toRunPath i).output = [true]) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        left
        have hhead : p.toRunPath 0 = Cfg.init cyclicBitRecognizer.q₀ w := p.head_eq
        simp [hhead, Cfg.init, cyclicBitRecognizer]
      | succ j ih =>
        have hstep : cyclicBitRecognizer.Step (p.toRunPath j.castSucc) (p.toRunPath j.succ) :=
          p.toRunPath.step j
        rcases ih with ⟨hq, hpos, hout₀⟩ | ⟨hnone, hw, hout₁⟩
        · simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨act, htr, hnext⟩ := hstep
          simp only [cyclicBitRecognizer] at htr
          rcases htr with ⟨-, rfl⟩ | ⟨-, hbit, rfl⟩
          · left
            refine ⟨?_, ?_, ?_⟩ <;> simp [hnext, Action.apply, loopAction, hpos, hout₀]
          · right
            have hw : w.head? = some true := by
              cases w with
              | nil => simp [Cfg.inputSymbol, hpos] at hbit
              | cons b bs => simpa [Cfg.inputSymbol, hpos] using hbit
            refine ⟨?_, hw, ?_⟩ <;> simp [hnext, Action.apply, acceptAction, hout₀]
        · right
          simp only [MultiTapeNTM.Step, hnone] at hstep
          exact ⟨hstep ▸ hnone, hw, hstep ▸ hout₁⟩
    rcases hinv (Fin.last p.toRunPath.length) with ⟨hq, -, -⟩ | ⟨-, hw, -⟩
    · have hlast : p.last.state = none := hhalt
      rw [show p.last = p.toRunPath (Fin.last p.toRunPath.length) from rfl, hq] at hlast
      cases hlast
    · exact hw
  · intro hw
    cases w with
    | nil => cases hw
    | cons b bs =>
      obtain rfl : b = true := Option.some.inj hw
      let c0 : Cfg 0 Bool Bool (true :: bs) := cyclicBitRecognizer.initCfg (true :: bs)
      let c1 : Cfg 0 Bool Bool (true :: bs) := acceptAction.apply c0
      have hstep : cyclicBitRecognizer.Step c0 c1 := ⟨acceptAction, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨⟨RelSeries.cons (RelSeries.singleton _ c1) c0 hstep, rfl⟩, rfl, rfl⟩

/-- Non-vacuity witness on the infinite binary-word domain `List Bool`: a concrete cyclic
(non-halting) 0-work-tape NTM recognizes `{w | w.head? = some true}` in zero work space, so both
the language and its complement lie in `USPACE encBits Nat.log2` via
`mem_USPACE_of_recognizesInSpace` and `compl_mem_USPACE`. -/
example :
    {w : List Bool | w.head? = some true} ∈ USPACE encBits Nat.log2 ∧
    ({w : List Bool | w.head? = some true}ᶜ : Set (List Bool)) ∈ USPACE encBits Nat.log2 := by
  have hmem : {w : List Bool | w.head? = some true} ∈ USPACE encBits Nat.log2 := by
    refine mem_USPACE_of_recognizesInSpace (fun _ => le_rfl)
      (k := 0) (c₁ := 0) (c₂ := 0) (ntm := cyclicBitRecognizer) fun w => ⟨?_, ?_⟩
    · intro p
      simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
    · simpa [encBits_apply] using (cyclicBitRecognizer_accepts w).symm
  exact ⟨hmem, compl_mem_USPACE (fun _ => le_rfl) hmem⟩

end CslibFrontierTests.Space.UnambiguousRadix
