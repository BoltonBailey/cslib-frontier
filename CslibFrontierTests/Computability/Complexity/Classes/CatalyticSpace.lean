/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Catalytic.TransparentProgram
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering
import CslibFrontier.Computability.Complexity.Problems.STCON

/-!
# Catalytic Space Concrete Witnesses

Consolidated concrete witnesses for catalytic step tapes, counter programs, STCON
directionality, and matrix powering.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

open Cslib.Catalytic Cslib.Complexity Cslib.Complexity.CatalyticStep

/-- Concrete asymmetric `2 × 2` matrix `A = [[1, 2], [1, 1]]` (`A ^ 2 = [[3, 4], [2, 3]]`):
tests strict threshold separation (`2 ^ 1 < 4` vs exact equality boundary `¬ 2 ^ 2 < 4`),
asymmetry between `(0, 1)` (`= 4`) and `(1, 0)` (`= 2`), header/encoding lengths, and encoding
injectivity. -/
example :
    let entry : Fin 2 → Fin 2 → Fin 3 := fun u v =>
      if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let sampleYes : MatPowThresholdInstance :=
      { n := 2, entry := entry, s := 0, t := 1, steps := 2, stepsPos := by decide, thr := 1 }
    let sampleEqBoundary : MatPowThresholdInstance := { sampleYes with thr := 2 }
    let sampleRevYes : MatPowThresholdInstance := { sampleYes with s := 1, t := 0, thr := 0 }
    let sampleRevNo : MatPowThresholdInstance := { sampleYes with s := 1, t := 0, thr := 1 }
    sampleYes.headerLen = 11 ∧
      sampleYes.encode.length = 19 ∧
      encMatPowThreshold sampleYes ≠ encMatPowThreshold sampleEqBoundary ∧
      sampleYes ∈ MatPowThreshold ∧
      sampleEqBoundary ∉ MatPowThreshold ∧
      sampleRevYes ∈ MatPowThreshold ∧
      sampleRevNo ∉ MatPowThreshold := by
  intro entry sampleYes sampleEqBoundary sampleRevYes sampleRevNo
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hinj := congrArg MatPowThresholdInstance.thr (encMatPowThreshold.injective h)
    simp [sampleYes, sampleEqBoundary] at hinj
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide

/-- Boundary `1 × 1` self-loop instance `[[2]]` with `steps = 1` (`2 ^ Nat.clog 2 1 = 1`, so
`(A ^ 1)[0, 0] = 2`): `thr = 0` (`1 < 2`) accepts while `thr = 1` (`¬ 2 < 2`) rejects. -/
example :
    let loopYes : MatPowThresholdInstance :=
      { n := 1, entry := fun _ _ => ⟨2, by decide⟩, s := 0, t := 0,
        steps := 1, stepsPos := by decide, thr := 0 }
    let loopNo : MatPowThresholdInstance := { loopYes with thr := 1 }
    loopYes ∈ MatPowThreshold ∧ loopNo ∉ MatPowThreshold := by
  intro loopYes loopNo
  refine ⟨?_, ?_⟩
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide

/-- Iterative catalytic squaring adds `A ^ 2` into register `0`, restores auxiliary registers `1`
and `2`, and subtracting restores all registers identically; streaming 1-carry-bit extraction
recovers the exact 6 LSB-first bits of `(A ^ 2)[0, 1] = 4` (`001000₂`). -/
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 6)) :=
      Matrix.of fun u v => if u = 0 ∧ v = 1 then 2 else 1
    let S₀ : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 6)) := fun r =>
      match r with
      | 0 => Matrix.of fun i j => ((17 + 11 * i.val + 7 * j.val : ℕ) : ZMod (2 ^ 6))
      | 1 => Matrix.of fun i j => ((29 + 5 * i.val + 13 * j.val : ℕ) : ZMod (2 ^ 6))
      | 2 => Matrix.of fun i j => ((43 + 3 * i.val + 19 * j.val : ℕ) : ZMod (2 ^ 6))
    let afterPlus := (matPowIterStep A 1)^[matPowIterSteps 1] ([⟨false, true, ⟨0, by decide⟩⟩], S₀)
    let afterMinus :=
      (matPowIterStep A 1)^[matPowIterSteps 1] ([⟨false, false, ⟨0, by decide⟩⟩], afterPlus.2)
    afterPlus.1 = [] ∧
      afterPlus.2 0 0 1 = S₀ 0 0 1 + 4 ∧
      afterPlus.2 1 = S₀ 1 ∧
      afterPlus.2 2 = S₀ 2 ∧
      afterMinus.1 = [] ∧
      afterMinus.2 = S₀ ∧
      (List.finRange 6).map (fun i =>
        extractBit (S₀ 0 0 1).val (S₀ 0 0 1 + (A ^ 2) 0 1).val i.val) =
        [false, false, true, false, false, false] := by
  intro A S₀ afterPlus afterMinus
  have h1 := matPowIterStep_spec A 1 true S₀
  have h2 := matPowIterStep_spec A 1 false
    (Function.update S₀ 0 (S₀ 0 + signedOne true * A ^ (2 ^ 1)))
  have hA2 : (A ^ 2) 0 1 = 4 := by decide
  dsimp only [afterPlus, afterMinus]
  rw [h1, h2]
  refine ⟨rfl, ?_, by simp, by simp, rfl, ?_, by decide⟩
  · simp only [Function.update_self, signedOne_true, one_mul, Matrix.add_apply, pow_one, hA2]
  · funext r
    by_cases hr : r = 0
    · subst hr
      simp [signedOne, add_assoc]
    · simp [hr]

/-- Full catalytic counter-program execution on concrete positive (`thr = 1`, `.halt true`) and
negative (`thr = 2`, `.halt false`) instances with nontrivial catalytic tapes, verifying exact
bit-for-bit tape restoration `cEnd.cat = τ`. -/
example :
    let entry : Fin 2 → Fin 2 → Fin 3 := fun u v =>
      if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let Ipos : MatPowThresholdInstance :=
      { n := 2, entry := entry, s := 0, t := 1, steps := 2, stepsPos := by decide, thr := 1 }
    let Ineg : MatPowThresholdInstance := { Ipos with thr := 2 }
    let τPos : List Bool := (List.range ((2 * Nat.clog 2 Ipos.steps + 1) * Ipos.n * Ipos.n *
      Ipos.bitWidth)).map fun i => decide (i % 3 = 1)
    let τNeg : List Bool := (List.range ((2 * Nat.clog 2 Ineg.steps + 1) * Ineg.n * Ineg.n *
      Ineg.bitWidth)).map fun i => decide (i % 5 = 2)
    (∃ cEnd,
      matPowThresholdCatProgram.Reaches Ipos.encode
        (matPowThresholdCatProgram.Running ((Ipos.encode.length + 1) ^ 18))
        (matPowThresholdCatProgram.initCfg τPos) cEnd ∧
      cEnd.cat = τPos ∧
      matPowThresholdCatProgram.instr cEnd.label = .halt true) ∧
    (∃ cEnd,
      matPowThresholdCatProgram.Reaches Ineg.encode
        (matPowThresholdCatProgram.Running ((Ineg.encode.length + 1) ^ 18))
        (matPowThresholdCatProgram.initCfg τNeg) cEnd ∧
      cEnd.cat = τNeg ∧
      matPowThresholdCatProgram.instr cEnd.label = .halt false) := by
  intro entry Ipos Ineg τPos τNeg
  have hmem : Ipos ∈ MatPowThreshold := by
    rw [mem_MatPowThreshold]
    decide
  have hnmem : Ineg ∉ MatPowThreshold := by
    rw [mem_MatPowThreshold]
    decide
  obtain ⟨cPos, hrPos, -, -, -, hcatPos, hhaltPos⟩ :=
    matPowThresholdCatProgram_reaches Ipos τPos (by simp [τPos])
  obtain ⟨cNeg, hrNeg, -, -, -, hcatNeg, hhaltNeg⟩ :=
    matPowThresholdCatProgram_reaches Ineg τNeg (by simp [τNeg])
  exact ⟨⟨cPos, hrPos, hcatPos, by simpa [hmem] using hhaltPos⟩,
    ⟨cNeg, hrNeg, hcatNeg, by simpa [hnmem] using hhaltNeg⟩⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL

open Cslib.Complexity
open Turing.MultiTapeTM

/-- Directed 3-vertex path `0 → 1 → 2` accepts `(0, 2)` while rejecting the reverse query `(2, 0)`
(testing edge asymmetry), and the `s = t` reflexivity boundary accepts even with no edges. -/
example :
    let adjPath : Fin 3 → Fin 3 → Bool := fun u v =>
      decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    let pathYes : STCONInstance := { n := 3, s := 0, t := 2, adj := adjPath }
    let pathRevNo : STCONInstance := { n := 3, s := 2, t := 0, adj := adjPath }
    let reflEmpty : STCONInstance := { n := 2, s := 1, t := 1, adj := fun _ _ => false }
    pathYes ∈ STCON ∧ pathRevNo ∉ STCON ∧ reflEmpty ∈ STCON := by
  intro adjPath pathYes pathRevNo reflEmpty
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_STCON]
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (b := (1 : Fin 3))
        (by simp [STCONInstance.Adj, pathYes, adjPath]))
      (Relation.ReflTransGen.single (by simp [STCONInstance.Adj, pathYes, adjPath]))
  · rw [mem_STCON]
    intro h
    rcases Relation.ReflTransGen.cases_head h with hEq | ⟨w, hw, _⟩
    · exact absurd hEq (by decide)
    · simp [STCONInstance.Adj, pathRevNo, adjPath] at hw
  · rw [mem_STCON]

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.NL

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepMachine

open Cslib.Complexity

example : StepDir.ofBits StepDir.left.bit0 StepDir.left.bit1 = .left := rfl
example : StepDir.ofBits StepDir.stay.bit0 StepDir.stay.bit1 = .stay := rfl
example : StepDir.ofBits StepDir.right.bit0 StepDir.right.bit1 = .right := rfl
example : optOfBits (optBit0 (some true)) (optBit1 (some true)) = some true := rfl
example : optOfBits (optBit0 none) (optBit1 none) = none := rfl

example : flipBitList [true, false] 0 = [false, false] := rfl
example : flipBitList [true, false] 2 = [true, false] := rfl
example : flipBitList [] 0 = [] := rfl

example :
    ({w : List Bool | w[0]? = some true} : Set (List Bool)) ∈
      CL (Function.Embedding.refl (List Bool)) := by
  let P : CatalyticCounterProgram :=
    { code := [.inRead (.const 0) 1 2 2, .halt true, .halt false], registers := 0 }
  refine P.mem_CL 0 0 fun w τ _ => ?_
  have hrun0 : P.Running 1 (P.initCfg τ) := by
    refine ⟨fun x hx => by simp [P, CatalyticCounterProgram.initCfg] at hx, rfl,
      by simp [P, CatalyticCounterProgram.initCfg], fun b hb => ?_⟩
    simp [P, CatalyticCounterProgram.instr, CatalyticCounterProgram.initCfg] at hb
  by_cases h0 : w[0]? = some true
  · have hstep : P.exec w (P.initCfg τ) = ⟨1, [], τ⟩ := by
      simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
        CatalyticCounterProgram.initCfg, h0]
    refine ⟨⟨1, [], τ⟩, .step hrun0 (hstep ▸ .refl _),
      fun x hx => by simp at hx, rfl, by simp [P], rfl, ?_⟩
    simp [P, CatalyticCounterProgram.instr, h0]
  · have hstep : P.exec w (P.initCfg τ) = ⟨2, [], τ⟩ := by
      rcases hw : w[0]? with _ | b
      · simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
          CatalyticCounterProgram.initCfg, hw]
      · cases b
        · simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
            CatalyticCounterProgram.initCfg, hw]
        · exact absurd hw h0
    refine ⟨⟨2, [], τ⟩, .step hrun0 (hstep ▸ .refl _),
      fun x hx => by simp at hx, rfl, by simp [P], rfl, ?_⟩
    simp [P, CatalyticCounterProgram.instr, h0]

/-- Uniformity and non-tight halting-bound witness for
`CatalyticStepMachine.exists_decider_in_time_and_space`: a single extracted tuple
`(D, C0, C1, C2, tm)` for a 1-step halting machine applies simultaneously to two distinct
schedules `(L₁, c₁)` and `(L₂, c₂)` and accepts a non-tight macro-step upper bound `T = 2`. -/
example :
    ∃ (D C0 C1 C2 K : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM (K + 1) Bool State),
      ((∀ t, CatalyticStep.CleanInWindow (D * 1)
          (tm.step^[t] (CatalyticStep.catalyticInit tm [] [true]))) ∧
        ∃ Ttm ≤ C0 + 2 * (C1 * 2 ^ (C2 * 1)),
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [] [true])).Halted ∧
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [] [true])).workTapes (Fin.last K) =
            CatalyticStep.catalyticTape [true] ∧
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [] [true])).output = [false]) ∧
      ((∀ t, CatalyticStep.CleanInWindow (D * 4)
          (tm.step^[t] (CatalyticStep.catalyticInit tm [true] [false, true, false]))) ∧
        ∃ Ttm ≤ C0 + 2 * (C1 * 2 ^ (C2 * 4)),
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [true] [false, true, false])).Halted ∧
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [true] [false, true, false])).workTapes
            (Fin.last K) = CatalyticStep.catalyticTape [false, true, false] ∧
          (tm.step^[Ttm] (CatalyticStep.catalyticInit tm [true] [false, true, false])).output =
            [false]) := by
  let encS : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  let M : CatalyticStepMachine Unit := { init := (), step := fun _ => .halt false }
  have hstep : Turing.MultiTapeTM.ComputableInSpaceWithOutput M.step
      (encStepInput encS) (encStepAction encS) fun x => (encStepInput encS x).length :=
    computableInSpace_stepAction_halt encS
      (Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_const false)
  obtain ⟨D, C0, C1, C2, K, State, hFin, tm, htm⟩ := M.exists_decider_in_time_and_space hstep
  have hrun (L c : ℕ → ℕ) (w τ : List Bool) (hlen : τ.length = c w.length) :
      (∀ t, CatalyticStep.CleanInWindow (D * (L w.length + 1))
        (tm.step^[t] (CatalyticStep.catalyticInit tm w τ))) ∧
      ∃ Ttm ≤ C0 + 2 * (C1 * 2 ^ (C2 * (L w.length + 1))),
        (tm.step^[Ttm] (CatalyticStep.catalyticInit tm w τ)).Halted ∧
        (tm.step^[Ttm] (CatalyticStep.catalyticInit tm w τ)).workTapes (Fin.last K) =
          CatalyticStep.catalyticTape τ ∧
        (tm.step^[Ttm] (CatalyticStep.catalyticInit tm w τ)).output = [false] := by
    have hstep1 (k : ℕ) :
        (M.macroStep w)^[k + 1] (M.initCfg w τ) =
          { M.initCfg w τ with state := none, out := some false } := by
      rw [Function.iterate_succ_apply]
      exact Function.iterate_fixed (f := M.macroStep w)
        (x := { M.initCfg w τ with state := none, out := some false }) rfl k
    obtain ⟨hclean, _, Ttm, hTtm, hhalt, hrest, hout⟩ :=
      htm (enc := Function.Embedding.refl (List Bool)) (A := (∅ : Set (List Bool)))
        L c w τ hlen 2
        (fun _ _ _ _ => Nat.zero_le _)
        (fun t ht => by
          match t with
          | 0 | 1 => exact ⟨(by decide : (-1 : ℤ) ≤ 0), Nat.cast_nonneg _⟩
          | _ + 2 => omega)
        (by
          rw [Function.Embedding.refl_apply, hstep1 1]
          rfl)
        (by
          rw [Function.Embedding.refl_apply, hstep1 1]
          simp)
    simp only [Set.mem_empty_iff_false, decide_false] at hout
    exact ⟨hclean, Ttm, hTtm, hhalt, hrest, hout⟩
  exact ⟨D, C0, C1, C2, K, State, hFin, tm,
    hrun (fun _ => 0) (fun _ => 1) [] [true] rfl,
    hrun (fun n => n + 2) (fun n => n + 2) [true] [false, true, false] rfl⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepMachine

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepModel

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep

example : catalyticTape [true, false] (-1) = none := rfl
example : catalyticTape [true, false] 0 = some true := rfl
example : catalyticTape [true, false] 1 = some false := rfl
example : catalyticTape [true, false] 2 = none := rfl

example : IsBinaryCatalytic 2 (catalyticTape [true, false]) 0 :=
  isBinaryCatalytic_catalyticTape [true, false]

example : ¬ IsBinaryCatalytic 2 (catalyticTape [true, false]) 3 := by
  rintro ⟨_, hle, _⟩
  omega

example : ¬ IsBinaryCatalytic 1 (catalyticTape [true, false]) 0 := by
  rintro ⟨_, _, hcells⟩
  have h1 := hcells 1
  simp [catalyticTape] at h1

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepModel
