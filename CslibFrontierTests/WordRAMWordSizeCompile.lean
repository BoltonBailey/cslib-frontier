/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordSize.Randomized.FlatLift
import CslibFrontier.Computability.WordRAM.WordSize.Standalone

/-!
# Plain-import regression witnesses for Word-RAM word-size simulation

Exercises the public surface of `CslibFrontier.Computability.WordRAM.WordSize.Compile`,
`CslibFrontier.Computability.WordRAM.WordSize.Standalone`, and
`CslibFrontier.Computability.WordRAM.WordSize.Randomized.FlatLift` without `import all`: growing
(`w₁ = 3 → w₂ = 4`), equal (`w₁ = w₂`), zero-width (`w₁ = 0`), and shrinking (`w₁ = 5 → w₂ = 3`)
compilation; `load`/`store` on both single-register and multi-limb paths; `Op.width` returning `w₁`
instead of `w₂`; `Basis.standard` truncating subtraction underflow and division by zero; flat
`Program` compilation with a jump at tight `1 + packedWords 4 5 3 = 8 = 2 ^ 3`,
`programMapSimulates` transport, and output saturation (`v = 20 ≥ 8`); `standalonePackedCode` and
`compileBakeWidthCode` decode; `extractOutputCode`; `packInputCode`; flat randomized
`compileCodeRand_program` and `compileCodeRand_execCodeDist` (including shrinking `Code.loopUntil`,
`a = 0` exact halting-fiber equality, growing `compileCodeRandExpected`, and Las Vegas
`ExecCodeDistBounded.loop_geometric` retry loops in both shrinking and growing regimes);
and negative `NextBounded` and `ExecutesBounded` boundaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMWordSizeCompile

open Cslib (ProbComp)
open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.WordSize

private def zeroData (r : ℕ) : Data r := ⟨fun _ => 0, fun _ => 0⟩

private def initSingle (r base w₁ : ℕ) : Data (singleRegs r) :=
  ((zeroData (singleRegs r)).set (singleBaseReg r) base).set (singleWidthReg r) w₁

private def initMulti (r d base w₁ : ℕ) : Data (multiRegs r d) :=
  ((zeroData (multiRegs r d)).set (multiBaseReg r d) base).set (multiWidthReg r d) w₁

private def initBidir (r C base w₁ : ℕ) : Data (bidirRegs r C) :=
  ((zeroData (bidirRegs r C)).set (Fin.castAdd r (multiBaseReg r (3 * C))) base).set
    (Fin.castAdd r (multiWidthReg r (3 * C))) w₁

private theorem zero_singleRel {r base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) : SingleRel r base S w₁ w₂ (zeroData r) (initSingle r base w₁) := by
  refine ⟨⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩, fun _ => Nat.two_pow_pos _, ?_,
    by simp [initSingle], fun i => ?_, packedMem_zero hw₂ fun _ _ _ => rfl⟩
  · dsimp only [initSingle, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  · simp [initSingle, singleBaseReg, singleWidthReg, Fin.ext_iff]
  · have := i.isLt
    have h1 : singleReg r i ≠ singleWidthReg r := fun h => by
      have : i.val = r + 1 := congrArg Fin.val h; omega
    have h2 : singleReg r i ≠ singleBaseReg r := fun h => by
      have : i.val = r := congrArg Fin.val h; omega
    simp [initSingle, zeroData, h1, h2]

private theorem zero_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r d base S w₁ w₂ (zeroData r) (initMulti r d base w₁) where
  tgt_bounded := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [initMulti, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  src_regs_lt _ := Nat.two_pow_pos _
  base_eq := by
    have hne : multiBaseReg r d ≠ multiWidthReg r d := fun h => by
      have : r * d = r * d + 1 := congrArg Fin.val h; omega
    simp [initMulti, hne]
  width_eq := by simp [initMulti]
  limbs_bounded i a ha := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    have hlt : i.val * d + k.val < r * d := by
      have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
    have h1 : multiLimb r d i k ≠ multiWidthReg r d := fun h => by
      have : i.val * d + k.val = r * d + 1 := congrArg Fin.val h; omega
    have h2 : multiLimb r d i k ≠ multiBaseReg r d := fun h => by
      have : i.val * d + k.val = r * d := congrArg Fin.val h; omega
    simp [initMulti, zeroData, h1, h2, Multiword.radix]
  reg_eq i := by
    refine value_eq_zero_of_forall fun a ha => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    have hlt : i.val * d + k.val < r * d := by
      have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
    have h1 : multiLimb r d i k ≠ multiWidthReg r d := fun h => by
      have : i.val * d + k.val = r * d + 1 := congrArg Fin.val h; omega
    have h2 : multiLimb r d i k ≠ multiBaseReg r d := fun h => by
      have : i.val * d + k.val = r * d := congrArg Fin.val h; omega
    simp [initMulti, zeroData, h1, h2]
  packed := packedMem_zero hw₂ fun _ _ _ => rfl

private theorem zero_bidirBounded {r C base w₁ w₂ : ℕ} (hb : base < 2 ^ w₂) (hw : w₁ < 2 ^ w₂) :
    (initBidir r C base w₁).Bounded w₂ := by
  refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
  dsimp only [initBidir, zeroData, Data.set_regs, Function.update]
  split_ifs <;> simp_all [Fits]

private theorem zero_bidirRel {r C base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r (3 * C) base S w₁ w₂ (zeroData r)
      ((initBidir r C base w₁).comap (Fin.castAdd r)) := by
  have hc : (initBidir r C base w₁).comap (Fin.castAdd r) = initMulti r (3 * C) base w₁ := by
    refine Data.ext (funext fun k => ?_) rfl
    simp only [initBidir, initMulti, Data.comap_regs, Data.set_regs]
    by_cases h1 : k = multiWidthReg r (3 * C)
    · subst h1; simp
    · by_cases h2 : k = multiBaseReg r (3 * C)
      · subst h2; simp [h1]
      · rw [Function.update_of_ne (fun h => h1 (Fin.castAdd_injective _ _ h)),
          Function.update_of_ne (fun h => h2 (Fin.castAdd_injective _ _ h)),
          Function.update_of_ne h1, Function.update_of_ne h2]
        rfl
  exact hc ▸ zero_multiRel hw₂ hb hw

private def storeLoadProg : Code (wordBasis true) 2 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 1 6)) <|
  .seq (.op (.store 0 1)) <|
  .op (.load 0 0)

private theorem storeLoad_src {w₁ : ℕ} (hw₁ : 3 ≤ w₁) :
    ∃ src', ExecBoundedExact (B := wordBasis true) w₁ 2 storeLoadProg (zeroData 2) src' 4 ∧
      src'.regs 0 = 6 := by
  have h1f : Fits w₁ 1 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₁)
  have h6f : Fits w₁ 6 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₁)
  let s1 := (zeroData 2).set 0 1
  let s2 := s1.set 1 6
  let s3 := s2.write 1 6
  let s4 := s3.set 0 6
  have h1 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.const 0 1)) (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, Data.put, h1f, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.const 1 6)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, h6f, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.store 0 1)) s2 s3 1 :=
    .op (by simp [Op.BoundedAccess, s2, s1]) (by simp [Op.eval, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.load 0 0)) s3 s4 1 :=
    .op (by simp [Op.BoundedAccess, s3, s2, s1]) (by simp [Op.eval, s4, s3, s2, s1])
  exact ⟨s4, h1.seq (h2.seq (h3.seq h4)), by simp [s4]⟩

example :
    ∃ y, ExecBounded 4 (1 + packedWords 2 3 4) (compileCodeSingle true storeLoadProg)
        (initSingle 2 1 3) y (singleStepFactor * 4) ∧
      y.regs (singleReg 2 0) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 3) le_rfl
  obtain ⟨y, hy, hry, _⟩ := compileCodeSingle_execBounded (base := 1) (w₁ := 3) (w₂ := 4)
    (by omega) (by omega) (by decide) (zero_singleRel (by omega) (by omega) (by omega)) hsrc
  exact ⟨y, hy, (hry.reg_eq 0).trans hreg⟩

example :
    ∃ y, ExecBounded 3 (1 + packedWords 2 5 3) (compileCodeMulti true 2 storeLoadProg)
        (initMulti 2 6 1 5) y (multiStepFactor 2 (maxConstBits storeLoadProg) * 4) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 5) (by omega)
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega)) hsrc
  exact ⟨y, hy, (hry.reg_eq 0).trans hreg⟩

private def widthAndArithExact : Code (wordBasis true) 2 :=
  .seq (.op (.alu .width 0 Fin.elim0)) <|
  .seq (.op (.const 1 20)) <|
  .op (.alu (.bin .add) 0 ![0, 1])

example :
    ∃ y, ExecBounded 3 (1 + packedWords 1 5 3)
        ((compileCodeMulti true 2 widthAndArithExact).mapSimulates .exactStandard)
        (initMulti 2 6 1 5) y (multiStepFactor 2 (maxConstBits widthAndArithExact) * 3) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 25 := by
  let s1 := (zeroData 2).set 0 5
  let s2 := s1.set 1 20
  let s3 := s2.set 0 25
  have h1 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu .width 0 Fin.elim0))
      (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.const 1 20)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu (.bin .add) 0 ![0, 1])) s2 s3 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.exact, BinOp.evalExact, Data.put, Fits, s3, s2, s1])
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega))
    (h1.seq (h2.seq h3))
  exact ⟨y, hy.mapSimulates .exactStandard, (hry.reg_eq 0).trans (by simp [s3])⟩

private def standardEdgeProg : Code (wordBasis false) 2 :=
  .seq (.op (.const 0 2)) <|
  .seq (.op (.const 1 5)) <|
  .seq (.op (.alu (.bin .sub) 0 ![0, 1])) <|
  .seq (.op (.const 1 7)) <|
  .op (.alu (.bin .div) 1 ![1, 0])

example :
    ∃ y, ExecBounded 3 (1 + packedWords 1 5 3) (compileCode false 2 standardEdgeProg)
        (initBidir 2 2 1 5) y (multiStepFactor 2 (maxConstBits standardEdgeProg) * 5 + 2) ∧
      value (radix 3) (y.comap (Fin.castAdd 2)) (multiLimbList 2 6 0) = 0 ∧
      value (radix 3) (y.comap (Fin.castAdd 2)) (multiLimbList 2 6 1) = 0 ∧
      y.mem 0 = 0 := by
  let s1 := (zeroData 2).set 0 2
  let s2 := s1.set 1 5
  let s3 := s2.set 0 0
  let s4 := s3.set 1 7
  let s5 := s4.set 1 0
  have h1 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 0 2)) (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 5)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .sub) 0 ![0, 1]))
      s2 s3 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 7)) s3 s4 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s4])
  have h5 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .div) 1 ![1, 0]))
      s4 s5 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s5, s4, s3])
  have hs := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  obtain ⟨y, hy, _, hry, hm⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) hs
  exact ⟨y, hy, (hry.reg_eq 0).trans (by simp [s5, s4, s3]),
    (hry.reg_eq 1).trans (by simp [s5]), hm 0 Nat.zero_lt_one⟩

example :
    ∃ y z, ExecBounded 4 (1 + packedWords 2 3 4) (compileCode true 2 storeLoadProg)
        (initBidir 2 2 1 3) y (singleStepFactor * 4 + 2 * (13 * 6 + 25) + 3) ∧
      ExecWithin 4 (extractOutputCode 2 2 0) (y.comap (Fin.castAdd 2)) z (30 * 2 + 16) ∧
      z.regs (flatOutReg 2 2) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 3) le_rfl
  obtain ⟨y, hy, _, hry, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 2) (w₁ := 3)
    (w₂ := 4) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) hsrc
  obtain ⟨z, hz, hzout, _⟩ := extractOutputCode_exec (by omega) 0 hry
  exact ⟨y, z, hy, hz, hzout.trans (by rw [hreg]; rfl)⟩

example :
    (∃ y, ExecBounded 3 (1 + packedWords 1 3 3) (compileCode true 2 (.op (.const 0 5)))
        (initBidir 1 2 1 3) y (singleStepFactor * 1 + (13 * 6 + 25) + 3) ∧
      value (radix 3) (y.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5) ∧
    (∃ y, ExecBounded 3 (1 + packedWords 1 0 3) (compileCode true 2 (.op (.const 0 0)))
        (initBidir 1 2 1 0) y (singleStepFactor * 1 + (13 * 6 + 25) + 3) ∧
      value (radix 3) (y.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 0) := by
  have h1 : ExecBoundedExact (B := wordBasis true) 3 1 (.op (.const 0 5)) (zeroData 1)
      ((zeroData 1).set 0 5) 1 := .op trivial (by simp [Op.eval, Data.put, Fits])
  have h2 : ExecBoundedExact (B := wordBasis true) 0 1 (.op (.const 0 0)) (zeroData 1)
      ((zeroData 1).set 0 0) 1 := .op trivial (by simp [Op.eval, Data.put, Fits])
  obtain ⟨y₁, hy₁, _, hry₁, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 3)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) h1
  obtain ⟨y₂, hy₂, _, hry₂, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 0)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) h2
  exact ⟨⟨y₁, by simpa using hy₁, hry₁.reg_eq 0⟩, ⟨y₂, by simpa using hy₂, hry₂.reg_eq 0⟩⟩

private def flatJumpProg : Program (wordBasis true) 1 :=
  [.op (.const 0 3), .op (.store 0 0), .jump 4, .op (.const 0 1), .halt 0]

example :
    ∃ m ≤ multiStepFactor 2 (programMaxConstBits flatJumpProg) * 4 + 30 * 2 + 18,
      ExecutesBounded 3 (1 + packedWords 4 5 3)
        (programMapSimulates .exactStandard (compileProgram true 2 flatJumpProg))
        ⟨0, initMulti 1 6 1 5⟩ 3 m := by
  let s1 := (zeroData 1).set 0 3
  let s2 := s1.write 3 3
  have h1 : NextBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ ⟨1, s1⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, Data.put, Fits, s1], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at ho
      subst ho; trivial⟩
  have h2 : NextBounded 5 4 flatJumpProg ⟨1, s1⟩ ⟨2, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, s1, s2], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Instr.op.injEq] at ho
      subst ho; simp [Op.BoundedAccess, s1]⟩
  have h3 : NextBounded 5 4 flatJumpProg ⟨2, s2⟩ ⟨4, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg], fun _ ho => by simp [flatJumpProg] at ho⟩
  have hex : ExecutesBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ 3 4 :=
    ⟨⟨4, s2⟩, 3, ((Relation.RelatesInSteps.single h1).trans (.single h2)).trans (.single h3),
      by simp [step, flatJumpProg, s2, s1], rfl⟩
  obtain ⟨m, hm, hrun⟩ := compileProgram_executesBounded_of_lt (C := 2) (base := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (by omega)
    (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨m, hm, hrun.mapSimulates .exactStandard⟩

example :
    let p : Program (wordBasis true) 1 := [.op (.const 0 20), .halt 0]
    ∃ tFin m, ExecutesBounded 3 (1 + packedWords 1 5 3) (compileProgram true 2 p)
        ⟨0, initMulti 1 6 1 5⟩ 7 (m + 1) ∧
      step 3 (compileProgram true 2 p) tFin = .halt 7 ∧
      value (radix 3) tFin.data (flatOutLimbs 1 2) = 20 := by
  intro p
  have h1 : NextBounded 5 1 p ⟨0, zeroData 1⟩ ⟨1, (zeroData 1).set 0 20⟩ :=
    ⟨by simp [Next, step, p, Op.eval, Data.put, Fits], fun _ ho => by
      simp only [p, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at ho
      subst ho; trivial⟩
  have hex : ExecutesBounded 5 1 p ⟨0, zeroData 1⟩ 20 2 :=
    ⟨⟨1, (zeroData 1).set 0 20⟩, 1, .single h1, by simp [step, p], rfl⟩
  obtain ⟨tFin, m, _, _, hst, hrun, _, hval, _⟩ :=
    compileProgram_executesBounded (C := 2) (base := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega)
      (by decide) (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨tFin, m, by simpa using hrun, by simpa using hst, hval⟩

example :
    let prog : Code (wordBasis true) 1 := .op (.alu .width 0 Fin.elim0)
    let init1 : Data (bidirRegs 1 2) := (initBidir 1 2 0 5).write 0 7
    ∃ y₁ y₂, ExecBounded 3 (1 + packedWords 1 5 3) (standalonePackedCode true 2 prog)
        init1 y₁ (1 + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) ∧
      value (radix 3) (y₁.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5 ∧
      y₁.mem 0 = 7 ∧
      ExecBounded 3 (1 + packedWords 1 5 3) (compileBakeWidthCode true 2 5 prog)
        (initBidir 1 2 1 0) y₂
        (3 * (Nat.log 2 5 + 1) + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) ∧
      value (radix 3) (y₂.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5 := by
  intro prog init1
  have hsrc : ExecBoundedExact (B := wordBasis true) 5 1 prog (zeroData 1)
      ((zeroData 1).set 0 5) 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits])
  have hm1 := zero_bidirRel (r := 1) (C := 2) (base := 0) (S := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by omega) (by omega)
  have hb1 : init1.Bounded 3 :=
    ⟨(zero_bidirBounded (base := 0) (w₁ := 5) (w₂ := 3) (by omega) (by omega)).1, fun a => by
      by_cases ha : a = 0 <;> simp [init1, initBidir, zeroData, ha, Fits]⟩
  obtain ⟨y₁, hy₁, _, hry₁, hmem⟩ := standalonePackedCode_execBounded (r := 1) (C := 2) (S := 1)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide) hb1
    hm1.width_eq hm1.src_regs_lt hm1.limbs_bounded hm1.reg_eq
    (packedMem_zero (by omega) fun a ha _ => by
      simp [init1, initBidir, zeroData, show a ≠ 0 by omega])
    hsrc
  have hm2 := zero_bidirRel (r := 1) (C := 2) (base := 1) (S := 1) (w₁ := 0) (w₂ := 3)
    (by omega) (by omega) (by omega)
  obtain ⟨y₂, hy₂, _, hry₂, _⟩ := compileBakeWidthCode_execBounded (r := 1) (C := 2) (base := 1)
    (S := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by simp [Fits]) (by decide)
    (zero_bidirBounded (base := 1) (w₁ := 0) (w₂ := 3) (by omega) (by omega)) hm2.base_eq
    (fun _ => Nat.two_pow_pos _) hm2.limbs_bounded hm2.reg_eq
    (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  exact ⟨y₁, y₂, hy₁, hry₁.reg_eq 0, hmem, hy₂, hry₂.reg_eq 0⟩

example :
    let mem0 : ℕ → ℕ | 0 => 5 | 1 => 3 | _ => 0
    let x0 : Data (packRegs 2) :=
      ((((Data.mk (fun _ => 0) mem0).set (packSrcBaseReg 2) 0).set (packDstBaseReg 2) 2).set
        (packWidthReg 2) 5).set (packCountReg 2) 2
    ∃ y, ExecBounded 3 6 (packInputCode 2) x0 y (2 * (189 * 2 + 33) + 3) ∧
      PackedMem 2 2 5 3 (fun i => mem0 i) y.mem := by
  intro mem0 x0
  have hb : x0.Bounded 3 :=
    ⟨fun i => by dsimp only [x0, Data.set_regs, Function.update]; split_ifs <;> simp [Fits],
      fun a => by rcases a with _ | _ | _ <;> simp [x0, mem0, Fits]⟩
  obtain ⟨y, hy, _, hpack, _⟩ := packInputCode_execBounded (C := 2) (srcBase := 0) (dstBase := 2)
    (w₁ := 5) (w₂ := 3) (n := 2) (L := 6) (by omega) (by omega) (by decide) (by omega)
    (by decide) (by omega) hb
    (by simp [x0, packSrcBaseReg, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packWidthReg, packCountReg, Fin.ext_iff]) (by simp [x0])
    (fun i hi => by rcases i with _ | _ | _ <;> simp [x0, mem0, Fits])
    (fun k hk => by rcases k with _ | _ | _ | _ | _ <;> rfl)
  exact ⟨y, hy, by simpa [x0] using hpack⟩

example :
    ¬NextBounded (B := wordBasis true) 3 0 [.op (.load 0 0)] ⟨0, zeroData 1⟩ ⟨1, zeroData 1⟩ ∧
    ¬ExecutesBounded (B := wordBasis true) 3 0 [.op (.load 0 0), .halt 0] ⟨0, zeroData 1⟩ 0 2 := by
  refine ⟨fun ⟨_, hb⟩ => by simpa [Op.BoundedAccess, zeroData] using hb _ rfl, ?_⟩
  rintro ⟨t, m, hr, _, hm⟩
  cases hr with
  | refl => omega
  | @tail _ _ _ h0 h1 =>
    cases h0 with
    | refl => simpa [Op.BoundedAccess, zeroData] using h1.2 _ rfl
    | tail _ _ => omega

/-! ## Flat randomized word-size lifting (`Randomized.FlatLift`) -/

private def constRandCode (isExact : Bool) (b : ℕ) : Code (wordBasis isExact) 2 :=
  .seq (.op (.const 0 b)) (.rand 0 0)

private theorem exec_constRand (isExact : Bool) {w₁ S b : ℕ} (hbf : b < 2 ^ w₁) :
    let x₁ := (zeroData 2).set 0 b
    let m : ProbComp (Data 2 × ℕ) :=
      ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 2)
    ExecRandBounded w₁ S (constRandCode isExact b) (zeroData 2) m := by
  intro x₁ m
  have hop : ExecRandBounded w₁ S (Code.op (.const 0 b) : Code (wordBasis isExact) 2)
      (zeroData 2) (pure (x₁, 1)) :=
    .op trivial (by simp [Op.eval, Data.put, Fits, hbf, x₁])
  simpa [m, constRandCode] using ExecRandBounded.seq
    (m₂ := fun _ => ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 1)) hop fun z hz => by
      obtain rfl : z = (x₁, 1) := by simpa using hz
      exact ExecRandBounded.rand (dst := 0) (src := 0) (by simp [x₁, Fits, hbf])

private def constLoopUntilRandCode : Code (wordBasis false) 2 :=
  .seq (.op (.const 0 2)) (.loopUntil (.eq 0 1) (.seq (.rand 0 0) (.op (.const 0 0))))

private theorem exec_constLoopUntilRandBody :
    ExecRandBounded (B := wordBasis false) 5 2 (.seq (.rand 0 0) (.op (.const 0 0)))
      ((zeroData 2).set 0 2) (ProbComp.unifFin 2 >>= fun _ => pure (zeroData 2, 2)) := by
  let x₁ := (zeroData 2).set 0 2
  have hr : ExecRandBounded (B := wordBasis false) 5 2 (.rand 0 0) x₁
      (ProbComp.unifFin 2 >>= fun k => pure (x₁.set 0 k.val, 1)) :=
    ExecRandBounded.rand (dst := 0) (src := 0) (by simp [x₁, Fits])
  simpa [bind_assoc] using ExecRandBounded.seq (m₂ := fun _ => pure (zeroData 2, 1)) hr
    fun z hz => by
      obtain ⟨k, -, rfl⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hz
      have hset : (x₁.set 0 k.val).set 0 0 = zeroData 2 := by
        ext i
        · fin_cases i <;> simp [x₁, zeroData]
        · rfl
      exact ExecRandBounded.op (B := wordBasis false) (w := 5) (L := 2) (o := .const 0 0)
        (y := zeroData 2) trivial (by rw [← hset]; simp [Op.eval, Data.put, Fits])

example (out : Fin (randBidirRegs 2 2 1)) :
    let c := constLoopUntilRandCode
    let tgt := initBidir 2 (oversampleCap 2 1) 1 5
    AlmostSurelyHalts 3 ((compileCodeRand false 2 1 c).program out) ⟨0, tgt⟩ ∧
      AddressSpace.PeakFrontierLe 3
        (AddressSpace.Code.ofCode (σ := AddressSpace.singleResizableSig) () rfl
          (compileCodeRand false 2 1 c)).program
        ⟨0, ⟨tgt.regs, fun _ => ⟨3, 5, tgt.mem⟩⟩⟩ (fun _ => 5) ∧
      ∀ t v d, RandCfg.halted v d ∈
          (evalRand 3 ((compileCodeRand false 2 1 c).program out) t ⟨0, tgt⟩).support →
        ∀ addr, 5 ≤ addr → d.mem addr = tgt.mem addr := by
  let x₁ := (zeroData 2).set 0 2
  have hop : ExecRandBounded (B := wordBasis false) 5 2 (.op (.const 0 2)) (zeroData 2)
      (pure (x₁, 1)) := .op trivial (by simp [Op.eval, Data.put, Fits, x₁])
  have hloop : ExecRandBounded (B := wordBasis false) 5 2
      (.loopUntil (.eq 0 1) (.seq (.rand 0 0) (.op (.const 0 0)))) x₁
      (ProbComp.unifFin 2 >>= fun _ => pure (zeroData 2, 5)) := by
    simpa [bind_assoc] using exec_constLoopUntilRandBody.loopUntil_iter
      (by simp [Cond.Holds, zeroData]) (m₂ := fun _ => pure (zeroData 2, 1)) fun z hz => by
        obtain ⟨_, -, rfl⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hz
        exact .loopUntil_exit (by simp [Cond.Holds, zeroData])
  have h : ExecRandBounded (B := wordBasis false) 5 2 constLoopUntilRandCode (zeroData 2)
      (ProbComp.unifFin 2 >>= fun _ => pure (zeroData 2, 6)) := by
    simpa [bind_assoc, constLoopUntilRandCode] using ExecRandBounded.seq
      (m₂ := fun _ => ProbComp.unifFin 2 >>= fun _ => pure (zeroData 2, 5)) hop fun z hz => by
        obtain rfl : z = (x₁, 1) := by simpa using hz
        exact hloop
  obtain ⟨-, hhalt, hfr, hup, -, -, -⟩ := compileCodeRand_program (C := 2) (a := 1) (base := 1)
    (w₂ := 3) (by omega) (by omega) (by decide) out
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    (.of_execRandBounded h)
  exact ⟨hhalt, hfr, hup⟩

example (out : Fin (randBidirRegs 2 2 0)) (y : Data 2) :
    let c := constRandCode false 2
    let tgt := initBidir 2 (oversampleCap 2 0) 1 5
    let x₁ := (zeroData 2).set 0 2
    let m : ProbComp (Data 2 × ℕ) := ProbComp.unifFin 2 >>= fun k => pure (x₁.set 0 k.val, 2)
    (⨆ t : ℕ, (evalRand 3 ((compileCodeRand false 2 0 c).program out) t ⟨0, tgt⟩).toOuterMeasure
      (bidirHaltedFiber 2 2 0 1 2 5 3 (fun _ => 0) (fun _ => 0) y)) =
      (Prod.fst <$> m).eval y := by
  obtain ⟨-, -, -, -, -, -, hfib⟩ :=
    compileCodeRand_program (C := 2) (a := 0) (base := 1) (w₂ := 3) (by omega) (by omega)
      (by decide) out (zero_bidirBounded (by decide) (by decide))
      (zero_bidirRel (by omega) (by decide) (by decide))
      (.of_execRandBounded (exec_constRand false (w₁ := 5) (S := 2) (b := 2) (by decide)))
  exact hfib y

example (out : Fin (randBidirRegs 2 1 1)) :
    let tgt := initBidir 2 (oversampleCap 1 1) 1 2
    RandFaultFree 4 ((compileCodeRandExpected false 1 (constRandCode false 2)).program out)
      ⟨0, tgt⟩ :=
  (compileCodeRand_program (C := 1) (a := 1) (base := 1) (w₂ := 4) (by omega) (by omega)
    (by decide) out (zero_bidirBounded (by decide) (by decide))
    (zero_bidirRel (by omega) (by decide) (by decide))
    (.of_execRandBounded (exec_constRand false (w₁ := 2) (S := 2) (b := 2) (by decide)))).1

/-- Shrinking-regime (`w₁ = 5 → w₂ = 3`) `ExecCodeDistBounded.loopUntil_iter` derivation lifted
directly through `compileCodeRand_execCodeDist`. -/
example :
    let c := constLoopUntilRandCode
    let tgt := initBidir 2 (oversampleCap 2 0) 1 5
    ∃ μ, ExecCodeDist 3 (compileCodeRand false 2 0 c) tgt μ
        (randMultiStepFactor 2 0 (maxConstBits c) * 6 + 2) ∧
      μ.map (fun z => decodeMultiData 2 (3 * oversampleCap 2 0) 1 2 5 3 (fun _ => 0)
        (z.comap (Fin.castAdd 2))) = PMF.pure (zeroData 2) := by
  let x₁ := (zeroData 2).set 0 2
  have hop : ExecCodeDistBounded (B := wordBasis false) 5 2 (.op (.const 0 2)) (zeroData 2)
      (PMF.pure x₁) 1 := by
    have h0 : ExecRandBounded (B := wordBasis false) 5 2 (.op (.const 0 2)) (zeroData 2)
        (pure (x₁, 1)) := .op trivial (by simp [Op.eval, Data.put, Fits, x₁])
    exact (ExecCodeDistBounded.of_execRandBounded h0).congr_dist (by simp) (by simp)
  have hbody : ExecCodeDistBounded (B := wordBasis false) 5 2
      (.seq (.rand 0 0) (.op (.const 0 0))) x₁ (PMF.pure (zeroData 2)) 2 :=
    (ExecCodeDistBounded.of_execRandBounded exec_constLoopUntilRandBody).congr_dist (by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const])
      (by simp [ProbComp.expect_map])
  have hloop : ExecCodeDistBounded (B := wordBasis false) 5 2
      (.loopUntil (.eq 0 1) (.seq (.rand 0 0) (.op (.const 0 0)))) x₁ (PMF.pure (zeroData 2)) 5 :=
    (ExecCodeDistBounded.loopUntil_iter (μl := fun _ => PMF.pure (zeroData 2)) (Tl := fun _ => 1)
      (by simp [Cond.Holds, x₁, zeroData]) hbody fun y hy => by
        obtain rfl : y = zeroData 2 := by simpa using hy
        exact .loopUntil_exit (by simp [Cond.Holds, zeroData])).congr_dist (by simp) (by
          simp
          norm_num)
  have h : ExecCodeDistBounded (B := wordBasis false) 5 2 constLoopUntilRandCode (zeroData 2)
      (PMF.pure (zeroData 2)) 6 :=
    (hop.seq_pure hloop).mono (by norm_num)
  obtain ⟨μ, hμ, -, hmap⟩ := compileCodeRand_execCodeDist (C := 2) (a := 0) (base := 1) (w₂ := 3)
    (by omega) (by omega) (by decide) (zero_bidirBounded (by decide) (by decide))
    (zero_bidirRel (by omega) (by decide) (by decide)) h
  exact ⟨μ, by simpa using hμ, hmap⟩

/-- Geometric retry loop: initialize `regs 1 := 1`, `regs 0 := 1`, then draw
`regs 0 ← Uniform({0, 1})` until `regs 0 ≠ regs 1`. The regression proves an expected cost of
at most 10 before the final halt, with a deterministic exit state. -/
private def geometricRetryCode (isExact : Bool) : Code (wordBasis isExact) 2 :=
  .seq (.op (.const 1 1)) (.seq (.op (.const 0 1)) (.loop (.eq 0 1) (.rand 0 1)))

private theorem exec_geometricRetry (isExact : Bool) {w₁ S : ℕ} (hw₁ : 1 ≤ w₁) :
    ExecCodeDistBounded w₁ S (geometricRetryCode isExact) (zeroData 2)
      (PMF.pure ((zeroData 2).set 1 1)) 10 := by
  let s_exit : Data 2 := (zeroData 2).set 1 1
  let s_loop : Data 2 := s_exit.set 0 1
  have h1 : (1 : ℕ) < 2 ^ w₁ := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega) hw₁)
  have hset0 : s_loop.set 0 0 = s_exit := by
    ext i
    · fin_cases i <;> simp [s_loop, s_exit, zeroData]
    · rfl
  have hset1 : s_loop.set 0 1 = s_loop := by
    ext i
    · fin_cases i <;> simp [s_loop, s_exit, zeroData]
    · rfl
  have hop1 : ExecCodeDistBounded (B := wordBasis isExact) w₁ S (.op (.const 1 1)) (zeroData 2)
      (PMF.pure s_exit) 1 := by
    have h0 : ExecRandBounded (B := wordBasis isExact) w₁ S (.op (.const 1 1)) (zeroData 2)
        (pure (s_exit, 1)) := .op trivial (by simp [Op.eval, Data.put, Fits, h1, s_exit])
    exact (ExecCodeDistBounded.of_execRandBounded h0).congr_dist (by simp) (by simp)
  have hop2 : ExecCodeDistBounded (B := wordBasis isExact) w₁ S (.op (.const 0 1)) s_exit
      (PMF.pure s_loop) 1 := by
    have h0 : ExecRandBounded (B := wordBasis isExact) w₁ S (.op (.const 0 1)) s_exit
        (pure (s_loop, 1)) := .op trivial (by simp [Op.eval, Data.put, Fits, h1, s_loop])
    exact (ExecCodeDistBounded.of_execRandBounded h0).congr_dist (by simp) (by simp)
  let μ_body : Data 2 → PMF (Data 2) := fun z =>
    (ProbComp.unifFin 1).eval.map fun k => z.set 0 k.val
  have hrand : ExecCodeDistBounded (B := wordBasis isExact) w₁ S (.rand 0 1) s_loop
      (μ_body s_loop) 1 := by
    have hr : ExecRandBounded (B := wordBasis isExact) w₁ S (.rand 0 1) s_loop
        (ProbComp.unifFin 1 >>= fun k => pure (s_loop.set 0 k.val, 1)) :=
      ExecRandBounded.rand (dst := 0) (src := 1) (by simp [s_loop, s_exit, Fits, h1])
    refine (ExecCodeDistBounded.of_execRandBounded hr).congr_dist ?_ ?_
    · simp [μ_body, ProbComp.eval_map]
    · simp [ProbComp.expect_map]
  have hinv : ∀ z, z = s_loop → Cond.Holds (.eq 0 1) z →
      ∀ y ∈ (μ_body z).support,
        Cslib.Probability.PMF.LoopStateInv (Cond.Holds (.eq 0 1)) (· = s_loop) (· = s_exit) y := by
    rintro _ rfl _ y hy
    rw [PMF.support_map] at hy
    obtain ⟨k, -, rfl⟩ := hy
    fin_cases k
    · exact Or.inr ⟨by simp [Cond.Holds, hset0, s_exit, zeroData], hset0⟩
    · exact Or.inl ⟨by simp [Cond.Holds, hset1, s_loop, s_exit], hset1⟩
  have hp_exit : ∀ z, z = s_loop → Cond.Holds (.eq 0 1) z →
      (1 / 2 : ENNReal) ≤ (μ_body z).toOuterMeasure {y | ¬Cond.Holds (.eq 0 1) y} := by
    classical
    rintro _ rfl _
    have hmem : s_exit ∈ {y : Data 2 | ¬Cond.Holds (.eq 0 1) y} := by
      simp [Cond.Holds, s_exit, zeroData]
    calc (1 / 2 : ENNReal)
        = (ProbComp.unifFin 1).eval (0 : Fin 2) := by
          simp [one_div]
      _ ≤ (μ_body s_loop) s_exit := by
          rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
          simp [hset0]
      _ = (μ_body s_loop).toOuterMeasure {s_exit} := (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ (μ_body s_loop).toOuterMeasure {y | ¬Cond.Holds (.eq 0 1) y} :=
          MeasureTheory.OuterMeasure.mono _ (Set.singleton_subset_iff.mpr hmem)
  have hloop_raw := ExecCodeDistBounded.loop_geometric (w := w₁) (L := S)
    (cond := .eq 0 1) (body := (.rand 0 1 : Code (wordBasis isExact) 2))
    (fun z => z = s_loop) (fun z => z = s_exit) (μ_body := μ_body) (T_body := fun _ => 1)
    (B_body := 1) (p_exit := 1 / 2) (by norm_num) (by simp)
    (by rintro _ rfl _; exact hrand) (by intros; exact le_rfl) hinv hp_exit
    (Or.inl ⟨by simp [Cond.Holds, s_loop, s_exit], rfl⟩)
  have hdist : Cslib.Probability.PMF.loopExit (Cond.Holds (.eq 0 1)) μ_body s_loop =
      PMF.pure s_exit := by
    rw [← PMF.bind_pure (Cslib.Probability.PMF.loopExit (Cond.Holds (.eq 0 1)) μ_body s_loop),
      Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure s_exit) fun z hz =>
        congrArg PMF.pure (Cslib.Probability.PMF.mem_support_loopExit (by norm_num) hinv hp_exit
          (Or.inl ⟨by simp [Cond.Holds, s_loop, s_exit], rfl⟩) hz).1.2,
      PMF.bind_const]
  have hcost : ((1 : ENNReal) + 2) / (1 / 2) + 2 = 8 := by
    rw [ENNReal.div_eq_inv_mul, one_div, inv_inv]
    norm_num
  have hloop : ExecCodeDistBounded (B := wordBasis isExact) w₁ S (.loop (.eq 0 1) (.rand 0 1))
      s_loop (PMF.pure s_exit) 8 :=
    hloop_raw.congr_dist hdist (le_of_eq hcost)
  exact (hop1.seq_pure (hop2.seq_pure hloop)).mono (by norm_num)

-- The bound also applies directly to the compiled tail sum, without a finite-tree premise.
example (out : Fin 2) :
    expectedTime 5 ((geometricRetryCode false).program out) ⟨0, zeroData 2⟩ ≤ 10 + 1 :=
  ((exec_geometricRetry false (w₁ := 5) (S := 2) (by decide)).toExecCodeDist.program_halts out).1

/-- Shrinking-regime (`w₁ = 5 → w₂ = 3`, `a = 0`) Las Vegas retry-loop lifting via
`compileCodeRand_program`: almost-sure halting, tight packed frontier, upper-memory preservation,
finite expected time, and exact halting-fiber probability `1` on the exit state. -/
example (out : Fin (randBidirRegs 2 2 0)) :
    let c := geometricRetryCode false
    let tgt := initBidir 2 (oversampleCap 2 0) 1 5
    let p := (compileCodeRand false 2 0 c).program out
    let L := 1 + packedWords 2 5 3
    AlmostSurelyHalts 3 p ⟨0, tgt⟩ ∧
      AddressSpace.PeakFrontierLe 3
        (AddressSpace.Code.ofCode (σ := AddressSpace.singleResizableSig) () rfl
          (compileCodeRand false 2 0 c)).program
        ⟨0, ⟨tgt.regs, fun _ => ⟨3, L, tgt.mem⟩⟩⟩ (fun _ => L) ∧
      (∀ t v d, RandCfg.halted v d ∈ (evalRand 3 p t ⟨0, tgt⟩).support →
        ∀ addr, L ≤ addr → d.mem addr = tgt.mem addr) ∧
      expectedTime 3 p ⟨0, tgt⟩ ≤ (randMultiStepFactor 2 0 (maxConstBits c) * 10 + 2) + 1 ∧
      (⨆ t : ℕ, (evalRand 3 p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber 2 2 0 1 2 5 3 (fun _ => 0) (fun _ => 0) ((zeroData 2).set 1 1))) = 1 := by
  obtain ⟨-, hhalt, hfr, hup, hexp, -, hfib⟩ :=
    compileCodeRand_program (C := 2) (a := 0) (base := 1)
    (w₂ := 3) (by omega) (by omega) (by decide) out (zero_bidirBounded (by decide) (by decide))
    (zero_bidirRel (by omega) (by decide) (by decide))
    (exec_geometricRetry false (w₁ := 5) (S := 2) (by omega))
  exact ⟨hhalt, hfr, hup, by simpa using hexp,
    by simpa [zeroData, initBidir] using hfib ((zeroData 2).set 1 1)⟩

/-- Growing-regime (`w₁ = 2 → w₂ = 4`, `a = 1`) Las Vegas retry-loop lifting via
`compileCodeRand_program`: fault-freedom, almost-sure halting, finite expected time, and exact
halting-fiber probability `1` on the exit state. -/
example (out : Fin (randBidirRegs 2 1 1)) :
    let c := geometricRetryCode false
    let tgt := initBidir 2 (oversampleCap 1 1) 1 2
    let p := (compileCodeRandExpected false 1 c).program out
    RandFaultFree 4 p ⟨0, tgt⟩ ∧
      AlmostSurelyHalts 4 p ⟨0, tgt⟩ ∧
      expectedTime 4 p ⟨0, tgt⟩ ≤ (singleStepFactor * 10 + randBidirOverhead 2 1 1) + 1 ∧
      (⨆ t : ℕ, (evalRand 4 p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber 2 1 1 1 2 2 4 (fun _ => 0) (fun _ => 0) ((zeroData 2).set 1 1))) = 1 := by
  obtain ⟨hff, hhalt, -, -, hexp, -, hfib⟩ := compileCodeRand_program (C := 1) (a := 1) (base := 1)
    (w₂ := 4) (by omega) (by omega) (by decide) out (zero_bidirBounded (by decide) (by decide))
    (zero_bidirRel (by omega) (by decide) (by decide))
    (exec_geometricRetry false (w₁ := 2) (S := 2) (by omega))
  exact ⟨hff, hhalt, by simpa using hexp,
    by simpa [zeroData, initBidir, compileCodeRandExpected] using hfib ((zeroData 2).set 1 1)⟩

end CslibFrontierTests.WordRAMWordSizeCompile
