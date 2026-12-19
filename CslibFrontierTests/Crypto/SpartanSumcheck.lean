/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS
public import CslibFrontier.Crypto.Protocols.Spartan.NIZK
public import CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding
public import CslibFrontier.Crypto.Protocols.Spartan.ZKCore
public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Witnesses for Spartan R1CS, Multilinear PCS, ZK Blinding, and Fiat–Shamir NIZKs

External-module tests for `CslibFrontier.Crypto.Protocols.SpartanSumcheck`,
`CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS`,
`CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding`,
`CslibFrontier.Crypto.Protocols.Spartan.NIZK`, and
`CslibFrontier.Crypto.Protocols.Spartan.ZKCore` (compiled without `import all`):

* `spartanExampleR1CS`, `spartanExampleSatWitness`, `spartanExampleUnsatWitness`: concrete
  4-constraint cubic R1CS instance over `ZMod 17` (`s = 2`) exercising `directMultilinearPCS`
  with checked satisfiability (`spartanExample_sat`), non-satisfiability (`spartanExample_unsat`),
  perfect completeness (`spartanExample_complete`), and `13 / 17` soundness
  (`spartanExample_sound_le`).
* `spartanAffineTestR1CS`, `spartanAffineTestSatInstance`: concrete sparse affine R1CS instance
  `w₀^2 = 1 + io` over `ZMod 101` (`s = 1, k = 1`) exercising `spartanSparkPCS_complete`,
  `spartanSparkPCS_knowledgeSound_le` (`58 / 101 < 1`), `pedersenMultilinearPCS_perfectHiding`,
  `pedersenMaskPCS_perfectHiding`, and both outer (`d = 3`, `7 / 101 < 1`) and inner (`d = 2`,
  non-vacuous `spartanInnerRelIn`, `5 / 101 < 1`) ZK-blinded Spartan sumchecks.
* `spartanNIZKTestR1CS`, `spartanNIZKTestSatInstance`: concrete sparse affine R1CS instance over
  `ZMod 1009` (`s = 1, k = 1`) exercising `spartanNIZK_complete_rom`,
  `spartanNIZK_knowledgeSound_rom` (`< 1 / 2`, unconditional in `prf`), `spartanNIZK_sound_rom`
  (`< 1 / 2`, unconditional in `prf`), `vectorPedersenCommit_unpredictable` (`≤ 1 / 1009`), and
  `spartanZKCore_complete` / `spartanZKCore_perfectHVZK`.
-/

public section

namespace CslibFrontierTests.Crypto.SpartanSumcheck

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Interactive Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.Spartan
open scoped ENNReal NNReal

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete 4-constraint cubic R1CS instance over `ZMod 17` (`s = 2`). -/
def spartanExampleR1CS : SpartanR1CS (ZMod 17) 2 where
  A x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  false, true  => 1
    | true,  false, true,  false => 1
    | true,  true,  true,  true  => 1
    | true,  true,  false, true  => 1
    | _,     _,     _,     _     => 0
  B x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  false, true  => 1
    | true,  false, false, true  => 1
    | true,  true,  false, false => 1
    | _,     _,     _,     _     => 0
  C x y := match x 0, x 1, y 0, y 1 with
    | false, false, false, false => 1
    | false, true,  true,  false => 1
    | true,  false, true,  true  => 1
    | true,  true,  false, false => 13
    | _,     _,     _,     _     => 0

/-- Satisfying witness `(1, 3, 9, 10)` for `spartanExampleR1CS`. -/
def spartanExampleSatWitness : (Fin 2 → Bool) → ZMod 17 :=
  fun y => match y 0, y 1 with
    | false, false => 1
    | false, true  => 3
    | true,  false => 9
    | true,  true  => 10

/-- Unsatisfying witness `(1, 3, 9, 11)` for `spartanExampleR1CS`. -/
def spartanExampleUnsatWitness : (Fin 2 → Bool) → ZMod 17 :=
  fun y => match y 0, y 1 with
    | false, false => 1
    | false, true  => 3
    | true,  false => 9
    | true,  true  => 11

theorem spartanExample_sat : spartanExampleR1CS.Sat spartanExampleSatWitness := by
  have h : ∀ x : Fin 2 → Bool,
      matVec spartanExampleR1CS.A spartanExampleSatWitness x *
        matVec spartanExampleR1CS.B spartanExampleSatWitness x =
      matVec spartanExampleR1CS.C spartanExampleSatWitness x := by
    decide
  exact h

theorem spartanExample_unsat : ¬ spartanExampleR1CS.Sat spartanExampleUnsatWitness := by
  intro h
  have h2 := h ![true, false]
  revert h2
  decide

theorem spartanExample_complete :
    (spartanIOP (directMultilinearPCS (ZMod 17) 2) spartanExampleR1CS
        spartanExampleSatWitness ()).Complete
      World.plain (fun _ _ => spartanExampleR1CS.Sat spartanExampleSatWitness) Accept 0 := by
  exact spartanIOP_complete (directMultilinearPCS (ZMod 17) 2) (fun _ _ => rfl)
    (directMultilinearPCS_evalComplete (ZMod 17) 2)
    (directMultilinearPCS_evalComplete (ZMod 17) 2).openValueCorrect
    spartanExampleR1CS spartanExampleSatWitness () (degreeOf_multilinearExtension_le_one _)

theorem spartanExample_sound_le {α : Type} :
    ∀ P : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec (ZMod 17) Unit 2) α),
      ((World.plain.eval
          ((spartanVerifier (directMultilinearPCS (ZMod 17) 2) spartanExampleR1CS
              ((directMultilinearPCS (ZMod 17) 2).commit
                (multilinearExtension spartanExampleUnsatWitness) ())).execute ()
            P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
        (13 : ℝ) / 17 := by
  intro P
  have h := spartanIOP_sound_le (directMultilinearPCS (ZMod 17) 2) (fun _ _ => rfl)
    (directMultilinearPCS_evalComplete (ZMod 17) 2)
    (directMultilinearPCS_extractable (ZMod 17) 2).evaluationBinding
    spartanExampleR1CS spartanExampleUnsatWitness ()
    (degreeOf_multilinearExtension_le_one _)
    spartanExample_unsat P
  refine h.trans_eq ?_
  rw [ZMod.card 17]
  norm_num

/-! ### External-module witnesses for PCS-compiled Spartan+Spark and ZK blinding (`ZMod 101`) -/

local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private theorem testCharBound : ringChar (ZMod 101) = 0 ∨ 2 ^ (1 + 1) ≤ ringChar (ZMod 101) :=
  Or.inr (by rw [ZMod.ringChar_zmod_n]; norm_num)

private theorem testSparkCharBound : 2 ^ 1 < ringChar (ZMod 101) := by
  rw [ZMod.ringChar_zmod_n]; norm_num

private theorem testTwoNeZero : (2 : ZMod 101) ≠ 0 := by decide

/-- Concrete `ZMod 101` hypercube address embedding (`s + 1 = 2`). -/
def testAddrEnc : (Fin 2 → Bool) ↪ ZMod 101 :=
  addrEncBits (s := 2) (F := ZMod 101) testCharBound

/-- Concrete sparse affine R1CS encoding `w₀^2 = 1 + io` over `ZMod 101` (`s = 1, k = 1`). -/
def spartanAffineTestR1CS : SparseAffineR1CS (ZMod 101) 1 1 where
  A :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  B :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  C :=
    { row := fun _ => ![false, false]
      col := fun j => if j 0 then ![false, true] else ![false, false]
      val := fun _ => 1 }

/-- Satisfiable sparse affine instance (`io = 3`, solved by `w₀ = 2`). -/
def spartanAffineTestSatInstance : SparseAffineInstance (ZMod 101) 1 1 :=
  ⟨spartanAffineTestR1CS, fun _ => 3⟩

/-- Witness `w ≡ 2` satisfies `spartanAffineTestSatInstance`. -/
theorem spartanAffineTestSat_holds : spartanAffineTestSatInstance.Sat (fun _ => 2) := by
  intro x
  fin_cases x <;> decide

/-- PCS-compiled Spartan+Spark achieves exact `0`-error completeness with `directMultilinearPCS`. -/
theorem spartanSparkPCS_test_complete :
    (spartanSparkPCS 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)
        (pure ())).Complete World.plain SparseAffineInstance.Sat Accept 0 :=
  spartanSparkPCS_complete 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1) (pure ())
    (fun _ _ => rfl) (directMultilinearPCS_evalComplete (ZMod 101) 1)
    (fun w => degreeOf_multilinearExtension_le_one w)

/-- PCS-compiled Spartan+Spark achieves nontrivial `< 1` straight-line knowledge soundness
(`58 / 101 < 1`) over `ZMod 101`. -/
theorem spartanSparkPCS_test_knowledgeSound_lt_one
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec (ZMod 101) (MvPolynomial (Fin 1) (ZMod 101)) Unit 1 1) Unit)) :
    ((World.plain.eval ((spartanSparkPCSVerifier 1 testAddrEnc
        (directMultilinearPCS (ZMod 101) 1)).execute spartanAffineTestSatInstance P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ spartanAffineTestSatInstance.Sat
          (spartanSparkPCSExtractor (tableOfPoly (F := ZMod 101) (s := 1))
            spartanAffineTestSatInstance r.transcript ())}).toReal ≤ (58 : ℝ) / 101 ∧
      (58 : ℝ) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  have h := spartanSparkPCS_knowledgeSound_le 1 testAddrEnc (directMultilinearPCS (ZMod 101) 1)
    (directMultilinearPCS_extractable (ZMod 101) 1) testSparkCharBound
    spartanAffineTestSatInstance P
  refine h.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

/-- Concrete `PedersenMultilinearKey` over `ZMod 101` (`s = 1`). -/
def testPedersenMLKey : PedersenMultilinearKey (ZMod 101) (ZMod 101) 1 where
  gens b := if b 0 then 7 else 3
  blind := 1

/-- Concrete `PedersenMaskKey` over `ZMod 101` (`n = 2, d = 3`). -/
def testPedersenMaskKey3 : PedersenMaskKey (ZMod 101) (ZMod 101) 2 3 where
  gens
    | .inl () => 5
    | .inr (i, j) => ((i.val + 1) * (j.val + 2) : ZMod 101)
  blind := 1

/-- Concrete `PedersenMaskKey` over `ZMod 101` (`n = 2, d = 2`). -/
def testPedersenMaskKey2 : PedersenMaskKey (ZMod 101) (ZMod 101) 2 2 where
  gens
    | .inl () => 11
    | .inr (i, j) => ((i.val + 2) * (j.val + 3) : ZMod 101)
  blind := 1

/-- Exact `PerfectHiding` witness for `pedersenMultilinearPCS` over `ZMod 101`. -/
theorem pedersenMultilinear_test_perfectHiding :
    (pedersenMultilinearPCS testPedersenMLKey).PerfectHiding (ProbComp.uniform (ZMod 101)) :=
  pedersenMultilinearPCS_perfectHiding testPedersenMLKey fun b =>
    ⟨testPedersenMLKey.gens b, by simp [testPedersenMLKey]⟩

/-- Exact `PerfectHiding` witness for `pedersenMaskPCS` over `ZMod 101`. -/
theorem pedersenMask_test_perfectHiding :
    (pedersenMaskPCS testPedersenMaskKey3).PerfectHiding (ProbComp.uniform (ZMod 101)) :=
  pedersenMaskPCS_perfectHiding testPedersenMaskKey3 fun idx =>
    ⟨testPedersenMaskKey3.gens idx, by simp [testPedersenMaskKey3]⟩

/-- Exact `PerfectHVZK` witness for `spartanOuterZKSumcheck` (`d = 3`) over `ZMod 101`. -/
theorem spartanOuterZK_test_perfectHVZK :
    (spartanOuterZKSumcheck (k := 1) (pedersenMaskPCS testPedersenMaskKey3)
        (ProbComp.uniform (ZMod 101))).PerfectHVZK
      (fun p w => p.1.Sat w)
      (zkSumcheckSim (pedersenMaskPCS testPedersenMaskKey3) (ProbComp.uniform (ZMod 101)) 3
        (fun _ => 0)) :=
  spartanOuterZKSumcheck_perfectHVZK (pedersenMaskPCS testPedersenMaskKey3)
    (ProbComp.uniform (ZMod 101)) testTwoNeZero pedersenMask_test_perfectHiding fun a => ⟨a, rfl⟩

/-- Non-vacuous soundness witness (`7 / 101 < 1`) for `spartanOuterZKSumcheck` with `directMaskPCS`
on the unsatisfying zero witness `w = 0` at `τ = 0`. -/
theorem spartanOuterZK_test_sound_lt_one {α : Type}
    (Pstar : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (zkSumcheckSpec (ZMod 101) (MaskCoins (ZMod 101) 2 3) 2) α)) :
    ((World.plain.eval (((spartanOuterZKSumcheck (k := 1) (directMaskPCS (ZMod 101) 2 3)
        (pure ())).verifier).execute (spartanAffineTestSatInstance, fun _ => 0)
        Pstar)).toOuterMeasure
      {r | ∃ y ∈ {y | zkSumcheckRelOut (directMaskPCS (ZMod 101) 2 3) 3
          (fun p _ => affineOuterPoly p.1 (fun _ => 0) p.2) y ()}, r.output = some y}).toReal ≤
        (7 : ℝ) / 101 ∧ (7 : ℝ) / 101 < 1 := by
  have hfalse :
      Sumcheck.partialSum
        (affineOuterPoly spartanAffineTestSatInstance (fun _ => 0) (fun _ => 0)) Fin.elim0 ≠ 0 := by
    rw [Sumcheck.partialSum_zero_eq_sum]
    have heval : ∀ b : Fin 2 → Bool,
        MvPolynomial.eval (bitPoint (R := ZMod 101) b)
          (affineOuterPoly spartanAffineTestSatInstance (fun _ => 0) (fun _ => 0)) =
        if b = ![false, false] then -4 else 0 := by
      intro b
      simp only [affineOuterPoly, map_mul, map_sub, eval_eqPoly, eval_multilinearExtension]
      fin_cases b <;> decide
    simp_rw [heval]
    decide
  refine ⟨?_, by norm_num⟩
  have hsnd := zkSumcheck_sound_le (directMaskPCS (ZMod 101) 2 3)
    (directMaskPCS_commitmentBinding 2 3) 3
    (fun _ : SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101) => (0 : ZMod 101))
    (fun p => affineOuterPoly p.1 (fun _ => 0) p.2)
    (fun p i => degreeOf_affineOuterPoly_le p.1 (fun _ => 0) p.2 i)
    (spartanAffineTestSatInstance, fun _ => 0) hfalse Pstar
  rw [spartanOuterZKSumcheck_verifier]
  refine hsnd.trans_eq ?_
  rw [ZMod.card 101]
  norm_num

/-- Non-vacuous completeness and exact `PerfectHVZK` witness for `spartanInnerZKSumcheck` (`d = 2`)
on `spartanInnerRelIn` over `ZMod 101`. -/
theorem spartanInnerZK_test_complete_and_perfectHVZK :
    let Com := pedersenMaskPCS testPedersenMaskKey2
    let p : SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101) × (Fin 3 → ZMod 101) :=
      (spartanAffineTestSatInstance, fun _ => 0, fun _ => 1)
    let w : (Fin 1 → Bool) → ZMod 101 := fun _ => 2
    let vTrue := Sumcheck.partialSum (affineInnerPoly p.1 w p.2.1 p.2.2) Fin.elim0
    spartanInnerRelIn p (w, vTrue) ∧ ¬ spartanInnerRelIn p (w, vTrue + 1) ∧
      (spartanInnerZKSumcheck (k := 1) Com (ProbComp.uniform (ZMod 101))).Complete World.plain
        spartanInnerRelIn
        (zkSumcheckRelOut Com 2
          (fun (x, rx, r) (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim)) 0 ∧
      (spartanInnerZKSumcheck (k := 1) Com (ProbComp.uniform (ZMod 101))).PerfectHVZK
        spartanInnerRelIn (zkSumcheckSim Com (ProbComp.uniform (ZMod 101)) 2 (fun _ => 0)) := by
  intro Com p w vTrue
  have hhide : Com.PerfectHiding (ProbComp.uniform (ZMod 101)) :=
    pedersenMaskPCS_perfectHiding testPedersenMaskKey2 fun idx =>
      ⟨testPedersenMaskKey2.gens idx, by simp [testPedersenMaskKey2]⟩
  refine ⟨rfl, fun h => by simp [spartanInnerRelIn, vTrue] at h,
    spartanInnerZKSumcheck_complete Com (ProbComp.uniform (ZMod 101)) testTwoNeZero
      fun a => ⟨a, rfl⟩,
    spartanInnerZKSumcheck_perfectHVZK Com (ProbComp.uniform (ZMod 101)) testTwoNeZero hhide
      fun a => ⟨a, rfl⟩⟩

/-- Non-vacuous soundness witness (`5 / 101 < 1`) for the exact same `spartanInnerZKSumcheck`
verifier on a false inner-sum claim `vClaim = vTrue + 1` via `directMaskPCS`. -/
theorem spartanInnerZK_test_sound_lt_one {α : Type}
    (Pstar : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (zkSumcheckSpec (ZMod 101) (MaskCoins (ZMod 101) 2 2) 2) α)) :
    let p : SparseAffineInstance (ZMod 101) 1 1 × (Fin 2 → ZMod 101) × (Fin 3 → ZMod 101) :=
      (spartanAffineTestSatInstance, fun _ => 0, fun _ => 1)
    let w : (Fin 1 → Bool) → ZMod 101 := fun _ => 2
    let vBad := Sumcheck.partialSum (affineInnerPoly p.1 w p.2.1 p.2.2) Fin.elim0 + 1
    ((World.plain.eval (((spartanInnerZKSumcheck (k := 1) (directMaskPCS (ZMod 101) 2 2)
        (pure ())).verifier).execute p Pstar)).toOuterMeasure
      {r | ∃ y ∈ {y | zkSumcheckRelOut (directMaskPCS (ZMod 101) 2 2) 2
          (fun (x, rx, r) _ => affineInnerShiftedPoly x w rx r vBad) y ()},
        r.output = some y}).toReal ≤ (5 : ℝ) / 101 ∧ (5 : ℝ) / 101 < 1 := by
  intro p w vBad
  have hfalse : ¬ spartanInnerRelIn p (w, vBad) := fun h => by
    simp [spartanInnerRelIn, vBad] at h
  refine ⟨?_, by norm_num⟩
  have hsnd := (spartanInnerZKSumcheck_rbrSound (k := 1) (directMaskPCS (ZMod 101) 2 2) (pure ())
    testTwoNeZero (directMaskPCS_commitmentBinding 2 2) w vBad).sound p hfalse α Pstar
  rw [sum_zkSumcheckRbrError] at hsnd
  have htoReal :
      ((World.plain.eval (((spartanInnerZKSumcheck (k := 1) (directMaskPCS (ZMod 101) 2 2)
          (pure ())).verifier).execute p Pstar)).toOuterMeasure
        {r | ∃ y ∈ {y | zkSumcheckRelOut (directMaskPCS (ZMod 101) 2 2) 2
            (fun (x, rx, r) _ => affineInnerShiftedPoly x w rx r vBad) y ()},
          r.output = some y}).toReal ≤
        (((2 * 2 + 1 : ℕ) : ENNReal) / Fintype.card (ZMod 101)).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hsnd
  refine htoReal.trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ZMod.card 101]
  norm_num

/-! ### External-module witnesses for Spartan BCS ROM NIZK and ZK-blinded core (`ZMod 1009`) -/

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem testCharBound1009 :
    ringChar (ZMod 1009) = 0 ∨ 2 ^ (1 + 1) ≤ ringChar (ZMod 1009) :=
  Or.inr (by rw [ZMod.ringChar_zmod_n]; norm_num)

private theorem testSparkCharBound1009 : 2 ^ 1 < ringChar (ZMod 1009) := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Concrete `ZMod 1009` hypercube address embedding (`s + 1 = 2`). -/
def testAddrEnc1009 : (Fin 2 → Bool) ↪ ZMod 1009 :=
  addrEncBits (s := 2) (F := ZMod 1009) testCharBound1009

/-- Concrete sparse affine R1CS encoding `w₀^2 = 1 + io` over `ZMod 1009` (`s = 1, k = 1`). -/
def spartanNIZKTestR1CS : SparseAffineR1CS (ZMod 1009) 1 1 where
  A :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  B :=
    { row := fun _ => ![false, false]
      col := fun _ => ![true, false]
      val := fun j => if j 0 then 0 else 1 }
  C :=
    { row := fun _ => ![false, false]
      col := fun j => if j 0 then ![false, true] else ![false, false]
      val := fun _ => 1 }

/-- Satisfiable sparse affine instance over `ZMod 1009` (`io = 3`, solved by `w₀ = 2`). -/
def spartanNIZKTestSatInstance : SparseAffineInstance (ZMod 1009) 1 1 :=
  ⟨spartanNIZKTestR1CS, fun _ => 3⟩

/-- Witness `w ≡ 2` satisfies `spartanNIZKTestSatInstance`. -/
theorem spartanNIZKTestSat_holds : spartanNIZKTestSatInstance.Sat (fun _ => 2) := by
  intro x
  fin_cases x <;> decide

/-- **BCS ROM completeness test**: the honest Spartan+Spark PCS BCS prover convinces the verifier
in the lazy two-channel ROM with probability `1` (`= PMF.pure true`). -/
theorem spartanNIZK_test_rom_complete [DecidableEq (SparseAffineInstance (ZMod 1009) 1 1)]
    (encSym :
      SpecSym (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1) →
        List Bool) (σ : ℕ) :
    bcsHonestROMGame
        (spartanNIZKIOP 1 testAddrEnc1009 (directMultilinearPCS (ZMod 1009) 1) (pure ()))
        encSym spartanNIZKTestSatInstance (fun _ => 2) σ = PMF.pure true :=
  spartanNIZK_complete_rom 1 testAddrEnc1009 (directMultilinearPCS (ZMod 1009) 1) (pure ())
    (fun _ _ => rfl) (directMultilinearPCS_evalComplete (ZMod 1009) 1)
    (fun w i => degreeOf_multilinearExtension_le_one w i) encSym spartanNIZKTestSat_holds σ

private lemma bcsBound_lt_half :
    ((10 + (4 * 1 + 6 * 1 + 16) : ℕ) : ℝ≥0∞) *
        (spartanNIZKPerRoundError (ZMod 1009) 1 1 +
          ((10 + (4 * 1 + 6 * 1 + 16) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal (ZMod 1009) 1))) +
      ((10 + (4 * 1 + 6 * 1 + 16) : ℕ) : ℝ≥0∞) *
        (((3 * (10 + (4 * 1 + 6 * 1 + 16)) +
            (4 * 1 + 6 * 1 + 16) * (10 + (4 * 1 + 6 * 1 + 16)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ 32)) < (1 : ℝ≥0∞) / 2 := by
  have hcardF : Fintype.card (ZMod 1009) = 1009 := ZMod.card 1009
  have hcardC : Fintype.card (spartanNIZKChal (ZMod 1009) 1) = 1009 ^ 3 := by
    simp [spartanNIZKChal, hcardF]
  rw [spartanNIZKPerRoundError, hcardF, hcardC]
  have hnn :
      ((36 : ℝ≥0) * ((12 : ℝ≥0) / 1009 + 36 * (1 / (1009 : ℝ≥0) ^ 3)) +
          36 * (1044 * (1 / (2 : ℝ≥0) ^ 32))) < (1 : ℝ≥0) / 2 := by
    norm_num
  have hlt :
      (((36 : ℝ≥0) * ((12 : ℝ≥0) / 1009 + 36 * (1 / (1009 : ℝ≥0) ^ 3)) +
          36 * (1044 * (1 / (2 : ℝ≥0) ^ 32)) : ℝ≥0) : ℝ≥0∞) <
        (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hnn
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlt ?_)
  · simp only [ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_div (by norm_num : (1009 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (1009 : ℝ≥0) ^ 3 ≠ 0),
      ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ^ 32 ≠ 0),
      ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one]
    norm_num
  · rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]

/-- **Concrete non-vacuous BCS ROM knowledge soundness test (`< 1 / 2`)**: for `ZMod 1009`,
`s = 1, k = 1`, `σ = 32`, and any adaptive cheating prover making at most `10` Merkle and `10`
Fiat–Shamir queries (with no path-length side condition), straight-line witness extraction fails on
an accepted proof with probability strictly less than `1 / 2`. -/
theorem spartanNIZK_test_rom_knowledgeSound_lt_half
    [DecidableEq (SparseAffineInstance (ZMod 1009) 1 1)]
    {encSym :
      SpecSym (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1) →
        List Bool}
    {decSym :
      List Bool →
        SpecSym (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1)}
    (hdec : Function.LeftInverse decSym encSym)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance (ZMod 1009) 1 1)
        (spartanNIZKChal (ZMod 1009) 1))
      (SparseAffineInstance (ZMod 1009) 1 1 ×
        BCSProof
          (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1).length
          (SpecSym (spartanSparkPCSSpec (ZMod 1009)
            (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1)))}
    (hMT : IsCostBounded bcsMTCost P 10)
    (hFS : IsCostBounded bcsFSCost P 10) :
    bcsKnowledgeSoundnessGame
        (spartanNIZKIOP 1 testAddrEnc1009 (directMultilinearPCS (ZMod 1009) 1) (pure ()))
        SparseAffineInstance.Sat (spartanNIZKExtract fun c => tableOfPoly c)
        encSym decSym none P 32 true < (1 : ℝ≥0∞) / 2 :=
  (spartanNIZK_knowledgeSound_rom 1 testAddrEnc1009
    (directMultilinearPCS (ZMod 1009) 1) (pure ())
    (directMultilinearPCS_extractable (F := ZMod 1009) 1) testSparkCharBound1009
    hdec 32 hMT hFS).trans_lt bcsBound_lt_half

/-- **Concrete non-vacuous BCS ROM language soundness test (`< 1 / 2`)**: any adaptive prover with
`t_MT ≤ 10`, `t_FS ≤ 10` convinces the verifier on an unsatisfiable instance with probability
strictly less than `1 / 2`. -/
theorem spartanNIZK_test_rom_sound_lt_half
    [DecidableEq (SparseAffineInstance (ZMod 1009) 1 1)]
    {encSym :
      SpecSym (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1) →
        List Bool}
    {decSym :
      List Bool →
        SpecSym (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1)}
    (hdec : Function.LeftInverse decSym encSym)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance (ZMod 1009) 1 1)
        (spartanNIZKChal (ZMod 1009) 1))
      (SparseAffineInstance (ZMod 1009) 1 1 ×
        BCSProof
          (spartanSparkPCSSpec (ZMod 1009) (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1).length
          (SpecSym (spartanSparkPCSSpec (ZMod 1009)
            (MvPolynomial (Fin 1) (ZMod 1009)) Unit 1 1)))}
    (hMT : IsCostBounded bcsMTCost P 10)
    (hFS : IsCostBounded bcsFSCost P 10) :
    bcsSoundnessGame
        (spartanNIZKIOP 1 testAddrEnc1009 (directMultilinearPCS (ZMod 1009) 1) (pure ()))
        encSym {x | ∃ w, x.Sat w} P 32 true < (1 : ℝ≥0∞) / 2 :=
  (spartanNIZK_sound_rom 1 testAddrEnc1009 (directMultilinearPCS (ZMod 1009) 1) (pure ())
    (directMultilinearPCS_extractable (F := ZMod 1009) 1) testSparkCharBound1009
    hdec 32 hMT hFS).trans_lt bcsBound_lt_half

/-- Concrete Pedersen multilinear witness commitment key over `G = ZMod 1009` (`s = 1`). -/
def testPedersenWKey1009 : PedersenMultilinearKey (ZMod 1009) (ZMod 1009) 1 where
  gens b := if b 0 then 3 else 5
  blind := 1

/-- Concrete Pedersen masking key over `G = ZMod 1009` (`n = 2`, degree `d`). -/
def testPedersenMaskKey1009 (d : ℕ) : PedersenMaskKey (ZMod 1009) (ZMod 1009) 2 d where
  gens
    | .inl () => 7
    | .inr (i, j) => (i.val + 1 : ZMod 1009) * (j.val + 2 : ZMod 1009)
  blind := 1

/-- External-module unpredictability witness for `vectorPedersenCommit` over `ZMod 1009`. -/
theorem vectorPedersenCommit_test_unpredictable (v : (Fin 1 → Bool) → ZMod 1009) (c : ZMod 1009) :
    ((ProbComp.eval (ProbComp.uniform (ZMod 1009))).map
      (vectorPedersenCommit testPedersenWKey1009 v)) c ≤ (1 : ℝ≥0∞) / 1009 := by
  have h := vectorPedersenCommit_unpredictable testPedersenWKey1009 (by decide) v c
  simpa only [ZMod.card 1009, Nat.cast_ofNat] using h

/-- **Composed ZK-blinded Spartan core test**: `spartanZKCore` instantiated with Pedersen witness
and outer/inner mask commitments achieves exact `0`-error completeness and exact `PerfectHVZK`. -/
theorem spartanZKCore_test_perfectHVZK :
    (spartanZKCore (k := 1) (pedersenMultilinearPCS testPedersenWKey1009)
        (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 3)) (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 2)) (ProbComp.uniform (ZMod 1009))).Complete
      World.plain SparseAffineInstance.Sat
      (zkSumcheckRelOut (pedersenMaskPCS (testPedersenMaskKey1009 2)) 2
        (fun (x, rx, r) (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim)) 0 ∧
    (spartanZKCore (k := 1) (pedersenMultilinearPCS testPedersenWKey1009)
        (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 3)) (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 2)) (ProbComp.uniform (ZMod 1009))).PerfectHVZK
      SparseAffineInstance.Sat
      (spartanZKCoreSim (pedersenMultilinearPCS testPedersenWKey1009) (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 3)) (ProbComp.uniform (ZMod 1009))
        (pedersenMaskPCS (testPedersenMaskKey1009 2)) (ProbComp.uniform (ZMod 1009))) :=
  ⟨spartanZKCore_complete _ _ _ _ _ _ (by decide) (fun a => ⟨a, rfl⟩),
    spartanZKCore_perfectHVZK _ _ _ _ _ _ (by decide)
      (pedersenMultilinearPCS_perfectHiding testPedersenWKey1009 fun b =>
        ⟨testPedersenWKey1009.gens b, by simp [testPedersenWKey1009]⟩)
      (pedersenMaskPCS_perfectHiding (testPedersenMaskKey1009 3) fun idx =>
        ⟨(testPedersenMaskKey1009 3).gens idx, by simp [testPedersenMaskKey1009]⟩)
      (pedersenMaskPCS_perfectHiding (testPedersenMaskKey1009 2) fun idx =>
        ⟨(testPedersenMaskKey1009 2).gens idx, by simp [testPedersenMaskKey1009]⟩)
      (fun w => degreeOf_multilinearExtension_le_one w)
      (fun a => ⟨a, rfl⟩) (fun a => ⟨a, rfl⟩)⟩

end CslibFrontierTests.Crypto.SpartanSumcheck
