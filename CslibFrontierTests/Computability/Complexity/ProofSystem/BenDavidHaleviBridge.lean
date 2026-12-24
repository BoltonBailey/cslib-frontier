/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Checked witnesses and non-collapse proofs for `BenDavidHaleviBridge`

Strict `module` client checks (zero `import all`, zero `native_decide`, zero `sorry`) covering:
1. Uniform `Pi1Form` / `Sigma2Form` / `Sigma2Form.fiber` witnesses on both sides of `Pi1True` /
   `Holds`, a nontrivial sound `Σ₁`-complete recursively enumerable (`IsRE`) `ArithDeductiveSystem`
   built via `reArithSystem` where `T` proves non-empty-table `Π₁⁰`/`Σ₂⁰`/`Π₂⁰` theorems,
   `(pi1TrueExtension T).ProvesPi2` strictly extends `T.ProvesPi2` via `Π₁⁰`-detachment, and
   `(pi1TrueExtension T).ProvesPi2` strictly does NOT collapse to `Pi2NegHolds`, plus negative
   minimality regressions for `Pi1TrueDetaches` and unconditional intensional non-collapse proofs
   (`diagEasyForm.desc ≠ levinSatForm.desc` and two distinct false `circuitBlockHardPi1`
   descriptions).
2. Concrete finite evaluations of `clockedGrowth` and `slowInverse` on both an empty-table
   machine (`k = 0`) and a non-empty-table 1-output machine at `k = 1`, plus concrete exponential
   growth evaluation from `exists_expGrowthDesc` (`k = 3`).
3. Disjointness of sparse-spike ("Jekyll-and-Hyde") anchors, intervals, and spikes, plus concrete
   `jekyllHydeLanguage` interval non-membership and spike membership equivalences.
4. Gödelian padded decider `godelPaddedFun` exercising both consistent and inconsistent
   contradiction-searchers at the exact refutation boundary.
5. Non-vacuous instantiations on **non-constant, non-empty decidable languages** (`evenLenLang` and
   `headTrueLang`, never `0` or `⊤`) paired with **exponential self-clocked growth** from
   `exists_expGrowthDesc` and **genuinely r.e., non-collapsing** `reArithSystem` bridge witnesses
   (and bare `ProvesPi1ImpPi2` relations) across `BlockInfinitelyOften.{mem_infinitelyOften,
   polyTimeReducible_subinterval}`, `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
   `circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
   `not_eventually_mem_useful_of_provesCircuitBlockImpliesHard`, `not_isLarge_singleton_slices`,
   and `SAT_mem_blockIO_DTIME` / `SAT_mem_blockIO_DTIME_of_*` / `mem_NP_subinterval_of_SAT_blockIO`.
-/

namespace CslibFrontierTests.BenDavidHaleviBridge

open Cslib Cslib.Complexity Cslib.Complexity.Independence Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Concrete `Pi1Form` / `Sigma2Form` / deductive fragment & non-collapse witnesses -/

private def testEmptyDesc : Pi1Form :=
  { tapes := 0, q₀ := 0, table := [] }

private def testTrueDesc : Pi1Form :=
  { tapes := 0
    q₀ := 0
    table := [(⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩)] }

private def emitFalseAct : Universal.Act :=
  ⟨SignType.zero, [], some (Universal.eBit false), none⟩

private def testAlwaysFalseDesc : Universal.Desc :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, emitFalseAct),
        (⟨0, some (Universal.eBit false), []⟩, emitFalseAct),
        (⟨0, some (Universal.eBit true), []⟩, emitFalseAct) ] }

private def testUnreachableFalseDesc : Pi1Form :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩),
        (⟨1, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit false), none⟩) ] }

private def stepToOneTestAct : Universal.Act :=
  ⟨SignType.zero, [], none, some 1⟩

private def testDelayedFalseDesc : Universal.Desc :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, stepToOneTestAct),
        (⟨0, some (Universal.eBit false), []⟩, stepToOneTestAct),
        (⟨0, some (Universal.eBit true), []⟩, stepToOneTestAct),
        (⟨1, none, []⟩, emitFalseAct),
        (⟨1, some (Universal.eBit false), []⟩, emitFalseAct),
        (⟨1, some (Universal.eBit true), []⟩, emitFalseAct) ] }

private theorem pi1True_testTrueDesc : Pi1True testTrueDesc :=
  pi1True_of_noFalseEmit (by decide)

private theorem pi1True_testUnreachableFalseDesc : Pi1True testUnreachableFalseDesc := by
  intro n t hfalse
  have hu := Universal.runBool_eq_some_iff.mp hfalse
  rcases t with _ | t
  · simp [Universal.universal, Universal.simulate, Universal.init, testUnreachableFalseDesc] at hu
  · cases hbits : (encNat n).map Universal.eBit with
    | nil =>
      have h1 : Universal.stepOut testUnreachableFalseDesc []
          (Universal.init testUnreachableFalseDesc, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, [Universal.eBit true]) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.Act.apply, Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
          testUnreachableFalseDesc]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed
          (Universal.stepOut_of_state_eq_none rfl [Universal.eBit true])] at hu
      simp [Universal.eBit] at hu
    | cons hd tl =>
      have h1 : Universal.stepOut testUnreachableFalseDesc (hd :: tl)
          (Universal.init testUnreachableFalseDesc, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, []) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.inputSymbol, testUnreachableFalseDesc]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed (Universal.stepOut_of_state_eq_none rfl [])] at hu
      simp at hu

private theorem runBool_testAlwaysFalseDesc_one (w : List Bool) :
    Universal.runBool testAlwaysFalseDesc w 1 = some false :=
  runBool_one_of_emitsFalseStep1 (by decide) w

private theorem runBool_testDelayedFalseDesc_two (w : List Bool) :
    Universal.runBool testDelayedFalseDesc w 2 = some false := by
  refine Universal.runBool_eq_some_iff.mpr ?_
  cases w with
  | nil =>
    simp [Universal.universal, Universal.simulate, Function.iterate_succ_apply,
      Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key, Universal.Act.apply,
      Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
      testDelayedFalseDesc, stepToOneTestAct, emitFalseAct]
  | cons b bs =>
    cases b <;>
      simp [Universal.universal, Universal.simulate, Function.iterate_succ_apply,
        Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key, Universal.Act.apply,
        Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
        testDelayedFalseDesc, stepToOneTestAct, emitFalseAct, Universal.eBit]

private theorem not_pi1True_testAlwaysFalseDesc : ¬ Pi1True testAlwaysFalseDesc :=
  fun h => h 0 1 (runBool_testAlwaysFalseDesc_one (encNat 0))

private def testDelayedForm : Sigma2Form := ⟨testDelayedFalseDesc⟩

private def testSingleAx : Pi1Form → Sigma2Form → Prop :=
  fun φ s => φ = testUnreachableFalseDesc ∧ s = testDelayedForm

private theorem testSingleAx_sound (φ : Pi1Form) (s : Sigma2Form)
    (hAx : testSingleAx φ s) (_ : Pi1True φ) : Pi2NegHolds s := by
  obtain ⟨rfl, rfl⟩ := hAx
  exact fun _ hc => hc 0 2 (runBool_testDelayedFalseDesc_two _)

private theorem isRE_testSingleAx :
    IsRE {p : Pi1Form × Sigma2Form | testSingleAx p.1 p.2}
      (encProd Universal.eDesc encSigma2Form) := by
  let P : Pi1Form × Sigma2Form → Bool := fun p =>
    decide (Universal.eDesc p.1 = Universal.eDesc testUnreachableFalseDesc) &&
      decide (encSigma2Form p.2 = encSigma2Form testDelayedForm)
  have hP : ComputableInPolyTime P (encProd Universal.eDesc encSigma2Form) encBool :=
    bool_and.comp
      ((decide_eq' (encoding_comp (fst Universal.eDesc encSigma2Form))
          (.const (Universal.eDesc testUnreachableFalseDesc))).prod
        (decide_eq' (encoding_comp (snd Universal.eDesc encSigma2Form))
          (.const (encSigma2Form testDelayedForm))))
  have hEq : {p : Pi1Form × Sigma2Form | testSingleAx p.1 p.2} =
      {p | ∃ _ : ℕ, P p = true} := by
    ext ⟨φ, s⟩
    simp only [Set.mem_ofPred_eq, testSingleAx, P, exists_const, Bool.and_eq_true,
      decide_eq_true_eq, Universal.eDesc.injective.eq_iff, encSigma2Form.injective.eq_iff]
  rw [hEq]
  exact isRE_setOf_exists (hP.comp (fst (encProd Universal.eDesc encSigma2Form) encUnary))

private def testRETheory : ArithDeductiveSystem :=
  reArithSystem testSingleAx testSingleAx_sound

private theorem testRETheory_isRE : testRETheory.IsRE :=
  reArithSystem_isRE testSingleAx_sound isRE_testSingleAx

/-- Concrete non-vacuous witness of a nontrivial sound, `Σ₁`-complete, r.e. `ArithDeductiveSystem`:
proves non-empty-table `Π₁⁰`/`Σ₂⁰`/`Π₂⁰` theorems, leaves concrete true `Π₁⁰`/`Σ₂⁰` sentences
unproved until `pi1TrueExtension`, strictly extends `ProvesPi2` via `Π₁⁰`-detachment, and leaves
`diagEasyForm` (a true `Π₂⁰` sentence) unproved even in `pi1TrueExtension`. -/
private theorem testRETheory_nontrivial_noncollapse :
    testRETheory.IsRE ∧
    testRETheory.IsSigma1Complete ∧
    (testTrueDesc.table ≠ [] ∧ testRETheory.ProvesPi1 testTrueDesc) ∧
    (Pi1True testUnreachableFalseDesc ∧ ¬ testRETheory.ProvesPi1 testUnreachableFalseDesc ∧
      (pi1TrueExtension testRETheory).ProvesPi1 testUnreachableFalseDesc) ∧
    (¬ Pi1True testAlwaysFalseDesc ∧ testRETheory.ProvesNotPi1 testAlwaysFalseDesc) ∧
    (testRETheory.ProvesSigma2 ⟨testTrueDesc⟩ ∧
      ¬ testRETheory.ProvesSigma2 ⟨testUnreachableFalseDesc⟩ ∧
      (pi1TrueExtension testRETheory).ProvesSigma2 ⟨testUnreachableFalseDesc⟩) ∧
    (Pi2NegHolds ⟨testAlwaysFalseDesc⟩ ∧ testRETheory.ProvesPi2 ⟨testAlwaysFalseDesc⟩) ∧
    (¬ testRETheory.ProvesPi2 testDelayedForm ∧
      (pi1TrueExtension testRETheory).ProvesPi2 testDelayedForm) ∧
    (Pi2NegHolds diagEasyForm ∧ ¬ (pi1TrueExtension testRETheory).ProvesPi2 diagEasyForm) := by
  have hTrue : noFalseEmit testTrueDesc = true := by decide
  have hUnreach : noFalseEmit testUnreachableFalseDesc = false := by decide
  have hStep1Always : emitsFalseStep1 testAlwaysFalseDesc = true := by decide
  have hStep1Delayed : emitsFalseStep1 testDelayedFalseDesc = false := by decide
  have hNotDel : ¬ testRETheory.ProvesPi2 testDelayedForm := by
    rintro (h1 | ⟨φ, hnf, rfl, -⟩)
    · dsimp only [testDelayedForm] at h1
      rw [hStep1Delayed] at h1
      cases h1
    · rw [hUnreach] at hnf
      cases hnf
  have hNotPi1 : ¬ testRETheory.ProvesPi1 testUnreachableFalseDesc :=
    testRETheory.not_provesPi1_of_provesPi1ImpPi2_not_provesPi2 (Or.inl ⟨rfl, rfl⟩) hNotDel
  have hUnreachHolds : (⟨testUnreachableFalseDesc⟩ : Sigma2Form).Holds := by
    refine ⟨0, ?_⟩
    rw [← Sigma2Form.pi1True_fiber_iff]
    intro n t hfalse
    have hcomp := (Universal.Desc.computes_hardwire testUnreachableFalseDesc
      (delimit (encNat 0)) (encNat n) [Universal.eBit false]).mp
        ⟨t, Universal.runBool_eq_some_iff.mp hfalse⟩
    obtain ⟨t', ht'⟩ := hcomp
    have hfalse' : Universal.runBool testUnreachableFalseDesc
        (encProd encNat encNat (0, n)) t' = some false :=
      Universal.runBool_eq_some_iff.mpr ht'
    have hstep := Universal.runBool_eq_some_iff.mp hfalse'
    rcases t' with _ | t'
    · simp [Universal.universal, Universal.simulate, Universal.init,
        testUnreachableFalseDesc] at hstep
    · cases hbits : (encProd encNat encNat (0, n)).map Universal.eBit with
      | nil =>
        have h1 : Universal.stepOut testUnreachableFalseDesc []
            (Universal.init testUnreachableFalseDesc, []) =
            ({ state := none, inputPos := 1, workTapes := [] }, [Universal.eBit true]) := by
          simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
            Universal.Act.apply, Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
            testUnreachableFalseDesc]
        simp only [Universal.universal, Universal.simulate] at hstep
        rw [hbits, Function.iterate_succ_apply, h1,
          Function.iterate_fixed
            (Universal.stepOut_of_state_eq_none rfl [Universal.eBit true])] at hstep
        simp [Universal.eBit] at hstep
      | cons hd tl =>
        have h1 : Universal.stepOut testUnreachableFalseDesc (hd :: tl)
            (Universal.init testUnreachableFalseDesc, []) =
            ({ state := none, inputPos := 1, workTapes := [] }, []) := by
          simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
            Universal.inputSymbol, testUnreachableFalseDesc]
        simp only [Universal.universal, Universal.simulate] at hstep
        rw [hbits, Function.iterate_succ_apply, h1,
          Function.iterate_fixed (Universal.stepOut_of_state_eq_none rfl [])] at hstep
        simp at hstep
  have hDiagPi2 : Pi2NegHolds diagEasyForm :=
    not_exists.mp (mt diagEasyForm_holds_iff_mem_P.mp diagonal_notMem_P)
  have hDiagUnprov : ¬ (pi1TrueExtension testRETheory).ProvesPi2 diagEasyForm := by
    rw [testRETheory, pi1TrueExtension_reArithSystem_provesPi2_iff]
    rintro (h1 | ⟨_, _, -, heq⟩)
    · have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 1 false
        (runBool_one_of_emitsFalseStep1 h1 _)
      rw [diagPolyCheck_zero] at hEq
      cases hEq
    · have hfalse : Universal.runBool diagEasyForm.desc (encProd encNat encNat (0, 0)) 2 =
          some false := by
        rw [heq]
        exact runBool_testDelayedFalseDesc_two _
      have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 2 false hfalse
      rw [diagPolyCheck_zero] at hEq
      cases hEq
  have hNotSigma2 : ¬ testRETheory.ProvesSigma2 ⟨testUnreachableFalseDesc⟩ := by
    change noFalseEmit testUnreachableFalseDesc ≠ true
    rw [hUnreach]
    decide
  have hTableNe : testTrueDesc.table ≠ [] := List.cons_ne_nil _ _
  exact ⟨testRETheory_isRE, reArithSystem_isSigma1Complete _ _,
    ⟨hTableNe, hTrue⟩,
    ⟨pi1True_testUnreachableFalseDesc, hNotPi1, pi1True_testUnreachableFalseDesc⟩,
    ⟨not_pi1True_testAlwaysFalseDesc, not_pi1True_testAlwaysFalseDesc⟩,
    ⟨hTrue, hNotSigma2,
      (pi1TrueDetaches_iff_holds testRETheory.sound_pi1ImpSigma2 testRETheory.exists_intro _).mpr
        hUnreachHolds⟩,
    ⟨pi2NegHolds_of_emitsFalseStep1 hStep1Always, Or.inl hStep1Always⟩,
    ⟨hNotDel, ⟨testUnreachableFalseDesc, pi1True_testUnreachableFalseDesc, Or.inl ⟨rfl, rfl⟩⟩⟩,
    ⟨hDiagPi2, hDiagUnprov⟩⟩

/-- Negative minimality regressions on `Pi1TrueDetaches`: dropping `hSound` allows detaching false
`⟨testAlwaysFalseDesc⟩`, while dropping `hExists` fails to detach true `⟨testTrueDesc⟩`. -/
example :
    (¬ (⟨testAlwaysFalseDesc⟩ : Sigma2Form).Holds ∧
      Pi1TrueDetaches (fun _ _ => True) ⟨testAlwaysFalseDesc⟩) ∧
    ((⟨testTrueDesc⟩ : Sigma2Form).Holds ∧
      ¬ Pi1TrueDetaches (fun _ _ => False) ⟨testTrueDesc⟩) := by
  refine ⟨⟨fun ⟨_, hc⟩ => hc 0 1 (runBool_testAlwaysFalseDesc_one _),
    ⟨testTrueDesc, pi1True_testTrueDesc, trivial⟩⟩,
    ⟨⟨0, (Sigma2Form.pi1True_fiber_iff ⟨testTrueDesc⟩ 0).mp
      (pi1True_of_noFalseEmit (by rw [Sigma2Form.fiber, noFalseEmit_hardwire]; decide))⟩,
      fun ⟨_, _, hf⟩ => hf⟩⟩

/-- Concrete `Sigma2Form.fiber` computability and table non-emptiness witness. -/
example : (Sigma2Form.fiber ⟨testTrueDesc⟩ 0).table ≠ [] ∧
    Pi1True (Sigma2Form.fiber ⟨testTrueDesc⟩ 0) :=
  ⟨Sigma2Form.fiber_table_ne_nil ⟨testTrueDesc⟩ 0,
    pi1True_of_noFalseEmit (by rw [Sigma2Form.fiber, noFalseEmit_hardwire]; decide)⟩

/-- Unconditional intensional non-collapse of `Sigma2Form`: `diagEasyForm.desc` and
`levinSatForm.desc` are provably distinct machine descriptions. -/
public theorem noncollapse_diagEasyForm_ne_levinSatForm :
    diagEasyForm.desc ≠ levinSatForm.desc := by
  intro heq
  have h1 := runBool_diagEasyForm_spec.2
  have h2 := heq ▸ runBool_levinSatForm_spec.2
  have hfn := congrFun (eq_of_computesBool h1 h2) (0, 0)
  rw [diagPolyCheck_zero, levinSatCheck_zero_zero] at hfn
  cases hfn

/-! ### 2. Concrete evaluations of `clockedGrowth`, `slowInverse`, and `exists_expGrowthDesc` -/

private theorem runWord_testEmptyDesc_one (k : ℕ) :
    Universal.runWord testEmptyDesc (encNat k) 1 = some [] := by
  refine Universal.runWord_eq_some_iff.mpr ⟨[], ?_, rfl⟩
  simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
    Universal.init, testEmptyDesc]

private theorem isTotal_testEmptyDesc : IsTotalGrowthDesc testEmptyDesc :=
  fun k => ⟨1, [], runWord_testEmptyDesc_one k⟩

private theorem clockedGrowth_testEmpty_zero :
    clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 = 2 := by
  have hdec : Decoder.nat.decode [] = 0 := by
    simpa [encNat_apply] using Decoder.nat.decode_enc 0
  have hle : clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 ≤ 2 := by
    refine (clockedGrowth_le_iff_forall_runWord isTotal_testEmptyDesc).mpr fun j hj => ?_
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨[], by simpa using runWord_testEmptyDesc_one 0, by omega⟩
  have hge := clockedGrowth_ge_decoded_output isTotal_testEmptyDesc (runWord_testEmptyDesc_one 0)
  omega

example : clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 = 2 ∧
    slowInverse testEmptyDesc 2 = 1 :=
  ⟨clockedGrowth_testEmpty_zero, by
    simpa [clockedGrowth_testEmpty_zero] using slowInverse_clockedGrowth isTotal_testEmptyDesc 0⟩

/-- Concrete non-empty-table growth machine emitting `[eBit true]` (decoded value `1`) on every
input, evaluated at `k = 1` (`clockedGrowth = 1 + 1 + 2 = 4`, `slowInverse 4 = 2`). -/
private def emitTrueAct : Universal.Act :=
  ⟨SignType.zero, [], some (Universal.eBit true), none⟩

private def testEmitOneDesc : Universal.Desc :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, emitTrueAct),
        (⟨0, some (Universal.eBit false), []⟩, emitTrueAct),
        (⟨0, some (Universal.eBit true), []⟩, emitTrueAct) ] }

private theorem runWord_testEmitOneDesc_one (w : List Bool) :
    Universal.runWord testEmitOneDesc w 1 = some [true] := by
  refine Universal.runWord_eq_some_iff.mpr ⟨[Universal.eBit true], ?_, by decide⟩
  cases w with
  | nil =>
    simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
      Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
      Universal.moveInput, Universal.applyTapes, testEmitOneDesc, emitTrueAct]
  | cons b bs =>
    cases b <;>
      simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
        Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
        Universal.moveInput, Universal.applyTapes, testEmitOneDesc, emitTrueAct, Universal.eBit]

private theorem isTotal_testEmitOneDesc : IsTotalGrowthDesc testEmitOneDesc :=
  fun k => ⟨1, [true], runWord_testEmitOneDesc_one (encNat k)⟩

example : testEmitOneDesc.table ≠ [] ∧
    clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 = 4 ∧
    slowInverse testEmitOneDesc 4 = 2 := by
  have hne : testEmitOneDesc.table ≠ [] := by simp [testEmitOneDesc]
  have hdec : Decoder.nat.decode [true] = 1 := by
    simpa [encNat_apply] using Decoder.nat.decode_enc 1
  have hge := clockedGrowth_ge_decoded_output isTotal_testEmitOneDesc
    (runWord_testEmitOneDesc_one (encNat 1))
  have hle : clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 ≤ 4 := by
    refine (clockedGrowth_le_iff_forall_runWord isTotal_testEmitOneDesc).mpr fun j hj => ?_
    refine ⟨[true], Universal.runWord_mono (by omega : 1 ≤ 4 - (1 - j + 1))
      (runWord_testEmitOneDesc_one (encNat j)), by omega⟩
  have hcg : clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 = 4 := by omega
  exact ⟨hne, hcg, by
    simpa [hcg] using slowInverse_clockedGrowth isTotal_testEmitOneDesc 1⟩

private noncomputable def expGrowthWitness : TotalGrowthDesc :=
  ⟨exists_expGrowthDesc.choose, exists_expGrowthDesc.choose_spec.1⟩

private theorem expGrowthWitness_ge (k : ℕ) :
    2 ^ k + k + 2 ≤ expGrowthWitness.clockedGrowth k :=
  exists_expGrowthDesc.choose_spec.2 k

example : 13 ≤ expGrowthWitness.clockedGrowth 3 ∧
    slowInverse expGrowthWitness.desc (expGrowthWitness.clockedGrowth 3) = 4 ∧
    expGrowthWitness.clockedGrowth 3 <
      expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth 3) := by
  have h3 := expGrowthWitness_ge 3
  have hlt : 3 < expGrowthWitness.clockedGrowth 3 := by omega
  exact ⟨by omega, slowInverse_clockedGrowth expGrowthWitness.total 3,
    strictMono_clockedGrowth expGrowthWitness.total hlt⟩

/-! ### 3. Sparse-spike schedule, disjointness, and `jekyllHydeLanguage` membership -/

private def linH (n : ℕ) : ℕ := 2 * n + 1

private theorem strictMono_linH : StrictMono linH :=
  fun _ _ h => by dsimp only [linH]; omega

example : jekyllAnchor linH 0 = 0 ∧ jekyllSpike linH 0 = 4 ∧
    jekyllAnchor linH 1 = 5 ∧ jekyllSpike linH 1 = 24 ∧ jekyllAnchor linH 2 = 25 := by
  decide

example : ¬ (linH (jekyllAnchor linH 0) ≤ jekyllSpike linH 0 ∧
    jekyllSpike linH 0 ≤ linH (linH (jekyllAnchor linH 0))) :=
  jekyllSpike_notMem_interval strictMono_linH 0 0

example : ¬ (linH (jekyllAnchor linH 1) ≤ jekyllSpike linH 0 ∧
    jekyllSpike linH 0 ≤ linH (linH (jekyllAnchor linH 1))) :=
  jekyllSpike_notMem_interval strictMono_linH 0 1

/-- Every word on `[linH 0, linH (linH 0)] = [1, 3]` lies outside `jekyllHydeLanguage linH`, while
words on the spike length `4 = jekyllSpike linH 0` match `timeDiagonal (2 ^ ·)`. -/
example : [false] ∉ jekyllHydeLanguage linH ∧
    [false, true] ∉ jekyllHydeLanguage linH ∧
    [true, false, true] ∉ jekyllHydeLanguage linH ∧
    ([false, false, false, false] ∈ jekyllHydeLanguage linH ↔
      timeDiagonal (fun n => 2 ^ n) [false, false, false, false] = true) := by
  have hnotin : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ 3 → w ∉ jekyllHydeLanguage linH := by
    rintro w hlo hhi ⟨⟨j, hj⟩, -⟩
    exact jekyllSpike_notMem_interval strictMono_linH j 0
      ⟨by simpa [jekyllAnchor, linH, ← hj] using hlo,
        by simpa [jekyllAnchor, linH, ← hj] using hhi⟩
  refine ⟨hnotin [false] (by decide) (by decide),
    hnotin [false, true] (by decide) (by decide),
    hnotin [true, false, true] (by decide) (by decide), ?_⟩
  simp only [jekyllHydeLanguage, Set.mem_ofPred_eq]
  exact and_iff_right ⟨0, by decide⟩

example : jekyllHydeLanguage expGrowthWitness.clockedGrowth ∈
      BlockInfinitelyOften encBits expGrowthWitness.clockedGrowth (P encBits) ∧
    jekyllHydeLanguage expGrowthWitness.clockedGrowth ∉ DTIME encBits (fun n => 2 ^ (n / 4)) :=
  ⟨jekyllHydeLanguage_mem_blockIO_P (strictMono_clockedGrowth expGrowthWitness.total),
    jekyllHydeLanguage_notMem_DTIME (strictMono_clockedGrowth expGrowthWitness.total)⟩

/-! ### 4. Gödelian padded decider boundary witness (consistent vs. inconsistent `d_con`) -/

private def evenLen (x : List Bool) : Bool := decide (x.length % 2 = 0)

example : godelPaddedFun testEmptyDesc evenLen [] = true ∧
    godelPaddedFun testEmptyDesc evenLen [false] = false ∧
    godelPaddedFun testEmptyDesc evenLen [false, true] = true := by
  have hdec := (godelPaddedFun_decides_iff_pi1True testEmptyDesc (A := {x | evenLen x = true})
    (f := evenLen) fun _ => Iff.rfl).mpr (pi1True_of_table_eq_nil rfl)
  refine ⟨(hdec []).mp rfl, Bool.eq_false_iff.mpr fun h => ?_, (hdec [false, true]).mp rfl⟩
  have h1 := (hdec [false]).mpr h
  exact absurd h1 (by decide)

example : godelPaddedFun testAlwaysFalseDesc evenLen [] = evenLen [] ∧
    godelPaddedFun testAlwaysFalseDesc evenLen [false] = !evenLen [false] := by
  have h0 : hasBoundedRefutation testAlwaysFalseDesc 0 = false := rfl
  have h1 : hasBoundedRefutation testAlwaysFalseDesc 1 = true := by
    rw [hasBoundedRefutation_eq_true_iff]
    exact ⟨0, Nat.zero_lt_one, runBool_testAlwaysFalseDesc_one (encNat 0)⟩
  simp [godelPaddedFun, h0, h1]

/-! ### 5. Non-vacuous conditional & sub-interval instantiations on non-constant languages -/

/-- Non-constant decidable language #1: bitstrings of even length (`[]` and `[false, true]` belong,
`[false]` does not). -/
private def evenLenLang : Language Bool := {x : List Bool | evenLen x = true}

example : ([] : List Bool) ∈ evenLenLang ∧ [false] ∉ evenLenLang ∧ [false, true] ∈ evenLenLang :=
  ⟨show evenLen [] = true by decide,
    show ¬ (evenLen [false] = true) by decide,
    show evenLen [false, true] = true by decide⟩

private theorem computableInPolyTime_evenLen :
    ComputableInPolyTime evenLen encBits encBool := by
  have heq : evenLen = fun x : List Bool => !(x.length.testBit 0) := by
    funext x
    simp only [evenLen, Nat.testBit_zero]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  rw [heq]
  exact bool_not.comp (binary_testBit (unary_to_binary.comp length_bits) (.const 0))

private theorem evenLenLang_mem_P : (evenLenLang : Set (List Bool)) ∈ P encBits :=
  mem_P.mpr ⟨evenLen, computableInPolyTime_evenLen, fun _ => Iff.rfl⟩

/-- Uniform Gödelian padding witness on `evenLenLang`: a single uniform polynomial-time
`G : Pi1Form → List Bool → Bool` decides `evenLenLang` on `testEmptyDesc` (`Pi1True`) and fails to
decide `evenLenLang` on `testAlwaysFalseDesc` (`¬ Pi1True`), hence behaves differently across
`d_con`. -/
example : ∃ G : Pi1Form → List Bool → Bool,
    ComputableInPolyTime (fun p : Pi1Form × List Bool => G p.1 p.2)
      (encProd Universal.eDesc encBits) encBool ∧
    (∀ x, x ∈ evenLenLang ↔ G testEmptyDesc x = true) ∧
    ¬ (∀ x, x ∈ evenLenLang ↔ G testAlwaysFalseDesc x = true) ∧
    G testEmptyDesc ≠ G testAlwaysFalseDesc := by
  obtain ⟨G, hG, hiff⟩ := exists_uniform_polyTime_decides_iff_pi1True evenLenLang_mem_P
  have hpos : ∀ x, x ∈ evenLenLang ↔ G testEmptyDesc x = true :=
    (hiff testEmptyDesc).mpr (pi1True_of_table_eq_nil rfl)
  have hneg : ¬ (∀ x, x ∈ evenLenLang ↔ G testAlwaysFalseDesc x = true) := fun hdec =>
    (hiff testAlwaysFalseDesc).mp hdec 0 1 (runBool_testAlwaysFalseDesc_one (encNat 0))
  exact ⟨G, hG, hpos, hneg, fun hEq => hneg (hEq ▸ hpos)⟩

/-- Direct uniform polynomial-time witness for `godelPaddedFun · evenLen` showing explicit
pointwise disagreement at `[false]` between `testEmptyDesc` and `testAlwaysFalseDesc`. -/
example :
    ComputableInPolyTime (fun p : Pi1Form × List Bool => godelPaddedFun p.1 evenLen p.2)
      (encProd Universal.eDesc encBits) encBool ∧
    godelPaddedFun testEmptyDesc evenLen [false] ≠
      godelPaddedFun testAlwaysFalseDesc evenLen [false] := by
  refine ⟨computableInPolyTime_godelPaddedFun_pair computableInPolyTime_evenLen, ?_⟩
  have hpos : godelPaddedFun testEmptyDesc evenLen [false] = false := by
    have hdec := (godelPaddedFun_decides_iff_pi1True testEmptyDesc (A := evenLenLang)
      (f := evenLen) fun _ => Iff.rfl).mpr (pi1True_of_table_eq_nil rfl)
    exact Bool.eq_false_iff.mpr fun h =>
      absurd (show evenLen [false] = true from (hdec [false]).mpr h) (by decide)
  have hneg : godelPaddedFun testAlwaysFalseDesc evenLen [false] = true := by
    have h1 : hasBoundedRefutation testAlwaysFalseDesc 1 = true :=
      hasBoundedRefutation_eq_true_iff.mpr
        ⟨0, Nat.zero_lt_one, runBool_testAlwaysFalseDesc_one (encNat 0)⟩
    rw [godelPaddedFun, show ([false] : List Bool).length = 1 from rfl, h1]
    rfl
  rw [hpos, hneg]
  decide

private theorem evenLenLang_mem_NP : (evenLenLang : Set (List Bool)) ∈ NP encBits :=
  P_subset_NP evenLenLang_mem_P

private theorem isDecidable_evenLenLang : IsDecidable evenLenLang encBits :=
  isDecidable_iff.mpr ⟨evenLen, computableInPolyTime_evenLen.isComputable, fun _ => Iff.rfl⟩

private theorem evenLenLang_mem_PPoly : evenLenLang ∈ Cslib.Circuits.Boolean.PPoly :=
  Cslib.Circuits.Boolean.PPoly.of_slice_const (fun n => decide (n % 2 = 0)) fun n x => by
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_eq]
    change decide ((List.ofFn x).length % 2 = 0) = true ↔ n % 2 = 0
    simp only [List.length_ofFn, decide_eq_true_eq]

/-- Non-constant decidable language #2: bitstrings with head bit `true` (non-constant on every
slice `n ≥ 1`, with slice complexity `0` for `n ≥ 1` and `1` at `n = 0`). -/
private def headTrue (x : List Bool) : Bool := x.headD false

private def headTrueLang : Language Bool := {x : List Bool | headTrue x = true}

example : ([] : List Bool) ∉ headTrueLang ∧ [true] ∈ headTrueLang ∧ [false] ∉ headTrueLang ∧
    headTrueLang.slice 1 (fun _ => true) = true ∧
    headTrueLang.slice 1 (fun _ => false) = false := by
  refine ⟨show ¬ (headTrue [] = true) by decide,
    show headTrue [true] = true by decide,
    show ¬ (headTrue [false] = true) by decide, ?_, ?_⟩
  · rw [Language.slice_eq_true_iff]
    change headTrue (List.ofFn fun _ : Fin 1 => true) = true
    decide
  · rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
    change ¬ (headTrue (List.ofFn fun _ : Fin 1 => false) = true)
    decide

private theorem computableInPolyTime_headTrue :
    ComputableInPolyTime headTrue encBits encBool := by
  have heq : headTrue = fun x : List Bool => decide (x.take 1 = [true]) := by
    funext x
    cases x with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  rw [heq]
  exact decide_eq' (bitsTakeWithInput id' (.const 1)) (.const [true])

private theorem isDecidable_headTrueLang : IsDecidable headTrueLang encBits :=
  isDecidable_iff.mpr ⟨headTrue, computableInPolyTime_headTrue.isComputable, fun _ => Iff.rfl⟩

private theorem complexity_headTrueLang_succ (m : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (headTrueLang.slice (m + 1))) = 0 := by
  have hslice : headTrueLang.slice (m + 1) = fun x : Fin (m + 1) → Bool => x 0 := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (List.ofFn x).headD false = true ↔ x 0 = true
    simp [List.ofFn_succ]
  rw [hslice]
  exact Nat.eq_zero_of_le_zero
    (Cslib.Circuits.Synthesis.of_mem
      (s := Cslib.Circuits.inputs (m + 1)) (Set.mem_range_self (0 : Fin (m + 1)))).complexity_le

private theorem headTrueLang_mem_PPoly : headTrueLang ∈ Cslib.Circuits.Boolean.PPoly := by
  rw [Cslib.Circuits.Boolean.mem_PPoly_iff_exists_mem_SIZE]
  refine ⟨1, fun n => ?_⟩
  rcases n with _ | m
  · have h0 : headTrueLang.slice 0 = fun _ => false := by
      funext x
      rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      change ¬ ((List.ofFn x).headD false = true)
      simp
    rw [h0]
    exact (Cslib.Circuits.Synthesis.const false).complexity_le.trans (by simp)
  · rw [complexity_headTrueLang_succ m]
    exact Nat.zero_le _

/-- Unconditional intensional non-collapse of `circuitBlockHardPi1`: at `M = 0` vs. `M = 1` on
`headTrueLang` (both false `Π₁⁰` sentences since `headTrueLang ∈ PPoly`), the compiled machine
descriptions are provably distinct (`circuitBlockHardCheck ... 0 0 = false` while
`circuitBlockHardCheck ... 1 0 = true`). -/
example :
    circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total headTrueLang
      isDecidable_headTrueLang 0 ≠
    circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total headTrueLang
      isDecidable_headTrueLang 1 := by
  intro heq
  have h0 := runBool_circuitBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total
    headTrueLang isDecidable_headTrueLang 0
  have h1 := runBool_circuitBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total
    headTrueLang isDecidable_headTrueLang 1
  have hfn := congrFun (eq_of_computesBool h0.2 (heq ▸ h1.2)) 0
  have hc1 : circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang 1 0 =
      true := by
    rw [circuitBlockHardCheck_eq_true_iff]
    intro hle
    omega
  have hc0 : circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang 0 0 =
      false := by
    rw [Bool.eq_false_iff, ne_eq, circuitBlockHardCheck_eq_true_iff]
    rintro h
    obtain ⟨n, hlo, -, hlt⟩ := h (Nat.zero_le 0)
    have hge2 := expGrowthWitness_ge 0
    dsimp only [TotalGrowthDesc.clockedGrowth] at hge2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [complexity_headTrueLang_succ m] at hlt
    omega
  rw [hc0, hc1] at hfn
  cases hfn

private noncomputable def headTruePhi : ℕ → Pi1Form :=
  circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total headTrueLang
    isDecidable_headTrueLang

private noncomputable def headTrueForm : Sigma2Form :=
  circuitEasyForm headTrueLang isDecidable_headTrueLang

private theorem headTruePhi_spec (M : ℕ) :
    ComputesBool encNat (headTruePhi M)
      (circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang M) :=
  (runBool_circuitBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total headTrueLang
    isDecidable_headTrueLang M).2

private theorem headTrueForm_spec :
    ComputesBool (encProd encNat encNat) headTrueForm.desc (circuitEasyCheck headTrueLang) :=
  (runBool_circuitEasyForm_spec headTrueLang isDecidable_headTrueLang).2

private noncomputable def headTrueRETheory : ArithDeductiveSystem :=
  reArithSystem
    (singleTargetBridgeAx headTruePhi headTrueForm)
    (singleTargetBridgeAx_circuit_sound expGrowthWitness headTrueLang
      headTruePhi_spec headTrueForm_spec)

private theorem headTrueRETheory_isRE : headTrueRETheory.IsRE :=
  reArithSystem_isRE
    (singleTargetBridgeAx_circuit_sound expGrowthWitness headTrueLang
      headTruePhi_spec headTrueForm_spec)
    (isRE_singleTargetBridgeAx
      (computableInPolyTime_circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total
        headTrueLang isDecidable_headTrueLang)
      headTrueForm)

private theorem unprov_circuitEasyForm_headTrue :
    ¬ (pi1TrueExtension headTrueRETheory).ProvesPi2 headTrueForm := by
  intro hprov
  have hneg := (pi1TrueExtension headTrueRETheory).sound_pi2 _ hprov
  obtain ⟨c, hc⟩ := (circuitEasy_holds_iff_mem_PPoly headTrueForm_spec).mpr headTrueLang_mem_PPoly
  exact hneg c hc

private theorem unprov_diagEasyForm_headTrueRETheory :
    ¬ (pi1TrueExtension headTrueRETheory).ProvesPi2 diagEasyForm := by
  rw [headTrueRETheory, pi1TrueExtension_reArithSystem_provesPi2_iff]
  rintro (h1 | ⟨_, _, heq, -⟩)
  · have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 1 false
      (runBool_one_of_emitsFalseStep1 h1 _)
    rw [diagPolyCheck_zero] at hEq
    cases hEq
  · have hHolds : diagEasyForm.Holds := by
      rw [heq]
      exact (circuitEasy_holds_iff_mem_PPoly headTrueForm_spec).mpr headTrueLang_mem_PPoly
    exact diagonal_notMem_P (diagEasyForm_holds_iff_mem_P.mp hHolds)

/-- Non-vacuous quasipolynomial circuit deduction, `BlockInfinitelyOften ⊆ InfinitelyOften`,
Natural Proofs usefulness incompatibility, and `IsRE` non-collapse on `headTrueLang` and
exponential `expGrowthWitness` using the genuinely r.e., non-collapsing theory `headTrueRETheory`
(plus direct bare-relation invocation of `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`
and `notMem_PPoly_iff_not_pi1TrueDetaches`). -/
example :
    let H := expGrowthWitness
    let s : ℕ → ℕ := fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1
    let C : ∀ n, Set (Cslib.BooleanFunction n) := fun n =>
      {f | s n < Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single f)}
    headTrueRETheory.IsRE ∧
    ¬ (pi1TrueExtension headTrueRETheory).ProvesPi2 diagEasyForm ∧
    Pi1TrueDetaches headTrueRETheory.ProvesPi1ImpSigma2 headTrueForm ∧
    (∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (headTrueLang.slice n)) ≤
        slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n)) ∧
    (headTrueLang : Set (List Bool)) ∈ BlockInfinitelyOften encBits H.clockedGrowth
      (Cslib.Circuits.Boolean.SIZE s) ∧
    (headTrueLang : Set (List Bool)) ∈ InfinitelyOften encBits
      (Cslib.Circuits.Boolean.SIZE s) ∧
    (∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      headTrueLang.slice n ∉ C n) := by
  let H := expGrowthWitness
  let s : ℕ → ℕ := fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1
  let C : ∀ n, Set (Cslib.BooleanFunction n) := fun n =>
    {f | s n < Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single f)}
  have hbr : ProvesCircuitBlockImpliesHard headTrueRETheory.ProvesPi1ImpPi2 H headTrueLang
      headTruePhi headTrueForm :=
    ⟨headTruePhi_spec, headTrueForm_spec, fun M => Or.inl ⟨rfl, M, rfl⟩⟩
  have hblk := circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard H
    headTrueLang hbr unprov_circuitEasyForm_headTrue
  have hmem := circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard H
    headTrueLang hbr unprov_circuitEasyForm_headTrue
  have hUse : Cslib.Circuits.Boolean.NaturalProof.IsUseful
      (Cslib.Circuits.Boolean.SIZE s) C :=
    fun L hL => Eventually.of_forall fun n hmemC => Nat.not_lt_of_ge (hL n) hmemC
  have hDet : Pi1TrueDetaches headTrueRETheory.ProvesPi1ImpSigma2 headTrueForm := by
    by_contra hnot
    exact (notMem_PPoly_iff_not_pi1TrueDetaches headTrueRETheory.sound_pi1ImpSigma2
      headTrueRETheory.exists_intro headTrueLang headTrueForm_spec).mpr hnot
      headTrueLang_mem_PPoly
  exact ⟨headTrueRETheory_isRE, unprov_diagEasyForm_headTrueRETheory, hDet,
    hblk, hmem, BlockInfinitelyOften.mem_infinitelyOften hmem,
    not_eventually_mem_useful_of_provesCircuitBlockImpliesHard H headTrueLang
      hbr unprov_circuitEasyForm_headTrue hUse⟩

/-- Direct bare-relation invocation of `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`
without constructing an `ArithDeductiveSystem`. -/
example :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      expGrowthWitness.clockedGrowth k ≤ n →
      n ≤ expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (headTrueLang.slice n)) ≤
        slowInverse expGrowthWitness.desc n * (n + 1) ^ (slowInverse expGrowthWitness.desc n) :=
  circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard
    (ProvesPi1ImpPi2 := singleTargetBridgeAx headTruePhi headTrueForm)
    expGrowthWitness headTrueLang
    ⟨headTruePhi_spec, headTrueForm_spec, fun M => ⟨rfl, M, rfl⟩⟩
    (fun ⟨φ, hφ, hAx⟩ =>
      let ⟨c, hc⟩ := (circuitEasy_holds_iff_mem_PPoly headTrueForm_spec).mpr headTrueLang_mem_PPoly
      singleTargetBridgeAx_circuit_sound expGrowthWitness headTrueLang
        headTruePhi_spec headTrueForm_spec φ _ hAx hφ c hc)

/-- Positive caller-supplied instantiation: passes descriptions `φ'` and `s'` provably distinct
from `circuitBlockHardPi1` and `circuitEasyForm` (via `Universal.hardwire · []`) through a sound
r.e. `reArithSystem` and `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`. -/
example :
    let φ' : ℕ → Pi1Form := fun M => Universal.hardwire (headTruePhi M) []
    let s' : Sigma2Form := ⟨Universal.hardwire headTrueForm.desc []⟩
    s' ≠ headTrueForm ∧
    (∀ M, φ' M ≠ headTruePhi M) ∧
    (∃ T : ArithDeductiveSystem, T.IsRE ∧
      ProvesCircuitBlockImpliesHard T.ProvesPi1ImpPi2 expGrowthWitness headTrueLang φ' s' ∧
      ¬ ProvesCircuitBlockImpliesHard T.ProvesPi1ImpPi2 expGrowthWitness headTrueLang
        φ' headTrueForm) ∧
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      expGrowthWitness.clockedGrowth k ≤ n →
      n ≤ expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (headTrueLang.slice n)) ≤
        slowInverse expGrowthWitness.desc n * (n + 1) ^ (slowInverse expGrowthWitness.desc n) := by
  let φ' : ℕ → Pi1Form := fun M => Universal.hardwire (headTruePhi M) []
  let s' : Sigma2Form := ⟨Universal.hardwire headTrueForm.desc []⟩
  have hs'_ne : s' ≠ headTrueForm := fun h => by
    have ht : (Universal.hardwire headTrueForm.desc []).tapes = headTrueForm.desc.tapes :=
      congrArg (fun x : Sigma2Form => x.desc.tapes) h
    change headTrueForm.desc.tapes + 1 = headTrueForm.desc.tapes at ht
    omega
  have hφ'_ne : ∀ M, φ' M ≠ headTruePhi M := fun M h => by
    have ht : (Universal.hardwire (headTruePhi M) []).tapes = (headTruePhi M).tapes :=
      congrArg Universal.Desc.tapes h
    change (headTruePhi M).tapes + 1 = (headTruePhi M).tapes at ht
    omega
  have hφ' : ∀ M, ComputesBool encNat (φ' M)
      (circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang M) :=
    fun M => (headTruePhi_spec M).hardwire_nil
  have hs' : ComputesBool (encProd encNat encNat) s'.desc (circuitEasyCheck headTrueLang) :=
    headTrueForm_spec.hardwire_nil
  have hφ'_poly : ComputableInPolyTime φ' encNat Universal.eDesc :=
    Universal.computableInPolyTime_hardwire.comp
      ((computableInPolyTime_circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total
        headTrueLang isDecidable_headTrueLang).prod (.const []))
  have hSound := singleTargetBridgeAx_circuit_sound expGrowthWitness headTrueLang hφ' hs'
  let T := reArithSystem (singleTargetBridgeAx φ' s') hSound
  have hbr : ProvesCircuitBlockImpliesHard T.ProvesPi1ImpPi2 expGrowthWitness headTrueLang φ' s' :=
    ⟨hφ', hs', fun M => Or.inl ⟨rfl, M, rfl⟩⟩
  have hNotOld : ¬ ProvesCircuitBlockImpliesHard T.ProvesPi1ImpPi2 expGrowthWitness headTrueLang
      φ' headTrueForm := fun ⟨_, _, hprov⟩ => by
    rcases hprov 0 with ⟨heq, -⟩ | hstep1 | ⟨_, _, heq, -⟩
    · exact hs'_ne heq.symm
    · have h1 := headTrueForm_spec.1 (1, 0) 1 false (runBool_one_of_emitsFalseStep1 hstep1 _)
      have hle : circuitEasyCheck headTrueLang (1, 0) = true := by
        rw [circuitEasyCheck_eq_true_iff]
        have h0 : headTrueLang.slice 0 = fun _ => false := by
          funext x
          rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
          change ¬ ((List.ofFn x).headD false = true)
          simp
        rw [h0]
        exact (Cslib.Circuits.Synthesis.const false).complexity_le.trans (by simp)
      rw [hle] at h1
      cases h1
    · exact hs'_ne heq.symm
  have hUnprov : ¬ Pi1TrueDetaches T.ProvesPi1ImpPi2 s' := fun ⟨φ, hφ, hp⟩ =>
    let ⟨c, hc⟩ := (circuitEasy_holds_iff_mem_PPoly hs').mpr headTrueLang_mem_PPoly
    T.sound_pi1ImpPi2 φ s' hp hφ c hc
  exact ⟨hs'_ne, hφ'_ne,
    ⟨T, reArithSystem_isRE hSound (isRE_singleTargetBridgeAx hφ'_poly s'), hbr, hNotOld⟩,
    circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard expGrowthWitness headTrueLang hbr hUnprov⟩

/-- Negative intensionality witness: two extensionally equivalent `ComputesBool` `Sigma2Form`
descriptions (`⟨testAlwaysFalseDesc⟩` and `⟨testDelayedFalseDesc⟩`, both computing
`fun _ => false`) receive opposite `Π₂⁰` provability verdicts under a sound, `Σ₁`-complete, r.e.
`ArithDeductiveSystem` (even after `pi1TrueExtension`). -/
example :
    let s₁ : Sigma2Form := ⟨testAlwaysFalseDesc⟩
    let s₂ : Sigma2Form := ⟨testDelayedFalseDesc⟩
    let T₀ : ArithDeductiveSystem :=
      reArithSystem (fun _ _ => False) (fun _ _ h _ => False.elim h)
    s₁ ≠ s₂ ∧
    ComputesBool (encProd encNat encNat) s₁.desc (fun _ => false) ∧
    ComputesBool (encProd encNat encNat) s₂.desc (fun _ => false) ∧
    T₀.IsRE ∧
    T₀.IsSigma1Complete ∧
    (pi1TrueExtension T₀).ProvesPi2 s₁ ∧
    ¬ (pi1TrueExtension T₀).ProvesPi2 s₂ := by
  let s₁ : Sigma2Form := ⟨testAlwaysFalseDesc⟩
  let s₂ : Sigma2Form := ⟨testDelayedFalseDesc⟩
  let T₀ : ArithDeductiveSystem :=
    reArithSystem (fun _ _ => False) (fun _ _ h _ => False.elim h)
  have hStep1 : emitsFalseStep1 s₁.desc = true := by decide
  have hNotStep1 : emitsFalseStep1 s₂.desc = false := by decide
  have hRE : T₀.IsRE := reArithSystem_isRE _ (by
    have hEq : {p : Pi1Form × Sigma2Form | False} =
        {p : Pi1Form × Sigma2Form | (fun _ => false) p = true} := by
      ext p
      simp
    exact hEq ▸ isRE_of_computableInPolyTime_decider (.const false))
  have hs₁ : ComputesBool (encProd encNat encNat) s₁.desc (fun _ => false) :=
    ⟨fun p t b h => by
      have h1 := Universal.runBool_mono (le_max_left 1 t)
        (runBool_testAlwaysFalseDesc_one (encProd encNat encNat p))
      have h2 := Universal.runBool_mono (le_max_right 1 t) h
      exact Option.some.inj (h2.symm.trans h1),
     fun p => ⟨1, fun _ ht => Universal.runBool_mono ht (runBool_testAlwaysFalseDesc_one _)⟩⟩
  have hs₂ : ComputesBool (encProd encNat encNat) s₂.desc (fun _ => false) :=
    ⟨fun p t b h => by
      have h1 := Universal.runBool_mono (le_max_left 2 t)
        (runBool_testDelayedFalseDesc_two (encProd encNat encNat p))
      have h2 := Universal.runBool_mono (le_max_right 2 t) h
      exact Option.some.inj (h2.symm.trans h1),
     fun p => ⟨2, fun _ ht => Universal.runBool_mono ht (runBool_testDelayedFalseDesc_two _)⟩⟩
  have hne : s₁ ≠ s₂ := fun h => by
    have := congrArg (fun s : Sigma2Form => emitsFalseStep1 s.desc) h
    rw [hStep1, hNotStep1] at this
    cases this
  have hUnprov₂ : ¬ (pi1TrueExtension T₀).ProvesPi2 s₂ := by
    rw [pi1TrueExtension_reArithSystem_provesPi2_iff]
    rintro (h1 | ⟨_, _, hf⟩)
    · rw [hNotStep1] at h1
      cases h1
    · exact hf
  exact ⟨hne, hs₁, hs₂, hRE, reArithSystem_isSigma1Complete _ _,
    (pi1TrueExtension_reArithSystem_provesPi2_iff _ _ s₁).mpr (Or.inl hStep1), hUnprov₂⟩

private theorem encBits_inhabited : ∀ᶠ n in atTop, ∃ x : List Bool, (encBits x).length = n :=
  Eventually.of_forall fun n => ⟨List.replicate n false, by simp⟩

private theorem expGrowthWitness_superPoly :
    ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ expGrowthWitness.clockedGrowth m := by
  intro c d
  filter_upwards [PolynomiallyBounded.eventually_lt_two_pow
    (f := fun m => c * (m + 1) ^ d) (by fun_prop)] with m hm
  have hge := expGrowthWitness_ge m
  omega

/-- Non-vacuous instantiation of `BlockInfinitelyOften.polyTimeReducible_subinterval` on
`evenLenLang` and exponential `expGrowthWitness` via the length-increasing reduction
`x ↦ [false, false] ++ x`, yielding inhabited sub-intervals. -/
example :
    ∃ (c d : ℕ) (A' : Set (List Bool)) (t : ℕ → ℕ),
      A' ∈ DTIME encBits (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ expGrowthWitness.clockedGrowth k ∧
        (∃ x : List Bool, expGrowthWitness.clockedGrowth k ≤ x.length ∧
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k)) ∧
        ∀ x : List Bool,
          expGrowthWitness.clockedGrowth k ≤ x.length →
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
          (x ∈ (evenLenLang : Set (List Bool)) ↔ x ∈ A') := by
  obtain ⟨e, he⟩ := computableInPolyTime_evenLen.exists_computableInO_pow
  let t : ℕ → ℕ := fun n => (n + 1) ^ e
  have ht : Monotone t := fun a b hab => Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) e
  have hDT : (evenLenLang : Set (List Bool)) ∈ DTIME encBits t :=
    setOf_mem_DTIME_of_computableInO he fun _ => le_rfl
  have hBlk : (evenLenLang : Set (List Bool)) ∈
      BlockInfinitelyOften encBits expGrowthWitness.clockedGrowth (DTIME encBits t) := by
    refine ⟨evenLenLang, hDT, fun M => ?_⟩
    have hsm : StrictMono expGrowthWitness.clockedGrowth :=
      strictMono_clockedGrowth expGrowthWitness.total
    let w₀ : List Bool := List.replicate (expGrowthWitness.clockedGrowth M) false
    have hw₀ : (encBits w₀).length = expGrowthWitness.clockedGrowth M := by simp [w₀]
    refine ⟨M, le_rfl, hsm.id_le M,
      ⟨w₀, le_of_eq hw₀.symm, hw₀.symm ▸ hsm.id_le (expGrowthWitness.clockedGrowth M)⟩,
      fun _ _ _ => Iff.rfl⟩
  have hf : ComputableInPolyTime (fun x : List Bool => [false, false] ++ x) encBits encBits :=
    bitsAppend (.const [false, false]) id'
  have hred : ∀ x : List Bool, x ∈ (evenLenLang : Set (List Bool)) ↔
      ([false, false] ++ x) ∈ (evenLenLang : Set (List Bool)) := by
    intro x
    change evenLen x = true ↔ evenLen ([false, false] ++ x) = true
    simp only [evenLen, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
    omega
  have hlen : ∀ x : List Bool, x.length ≤ ([false, false] ++ x).length := fun x => by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨c, d, A', hA', hsub⟩ := BlockInfinitelyOften.polyTimeReducible_subinterval ht
    encBits_inhabited expGrowthWitness_superPoly hf hred hlen hBlk
  exact ⟨c, d, A', t, hA', hsub⟩

private noncomputable def satPhi : ℕ → Pi1Form :=
  satBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total

private theorem satPhi_spec (M : ℕ) :
    ComputesBool encNat (satPhi M)
      (satBlockHardCheck expGrowthWitness.desc expGrowthWitness.total M) :=
  (runBool_satBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total M).2

private noncomputable def satRETheory : ArithDeductiveSystem :=
  reArithSystem (singleTargetBridgeAx satPhi levinSatForm)
    (singleTargetBridgeAx_sat_sound expGrowthWitness satPhi_spec runBool_levinSatForm_spec.2)

private theorem satRETheory_isRE : satRETheory.IsRE :=
  reArithSystem_isRE
    (singleTargetBridgeAx_sat_sound expGrowthWitness satPhi_spec runBool_levinSatForm_spec.2)
    (isRE_singleTargetBridgeAx
      (computableInPolyTime_satBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total)
      levinSatForm)

/-- Checked instantiation of `SAT_mem_blockIO_DTIME`, `SAT_mem_blockIO_DTIME_of_*`,
`SAT_notMem_P_iff_not_pi1TrueDetaches`, and `mem_NP_subinterval_of_SAT_blockIO` on
`evenLenLang ∈ NP encBits`, `expGrowthWitness`, and the genuinely r.e., non-collapsing theory
`satRETheory`. -/
example (hSATP : SAT ∈ P encCNF) :
    satRETheory.IsRE ∧
    ¬ (pi1TrueExtension satRETheory).ProvesPi2 diagEasyForm ∧
    Pi1TrueDetaches satRETheory.ProvesPi1ImpSigma2 levinSatForm ∧
    ∃ (C c d : ℕ) (B : Set (Cslib.Logic.PL.CNF ℕ)) (A' : Set (List Bool)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse expGrowthWitness.desc n + 1))) ∧
      A' ∈ DTIME encBits (fun n => c * (n + 1) ^ d +
        (c * (n + 1) ^ d + 1) ^ (C * (slowInverse expGrowthWitness.desc (c * (n + 1) ^ d) + 1))) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ expGrowthWitness.clockedGrowth k ∧
        (∃ x : List Bool, expGrowthWitness.clockedGrowth k ≤ x.length ∧
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k)) ∧
        ∀ x : List Bool,
          expGrowthWitness.clockedGrowth k ≤ x.length →
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
          (x ∈ (evenLenLang : Set (List Bool)) ↔ x ∈ A') := by
  have hUnprov : ¬ (pi1TrueExtension satRETheory).ProvesPi2 levinSatForm := by
    intro hprov
    have hneg := (pi1TrueExtension satRETheory).sound_pi2 _ hprov
    obtain ⟨c₀, hc₀⟩ := (levinSat_holds_iff_SAT_mem_P runBool_levinSatForm_spec.2).mpr hSATP
    exact hneg c₀ hc₀
  have hDiagUnprov : ¬ (pi1TrueExtension satRETheory).ProvesPi2 diagEasyForm := by
    rw [satRETheory, pi1TrueExtension_reArithSystem_provesPi2_iff]
    rintro (h1 | ⟨_, _, heq, -⟩)
    · have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 1 false
        (runBool_one_of_emitsFalseStep1 h1 _)
      rw [diagPolyCheck_zero] at hEq
      cases hEq
    · exact noncollapse_diagEasyForm_ne_levinSatForm (congrArg Sigma2Form.desc heq)
  have hDet : Pi1TrueDetaches satRETheory.ProvesPi1ImpSigma2 levinSatForm := by
    by_contra hnot
    exact (SAT_notMem_P_iff_not_pi1TrueDetaches satRETheory.sound_pi1ImpSigma2
      satRETheory.exists_intro runBool_levinSatForm_spec.2).mpr hnot hSATP
  have hbr : ProvesSatBlockImpliesHard satRETheory.ProvesPi1ImpPi2 expGrowthWitness satPhi
      levinSatForm :=
    ⟨satPhi_spec, runBool_levinSatForm_spec.2, fun M => Or.inl ⟨rfl, M, rfl⟩⟩
  obtain ⟨C, B, hB_sub, hB_DT, -, hSAT_blk⟩ :=
    SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard expGrowthWitness hbr hUnprov
  have hmono_inv : Monotone (slowInverse expGrowthWitness.desc) := by
    intro n₁ n₂ hn
    by_contra hlt
    have hk : slowInverse expGrowthWitness.desc n₂ < slowInverse expGrowthWitness.desc n₁ :=
      Nat.lt_of_not_ge hlt
    have hle := (lt_slowInverse_iff_clockedGrowth_le expGrowthWitness.total).mp hk
    have hlt2 := (lt_slowInverse_iff_clockedGrowth_le expGrowthWitness.total).mpr (hle.trans hn)
    exact Nat.lt_irrefl _ hlt2
  have ht : Monotone (fun n => (n + 1) ^ (C * (slowInverse expGrowthWitness.desc n + 1))) := by
    intro a b hab
    have hbase : (a + 1) ^ (C * (slowInverse expGrowthWitness.desc a + 1)) ≤
        (b + 1) ^ (C * (slowInverse expGrowthWitness.desc a + 1)) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _
    exact hbase.trans (Nat.pow_le_pow_right (Nat.succ_pos b)
      (Nat.mul_le_mul_left C (Nat.add_le_add_right (hmono_inv hab) 1)))
  obtain ⟨c, d, A', hA', hsub⟩ := mem_NP_subinterval_of_SAT_blockIO ht encBits_inhabited
    expGrowthWitness_superPoly evenLenLang_mem_NP hSAT_blk
  exact ⟨satRETheory_isRE, hDiagUnprov, hDet, C, c, d, B, A', hB_sub, hB_DT, hA', hsub⟩

example : ¬ Cslib.Circuits.Boolean.NaturalProof.IsLarge (fun n => {evenLenLang.slice n}) ∧
    ¬ Cslib.Circuits.Boolean.NaturalProof.IsLarge (fun n => {headTrueLang.slice n}) :=
  ⟨not_isLarge_singleton_slices evenLenLang, not_isLarge_singleton_slices headTrueLang⟩

/-- Positive instantiation and negative scope-boundary witness for
`reArithSystem_unprovable_diagEasyForm_notMem_blockIO`: instantiates the universally quantified
theorem via `exists_expGrowthDesc` (recovering `∀ k, 2 ^ k ≤ H.clockedGrowth k` and the concrete
`singleTargetBridgeAx`-based toy system `T`), and confirms that the 2-step unconditionally-false
machine `⟨testDelayedFalseDesc⟩` halts with `some false` in 2 steps on every input (so
`Pi2NegHolds ⟨testDelayedFalseDesc⟩` holds) yet is unprovable in `pi1TrueExtension T`. -/
example :
    ∃ H : TotalGrowthDesc,
      (∀ k, 2 ^ k ≤ H.clockedGrowth k) ∧
      let φ := satBlockHardPi1 H.desc H.total
      let hSound := singleTargetBridgeAx_sat_sound H
        (fun M => (runBool_satBlockHardPi1_spec H.desc H.total M).2)
        runBool_levinSatForm_spec.2
      let T := reArithSystem (singleTargetBridgeAx φ levinSatForm) hSound
      T.IsRE ∧
      T.IsSigma1Complete ∧
      ProvesSatBlockImpliesHard T.ProvesPi1ImpPi2 H φ levinSatForm ∧
      ¬ (pi1TrueExtension T).ProvesPi2 diagEasyForm ∧
      (∀ w, Universal.runBool testDelayedFalseDesc w 2 = some false) ∧
      Pi2NegHolds ⟨testDelayedFalseDesc⟩ ∧
      ¬ (pi1TrueExtension T).ProvesPi2 ⟨testDelayedFalseDesc⟩ ∧
      ∀ C : ℕ, {x | diagonal x = true} ∉ BlockInfinitelyOften encBits H.clockedGrowth
        (DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))) := by
  obtain ⟨d_H, htot, hexp⟩ := exists_expGrowthDesc
  let H : TotalGrowthDesc := ⟨d_H, htot⟩
  have hexp' : ∀ k, 2 ^ k ≤ H.clockedGrowth k := fun k => by
    change 2 ^ k ≤ clockedGrowth d_H htot k
    have := hexp k
    omega
  obtain ⟨_, _, _, hRE, hSig1, hBr, _, hDiagUnprov, hNotBlk⟩ :=
    reArithSystem_unprovable_diagEasyForm_notMem_blockIO H hexp'
  refine ⟨H, hexp', hRE, hSig1, hBr, hDiagUnprov, runBool_testDelayedFalseDesc_two,
    fun _ hc => hc 0 2 (runBool_testDelayedFalseDesc_two _), ?_, hNotBlk⟩
  rw [pi1TrueExtension_reArithSystem_provesPi2_iff]
  rintro (h1 | ⟨_, _, heq, -⟩)
  · have hNot1 : emitsFalseStep1 testDelayedFalseDesc = false := by decide
    rw [hNot1] at h1
    cases h1
  · let n : ℕ := Ladner.index (encProd encCNF encBits ([[]], []))
    have hdesc : testDelayedFalseDesc = levinSatForm.desc := congrArg Sigma2Form.desc heq
    have hrun : Universal.runBool levinSatForm.desc (encProd encNat encNat (0, n)) 2 = some false :=
      hdesc ▸ runBool_testDelayedFalseDesc_two (encProd encNat encNat (0, n))
    have hsat_false := runBool_levinSatForm_spec.2.1 (0, n) 2 false hrun
    have hver : SAT.verifier ([[]], []) = false := rfl
    simp only [n, levinSatCheck_index, hver, Bool.not_false, Bool.true_or] at hsat_false
    cases hsat_false

end CslibFrontierTests.BenDavidHaleviBridge
