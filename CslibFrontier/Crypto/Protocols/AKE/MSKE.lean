/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHCouple
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-stage Multi-Stage Key Exchange (`TwoStageMSKESecure`) security proof

Re-exports the single-session-pair, fixed 2-stage MSKE protocol/game definitions and
`twoStageSignedDH` construction from `CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs`, defines the
certified EUF-CMA reductions `mskeToEUFCMAA` and `mskeToEUFCMAB` and stage-indexed DDH
distinguisher `mskeToDDH`, and proves the concrete 2-stage MSKE advantage bound
`mskeAdvantage_twoStageSignedDH_le` and asymptotic `TwoStageMSKESecure` theorem
`twoStageMSKESecure_twoStageSignedDH` from `F.DDH` and `S.EUFCMA`.

Mathematical background context: M. Fischlin and F. Günther, *Multi-Stage Key Exchange and the Case
of Google's QUIC Protocol*, ACM CCS 2014; compare [BonehShoup2023], §21.9, pp. 885–888.

## Main results

* `Cslib.Crypto.Protocols.AKE.mskeAdvantage_twoStageSignedDH_le`: concrete active single-session
  2-stage MSKE advantage bound via `mskeToEUFCMAA`, `mskeToEUFCMAB`, and `mskeToDDH` plus
  `10 / 2 ^ n`.
* `Cslib.Crypto.Protocols.AKE.twoStageMSKESecure_twoStageSignedDH`: asymptotic `TwoStageMSKESecure`
  of `twoStageSignedDH F S` in the single-session-pair, fixed 2-stage model from `F.DDH` and
  `S.EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Certified reductions (`mskeToEUFCMAA`, `mskeToEUFCMAB`, `mskeToDDH`) -/

/-- EUF-CMA forger targeting Alice's long-term signing key in `twoStageSignedDH` (for
`ideal = false` or `ideal = true`). -/
noncomputable def mskeToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  mskeToEUFCMA F S setupComp sigBound false ideal adversary

/-- EUF-CMA forger targeting Bob's long-term signing key in `twoStageSignedDH` (after rejecting
uncorrupted Alice forgeries, for `ideal = false` or `ideal = true`). -/
noncomputable def mskeToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  mskeToEUFCMA F S setupComp sigBound true ideal adversary

/-- Stage-indexed DDH distinguisher for `twoStageSignedDH`: embeds the DDH challenge into `stage`
(`0` or `1`), executes the complementary stage and post-acceptance `corrupt` queries honestly with
real long-term keys, and aborts only on events falsifying `mskeFreshBool` for `stage` or on
signature forgeries. -/
noncomputable def mskeToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (stage : Fin 2) (adversary : MSKEAdversary) : F.DDHDistinguisher :=
  fun n d u v w => do
    let (pkA, skA) ← S.keyGen n
    let (pkB, skB) ← S.keyGen n
    let ctx : MSKEDDHSimCtx F :=
      ⟨n, d, stage, pkA, skA, pkB, skB, F.encode d u, F.encode d v, F.encode d w⟩
    let out ← mskeDDHRun F S adversary ctx
    pure (out.1 && !out.2.aborted && out.2.st.tested && mskeFreshBool out.2.st &&
      (out.2.st.testStage == stage))

/-- Uniform strict oracle-PPT certificate for `mskeToEUFCMAA`. -/
theorem isOraclePPT_mskeToEUFCMAA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMAA F S setupComp sigBound ideal adversary) :=
  isOraclePPT_mskeToEUFCMA F S setupComp sigBound false ideal adversary hsetup hsigBound hadv

/-- Uniform strict oracle-PPT certificate for `mskeToEUFCMAB`. -/
theorem isOraclePPT_mskeToEUFCMAB (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMAB F S setupComp sigBound ideal adversary) :=
  isOraclePPT_mskeToEUFCMA F S setupComp sigBound true ideal adversary hsetup hsigBound hadv

/-- Uniform strict PPT certificate for `mskeToDDH`. -/
theorem isPPT_mskeToDDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (stage : Fin 2) (adversary : MSKEAdversary) (hadv : IsOraclePPT encBool adversary) :
    (mskeToDDH F S stage adversary).IsPPT := by
  have _ := F.encDDHInput_secParam_polyTime .id'
  have _ := F.encDDHInput_groupParameters_polyTime .id'
  have _ := F.encDDHInput_leftPublic_polyTime .id'
  have _ := F.encDDHInput_rightPublic_polyTime .id'
  have _ := F.encDDHInput_candidateShared_polyTime .id'
  have _ := S.keyGen_ppt
  have _ := isPPTOn_mskeDDHRun F S adversary hadv
  have _ : ComputableInPolyTime (fun k : Fin 2 => k == stage) encFin2 encBool :=
    ComputableInPolyTime.of_finite _
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT mskeToDDH
  realize_ppt

/-! ### Concrete 2-stage MSKE advantage bound and asymptotic security -/

/-- **Concrete single-session-pair, fixed 2-stage MSKE security bound for `twoStageSignedDH`**:
the active 2-stage MSKE advantage of any adversary is bounded by the four EUF-CMA success
probabilities of `mskeToEUFCMAA` and `mskeToEUFCMAB` (for `ideal ∈ {false, true}`), plus the sum
of the two stage-indexed DDH advantages of `mskeToDDH`, plus `10 / 2 ^ n` exponent-sampling error.
-/
theorem mskeAdvantage_twoStageSignedDH_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ)
    (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (mskeRealGame (twoStageSignedDH F S) (fun m => ProbComp.eval (setupComp m)) adversary n)
      (mskeIdealGame (twoStageSignedDH F S) (fun m => ProbComp.eval (setupComp m)) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound true adversary) n)) +
      ∑ stage : Fin 2,
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (mskeToDDH F S stage adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (mskeToDDH F S stage adversary) n) +
      10 / (2 : ℝ≥0) ^ n := by
  let setup : ℕ → PMF F.Desc := fun m => ProbComp.eval (setupComp m)
  have hReal0 := mskeGame_eq_simMSKEGame F S setup false adversary n
  have hIdeal0 := mskeGame_eq_simMSKEGame F S setup true adversary n
  have hHop2AF := advantage_simMSKEGame_forge_le F S setupComp sigBound false false adversary n
    hsigBound
  have hHop2BF := advantage_simMSKEGame_forge_le F S setupComp sigBound true false adversary n
    hsigBound
  have hHop2AT := advantage_simMSKEGame_forge_le F S setupComp sigBound false true adversary n
    hsigBound
  have hHop2BT := advantage_simMSKEGame_forge_le F S setupComp sigBound true true adversary n
    hsigBound
  simp only [Bool.false_eq_true, ↓reduceIte] at hReal0 hHop2AF hHop2BF
  simp only [↓reduceIte] at hIdeal0 hHop2AT hHop2BT
  have hHop1F := advantage_simMSKEGame_idealKey_le F S setup false false adversary n
  have hHop1T := advantage_simMSKEGame_idealKey_le F S setup true true adversary n
  have hHop3 := advantage_simMSKEGame_ddh_le F S setup adversary n
    (fun st => mskeToDDH F S st adversary) fun st d u v w => by
      simp only [mskeToDDH, mskeDDHRun, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]
  unfold mskeRealGame mskeIdealGame mskeToEUFCMAA mskeToEUFCMAB
  rw [hReal0, hIdeal0]
  let gTFn := simMSKEGame F S setup true false (fun _ => none) adversary n
  let gR := simMSKEGame F S setup true true (fun _ => none) adversary n
  let gI := simMSKEGame F S setup true true
    (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n
  let gTTs := simMSKEGame F S setup true true (fun d => some (mskeSampleExpKeyLaw F n d))
    adversary n
  let gTFs := simMSKEGame F S setup true false (fun d => some (mskeSampleExpKeyLaw F n d))
    adversary n
  let gFFs := simMSKEGame F S setup false false (fun d => some (mskeSampleExpKeyLaw F n d))
    adversary n
  game_trans gTFn, gR, gI, gTTs, gTFs, gFFs using
    [hHop2AF, hHop2BF, hHop3, hHop1T, hHop2BT, hHop2AT, hHop1F]

/-- **Asymptotic single-session-pair, fixed 2-stage MSKE security of `twoStageSignedDH`**:
in the single-session-pair, fixed 2-stage model (`TwoStageMSKESecure`), if `setupComp` is PPT, `F`
satisfies `DDH` under `setupComp`, and `S` is `EUFCMA`-secure, then `twoStageSignedDH F S` is
`TwoStageMSKESecure` under `setupComp` (with post-acceptance long-term forward secrecy and
cross-stage key independence). -/
theorem twoStageMSKESecure_twoStageSignedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hddh : F.DDH (fun m => ProbComp.eval (setupComp m)))
    (heuf : S.EUFCMA) :
    TwoStageMSKESecure (twoStageSignedDH F S) (fun m => ProbComp.eval (setupComp m)) := by
  intro adversary hadv
  obtain ⟨sigBound, hsigBoundPPT, hsigBoundLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hEufA (ideal : Bool) : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAA F S setupComp sigBound ideal adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAA F S setupComp sigBound ideal adversary
        hsetup hsigBoundPPT hadv)
  have hEufB (ideal : Bool) : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (mskeToEUFCMAB F S setupComp sigBound ideal adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      heuf _ (isOraclePPT_mskeToEUFCMAB F S setupComp sigBound ideal adversary
        hsetup hsigBoundPPT hadv)
  have hDDH (stage : Fin 2) : Negligible fun n =>
      Game.advantage
        (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
        (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
          (mskeToDDH F S stage adversary) n) :=
    hddh _ (isPPT_mskeToDDH F S stage adversary hadv)
  have hSum2 : Negligible fun n => ∑ stage : Fin 2,
      Game.advantage
        (F.ddhRealGame (fun m => ProbComp.eval (setupComp m)) (mskeToDDH F S stage adversary) n)
        (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
          (mskeToDDH F S stage adversary) n) := by
    exact negligible_of_le ((hDDH 0).add (hDDH 1)) fun n => by
      simp [Fin.sum_univ_two]
  have hErr : Negligible fun n => (10 : ℝ≥0) / 2 ^ n := by
    simpa only [mul_one_div] using
      (show Negligible fun n => (10 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) by negligible)
  exact negligible_of_le
    ((((((hEufA false).add (hEufB false)).add (hEufA true)).add (hEufB true)).add hSum2).add hErr)
    fun n => mskeAdvantage_twoStageSignedDH_le F S setupComp sigBound adversary n
      (hsigBoundLen n)

end Cslib.Crypto.Protocols.AKE
