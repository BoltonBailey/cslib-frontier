/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.ForkPass
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shamir IBS Security: Internal Reduction Scaffolding and Shared Hop Helpers

Internal definitions and multi-submodule helpers under `Cslib.Crypto.ShamirIBS.Internal` (privately
imported by `CslibFrontier/Crypto/Computational/ShamirIBS/Security.lean` and its hop submodules,
never re-exported on the public `ShamirIBS.Security` surface):

* RSA unit-inversion reduction implementation (`shamirForkExtractOut`, `shamirSampleBanks`,
  `shamirRunFork`, `shamirToRSAInverterImpl`) and its strict-PPT witness
  (`isPPT_shamirToRSAInverterImpl`).
* Shared presampled-bank and typed-execution scaffolding (`banksOfVals`, `initForkState`,
  `typedRun`, `shamirStepPMF`, `shamirFinishPMF`, `typedEval`) and multi-submodule helper lemmas.
-/

public section

namespace Cslib.Crypto.ShamirIBS.Internal

open Cslib.Crypto.ShamirIBS Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM

/-! ### RSA unit-inversion reduction implementation and strict-PPT certificate -/

/-- Extract and unblind the candidate `e`-th root from two passes of `shamirForkPass`. -/
@[expose] def shamirForkExtractOut (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (first second : ShamirForkResult) : ℕ :=
  if (0 < first.forkTag) && (first.forkTag == second.forkTag) &&
      (challengeVal first.challenge != challengeVal second.challenge) &&
      (first.slot == banks.targetIdx) && (second.slot == banks.targetIdx) then
    let sk := forkExtractKeyWord pk.N pk.e (challengeVal first.challenge)
      (challengeVal second.challenge) (decodeSig first.sig).1 (decodeSig first.sig).2
      (decodeSig second.sig).2
    (sk * BinaryGcd.modInv (banks.uSlots.getD banks.targetIdx 1) pk.N) % pk.N
  else 0

@[fun_prop]
private theorem computableInPolyTime_shamirForkExtractOut :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) × (ShamirForkResult × ShamirForkResult) =>
        shamirForkExtractOut x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd encShamirForkResult encShamirForkResult))
      encNat := by
  have _ := @ComputableInPolyTime.binary_modInv'
  realize_ppt [shamirForkExtractOut, bne]

/-- Sample the replay coin tape, target slot, unit slots, signing banks, and both `H₂` answer
banks for one execution of the RSA unit-inversion reduction. -/
@[expose] noncomputable def shamirSampleBanks (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ)
    (x : RSAInput) : ProbComp (ShamirForkPassInput × List (List Bool)) := do
  let budget := savedCoinBudget c d keyC keyD x.secParam
  let w := challengeWidth x.secParam
  let tape ← BitString.sampleList budget
  let targetIdx ← ProbComp.sampleDyadicIndex (budget + 1)
  let uSlots ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signNonces ← OracleComp.replicate (budget + 1) (sampleNonceWord x.secParam x.publicKey.N)
  let signChals ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList w)
  let banks : ShamirForkBanks :=
    ⟨x.challenge.val, targetIdx, uSlots, signNonces, signChals, answers⟩
  return (⟨x.secParam, x.publicKey, tape, banks⟩, answers')

/-- Run the two passes of `shamirForkPass` on spliced `H₂` answer banks and extract modulo `N`. -/
@[expose] noncomputable def shamirRunFork {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (p : ShamirForkPassInput × List (List Bool)) : ProbComp ℕ := do
  let first ← shamirForkPass machine c d keyC keyD p.1
  let b1 := p.1.banks
  let b2 : ShamirForkBanks := ⟨b1.y, b1.targetIdx, b1.uSlots, b1.signNonces, b1.signChals,
    b1.answers.take (first.forkTag - 1) ++ p.2.drop (first.forkTag - 1)⟩
  let second ← shamirForkPass machine c d keyC keyD ⟨p.1.secParam, p.1.publicKey, p.1.tape, b2⟩
  return shamirForkExtractOut p.1.publicKey b1 first second % p.1.publicKey.N

/-- Internal implementation of `shamirToRSAInverter`, exposed only within `ShamirIBS.Internal`. -/
@[expose] noncomputable def shamirToRSAInverterImpl {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ) : RSAInverter :=
  fun n pk y => do
    let pair ← shamirSampleBanks c d keyC keyD challengeWidth ⟨n, pk, y⟩
    let out ← shamirRunFork machine c d keyC keyD pair
    return ⟨out % pk.N, Nat.mod_lt _ y.pos⟩

private theorem isPPTOn_shamirSampleBanks (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    IsPPTOn encRSAInput (encProd encShamirForkPassInput (encList encBits))
      (shamirSampleBanks c d keyC keyD challengeWidth) := by
  have _ := @ComputableInPolyTime.sampleList
  have _ := @isPPTOn_sampleDyadicIndex
  realize_ppt [shamirSampleBanks]

private theorem isPPTOn_shamirRunFork {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encShamirForkPassInput (encList encBits)) encNat
      (shamirRunFork machine c d keyC keyD) := by
  have _ := isPPTOn_shamirForkPass machine c d keyC keyD
  realize_ppt [shamirRunFork]

/-- Strict-PPT witness for `shamirToRSAInverterImpl`. -/
theorem isPPT_shamirToRSAInverterImpl {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    (shamirToRSAInverterImpl machine c d keyC keyD challengeWidth).IsPPT := by
  have hcomb : IsPPTOn encRSAInput encNat (fun x => do
      let pair ← shamirSampleBanks c d keyC keyD challengeWidth x
      shamirRunFork machine c d keyC keyD pair) :=
    (isPPTOn_shamirSampleBanks c d keyC keyD hwidth).bind
      (isPPTOn_shamirRunFork machine c d keyC keyD)
  have hsupp : ∀ (x : RSAInput) (p : ShamirForkPassInput × List (List Bool)),
      (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p ≠ 0 →
        p.1.publicKey = x.publicKey := fun x p hp => by
    have hmem : p ∈ (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)).support := hp
    dsimp only [shamirSampleBanks] at hmem
    supp_cases hmem
    rfl
  refine hcomb.congr fun x => PMF.ext fun z => ?_
  simp only [shamirToRSAInverterImpl, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind,
    shamirRunFork, bind_pure_comp, PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : (ProbComp.eval (shamirSampleBanks c d keyC keyD challengeWidth x)) p = 0
  · simp [hp]
  · simp only [PMF.map_comp, Function.comp_def, ← hsupp x p hp, Nat.mod_mod]

/-! ### Shared arithmetic, replay, and presampled-bank helpers -/

/-- `zmodUnitToNat` commutes with raising to the RSA public exponent `desc.e`. -/
theorem zmodUnitToNat_pow_e (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    zmodUnitToNat (u ^ desc.e) = powMod desc.modulus (zmodUnitToNat u) desc.e := by
  simp only [zmodUnitToNat, powMod, desc.modulus_pos.ne', ↓reduceIte, Units.val_pow_eq_pow_val]
  rw [← ZMod.val_natCast desc.modulus, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Query bound for `savedShamirReplay` against raw Shamir oracle queries. -/
theorem isQueryBounded_rawSavedShamirReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk coins : List Bool) :
    IsQueryBounded (savedShamirReplay machine
      (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
      c d keyC keyD (n, pk, coins)) (savedCoinBudget c d keyC keyD n) :=
  isQueryBounded_savedShamirReplay machine _ (fun _ _ => .liftBind _ _ 0 fun _ => .pure _ _)
    c d keyC keyD n pk coins

/-- Construct `ShamirForkBanks` from presampled unit vectors and challenge vectors. -/
@[expose] def banksOfVals {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
    (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
    (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool)) : ShamirForkBanks :=
  ⟨y, targetIdx, List.ofFn fun i => zmodUnitToNat (uVec i),
    List.ofFn fun i => zmodUnitToNat (rVec i), List.ofFn fun i => List.ofFn (cVec i), answers⟩

/-- Initial empty `ShamirForkState`. -/
@[expose] def initForkState : ShamirForkState := ⟨[], [], [], [], false, 0, 0⟩

/-- Run a raw Shamir oracle program through `shamirTypedStep` inside `OracleComp (ShamirH2Spec w)`.
-/
@[expose] def typedRun (w : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    {α : Type} (prog : OracleComp RawShamirSpec α) (st : ShamirForkState) :
    OracleComp (ShamirH2Spec w) (α × ShamirForkState) :=
  (interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
    (fun req => shamirTypedStep (w := w) pk banks req) prog).run st

/-- Evaluate a single `shamirTypedStep` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def shamirStepPMF (w : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState) (cnt : ℕ) :
    PMF ((List Bool × ShamirForkState) × ℕ) :=
  (interpret OracleComp.countingUniform (shamirTypedStep (w := w) pk banks req st)).run cnt

/-- Evaluate `shamirTypedFinish` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def shamirFinishPMF (w len : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (out : List Bool × List Bool × List Bool)
    (st : ShamirForkState) (cnt : ℕ) : PMF ((Option ℕ × ShamirForkResult) × ℕ) :=
  (interpret OracleComp.countingUniform (shamirTypedFinish (w := w) len pk banks (out, st))).run cnt

/-- Evaluate a full typed run followed by `shamirTypedFinish` under `OracleComp.countingUniform`. -/
@[expose] noncomputable def typedEval (w B : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirForkState) (cnt : ℕ) : PMF ((Option ℕ × ShamirForkResult) × ℕ) :=
  (interpret OracleComp.countingUniform
    ((typedRun w pk banks prog st).bind (shamirTypedFinish (w := w) (B + 1) pk banks))).run cnt

section BanksOfValsAPI
variable {w B : ℕ} (desc : RSADesc) (y targetIdx : ℕ)
  (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
  (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))

/-- `targetIdx` projection of `banksOfVals`. -/
theorem banksOfVals_targetIdx :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).targetIdx = targetIdx := rfl

/-- `uSlots` projection of `banksOfVals`. -/
theorem banksOfVals_uSlots :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).uSlots =
      List.ofFn fun i => zmodUnitToNat (uVec i) := rfl

/-- `answers` projection of `banksOfVals`. -/
theorem banksOfVals_answers :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).answers = answers := rfl

/-- In-bounds `getD` into `(banksOfVals ...).uSlots`. -/
theorem banksOfVals_uSlots_getD {i : ℕ} (hi : i < B + 1) :
    (banksOfVals desc y targetIdx uVec rVec cVec answers).uSlots.getD i 1 =
      zmodUnitToNat (uVec ⟨i, hi⟩) :=
  List.getD_ofFn_of_lt _ hi 1

end BanksOfValsAPI

end Cslib.Crypto.ShamirIBS.Internal
