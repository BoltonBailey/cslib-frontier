/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSteps
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSyncExec

/-!
# Collusion-Attack Environment, Failing-Branch Lemma, and Invariants for `authGMWProtocol 3 cap`

Provides an end-to-end `UC.exec` regression witness directly against `authGMWProtocol 3 cap` with
`dummyAdversary` for static corruption set `C = {1, 2}`, every capacity schedule `cap` with
`3 ≤ cap κ`, security parameter `κ : ℕ`, input bits `a, b : Bool`, and arbitrary corrupt
sacrifice-product commitments `cCorrupt : ℕ → Bool`:

* Colluding parties `1` and `2` cheat on wire `2 = .gate (.and 0 1)` by flipping `cross_{1, 2}`
  and `share_1` (injecting additive error `Δz = true` while passing every pairwise and `fMultiHCom`
  sync/linear check toward honest party `0`).
* Honest party `0` runs the `(κ + 1)`-round global sacrificing multiplication check over
  `fMultiHCom` before `finalizeWire 2` can mark wire `2` ready.
* `eval_exec_authGMW3CollusionEnv` proves that wire `2` reaches `wireReady` with probability exact
  `(2⁻¹ : ℝ≥0∞) ^ (κ + 1)` (e.g., `2⁻¹` at `κ = 0`, `4⁻¹` at `κ = 1`, never `1`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW3CollusionEnv`: three-party `C = {1, 2}` collusion-attack
  environment on `authGMWProtocol 3 cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.collusion_fail_zero`: failing-branch zero-probability lemma.
* `Cslib.Crypto.Protocols.UC.runs_envCollusionTail`: passing-branch finalization lemma.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Three-party `C = {1, 2}` collusion-attack environment -/

/-- Colluding corruption set `C = {1, 2}` in the three-party regression witness. -/
abbrev C12 : Finset (Fin 3) := {1, 2}

/-- Honest party `0` is outside `C12`. -/
theorem zero_notMem_C12 : (0 : Fin 3) ∉ C12 := by decide
/-- Corrupt party `1` is in `C12`. -/
theorem one_mem_C12 : (1 : Fin 3) ∈ C12 := by decide
/-- Corrupt party `2` is in `C12`. -/
theorem two_mem_C12 : (2 : Fin 3) ∈ C12 := by decide

/-- Initialization phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionInit : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.initZero 0)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit mpGMWPairZero false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit mpGMWPairZero false)
  pure ()

/-- Wire-0 input phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionWire0 (κ : ℕ) (a : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.commitInput 0 0 a)
  let _ ← authGMWEnvN (.startWire 0 0 (.input 0))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 0 .input) (mpGMWSpecIn κ 0))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 0 .input) (mpGMWSpecIn κ 0))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 0 .input)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 0 .input)
  let _ ← authGMWEnvN (.finishInputShare 0 0)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.openLin (mpGMWPairLinIn κ 0))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.openLin (mpGMWPairLinIn κ 0))
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 0 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 0 false
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 0 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 0 .share) 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinIn κ 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinIn κ 0)
  let _ ← authGMWEnvN (.finalizeWire 0 (.input 0))
  pure ()

/-- Wire-1 input phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionWire1 (κ : ℕ) (b : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.commitInput 1 1 false)
  let _ ← authGMWEnvN (.startWire 0 1 (.input 1))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 1 .input) (mpGMWSpecIn κ 1))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 1 .input)
  let _ ← authGMWEnvN (.finishInputShare 0 1)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 1 .share) b)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 1 .share) b)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 1 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 1 .share) false)
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 1 b
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 1 false
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 1 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 1 .share) 0)
  let _ ← authGMWEnvN (.finalizeWire 1 (.input 1))
  pure ()

/-- Wire-2 AND-gate start phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionWire2Start (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.gate 2 (.and 0 1))
  let _ ← authGMWEnvN (.startWire 0 2 (.gate (.and 0 1)))
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE01 1
    (.proveAnd (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) (mpGMWPairSlot κ 2 .locAnd))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 2 .ab) (mpGMWSpecAB κ 2 0 1))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 2 .ba) (mpGMWSpecBA κ 2 0 1))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE02 2
    (.proveAnd (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) (mpGMWPairSlot κ 2 .locAnd))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 2 .ab) (mpGMWSpecAB κ 2 0 1))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 2 .ba) (mpGMWSpecBA κ 2 0 1))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvN (.finishAndShare 0 2)
  pure ()

/-- Wire-2 colluding cheat phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionWire2Cheat (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 0)) false)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 2)) true)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .cross) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.openLin (mpGMWPairLinCross κ 2))
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 .share) true)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .share) true)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWLinAnd κ 2 (1 : Fin 3)))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 0)) false)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 1)) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .cross) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.openLin (mpGMWPairLinCross κ 2))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .share) false)
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWLinAnd κ 2 (2 : Fin 3)))
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 2 true
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .locAnd 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .locAnd 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .cross 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .cross 2 false
  let _ ← authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 1 (mpGMWPairSlot κ 2 .locAnd)))
  let _ ← authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 1 (mpGMWPairSlot κ 2 .locAnd)))
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinCross κ 2)
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinCross κ 2)
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWLinAnd κ 2 (1 : Fin 3)) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWLinAnd κ 2 (2 : Fin 3)) 0)
  pure ()

/-- Sacrifice round mask/request/sync sub-phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionSacPrep1 (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacStart 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn authGMWE01 1
    (.reqMul (mpGMWMulId κ 2 (.sacAY t)) (mpGMWSpecSacAY κ 2 1 t))
  let _ ← authGMWEnvPairIn authGMWE01 1
    (.reqMul (mpGMWMulId κ 2 (.sacYA t)) (mpGMWSpecSacYA κ 2 1 t))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 (.sacMask t)) false)
  let _ ← authGMWEnvPairIn authGMWE02 2
    (.reqMul (mpGMWMulId κ 2 (.sacAY t)) (mpGMWSpecSacAY κ 2 1 t))
  let _ ← authGMWEnvPairIn authGMWE02 2
    (.reqMul (mpGMWMulId κ 2 (.sacYA t)) (mpGMWSpecSacYA κ 2 1 t))
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) (.sacMask t) 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) (.sacMask t) 2 false
  pure ()

/-- Sacrifice round multiplication/product sub-phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionSacPrep2 (κ t : ℕ) (cCorrupt : Bool) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacAY t))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacYA t))
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacAY t))
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacYA t))
  let _ ← authGMWEnvN (.sacFinishProd 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) cCorrupt)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacProd t)) false)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacMask t)) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacProd t)) 0)
  pure ()

/-- Sacrifice round coin commit/open sub-phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionSacCoin (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacCommitCoin 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) false)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) false)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) 0)
  let _ ← authGMWEnvN (.sacOpenCoin 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacCoinIds 3 κ 2 t))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacCoinIds 3 κ 2 t))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacCoinIds 3 κ 2 t) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacCoinIds 3 κ 2 t) 0)
  pure ()

/-- Sacrifice round `d`/`v` open and verify sub-phase of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionSacOpenVerify (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let rE ← authGMWEnvMHBack (.queryOpen 0 (mpGMWSacCoinIds 3 κ 2 t))
  let e := authGMWExtractBackMHOpen 0 (mpGMWSacCoinIds 3 κ 2 t) rE
  let _ ← authGMWEnvN (.sacOpenD 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacDIds 3 κ 2 0 t e))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacDIds 3 κ 2 0 t e))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacDIds 3 κ 2 0 t e) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacDIds 3 κ 2 0 t e) 0)
  let rD ← authGMWEnvMHBack (.queryOpen 0 (mpGMWSacDIds 3 κ 2 0 t e))
  let d := authGMWExtractBackMHOpen 0 (mpGMWSacDIds 3 κ 2 0 t e) rD
  let _ ← authGMWEnvN (.sacOpenV 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacVIds 3 κ 2 1 t e d))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacVIds 3 κ 2 1 t e d))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacVIds 3 κ 2 1 t e d) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacVIds 3 κ 2 1 t e d) 0)
  let _ ← authGMWEnvN (.sacVerify 0 2 t)
  pure ()

/-- Complete single sacrifice round `t` of `authGMW3CollusionEnv`. -/
@[expose] def envCollusionSacRound (κ t : ℕ) (cCorrupt : Bool) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← envCollusionSacPrep1 κ t
  let _ ← envCollusionSacPrep2 κ t cCorrupt
  let _ ← envCollusionSacCoin κ t
  envCollusionSacOpenVerify κ t

/-- Three-party `C = {1, 2}` collusion-attack environment on `authGMWProtocol 3 cap`: commits
inputs `a` (honest party `0`, wire `0`) and `b` (corrupt party `1`, wire `1`), evaluates wire
`2 = and 0 1` where colluding parties `1` and `2` flip `cross_{1, 2}` and `share_1` (passing every
pairwise and `fMultiHCom` sync/linear check toward party `0`) and commit `cCorrupt t` in sacrifice
round `t`, then runs `finalizeWire 2` and returns `true` iff honest party `0` observes
`queryWire 2 = some .wireReady`. -/
@[expose] def authGMW3CollusionEnv (a b : Bool) (cCorrupt : ℕ → Bool) :
    Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3) := fun κ _ => do
  let _ ← envCollusionInit
  let _ ← envCollusionWire0 κ a
  let _ ← envCollusionWire1 κ b
  let _ ← envCollusionWire2Start κ
  let _ ← envCollusionWire2Cheat κ
  let _ ← (List.range (κ + 1)).foldlM (fun _ t => envCollusionSacRound κ t (cCorrupt t)) ()
  let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
  let rw2 ← authGMWEnvP 0 (.queryWire 2)
  pure (decide (rw2 = some AuthGMWOutput.wireReady))

/-! ### Failing-branch zero-probability lemma -/

/-- Failing-branch invariant: wire `2` is unready, unaborted, and round `t₀` is unverified. -/
@[expose] def FailInv (t₀ : ℕ) (st : AuthGMWHybridState 3) : Prop :=
  (st.party 0).ready 2 = false ∧ (st.party 0).aborted = false ∧
    (st.party 0).sacVerified (2, t₀) = false

private theorem failInv_bind {cap : ℕ → ℕ} {κ t₀ : ℕ} {α : Type}
    {m : ProbOracleComp (AuthGMWSubSpec 3) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec 3) (AuthGMWNetR × AuthGMWHybridState 3)}
    {sub : AuthGMWSubState 3 cap κ C12}
    (hk : ∀ a sub₀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty (k a))
        (authGMWMkSub sub₀))).support → FailInv t₀ st') :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty (m >>= k))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  intro st' r sub' hmem
  rw [authGMWRunSub_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨a, sub₀⟩, _, hmem'⟩
  exact hk a sub₀ st' r sub' hmem'

private theorem failInv_pure {cap : ℕ → ℕ} {κ t₀ : ℕ} {r : AuthGMWNetR}
    {st' : AuthGMWHybridState 3} (hst' : FailInv t₀ st') (sub₀ : AuthGMWSubState 3 cap κ C12) :
    ∀ st'' r' sub', ((r', st''), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty (pure (r, st')))
        (authGMWMkSub sub₀))).support → FailInv t₀ st'' := by
  intro st'' r' sub' hmem
  rw [authGMWRunSub_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem
  obtain ⟨h1, _⟩ := Prod.mk.inj hmem
  exact (Prod.mk.inj h1).2 ▸ hst'

private theorem failInv_upd0 {t₀ : ℕ} {st : AuthGMWHybridState 3} {p : AuthGMWPartyState 3}
    (hr : p.ready 2 = false) (ha : p.aborted = false) (hs : p.sacVerified (2, t₀) = false) :
    FailInv t₀ (st.updParty 0 p) :=
  ⟨by simpa [AuthGMWHybridState.updParty] using hr,
    by simpa [AuthGMWHybridState.updParty] using ha,
    by simpa [AuthGMWHybridState.updParty] using hs⟩

private theorem failInv_sacStartProd {cap : ℕ → ℕ} {κ t₀ t : ℕ} {q : AuthGMWNetQ 3}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st)
    (hq : q = .sacStart 0 2 t ∨ q = .sacFinishProd 0 2 t) :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 q st))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  rcases hq with rfl | rfl
  · dsimp only [authGMWNetHandle, authGMWHandleSacStartProd]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · cases (st.party 0).wireCmd 2 with
      | none => exact failInv_pure hfail sub
      | some op => cases op with
        | input _ => exact failInv_pure hfail sub
        | gate g => cases g with
          | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
          | and _ _ =>
            apply failInv_bind; intro _ _
            apply failInv_bind; intro _ _
            apply failInv_bind; intro _ sub₂
            refine failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₂
            · exact hfail.1
            · exact hfail.2.1
            · exact hfail.2.2
    · exact failInv_pure hfail sub
  · dsimp only [authGMWNetHandle, authGMWHandleSacStartProd]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · cases (st.party 0).wireCmd 2 with
      | none => exact failInv_pure hfail sub
      | some op => cases op with
        | input _ => exact failInv_pure hfail sub
        | gate g => cases g with
          | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
          | and _ _ =>
            refine failInv_bind fun acc sub₀ => ?_
            cases acc with
            | none => exact failInv_pure hfail sub₀
            | some _ =>
              refine failInv_bind fun _ sub₁ => failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₁
              · exact hfail.1
              · exact hfail.2.1
              · exact hfail.2.2
    · exact failInv_pure hfail sub

private theorem failInv_sacCoin {cap : ℕ → ℕ} {κ t₀ t : ℕ} {q : AuthGMWNetQ 3}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st)
    (hq : q = .sacCommitCoin 0 2 t ∨ q = .sacOpenCoin 0 2 t) :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 q st))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  rcases hq with rfl | rfl
  · dsimp only [authGMWNetHandle, authGMWHandleSacCoin]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · cases (st.party 0).wireCmd 2 with
      | none => exact failInv_pure hfail sub
      | some op => cases op with
        | input _ => exact failInv_pure hfail sub
        | gate g => cases g with
          | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
          | and _ _ =>
            refine failInv_bind fun ok sub₀ => ?_
            split_ifs
            · refine failInv_bind fun _ _ => failInv_bind fun _ sub₂ =>
                failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₂
              · exact hfail.1
              · exact hfail.2.1
              · exact hfail.2.2
            · exact failInv_pure hfail sub₀
    · exact failInv_pure hfail sub
  · dsimp only [authGMWNetHandle, authGMWHandleSacCoin]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · refine failInv_bind fun ok sub₀ => ?_
      split_ifs
      · refine failInv_bind fun _ sub₁ => failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₁
        · exact hfail.1
        · exact hfail.2.1
        · exact hfail.2.2
      · exact failInv_pure hfail sub₀
    · exact failInv_pure hfail sub

private theorem failInv_sacOpen {cap : ℕ → ℕ} {κ t₀ t : ℕ} {q : AuthGMWNetQ 3}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st)
    (hq : q = .sacOpenD 0 2 t ∨ q = .sacOpenV 0 2 t) :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 q st))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  rcases hq with rfl | rfl
  · dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · cases (st.party 0).wireCmd 2 with
      | none => exact failInv_pure hfail sub
      | some op => cases op with
        | input _ => exact failInv_pure hfail sub
        | gate g => cases g with
          | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
          | and _ _ =>
            refine failInv_bind fun acc sub₀ => ?_
            cases acc with
            | none => exact failInv_pure hfail sub₀
            | some _ =>
              refine failInv_bind fun _ sub₁ => failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₁
              · exact hfail.1
              · exact hfail.2.1
              · exact hfail.2.2
    · exact failInv_pure hfail sub
  · dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]; rw [ite_eq_right zero_notMem_C12]
    split_ifs
    · cases (st.party 0).wireCmd 2 with
      | none => exact failInv_pure hfail sub
      | some op => cases op with
        | input _ => exact failInv_pure hfail sub
        | gate g => cases g with
          | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
          | and _ _ =>
            refine failInv_bind fun acc sub₀ => ?_
            cases acc with
            | none => exact failInv_pure hfail sub₀
            | some _ =>
              refine failInv_bind fun _ sub₁ => failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₁
              · exact hfail.1
              · exact hfail.2.1
              · exact hfail.2.2
    · exact failInv_pure hfail sub

private theorem failInv_sacVerify {cap : ℕ → ℕ} {κ t₀ t : ℕ} (hne : t ≠ t₀)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st) :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 (.sacVerify 0 2 t) st))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  have hne' : (2, t₀) ≠ (2, t) := fun h => hne (Prod.mk.inj h).2.symm
  dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]; rw [ite_eq_right zero_notMem_C12]
  split_ifs
  · cases (st.party 0).wireCmd 2 with
    | none => exact failInv_pure hfail sub
    | some op => cases op with
      | input _ => exact failInv_pure hfail sub
      | gate g => cases g with
        | const _ | not _ | xor _ _ => exact failInv_pure hfail sub
        | and _ _ =>
          refine failInv_bind fun acc sub₀ => ?_
          cases acc with
          | none => exact failInv_pure hfail sub₀
          | some _ =>
            dsimp only; split_ifs
            · refine failInv_pure (failInv_upd0 ?_ ?_ ?_) sub₀
              · exact hfail.1
              · exact hfail.2.1
              · simp [hne', hfail.2.2]
            · exact failInv_pure hfail sub₀
  · exact failInv_pure hfail sub

private theorem failInv_sync {cap : ℕ → ℕ} {κ t₀ : ℕ} {q : AuthGMWNetQ 3}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st)
    (hq : match q with
      | .syncChallenge _ _ | .syncRespond _ _ | .syncVerify _ => True | _ => False) :
    ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 q st))
        (authGMWMkSub sub))).support → FailInv t₀ st' := by
  cases q with
  | syncChallenge sk _ =>
    dsimp only [authGMWNetHandle, authGMWHandleSync]
    split_ifs
    · exact failInv_pure (st' := authGMWUpdSyncCh st sk _) hfail sub
    · refine failInv_bind fun _ _ => failInv_bind fun _ _ => failInv_bind fun _ _ =>
        failInv_bind fun _ sub₄ => ?_
      split_ifs
      · exact failInv_bind fun ch sub₅ =>
          failInv_pure (st' := authGMWUpdSyncCh st sk ch) hfail sub₅
      · exact failInv_pure hfail sub₄
    · exact failInv_pure hfail sub
    · exact failInv_pure hfail sub
  | syncRespond sk _ =>
    dsimp only [authGMWNetHandle, authGMWHandleSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · rw [dite_eq_left hne]
      by_cases hv : (sk.valid κ (cap κ) && (st.pub.syncResponse sk).isNone) = true
      · rw [ite_eq_left hv]
        cases st.pub.syncChallenge sk with
        | none => exact failInv_pure hfail sub
        | some _ =>
          dsimp only
          by_cases hs : sk.sender ∈ C12
          · simp only [hs, ↓reduceIte]
            exact failInv_pure (st' := authGMWUpdSyncResp st sk _) hfail sub
          · simp only [hs, ↓reduceIte]
            split_ifs
            · exact failInv_bind fun _ _ => failInv_bind fun _ sub₂ =>
                failInv_pure (st' := authGMWUpdSyncResp st sk _) hfail sub₂
            · exact failInv_pure hfail sub
      · rw [ite_eq_right hv]
        exact failInv_pure hfail sub
    · rw [dite_eq_right hne]
      exact failInv_pure hfail sub
  | syncVerify sk =>
    dsimp only [authGMWNetHandle, authGMWHandleSync]
    by_cases hne : sk.verifier ≠ sk.sender
    · rw [dite_eq_left hne]
      by_cases hv : (sk.verifier ∉ C12 && sk.valid κ (cap κ) &&
          !(st.party sk.verifier).syncVerified sk) = true
      · rw [ite_eq_left hv]
        cases st.pub.syncChallenge sk with
        | none => exact failInv_pure hfail sub
        | some _ =>
          cases st.pub.syncResponse sk with
          | none => exact failInv_pure hfail sub
          | some _ =>
            dsimp only
            refine failInv_bind fun _ _ => failInv_bind fun _ sub₂ => ?_
            split_ifs
            · refine failInv_pure ?_ sub₂
              by_cases h : (0 : Fin 3) = sk.verifier
              · rw [← h]
                simpa [FailInv, AuthGMWHybridState.updParty] using hfail
              · simpa [FailInv, AuthGMWHybridState.updParty, h] using hfail
            · exact failInv_pure hfail sub₂
      · rw [ite_eq_right hv]
        exact failInv_pure hfail sub
    · rw [dite_eq_right hne]
      exact failInv_pure hfail sub
  | _ => exact False.elim hq

private theorem failInv_step_sub {cap : ℕ → ℕ} {κ t₀ : ℕ}
    {j : Fin (pairCount 3 + 1)} {subQ : RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWSubBackQ 3 j)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st) :
    ∀ x ∈ (Machine.closeEval (((AuthGMWR3 cap κ C12).handle (.inr (.inr (.sub j subQ)))).run
        (authGMWMkSt st sub))).support, FailInv t₀ x.2.1 := by
  intro x hx
  refine Fin.cases ?_ ?_ j subQ hx
  · intro subQ hx
    have h0 := closeEval_authGMWReal_subNet_multiHCom 3 cap κ C12 subQ st sub
    change x ∈ (Machine.closeEval (((corruptRouter C12 (authGMWProtocol 3 cap κ C12)).handle
      (.inr (.inr (.sub 0 subQ)))).run (st, sub))).support at hx
    rw [h0] at hx
    simpa [(PMF.mem_support_pure_iff _ _).mp hx] using hfail
  · intro e subQ hx
    have he := closeEval_authGMWReal_subNet_pairMul 3 cap κ C12 e subQ st sub
    change x ∈ (Machine.closeEval (((corruptRouter C12 (authGMWProtocol 3 cap κ C12)).handle
      (.inr (.inr (.sub e.succ subQ)))).run (st, sub))).support at hx
    rw [he, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨_, _⟩, _, rfl⟩
    exact hfail

private theorem failInv_step_net {cap : ℕ → ℕ} {κ t₀ : ℕ}
    {q : AuthGMWNetQ 3} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hq : ∀ st' r sub', ((r, st'), authGMWMkSub sub') ∈
      (Machine.closeEval ((AuthGMWRSub3 cap κ C12).runFrom
        (liftHetMultiParty (authGMWNetHandle κ (cap κ) C12 q st))
        (authGMWMkSub sub))).support → FailInv t₀ st') :
    ∀ x ∈ (Machine.closeEval (((AuthGMWR3 cap κ C12).handle (.inr (.inr (.outer q)))).run
        (authGMWMkSt st sub))).support, FailInv t₀ x.2.1 := by
  intro x hx
  have hn := closeEval_authGMWReal_net_eq 3 cap κ C12 q st sub
  change x ∈ (Machine.closeEval (((corruptRouter C12 (authGMWProtocol 3 cap κ C12)).handle
    (.inr (.inr (.outer q)))).run (st, sub))).support at hx
  rw [hn, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨⟨r, st'⟩, sub'⟩, hmem, rfl⟩
  exact hq st' r sub' hmem

private theorem failInv_envRunMul {cap : ℕ → ℕ} {κ t₀ : ℕ}
    (e : Fin (pairCount 3)) (mId : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st) :
    AuthGMWRunsUnit cap κ C12 st sub (authGMWEnvRunMul e mId) fun st' _ => FailInv t₀ st' := by
  unfold authGMWEnvRunMul authGMWEnvPairBack
  refine AuthGMWRunsUnit.of_support (failInv_step_sub hfail) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
      AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
        AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
          AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h => AuthGMWRunsUnit.pure h

private theorem failInv_envSyncCorrupt {cap : ℕ → ℕ} {κ t₀ : ℕ}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st) :
    AuthGMWRunsUnit cap κ C12 st sub (authGMWEnvSyncCorrupt κ sk hne bit)
      fun st' _ => FailInv t₀ st' := by
  unfold authGMWEnvSyncCorrupt authGMWEnvMHIn authGMWEnvPairIn authGMWEnvMHBack
    authGMWEnvDelivPairCom authGMWEnvDelivPairOpen authGMWEnvPairBack authGMWEnvN
  refine AuthGMWRunsUnit.of_support (failInv_step_sub hfail) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.bind (AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
      AuthGMWRunsUnit.pure h) fun _ _ h =>
    AuthGMWRunsUnit.bind (AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
      AuthGMWRunsUnit.pure h) fun _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sync h trivial)) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sync h trivial)) fun _ _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
    AuthGMWRunsUnit.bind (AuthGMWRunsUnit.of_support (failInv_step_sub h) fun _ _ _ h =>
      AuthGMWRunsUnit.pure h) fun _ _ h =>
    AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sync h trivial)) fun _ _ _ h =>
      AuthGMWRunsUnit.pure h

private theorem failInv_envCollusionSacRound {cap : ℕ → ℕ} {κ t₀ t : ℕ} (hne : t ≠ t₀)
    (cCorrupt : Bool) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hfail : FailInv t₀ st) :
    AuthGMWRunsUnit cap κ C12 st sub (envCollusionSacRound κ t cCorrupt)
      fun st' _ => FailInv t₀ st' := by
  have hsyncAll : ∀ s v (hv : s ≠ v) st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub' (authGMWEnvSyncCorruptAll κ s v hv (.sacMask t) 2 false)
        fun st'' _ => FailInv t₀ st'' := fun s v hv st' sub' hf =>
    AuthGMWRunsUnit.foldlM_range (I := fun _ st'' _ => FailInv t₀ st'')
      (fun r => authGMWEnvSyncCorrupt κ ⟨s, v, .sacMask t, 2, r⟩ hv false)
      (fun _ _ _ hf' => failInv_envSyncCorrupt _ hv false hf') (κ + 1) st' sub' hf
  have hsub : ∀ {st' sub'} {j : Fin (pairCount 3 + 1)}
      {subQ : RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWSubBackQ 3 j)}
      {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}, FailInv t₀ st' →
      (∀ r st'' sub'', FailInv t₀ st'' →
        AuthGMWRunsUnit cap κ C12 st'' sub'' (f r) fun s _ => FailInv t₀ s) →
      AuthGMWRunsUnit cap κ C12 st' sub'
        (ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.sub j subQ))) >>= f)
        fun s _ => FailInv t₀ s := fun hf hk =>
    AuthGMWRunsUnit.of_support (failInv_step_sub hf) fun _ _ _ h => hk _ _ _ h
  have hp1 : ∀ st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub' (envCollusionSacPrep1 κ t)
        fun st'' _ => FailInv t₀ st'' := fun st' sub' hf => by
    unfold envCollusionSacPrep1 authGMWEnvN authGMWEnvMHIn authGMWEnvPairIn
    refine AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacStartProd hf (.inl rfl)))
      fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 8 refine hsub h fun _ _ _ h => ?_
    exact AuthGMWRunsUnit.bind (hsyncAll 1 0 (by decide) _ _ h) fun _ _ h =>
      AuthGMWRunsUnit.bind (hsyncAll 2 0 (by decide) _ _ h) fun _ _ h => AuthGMWRunsUnit.pure h
  have hp2 : ∀ st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub' (envCollusionSacPrep2 κ t cCorrupt)
        fun st'' _ => FailInv t₀ st'' := fun st' sub' hf => by
    unfold envCollusionSacPrep2 authGMWEnvN authGMWEnvMHIn authGMWEnvMHBack
    refine AuthGMWRunsUnit.bind (failInv_envRunMul authGMWE01 _ hf) fun _ _ h =>
      AuthGMWRunsUnit.bind (failInv_envRunMul authGMWE01 _ h) fun _ _ h =>
      AuthGMWRunsUnit.bind (failInv_envRunMul authGMWE02 _ h) fun _ _ h =>
      AuthGMWRunsUnit.bind (failInv_envRunMul authGMWE02 _ h) fun _ _ h =>
      AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacStartProd h (.inr rfl)))
        fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 8 refine hsub h fun _ _ _ h => ?_
    exact AuthGMWRunsUnit.pure h
  have hc : ∀ st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub' (envCollusionSacCoin κ t)
        fun st'' _ => FailInv t₀ st'' := fun st' sub' hf => by
    unfold envCollusionSacCoin authGMWEnvN authGMWEnvMHIn authGMWEnvMHBack
    refine AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacCoin hf (.inl rfl)))
      fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 4 refine hsub h fun _ _ _ h => ?_
    refine AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacCoin h (.inr rfl)))
      fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 4 refine hsub h fun _ _ _ h => ?_
    exact AuthGMWRunsUnit.pure h
  have hv : ∀ st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub' (envCollusionSacOpenVerify κ t)
        fun st'' _ => FailInv t₀ st'' := fun st' sub' hf => by
    unfold envCollusionSacOpenVerify authGMWEnvN authGMWEnvMHIn authGMWEnvMHBack
    refine hsub hf fun _ _ _ h => AuthGMWRunsUnit.of_support
      (failInv_step_net (failInv_sacOpen h (.inl rfl))) fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 5 refine hsub h fun _ _ _ h => ?_
    refine AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacOpen h (.inr rfl)))
      fun _ s _ (h : FailInv t₀ s) => ?_
    iterate 4 refine hsub h fun _ _ _ h => ?_
    exact AuthGMWRunsUnit.of_support (failInv_step_net (failInv_sacVerify hne h))
      fun _ _ _ h => AuthGMWRunsUnit.pure h
  exact AuthGMWRunsUnit.bind (hp1 st sub hfail) fun _ _ h =>
    AuthGMWRunsUnit.bind (hp2 _ _ h) fun _ _ h =>
      AuthGMWRunsUnit.bind (hc _ _ h) fun _ _ h => hv _ _ h

/-- Once sacrifice round `t₀` fails verification, all remaining rounds + finalize yield `0`. -/
theorem collusion_fail_zero {cap : ℕ → ℕ} {κ t₀ m k : ℕ} (ht₀ : t₀ < κ + 1)
    (hlt : t₀ < m) (cCorrupt : ℕ → Bool) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hfail : FailInv t₀ st) :
    AuthGMWRunsProb cap κ C12 st sub (do
      let _ ← (List.range' m k).foldlM (fun _ t => envCollusionSacRound κ t (cCorrupt t)) ()
      let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
      let rw2 ← authGMWEnvP 0 (.queryWire 2)
      pure (decide (rw2 = some AuthGMWOutput.wireReady))) 0 := by
  have hloop : ∀ (m' k' : ℕ), t₀ < m' → ∀ st' sub', FailInv t₀ st' →
      AuthGMWRunsUnit cap κ C12 st' sub'
        ((List.range' m' k').foldlM (fun _ t => envCollusionSacRound κ t (cCorrupt t)) ())
        fun st'' _ => FailInv t₀ st'' := by
    intro m' k'; induction k' generalizing m' with
    | zero => intro _ st' sub' hf; exact AuthGMWRunsUnit.pure hf
    | succ k' ih =>
      intro hm' st' sub' hf
      rw [List.range'_succ, List.foldlM_cons]
      exact AuthGMWRunsUnit.bind (failInv_envCollusionSacRound (by omega) (cCorrupt m') hf)
        fun st'' sub'' hf' => ih (m' + 1) (by omega) st'' sub'' hf'
  refine hloop m k hlt st sub hfail _ 0 fun st' sub' hf' => ?_
  have hall : authGMWAllSacVerified κ (st'.party 0) 2 = false := by
    rw [authGMWAllSacVerified, List.all_eq_false]
    exact ⟨t₀, List.mem_range.mpr ht₀, by simp [hf'.2.2]⟩
  have hfin : Machine.closeEval (((AuthGMWR3 cap κ C12).handle
      (.inr (.inr (.outer (.finalizeWire 2 (.gate (.and 0 1))))))).run (authGMWMkSt st' sub')) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt st' sub') := by
    refine closeEval_authGMWNet_pure ?_
    dsimp only [authGMWNetHandle]
    rw [finRange_three]
    simp only [List.foldlM_cons, List.foldlM_nil, authGMWPartyCanFinalize, zero_notMem_C12,
      one_mem_C12, two_mem_C12, ↓reduceIte, hall, Bool.and_false, Bool.false_and, pure_bind,
      Bool.false_eq_true]
    exact authGMWRunSub_pure _ sub'
  refine AuthGMWRunsProb.step_pure hfin ?_
  have hq : Machine.closeEval (((AuthGMWR3 cap κ C12).handle (.inl (0, .queryWire 2))).run
      (authGMWMkSt st' sub')) = PMF.pure (none, authGMWMkSt st' sub') := by
    refine (closeEval_authGMWEnvP_honest zero_notMem_C12 (.queryWire 2) st' sub').trans ?_
    simp [AuthGMWPartyState.onInput, hf'.1, hf'.2.1, AuthGMWHybridState.updParty,
      Function.update_eq_self]
  exact AuthGMWRunsProb.step_pure hq (AuthGMWRunsProb.pure_eq false)

/-! ### Passing-branch invariant, sacrifice-round induction, and tail -/

/-- Pairwise corruption projection of `C12` on edge `authGMWE01`. -/
theorem pairCorrupt_e01_C12 :
    pairCorrupt (pair0 authGMWE01) (pair1 authGMWE01) (pair0_ne_pair1 authGMWE01) C12 = {1} := by
  decide

/-- Pairwise corruption projection of `C12` on edge `authGMWE02`. -/
theorem pairCorrupt_e02_C12 :
    pairCorrupt (pair0 authGMWE02) (pair1 authGMWE02) (pair0_ne_pair1 authGMWE02) C12 = {1} := by
  decide

/-- Party `1` has local role `1` on edge `authGMWE01`. -/
theorem pairIndex_e01_1 :
    pairIndex (pair0 authGMWE01) (pair1 authGMWE01) (pair0_ne_pair1 authGMWE01) 1 = some 1 := by
  decide

/-- Party `2` has local role `1` on edge `authGMWE02`. -/
theorem pairIndex_e02_2 :
    pairIndex (pair0 authGMWE02) (pair1 authGMWE02) (pair0_ne_pair1 authGMWE02) 2 = some 1 := by
  decide

/-- Backdoor delivery of sender `s`'s commitment at slot `id` to party `0`. -/
theorem step_mhDelivCommit {cap : ℕ → ℕ} {κ : ℕ} {s : Fin 3} {id : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} {M : MultiHComState 3}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hne : (0 : Fin 3) ≠ s) (hnab : (M.bank s).aborted = false)
    (hsome : ((M.bank s).bits id).isSome = true)
    (h : ∀ r, AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 (mhUpdBank M s fun bk =>
      { bk with comDelivered := Function.update bk.comDelivered (id, 0) true })) (f r) P) :
    AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 M)
      (authGMWEnvMHBack (.deliverCommit s id 0) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverCommit M s 0 id hne hnab hsome,
    authGMWUpdSub0_idem]
  exact h _

/-- Invariant holding with sacrifice rounds `< done` verified and rounds `≥ fresh` untouched. -/
structure CollusionInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (done fresh : ℕ)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  /-- Field `wf`. -/
  wf : AuthGMWSubWF cap κ C12 sub
  /-- Field `p0Ab`. -/
  p0Ab : (st.party 0).aborted = false
  /-- Field `p0Rdy2`. -/
  p0Rdy2 : (st.party 0).ready 2 = false
  /-- Field `p0Cmd2`. -/
  p0Cmd2 : (st.party 0).wireCmd 2 = some (.gate (.and 0 1))
  /-- Field `p0St2`. -/
  p0St2 : (st.party 0).started 2 = true
  /-- Field `p0ShC2`. -/
  p0ShC2 : (st.party 0).shareCommitted 2 = true
  /-- Field `p0Sh0`. -/
  p0Sh0 : (st.party 0).share 0 = a
  /-- Field `p0Sh1`. -/
  p0Sh1 : (st.party 0).share 1 = false
  /-- Field `p0Sh2`. -/
  p0Sh2 : (st.party 0).share 2 = (a && b)
  /-- Field `p0SacDone`. -/
  p0SacDone : ∀ t < done, (st.party 0).sacVerified (2, t) = true
  /-- Field `p0SacFresh`. -/
  p0SacFresh : ∀ t, fresh ≤ t → t < κ + 1 →
    (st.party 0).sacStarted (2, t) = false ∧ (st.party 0).sacProdCommitted (2, t) = false ∧
    (st.party 0).sacCoinCommitted (2, t) = false ∧ (st.party 0).sacCoinOpened (2, t) = false ∧
    (st.party 0).sacDOpened (2, t) = false ∧ (st.party 0).sacVOpened (2, t) = false ∧
    (st.party 0).sacVerified (2, t) = false
  /-- Field `p0SyncWire2`. -/
  p0SyncWire2 : ∀ s : Fin 3, s ≠ 0 → ∀ r < κ + 1,
    (st.party 0).syncVerified ⟨s, 0, .share, 2, r⟩ = true ∧
    (st.party 0).syncVerified ⟨s, 0, .locAnd, 2, r⟩ = true ∧
    (st.party 0).syncVerified ⟨s, 0, .cross, 2, r⟩ = true
  /-- Field `p0SyncSacFresh`. -/
  p0SyncSacFresh : ∀ s : Fin 3, s ≠ 0 → ∀ t, fresh ≤ t → t < κ + 1 → ∀ r < κ + 1,
    (st.party 0).syncVerified ⟨s, 0, .sacMask t, 2, r⟩ = false
  /-- Field `pubSyncFresh`. -/
  pubSyncFresh : ∀ s : Fin 3, s ≠ 0 → ∀ t, fresh ≤ t → t < κ + 1 → ∀ r < κ + 1,
    st.pub.syncChallenge ⟨s, 0, .sacMask t, 2, r⟩ = none ∧
    st.pub.syncResponse ⟨s, 0, .sacMask t, 2, r⟩ = none
  /-- Field `mhSh0`. -/
  mhSh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 .share) = some (a && b)
  /-- Field `mhSh1`. -/
  mhSh1 : ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 .share) = some true
  /-- Field `mhSh2`. -/
  mhSh2 : ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 .share) = some false
  /-- Field `mhLin1`. -/
  mhLin1 : ((sub 0).bank 1).opened (mpGMWLinAnd κ 2 (1 : Fin 3)) = some false ∧
    ((sub 0).bank 1).openDelivered (mpGMWLinAnd κ 2 (1 : Fin 3), 0) = true
  /-- Field `mhLin2`. -/
  mhLin2 : ((sub 0).bank 2).opened (mpGMWLinAnd κ 2 (2 : Fin 3)) = some false ∧
    ((sub 0).bank 2).openDelivered (mpGMWLinAnd κ 2 (2 : Fin 3), 0) = true
  /-- Field `mhSacFresh`. -/
  mhSacFresh : ∀ (i : Fin 3) (t : ℕ), fresh ≤ t → t < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  /-- Field `mhMaskFresh`. -/
  mhMaskFresh : ∀ (s : Fin 3), s ≠ 0 → ∀ t, fresh ≤ t → t < κ + 1 → ∀ r < κ + 1,
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.mask 0 (.sacMask t) r)) = none
  /-- Field `e01State`. -/
  e01State :
    ((sub authGMWE01.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    (sub authGMWE01.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
      .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) ∧
    ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false ∧
    ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true
  /-- Field `e02State`. -/
  e02State :
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    (sub authGMWE02.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
      .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true
  /-- Field `pairSacFresh`. -/
  pairSacFresh : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
    ∀ t, fresh ≤ t → t < κ + 1 →
      (∀ r : Fin 2,
        ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMask t)) = none ∧
        ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
        ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none) ∧
      (∀ r < κ + 1,
        ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.mask (.sacMask t) r)) = none) ∧
      (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) = {} ∧
      (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) = {}

/-- Once all `κ + 1` sacrifice rounds pass, `finalizeWire 2` + `queryWire 2` yields `1`. -/
theorem runs_envCollusionTail {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b (κ + 1) (κ + 1) st sub) :
    AuthGMWRunsProb cap κ C12 st sub (do
      let _ ← authGMWEnvN (.finalizeWire 2 (.gate (.and 0 1)))
      let rw2 ← authGMWEnvP 0 (.queryWire 2)
      pure (decide (rw2 = some AuthGMWOutput.wireReady))) 1 := by
  have hw2 : 2 < cap κ := by omega
  have hw0 : 0 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  have hallSac : authGMWAllSacVerified κ (st.party 0) 2 = true := by
    rw [authGMWAllSacVerified, List.all_eq_true]
    intro t ht
    exact hinv.p0SacDone t (List.mem_range.mp ht)
  have hsync : ∀ (s : Fin 3) (hs : s ≠ 0),
      authGMWAllSyncVerified κ (st.party 0) s 0 .share 2 = true ∧
      authGMWAllSyncVerified κ (st.party 0) s 0 .locAnd 2 = true ∧
      authGMWAllSyncVerified κ (st.party 0) s 0 .cross 2 = true := fun s hs => by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [authGMWAllSyncVerified, List.all_eq_true]
        intro r hr
        have h := hinv.p0SyncWire2 s hs r (List.mem_range.mp hr)
        first | exact h.1 | exact h.2.1 | exact h.2.2
  have hidsCross : (mpGMWPairLinCross κ 2).all (· < authGMWPairCap cap κ) = true := by
    simp only [mpGMWPairLinCross, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨mpGMWPairSlot_lt (sl := .cross) hw2 trivial,
      mpGMWPairSlot_lt (sl := .mulAB) hw2 trivial, mpGMWPairSlot_lt (sl := .mulBA) hw2 trivial⟩
  have hcheckPeer : ∀ (j : Fin 3) (h0j : (0 : Fin 3) ≠ j)
      (_ : (sub (findPair 0 j h0j).succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
        .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share))
      (_ : ((sub (findPair 0 j h0j).succ).hcomAnd.hcom.bank 1).opened
        (mpGMWPairLinCross κ 2) = some false)
      (_ : ((sub (findPair 0 j h0j).succ).hcomAnd.hcom.bank 1).openDelivered
        (mpGMWPairLinCross κ 2) = true)
      (_ : ((sub 0).bank j).opened (mpGMWLinAnd κ 2 j) = some false)
      (_ : ((sub 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) = true),
      (AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty
        (authGMWCheckPeerWire κ 0 j h0j (st.party 0) 2 (.gate (.and 0 1))))
        (authGMWMkSub sub) = pure (true, authGMWMkSub sub) :=
    fun j h0j hAnd hCrossOp hCrossDel hLinOp hLinDel => by
      have hr0 : pairRoleOf (0 : Fin 3) j = 0 := by fin_cases j <;> simp at h0j ⊢
      have hr1 : pairRoleOf j (0 : Fin 3) = 1 := by fin_cases j <;> simp at h0j ⊢
      have hs := hsync j h0j.symm
      dsimp only [authGMWCheckPeerWire]
      rw [hs.1, hs.2.1, hs.2.2]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      rw [authGMWRunSub_qPair_bind h0j zero_notMem_C12, hr0,
        hm_stepInput_queryAnd _ 0 1 _ _ _ (by decide)
          ((hinv.wf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw0 trivial)
          ((hinv.wf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw1 trivial)
          ((hinv.wf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .locAnd) hw2 trivial) hAnd]
      dsimp only
      rw [Function.update_eq_self, authGMWRunSub_qPair_bind h0j zero_notMem_C12, hr0,
        hm_queryOpen _ 0 1 _ false (by decide)
          ((hinv.wf.pairStateCap _).symm ▸ hidsCross) hCrossDel hCrossOp]
      dsimp only
      rw [Function.update_eq_self, authGMWRunSub_qMH_bind zero_notMem_C12,
        mh_queryOpen (sub 0) 0 j _ false h0j hLinDel hLinOp]
      dsimp only
      rw [Function.update_eq_self, hr1]
      simp only [decide_true, Bool.and_self]
      exact authGMWRunSub_pure true sub
  let stF : AuthGMWHybridState 3 :=
    { st with
        party := fun i =>
          if i ∈ C12 then st.party i
          else { st.party i with ready := Function.update (st.party i).ready 2 true } }
  have hfin : Machine.closeEval (((AuthGMWR3 cap κ C12).handle
      (.inr (.inr (.outer (.finalizeWire 2 (.gate (.and 0 1))))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt stF sub) := by
    refine closeEval_authGMWNet_pure ?_
    dsimp only [authGMWNetHandle]
    rw [authGMWRunSub_bind, finRange_three]
    simp only [List.foldlM_cons, List.foldlM_nil, authGMWPartyCanFinalize, zero_notMem_C12,
      one_mem_C12, two_mem_C12, decide_eq_true hw2, decide_true, hinv.p0Ab, hinv.p0Rdy2,
      hinv.p0ShC2, hallSac, hinv.p0Cmd2, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [authGMWRunSub_bind, authGMWRunSub_bind, foldlM_finRange3_peers (0 : Fin 3),
      authGMWRunSub_bind, authGMWRunSub_bind]
    dsimp only [peerA3, peerB3]
    rw [hcheckPeer 1 (by decide) hinv.e01State.2.2.1 hinv.e01State.2.2.2.1 hinv.e01State.2.2.2.2
        hinv.mhLin1.1 hinv.mhLin1.2, pure_bind, authGMWRunSub_pure, pure_bind, authGMWRunSub_bind,
      hcheckPeer 2 (by decide) hinv.e02State.2.2.1 hinv.e02State.2.2.2.1 hinv.e02State.2.2.2.2
        hinv.mhLin2.1 hinv.mhLin2.2, pure_bind, authGMWRunSub_pure, pure_bind]
    simp only [pure_bind, Bool.and_self, authGMWRunSub_pure, ↓reduceIte]
    rfl
  refine AuthGMWRunsProb.step_pure hfin ?_
  have hq : Machine.closeEval (((AuthGMWR3 cap κ C12).handle (.inl (0, .queryWire 2))).run
      (authGMWMkSt stF sub)) = PMF.pure (some .wireReady, authGMWMkSt stF sub) := by
    refine (closeEval_authGMWEnvP_honest zero_notMem_C12 (.queryWire 2) stF sub).trans ?_
    have hon : (stF.party 0).onInput (cap κ) 0 (.queryWire 2) = (some .wireReady, stF.party 0) := by
      simp [AuthGMWPartyState.onInput, stF, hw2, hinv.p0Ab]
    dsimp only
    rw [hon]
    simp [AuthGMWHybridState.updParty]
  exact AuthGMWRunsProb.step_pure hq (AuthGMWRunsProb.pure_eq true)

/-! ### Reusable `CollusionInv` frame-preservation lemmas -/

/-- Generic frame lifter for `CollusionInv`, advancing the fresh-round bound from `fresh` to
`fresh'` whenever wire `0..2` shares, linear openings, and all rounds `≥ fresh'` are preserved. -/
theorem CollusionInv.of_frame {cap : ℕ → ℕ} {κ done fresh fresh' : ℕ} {a b : Bool}
    (hfr : fresh ≤ fresh') {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b done fresh st sub) (hwf' : AuthGMWSubWF cap κ C12 sub')
    (hp0 : (st'.party 0).aborted = (st.party 0).aborted ∧
      (st'.party 0).ready 2 = (st.party 0).ready 2 ∧
      (st'.party 0).wireCmd 2 = (st.party 0).wireCmd 2 ∧
      (st'.party 0).started 2 = (st.party 0).started 2 ∧
      (st'.party 0).shareCommitted 2 = (st.party 0).shareCommitted 2 ∧
      (st'.party 0).share = (st.party 0).share ∧
      (∀ t' < done, (st'.party 0).sacVerified (2, t') = (st.party 0).sacVerified (2, t')) ∧
      (∀ t', fresh' ≤ t' → t' < κ + 1 →
        (st'.party 0).sacStarted (2, t') = (st.party 0).sacStarted (2, t') ∧
        (st'.party 0).sacProdCommitted (2, t') = (st.party 0).sacProdCommitted (2, t') ∧
        (st'.party 0).sacCoinCommitted (2, t') = (st.party 0).sacCoinCommitted (2, t') ∧
        (st'.party 0).sacCoinOpened (2, t') = (st.party 0).sacCoinOpened (2, t') ∧
        (st'.party 0).sacDOpened (2, t') = (st.party 0).sacDOpened (2, t') ∧
        (st'.party 0).sacVOpened (2, t') = (st.party 0).sacVOpened (2, t') ∧
        (st'.party 0).sacVerified (2, t') = (st.party 0).sacVerified (2, t')) ∧
      (∀ s : Fin 3, s ≠ 0 → ∀ r < κ + 1,
        (st'.party 0).syncVerified ⟨s, 0, .share, 2, r⟩ = true ∧
        (st'.party 0).syncVerified ⟨s, 0, .locAnd, 2, r⟩ = true ∧
        (st'.party 0).syncVerified ⟨s, 0, .cross, 2, r⟩ = true) ∧
      (∀ s : Fin 3, s ≠ 0 → ∀ t', fresh' ≤ t' → t' < κ + 1 → ∀ r < κ + 1,
        (st'.party 0).syncVerified ⟨s, 0, .sacMask t', 2, r⟩ = false))
    (hpub : ∀ s : Fin 3, s ≠ 0 → ∀ t', fresh' ≤ t' → t' < κ + 1 → ∀ r < κ + 1,
      st'.pub.syncChallenge ⟨s, 0, .sacMask t', 2, r⟩ = none ∧
      st'.pub.syncResponse ⟨s, 0, .sacMask t', 2, r⟩ = none)
    (hmh : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
      (w = 2 → sl = .share ∨ ∃ t', fresh' ≤ t' ∧ t' < κ + 1 ∧
        (sl = .sacMask t' ∨ sl = .sacProd t' ∨ sl = .sacCoin t' ∨
          ∃ r < κ + 1, sl = .mask 0 (.sacMask t') r)) →
      ((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl))
    (hlin : ∀ j ∈ C12,
      (((sub 0).bank j).opened (mpGMWLinAnd κ 2 j) = some false →
        ((sub' 0).bank j).opened (mpGMWLinAnd κ 2 j) = some false) ∧
      (((sub 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) = true →
        ((sub' 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) = true))
    (hpBit : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      ∀ (r : Fin 2) (w : ℕ) (sl : AuthGMWPairSlot), sl.inBounds κ →
      (w = 1 ∧ sl = .share ∨ w = 2 ∧ ∃ t', fresh' ≤ t' ∧ t' < κ + 1 ∧
        (sl = .sacMask t' ∨ sl = .sacMulAY t' ∨ sl = .sacMulYA t' ∨
          ∃ r' < κ + 1, sl = .mask (.sacMask t') r')) →
      ((sub' e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) =
        ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl))
    (hpMeta : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      (sub' e.succ).hcomAnd.andSlots = (sub e.succ).hcomAnd.andSlots ∧
      (((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false →
        ((sub' e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false) ∧
      (((sub e.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true →
        ((sub' e.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true))
    (hpMul : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
      ∀ t', fresh' ≤ t' → t' < κ + 1 → ∀ m : AuthGMWMulId, m = .sacAY t' ∨ m = .sacYA t' →
      (sub' e.succ).mulSlots (mpGMWMulId κ 2 m) = (sub e.succ).mulSlots (mpGMWMulId κ 2 m)) :
    CollusionInv cap κ a b done fresh' st' sub' := by
  obtain ⟨hAb, hRdy, hCmd, hSt, hShC, hSh, hDone, hSacF, hSW2, hSS⟩ := hp0
  have hsh : ∀ i b0 b1 b2,
      (((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 0 .share) = some b0 ∧
       ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 1 .share) = some b1 ∧
       ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 .share) = some b2) →
      (((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ 0 .share) = some b0 ∧
       ((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ 1 .share) = some b1 ∧
       ((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ 2 .share) = some b2) :=
    fun i _ _ _ ⟨h0, h1, h2⟩ =>
      ⟨(hmh i 0 .share trivial (by omega)).trans h0,
        (hmh i 1 .share trivial (by omega)).trans h1,
        (hmh i 2 .share trivial fun _ => .inl rfl).trans h2⟩
  have heSt : ∀ e (he : e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3)))) x0 x1,
      (((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some x0 ∧
       ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some x1 ∧
       (sub e.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
         .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) ∧
       ((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false ∧
       ((sub e.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true) →
      (((sub' e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some x0 ∧
       ((sub' e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some x1 ∧
       (sub' e.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
         .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) ∧
       ((sub' e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false ∧
       ((sub' e.succ).hcomAnd.hcom.bank 1).openDelivered (mpGMWPairLinCross κ 2) = true) :=
    fun e he _ _ ⟨h0, h1, ha, ho, hd⟩ =>
      ⟨(hpBit e he 0 1 .share trivial (.inl ⟨rfl, rfl⟩)).trans h0,
        (hpBit e he 1 1 .share trivial (.inl ⟨rfl, rfl⟩)).trans h1,
        (hpMeta e he).1 ▸ ha, (hpMeta e he).2.1 ho, (hpMeta e he).2.2 hd⟩
  refine ⟨hwf', hAb.trans hinv.p0Ab, hRdy.trans hinv.p0Rdy2, hCmd.trans hinv.p0Cmd2,
    hSt.trans hinv.p0St2, hShC.trans hinv.p0ShC2, (congrFun hSh 0).trans hinv.p0Sh0,
    (congrFun hSh 1).trans hinv.p0Sh1, (congrFun hSh 2).trans hinv.p0Sh2,
    fun t' ht' => (hDone t' ht').trans (hinv.p0SacDone t' ht'),
    fun t' ht' htk => by
      have h := hSacF t' ht' htk
      simpa [h] using hinv.p0SacFresh t' (le_trans hfr ht') htk,
    hSW2, hSS, hpub, hsh 0 _ _ _ hinv.mhSh0, hsh 1 _ _ _ hinv.mhSh1, hsh 2 _ _ _ hinv.mhSh2,
    ⟨(hlin 1 one_mem_C12).1 hinv.mhLin1.1, (hlin 1 one_mem_C12).2 hinv.mhLin1.2⟩,
    ⟨(hlin 2 two_mem_C12).1 hinv.mhLin2.1, (hlin 2 two_mem_C12).2 hinv.mhLin2.2⟩,
    fun i t' ht' htk => by
      have hf := hinv.mhSacFresh i t' (le_trans hfr ht') htk
      exact ⟨(hmh i 2 (.sacMask t') htk fun _ => .inr ⟨t', ht', htk, .inl rfl⟩).trans hf.1,
        (hmh i 2 (.sacProd t') htk fun _ => .inr ⟨t', ht', htk, .inr (.inl rfl)⟩).trans hf.2.1,
        (hmh i 2 (.sacCoin t') htk fun _ => .inr ⟨t', ht', htk, .inr (.inr (.inl rfl))⟩).trans
          hf.2.2⟩,
    fun s hs t' ht' htk r hr =>
      (hmh s 2 (.mask 0 (.sacMask t') r) ⟨htk, hr⟩
        fun _ => .inr ⟨t', ht', htk, .inr (.inr (.inr ⟨r, hr, rfl⟩))⟩).trans
        (hinv.mhMaskFresh s hs t' (le_trans hfr ht') htk r hr),
    heSt authGMWE01 (by decide) _ _ hinv.e01State,
    heSt authGMWE02 (by decide) _ _ hinv.e02State,
    fun e he t' ht' htk => by
      have hf := hinv.pairSacFresh e he t' (le_trans hfr ht') htk
      exact ⟨fun r =>
        ⟨(hpBit e he r 2 (.sacMask t') htk (.inr ⟨rfl, t', ht', htk, .inl rfl⟩)).trans (hf.1 r).1,
          (hpBit e he r 2 (.sacMulAY t') htk
            (.inr ⟨rfl, t', ht', htk, .inr (.inl rfl)⟩)).trans (hf.1 r).2.1,
          (hpBit e he r 2 (.sacMulYA t') htk
            (.inr ⟨rfl, t', ht', htk, .inr (.inr (.inl rfl))⟩)).trans (hf.1 r).2.2⟩,
        fun r hr => (hpBit e he 1 2 (.mask (.sacMask t') r) ⟨htk, hr⟩
          (.inr ⟨rfl, t', ht', htk, .inr (.inr (.inr ⟨r, hr, rfl⟩))⟩)).trans (hf.2.1 r hr),
        (hpMul e he t' ht' htk (.sacAY t') (.inl rfl)).trans hf.2.2.1,
        (hpMul e he t' ht' htk (.sacYA t') (.inr rfl)).trans hf.2.2.2⟩⟩

/-- Lift a `SyncAllSubFrame s 0 hne (.sacMask t) 2` step into `CollusionInv t (t + 1)`. -/
theorem CollusionInv.of_syncAll {cap : ℕ → ℕ} {κ t : ℕ} {a b : Bool} (ht : t < κ + 1)
    (s : Fin 3) (hne : s ≠ 0) {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub)
    (hp' : st'.party = Function.update st.party 0 { st.party 0 with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = .sacMask t ∧ sk.wire = 2 ∧ sk.round < κ + 1
        then true else (st.party 0).syncVerified sk })
    (hpub' : ∀ sk, ¬(sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = .sacMask t ∧ sk.wire = 2 ∧
        sk.round < κ + 1) →
      st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
      st'.pub.syncResponse sk = st.pub.syncResponse sk)
    (hfr : SyncAllSubFrame s 0 hne (.sacMask t) 2 sub sub') :
    CollusionInv cap κ a b t (t + 1) st' sub' := by
  have hp0 : st'.party 0 = { st.party 0 with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = .sacMask t ∧ sk.wire = 2 ∧ sk.round < κ + 1
        then true else (st.party 0).syncVerified sk } := by
    rw [hp', Function.update_self]
  have hr1 : pairRoleOf s 0 = 1 := by fin_cases s <;> simp at hne ⊢
  refine hinv.of_frame le_rfl hfr.wf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp [hp0], by simp [hp0], by simp [hp0], by simp [hp0], by simp [hp0],
      by simp [hp0], fun _ _ => by simp [hp0], fun _ _ _ => by simp [hp0],
      fun s' hs' r hr => by simpa [hp0] using hinv.p0SyncWire2 s' hs' r hr,
      fun s' hs' t' ht' htk r hr => by
        simpa [hp0, show t' ≠ t by omega] using hinv.p0SyncSacFresh s' hs' t' ht' htk r hr⟩
  · intro s' hs' t' ht' htk r hr
    have h := hpub' ⟨s', 0, .sacMask t', 2, r⟩ (by simp [show t' ≠ t by omega])
    exact ⟨h.1.trans (hinv.pubSyncFresh s' hs' t' ht' htk r hr).1,
      h.2.trans (hinv.pubSyncFresh s' hs' t' ht' htk r hr).2⟩
  · intro i w sl hsl hw
    by_cases hi : i = s
    · subst hi
      refine hfr.mhBitsOther _ fun r hr => mpGMWMultiSlot_ne_of hsl ⟨ht, hr⟩ ?_
      by_cases hw2 : w = 2
      · rcases hw hw2 with rfl | ⟨t', ht', _, h⟩
        · exact .inr (by simp)
        · rcases h with rfl | rfl | rfl | ⟨r', _, rfl⟩ <;>
            exact .inr (by simp [show t' ≠ t by omega])
      · exact .inl hw2
    · rw [hfr.otherMHBank i hi]
  · intro j _
    by_cases hj : j = s
    · subst hj
      exact ⟨fun ho => hfr.mhOpenedPres _ _ (fun r _ ch =>
          mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r 0 (.sacMask t) ch)) ho,
        hfr.mhOpenDelMono _⟩
    · rw [hfr.otherMHBank j hj]
      exact ⟨id, id⟩
  · intro e _ role w sl hsl hw
    by_cases he : e = findPair s 0 hne
    · subst he
      by_cases hrole : role = pairRoleOf s 0
      · subst hrole
        refine hfr.pairBitsOther _ fun r hr => mpGMWPairSlot_ne_of hsl ⟨ht, hr⟩ ?_
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, t', ht', _, rfl | rfl | rfl | ⟨r', _, rfl⟩⟩
        · exact .inl (by decide)
        · exact .inr (by simp)
        · exact .inr (by simp)
        · exact .inr (by simp)
        · exact .inr (by simp [show t' ≠ t by omega])
      · rw [hfr.otherPairBank role hrole]
    · rw [hfr.otherSess e.succ (Fin.succ_ne_zero e) ((Fin.succ_injective _).ne he)]
  · intro e _
    by_cases he : e = findPair s 0 hne
    · subst he
      exact ⟨hfr.pairAndEq,
        fun ho => hr1 ▸ hfr.pairOpenedPres _ _
          (fun r _ ch => mpGMWPairLinCross_ne_pairCheck κ 2 r (.sacMask t) ch) (hr1 ▸ ho),
        fun hd => hr1 ▸ hfr.pairOpenDelMono _ (hr1 ▸ hd)⟩
    · rw [hfr.otherSess e.succ (Fin.succ_ne_zero e) ((Fin.succ_injective _).ne he)]
      exact ⟨rfl, id, id⟩
  · intro e _ _ _ _ _ _
    by_cases he : e = findPair s 0 hne
    · subst he
      exact congrFun hfr.pairMulEq _
    · rw [hfr.otherSess e.succ (Fin.succ_ne_zero e) ((Fin.succ_injective _).ne he)]

/-- Lift a single `runs_authGMWRunMul` step at round `t` (`sacAY t` or `sacYA t`) into
`CollusionInv t (t + 1)`. -/
theorem CollusionInv.of_pairMul {cap : ℕ → ℕ} {κ t : ℕ} {a b : Bool} (ht : t < κ + 1)
    (e : Fin (pairCount 3)) (m : AuthGMWMulId) (sp : MulSpec) (u v : Bool)
    (hm : (m = .sacAY t ∧ sp = mpGMWSpecSacAY κ 2 1 t) ∨
      (m = .sacYA t ∧ sp = mpGMWSpecSacYA κ 2 1 t))
    {st : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub) (hwf' : AuthGMWSubWF cap κ C12 sub')
    (hoth : ∀ j : Fin (pairCount 3 + 1), j ≠ e.succ → sub' j = sub j)
    (heq : sub' e.succ =
      (((sub e.succ).setMul (mpGMWMulId κ 2 m)
        { (sub e.succ).mulSlots (mpGMWMulId κ 2 m) with
          shares := some (u, v), outCommitted := fun _ => true, delivered := fun _ => true }
      ).setBankBit 0 sp.idU u).setBankBit 1 sp.idV v) :
    CollusionInv cap κ a b t (t + 1) st sub' := by
  have hsub0 : sub' 0 = sub 0 := hoth 0 (Fin.succ_ne_zero e).symm
  refine hinv.of_frame le_rfl hwf'
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => by simp,
      hinv.p0SyncWire2, hinv.p0SyncSacFresh⟩ hinv.pubSyncFresh
    (fun _ _ _ _ _ => by rw [hsub0])
    (fun _ _ => by
      rw [hsub0]
      exact ⟨id, id⟩) ?_ ?_ ?_
  · intro e' _ r w sl hsl hw
    by_cases h : e' = e
    · subst h
      rw [heq]
      have hne : mpGMWPairSlot κ w sl ≠ mpGMWPairSlot κ 2 (.sacMulAY t) ∧
          mpGMWPairSlot κ w sl ≠ mpGMWPairSlot κ 2 (.sacMulYA t) := by
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, t', ht', _, h⟩
        · simp [hsl, ht]
        · rcases h with rfl | rfl | rfl | ⟨r', _, rfl⟩ <;> simp [hsl, ht, show t' ≠ t by omega]
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · fin_cases r <;> simp [HComMulState.setBankBit, HComMulState.setMul, mpGMWSpecSacAY, hne.1]
      · fin_cases r <;> simp [HComMulState.setBankBit, HComMulState.setMul, mpGMWSpecSacYA, hne.2]
    · rw [hoth e'.succ ((Fin.succ_injective _).ne h)]
  · intro e' _
    by_cases h : e' = e
    · subst h
      rw [heq]
      simp [HComMulState.setBankBit, HComMulState.setMul]
    · rw [hoth e'.succ ((Fin.succ_injective _).ne h)]
      exact ⟨rfl, id, id⟩
  · intro e' _ t' ht' htk m' hm'
    by_cases h : e' = e
    · subst h
      rw [heq]
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hm' with rfl | rfl <;>
        simp [HComMulState.setBankBit, HComMulState.setMul, ht, htk, show t' ≠ t by omega]
    · rw [hoth e'.succ ((Fin.succ_injective _).ne h)]

/-- Lift any `sub 0`-only update (leaving `e01`/`e02`, wire `0..2` shares, `mpGMWLinAnd`, and
rounds `> t` untouched) plus a party-`0` round-`t` update into `CollusionInv t (t + 1)`. -/
theorem CollusionInv.of_mhRoundT {cap : ℕ → ℕ} {κ t : ℕ} {a b : Bool}
    {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub) (hwf' : AuthGMWSubWF cap κ C12 sub')
    (hpair : ∀ e : Fin (pairCount 3), sub' e.succ = sub e.succ)
    (hp0 : (st'.party 0).aborted = (st.party 0).aborted ∧
      (st'.party 0).ready = (st.party 0).ready ∧ (st'.party 0).wireCmd = (st.party 0).wireCmd ∧
      (st'.party 0).started = (st.party 0).started ∧
      (st'.party 0).shareCommitted = (st.party 0).shareCommitted ∧
      (st'.party 0).share = (st.party 0).share ∧
      (st'.party 0).syncVerified = (st.party 0).syncVerified ∧
      (∀ t' ≠ t, (st'.party 0).sacStarted (2, t') = (st.party 0).sacStarted (2, t') ∧
        (st'.party 0).sacProdCommitted (2, t') = (st.party 0).sacProdCommitted (2, t') ∧
        (st'.party 0).sacCoinCommitted (2, t') = (st.party 0).sacCoinCommitted (2, t') ∧
        (st'.party 0).sacCoinOpened (2, t') = (st.party 0).sacCoinOpened (2, t') ∧
        (st'.party 0).sacDOpened (2, t') = (st.party 0).sacDOpened (2, t') ∧
        (st'.party 0).sacVOpened (2, t') = (st.party 0).sacVOpened (2, t') ∧
        (st'.party 0).sacVerified (2, t') = (st.party 0).sacVerified (2, t')))
    (hpub : st'.pub = st.pub)
    (hbits : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
      (w ≠ 2 ∨ (sl ≠ .sacMask t ∧ sl ≠ .sacProd t ∧ sl ≠ .sacCoin t)) →
      ((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl))
    (hlin : ∀ j ∈ ({(1 : Fin 3), 2} : Finset (Fin 3)),
      ((sub' 0).bank j).opened (mpGMWLinAnd κ 2 j) = ((sub 0).bank j).opened (mpGMWLinAnd κ 2 j) ∧
      (((sub 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) = true →
        ((sub' 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) = true)) :
    CollusionInv cap κ a b t (t + 1) st' sub' :=
  hinv.of_frame le_rfl hwf'
    ⟨hp0.1, congrFun hp0.2.1 2, congrFun hp0.2.2.1 2, congrFun hp0.2.2.2.1 2,
      congrFun hp0.2.2.2.2.1 2, hp0.2.2.2.2.2.1,
      fun t' ht' => (hp0.2.2.2.2.2.2.2 t' (by omega)).2.2.2.2.2.2,
      fun t' ht' _ => hp0.2.2.2.2.2.2.2 t' (by omega),
      hp0.2.2.2.2.2.2.1 ▸ hinv.p0SyncWire2, hp0.2.2.2.2.2.2.1 ▸ hinv.p0SyncSacFresh⟩
    (hpub ▸ hinv.pubSyncFresh)
    (fun i w sl hsl hw => hbits i w sl hsl (by
      by_cases hw2 : w = 2
      · rcases hw hw2 with rfl | ⟨t', ht', _, h⟩
        · exact .inr (by simp)
        · rcases h with rfl | rfl | rfl | ⟨r', _, rfl⟩ <;>
            exact .inr (by simp [show t' ≠ t by omega])
      · exact .inl hw2))
    (fun j hj => ⟨(hlin j hj).1.trans, (hlin j hj).2⟩)
    (fun e _ _ _ _ _ _ => by rw [hpair e])
    (fun e _ => by
      rw [hpair e]
      exact ⟨rfl, id, id⟩)
    (fun e _ _ _ _ _ _ => by rw [hpair e])

/-- State after `envCollusionSacPrep1 κ t` with honest party `0`'s sampled mask `a0`. -/
structure SacPrep1Inv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  /-- Field `base`. -/
  base : CollusionInv cap κ a b t (t + 1) st sub
  /-- Field `p0Sac`. -/
  p0Sac : (st.party 0).sacStarted (2, t) = true ∧ (st.party 0).sacMask (2, t) = a0 ∧
    (st.party 0).sacProdCommitted (2, t) = false ∧ (st.party 0).sacCoinCommitted (2, t) = false ∧
    (st.party 0).sacCoinOpened (2, t) = false ∧ (st.party 0).sacDOpened (2, t) = false ∧
    (st.party 0).sacVOpened (2, t) = false ∧ (st.party 0).sacVerified (2, t) = false
  /-- Field `p0SyncSac`. -/
  p0SyncSac : ∀ s : Fin 3, s ≠ 0 → ∀ r < κ + 1,
    (st.party 0).syncVerified ⟨s, 0, .sacMask t, 2, r⟩ = true
  /-- Field `mhMask`. -/
  mhMask : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some a0 ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false
  /-- Field `mhFreshT`. -/
  mhFreshT : ∀ i : Fin 3,
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  /-- Field `pairT`. -/
  pairT : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))),
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some a0 ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.sacMask t)) = some false ∧
    (∀ r : Fin 2,
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none) ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) } ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) }

/-- State after `envCollusionSacPrep2 κ t cCor`. -/
structure SacPrep2Inv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 cCor : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  /-- Field `base`. -/
  base : CollusionInv cap κ a b t (t + 1) st sub
  /-- Field `p0Sac`. -/
  p0Sac : (st.party 0).sacStarted (2, t) = true ∧ (st.party 0).sacMask (2, t) = a0 ∧
    (st.party 0).sacProdCommitted (2, t) = true ∧ (st.party 0).sacProd (2, t) = (a0 && b) ∧
    (st.party 0).sacCoinCommitted (2, t) = false ∧ (st.party 0).sacCoinOpened (2, t) = false ∧
    (st.party 0).sacDOpened (2, t) = false ∧ (st.party 0).sacVOpened (2, t) = false ∧
    (st.party 0).sacVerified (2, t) = false
  /-- Field `p0SyncSac`. -/
  p0SyncSac : ∀ s : Fin 3, s ≠ 0 → ∀ r < κ + 1,
    (st.party 0).syncVerified ⟨s, 0, .sacMask t, 2, r⟩ = true
  /-- Field `mhBitsT`. -/
  mhBitsT :
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some a0 ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some (a0 && b) ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some cCor ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some false ∧
    (∀ i : Fin 3, ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none)
  /-- Field `mhDeliv`. -/
  mhDeliv : ∀ s ∈ ({(1 : Fin 3), 2} : Finset (Fin 3)),
    ((sub 0).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 .share, 0) = true ∧
    ((sub 0).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacMask t), 0) = true ∧
    ((sub 0).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacProd t), 0) = true


end Cslib.Crypto.Protocols.UC

end
