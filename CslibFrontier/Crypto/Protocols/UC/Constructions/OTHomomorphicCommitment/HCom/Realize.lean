/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.CorruptCommitter
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.HonestCommitter
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Unconditional UC Realization of `fHCom 0 cap` from Fixed-Length String OT

This module assembles the static-corruption simulation theorems for `hComProtocol0 cap`
(`eval_exec_bothCorrupt`, `eval_exec_honestCommitter`, `closeTo_exec_corruptCommitter`) into the
unconditional statistical UC realization of `fHCom 0 cap` in the dynamic-SID
`fotFixedLen (hComOTLen cap)` hybrid model, together with honest-run completeness
(`eval_exec_hCom0HonestEnv`) and checked boundary witnesses.

## Security guarantees and model scope

* **Exact `0`-error simulation** whenever committer `0` is honest or verifier `1` is corrupted
  (`0 ∉ C ∨ 1 ∈ C`, covering `C = ∅`, `C = {1}`, and `C = {0, 1}`):
  `eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`.
* **Statistical `(κ + 1) · 2⁻ᵏ` simulation** for an adaptive corrupted committer (`C = {0}`),
  yielding concrete realization `realizesWithin_hCom0_of_fotFixedLen` with black-box simulator
  overhead `compSimPoly (4 * X + 3)` and error `((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ`, and
  unconditional asymptotic realization `realizes_hCom0_of_fotFixedLen` for every capacity schedule
  `cap : ℕ → ℕ` (no polynomial bound on `cap` is required at the `fotFixedLen`-hybrid layer).
* **Call-bounded statistical UC model and authenticated-channel wire guards:** `RealizesWithin`
  and `Realizes` quantify over call-bounded adversaries and environments (`PolyBounded`) in this
  library's static-corruption, pull-based UC execution model (`Execution.lean`,
  `DummyAdversary.lean`), using the straight-line simulator `hComSim0 cap` (budget `4 * X + 3`);
  no PPT ITM claim is made. On the outer network port (`HComNetQ`), delivery between honest parties
  enforces authenticated-channel wire guards (the adversary schedules delivery and sees all wire
  payloads, but cannot forge or tamper with outer protocol messages originating from an honest
  party); this is part of the UC hybrid model (`hComHybrid0`).
* **Completeness:** `eval_exec_hCom0HonestEnv` proves that an honest execution commits two distinct
  slots `(id₀, b₀)` and `(id₁, b₁)` and opens their XOR `[id₀, id₁]` to `b₀ ^^ b₁` with probability
  `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom0HonestEnv`: honest-execution completeness environment committing
  two slots and opening their XOR linear combination.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`: exact `0`-error
  equality for `0 ∉ C ∨ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.advantage_hCom0_dummy_le`: concrete dummy-adversary advantage bound
  `≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` for every `C`, `Z`, `κ`, `z`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_hCom0_of_fotFixedLen`: concrete UC realization within
  `(compSimPoly (4 * X + 3), fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)`.
* `Cslib.Crypto.Protocols.UC.realizes_hCom0_of_fotFixedLen`: unconditional asymptotic UC
  realization `Realizes (hComProtocol0 cap) (fHCom 0 cap)` for every `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hCom0HonestEnv`: honest-run completeness (`= PMF.pure true`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC realization and dummy adversary
  in this library's call-bounded static-corruption port model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  commitment security; the `4κ`-session string-OT linear-MAC protocol and greedy-pairing setup
  check formalized here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.Crypto.Protocols.UC.HCom
open scoped NNReal ENNReal

/-! ### Exact and statistical dummy-adversary bounds and UC realization -/

/-- Exact `0`-error simulation against `dummyAdversary` whenever `C ≠ {0}` (that is, `0 ∉ C` or
`1 ∈ C`, covering `C = ∅`, `C = {1}`, and `C = Finset.univ`). -/
theorem eval_exec_hCom0_dummy_eq_of_not_corruptCommitter (cap : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact eval_exec_bothCorrupt cap h0 (hC.resolve_left (not_not.mpr h0)) Z κ z
  · exact eval_exec_honestCommitter cap h0 Z κ z

/-- Concrete dummy-adversary distinguishing advantage bound
`≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` across all static corruption sets `C : Finset (Fin 2)`
and arbitrary environments `Z`. -/
theorem advantage_hCom0_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComSim0 cap) C Z κ z ≤
      ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  by_cases hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C
  · rw [advantage, eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hC Z κ z,
      Game.advantage_self]
    exact zero_le
  · push Not at hC
    unfold advantage
    refine ENNReal.coe_le_coe.mp ?_
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
      Game.closeTo_iff_coe_advantage_le.mp (closeTo_exec_corruptCommitter cap hC.1 hC.2 Z κ z)

/-- Concrete unconditional UC realization of `fHCom 0 cap` by `hComProtocol0 cap` in the
dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid model with authenticated-channel wire guards on
the outer network port, with straight-line black-box simulator call overhead
`compSimPoly (4 * X + 3)` and statistical error `(κ + 1) · 2⁻ᵏ`. -/
theorem realizesWithin_hCom0_of_fotFixedLen (cap : ℕ → ℕ) :
    RealizesWithin (hComProtocol0 cap) (fHCom 0 cap)
      (compSimPoly (4 * Polynomial.X + 3))
      (fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComSim0 cap, hComSim0_polyBounded cap, fun C Z _ _ κ z =>
      advantage_hCom0_dummy_le cap C Z κ z⟩

/-- Unconditional asymptotic UC realization of `fHCom 0 cap` by `hComProtocol0 cap` in the
dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid model with authenticated-channel wire guards on
the outer network port, for every slot capacity schedule `cap : ℕ → ℕ` (no polynomial bound on
`cap` needed). -/
theorem realizes_hCom0_of_fotFixedLen (cap : ℕ → ℕ) :
    Realizes (hComProtocol0 cap) (fHCom 0 cap) :=
  EmulatesWithin.emulates (realizesWithin_hCom0_of_fotFixedLen cap) fun _ _ => by
    simpa only [inv_pow] using
      (by fun_prop : PolynomiallyBounded (fun κ : ℕ => κ + 1)).negligible_mul_inv_two_pow

/-! ### Honest-run completeness witness -/

/-- Deliver dynamic `fotFixedLen` sessions `0, …, k - 1` through the dummy-adversary network port.
-/
@[expose] def hCom0DeliverSubLoop : ℕ → ProbOracleComp HComExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    hCom0DeliverSubLoop k
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR)
      (.inr (.sub k (.inr .deliver)))
    return ()

/-- Honest-execution completeness environment for `hComProtocol0 cap`: committer `0` commits two
slots `(id₀, b₀)` and `(id₁, b₁)`, the adversary schedules honest OT setup, setup check, commit
deliveries, and a linear opening of `[id₀, id₁]`, and verifier `1` checks that both commitments
and the opened XOR `b₀ ^^ b₁` are delivered. -/
@[expose] def hCom0HonestEnv (id₀ id₁ : ℕ) (b₀ b₁ : Bool) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) :=
  fun κ _ => do
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.commit id₀ b₀)
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.commit id₁ b₁)
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .startCommitterSetup))
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .startVerifierSetup))
    hCom0DeliverSubLoop (4 * κ)
    let rChal ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .sendSetupChallenge))
    let es := match rChal with
      | .inr (.inl (.challenge (some es))) => es
      | _ => []
    let rResp ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendSetupResponse es)))
    let resp := match rResp with
      | .inr (.inl (.setupResp (some resp))) => resp
      | _ => { ys := [], tags := [] }
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.verifySetup resp)))
    let rD0 ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendCommit id₀)))
    let d0 := match rD0 with
      | .inr (.inl (.commitBit (some d))) => d
      | _ => false
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvCommit id₀ d0)))
    let rD1 ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendCommit id₁)))
    let d1 := match rD1 with
      | .inr (.inl (.commitBit (some d))) => d
      | _ => false
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvCommit id₁ d1)))
    let out0 ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryCommit id₀)
    let out1 ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryCommit id₁)
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.openLin [id₀, id₁])
    let rOpen ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendOpen [id₀, id₁])))
    let (y, tag) := match rOpen with
      | .inr (.inl (.openMsg (some p))) => p
      | _ => (false, [])
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvOpen [id₀, id₁] y tag)))
    let outOpen ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryOpen [id₀, id₁])
    return decide (out0 = some (.committed id₀) ∧ out1 = some (.committed id₁) ∧
      outOpen = some (.openedLin [id₀, id₁] (b₀ ^^ b₁)))

private def honestSimSub (c κ k : ℕ) (sid : ℕ) : FixedLenOTState :=
  let dummy := List.replicate (c + κ) false
  if sid < 4 * κ then
    { msgLen := c + κ
      ot :=
        { senderMsgs := some ⟨dummy, dummy⟩
          receiverChoice := some false
          delivered := decide (sid < k) } }
  else { msgLen := c + κ }

private abbrev honestSimDel (c κ k : ℕ) : HComSimState c κ :=
  { sub := honestSimSub c κ k, committerSetup := true, verifierSetup := true }

private theorem runWith_ideal_deliverSubLoop (cap : ℕ → ℕ) (κ : ℕ) (sF : HComState) :
    ∀ k ≤ 4 * κ,
      ProbOracleComp.runWith (idealStep cap κ ∅) (hCom0DeliverSubLoop k)
        (honestSimDel (cap κ) κ 0, sF) =
      PMF.pure ((), (honestSimDel (cap κ) κ k, sF))
  | 0, _ => by simp only [hCom0DeliverSubLoop, runWith_norm]
  | k + 1, hk => by
    have hlt : k < 4 * κ := by omega
    simp only [hCom0DeliverSubLoop, queryAdv, runWith_norm,
      runWith_ideal_deliverSubLoop cap κ sF k (by omega), pmf_norm, idealStep_inr, hComSim0,
      Finset.notMem_empty, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      honestSimDel, routedPure_inr, fotFixedLenBackdoor, honestSimSub, hlt, Option.isSome_some,
      Bool.not_false, Bool.and_self]
    congr 4
    funext sid
    rcases eq_or_ne sid k with rfl | hsk
    · simp [honestSimSub, hlt]
    · simp [Function.update_of_ne hsk, honestSimSub, show (sid < k) ↔ (sid < k + 1) by omega]

private theorem pollFixedLenSubState_honestSimSub (c κ : ℕ) :
    pollFixedLenSubState (honestSimSub c κ (4 * κ)) (4 * κ) =
      .ready (List.ofFn fun _ : Fin (4 * κ) => List.replicate (c + κ) false) :=
  pollFixedLenSubState_eq_ready (qs := fun _ => List.replicate (c + κ) false) fun _ hi => by
    simp [OTState.receiverOutput, honestSimSub, hi, OTMessages.select]

/-- Honest-run completeness of `hComProtocol0 cap`: when committer `0` commits two distinct slots
`id₀ ≠ id₁` within capacity `cap κ`, both commitments are delivered and opening `[id₀, id₁]`
delivers `b₀ ^^ b₁` to verifier `1` with probability `1`. -/
theorem eval_exec_hCom0HonestEnv (cap : ℕ → ℕ) {id₀ id₁ : ℕ} (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool)
    (h0 : id₀ < cap κ) (h1 : id₁ < cap κ) (hne : id₀ ≠ id₁) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅ (hCom0HonestEnv id₀ id₁ b₀ b₁) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (Or.inl (Finset.notMem_empty _))]
  dsimp only [exec, hCom0HonestEnv]
  rw [Machine.eval_run_eq_bind_closeEval]
  refine ((congrArg (PMF.bind · _) (eval_init_hComIdeal cap κ ∅)).trans <|
    (PMF.pure_bind (({} : HComSimState (cap κ) κ), ({ cap := cap κ } : HComState)) _).trans
      (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom ..))).trans ?_
  change (ProbOracleComp.runWith (idealStep cap κ ∅) _ _).map Prod.fst = _
  simp only [queryParty, queryAdv, runWith_norm, pmf_norm,
    idealStep_inl_of_notMem cap κ (Finset.notMem_empty _), idealStep_outer, simOuter,
    HComState.stepInput, HComState.stepSender, h0, h1, Function.update_of_ne hne.symm,
    Option.isNone_none, Finset.notMem_empty, decide_true, decide_false, Bool.and_self,
    Bool.and_true, Bool.false_or, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte]
  let dummy := List.replicate (cap κ + κ) false
  let sub1 : ℕ → FixedLenOTState := fun sid =>
    if sid < 4 * κ then { msgLen := cap κ + κ, ot := { senderMsgs := some ⟨dummy, dummy⟩ } }
    else { msgLen := cap κ + κ }
  have hsub0 : (fun sid => if (decide (sid < 4 * κ) && (sub1 sid).ot.receiverChoice.isNone) = true
      then { sub1 sid with ot := { (sub1 sid).ot with receiverChoice := some false } }
      else sub1 sid) = honestSimSub (cap κ) κ 0 := funext fun sid => by
    by_cases hlt : sid < 4 * κ <;> simp [sub1, dummy, honestSimSub, hlt]
  dsimp only [sub1, dummy] at hsub0
  rw [hsub0, runWith_ideal_deliverSubLoop cap κ _ (4 * κ) le_rfl]
  simp only [pmf_norm, idealStep_outer, simOuter, Finset.notMem_empty, decide_false, Bool.false_or,
    Bool.not_true, Bool.false_eq_true, pollFixedLenSubState_honestSimSub, ↓reduceIte, runWith_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun es hes => ?_
  have hesLen : es.length = κ := by
    rw [ProbComp.eval_replicate_of_uniform κ _ List.ofFn (BitString.eval_uniformBits _),
      PMF.mem_support_map_iff] at hes
    obtain ⟨_, _, rfl⟩ := hes
    exact List.length_ofFn
  simp [hesLen, h0, h1, Function.update_of_ne hne, Function.update_of_ne hne.symm, runWith_norm,
    runWith_qIdeal_backdoor, HComState.stepBackdoor, HComState.stepReceiver,
    HComState.allCommitted, xorBits, show (1 : Fin 2) ≠ 0 by decide, pmf_norm, PMF.bind_const]

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Concrete honest completeness at capacity `4`, security parameter `2`, slots `0` and `2`, and
bits `true, false` (opening XOR `true`). -/
private example :
    (exec (hComProtocol0 fun _ => 4) (dummyAdversary 2 _ _) ∅
      (hCom0HonestEnv 0 2 true false) 2 []).eval = PMF.pure true :=
  eval_exec_hCom0HonestEnv (fun _ => 4) true false 2 [] (by omega) (by omega) (by omega)

/-- Non-vacuity of the concrete statistical error bound: strictly below `1` at `κ = 2` and below
`1 / 64` at `κ = 10`. -/
private example :
    (((2 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 2 < 1) ∧
    (((10 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 10 < (64 : ℝ≥0)⁻¹) := by
  norm_num

/-- Cheating-committer setup-check and opening-check rejection witnesses at `c = 1, κ = 1`. -/
private example :
    -- Setup check rejects when `y_0 = true` disagrees with `Q_0 = [false, false]` at `Δ_0 = true`.
    (checkSetupResp 1 1 [true, false, false, false]
      [[false, false], [false, false], [false, false], [false, false]]
      [[false]] { ys := [true], tags := [[false, false, false, false]] } = false) ∧
    -- Opening check rejects when `y = true` disagrees with `d_0 = false`, `Q_0 = [false]`.
    (checkOpenMsg 1 [true, false, false, false]
      [[false], [false], [false], [false]]
      (Function.update (fun _ => none) 0 (some false)) [0] true
      [false, false, false, false] = false) := by
  decide

/-- Duplicate-commit and abort boundary on `fHCom 0`: a second commit to slot `0` is ignored, and
after `abort` a query on an undelivered slot returns `some .aborted`. -/
private example :
    let s1 := (HComState.stepInput 0 0 (.commit 0 true) { cap := 2 }).2
    let s2 := (HComState.stepInput 0 0 (.commit 0 false) s1).2
    let s3 := (HComState.stepBackdoor .abort s2).2
    s2.bits 0 = some true ∧
      (HComState.stepInput 0 1 (.queryCommit 0) s3).1 = some .aborted := by
  simp [HComState.stepInput, HComState.stepSender, HComState.stepReceiver, HComState.stepBackdoor]

end Cslib.Crypto.Protocols.UC
