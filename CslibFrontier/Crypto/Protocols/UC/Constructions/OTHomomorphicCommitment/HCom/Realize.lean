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
import CslibFrontier.Crypto.Protocols.UC.Norm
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
  · have h1 : (1 : Fin 2) ∈ C := hC.resolve_left (not_not.mpr h0)
    exact eval_exec_bothCorrupt cap h0 h1 Z κ z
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
  · unfold advantage
    rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hC Z κ z, Game.advantage_self]
    exact zero_le
  · push Not at hC
    have hclose := closeTo_exec_corruptCommitter cap hC.1 hC.2 Z κ z
    have hcoe : ((((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) =
        ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    rw [← hcoe] at hclose
    exact ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)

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
    Realizes (hComProtocol0 cap) (fHCom 0 cap) := by
  refine EmulatesWithin.emulates (realizesWithin_hCom0_of_fotFixedLen cap) fun _ _ => ?_
  have hpb : PolynomiallyBounded (fun κ : ℕ => κ + 1) := by fun_prop
  simpa only [inv_pow] using hpb.negligible_mul_inv_two_pow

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

private theorem closeEval_ideal_bind {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (q : HComExecQ) (cont : HComExecSpec q → ProbOracleComp HComExecSpec α)
    (s : HComSimState (cap κ) κ × HComState) :
    Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query q >>= cont) s) =
    (idealStep cap κ ∅ q s).bind fun y =>
      Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (cont y.1) y.2) := by
  dsimp only [idealStep]
  uc_norm

private theorem closeEval_ideal_bind_pure {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (q : HComExecQ) {cont : HComExecSpec q → ProbOracleComp HComExecSpec α}
    (s s' : HComSimState (cap κ) κ × HComState) (r : HComExecSpec q)
    (hq : idealStep cap κ ∅ q s = PMF.pure (r, s')) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query q >>= cont) s)).map Prod.fst =
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (cont r) s')).map Prod.fst := by
  rw [closeEval_ideal_bind, hq, PMF.pure_bind]

private theorem closeEval_ideal_seq_pure {cap : ℕ → ℕ} {κ : ℕ} {α β : Type}
    {p : ProbOracleComp HComExecSpec α} {cont : α → ProbOracleComp HComExecSpec β}
    {s s' : HComSimState (cap κ) κ × HComState} {a : α}
    (hp : Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom p s) =
      PMF.pure (a, s')) :
    Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom (p >>= cont) s) =
    Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom (cont a) s') := by
  uc_norm [hp]

private theorem closeEval_ideal_bind_outer_map_eq_pure {cap : ℕ → ℕ} {κ : ℕ} {α β : Type}
    (nq : HComNetQ) {cont : RoutedNetR HComOutput HComCompNetR → ProbOracleComp HComExecSpec α}
    (sS : HComSimState (cap κ) κ) (sF : HComState) {μ : PMF β}
    {fR : β → HComNetR} {fS : β → HComSimState (cap κ) κ} {fF : β → HComState} {a : α}
    (hq : ProbOracleComp.runWith (hComIdealOracle cap ∅) (simOuter ∅ nq sS) sF =
      μ.map fun b => ((fR b, fS b), fF b))
    (hcont : ∀ b ∈ μ.support,
      (Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (cont (.inr (.inl (fR b)))) (fS b, fF b))).map Prod.fst = PMF.pure a) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query (.inr (.inr (.outer nq))) >>= cont) (sS, sF))).map Prod.fst =
      PMF.pure a := by
  refine (congrArg (PMF.map Prod.fst) (closeEval_ideal_bind (.inr (.inr (.outer nq))) cont
    (sS, sF))).trans ?_
  rw [idealStep_outer, hq]
  simp only [pmf_norm]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support hcont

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

private abbrev hComSimCommit {c κ : ℕ} (sS : HComSimState c κ) (id : ℕ) (d : Bool) :
    HComSimState c κ :=
  { sS with sentD := Function.update sS.sentD id (some d),
            recvD := Function.update sS.recvD id (some d) }

private theorem closeEval_ideal_deliverSubLoop (cap : ℕ → ℕ) (κ : ℕ) (sF : HComState) :
    ∀ k ≤ 4 * κ,
      Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (hCom0DeliverSubLoop k) (honestSimDel (cap κ) κ 0, sF)) =
        PMF.pure ((), (honestSimDel (cap κ) κ k, sF))
  | 0, _ => by
    dsimp only [hCom0DeliverSubLoop]
    uc_norm
  | k + 1, hk => by
    have hlt : k < 4 * κ := by omega
    have hsubEq : Function.update (honestSimSub (cap κ) κ k) k
        (routedPure (∅ : Finset (Fin 2)) fotFixedLenInput fotFixedLenBackdoor (.inr .deliver)
          (honestSimSub (cap κ) κ k k)).2 =
        honestSimSub (cap κ) κ (k + 1) := by
      funext sid
      rcases eq_or_ne sid k with rfl | hsk
      · simp [honestSimSub, hlt, routedPure_inr, fotFixedLenBackdoor]
      · simp only [Function.update_of_ne hsk, honestSimSub]
        split_ifs with hlt'
        · congr 2
          grind
        · rfl
    have hq : idealStep cap κ ∅ (.inr (.inr (.sub k (.inr .deliver))))
          (honestSimDel (cap κ) κ k, sF) =
        PMF.pure (.inr (.inr (.inr .ack)), (honestSimDel (cap κ) κ (k + 1), sF)) := by
      rw [idealStep_inr]
      simp only [hComSim0, Finset.notMem_empty, decide_false, honestSimDel, hsubEq]
      simp [routedPure_inr, fotFixedLenBackdoor, honestSimSub, hlt]
    change Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (hCom0DeliverSubLoop k >>= fun _ =>
          queryAdv (.inr (.sub k (.inr .deliver))) >>= fun _ => pure ())
        (honestSimDel (cap κ) κ 0, sF)) = _
    rw [closeEval_ideal_seq_pure (closeEval_ideal_deliverSubLoop cap κ sF k (by omega))]
    dsimp only [queryAdv]
    rw [closeEval_ideal_bind, hq, PMF.pure_bind]
    uc_norm

private theorem pollFixedLenSubState_honestSimSub (c κ : ℕ) :
    pollFixedLenSubState (honestSimSub c κ (4 * κ)) (4 * κ) =
      .ready (List.ofFn fun _ : Fin (4 * κ) => List.replicate (c + κ) false) := by
  refine (pollFixedLenSubState_eq_ready (qs := fun _ => List.replicate (c + κ) false)
    fun i hi => ?_).trans ?_
  · simp [OTState.receiverOutput, honestSimSub, hi, OTMessages.select]
  · rfl

private def honestSimAfterCommitterSetup (c κ : ℕ) : HComSimState c κ :=
  { committerSetup := true
    sub := fun sid => if sid < 4 * κ then
      { msgLen := c + κ
        ot := { senderMsgs := some ⟨List.replicate (c + κ) false,
          List.replicate (c + κ) false⟩ } }
      else { msgLen := c + κ } }

private def honestSimAfterSetup (c κ : ℕ) (es : List (List Bool)) (resp : SetupResp) :
    HComSimState c κ :=
  { sub := honestSimSub c κ (4 * κ)
    committerSetup := true
    verifierSetup := true
    chalEs := some es
    setupResp := some (es, resp)
    setupPassed := true }

private theorem honestSimSub_zero_eq (c κ : ℕ) :
    (fun sid =>
      if (decide (sid < 4 * κ) &&
        ((honestSimAfterCommitterSetup c κ).sub sid).ot.receiverChoice.isNone) = true
      then
        { (honestSimAfterCommitterSetup c κ).sub sid with
          ot := { ((honestSimAfterCommitterSetup c κ).sub sid).ot with
            receiverChoice := some false } }
      else (honestSimAfterCommitterSetup c κ).sub sid) =
      honestSimSub c κ 0 := funext fun sid => by
  by_cases hlt : sid < 4 * κ <;> simp [honestSimAfterCommitterSetup, honestSimSub, hlt]

private theorem closeEval_ideal_bind_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (nq : HComNetQ) {cont : RoutedNetR HComOutput HComCompNetR → ProbOracleComp HComExecSpec α}
    (sS sS' : HComSimState (cap κ) κ) (sF sF' : HComState) (r : HComNetR)
    (hq : ProbOracleComp.runWith (hComIdealOracle cap ∅) (simOuter ∅ nq sS) sF =
      PMF.pure ((r, sS'), sF')) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query (.inr (.inr (.outer nq))) >>= cont) (sS, sF))).map Prod.fst =
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (cont (.inr (.inl r))) (sS', sF'))).map Prod.fst :=
  closeEval_ideal_bind_pure (.inr (.inr (.outer nq))) (sS, sF) (sS', sF') (.inr (.inl r))
    (by rw [idealStep_outer, hq, PMF.pure_map])

private theorem closeEval_ideal_bind_party {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (i : Fin 2) (x : HComInput) {cont : Option HComOutput → ProbOracleComp HComExecSpec α}
    (sS : HComSimState (cap κ) κ) (sF sF' : HComState) (r : Option HComOutput)
    (hstep : HComState.stepInput 0 i x sF = (r, sF')) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query (.inl (i, x)) >>= cont) (sS, sF))).map Prod.fst =
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (cont r) (sS, sF'))).map Prod.fst :=
  closeEval_ideal_bind_pure (.inl (i, x)) (sS, sF) (sS, sF') r
    (by rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty i), hstep])

private theorem closeEval_ideal_bind_sendRecvCommit {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (id : ℕ) (sS : HComSimState (cap κ) κ) (sF : HComState) {a : α}
    (hcs : sS.committerSetup = true) (hsp : sS.setupPassed = true) (habS : sS.aborted = false)
    (hsd : sS.sentD id = none) (hrd : sS.recvD id = none)
    (habF : sF.aborted = false) {b : Bool} (hb : sF.bits id = some b) (hlt : id < cap κ)
    {extractD : RoutedNetR HComOutput HComCompNetR → Bool}
    (hex : ∀ d : Bool, extractD (.inr (.inl (.commitBit (some d)))) = d)
    {cont : RoutedNetR HComOutput HComCompNetR → ProbOracleComp HComExecSpec α}
    (hcont : ∀ d : Bool,
      (Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (cont (.inr (.inl .ack)))
          (hComSimCommit sS id d,
            { sF with comDelivered := Function.update sF.comDelivered id true }))).map Prod.fst =
        PMF.pure a) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query (.inr (.inr (.outer (.sendCommit id)))) >>= fun rD =>
          ProbOracleComp.query (.inr (.inr (.outer (.recvCommit id (extractD rD))))) >>= cont)
        (sS, sF))).map Prod.fst = PMF.pure a := by
  refine closeEval_ideal_bind_outer_map_eq_pure (.sendCommit id) sS sF (μ := unifBool.eval)
    (fR := fun d => .commitBit (some d))
    (fS := fun d => { sS with sentD := Function.update sS.sentD id (some d) }) (fF := fun _ => sF)
    (by simp [simOuter, Finset.notMem_empty, hcs, hsd, ProbOracleComp.runWith_bind,
      runWith_qIdeal_backdoor, HComState.stepBackdoor, hb, ProbOracleComp.runWith_sample,
      PMF.map_comp, Function.comp_def])
    fun d _ => ?_
  rw [hex d]
  refine (closeEval_ideal_bind_outer_pure (.recvCommit id d)
      { sS with sentD := Function.update sS.sentD id (some d) } (hComSimCommit sS id d)
      sF { sF with comDelivered := Function.update sF.comDelivered id true } .ack
      (by simp [simOuter, Finset.notMem_empty, hComSimCommit, hsp, habS, hrd, hlt,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, habF, hb])).trans (hcont d)

private theorem eval_exec_hCom0_ideal_run {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (prog : ProbOracleComp HComExecSpec α) :
    ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).run prog).eval =
      (Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          prog (({} : HComSimState (cap κ) κ), ({ cap := cap κ } : HComState)))).map Prod.fst := by
  rw [Machine.eval_run_eq_bind_closeEval, eval_init_hComIdeal]
  exact PMF.pure_bind (({} : HComSimState (cap κ) κ), ({ cap := cap κ } : HComState)) _

/-- Honest-run completeness of `hComProtocol0 cap`: when committer `0` commits two distinct slots
`id₀ ≠ id₁` within capacity `cap κ`, both commitments are delivered and opening `[id₀, id₁]`
delivers `b₀ ^^ b₁` to verifier `1` with probability `1`. -/
theorem eval_exec_hCom0HonestEnv (cap : ℕ → ℕ) {id₀ id₁ : ℕ} (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool)
    (h0 : id₀ < cap κ) (h1 : id₁ < cap κ) (hne : id₀ ≠ id₁) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅ (hCom0HonestEnv id₀ id₁ b₀ b₁) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (Or.inl (Finset.notMem_empty _))]
  dsimp only [exec, hCom0HonestEnv, queryParty, queryAdv]
  rw [eval_exec_hCom0_ideal_run]
  let sF1 : HComState := { cap := cap κ, bits := Function.update (fun _ => none) id₀ (some b₀) }
  let sF2 : HComState := { sF1 with bits := Function.update sF1.bits id₁ (some b₁) }
  rw [closeEval_ideal_bind_party 0 (.commit id₀ b₀) {} { cap := cap κ } sF1 none
      (by simp [HComState.stepInput, HComState.stepSender, h0, sF1]),
    closeEval_ideal_bind_party 0 (.commit id₁ b₁) {} sF1 sF2 none
      (by simp [HComState.stepInput, HComState.stepSender, h1, sF1, sF2,
        Function.update_of_ne hne.symm]),
    closeEval_ideal_bind_outer_pure .startCommitterSetup {} (honestSimAfterCommitterSetup _ _)
      sF2 sF2 .ack (by simp [simOuter, honestSimAfterCommitterSetup, ProbOracleComp.runWith_pure]),
    closeEval_ideal_bind_outer_pure .startVerifierSetup (honestSimAfterCommitterSetup _ _)
      (honestSimDel (cap κ) κ 0) sF2 sF2 .ack (by
        simpa [simOuter, Finset.notMem_empty, honestSimAfterCommitterSetup,
          ProbOracleComp.runWith_pure] using congrArg (fun f => PMF.pure ((HComNetR.ack,
          ({ sub := f, committerSetup := true, verifierSetup := true } : HComSimState _ _)), sF2))
          (honestSimSub_zero_eq (cap κ) κ)),
    closeEval_ideal_seq_pure (closeEval_ideal_deliverSubLoop cap κ sF2 (4 * κ) le_rfl)]
  refine closeEval_ideal_bind_outer_map_eq_pure .sendSetupChallenge (honestSimDel (cap κ) κ (4 * κ))
    sF2 (μ := ProbComp.eval (OracleComp.replicate κ (BitString.uniformBits (cap κ))))
    (fR := fun es => .challenge (some es))
    (fS := fun es => { honestSimDel (cap κ) κ (4 * κ) with chalEs := some es }) (fF := fun _ => sF2)
    (by simp [simOuter, Finset.notMem_empty, pollFixedLenSubState_honestSimSub,
      ProbOracleComp.runWith_sample, PMF.map_comp, Function.comp_def])
    fun es hes => ?_
  have hesLen : es.length = κ := by
    rw [ProbComp.eval_replicate_of_uniform κ _ List.ofFn (BitString.eval_uniformBits _),
      PMF.mem_support_map_iff] at hes
    obtain ⟨_, _, rfl⟩ := hes
    exact List.length_ofFn
  dsimp only
  refine (congrArg (PMF.map Prod.fst) (closeEval_ideal_bind _ _ _)).trans ?_
  refine (congrArg (fun m => PMF.map Prod.fst (PMF.bind m _))
      (idealStep_outer cap κ ∅ (.sendSetupResponse es) _ sF2)).trans ?_
  simp only [simOuter, Finset.notMem_empty, hesLen, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ys _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun cols _ => ?_
  let resp : SetupResp :=
    { ys := ys, tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
  let sS_sp := honestSimAfterSetup (cap κ) κ es resp
  refine (closeEval_ideal_bind_outer_pure (.verifySetup resp)
      { honestSimDel (cap κ) κ (4 * κ) with chalEs := some es, setupResp := some (es, resp) }
      sS_sp sF2 sF2 .ack (by
        simp [simOuter, Finset.notMem_empty, sS_sp, honestSimAfterSetup, resp,
          ProbOracleComp.runWith_pure])).trans ?_
  have hbits0 : sF2.bits id₀ = some b₀ := by simp [sF2, sF1, Function.update_of_ne hne]
  have hbits1 : sF2.bits id₁ = some b₁ := by simp [sF2]
  refine closeEval_ideal_bind_sendRecvCommit id₀ sS_sp sF2 rfl rfl rfl rfl rfl rfl hbits0 h0
    (fun _ => rfl) fun d0 => ?_
  let sS_r0 := hComSimCommit sS_sp id₀ d0
  let sF3 : HComState := { sF2 with comDelivered := Function.update sF2.comDelivered id₀ true }
  refine closeEval_ideal_bind_sendRecvCommit id₁ sS_r0 sF3 rfl rfl rfl
    (by simp [sS_r0, sS_sp, honestSimAfterSetup, Function.update_of_ne hne.symm])
    (by simp [sS_r0, sS_sp, honestSimAfterSetup, Function.update_of_ne hne.symm]) rfl hbits1 h1
    (fun _ => rfl) fun d1 => ?_
  let sS_r1 := hComSimCommit sS_r0 id₁ d1
  let sF4 : HComState := { sF3 with comDelivered := Function.update sF3.comDelivered id₁ true }
  let sF5 : HComState :=
    { sF4 with opened := Function.update sF4.opened [id₀, id₁] (some (b₀ ^^ b₁)) }
  rw [closeEval_ideal_bind_party 1 (.queryCommit id₀) sS_r1 sF4 sF4 (some (.committed id₀))
      (by simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide,
        sF4, sF3, Function.update_of_ne hne]),
    closeEval_ideal_bind_party 1 (.queryCommit id₁) sS_r1 sF4 sF4 (some (.committed id₁))
      (by simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide, sF4]),
    closeEval_ideal_bind_party 0 (.openLin [id₀, id₁]) sS_r1 sF4 sF5 none
      (by simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted, xorBits,
        sF5, sF4, sF3, hbits0, hbits1])]
  refine closeEval_ideal_bind_outer_map_eq_pure (.sendOpen [id₀, id₁]) sS_r1 sF5
    (μ := (simOpenTagLoop [id₀, id₁] (b₀ ^^ b₁) sS_r1.sentD sS_r1.delQ sS_r1.openEqs (4 * κ)
      le_rfl).eval)
    (fR := fun p => .openMsg (some (b₀ ^^ b₁, List.ofFn p.1)))
    (fS := fun p => { sS_r1 with
      sentOpen := Function.update sS_r1.sentOpen [id₀, id₁] (some (b₀ ^^ b₁, List.ofFn p.1))
      openEqs := p.2 })
    (fF := fun _ => sF5)
    (by simp [simOuter, Finset.notMem_empty, sS_r1, sS_r0, sS_sp, honestSimAfterSetup,
      Function.update_of_ne hne, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
      HComState.stepBackdoor, sF5, sF4, sF3, sF2, ProbOracleComp.runWith_sample, PMF.map_comp,
      Function.comp_def])
    fun p _ => ?_
  let sS6 : HComSimState (cap κ) κ := { sS_r1 with
    sentOpen := Function.update sS_r1.sentOpen [id₀, id₁] (some (b₀ ^^ b₁, List.ofFn p.1))
    openEqs := p.2, recvOpen := Function.update sS_r1.recvOpen [id₀, id₁] (some (b₀ ^^ b₁)) }
  let sF6 : HComState :=
    { sF5 with openDelivered := Function.update sF5.openDelivered [id₀, id₁] true }
  rw [closeEval_ideal_bind_outer_pure (.recvOpen [id₀, id₁] (b₀ ^^ b₁) (List.ofFn p.1)) _ sS6
      sF5 sF6 .ack (by simp [simOuter, Finset.notMem_empty, sS6, sS_r1, sS_r0, sS_sp,
        honestSimAfterSetup, Function.update_of_ne hne, runWith_qIdeal_backdoor,
        HComState.stepBackdoor, sF6, sF5, sF4, sF3, sF2, sF1]),
    closeEval_ideal_bind_party 1 (.queryOpen [id₀, id₁]) sS6 sF6 sF6
      (some (.openedLin [id₀, id₁] (b₀ ^^ b₁)))
      (by simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide,
        sF6, sF5])]
  uc_norm
  simp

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
