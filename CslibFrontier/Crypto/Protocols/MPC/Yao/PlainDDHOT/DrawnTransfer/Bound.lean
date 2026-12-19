/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Games
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainChallenge
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Yao's protocol in the plain model: concrete drawn-transfer advantage bound

This module defines `Yao.kdfDDHDrawnTransferEnv` and proves the concrete per-parameter corrupted-
evaluator advantage bound `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul` for
the plain-model family `Yao.kdfDDHProbFamily`
(`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Games.lean`), telescoping the hybrids over the
transfers before any absolute value is taken so that the bound features one `prv.sim`, one
key-derivation, and one DDH distinguisher.

Uniform strict-PPT certificates for those reductions are proved in
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/PPT.lean`, and asymptotic security
is assembled in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferEnv`: the environment program of a transfer
  drawn with fair coins.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

variable {Fn Λ : Type} {Gs : Scheme Fn}

/-- **The environment program of a transfer drawn with fair coins**, for `Yao.kdfDDHProbFamily`
with a corrupted evaluator: at the parameter `n` it draws a transfer `j` below `2 ^ L n` with
`L n` fair coins (`ProbComp.sampleBinaryNat`) and runs `Yao.kdfDDHTransferEnv … Z j`. A transfer
`j ≥ (c n).evaluatorLen` challenges nothing: the program then runs the whole protocol and decides.
Uniform strict-PPT certificates for its induced KDF and DDH distinguishers are proved in
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/PPT.lean`
(`isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`). -/
@[expose] noncomputable def kdfDDHDrawnTransferEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) := do
  let j ← ProbComp.sampleBinaryNat (L n)
  kdfDDHTransferEnv F H c Sm S₂ Z j n d

/-- Step towards [LindellPinkas2009], Theorem 7 for a corrupted evaluator, not the cited result
(#6045): a concrete per-parameter advantage bound with one `prv.sim`, one key-derivation, and one
DDH distinguisher (paired with uniform strict-PPT certificates `isPPT_kdfDDHProbEnvToPrvSim`,
`isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`, and
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`, and lifted to asymptotic security
in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`).

Let the group description `d` be drawn by the setup program `setup n`, let `Z` be an environment
against the plain-model family `Yao.kdfDDHProbFamily Gs F H c` with a corrupted evaluator, and let
`L n` fair coins index the transfers: `(c n).evaluatorLen ≤ 2 ^ L n`. At every parameter `n ≥ 1`,
when the garbling scheme `Gs` is correct with a projective encoding and tokens of length
`msgLen n` (`Gs.HasTokenLength`), every derived key `H (d, F.encode d r)` has length `msgLen n`
for every group description `d` that the setup program can draw at `n`, and the simulators at the
coalition `{1}` are `Yao.evaluatorSim Gs Φ S n (c n)` for Yao's protocol,
`maskedOTReceiverSim` with the fair-coin pads and a uniform `msgLen n`-bit word for the masked
transfer and `F.ddhOTReceiverSimProb n d` for the DDH transfer, the advantage of `Z` between
`ProtocolFamily.idealGame` with the composed simulator family `Yao.kdfDDHProbSim` and
`ProtocolFamily.realGame` is at most

* the `prv.sim` advantage against `S n` of the one adversary `Yao.kdfDDHProbEnvToPrvSim`, which
  runs the setup program, the choosing stage of `Z` and `composeDistinguisher`, plus
* `2 ^ L n` times the sum of the advantage between `F.kdfIdealGame` and `F.kdfRealGame` of the one
  distinguisher built from `Yao.kdfDDHDrawnTransferEnv … Z L` by `F.padHidingEnv` and
  `F.roundEnvToKDFDistinguisher`, the advantage between `F.ddhRealGame` and `F.ddhRandomGame` of
  the one distinguisher built from it by `F.padTransferEnv` and `F.roundEnvToDDHDistinguisher`, and
  `18 / 2 ^ n`: `4 / 2 ^ n` for the fair-coin exponents of the pads and `14 / 2 ^ n` for those of
  the DDH transfer.

Neither distinguisher depends on a transfer: the program `Yao.kdfDDHDrawnTransferEnv` draws the
transfer itself, and the signed differences of the hybrids over the transfers telescope before the
absolute value is taken. The factor is `2 ^ L n`, not `(c n).evaluatorLen`, because fair coins draw
an exactly uniform index only below a power of two; there is no rounding term, and for
`L n = Nat.clog 2 (c n).evaluatorLen` the factor is below `2 * (c n).evaluatorLen` when there is a
transfer. The setup law of the key-derivation and DDH games is the distribution of the setup
program. Each of the three advantages is the absolute difference of two acceptance probabilities
of one adversary, outside the expectation over the setup, the drawn transfer, the choice of the
environment, the garbler's coins and the earlier transfers. -/
theorem advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ)
    {n : ℕ} (hn : 0 < n)
    (hT₁ : T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (hS₂ : ∀ d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : Gs.HasTokenLength n (c n).fn (msgLen n))
    (hL : (c n).evaluatorLen ≤ 2 ^ L n) :
    Game.advantage
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n))
          (fun n => ProbComp.eval (setup n)) {1} (kdfDDHProbSim F H c T₁ Sm S₂ {1}) Z n)
        ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld)
          (fun n => ProbComp.eval (setup n)) {1} Z n) ≤
      Experiment.advantage
          (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) false)
          (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) true) +
        2 ^ L n *
          (Game.advantage
              (F.kdfIdealGame (fun n => ProbComp.eval (setup n)) msgLen
                (F.roundEnvToKDFDistinguisher H
                  (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n)
              (F.kdfRealGame (fun n => ProbComp.eval (setup n)) H
                (F.roundEnvToKDFDistinguisher H
                  (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n) +
            (Game.advantage
                (F.ddhRealGame (fun n => ProbComp.eval (setup n))
                  (F.roundEnvToDDHDistinguisher
                    (F.padTransferEnv H F.kdfPadsProb S₂
                      (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n)
                (F.ddhRandomGame (fun n => ProbComp.eval (setup n))
                  (F.roundEnvToDDHDistinguisher
                    (F.padTransferEnv H F.kdfPadsProb S₂
                      (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n) +
              18 / 2 ^ n)) := by
  let e : ProbComp (Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d) := do
    let d ← setup n
    let ch ← Z.choose n d
    return ⟨d, ch⟩
  let D_comp (a : Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d) :=
    composeDistinguisher (protocol Gs n (c n))
    (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
      (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
      (fun _ J => composeSim
        (maskedOT (F.kdfMask H a.1) (F.kdfMask H a.1) (F.kdfPadsProb n a.1))
        (Sm n a.1 J) (fun _ => S₂ n a.1)))
    {1} a.2.inputs (Z.guess n a.1 a.2.state)
  have h := (advantage_bind_compose_seqBatchOT_maskedOT_le_add_mul_roundGame
    ((ProbComp.eval e).map Sum.inr) (c n).evaluatorLen (fun _ => protocol Gs n (c n))
    (fun a => F.kdfMask H a.1) (fun a => F.kdfMask H a.1) (fun a => F.kdfPadsProb n a.1)
    (fun _ => noOracleWorld) (fun a => F.ddhOTProbProtocol n a.1) (fun a => Sm n a.1)
    (fun a => S₂ n a.1) (fun _ => functionality Gs (c n)) (fun _ => T₁ n) (fun _ => {1})
    (fun a => a.2.inputs) (fun a => Z.guess n a.1 a.2.state) 1 (fun _ => le_rfl) (L n) hL)
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr, Finset.sum_range_one, hT₁] at h
  have hideal := bind_idealJoint_evaluatorSim_eq_prvSimExperiment n (c n) Φ S e
    (fun a => a.2.inputs) D_comp
  simp only [ProbComp.eval_bind] at hideal
  rw [hideal, bind_realJoint_protocol_evaluator_eq_prvSimExperiment hproj hcorrect hn (c n) Φ S e
      (fun a => a.2.inputs) D_comp,
    ← eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n false,
    ← eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n true] at h
  simp only [e, pmf_norm] at h
  simp only [ProtocolFamily.idealGame, ProtocolFamily.realGame, kdfDDHProbSim, hT₁, pmf_norm,
    Experiment.advantage]
  refine h.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
  have hE : ∀ d c',
      Sum.inr c' ∈ (ProbComp.eval (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L n d)).support →
        c'.coalition = ({1} : Finset (Fin 2)) ∧
          (otOutputs (M := List Bool) c'.query 1 : List Bool).length = msgLen n := by
    intro d c' hc'
    simp only [kdfDDHDrawnTransferEnv, kdfDDHTransferEnv, ProbComp.eval_bind,
      PMF.mem_support_bind_iff, eval_composeSeqBatchOTRoundEnvProg] at hc'
    obtain ⟨_, -, ch, -, hc'⟩ := hc'
    exact coalition_length_of_mem_support_composeSeqBatchOTRoundEnv _ _ _ _ _ _ _ _ _ _ _ (msgLen n)
      (fun r hr => forallChallenge_protocol_evaluator n (c n) (msgLen n) ch.inputs r
        (length_transferQueries_garbler hlabel ch.inputs r hr)) hc'
  have hA := F.advantage_bind_padHiding_le_kdf (fun n => ProbComp.eval (setup n)) H msgLen n
    (Sm n) hSm S₂ hH (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) fun d _ => hE d
  have hB := F.advantage_bind_padTransfer_le_ddh (fun n => ProbComp.eval (setup n)) H
    F.kdfPadsProb n S₂ hS₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) fun d c' hc' => (hE d c' hc').1
  simp only [kdfDDHDrawnTransferEnv, kdfDDHTransferEnv, ProbComp.eval_bind, PMF.bind_bind,
    eval_composeSeqBatchOTRoundEnvProg] at hA hB
  rw [PMF.bind_comm (ProbComp.eval (setup n)), PMF.bind_comm (ProbComp.eval (setup n))] at hA hB
  refine (add_le_add hA hB).trans_eq ?_
  rw [add_right_comm, add_assoc, add_assoc, ← add_div, show (14 : ℝ≥0) + 4 = 18 by norm_num]

end Cslib.Crypto.Protocols.MPC.Yao
