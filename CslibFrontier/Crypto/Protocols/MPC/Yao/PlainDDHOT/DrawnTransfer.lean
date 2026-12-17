/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainChallenge
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Yao's protocol in the plain model: one key-derivation and one DDH distinguisher

This module is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] for a corrupted evaluator (#6045, criterion 2), not that theorem. It bounds,
at every security parameter, the advantage of an `Environment` with a corrupted evaluator between
`ProtocolFamily.idealGame`, with the composed simulators, and `ProtocolFamily.realGame` of the
plain-model family `Yao.kdfDDHProbFamily`
(`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Games.lean`). The group description is drawn
by the setup, the environment chooses the inputs with a program that sees it, and every adversary
of the bound is one explicit program.

A hybrid argument over the transfers that takes one absolute value per transfer bounds this
advantage by a sum with one key-derivation and one DDH distinguisher per transfer `j`, built from
`Yao.kdfDDHTransferEnv … Z j`. A sum of absolute values is not bounded by a multiple of the
advantage of one distinguisher, so `F.SecureKDF` and `F.DDH` do not apply to it when the number of
transfers grows with the security parameter. No such sum is stated for the family.

Here the hybrids over the transfers telescope before any absolute value is taken
(`advantage_bind_compose_seqBatchOT_maskedOT_le_add_mul_roundGame`): the environment program
`Yao.kdfDDHDrawnTransferEnv` draws the transfer `j` below `2 ^ L n` with `L n` fair coins and runs
`Yao.kdfDDHTransferEnv … Z j`, and the bound has one key-derivation distinguisher and one DDH
distinguisher, built from that one program, with the factor `2 ^ L n` for any `L` with
`(c n).evaluatorLen ≤ 2 ^ L n`.

## What is proved

* `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`: at every parameter `n ≥ 1`
  with `(c n).evaluatorLen ≤ 2 ^ L n`, the advantage of an environment `Z` with a corrupted
  evaluator is at most
  * the `prv.sim` advantage of the adversary `Yao.kdfDDHProbEnvToPrvSim`, which draws `d` with the
    setup program, runs the choosing stage of `Z` and then `composeDistinguisher`, plus
  * `2 ^ L n` times the sum of
    * the advantage between `F.kdfIdealGame` and `F.kdfRealGame` (the games of `F.SecureKDF`) of
      the distinguisher `F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)`,
    * the advantage between `F.ddhRealGame` and `F.ddhRandomGame` (the games of `F.DDH`) of the
      distinguisher `F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂ E)`, and
    * `18 / 2 ^ n`,

    where `E = Yao.kdfDDHDrawnTransferEnv F H c Sm S₂ Z L` does not depend on a transfer: it draws
    a transfer `j`, runs the choosing stage of `Z`, garbles, runs the transfers before `j` with
    the real protocol and stops at transfer `j`.

  The setup law of the key-derivation and DDH games is the distribution of the setup program. The
  absolute value of each of the three advantages is outside the expectation over the setup, the
  drawn transfer, the choice of the environment, the garbler's coins and the earlier transfers.
  The label length is the property `Gs.HasTokenLength` of the garbling scheme.

* `Yao.isPPT_kdfDDHProbEnvToPrvSim`: uniform strict-PPT certificate (`TwoStage.IsPPT`) for
  `Yao.kdfDDHProbEnvToPrvSim` whenever `Z` is PPT for `Yao.kdfDDHProbEncoding`, `setup` is PPT,
  `c`, `Gs.inLen`, `Gs.ev`, `H`, and `msgLen` are polynomial time, and `Sm`/`S₂` at `{1}` are the
  plain-model receiver simulators.
* `Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
  `Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`: uniform strict-PPT certificates
  (`KDFDistinguisher.IsPPT`, `DDHDistinguisher.IsPPT`) for the key-derivation and DDH
  distinguishers built from `Yao.kdfDDHDrawnTransferEnv` via `F.padHidingEnv` and
  `F.padTransferEnv`, reusing `F.isPPT_padHidingEnv` and `F.isPPT_padTransferEnv`
  (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`).

## What is not proved

* **The factor is `2 ^ L n`, not the number of transfers.** A program of fair coins draws an
  exactly uniform index only below a power of two; a transfer drawn at or past
  `(c n).evaluatorLen` challenges nothing and contributes nothing, so the count is exact and
  there is no rounding term. With `L n = Nat.clog 2 (c n).evaluatorLen` the factor is less than
  `2 * (c n).evaluatorLen` when there is a transfer, and `1` when there is none.
* **No asymptotic statement in this module.** The hardness assumptions (`F.DDH`, `F.SecureKDF`,
  `prv.sim` security of `Gs`) are applied in
  `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`, and the composed
  simulators are certified PPT in
  `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Simulators.lean` (#6045).

The locators for [LindellPinkas2009] are those recorded in
`CslibFrontier/Crypto/Protocols/MPC/Yao/Family.lean`; they were not re-verified against the source.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferEnv`: the environment program of a transfer
  drawn with fair coins.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbEnvToPrvSim`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

variable {Fn Λ : Type} {Gs : Scheme Fn} {δ : Type} {G : δ → Type} {spec₂ : δ → MultiOracleSpec}
  {sc₂ : (a : δ) → Schedule 2 (spec₂ a)} {Coins₂ : δ → Fin 2 → Type}

/-- Step towards [LindellPinkas2009], Theorem 7 for a corrupted evaluator, not the cited result
(#6045): a concrete bound at a fixed security parameter under a sampled first stage, with no
efficiency certificate for any reduction, no hardness assumption applied and the terms of the
transfers left unbounded.

Let `e` sample an index `a`, such as a group description, on which the type `G a` of the pads, the
masks, the distribution of the pads, the protocol `Sub a` for the pad transfer in the world
`W₂ a`, its simulators `S₂ a`, the simulators `Sm a` of `maskedOT`, the inputs `x a` and the
distinguisher `D a` may depend. At every parameter `n ≥ 1` and for `c.evaluatorLen ≤ 2 ^ L`, when
`Gs` is correct with a projective encoding, the advantage between the ideal game of
`Yao.protocol Gs n c` over `seqBatchOT` over `maskedOT` over `Sub a` for the coalition `{1}`, with
the simulator composed from `T₁ {1} = Yao.evaluatorSim Gs Φ S n c`, `seqBatchOTSim`, `Sm a` and
`S₂ a`, and its real game, both after the first stage, is at most the `prv.sim` advantage against
the garbling simulator `S n` of the adversary `Yao.evaluatorEnvToPrvSim` applied to
`composeDistinguisher`, which runs `e` itself, plus `2 ^ L` times the sum of two advantages of the
one environment that draws a transfer `j` below `2 ^ L` with `L` fair coins
(`ProbComp.sampleBinaryNat`), runs `e` and then `composeSeqBatchOTRoundEnv` of transfer `j` of the
only call, followed by one further stage:

* between the ideal and the real game of `maskedOT` with the ideal pad transfer, against
  `composeDistinguisher`;
* between the ideal game of the pad transfer, with the simulator `S₂ a`, and its real game with
  `Sub a` (`composeRoundEnv` of `maskedOT`).

Every absolute value is outside the expectation over the drawn transfer and the first stage: the
signed differences of the hybrids over the transfers telescope before it is taken
(`advantage_bind_compose_seqBatchOT_maskedOT_le_add_mul_roundGame`). Nothing is assumed about `S`,
`e`, the masks, the pad transfer, the simulators or the distinguishers. -/
private theorem advantage_bind_composedProtocol_maskedOT_evaluator_le_prvSim_add_mul
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct) {n : ℕ} (hn : 0 < n)
    (c : Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (e : ProbComp δ)
    (mask unmask : (a : δ) → G a → List Bool → List Bool)
    (samplePads : (a : δ) → ProbComp (G a × G a))
    (W₂ : (a : δ) → MultiOracleWorld (spec₂ a))
    (Sub : (a : δ) → Protocol 2 (spec₂ a) (sc₂ a) (OTIn (G a)) (Coins₂ a) (OTOut (G a)))
    (Sm : (a : δ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (maskedOTSchedule (G a) (List Bool)) (OTIn (List Bool))
        (MaskedOTCoins (G a)) (OTOut (List Bool)) J)
    (S₂ : (a : δ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ a) (OTIn (G a)) (Coins₂ a) (OTOut (G a)) J)
    (T₁ : (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule c) (Input c) Coins (fun _ => List Bool) I)
    (hT₁ : T₁ {1} = evaluatorSim Gs Φ S n c)
    (x : (a : δ) → (i : Fin 2) → Input c i)
    (D : (a : δ) → ((i : ({1} : Finset (Fin 2))) → PartyView (Input c)
        (Schedule.ComposedCoins
          (fun _ => Schedule.ComposedCoins
            (fun _ => Schedule.ComposedCoins (fun _ => Coins₂ a) (MaskedOTCoins (G a))
              (maskedOTSchedule (G a) (List Bool)))
            (fun _ => Unit) (seqBatchOTSchedule c.evaluatorLen (List Bool))) Coins (schedule c))
        (Schedule.compose
          (fun _ => Schedule.compose
            (fun _ => Schedule.compose (fun _ => sc₂ a) (maskedOTSchedule (G a) (List Bool)))
            (seqBatchOTSchedule c.evaluatorLen (List Bool))) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool) (L : ℕ)
    (hL : c.evaluatorLen ≤ 2 ^ L) :
    Game.advantage
        ((ProbComp.eval e).bind fun a =>
          (ProbComp.eval (idealJoint (functionality Gs c) {1}
            (composeSim (protocol Gs n c) (T₁ {1})
              (fun _ J => composeSim (seqBatchOT c.evaluatorLen (List Bool))
                (seqBatchOTSim c.evaluatorLen (List Bool) J)
                (fun _ J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                  (fun _ => S₂ a)))) (x a))).bind fun r => ProbComp.eval (D a r))
        ((ProbComp.eval e).bind fun a =>
          (((protocol Gs n c).compose fun _ =>
            (seqBatchOT c.evaluatorLen (List Bool)).compose fun _ =>
              (maskedOT (mask a) (unmask a) (samplePads a)).compose fun _ => Sub a).realJoint
                (W₂ a) {1} (x a)).bind fun r => ProbComp.eval (D a r)) ≤
      prvSimAdvantage Gs Φ n (S n) (evaluatorEnvToPrvSim c e x fun a =>
          composeDistinguisher (protocol Gs n c)
            (fun _ J => composeSim (seqBatchOT c.evaluatorLen (List Bool))
              (seqBatchOTSim c.evaluatorLen (List Bool) J)
              (fun _ J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                (fun _ => S₂ a)))
            {1} (x a) (D a)) +
        2 ^ L *
          (Game.advantage
              ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun j =>
                (ProbComp.eval e).bind fun a =>
                (composeSeqBatchOTRoundEnv c.evaluatorLen (List Bool) (protocol Gs n c) (W₂ a)
                  ((maskedOT (mask a) (unmask a) (samplePads a)).compose fun _ => Sub a)
                  (fun J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                    (fun _ => S₂ a))
                  {1} (x a) (D a) 0 j).bind (Sum.elim PMF.pure fun c =>
                (ProbComp.eval (idealJoint (otFunctionality (List Bool)) c.coalition
                  (Sm a c.coalition) c.query)).bind fun r =>
                    ProbComp.eval (composeDistinguisher
                      (maskedOT (mask a) (unmask a) (samplePads a)) (fun _ => S₂ a) c.coalition
                      c.query c.guess r)))
              ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun j =>
                (ProbComp.eval e).bind fun a =>
                (composeSeqBatchOTRoundEnv c.evaluatorLen (List Bool) (protocol Gs n c) (W₂ a)
                  ((maskedOT (mask a) (unmask a) (samplePads a)).compose fun _ => Sub a)
                  (fun J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                    (fun _ => S₂ a))
                  {1} (x a) (D a) 0 j).bind (Sum.elim PMF.pure fun c =>
                ((maskedOT (mask a) (unmask a) (samplePads a)).realJoint (otWorld (G a))
                  c.coalition c.query).bind fun r =>
                    ProbComp.eval (composeDistinguisher
                      (maskedOT (mask a) (unmask a) (samplePads a)) (fun _ => S₂ a) c.coalition
                      c.query c.guess r))) +
            Game.advantage
              ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun j =>
                (ProbComp.eval e).bind fun a =>
                (composeSeqBatchOTRoundEnv c.evaluatorLen (List Bool) (protocol Gs n c) (W₂ a)
                  ((maskedOT (mask a) (unmask a) (samplePads a)).compose fun _ => Sub a)
                  (fun J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                    (fun _ => S₂ a))
                  {1} (x a) (D a) 0 j).bind (Sum.elim PMF.pure fun c =>
                (composeRoundEnv (maskedOT (mask a) (unmask a) (samplePads a)) (otWorld (G a))
                  (W₂ a) (fun _ => Sub a) (fun _ => S₂ a) c.coalition c.query c.guess 0).bind
                    (roundGame fun op J q =>
                      ProbComp.eval (idealJoint (otWorld (G a) op) J (S₂ a J) q))))
              ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun j =>
                (ProbComp.eval e).bind fun a =>
                (composeSeqBatchOTRoundEnv c.evaluatorLen (List Bool) (protocol Gs n c) (W₂ a)
                  ((maskedOT (mask a) (unmask a) (samplePads a)).compose fun _ => Sub a)
                  (fun J => composeSim (maskedOT (mask a) (unmask a) (samplePads a)) (Sm a J)
                    (fun _ => S₂ a))
                  {1} (x a) (D a) 0 j).bind (Sum.elim PMF.pure fun c =>
                (composeRoundEnv (maskedOT (mask a) (unmask a) (samplePads a)) (otWorld (G a))
                  (W₂ a) (fun _ => Sub a) (fun _ => S₂ a) c.coalition c.query c.guess 0).bind
                    (roundGame fun _ J q => (Sub a).realJoint (W₂ a) J q)))) := by
  have h := advantage_bind_compose_seqBatchOT_maskedOT_le_add_mul_roundGame
    ((ProbComp.eval e).map Sum.inr) c.evaluatorLen (fun _ => protocol Gs n c) mask unmask
    samplePads W₂ Sub Sm S₂ (fun _ => functionality Gs c) (fun _ => T₁) (fun _ => {1}) x D 1
    (fun _ => le_rfl) L hL
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr, Finset.sum_range_one, hT₁] at h
  rw [hT₁]
  exact h.trans (add_le_add (le_of_eq (congrArg₂ Game.advantage
    ((congrArg (PMF.bind _) (funext fun a => (ProbComp.eval_bind ..).symm)).trans
      (bind_idealJoint_evaluatorSim_eq_prvSimExperiment n c Φ S e x _))
    (bind_realJoint_protocol_evaluator_eq_prvSimExperiment hproj hcorrect hn c Φ S e x _))) le_rfl)

/-- **The environment program of a transfer drawn with fair coins**, for `Yao.kdfDDHProbFamily`
with a corrupted evaluator: at the parameter `n` it draws a transfer `j` below `2 ^ L n` with
`L n` fair coins (`ProbComp.sampleBinaryNat`) and runs `Yao.kdfDDHTransferEnv … Z j`. A transfer
`j ≥ (c n).evaluatorLen` challenges nothing: the program then runs the whole protocol and decides.
Uniform strict-PPT certificates for its induced KDF and DDH distinguishers are proved below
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
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv` below, and lifted to asymptotic security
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
      prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) +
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
  have h := advantage_bind_composedProtocol_maskedOT_evaluator_le_prvSim_add_mul hproj hcorrect hn
    (c n) Φ S
    (do
      let d ← setup n
      let ch ← Z.choose n d
      return (⟨d, ch⟩ : Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d))
    (fun a => F.kdfMask H a.1) (fun a => F.kdfMask H a.1) (fun a => F.kdfPadsProb n a.1)
    (fun _ => noOracleWorld) (fun a => F.ddhOTProbProtocol n a.1) (fun a => Sm n a.1)
    (fun a => S₂ n a.1) (T₁ n) hT₁ (fun a => a.2.inputs) (fun a => Z.guess n a.1 a.2.state)
    (L n) hL
  simp only [pmf_norm] at h
  have hprv :
      prvSimAdvantage Gs Φ n (S n) (evaluatorEnvToPrvSim (c n)
          (do
            let d ← setup n
            let ch ← Z.choose n d
            return (⟨d, ch⟩ : Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d))
          (fun a => a.2.inputs) fun a =>
            composeDistinguisher (protocol Gs n (c n))
              (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
                (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
                (fun _ J => composeSim
                  (maskedOT (F.kdfMask H a.1) (F.kdfMask H a.1) (F.kdfPadsProb n a.1))
                  (Sm n a.1 J) (fun _ => S₂ n a.1)))
              {1} a.2.inputs (Z.guess n a.1 a.2.state)) =
        prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) :=
    congrArg₂ Game.advantage
      (eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n false).symm
      (eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n true).symm
  rw [hprv] at h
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
  have h18 : (18 : ℝ≥0) / 2 ^ n = 4 / 2 ^ n + 14 / 2 ^ n := by
    rw [← add_div]
    norm_num
  refine (add_le_add hA hB).trans_eq ?_
  rw [h18]
  ring

/-! ### Uniform strict-PPT certificates for the corrupted-evaluator reductions -/

section PPT

open Turing.MultiTapeTM

attribute [local fun_prop] Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime

/-- Encoding a constant pair `(y, y)` via `encPi encBits` over `Fin 2` is computable in polynomial
time from `y`. -/
private theorem encConstFin2_polyTime {γ : Type} {enc : γ ↪ List Bool} {y : γ → List Bool}
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => encPi encBits fun _ : Fin 2 => y a) enc encBits :=
  (ComputableInPolyTime.pi fun _ : Fin 2 => hy).encoding_comp

/-- `Z.choose` with its encoded input tuple `Fin 2 → List Bool` is uniform strict PPT. -/
private theorem isPPTOn_kdfDDHProb_choose {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))
    {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc (encProd (encPi encBits) encBits) (fun a =>
      (fun ch => ((fun i : Fin 2 =>
        (kdfDDHProbEncoding Gs F H c).input.rep (n a) (d a) i (ch.inputs i) :
          Fin 2 → List Bool), ch.state)) <$> Z.choose (n a) (d a)) :=
  hZ.choose.preprocess (hn.prod hd)

/-- The choosing stage of `Yao.kdfDDHProbEnvToPrvSim` is uniform strict PPT. -/
private theorem isPPT_kdfDDHProbEnvToPrvSim_choose {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    IsPPTOn (encProd encUnary encUnit) (encProd (encQuery Fn encFn) (encKDFDDHProbPrvSimState F))
      (fun p => (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z p.1).choose p.2) := by
  have hchoose {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
      (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :=
    isPPTOn_kdfDDHProb_choose hZ hn hd
  clear hZ
  have hprog : IsPPTOn (encProd encUnary encUnit)
      (encProd (encQuery Fn encFn) (encKDFDDHProbPrvSimState F))
      (fun (n, _) => do
        let d ← setup n
        let (inp, envState) : (Fin 2 → List Bool) × List Bool ←
          (fun ch => ((fun i : Fin 2 =>
            (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
            ch.state)) <$> Z.choose n d
        let x := inp 0 ++ inp 1
        return (⟨(c n).fn, x⟩, ⟨d, envState, inp 1, Gs.ev (c n).fn x⟩)) := by
    have := @encQuery_mk_polyTime
    have := @encKDFDDHProbPrvSimState_mk_polyTime
    have := @encParams_fn_polyTime
    realize_ppt
  exact hprog.congr fun (n, _) => by
    simp only [kdfDDHProbEnvToPrvSim, pmf_norm]
    rfl

/-- **Uniform strict-PPT certificate for `Yao.kdfDDHProbEnvToPrvSim`:** when `Z` is PPT for
`Yao.kdfDDHProbEncoding`, `setup` is PPT, `c`, `Gs.inLen`, `Gs.ev`, `H`, and `msgLen` are
polynomial time, and `Sm`/`S₂` at `{1}` are the plain-model receiver simulators,
`Yao.kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z` is a uniform strict-PPT two-stage `prv.sim`
adversary. -/
theorem isPPT_kdfDDHProbEnvToPrvSim {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encKDFDDHProbPrvSimState F) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z) where
  choose := isPPT_kdfDDHProbEnvToPrvSim_choose hc hev hsetup hZ
  guess := by
    let E := kdfDDHProbEncoding Gs F H c
    obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply E)
    exact ((Simulators.Internal.isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep hc hinLen hH
      hmsgLen).bind_pair (hW.preprocess (.snd _ _))).congr fun ⟨n, st, optV⟩ =>
      (Simulators.Internal.eval_kdfDDHProbEnvToPrvSim_guess_factor F setup H msgLen c Sm S₂ Z W
        hWeq hSm hS₂ n st optV).symm

/-! #### Word-level model of `kdfDDHDrawnTransferEnv` -/

/-- One ElGamal-like ciphertext pair `(F.encode d e, F.encode d c)` in a real DDH-OT run. -/
private def realTransferCiphertext (F : PrimeOrderGroupFamily) (d : F.Desc)
    (aBits rBits sBits padBits : List Bool) (w : F.Carrier d) : List Bool × List Bool :=
  let q := F.order d
  let g := F.generator d
  let a : ZMod q := BitString.binaryValue aBits
  let r : ZMod q := BitString.binaryValue rBits
  let s : ZMod q := BitString.binaryValue sBits
  let pad := (BitString.binaryValue padBits : ZMod q) • g
  (F.encode d (r • g + s • (a • g)), F.encode d (r • w + s • (a • w) + pad))

private theorem realTransferCiphertext_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {aBits rBits sBits padBits : γ → List Bool}
    {w : (x : γ) → F.Carrier (d x)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (ha : ComputableInPolyTime aBits enc encBits)
    (hr : ComputableInPolyTime rBits enc encBits)
    (hs : ComputableInPolyTime sBits enc encBits)
    (hpad : ComputableInPolyTime padBits enc encBits)
    (hw : ComputableInPolyTime (fun x => F.encode (d x) (w x)) enc encBits) :
    ComputableInPolyTime (fun x => realTransferCiphertext F (d x) (aBits x) (rBits x) (sBits x)
      (padBits x) (w x)) enc (encProd encBits encBits) := by
  have := @PrimeOrderGroupFamily.computableInPolyTime_encode_add
  realize_ppt [realTransferCiphertext]

/-- Deterministic word assembly for one real execution of `maskedOT` over `F.ddhOTProbProtocol`
from the sender's messages `(m₀, m₁)`, the receiver's choice bit `σ`, and eight raw exponent bit
strings: two pad exponents, five DDH sender bit strings, and one receiver bit string. Returns
`((coinsWord, recvWords), receiverOutput)`. -/
private def realTransferWordsDet (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (m₀ m₁ : List Bool) (σ : Bool)
    (bs : List (List Bool)) : (List Bool × List (List Bool)) × List Bool :=
  let q := F.order d
  let g := F.generator d
  let pad₀ := (BitString.binaryValue (bs.getD 0 []) : ZMod q) • g
  let pad₁ := (BitString.binaryValue (bs.getD 1 []) : ZMod q) • g
  let u := (BitString.binaryValue (bs.getD 2 []) : ZMod q) • g
  let v := (BitString.binaryValue (bs.getD 7 []) : ZMod q) • g
  let ct₀ := if σ then
      realTransferCiphertext F d (bs.getD 2 []) (bs.getD 3 []) (bs.getD 4 []) (bs.getD 0 []) (u - v)
    else realTransferCiphertext F d (bs.getD 2 []) (bs.getD 3 []) (bs.getD 4 []) (bs.getD 0 []) v
  let ct₁ := if σ then
      realTransferCiphertext F d (bs.getD 2 []) (bs.getD 5 []) (bs.getD 6 []) (bs.getD 1 []) v
    else realTransferCiphertext F d (bs.getD 2 []) (bs.getD 5 []) (bs.getD 6 []) (bs.getD 1 [])
      (u - v)
  let ct := encProd (encProd encBits encBits) (encProd encBits encBits) (ct₀, ct₁)
  let mask₀ := F.kdfMask H d pad₀ m₀
  let mask₁ := F.kdfMask H d pad₁ m₁
  let out := if σ then F.kdfMask H d pad₁ mask₁ else F.kdfMask H d pad₀ mask₀
  ((encProd encBits (encList encBits) ([], [bs.getD 7 []]),
    [F.encode d u, ct, encProd encBits encBits (mask₀, mask₁)]), out)

/-- `realTransferWordsDet` of computed arguments is computed in polynomial time when `H` is. -/
private theorem realTransferWordsDet_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {d : γ → F.Desc} {m₀ m₁ : γ → List Bool} {σ : γ → Bool} {bs : γ → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hm₀ : ComputableInPolyTime m₀ enc encBits)
    (hm₁ : ComputableInPolyTime m₁ enc encBits) (hσ : ComputableInPolyTime σ enc encBool)
    (hbs : ComputableInPolyTime bs enc (encList encBits)) :
    ComputableInPolyTime (fun a => realTransferWordsDet F H (d a) (m₀ a) (m₁ a) (σ a) (bs a))
      enc (encProd encTransferWords encBits) := by
  have := @realTransferCiphertext_polyTime
  have := @PrimeOrderGroupFamily.computableInPolyTime_encode_sub
  realize_ppt [realTransferWordsDet, PrimeOrderGroupFamily.kdfMask]

/-- Single-transfer word sampler for a real execution of `maskedOT` over `F.ddhOTProbProtocol`. -/
private noncomputable def realTransferWords (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) :
    (List Bool × List Bool) × Bool →
    ProbComp ((List Bool × List (List Bool)) × List Bool)
  | ((m₀, m₁), σ) =>
    realTransferWordsDet F H d m₀ m₁ σ <$>
      OracleComp.replicate 8 (F.sampleExpBits n d)

/-- `realTransferWords` is uniform strict PPT on `((1ⁿ, d), ((m₀, m₁), σ))`. -/
private theorem isPPTOn_realTransferWords (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encProd (encProd encBits encBits) encBool))
      (encProd encTransferWords encBits)
      (fun ((n, d), item) => realTransferWords F H n d item) := by
  have := @PrimeOrderGroupFamily.isPPTOn_sampleExpBits
  have := @realTransferWordsDet_polyTime
  realize_ppt [realTransferWords]

/-- Evaluating `OracleComp.pi` on a two-party sampler whose second coordinate is pure. -/
private theorem eval_pi_two_pure_snd {α : Fin 2 → Type} {α₀ : Type}
    (f : (i : Fin 2) → ProbComp (α i)) (p : ProbComp α₀) (u : (i : Fin 1) → α i.succ)
    (hα : α 0 = α₀ := by rfl) (hf0 : hα ▸ f 0 = p := by rfl)
    (hf1 : f (0 : Fin 1).succ = pure (u 0) := by rfl) :
    ProbComp.eval (OracleComp.pi f) =
      (ProbComp.eval p).bind fun x => PMF.pure (Fin.cons (α := α) (hα.symm ▸ x) u) := by
  subst hα
  subst hf0
  rw [OracleComp.pi_succ, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => (ProbComp.eval_map _ _).trans ?_)
  have htail : (fun i : Fin 1 => f i.succ) = fun i => pure (u i) := funext fun i =>
    Fin.cases (motive := fun i : Fin 1 => f i.succ = pure (u i)) hf1 (fun j => j.elim0) i
  rw [htail, ProbComp.eval_pi_pure (α := fun i : Fin 1 => α i.succ) u, PMF.pure_map]

/-- Mapping one real execution of `maskedOT` over `F.ddhOTProbProtocol` for the receiver (`{1}`)
to its view words and receiver output equals `realTransferWords`. -/
private theorem eval_transferWords_real_maskedOT_evaluator (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    {J : Finset (Fin 2)} (hJ : J = {1}) (q : (s : Fin 2) → OTIn (List Bool) s) :
    ProbComp.eval ((fun r => (transferWords (otMsgEnc F d) (otCoinsEnc F d) 1
          (r.1 ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩), (r.2 1 : List Bool))) <$>
        ((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose fun _ =>
          F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q) =
      ProbComp.eval (realTransferWords F H n d (q 0, q 1)) := by
  subst hJ
  obtain ⟨⟨m₀, m₁⟩, σ, rfl⟩ : ∃ m σ, q = Fin.cases (motive := OTIn (List Bool)) m (fun _ => σ) :=
    ⟨q 0, q 1, funext fun i => by fin_cases i <;> rfl⟩
  change _ = ProbComp.eval (realTransferWords F H n d ((m₀, m₁), σ))
  rw [ProbComp.eval_map, Protocol.eval_realJointProg, Protocol.realJoint_compose_eq_kernelRun]
  simp only [Protocol.realJoint]
  rw [eval_pi_two_pure_snd _ (F.kdfPadsProb n d) (fun _ => ())]
  simp only [maskedOT, kernelRun, PrimeOrderGroupFamily.ddhOTProbProtocol,
    evalWith_ddhOTProtocolWith, PrimeOrderGroupFamily.kdfPadsProb,
    PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins, realTransferWords, realTransferWordsDet,
    realTransferCiphertext, OracleComp.replicate_succ, OracleComp.replicate_zero, pmf_norm,
    Prod.map, id]
  refine congrArg _ (funext fun p₀ => congrArg _ (funext fun p₁ => congrArg _ (funext fun a =>
    congrArg _ (funext fun r₀ => congrArg _ (funext fun s₀ => congrArg _ (funext fun r₁ =>
      congrArg _ (funext fun s₁ => congrArg _ (funext fun b => congrArg PMF.pure ?_))))))))
  cases σ <;> exact Prod.ext (Prod.ext (congrArg (fun l => encProd encBits (encList encBits)
    ([], l)) ((List.append_nil _).trans (finRange_two_filterMap_eq 1 _))) rfl) rfl

/-- Convert a list of receiver OT outputs into the indexed `Fin k → OTOut (List Bool) s` family. -/
private def otAnsOfList (k : ℕ) (ys : List (List Bool)) (s : Fin 2) (t : Fin k) :
    OTOut (List Bool) s :=
  Fin.cases (motive := fun s => OTOut (List Bool) s) () (fun _ => ys.getD t.val []) s

private theorem otAnsOfList_cons_deliver (k : ℕ) (ans : (s : Fin 2) → OTOut (List Bool) s)
    (ys : List (List Bool)) (s : Fin 2) (hs : (Function.Embedding.refl (Fin 2)) s = s) :
    Fin.cons (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) ans s s hs)
      (otAnsOfList k ys s) = otAnsOfList (k + 1) (List.cons (α := List Bool) (ans 1) ys) s := by
  funext t
  refine Fin.cases ?_ (fun _ => ?_) t <;> fin_cases s <;> rfl

/-- State after delivering one `otSpec` oracle answer along `seqOTSteps`. -/
private abbrev SeqOTTailState (State : Fin 2 → Type) (s : Fin 2) : Type :=
  State s ×
    (Round.oracle (spec := otSpec (List Bool)) () (Function.Embedding.refl (Fin 2))).Received s

private theorem list_ofFn_otAnsOfList {k : ℕ} {ys : List (List Bool)} (hy : ys.length = k) :
    List.ofFn (batchOTAnswerOfRounds 1 (otAnsOfList k ys 1)) = ys := by
  change List.ofFn (fun t : Fin k => ys.getD t.val []) = ys
  exact List.ext_getElem (List.length_ofFn.trans hy.symm) fun t _ h₂ => by
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂,
      Option.getD_some]

/-- Prepending one transfer's coins and received messages to a `seqBatchOTSchedule` tail conses
the transfer's coin word and prepends its received words at party `i`. -/
private theorem subCoins_receivedWords_cons {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂}
    {Coins₂ : Fin 2 → Type} (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) (k : ℕ)
    (v : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
      PartyView (OTIn (List Bool)) Coins₂ sc₂ s.val)
    (tailCoins : Schedule.SubCoins (fun _ => Coins₂) (seqBatchOTSchedule k (List Bool)) i.val)
    (tailRecv : Schedule.Received
      (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k (List Bool))) i.val) :
    Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule (k + 1) (List Bool))
        (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun s => (v s).coins) i,
          tailCoins) =
      ec i.val (v ⟨i.val, mem_subCoalition.2 i.property⟩).coins ::
        Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) tailCoins ∧
    Schedule.receivedWords _ (seqBatchOTMessageEncodings e (k + 1))
        (Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I sc₂
            (fun s => (v s).received) i)
          tailRecv) =
      Schedule.receivedWords sc₂ e (v ⟨i.val, mem_subCoalition.2 i.property⟩).received ++
        Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) tailRecv :=
  ⟨by
     change _ ++ _ = _
     rw [finRange_two_filterMap_eq i.val]
     rfl,
   (Schedule.receivedWords_append _ _ _ _ _).trans
     (congrArg (· ++ _) (Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
       I i i.val rfl sc₂ e (fun s => (v s).received)))⟩

/-- Running `kernelProg (otWorld (List Bool)) (fun _ => S₂)` on `seqOTSteps k` and extracting party
`i`'s coin and received words plus all outputs equals mapping a per-transfer word sampler `simStep`
over `List.finRange k` with the ideal OT answers. -/
private theorem eval_words_kernelProg_seqOTSteps {Out : Fin 2 → Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ (OTIn (List Bool)) Coins₂ (OTOut (List Bool)) J)
    (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) :
    (k : ℕ) → {State : Fin 2 → Type} →
    (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s) →
    (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s) →
    (st : (s : Fin 2) → State s) →
    (simStep : Fin k → ProbComp (List Bool × List (List Bool))) →
    (∀ t, ProbComp.eval ((fun v => transferWords e ec i.val
          (v ⟨i.val, mem_subCoalition.2 i.property⟩)) <$>
        S₂ (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s.val (st s.val))
          (fun s => otOutputs (fun r => query t r (st r)) s.val)) =
      ProbComp.eval (simStep t)) →
    ProbComp.eval ((fun res =>
          ((Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) (res.1 i).1,
            Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) (res.1 i).2),
           res.2)) <$>
        kernelProg (fun op J q => idealJoint (otWorld (List Bool) op) J (S₂ J) q) I
          (seqOTSteps k query output) st) =
      ProbComp.eval ((fun ws =>
          ((ws.map Prod.fst, (ws.map Prod.snd).flatten),
           fun s => output s (st s) (otAnsOfList k
             ((List.finRange k).map fun t => (otOutputs (fun r => query t r (st r)) 1 : List Bool))
             s))) <$>
        (List.finRange k).mapM simStep)
  | 0, _, _, output, st, _, _ => by
    simp only [seqOTSteps, kernelProg, List.finRange_zero, List.mapM_nil, pmf_norm]
    exact congrArg PMF.pure (Prod.ext rfl (funext fun s => congrArg (output s (st s))
      (funext fun t => t.elim0)))
  | k + 1, State, query, output, st, simStep, hsim => by
    have ih := eval_words_kernelProg_seqOTSteps S₂ e ec I i k (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1)
      (fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) (otOutputs fun r => query 0 r (st r)) s))
      (fun t => simStep t.succ) (fun t => hsim t.succ)
    simp only [seqOTSteps, kernelProg, eval_idealJoint, otWorld, otFunctionality,
      Functionality.ofDeterministic, List.finRange_succ, List.mapM_cons, List.mapM_map, pmf_norm]
    have h0 := hsim 0
    simp only [ProbComp.eval_map] at h0
    rw [← h0, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    have h := congrArg (PMF.map fun p : (List (List Bool) × List (List Bool)) ×
        ((s : Fin 2) → Out s) =>
      ((ec i.val (v ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: p.1.1,
        Schedule.receivedWords sc₂ e (v ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ p.1.2),
       p.2)) ih
    simp only [ProbComp.eval_map, PMF.map_comp] at h ⊢
    refine Eq.trans ?_ (h.trans (congrArg (PMF.map · _) (funext fun rest =>
      Prod.ext rfl (funext fun s => congrArg (output s (st s)) ?_))))
    · refine congrArg (PMF.map · _) (funext fun rest =>
        let h := subCoins_receivedWords_cons e ec I i k v (rest.1 i).1 (rest.1 i).2
        Prod.ext (Prod.ext h.1 h.2) rfl)
    · refine (otAnsOfList_cons_deliver k _ _ s rfl).trans
        (congrArg (fun l => otAnsOfList (k + 1) l s) ?_)
      let f : Fin (k + 1) → List Bool := fun t => otOutputs (fun r => query t r (st r)) 1
      exact (List.map_cons (f := f) .. |>.trans (congrArg (f 0 :: ·) (List.map_map ..))).symm

/-- Semantic projection of a `Composition.RoundChallenge`: retains its operation, corrupted
coalition, and query tuple, and evaluates its guessing program to a distribution (`Game`). -/
private noncomputable def RoundChallenge.eval {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (c : RoundChallenge sc₂ Coins₂) :
    Σ op : spec₁.Op, Σ J : Finset (Fin (spec₁.arity op)),
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) ×
      (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s) → Game) :=
  ⟨c.op, c.coalition, c.query, fun r => ProbComp.eval (c.guess r)⟩

/-- Extensionality for evaluated `otSpec (List Bool)` `RoundChallenge` payloads across equal
coalitions and queries. -/
private theorem roundChallenge_eval_eq {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂}
    {Coins₂ : Fin 2 → Type} {J₁ J₂ : Finset (Fin 2)}
    {q₁ q₂ : (s : Fin 2) → OTIn (List Bool) s}
    {g₁ : ((s : J₁) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → Game}
    {g₂ : ((s : J₂) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → Game}
    (hJ : J₁ = J₂) (hq : q₁ = q₂)
    (hg : ∀ r, g₁ (fun s => r.1 ⟨s.val, hJ ▸ s.property⟩, r.2) = g₂ r) :
    (⟨(), J₁, q₁, g₁⟩ : Σ op : (otSpec (List Bool)).Op,
      Σ J : Finset (Fin ((otSpec (List Bool)).arity op)),
        ((s : Fin ((otSpec (List Bool)).arity op)) → (otSpec (List Bool)).Query op s) ×
        (((s : J) → PartyView ((otSpec (List Bool)).Query op) Coins₂ sc₂ s) ×
          ((s : Fin ((otSpec (List Bool)).arity op)) → (otSpec (List Bool)).Answer op s) → Game)) =
      ⟨(), J₂, q₂, g₂⟩ := by
  subst hJ
  subst hq
  refine congrArg (fun g => (⟨(), J₁, q₁, g⟩ : Σ op : (otSpec (List Bool)).Op,
    Σ J : Finset (Fin ((otSpec (List Bool)).arity op)),
      ((s : Fin ((otSpec (List Bool)).arity op)) → (otSpec (List Bool)).Query op s) ×
      (((s : J) → PartyView ((otSpec (List Bool)).Query op) Coins₂ sc₂ s) ×
        ((s : Fin ((otSpec (List Bool)).arity op)) → (otSpec (List Bool)).Answer op s) → Game))) ?_
  funext r
  exact hg r

/-- Combining `otAnsOfList_cons_deliver` with `List.map_map` on `Fin.succ`-shifted index lists. -/
private theorem otAnsOfList_cons_deliver_map_succ (k : ℕ)
    (ans : (s : Fin 2) → OTOut (List Bool) s) (wrap : List (List Bool) → List (List Bool))
    (f : Fin (k + 1) → List Bool) (ts : List (Fin k)) (s : Fin 2) :
    Fin.cons (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) ans s s rfl)
        (otAnsOfList k (wrap (ts.map (fun t => f t.succ))) s) =
      otAnsOfList (k + 1) (ans 1 :: wrap ((ts.map Fin.succ).map f)) s := by
  rw [List.map_map]
  exact otAnsOfList_cons_deliver k ans _ s rfl

/-- Word-level evaluation of `roundEnvProg` over `seqOTSteps k` at cutoff `j`: runs `realStep` on
the first `min j k` transfers, then pauses at transfer `j` (with guessing stage running `simStep`
on the remaining transfers) when `j < k`, or runs `W` directly when `j ≥ k`. -/
private theorem eval_words_roundEnvProg_seqOTSteps {Out : Fin 2 → Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ (OTIn (List Bool)) Coins₂ (OTOut (List Bool)) J)
    (ν : (op : (otSpec (List Bool)).Op) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → OTIn (List Bool) s) →
      ProbComp (((s : J) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
        ((s : Fin 2) → OTOut (List Bool) s)))
    (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) :
    (k : ℕ) → (j : ℕ) → {State : Fin 2 → Type} →
    (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s) →
    (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s) →
    (st : (s : Fin 2) → State s) →
    (D : ((r : I) → Schedule.SubCoins (fun _ => Coins₂) (seqBatchOTSchedule k (List Bool)) r.val ×
        Schedule.Received (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k (List Bool)))
          r.val) × ((s : Fin 2) → Out s) → ProbComp Bool) →
    (W : List (List Bool) × List (List Bool) × ((s : Fin 2) → Out s) → ProbComp Bool) →
    (∀ res, ProbComp.eval (D res) = ProbComp.eval (W
      (Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) (res.1 i).1,
        Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) (res.1 i).2, res.2))) →
    (realStep : Fin k → ProbComp ((List Bool × List (List Bool)) × List Bool)) →
    (∀ t, ProbComp.eval ((fun r => (transferWords e ec i.val
          (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩), (r.2 1 : List Bool))) <$>
        ν () (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s (st s))) =
      ProbComp.eval (realStep t)) →
    (simStep : Fin k → ProbComp (List Bool × List (List Bool))) →
    (∀ t, ProbComp.eval ((fun v => transferWords e ec i.val
          (v ⟨i.val, mem_subCoalition.2 i.property⟩)) <$>
        S₂ (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s.val (st s.val))
          (fun s => otOutputs (fun r => query t r (st r)) s.val)) =
      ProbComp.eval (simStep t)) →
    (ProbComp.eval (roundEnvProg (otWorld (List Bool)) (fun _ => S₂) ν I
        (seqOTSteps k query output) j st D)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (((List.finRange k).take j).mapM realStep)).bind fun pref =>
        if h : j < k then
          PMF.pure (Sum.inr ⟨(), subCoalition (Function.Embedding.refl (Fin 2)) I,
            fun s => query ⟨j, h⟩ s (st s), fun r =>
              ProbComp.eval (do
                let suff ← ((List.finRange k).drop (j + 1)).mapM simStep
                let wj := transferWords e ec i.val (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩)
                let ws := pref.map Prod.fst ++ wj :: suff
                let r1 : List Bool := r.2 1
                let tailYs : List (List Bool) :=
                  ((List.finRange k).drop (j + 1)).map fun t =>
                    otOutputs (fun s => query t s (st s)) 1
                let ys : List (List Bool) := pref.map Prod.snd ++ r1 :: tailYs
                W (ws.map Prod.fst, (ws.map Prod.snd).flatten,
                  fun s => output s (st s) (otAnsOfList k ys s)))⟩)
        else
          (ProbComp.eval (W ((pref.map Prod.fst).map Prod.fst,
            ((pref.map Prod.fst).map Prod.snd).flatten,
            fun s => output s (st s) (otAnsOfList k (pref.map Prod.snd) s)))).map Sum.inl
  | 0, _, _, _, output, st, D, W, hW, _, _, _, _ => by
    simp only [seqOTSteps, roundEnvProg, List.finRange_zero, List.take_nil, List.mapM_nil,
      Nat.not_lt_zero, ↓reduceDIte, pmf_norm, hW]
    congr 3
    exact Prod.ext rfl (Prod.ext rfl (funext fun s => congrArg _ (funext fun t => t.elim0)))
  | k + 1, 0, State, query, output, st, D, W, hW, _, _, simStep, hsim => by
    simp only [seqOTSteps, roundEnvProg, List.take_zero, List.mapM_nil, Nat.zero_lt_succ,
      ↓reduceDIte, List.finRange_succ, List.drop_succ_cons, List.drop_zero, List.mapM_map,
      List.map_nil, List.nil_append, Function.comp_def, pmf_norm, RoundChallenge.eval, Sum.map_inr]
    refine congrArg PMF.pure (congrArg Sum.inr (roundChallenge_eval_eq rfl rfl fun r => ?_))
    have hk := eval_words_kernelProg_seqOTSteps S₂ e ec I i k (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1) (fun s st a => output s st.1 (Fin.cons (st.2 s rfl) a))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) r.2 s)) (fun t => simStep t.succ) (fun t => hsim t.succ)
    have hbind := congrArg (PMF.bind · fun p => ProbComp.eval (W
      (ec i.val (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: p.1.1,
        Schedule.receivedWords sc₂ e (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ p.1.2,
        p.2))) hk
    simp only [roundDistinguisher, List.map_cons, List.flatten_cons, transferWords, pmf_norm, hW]
      at hbind ⊢
    refine (congrArg (PMF.bind _) (funext fun res => by
      have ⟨hc, hr⟩ := subCoins_receivedWords_cons e ec I i k r.1 (res.1 i).1 (res.1 i).2
      rw [hc, hr])).trans (hbind.trans (congrArg (PMF.bind _) (funext fun suff =>
      congrArg (fun out => ProbComp.eval (W (_, _, out))) (funext fun s =>
        congrArg (output s (st s)) (otAnsOfList_cons_deliver_map_succ k r.2 id
          (fun t => otOutputs (fun r => query t r (st r)) 1) (List.finRange k) s)))))
  | k + 1, j + 1, State, query, output, st, D, W, hW, realStep, hreal, simStep, hsim => by
    simp only [seqOTSteps, roundEnvProg, List.finRange_succ, List.take_succ_cons, ← List.map_take,
      List.mapM_cons, List.mapM_map, Function.comp_def, pmf_norm]
    rw [← (ProbComp.eval_map ..).symm.trans (hreal 0), PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r0 => ?_)
    refine (eval_words_roundEnvProg_seqOTSteps S₂ ν e ec I i k j (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1) (fun s st a => output s st.1 (Fin.cons (st.2 s rfl) a))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) r0.2 s)) _
      (fun (cs, rs, out) => W (ec i.val (r0.1 ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: cs,
        Schedule.receivedWords sc₂ e (r0.1 ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ rs,
        out))
      (fun res => (hW _).trans (by
        have ⟨hc, hr⟩ := subCoins_receivedWords_cons e ec I i k r0.1 (res.1 i).1 (res.1 i).2
        rw [hc, hr]))
      (fun t => realStep t.succ) (fun t => hreal t.succ)
      (fun t => simStep t.succ) (fun t => hsim t.succ)).trans
      (congrArg (PMF.bind _) (funext fun pref => ?_))
    by_cases hlt : j < k
    · simp only [hlt, Nat.succ_lt_succ_iff, ↓reduceDIte, List.drop_succ_cons, ← List.map_drop,
        List.mapM_map, List.map_cons, List.cons_append, List.flatten_cons, Function.comp_def,
        transferWords, ProbComp.eval_bind]
      exact congrArg PMF.pure (congrArg Sum.inr (roundChallenge_eval_eq rfl rfl fun r =>
        congrArg (PMF.bind _) (funext fun suff =>
          congrArg (fun out => ProbComp.eval (W (_, _, out))) (funext fun s =>
            congrArg (output s (st s)) (otAnsOfList_cons_deliver_map_succ k r0.2
              (fun l => pref.map Prod.snd ++ List.cons (α := List Bool) (r.2 1) l)
              (fun t => otOutputs (fun s => query t s (st s)) 1)
              ((List.finRange k).drop (j + 1)) s)))))
    · simp only [hlt, Nat.succ_lt_succ_iff, ↓reduceDIte, List.map_cons, List.flatten_cons,
        transferWords]
      exact congrArg (PMF.map Sum.inl) (congrArg (fun out => ProbComp.eval (W (_, _, out)))
        (funext fun s => congrArg (output s (st s)) (otAnsOfList_cons_deliver k r0.2 _ s rfl)))

/-- Saved state between the choosing and guessing stages of `kdfDDHDrawnTransferRoundEnv`. -/
private structure KDFDDHTransferState where
  envState : List Bool
  evaluatorInput : List Bool
  msgFn : List Bool
  msgLabels : List (List Bool)
  msgDecInfo : List Bool
  earlierCoins : List (List Bool)
  earlierReceived : List (List Bool)
  earlierOutputs : List (List Bool)
  laterItems : List (Bool × List Bool)

private dec_structure encKDFDDHTransferState kdfDDHTransferStateDecoder :
    KDFDDHTransferState where
  envState : Decoder.bits,
  evaluatorInput : Decoder.bits,
  msgFn : Decoder.bits,
  msgLabels : (Decoder.list Decoder.bits),
  msgDecInfo : Decoder.bits,
  earlierCoins : (Decoder.list Decoder.bits),
  earlierReceived : (Decoder.list Decoder.bits),
  earlierOutputs : (Decoder.list Decoder.bits),
  laterItems : (Decoder.list (Decoder.pair Decoder.bool Decoder.bits))

/-- Format a corrupted receiver's `MaskedOTDDHProbReceiverViewWords` into `(coinsWord, recvWords)`
matching `transferWords (otMsgEnc F d) (otCoinsEnc F d) 1`. -/
private noncomputable def drawnChallengeTransferWords (w : MaskedOTDDHProbReceiverViewWords) :
    List Bool × List (List Bool) :=
  (encProd encBits (encList encBits) ([], [w.padView.coinBits]),
    [w.padView.firstMessage,
      encProd (encProd encBits encBits) (encProd encBits encBits)
        ((w.padView.ephemeral₀, w.padView.body₀), (w.padView.ephemeral₁, w.padView.body₁)),
      encProd encBits encBits (w.masked₀, w.masked₁)])

private theorem drawnChallengeTransferWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → MaskedOTDDHProbReceiverViewWords}
    (hw : ComputableInPolyTime w enc encMaskedOTDDHProbReceiverViewWords) :
    ComputableInPolyTime (fun a => drawnChallengeTransferWords (w a)) enc encTransferWords := by
  realize_ppt [drawnChallengeTransferWords]

private theorem drawnChallengeTransferWords_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (v : PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) 1) :
    drawnChallengeTransferWords (F.maskedOTDDHProbReceiverViewWords encBits d v) =
      transferWords (otMsgEnc F d) (otCoinsEnc F d) 1 v := by
  refine Prod.ext ?_ rfl
  change _ = encProd encBits (encList encBits) ([], _ ++ [])
  rw [finRange_two_filterMap_eq 1]
  rfl

/-- Assemble the 5-tuple input to the factored `Z.guess` program `W` from the evaluator's message,
transfer coin/received words, and decoded output word. -/
private noncomputable def drawnPlainGuessInput (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (envState x₁ msgFn : List Bool) (msgLabels : List (List Bool)) (msgDecInfo : List Bool)
    (coinsWords recvWords : List (List Bool)) (out : List Bool) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  (n, d, envState,
    encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
      encPlainViewWords ⟨x₁,
        encProd encBits (encList encBits)
          ([], [encProd encBits (encList encBits) ([], coinsWords)]),
        encMessage ⟨msgFn, msgLabels, msgDecInfo⟩ :: recvWords⟩,
    encPi encBits fun _ : Fin 2 => out)

private theorem drawnPlainGuessInput_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {F : PrimeOrderGroupFamily}
    {n : γ → ℕ} {d : γ → F.Desc} {envState x₁ msgFn : γ → List Bool}
    {msgLabels : γ → List (List Bool)} {msgDecInfo : γ → List Bool}
    {coinsWords recvWords : γ → List (List Bool)} {out : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (henv : ComputableInPolyTime envState enc encBits)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) (hfn : ComputableInPolyTime msgFn enc encBits)
    (hlabels : ComputableInPolyTime msgLabels enc (encList encBits))
    (hdec : ComputableInPolyTime msgDecInfo enc encBits)
    (hcoins : ComputableInPolyTime coinsWords enc (encList encBits))
    (hrecv : ComputableInPolyTime recvWords enc (encList encBits))
    (hout : ComputableInPolyTime out enc encBits) :
    ComputableInPolyTime (fun a => drawnPlainGuessInput F (n a) (d a) (envState a) (x₁ a) (msgFn a)
      (msgLabels a) (msgDecInfo a) (coinsWords a) (recvWords a) (out a))
      enc (encGuessInputFields F.ddhOTEncoding) := by
  have := @encMessage_mk_polyTime
  have := @encPlainViewWords_mk_polyTime
  have hvw : ComputableInPolyTime
      (fun a => encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
        encPlainViewWords ⟨x₁ a,
          encProd encBits (encList encBits)
            ([], [encProd encBits (encList encBits) ([], coinsWords a)]),
          encMessage ⟨msgFn a, msgLabels a, msgDecInfo a⟩ :: recvWords a⟩) enc encBits :=
    (ComputableInPolyTime.pi fun _ => by realize_ppt).encoding_comp
  have houtP := encConstFin2_polyTime hout
  realize_ppt [drawnPlainGuessInput]

/-- Garbler labels and per-transfer offer pairs built from `g` and both parties' input bits. -/
private def drawnTransferOffers (g : Scheme.Garbled) (N glen k : ℕ) (x₀ x₁ : List Bool) :
    List (List Bool) × List ((List Bool × List Bool) × Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun t =>
     ((projectiveToken g.encInfo N (glen + t) false,
       projectiveToken g.encInfo N (glen + t) true), x₁.getD t false))

private theorem drawnTransferOffers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Scheme.Garbled} {N glen k : γ → ℕ} {x₀ x₁ : γ → List Bool}
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hx₀ : ComputableInPolyTime x₀ enc encBits) (hx₁ : ComputableInPolyTime x₁ enc encBits) :
    ComputableInPolyTime (fun a => drawnTransferOffers (g a) (N a) (glen a) (k a) (x₀ a) (x₁ a))
      enc (encProd (encList encBits) (encList (encProd (encProd encBits encBits) encBool))) := by
  have hproj : ComputableInPolyTime
      (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
      (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
    polytime [projectiveToken]
  realize_ppt [drawnTransferOffers]

/-- `drawnTransferOffers` on `List.ofFn` inputs yields `(garblerMessage ...).labels` and the
indexed `garblerOffer` pairs. -/
private theorem drawnTransferOffers_ofFn (n : ℕ) (c : Params Gs) (x₀ : BitString c.garblerLen)
    (x₁ : BitString c.evaluatorLen) (gCoins : List Bool) :
    drawnTransferOffers (Gs.gb n c.fn gCoins) (Gs.inLen c.fn) c.garblerLen c.evaluatorLen
      (List.ofFn x₀) (List.ofFn x₁) =
      ((garblerMessage Gs n c x₀ gCoins).labels,
        (List.finRange c.evaluatorLen).map fun t =>
          ((garblerOffer Gs n c gCoins t false, garblerOffer Gs n c gCoins t true), x₁ t)) := by
  refine Prod.ext (List.ext_getElem (by simp [drawnTransferOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [drawnTransferOffers] using h₁
      simp [drawnTransferOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (List.ext_getElem (by simp [drawnTransferOffers]) fun t h₁ _ => by
      have ht : t < c.evaluatorLen := by simpa [drawnTransferOffers] using h₁
      simp [drawnTransferOffers, garblerOffer, List.getD_eq_getElem?_getD, ht])

/-- Assemble the paused `MaskedOTChallengeChoice` at index `idx` from earlier transfer results. -/
private noncomputable def drawnTransferPause (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (offers : List ((List Bool × List Bool) × Bool))
    (pref : List ((List Bool × List (List Bool)) × List Bool)) (idx : ℕ) :
    MaskedOTChallengeChoice :=
  let ((m₀, m₁), σ) := offers.getD idx (([], []), false)
  let laterItems := (offers.drop (idx + 1)).map fun ((a₀, a₁), b) =>
    (b, if b then a₁ else a₀)
  let st : KDFDDHTransferState :=
    ⟨envState, x₁, g.fn, msgLabels, g.decInfo, (pref.map Prod.fst).map Prod.fst,
      ((pref.map Prod.fst).map Prod.snd).flatten, pref.map Prod.snd, laterItems⟩
  ⟨false, true, m₀, m₁, σ, encKDFDDHTransferState st⟩

private theorem drawnTransferPause_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {envState x₁ : γ → List Bool} {g : γ → Scheme.Garbled}
    {msgLabels : γ → List (List Bool)} {offers : γ → List ((List Bool × List Bool) × Bool)}
    {pref : γ → List ((List Bool × List (List Bool)) × List Bool)} {idx : γ → ℕ}
    (henv : ComputableInPolyTime envState enc encBits) (hx₁ : ComputableInPolyTime x₁ enc encBits)
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hlabels : ComputableInPolyTime msgLabels enc (encList encBits))
    (hoffers : ComputableInPolyTime offers enc
      (encList (encProd (encProd encBits encBits) encBool)))
    (hpref : ComputableInPolyTime pref enc (encList (encProd encTransferWords encBits)))
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun a => drawnTransferPause (envState a) (x₁ a) (g a) (msgLabels a)
      (offers a) (pref a) (idx a)) enc encMaskedOTChallengeChoice := by
  have := @encKDFDDHTransferState_mk_polyTime
  have := @encMaskedOTChallengeChoice_mk_polyTime
  realize_ppt [drawnTransferPause]

/-- Assemble the final `W` input when `idx ≥ (c n).evaluatorLen` (no challenged transfer). -/
private noncomputable def drawnTransferFinish (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (pref : List ((List Bool × List (List Bool)) × List Bool)) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  let y := (Gs.decode g.decInfo (Gs.evalGarbled g.fn
    (msgLabels ++ pref.map Prod.snd).flatten)).getD []
  drawnPlainGuessInput F n d envState x₁ g.fn msgLabels g.decInfo
    ((pref.map Prod.fst).map Prod.fst) (((pref.map Prod.fst).map Prod.snd).flatten) y

private theorem drawnTransferFinish_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {F : PrimeOrderGroupFamily} {n : γ → ℕ} {d : γ → F.Desc} {envState x₁ : γ → List Bool}
    {g : γ → Scheme.Garbled} {msgLabels : γ → List (List Bool)}
    {pref : γ → List ((List Bool × List (List Bool)) × List Bool)}
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (henv : ComputableInPolyTime envState enc encBits) (hx₁ : ComputableInPolyTime x₁ enc encBits)
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hlabels : ComputableInPolyTime msgLabels enc (encList encBits))
    (hpref : ComputableInPolyTime pref enc (encList (encProd encTransferWords encBits))) :
    ComputableInPolyTime (fun a => drawnTransferFinish Gs F (n a) (d a) (envState a) (x₁ a) (g a)
      (msgLabels a) (pref a)) enc (encGuessInputFields F.ddhOTEncoding) := by
  refine drawnPlainGuessInput_polyTime hn hd henv hx₁ (Scheme.encGarbled_fn_polyTime hg) hlabels
    (Scheme.encGarbled_decInfo_polyTime hg) (by realize_ppt) (by realize_ppt) ?_
  exact ComputableInPolyTime.optionGetDWithInput (hdecode.comp
    ((Scheme.encGarbled_decInfo_polyTime hg).prod (hevalGarbled.comp
      ((Scheme.encGarbled_fn_polyTime hg).prod (by realize_ppt))))) (.const [])

/-- Pre-transfer state bundled between sampling garbler coins and traversing earlier transfers. -/
private structure DrawnTransferPre (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  idx : ℕ
  envState : List Bool
  evaluatorInput : List Bool
  garbled : Scheme.Garbled
  msgAndOffers : List (List Bool) × List ((List Bool × List Bool) × Bool)

private enc_structure encDrawnTransferPre (F : PrimeOrderGroupFamily) :
    DrawnTransferPre F where
  secParam : encUnary, desc : F.encDesc, idx : encUnary, envState : encBits,
  evaluatorInput : encBits, garbled : Scheme.encGarbled,
  msgAndOffers : (encProd (encList encBits) (encList (encProd (encProd encBits encBits) encBool)))

private theorem drawnTransferPause_coalition (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (offers : List ((List Bool × List Bool) × Bool))
    (pref : List ((List Bool × List (List Bool)) × List Bool)) (idx : ℕ) :
    (drawnTransferPause envState x₁ g msgLabels offers pref idx).coalition = {1} :=
  (MaskedOTChallengeChoice.coalition_eq_receiver_iff _).mpr ⟨rfl, rfl⟩

/-- `drawnTransferPause` queries the `idx`-th `(offer, choiceBit)` entry of `offers`. -/
private theorem drawnTransferPause_query {envState x₁ : List Bool} {g : Scheme.Garbled}
    {msgLabels : List (List Bool)} {k : ℕ} {f : Fin k → (List Bool × List Bool) × Bool}
    {pref : List ((List Bool × List (List Bool)) × List Bool)} {idx : ℕ} (hidx : idx < k) :
    (drawnTransferPause envState x₁ g msgLabels ((List.finRange k).map f) pref idx).query =
      Fin.cases (motive := fun s => OTIn (List Bool) s) (f ⟨idx, hidx⟩).1
        (fun _ => (f ⟨idx, hidx⟩).2) := by
  have hlen : idx < ((List.finRange k).map f).length := by simpa using hidx
  funext s
  fin_cases s <;>
    simp only [drawnTransferPause, MaskedOTChallengeChoice.query, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, List.getElem_finRange] <;>
    rfl

/-- Draw a fair `width`-bit index and cap it at `k` so the result is polynomial-time in unary. -/
private noncomputable def sampleCappedIndex (k width : ℕ) : ProbComp ℕ :=
  min k <$> ProbComp.sampleBinaryNat width

private theorem isPPTOn_sampleCappedIndex :
    IsPPTOn (encProd encUnary encUnary) encUnary (fun p : ℕ × ℕ => sampleCappedIndex p.1 p.2) :=
  (isPPTOn_sampleBinaryNat.preprocess (by polytime)).map_with (by polytime)

namespace DrawnTransfer.Internal

/-- Environment-independent choosing-stage prefix for `kdfDDHDrawnTransferEnv`: returns
`.inl fin` when `idx ≥ (c n).evaluatorLen` and `.inr ch` when a transfer round is paused. -/
noncomputable def drawnTransferChallengeStep (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (L : ℕ → ℕ) (n : ℕ) (d : F.Desc) (inp : Fin 2 → List Bool) (envState : List Bool) :
    ProbComp ((ℕ × F.Desc × List Bool × List Bool × List Bool) ⊕ MaskedOTChallengeChoice) := do
  let idx ← sampleCappedIndex (c n).evaluatorLen (L n)
  let gCoins ← BitString.sampleList (Gs.coins n (c n).fn)
  let g := Gs.gb n (c n).fn gCoins
  let (msgLabels, offers) :=
    drawnTransferOffers g (Gs.inLen (c n).fn) (c n).garblerLen (c n).evaluatorLen (inp 0) (inp 1)
  let pref ← (offers.take idx).mapM (realTransferWords F H n d)
  if idx < (c n).evaluatorLen then
    return Sum.inr (drawnTransferPause envState (inp 1) g msgLabels offers pref idx)
  else
    return Sum.inl (drawnTransferFinish Gs F n d envState (inp 1) g msgLabels pref)

/-- Any paused challenge produced by `drawnTransferChallengeStep` corrupts only `{1}`. -/
theorem mem_support_drawnTransferChallengeStep_inr {Gs : Scheme Fn} {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs} {L : ℕ → ℕ} {n : ℕ} {d : F.Desc}
    {inp : Fin 2 → List Bool} {envState : List Bool} {ch : MaskedOTChallengeChoice}
    (hmem : Sum.inr ch ∈
      (ProbComp.eval (drawnTransferChallengeStep Gs F H c L n d inp envState)).support) :
    ch.corruptSender = false ∧ ch.corruptReceiver = true := by
  simp only [drawnTransferChallengeStep, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨idx, _, gCoins, _, pref, _, hres⟩
  by_cases hlt : idx < (c n).evaluatorLen
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    obtain rfl := Sum.inr.inj hres.symm
    exact ⟨rfl, rfl⟩
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hres

/-- Uniform strict-PPT certificate for `drawnTransferChallengeStep`. -/
theorem isPPTOn_drawnTransferChallengeStep {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {L : ℕ → ℕ} (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPTOn
      (encProd (encProd encUnary F.encDesc) (encProd (encPi (Index := Fin 2) encBits) encBits))
      (encSum (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encMaskedOTChallengeChoice)
      (fun p => drawnTransferChallengeStep Gs F H c L p.1.1 p.1.2 p.2.1 p.2.2) := by
  let encIn :=
    encProd (encProd encUnary F.encDesc) (encProd (encPi (Index := Fin 2) encBits) encBits)
  have hk {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
      (hn : ComputableInPolyTime n enc encUnary) :=
    encParams_evaluatorLen_polyTime (hc.comp hn) hinLen
  have hdraw {γ : Type} {enc : γ ↪ List Bool} {k width : γ → ℕ}
      (hk' : ComputableInPolyTime k enc encUnary)
      (hw : ComputableInPolyTime width enc encUnary) :=
    isPPTOn_sampleCappedIndex.preprocess (hk'.prod hw)
  have hpre : IsPPTOn encIn (encDrawnTransferPre F) (fun p => do
      let idx ← sampleCappedIndex (c p.1.1).evaluatorLen (L p.1.1)
      let gCoins ← BitString.sampleList (Gs.coins p.1.1 (c p.1.1).fn)
      let g := Gs.gb p.1.1 (c p.1.1).fn gCoins
      return ⟨p.1.1, p.1.2, idx, p.2.2, p.2.1 1, g,
        drawnTransferOffers g (Gs.inLen (c p.1.1).fn) (c p.1.1).garblerLen
          (c p.1.1).evaluatorLen (p.2.1 0) (p.2.1 1)⟩) := by
    have hmo {γ : Type} {enc : γ ↪ List Bool} {g : γ → Scheme.Garbled} {n : γ → ℕ}
        {x₀ x₁ : γ → List Bool} (hg : ComputableInPolyTime g enc Scheme.encGarbled)
        (hn : ComputableInPolyTime n enc encUnary)
        (hx₀ : ComputableInPolyTime x₀ enc encBits)
        (hx₁ : ComputableInPolyTime x₁ enc encBits) :=
      drawnTransferOffers_polyTime hg (hinLen.comp (encParams_fn_polyTime (hc.comp hn)))
        (encParams_garblerLen_polyTime (hc.comp hn)) (hk hn) hx₀ hx₁
    have := @encDrawnTransferPre_mk_polyTime
    have := @encParams_fn_polyTime
    realize_ppt
  let hstep := (isPPTOn_realTransferWords F hH).preprocess
    (((encDrawnTransferPre_secParam_polyTime F (.fst _ _)).prod
      (encDrawnTransferPre_desc_polyTime F (.fst _ _))).prod (.snd _ _))
  let htake := (ComputableInPolyTime.takeUnary (encProd (encProd encBits encBits) encBool)).comp
    (((ComputableInPolyTime.snd _ _).comp (encDrawnTransferPre_msgAndOffers_polyTime F .id')).prod
      (encDrawnTransferPre_idx_polyTime F .id'))
  let hpref := hstep.mapMWith (program := fun s => realTransferWords F H s.secParam s.desc) htake
  let pS := ComputableInPolyTime.fst (encDrawnTransferPre F)
    (encList (encProd encTransferWords encBits))
  let pP := ComputableInPolyTime.snd (encDrawnTransferPre F)
    (encList (encProd encTransferWords encBits))
  let hmo := encDrawnTransferPre_msgAndOffers_polyTime F pS
  let hcond := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (encDrawnTransferPre_idx_polyTime F pS))
    (ComputableInPolyTime.unary_to_binary.comp (hk (encDrawnTransferPre_secParam_polyTime F pS)))
  let encT := encGuessInputFields (kdfDDHProbEncoding Gs F H c)
  let hpaused := (ComputableInPolyTime.sumInr encT encMaskedOTChallengeChoice).comp
    (drawnTransferPause_polyTime (encDrawnTransferPre_envState_polyTime F pS)
      (encDrawnTransferPre_evaluatorInput_polyTime F pS) (encDrawnTransferPre_garbled_polyTime F pS)
      ((ComputableInPolyTime.fst _ _).comp hmo) ((ComputableInPolyTime.snd _ _).comp hmo) pP
      (encDrawnTransferPre_idx_polyTime F pS))
  let hfin := (ComputableInPolyTime.sumInl encT encMaskedOTChallengeChoice).comp
    (drawnTransferFinish_polyTime hevalGarbled hdecode (encDrawnTransferPre_secParam_polyTime F pS)
      (encDrawnTransferPre_desc_polyTime F pS) (encDrawnTransferPre_envState_polyTime F pS)
      (encDrawnTransferPre_evaluatorInput_polyTime F pS) (encDrawnTransferPre_garbled_polyTime F pS)
      ((ComputableInPolyTime.fst _ _).comp hmo) pP)
  refine (hpre.bind (hpref.bind_pair
    (IsPPTOn.ite hcond hpaused.isPPTOn hfin.isPPTOn))).congr fun p => by
    simp only [drawnTransferChallengeStep, pmf_norm]

/-- Post-challenge suffix simulator finishing a paused `drawnTransferChallengeStep` into `W`'s
5-tuple input. -/
noncomputable def finishPausedDrawnTransfer (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (stWord : List Bool) (rvw : MaskedOTDDHProbReceiverViewWords) (midOut : List Bool) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) := do
  let st := kdfDDHTransferStateDecoder.decode stWord
  let suff ← st.laterItems.mapM (evaluatorTransferWords F H msgLen n d)
  let w := drawnChallengeTransferWords rvw
  let allCoins := st.earlierCoins ++ w.1 :: suff.map Prod.fst
  let allReceived := st.earlierReceived ++ w.2 ++ (suff.map Prod.snd).flatten
  let allOutputs := st.earlierOutputs ++ midOut :: st.laterItems.map Prod.snd
  let out := (Gs.decode st.msgDecInfo (Gs.evalGarbled st.msgFn
    (st.msgLabels ++ allOutputs).flatten)).getD []
  return drawnPlainGuessInput F n d st.envState st.evaluatorInput st.msgFn st.msgLabels
    st.msgDecInfo allCoins allReceived out

/-- Uniform strict-PPT certificate for `finishPausedDrawnTransfer`. -/
theorem isPPTOn_finishPausedDrawnTransfer {γ : Type} {enc : γ ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {n : γ → ℕ} {d : γ → F.Desc} {stWord : γ → List Bool}
    {rvw : γ → MaskedOTDDHProbReceiverViewWords} {midOut : γ → List Bool}
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hst : ComputableInPolyTime stWord enc encBits)
    (hrvw : ComputableInPolyTime rvw enc encMaskedOTDDHProbReceiverViewWords)
    (hmid : ComputableInPolyTime midOut enc encBits) : IsPPTOn enc
      (encGuessInputFields F.ddhOTEncoding)
      (fun a => finishPausedDrawnTransfer Gs F H msgLen (n a) (d a) (stWord a) (rvw a)
        (midOut a)) := by
  have hdecSt := kdfDDHTransferStateDecoder.computableInPolyTime.comp hst
  have hsim := (isPPTOn_evaluatorTransferWords F hH hmsgLen).preprocess
    (((hn.comp (.fst _ _)).prod (hd.comp (.fst _ _))).prod (.snd _ _))
  have := @drawnChallengeTransferWords_polyTime
  have := @drawnPlainGuessInput_polyTime
  realize_ppt [finishPausedDrawnTransfer]

/-- Factored `F.MaskedOTDDHProbRoundEnv` over `drawnTransferChallengeStep` and
`finishPausedDrawnTransfer`. -/
@[expose] noncomputable def drawnTransferStepRoundEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) :
    F.MaskedOTDDHProbRoundEnv where
  choose n d := do
    let c₁ ← (fun ch => ((fun i : Fin 2 =>
      (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
      ch.state)) <$> Z.choose n d
    let step ← drawnTransferChallengeStep Gs F H c L n d c₁.1 c₁.2
    match step with
    | .inl fin => Sum.inl <$> W fin
    | .inr ch => return Sum.inr ch
  guess n d stWord r :=
    finishPausedDrawnTransfer Gs F H msgLen n d stWord
      (F.maskedOTDDHProbReceiverViewWords encBits d (r.1 ⟨1, Finset.mem_singleton_self 1⟩))
      (r.2 1) >>= W

end DrawnTransfer.Internal

open scoped Cslib.Crypto.PrimeOrderGroupFamily in
/-- `drawnTransferStepRoundEnv` is uniform strict PPT (`MaskedOTDDHProbRoundEnv.IsPPT`). -/
private theorem isPPT_drawnTransferStepRoundEnv {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs} {Z : Environment (kdfDDHProbFamily Gs F H c) {1}} {L : ℕ → ℕ}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    (DrawnTransfer.Internal.drawnTransferStepRoundEnv F H msgLen c Z L W).IsPPT := by
  refine ⟨?_, ?_⟩
  · let encIn := encProd encUnary F.encDesc
    let encMid := encProd encIn
      (encProd (encPi (Index := Fin 2) encBits) encBits)
    have h₁ := isPPTOn_kdfDDHProb_choose hZ
      (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
    have h₂ := (DrawnTransfer.Internal.isPPTOn_drawnTransferChallengeStep hc hinLen hcoins hgb
      hevalGarbled hdecode hH hL).preprocess (.id' (encIn := encMid))
    have hL' : IsPPTOn (encProd encIn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)))
        (encSum encBool encMaskedOTChallengeChoice) (fun q => Sum.inl <$> W q.2) :=
      (hW.preprocess (.snd _ _)).map (ComputableInPolyTime.sumInl _ _)
    have hR' : IsPPTOn (encProd encIn encMaskedOTChallengeChoice)
        (encSum encBool encMaskedOTChallengeChoice) (fun q => pure (Sum.inr q.2)) :=
      ((ComputableInPolyTime.sumInr _ _).comp (.snd _ _)).isPPTOn
    exact ((h₁.bind_pair h₂).bind_pair (IsPPTOn.sumElimSnd hL' hR')).congr fun (_, _) => by
      simp only [DrawnTransfer.Internal.drawnTransferStepRoundEnv, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun step => ?_))
      cases step <;> rfl
  · let encG := F.encMaskedOTDDHProbGuessInput encBits
    have hrvw : ComputableInPolyTime
        (fun y : F.MaskedOTDDHProbGuessInput (List Bool) =>
          F.maskedOTDDHProbReceiverViewWords encBits y.desc y.view)
        encG encMaskedOTDDHProbReceiverViewWords :=
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_view_polyTime F encBits .id').of_enc_eq
        fun _ => rfl
    have hfin := DrawnTransfer.Internal.isPPTOn_finishPausedDrawnTransfer (Gs := Gs)
      hevalGarbled hdecode hH hmsgLen
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_secParam_polyTime F encBits .id')
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_desc_polyTime F encBits .id')
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_state_polyTime F encBits .id')
      hrvw (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_output_polyTime F encBits .id')
    exact (hfin.bind_pair (hW.preprocess (.snd _ _))).congr fun y => by
      simp only [DrawnTransfer.Internal.drawnTransferStepRoundEnv, pmf_norm]
      rfl

/-- Semantic equivalence of `Yao.kdfDDHDrawnTransferEnv` and
`(drawnTransferStepRoundEnv ...).toRoundEnv` under `Sum.map id RoundChallenge.eval`. -/
private theorem eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) =
        W (x.secParam, x.desc, x.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) (n : ℕ) (d : F.Desc) :
    (ProbComp.eval (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L n d)).map
        (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval
        ((DrawnTransfer.Internal.drawnTransferStepRoundEnv F H msgLen c Z L W).toRoundEnv n d)).map
        (Sum.map id RoundChallenge.eval) := by
  simp only [kdfDDHDrawnTransferEnv, kdfDDHTransferEnv, composeSeqBatchOTRoundEnvProg,
    composeRoundEnvProg, DrawnTransfer.Internal.drawnTransferStepRoundEnv,
    DrawnTransfer.Internal.drawnTransferChallengeStep,
    DrawnTransfer.Internal.finishPausedDrawnTransfer,
    sampleCappedIndex, drawnTransferFinish,
    PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.toRoundEnv, pmf_norm]
  rw [eval_pi_two_pure_snd _ (BitString.sampleList (Gs.coins n (c n).fn)) (fun _ => ())]
  simp only [protocol, seqBatchOT, roundEnvProg, Sum.elim_inr, ProbComp.eval_pi_pure, pmf_norm]
  pmf_swap with ch j gCoins
  let msg := garblerMessage Gs n (c n) (ch.inputs 0) gCoins
  let o := garblerOffer Gs n (c n) gCoins
  let st := fun s => transferQuery Gs n (c n) s
    ((ch.inputs s, Fin.cons (α := Coins) gCoins (fun _ => ()) s), Round.deliverMessage msg s)
  have hsub := (subCoalition_refl _).trans (subCoalition_refl ({1} : Finset (Fin 2)))
  have hbit t : (if ch.inputs 1 t then garblerOffer Gs n (c n) gCoins t true else
    garblerOffer Gs n (c n) gCoins t false) = o t (ch.inputs 1 t) := by cases ch.inputs 1 t <;> rfl
  have hq t : otOutputs (fun s => batchOTQueryAt t s (st s)) 1 = o t (ch.inputs 1 t) := hbit t
  rw [show (kdfDDHProbEncoding Gs F H c).input.rep n d 0 (ch.inputs 0) = List.ofFn _ from rfl,
    show (kdfDDHProbEncoding Gs F H c).input.rep n d 1 (ch.inputs 1) = List.ofFn _ from rfl,
    drawnTransferOffers_ofFn n (c n) (ch.inputs 0) (ch.inputs 1) gCoins]
  refine (eval_words_roundEnvProg_seqOTSteps _ _ (otMsgEnc F d) (otCoinsEnc F d) _
    ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ (c n).evaluatorLen j _ _ (st ·, ()) _
    (fun (cs, rs, out) => W (drawnPlainGuessInput F n d ch.state (List.ofFn (ch.inputs 1))
      msg.fn msg.labels msg.decInfo cs rs (evaluatorOutput Gs msg (out 1))))
    (fun res => by
      simp only [roundDistinguisher, kernelProg, drawnPlainGuessInput, pmf_norm]
      rw [hWeq ⟨n, d, ch.state, _, _⟩]
      simp only [PartyEncoding.encCoalition_singleton, PartyEncoding.encAll, encDPi_apply]
      exact congrArg (fun p => ProbComp.eval (W (n, d, ch.state, p))) (Prod.ext
        (congrArg (encPi encBits) (funext fun _ => by
          rw [encView_kdfDDHProbEncoding_singleton]
          simp only [show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true, List.singleton_append,
            List.append_nil, Round.deliverMessage_apply]
          rfl)) (congrArg (encPi encBits) (funext fun i => by fin_cases i <;> rfl))))
    (fun t => realTransferWords F H n d ((o t false, o t true), ch.inputs 1 t))
    (fun _ => eval_transferWords_real_maskedOT_evaluator F H n d hsub _)
    (fun t => evaluatorTransferWords F H msgLen n d (ch.inputs 1 t, o t (ch.inputs 1 t)))
    (fun t => (eval_transferWords_maskedOT_evaluator F H msgLen n d (Sm n d) (S₂ n d) (hSm n d)
      (hS₂ n d) hsub _ _).trans (hq t ▸ rfl))).trans ?_
  rw [← List.map_take, Nat.min_comm, ← List.take_take,
    List.take_of_length_le List.length_finRange.le, List.mapM_map]
  refine PMF.bind_congr_on_support _ _ _ fun pref hpref => ?_
  have hprefLen := ((ProbComp.mem_support_mapM_iff ..).mp hpref).length_eq.symm
  by_cases hlt : j < (c n).evaluatorLen
  · simp only [hlt, Nat.min_eq_left hlt.le, ↓reduceDIte, ↓reduceIte, pmf_norm,
      RoundChallenge.eval, Sum.map_inr]
    refine congrArg (fun x => PMF.pure (Sum.inr x)) (roundChallenge_eval_eq
      (hsub.trans (drawnTransferPause_coalition ..).symm) ((drawnTransferPause_query hlt).trans
      (funext fun s => by fin_cases s <;> rfl)).symm fun r => ?_)
    rw [dite_eq_left (drawnTransferPause_coalition ..)]
    simp only [drawnTransferPause, kdfDDHTransferStateDecoder.decode_enc, ← List.map_drop,
      List.map_map, List.mapM_map, Function.comp_def, hbit, hq, drawnChallengeTransferWords_eq,
      evaluatorOutput, pmf_norm, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, List.append_assoc, msg, garblerMessage]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [list_ofFn_otAnsOfList, List.flatten_append]
    refine Eq.trans ((List.length_append ..).trans (congrArg₂ (· + ·) ((List.length_map ..).trans
      hprefLen) ((List.length_cons ..).trans (congrArg (· + 1) (List.length_map ..))))) ?_
    simpa [hlt.le, Nat.add_assoc, Nat.add_comm 1] using Nat.add_sub_of_le hlt
  · simp only [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt), lt_irrefl, ↓reduceDIte, ↓reduceIte,
      pmf_norm, Sum.map_inl, id_eq, evaluatorOutput, msg, garblerMessage]
    rw [list_ofFn_otAnsOfList (by simp [hprefLen, Nat.le_of_not_lt hlt])]

/-- Type of `RoundChallenge.eval` outputs for `maskedOT ∘ ddhOT` single-transfer environments. -/
private abbrev MaskedOTDDHEvalChallenge (F : PrimeOrderGroupFamily) (d : F.Desc) : Type :=
  Σ _ : (otSpec (List Bool)).Op, Σ J : Finset (Fin 2),
    ((s : Fin 2) → OTIn (List Bool) s) ×
    (((s : J) → PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → Game)

/-- `roundEnvToKDFDistinguisher (padHidingEnv ... E)` depends on `E` only through
`(ProbComp.eval (E n d)).map (Sum.map id RoundChallenge.eval)`. -/
private theorem eval_roundEnvToKDFDistinguisher_padHidingEnv_congr
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    {E₁ E₂ : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))))}
    (k : F.KDFInput)
    (hE : (ProbComp.eval (E₁ k.secParam k.groupParameters)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (E₂ k.secParam k.groupParameters)).map (Sum.map id RoundChallenge.eval)) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E₁)
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) =
      ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E₂)
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) := by
  let d := k.groupParameters
  let cont : Bool ⊕ MaskedOTDDHEvalChallenge F d → Game :=
    Sum.elim PMF.pure fun ⟨_, J, q, g⟩ =>
      if h : J = {1} then
        let σ : Bool := q 1
        let v₁ := singletonView (maskedOTReceiverView σ k.leftPublic
          (maskedOTSimMsg σ (F.kdfMask H d k.leftPublic (otOutputs q 1))
            (BitString.listXor k.key.length [k.key, if σ then (q 0).1 else (q 0).2])))
        (ProbComp.eval (expandSimSteps (fun _ => S₂ k.secParam d) {1}
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads k.secParam d)).steps
          (fun i => (q i.val, (v₁ i).coins)) (fun i => (v₁ i).received))).bind fun sub =>
          g (fun s =>
            let i : ({1} : Finset (Fin 2)) := ⟨s.val, h ▸ s.property⟩
            ⟨q s.val, ((v₁ i).coins, (sub i).1), (sub i).2⟩, otOutputs q)
      else PMF.pure false
  have hfac (E : _) : ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H samplePads S₂ E) k.secParam d k.leftPublic k.rightPublic k.key) =
      ((ProbComp.eval (E k.secParam d)).map (Sum.map id RoundChallenge.eval)).bind cont := by
    rw [PMF.bind_map]
    simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
      PrimeOrderGroupFamily.padHidingEnv, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun e => ?_)
    cases e with
    | inl b => rfl
    | inr c =>
      obtain ⟨op, J, q, g⟩ := c
      dsimp only [Function.comp_apply, Sum.map_inr, RoundChallenge.eval, Sum.elim_inr, cont]
      by_cases hJ : J = {1}
      · subst hJ
        simp only [↓reduceDIte, maskedOTPadTest, composeDistinguisher, maskedOTReceiverView,
          singletonView, pmf_norm]
      · simp only [hJ, ↓reduceDIte, ProbComp.eval_pure]
  rw [hfac E₁, hfac E₂, hE]

/-- `roundEnvToDDHDistinguisher (padTransferEnv ... E)` depends on `E` only through
`(ProbComp.eval (E n d)).map (Sum.map id RoundChallenge.eval)`. -/
private theorem eval_roundEnvToDDHDistinguisher_padTransferEnv_congr
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    {E₁ E₂ : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))))}
    (x : F.DDHInput)
    (hE : (ProbComp.eval (E₁ x.secParam x.groupParameters)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (E₂ x.secParam x.groupParameters)).map (Sum.map id RoundChallenge.eval)) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E₁)
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E₂)
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) := by
  let d := x.groupParameters
  let P := maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads x.secParam d)
  let cont : Bool ⊕ MaskedOTDDHEvalChallenge F d → Game := Sum.elim PMF.pure fun ⟨_, J, q, g⟩ =>
    (ProbComp.eval (OracleComp.pi P.sampleCoins)).bind fun rCoins =>
      if h : subCoalition (Function.Embedding.refl (Fin 2)) J = {1} then
        (ProbComp.eval (F.sampleExpBits x.secParam d)).bind fun bBits =>
        (ProbComp.eval (F.sampleExpBits x.secParam d)).bind fun rBits =>
        (ProbComp.eval (F.sampleExpBits x.secParam d)).bind fun sBits =>
          let padQ (s : Fin 2) : OTIn (F.Carrier d) s := maskedOTQuery s (q s, rCoins s)
          let σ : Bool := padQ 1
          let b : ZMod (F.order d) := BitString.binaryValue bBits
          let e_σ := (BitString.binaryValue rBits : ZMod (F.order d)) • F.generator d +
            (BitString.binaryValue sBits : ZMod (F.order d)) • x.leftPublic
          let c_σ := b • e_σ + if σ then (padQ 0).2 else (padQ 0).1
          let c_o := x.candidateShared - b • x.rightPublic + if σ then (padQ 0).1 else (padQ 0).2
          let rRes := (singletonView (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits
            x.leftPublic (if σ then ((x.rightPublic, c_o), (e_σ, c_σ))
              else ((e_σ, c_σ), (x.rightPublic, c_o)))), otOutputs padQ)
          let msg := (F.kdfMask H d (rCoins 0).1 (q 0).1, F.kdfMask H d (rCoins 0).2 (q 0).2)
          g (fun i =>
            ⟨q i.val, (rCoins i.val, (pushTupleRestrict (Function.Embedding.refl (Fin 2)) J
              (fun s => (rRes.1 ⟨s.val, h ▸ s.property⟩).coins) i, ())),
              (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J _
                (fun s => (rRes.1 ⟨s.val, h ▸ s.property⟩).received) i).append
                (Round.deliverMessage (spec := noOracleSpec) msg i.val, ())⟩,
            fun i => maskedOTOutput (F.kdfMask H d) i
              (((q i, rCoins i), Round.deliverOracle (spec := otSpec (F.Carrier d)) (op := ())
                (Function.Embedding.refl (Fin 2)) rRes.2 i),
                Round.deliverMessage (spec := otSpec (F.Carrier d)) msg i))
      else PMF.pure false
  have hfac (E : _) : ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H samplePads S₂ E)
      x.secParam d x.leftPublic x.rightPublic x.candidateShared) =
      ((ProbComp.eval (E x.secParam d)).map (Sum.map id RoundChallenge.eval)).bind cont := by
    simp only [PMF.bind_map, PrimeOrderGroupFamily.roundEnvToDDHDistinguisher,
      PrimeOrderGroupFamily.padTransferEnv, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun e => ?_)
    cases e with
    | inl b => simp only [Sum.elim_inl, Sum.map_inl, id, pmf_norm, cont]
    | inr c =>
      simp only [Sum.map_inr, RoundChallenge.eval, Sum.elim_inr, cont, composeRoundEnvProg, P,
        maskedOT, roundEnvProg, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun rCoins => ?_)
      by_cases hJ : subCoalition (Function.Embedding.refl (Fin 2)) c.coalition = {1}
      · simp only [hJ, ↓reduceDIte, PrimeOrderGroupFamily.ddhOTProbReduction,
          ddhOTReductionWithCoinsOf, roundDistinguisher, kernelProg, pmf_norm]
        rfl
      · simp only [hJ, ↓reduceDIte, ProbComp.eval_pure]
  rw [hfac E₁, hfac E₂, hE]

/-- **Uniform strict-PPT certificate for the KDF distinguisher of `Yao.kdfDDHDrawnTransferEnv`:**
reuses `F.isPPT_padHidingEnv` (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`) via
`DrawnTransfer.Internal.drawnTransferStepRoundEnv`. -/
theorem isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}} {L : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ :=
    hZ.guess.exists_bool_factor (encGuessInput_apply (kdfDDHProbEncoding Gs F H c))
  have hR := isPPT_drawnTransferStepRoundEnv hc hinLen hcoins hgb hevalGarbled hdecode hH hmsgLen
    hL hZ hW
  have hS₂_ppt : SimulatorFamily.IsPPT (P := F.ddhOTProbFamily) F.ddhOTEncoding
      (fun n d => S₂ n d {1}) := by
    have heq : (fun n d => S₂ n d {1}) = F.ddhOTReceiverSimProb :=
      funext fun n => funext fun d => hS₂ n d
    rw [heq]
    exact F.isPPT_ddhOTReceiverSimProb
  refine (F.isPPT_padHidingEnv hH F.kdfPadsProb S₂ hS₂_ppt hR).congr fun k => ?_
  exact (eval_roundEnvToKDFDistinguisher_padHidingEnv_congr F H F.kdfPadsProb S₂ k
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L W hWeq hSm hS₂
      k.secParam k.groupParameters)).symm

/-- **Uniform strict-PPT certificate for the DDH distinguisher of `Yao.kdfDDHDrawnTransferEnv`:**
reuses `F.isPPT_padTransferEnv` (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`) via
`DrawnTransfer.Internal.drawnTransferStepRoundEnv`. -/
theorem isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}} {L : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ :=
    hZ.guess.exists_bool_factor (encGuessInput_apply (kdfDDHProbEncoding Gs F H c))
  have hR := isPPT_drawnTransferStepRoundEnv hc hinLen hcoins hgb hevalGarbled hdecode hH hmsgLen
    hL hZ hW
  have hsamp := F.isPPTOn_kdfPadsProb (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  refine (F.isPPT_padTransferEnv hH hsamp S₂ hR).congr fun x => ?_
  exact (eval_roundEnvToDDHDistinguisher_padTransferEnv_congr F H F.kdfPadsProb S₂ x
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L W hWeq hSm hS₂
      x.secParam x.groupParameters)).symm

namespace DrawnTransfer.Internal

section

variable {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
  {c : ℕ → Params Gs} {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
    (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
    (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
  {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
  {Z : Environment (kdfDDHProbFamily Gs F H c) {1}} {L : ℕ → ℕ}
  {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
  (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
    Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
      (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
      (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
  (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
    (BitString.sampleList (msgLen n)))
  (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)

include hWeq hSm hS₂

/-- Replace `Yao.kdfDDHDrawnTransferEnv` inside `F.roundEnvToKDFDistinguisher (F.padHidingEnv ...)`
with `(drawnTransferStepRoundEnv ... W).toRoundEnv`. -/
theorem eval_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv_eq_step (k : F.KDFInput) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) =
      ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂
        ((drawnTransferStepRoundEnv F H msgLen c Z L W).toRoundEnv))
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) :=
  eval_roundEnvToKDFDistinguisher_padHidingEnv_congr F H F.kdfPadsProb S₂ k
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L W hWeq hSm hS₂
      k.secParam k.groupParameters)

/-- Replace `Yao.kdfDDHDrawnTransferEnv` inside `F.roundEnvToDDHDistinguisher
(F.padTransferEnv ...)` with `(drawnTransferStepRoundEnv ... W).toRoundEnv`. -/
theorem eval_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv_eq_step (x : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂
        ((drawnTransferStepRoundEnv F H msgLen c Z L W).toRoundEnv))
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) :=
  eval_roundEnvToDDHDistinguisher_padTransferEnv_congr F H F.kdfPadsProb S₂ x
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L W hWeq hSm hS₂
      x.secParam x.groupParameters)

end

end DrawnTransfer.Internal

end PPT

end Cslib.Crypto.Protocols.MPC.Yao
