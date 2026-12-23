/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# The masked transfer over the fair-coin DDH transfer of a group family, per distinguisher

`CslibFrontier/Crypto/Protocols/MPC/MaskedOT.lean` bounds one distinguisher of `maskedOT` over an
arbitrary substituted pad transfer (`semiHonestAdvantage_maskedOT_compose_le_transfer`). This
module instantiates that bound over the fair-coin bit-string DDH transfer `ddhOTProbProtocol` of a
`PrimeOrderGroupFamily` `F`, at a fixed security parameter `n` and group description `d`: the
parties' coins are the raw fair-coin bit strings of `sampleExpBits n d`, the simulator of the pad
transfer is `ddhOTReceiverSimProb n d`, and the DDH reduction draws fair coins only.

This is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] (#6045, criterion 2), not that theorem; it is original bookkeeping and no
cited statement is claimed.

## What is proved

The concrete bounds are at a fixed security parameter `n`. The first two are per instance:
a fixed group description `d`, a fixed input pair and one distinguisher `D`. The third is over a
setup law for `d` and an environment that is sampled after `d`. Each of the three reductions also
carries a uniform strict-PPT certificate (`IsPPTOn` / `DDHDistinguisher.IsPPT`), and the sampled
round-environment bound lifts asymptotically under `F.DDH setup`.

* For a corrupted receiver of `ddhOTProbProtocol n d` with the simulator `ddhOTReceiverSimProb n d`,
  the advantage of `D` is at most the fixed-group DDH advantage of the explicit fair-coin
  distinguisher `ddhOTProbReduction n d x D` plus `14 / 2 ^ n`
  (`semiHonestAdvantage_ddhOTProb_receiver_le`). `isPPTOn_ddhOTProbReduction` certifies that
  `ddhOTProbReduction` is uniform strict PPT on polynomial-time computed DDH inputs, transfer
  inputs, and auxiliary states whenever the guessing stage `D` is uniform strict PPT on
  `encGuessInput F.ddhOTEncoding`.
* For a corrupted receiver of `maskedOT` over `ddhOTProbProtocol n d`, the advantage of `D` is at
  most the advantage of `composeDistinguisher` against `maskedOT` with the ideal pad transfer, plus
  the expectation over the sender's pads of the fixed-group DDH advantage of the explicit
  distinguisher `maskedOTToDDHProbDistinguisher`, plus `14 / 2 ^ n`
  (`semiHonestAdvantage_maskedOT_ddhOTProb_receiver_le`).
  `isPPTOn_maskedOTToDDHProbDistinguisher` certifies that `maskedOTToDDHProbDistinguisher` is
  uniform strict PPT whenever the inputs, sender pads, `mask`, and `unmask` are computable in
  polynomial time and `D` is uniform strict PPT on `encMaskedOTDDHProbGuessInput F encM` (with no
  hypothesis on `S₂`, which is unused because `maskedOT` has no oracle round after the pad
  transfer).
* For an environment `E` that is sampled after the setup and either decides a bit or stops at a
  challenged transfer with the receiver corrupted, the advantage between the ideal and the real
  round game, taken over the setup law and the environment with the absolute value outside both
  expectations, is at most the DDH advantage of the one distinguisher
  `roundEnvToDDHDistinguisher E` plus `14 / 2 ^ n` (`advantage_bind_roundGame_ddhOTProb_le`).
  For any two-stage receiver round environment `E : F.DDHOTReceiverRoundEnv` satisfying `E.IsPPT`,
  `isPPT_roundEnvToDDHDistinguisher` proves `(F.roundEnvToDDHDistinguisher E.toRoundEnv).IsPPT`,
  and `DDH.negligible_bind_roundGame_ddhOTProb` proves that its round-game advantage is negligible
  under `F.DDH setup`.

## What is not proved

* No asymptotic `ProtocolFamily.SemiHonestSecure` statement for `maskedOT` over `ddhOTProbProtocol`
  and no efficiency certificate for `composeDistinguisher`. In
  `semiHonestAdvantage_maskedOT_ddhOTProb_receiver_le`, the DDH term is an expectation over the
  sender's pads of per-pad advantages with the absolute value inside the expectation; pulling the
  absolute value outside requires sampling the pads inside the round environment (`padTransferEnv`
  in `CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`, whose PPT factorization is left
  open under #6045).
* Nothing about the first term of the masked-transfer bound beyond
  `semiHonestAdvantage_maskedOT_receiver_eq`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbReduction`: the fair-coin DDH reduction of a
  corrupted receiver of `ddhOTProbProtocol` at a fixed input and distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.maskedOTToDDHProbDistinguisher`: the reduction from a
  distinguisher of a corrupted receiver of the masked transfer over `ddhOTProbProtocol` to a DDH
  distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.roundEnvToDDHDistinguisher`: the DDH distinguisher that
  samples an environment of a challenged transfer and runs `ddhOTProbReduction` on its challenge.
* `Cslib.Crypto.Protocols.MPC.MaskedOTDDHProbReceiverViewWords`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTPadInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTDDHProbGuessInput`: word-encoded view and input
  records for certifying `maskedOTToDDHProbDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHOTReceiverRoundEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHOTReceiverRoundEnv.IsPPT`: two-stage receiver round
  environments and their uniform strict-PPT predicate.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.semiHonestAdvantage_ddhOTProb_receiver_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ddhOTProbReduction`: the bound and uniform strict-PPT
  certificate for a corrupted receiver of `ddhOTProbProtocol`.
* `Cslib.Crypto.PrimeOrderGroupFamily.semiHonestAdvantage_maskedOT_ddhOTProb_receiver_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_maskedOTToDDHProbDistinguisher`: the bound and
  uniform strict-PPT certificate for a corrupted receiver of the masked transfer over
  `ddhOTProbProtocol`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_roundGame_ddhOTProb_ideal_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_roundGame_ddhOTProb_real_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhRealGame_roundEnvToDDHDistinguisher_eq_ddhRandomGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_roundGame_ddhOTProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_roundEnvToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_bind_roundGame_ddhOTProb`: the per-world and
  combined round-game bounds, non-receiver invariance, uniform strict-PPT certificate, and
  asymptotic negligibility under `F.DDH setup` for a sampled environment of a challenged transfer.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily) {M : Type}

/-! ### A corrupted receiver of the fair-coin DDH transfer -/

/-- **The fair-coin DDH reduction of a corrupted receiver of `ddhOTProbProtocol n d`**, on the
inputs `x` with the distinguisher `D`: given a DDH triple `(u, v, w)`, draw the receiver's raw coin
bit string `bBits` and two chosen-branch bit strings `rBits`, `sBits` with `sampleExpBits n d`, and
run `ddhOTReductionWithCoinsOf`, which records `bBits` unreduced in the receiver's view and embeds
the triple into the unchosen branch. `ddhOTReceiverToDDHDistinguisher setup Z` runs it on the inputs
and with the guessing stage of the environment `Z`. -/
@[expose] noncomputable def ddhOTProbReduction (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool)
    (u v w : F.Carrier d) : ProbComp Bool := do
  let bBits ← F.sampleExpBits n d
  let rBits ← F.sampleExpBits n d
  let sBits ← F.sampleExpBits n d
  ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
    (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D bBits
    (BitString.binaryValue rBits : ZMod (F.order d))
    (BitString.binaryValue sBits : ZMod (F.order d)) u v w

/-- On every triple, the reduction `ddhOTReductionOf` with exact uniform chosen-branch exponents
and `ddhOTProbReduction` accept with probabilities within `2 / 2 ^ n`: only the two chosen-branch
coins differ. -/
private theorem advantage_ddhOTReductionOf_ddhOTProbReduction_le (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool)
    (u v w : F.Carrier d) :
    Game.advantage
        (ProbComp.eval ((ddhOTReductionOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d)
          (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D) u v w))
        (ProbComp.eval (F.ddhOTProbReduction n d x D u v w)) ≤ 2 / 2 ^ n := by
  simp only [ddhOTReductionOf, ddhOTProbReduction, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds bBits
  have h₁ := F.advantage_bind_sampleExpBits_le n d fun r =>
    (ProbComp.eval (F.sampleExpBits n d)).bind fun sBits =>
      ProbComp.eval (ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
        (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D bBits r
        (BitString.binaryValue sBits : ZMod (F.order d)) u v w)
  have h₂ := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun r =>
    F.advantage_bind_sampleExpBits_le n d fun s =>
      ProbComp.eval (ddhOTReductionWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
        (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D bBits r s u v w)
  game_trans using [h₂, h₁]

/-- The ideal game of a corrupted receiver of `ddhOTProbProtocol n d` with the simulator
`ddhOTReceiverSimProb n d` is within `7 / 2 ^ n` of the random DDH experiment of
`ddhOTProbReduction n d x D`: `5 / 2 ^ n` for the simulator's five bit strings and `2 / 2 ^ n` for
the reduction's two chosen-branch bit strings. -/
private theorem advantage_idealJoint_ddhRandomExperiment_ddhOTProbReduction_le (n : ℕ)
    (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) {1}
          (F.ddhOTReceiverSimProb n d) x >>= D))
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
          (F.ddhOTProbReduction n d x D))) ≤ 7 / 2 ^ n := by
  have hideal := ideal_receiver_eq_ddhRandomExperiment_of (C₀ := DDHOTSenderBitCoins)
    (F.generator d) (F.order d) (F.smul_generator_surjective d) (F.sampleExpBits n d)
    (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D
  have h₁ : Game.advantage
      (ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) {1}
        (F.ddhOTReceiverSimProb n d) x >>= D))
      (ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) {1}
        (ddhOTReceiverSimOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d)
          (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))) x >>= D)) ≤
      5 / 2 ^ n := by
    rw [Game.advantage_comm]
    simp only [eval_idealJoint, pmf_norm]
    exact Game.advantage_bind_le_nnreal _ _ _ fun y =>
      F.advantage_bind_ddhOTReceiverSimProb_le n d _ _ _
  have h₂ : Game.advantage
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (ddhOTReductionOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d)
          (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D)))
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (F.ddhOTProbReduction n d x D))) ≤ 2 / 2 ^ n := by
    simp only [eval_ddhRandomExperiment]
    peel_binds a b c
    exact F.advantage_ddhOTReductionOf_ddhOTProbReduction_le n d x D _ _ _
  rw [hideal] at h₁
  game_trans using [h₁, h₂]

/-- The real DDH experiment of `ddhOTProbReduction n d x D` is within `7 / 2 ^ n` of the real game
of a corrupted receiver of `ddhOTProbProtocol n d`: `2 / 2 ^ n` for the reduction's two
chosen-branch bit strings and `5 / 2 ^ n` for the honest sender's five bit strings. -/
private theorem advantage_ddhRealExperiment_ddhOTProbReduction_realJoint_le (n : ℕ)
    (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
          (F.ddhOTProbReduction n d x D)))
        (((F.ddhOTProbProtocol n d).realJoint noOracleWorld {1} x).bind fun r =>
          ProbComp.eval (D r)) ≤ 7 / 2 ^ n := by
  have hreal := real_receiver_eq_ddhRealExperiment_of (C₀ := DDHOTSenderBitCoins)
    (F.generator d) (F.order d) (F.sampleExpBits n d)
    (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D
  have h₄ : Game.advantage
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (F.ddhOTProbReduction n d x D)))
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (ddhOTReductionOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d)
          (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D))) ≤
      2 / 2 ^ n := by
    rw [Game.advantage_comm]
    simp only [eval_ddhRealExperiment]
    peel_binds a b
    exact F.advantage_ddhOTReductionOf_ddhOTProbReduction_le n d x D _ _ _
  have h₅ : Game.advantage
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (ddhOTReductionOf (C₀ := DDHOTSenderBitCoins) (F.generator d) (F.order d)
          (F.sampleExpBits n d)
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x D)))
      (((F.ddhOTProbProtocol n d).realJoint noOracleWorld {1} x).bind fun r =>
        ProbComp.eval (D r)) ≤ 5 / 2 ^ n := by
    rw [Game.advantage_comm, ← hreal]
    simp only [ddhOTProbProtocol, Protocol.realJoint, evalWith_ddhOTProtocolWith,
      pmf_norm, Prod.map, id, restrict_singleton]
    exact F.advantage_bind_sampleDDHOTSenderBitCoins_le n d fun c₀ =>
      (ProbComp.eval (F.sampleExpBits n d)).bind fun bBits =>
        ProbComp.eval (D (singletonView (ddhOTReceiverViewWith (x 1) bBits
          (c₀.exponent • F.generator d)
          (ddhOTSenderReplyUnchecked (F.generator d) (x 0) c₀
            (ddhOTReceiverMsg (F.generator d) (x 1)
              (BitString.binaryValue bBits : ZMod (F.order d))
              (c₀.exponent • F.generator d)))), otOutputs x))
  game_trans using [h₄, h₅]

/-- **Privacy against a corrupted receiver of `ddhOTProbProtocol`, as a concrete bound at a fixed
instance.** For fixed `n`, `d`, inputs `x` and distinguisher `D`, the advantage of `D` between the
ideal joint distribution with `ddhOTReceiverSimProb n d` and the real one is at most the
fixed-group DDH advantage of the explicit fair-coin distinguisher `ddhOTProbReduction n d x D` plus
`14 / 2 ^ n`: `5 / 2 ^ n` for the honest sender's five bit strings, `5 / 2 ^ n` for the simulator's,
and `2 / 2 ^ n` for the reduction's two chosen-branch bit strings in each DDH world. Nothing is
assumed about `D` or the reduction. This is not a computational privacy theorem: `D` is unbounded
and `ddhOTProbReduction` has no efficiency hypothesis here (`isPPTOn_ddhOTProbReduction` supplies
its uniform strict-PPT certificate when `D` is uniform strict PPT).
`advantage_ddhOTProbReceiverGame_le` is the game form over a setup law and an environment, with the
certified reduction `ddhOTReceiverToDDHDistinguisher`. -/
theorem semiHonestAdvantage_ddhOTProb_receiver_le (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    semiHonestAdvantage (F.ddhOTProbProtocol n d) noOracleWorld (otFunctionality (F.Carrier d))
        {1} (F.ddhOTReceiverSimProb n d) x D ≤
      ddhAdvantage (F.order d) (F.generator d) (F.ddhOTProbReduction n d x D) + 14 / 2 ^ n := by
  rw [semiHonestAdvantage, ddhAdvantage]
  game_trans using
    [F.advantage_idealJoint_ddhRandomExperiment_ddhOTProbReduction_le n d x D, le_rfl,
      F.advantage_ddhRealExperiment_ddhOTProbReduction_realJoint_le n d x D]

/-! ### A corrupted receiver of the masked transfer over the fair-coin DDH transfer -/

/-- **The DDH distinguisher of a corrupted receiver of the masked transfer over
`ddhOTProbProtocol n d`**, on the inputs `x` with the coins `c` of `maskedOT` (the sender's pads):
the fair-coin DDH reduction `ddhOTProbReduction`, on the pads and the receiver's choice bit,
applied to the pad-transfer distinguisher `maskedOTTransferDistinguisher` of `D`. -/
@[expose] noncomputable def maskedOTToDDHProbDistinguisher (n : ℕ) (d : F.Desc)
    (mask unmask : F.Carrier d → M → M)
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (x : (i : Fin 2) → OTIn M i) (c : (i : Fin 2) → MaskedOTCoins (F.Carrier d) i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn M)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) M))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) M)) i) ×
      ((i : Fin 2) → OTOut M i) → ProbComp Bool) :
    F.Carrier d → F.Carrier d → F.Carrier d → ProbComp Bool :=
  F.ddhOTProbReduction n d (fun s => maskedOTQuery s (x s, c s)) fun r =>
    maskedOTTransferDistinguisher mask unmask S₂ {1} x c D
      (fun s => r.1 ⟨s.val, mem_subCoalition.1 s.property⟩, r.2)

/-- The semi-honest advantage at a coalition `J` equal to `I` is the advantage at `I` of the test
that reads the views of `I` as views of `J`. -/
private theorem semiHonestAdvantage_of_coalition_eq {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} (P : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (S : (J : Finset (Fin m)) → CoalitionSimulator sc In Coins Out J) {J I : Finset (Fin m)}
    (h : J = I) (x : (i : Fin m) → In i)
    (D : ((i : J) → PartyView In Coins sc i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    semiHonestAdvantage P W f J (S J) x D =
      semiHonestAdvantage P W f I (S I) x
        fun r => D (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2) := by
  subst h
  rfl

/-- **The masked transfer over the fair-coin DDH transfer of a group family, corrupted receiver,
for one distinguisher.** Step towards [LindellPinkas2009], Theorem 7, not the cited result (#6045):
a concrete bound at a fixed security parameter, group description and instance, with no efficiency
hypothesis on `D` or the reductions here and no asymptotic statement
(`isPPTOn_maskedOTToDDHProbDistinguisher` certifies `maskedOTToDDHProbDistinguisher` when `D`,
`mask`, and `unmask` are efficient; `composeDistinguisher` remains uncertified).

The semi-honest advantage of `D` against
`(maskedOT mask unmask samplePads).compose fun _ => F.ddhOTProbProtocol n d` for the coalition
`{1}`, with the simulator composed from any simulators `S₁` of `maskedOT` and simulators `S₂` of
the DDH transfer whose member at `{1}` is `F.ddhOTReceiverSimProb n d`, is at most the advantage of
`composeDistinguisher` against `maskedOT` with the ideal pad transfer and `S₁ {1}`, plus the
expectation, over the coins `c` of `maskedOT` (the sender's pads), of the fixed-group DDH advantage
of the explicit fair-coin distinguisher `maskedOTToDDHProbDistinguisher`, plus `14 / 2 ^ n` for the
bit-string exponents (`semiHonestAdvantage_ddhOTProb_receiver_le`). Nothing is assumed about
either advantage. For `S₁ {1} = maskedOTReceiverSim mask samplePads pad` the first term is the
pad-hiding advantage of `maskedOTPadTest` (`semiHonestAdvantage_maskedOT_receiver_eq`). -/
theorem semiHonestAdvantage_maskedOT_ddhOTProb_receiver_le (n : ℕ) (d : F.Desc)
    (mask unmask : F.Carrier d → M → M) (samplePads : ProbComp (F.Carrier d × F.Carrier d))
    (S₁ : (J : Finset (Fin 2)) →
      CoalitionSimulator (maskedOTSchedule (F.Carrier d) M) (OTIn M)
        (MaskedOTCoins (F.Carrier d)) (OTOut M) J)
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d) (x : (i : Fin 2) → OTIn M i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn M)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) M))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) M)) i) ×
      ((i : Fin 2) → OTOut M i) → ProbComp Bool) :
    (semiHonestAdvantage
        ((maskedOT mask unmask samplePads).compose fun _ => F.ddhOTProbProtocol n d)
        noOracleWorld (otFunctionality M) {1}
        (composeSim (maskedOT mask unmask samplePads) (S₁ {1}) (fun _ => S₂)) x D : ℝ≥0∞) ≤
      semiHonestAdvantage (maskedOT mask unmask samplePads) (otWorld (F.Carrier d))
          (otFunctionality M) {1} (S₁ {1}) x
          (composeDistinguisher (maskedOT mask unmask samplePads) (fun _ => S₂) {1} x D) +
        ∑' c, ProbComp.eval (OracleComp.pi (maskedOT mask unmask samplePads).sampleCoins) c *
          (ddhAdvantage (F.order d) (F.generator d)
            (F.maskedOTToDDHProbDistinguisher n d mask unmask S₂ x c D) : ℝ≥0∞) +
        14 / 2 ^ n := by
  have hcast : ((14 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = 14 / 2 ^ n := by
    rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_ofNat]
  have hc (c : (i : Fin 2) → MaskedOTCoins (F.Carrier d) i) :
      (semiHonestAdvantage (F.ddhOTProbProtocol n d) noOracleWorld
          (otFunctionality (F.Carrier d)) (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (S₂ (subCoalition (Function.Embedding.refl (Fin 2)) {1}))
          (fun s => maskedOTQuery s (x s, c s))
          (maskedOTTransferDistinguisher mask unmask S₂ {1} x c D) : ℝ≥0∞) ≤
        (ddhAdvantage (F.order d) (F.generator d)
          (F.maskedOTToDDHProbDistinguisher n d mask unmask S₂ x c D) : ℝ≥0∞) + 14 / 2 ^ n := by
    rw [semiHonestAdvantage_of_coalition_eq (F.ddhOTProbProtocol n d) noOracleWorld
      (otFunctionality (F.Carrier d)) S₂ (Finset.ext fun _ => mem_subCoalition), hS₂, ← hcast,
      ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact F.semiHonestAdvantage_ddhOTProb_receiver_le n d _ _
  refine (semiHonestAdvantage_maskedOT_compose_le_transfer mask unmask samplePads noOracleWorld
    (F.ddhOTProbProtocol n d) S₁ S₂ {1} x D).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc _ ≤ ∑' c, ProbComp.eval (OracleComp.pi (maskedOT mask unmask samplePads).sampleCoins) c *
        ((ddhAdvantage (F.order d) (F.generator d)
          (F.maskedOTToDDHProbDistinguisher n d mask unmask S₂ x c D) : ℝ≥0∞) + 14 / 2 ^ n) :=
        tsum_le_tsum fun c => mul_le_mul' le_rfl (hc c)
    _ = _ := by
        simp only [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### A sampled environment of a challenged transfer -/

/-- **The DDH distinguisher of a sampled environment of a challenged transfer.** Given a DDH triple
`(u, v, w)` in the group of `d`, run the environment `E n d`. If it has already decided a bit,
return it. If it stops at a challenged transfer `c` whose corrupted slots are `{1}` (the receiver),
run the fair-coin reduction `ddhOTProbReduction n d` on the query `c.query` with the guessing stage
`c.guess` and the triple; for any other coalition return `false`.

Step towards #6045, not a cited result. On an arbitrary `RoundChallenge` environment `E`, no
efficiency hypothesis is required here; when `E = R.toRoundEnv` for a two-stage environment
`R : F.DDHOTReceiverRoundEnv` with `R.IsPPT`, `isPPT_roundEnvToDDHDistinguisher` proves
`DDHDistinguisher.IsPPT`. -/
@[expose] noncomputable def roundEnvToDDHDistinguisher
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)))) : F.DDHDistinguisher :=
  fun n d u v w => do
    match ← E n d with
    | .inl b => pure b
    | .inr c =>
      if h : c.coalition = {1} then
        F.ddhOTProbReduction n d c.query (fun r => c.guess
            (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2)) u v w
      else pure false

/-- Ideal-side concrete bound for a challenged fair-coin DDH transfer against a sampled receiver
environment: the ideal round game is within `7 / 2 ^ n` of `F.ddhRandomGame`. -/
theorem advantage_bind_roundGame_ddhOTProb_ideal_le (setup : ℕ → PMF F.Desc) (n : ℕ)
    (S₂ : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ d {1} = F.ddhOTReceiverSimProb n d)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (hE : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ d J) q)))
        (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher E) n) ≤ 7 / 2 ^ n := by
  simp only [ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment, roundEnvToDDHDistinguisher,
    ProbComp.eval_bind]
  peel_binds d e
  cases e with
  | inl b =>
    simp only [roundGame, Sum.elim_inl, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self, zero_le]
  | inr c =>
    obtain ⟨op, J, x, g⟩ := c
    obtain rfl : J = {1} := hE d _ e_mem
    have h := F.advantage_idealJoint_ddhRandomExperiment_ddhOTProbReduction_le n d x g
    rw [ProbComp.eval_bind, eval_ddhRandomExperiment, ← hS₂ d] at h
    simp only [↓reduceDIte]
    exact h

/-- Real-side concrete bound for a challenged fair-coin DDH transfer against a sampled receiver
environment: `F.ddhRealGame` is within `7 / 2 ^ n` of the real round game. -/
theorem advantage_bind_roundGame_ddhOTProb_real_le (setup : ℕ → PMF F.Desc) (n : ℕ)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (hE : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.advantage (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher E) n)
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) ≤
      7 / 2 ^ n := by
  simp only [ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment, roundEnvToDDHDistinguisher,
    ProbComp.eval_bind]
  peel_binds d e
  cases e with
  | inl b =>
    simp only [roundGame, Sum.elim_inl, ProbComp.eval_pure, PMF.bind_const,
      Game.advantage_self, zero_le]
  | inr c =>
    obtain ⟨op, J, x, g⟩ := c
    obtain rfl : J = {1} := hE d _ e_mem
    have h := F.advantage_ddhRealExperiment_ddhOTProbReduction_realJoint_le n d x g
    rw [eval_ddhRealExperiment] at h
    simp only [↓reduceDIte]
    exact h

/-- On a round environment whose challenges never have corrupted coalition `{1}`,
`F.roundEnvToDDHDistinguisher E` ignores the DDH triple, so its real and random DDH games are
identical. -/
theorem ddhRealGame_roundEnvToDDHDistinguisher_eq_ddhRandomGame (setup : ℕ → PMF F.Desc) (n : ℕ)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (hne : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition ≠ {1}) :
    F.ddhRealGame setup (F.roundEnvToDDHDistinguisher E) n =
      F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher E) n := by
  have hconst (d : F.Desc) (u v w : F.Carrier d) :
      ProbComp.eval (F.roundEnvToDDHDistinguisher E n d u v w) =
        (ProbComp.eval (E n d)).bind fun e =>
          match e with | .inl bit => PMF.pure bit | .inr _ => PMF.pure false := by
    simp only [roundEnvToDDHDistinguisher, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun e he => ?_
    cases e with
    | inl bit => exact ProbComp.eval_pure bit
    | inr c => simp only [hne d c he, ↓reduceDIte, ProbComp.eval_pure]
  simp only [ddhRealGame_eq, ddhRandomGame_eq, Game.withSetup, eval_ddhRealExperiment,
    eval_ddhRandomExperiment, hconst, PMF.bind_const]

/-- **The challenged fair-coin DDH transfer against a sampled environment, corrupted receiver,
under a setup law.** Step towards #6045, not a cited result: original bookkeeping, a concrete bound
at a fixed security parameter with no asymptotic statement and no efficiency hypothesis on `E` here
(`isPPT_roundEnvToDDHDistinguisher` certifies `roundEnvToDDHDistinguisher E.toRoundEnv` for a
uniform strict-PPT `E : F.DDHOTReceiverRoundEnv`, and `DDH.negligible_bind_roundGame_ddhOTProb`
lifts the bound asymptotically under `F.DDH setup`).

Let the environment `E n d`, sampled after the group description `d`, either decide a bit or stop
at a challenged transfer, and let every challenge in its support have the corrupted slots `{1}`
(`hE`). Then the advantage between the ideal round game, on the ideal transfer with simulators
`S₂ d` whose member at `{1}` is `F.ddhOTReceiverSimProb n d`, and the real round game, on
`F.ddhOTProbProtocol n d`, both taken over `setup n` and the environment, is at most the advantage
of the one distinguisher `F.roundEnvToDDHDistinguisher E` between `F.ddhRealGame setup` and
`F.ddhRandomGame setup`, plus `14 / 2 ^ n` for the bit-string exponents. The absolute value is
outside the expectation over the setup and the environment on both sides. Nothing is assumed about
either advantage. -/
theorem advantage_bind_roundGame_ddhOTProb_le (setup : ℕ → PMF F.Desc) (n : ℕ)
    (S₂ : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ d {1} = F.ddhOTReceiverSimProb n d)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (hE : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support → c.coalition = {1}) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ d J) q)))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) ≤
      Game.advantage (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher E) n)
        (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher E) n) + 14 / 2 ^ n := by
  game_trans using
    [F.advantage_bind_roundGame_ddhOTProb_ideal_le setup n S₂ hS₂ E hE, le_rfl,
      F.advantage_bind_roundGame_ddhOTProb_real_le setup n E hE]

/-! ### Uniform strict-PPT certificates -/

open Turing.MultiTapeTM in
/-- Sampling three independent `sampleExpBits` bit strings is uniform strict PPT. -/
private theorem isPPTOn_sampleExpTriple {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput} (hx : ComputableInPolyTime x enc F.encDDHInput) :
    IsPPTOn enc (encProd encBits (encProd encBits encBits)) (fun a => do
      let bBits ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let rBits ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let sBits ← F.sampleExpBits (x a).secParam (x a).groupParameters
      pure (bBits, rBits, sBits)) := by
  have _ := F.isPPTOn_sampleExpBits (F.encDDHInput_secParam_polyTime hx)
    (F.encDDHInput_groupParameters_polyTime hx)
  realize_ppt

open Turing.MultiTapeTM in
/-- **`ddhOTProbReduction` is uniform strict PPT** on polynomial-time computable families of DDH
inputs `x`, two-party pad-transfer inputs `inputs`, and auxiliary state words `state`, whenever the
guessing stage `D` is uniform strict PPT on `encGuessInput F.ddhOTEncoding`. -/
theorem isPPTOn_ddhOTProbReduction {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → F.DDHInput}
    {inputs : (a : γ) → (i : Fin 2) → OTIn (F.Carrier (x a).groupParameters) i}
    {state : γ → List Bool}
    {D : GuessInput F.ddhOTProbFamily {1} → ProbComp Bool}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hinputs : ComputableInPolyTime
      (fun a i => F.ddhOTEncoding.input.rep (x a).secParam (x a).groupParameters i (inputs a i))
      enc (encDPi F.ddhOTEncoding.input.enc))
    (hstate : ComputableInPolyTime state enc encBits)
    (hD : IsPPTOn (encGuessInput F.ddhOTEncoding) encBool D) :
    IsPPTOn enc encBool fun a =>
      F.ddhOTProbReduction (x a).secParam (x a).groupParameters (inputs a)
        (fun r => D ⟨(x a).secParam, (x a).groupParameters, state a, r.1, r.2⟩)
        (x a).leftPublic (x a).rightPublic (x a).candidateShared := by
  obtain ⟨W, hW, hWeq⟩ := hD.exists_bool_factor (encGuessInput_apply F.ddhOTEncoding)
  let encT := encProd encBits (encProd encBits encBits)
  have hm : ComputableInPolyTime (fun a : γ =>
      (F.encode (x a).groupParameters (inputs a 0).1,
       F.encode (x a).groupParameters (inputs a 0).2)) enc (encProd encBits encBits) :=
    (ComputableInPolyTime.dpi_apply F.ddhOTEncoding.input.enc 0).comp hinputs
  have _ : ComputableInPolyTime (fun a : γ => F.encode (x a).groupParameters (inputs a 0).1)
      enc encBits := hm.fst'
  have _ : ComputableInPolyTime (fun a : γ => F.encode (x a).groupParameters (inputs a 0).2)
      enc encBits := hm.snd'
  have _ : ComputableInPolyTime (fun a : γ => (inputs a 1 : Bool)) enc encBool :=
    (ComputableInPolyTime.dpi_apply F.ddhOTEncoding.input.enc 1).comp hinputs
  have hcont : IsPPTOn (encProd enc encT) encBool (fun ⟨a, bBits, rBits, sBits⟩ =>
      W (F.ddhOTReceiverGuessWords (x a) (F.encode _ (inputs a 0).1)
        (F.encode _ (inputs a 0).2) (inputs a 1) (state a) bBits rBits sBits)) :=
    hW.preprocess (F.ddhOTReceiverGuessWords_polyTime (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt))
  refine ((F.isPPTOn_sampleExpTriple hx).bind_pair hcont).congr fun a => ?_
  simp only [ddhOTProbReduction, ddhOTReductionWithCoinsOf, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun bBits => congrArg (PMF.bind _) (funext fun rBits =>
    congrArg (PMF.bind _) (funext fun sBits => ?_)))
  exact congrArg ProbComp.eval (Eq.trans
    (congrArg W (F.ddhOTReceiverGuessWords_eq (x a) (inputs a) (state a) bBits rBits sBits))
    (hWeq ⟨(x a).secParam, (x a).groupParameters, state a, _, _⟩).symm)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.Protocols.MPC

open Turing.MultiTapeTM

/-- The words of a corrupted receiver's view in `maskedOT` composed over `ddhOTProbProtocol`:
its `DDHOTReceiverViewWords` from the fair-coin DDH pad transfer (preserving its unreduced coin
bit string) and the encoded pair of masked values sent in the final round. -/
structure MaskedOTDDHProbReceiverViewWords where
  /-- The receiver's view words from the underlying fair-coin DDH pad transfer. -/
  padView : DDHOTReceiverViewWords
  /-- The encoded first masked value sent by the sender. -/
  masked₀ : List Bool
  /-- The encoded second masked value sent by the sender. -/
  masked₁ : List Bool

/-- The encoding of `MaskedOTDDHProbReceiverViewWords`: `padView` (`encDDHOTReceiverViewWords`),
`masked₀` (`encBits`), and `masked₁` (`encBits`), all but the last framed. -/
enc_structure encMaskedOTDDHProbReceiverViewWords : MaskedOTDDHProbReceiverViewWords where
  padView : encDDHOTReceiverViewWords, masked₀ : encBits, masked₁ : encBits

end Cslib.Crypto.Protocols.MPC

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily) {M : Type}

/-- An input to a group-pad masking or unmasking function over `F`: public group parameters `desc`,
a group-element pad `pad : F.Carrier desc`, and a value `msg : M`. -/
structure MaskedOTPadInput (M : Type) where
  /-- The public group parameters. -/
  desc : F.Desc
  /-- The group-element pad. -/
  pad : F.Carrier desc
  /-- The message or masked message. -/
  msg : M

/-- The encoding of `MaskedOTPadInput`: `F.encDesc`, the encoded pad word `F.encode desc`, and
`encM`, all but the last framed. -/
enc_structure encMaskedOTPadInput (F : PrimeOrderGroupFamily) (encM : M ↪ List Bool) :
    MaskedOTPadInput F M where
  desc : F.encDesc,
  pad : (F.encode desc) using (F.encode_injective desc),
  msg : encM

/-- The words of a corrupted receiver's view in `maskedOT` composed over `ddhOTProbProtocol`
over `F.Carrier d`, preserving the receiver's unreduced DDH-OT coin bit string verbatim and
encoding values in `M` with `encM`. -/
@[expose] def maskedOTDDHProbReceiverViewWords (encM : M ↪ List Bool) (d : F.Desc)
    (view : PartyView (OTIn M)
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) M))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) M)) 1) : MaskedOTDDHProbReceiverViewWords :=
  let (_, (subCoins, _)) := view.coins
  let (u, _, reply, msg, _) := view.received
  let ((e₀, c₀), (e₁, c₁)) := reply rfl
  let (m₀, m₁) := msg rfl
  ⟨⟨view.input, subCoins 1 rfl, F.encode d (u rfl), F.encode d e₀, F.encode d c₀,
    F.encode d e₁, F.encode d c₁⟩, encM m₀, encM m₁⟩

/-- The words determine a corrupted receiver's composed view, including its unreduced coin bit
string. -/
theorem maskedOTDDHProbReceiverViewWords_injective (encM : M ↪ List Bool) (d : F.Desc) :
    Function.Injective (F.maskedOTDDHProbReceiverViewWords encM d) := by
  rintro ⟨σ, ⟨⟨⟩, sc, ⟨⟩⟩, ⟨u, w, reply, msg, ⟨⟩⟩⟩
    ⟨σ', ⟨⟨⟩, sc', ⟨⟩⟩, ⟨u', w', reply', msg', ⟨⟩⟩⟩ h
  rcases MaskedOTDDHProbReceiverViewWords.mk.inj h with ⟨hp, hm₀, hm₁⟩
  rcases DDHOTReceiverViewWords.mk.inj hp with ⟨hσ, hb, hu, he₀, hc₀, he₁, hc₁⟩
  refine PartyView.ext hσ
    (Prod.ext rfl (Prod.ext (funext fun s => funext fun hs => by
      obtain rfl : s = 1 := hs
      exact hb) rfl))
    (Prod.ext (Round.received_message_ext fun _ => F.encode_injective d hu)
      (Prod.ext (Round.received_message_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _)
        (Prod.ext (Round.received_message_ext fun _ =>
          Prod.ext (Prod.ext (F.encode_injective d he₀) (F.encode_injective d hc₀))
            (Prod.ext (F.encode_injective d he₁) (F.encode_injective d hc₁)))
          (Prod.ext (Round.received_message_ext fun _ =>
            Prod.ext (encM.injective hm₀) (encM.injective hm₁)) rfl))))

/-- The input of a receiver-corrupting distinguisher of `maskedOT` composed over
`ddhOTProbProtocol`: unary security parameter `secParam`, group parameters `desc`, auxiliary state
word `state`, the corrupted receiver's composed view `view`, and the receiver's output `output`
(the sender's output is `()`). -/
structure MaskedOTDDHProbGuessInput (M : Type) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- The public group parameters. -/
  desc : F.Desc
  /-- Auxiliary state word from an earlier stage. -/
  state : List Bool
  /-- The corrupted receiver's composed view. -/
  view : PartyView (OTIn M)
    (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (MaskedOTCoins (F.Carrier desc)) (maskedOTSchedule (F.Carrier desc) M))
    (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier desc))
      (maskedOTSchedule (F.Carrier desc) M)) 1
  /-- The receiver's output value in `M`. -/
  output : M

/-- The encoding of `MaskedOTDDHProbGuessInput`: unary `secParam`, `F.encDesc`, `state`, the
encoded receiver view words `encMaskedOTDDHProbReceiverViewWords`, and `output` (`encM`), all but
the last framed. -/
enc_structure encMaskedOTDDHProbGuessInput (F : PrimeOrderGroupFamily)
    (encM : M ↪ List Bool) : MaskedOTDDHProbGuessInput F M where
  secParam : encUnary, desc : F.encDesc, state : encBits,
  view : (fun v => encMaskedOTDDHProbReceiverViewWords
      (F.maskedOTDDHProbReceiverViewWords encM desc v))
    using (encMaskedOTDDHProbReceiverViewWords.injective.comp
      (F.maskedOTDDHProbReceiverViewWords_injective encM desc)),
  output : encM

/-- **`maskedOTToDDHProbDistinguisher` is uniform strict PPT** on polynomial-time computable
families of DDH inputs `x`, message inputs `inputs`, sender pads `coins`, and auxiliary state words
`state`, whenever `mask` and `unmask` are computable in polynomial time on
`encMaskedOTPadInput F encM` and the distinguisher `D` is uniform strict PPT on
`encMaskedOTDDHProbGuessInput F encM`. No hypothesis is required on `S₂`, because `maskedOT` has no
oracle round after the pad transfer so `S₂` is never invoked. -/
theorem isPPTOn_maskedOTToDDHProbDistinguisher {γ : Type} {enc : γ ↪ List Bool}
    {encM : M ↪ List Bool}
    {mask unmask : (d : F.Desc) → F.Carrier d → M → M}
    {x : γ → F.DDHInput}
    (S₂ : (a : γ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier (x a).groupParameters))
        (OTIn (F.Carrier (x a).groupParameters))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (OTOut (F.Carrier (x a).groupParameters)) J)
    {inputs : γ → (i : Fin 2) → OTIn M i}
    {coins : (a : γ) → (i : Fin 2) → MaskedOTCoins (F.Carrier (x a).groupParameters) i}
    {state : γ → List Bool}
    {D : F.MaskedOTDDHProbGuessInput M → ProbComp Bool}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hm₀ : ComputableInPolyTime (fun a => (inputs a 0).1) enc encM)
    (hm₁ : ComputableInPolyTime (fun a => (inputs a 0).2) enc encM)
    (hσ : ComputableInPolyTime (fun a => (inputs a 1 : Bool)) enc encBool)
    (hpad₀ : ComputableInPolyTime (fun a => F.encode (x a).groupParameters (coins a 0).1)
      enc encBits)
    (hpad₁ : ComputableInPolyTime (fun a => F.encode (x a).groupParameters (coins a 0).2)
      enc encBits)
    (hstate : ComputableInPolyTime state enc encBits)
    (hmask : ComputableInPolyTime (fun p : F.MaskedOTPadInput M => mask p.desc p.pad p.msg)
      (encMaskedOTPadInput F encM) encM)
    (hunmask : ComputableInPolyTime (fun p : F.MaskedOTPadInput M => unmask p.desc p.pad p.msg)
      (encMaskedOTPadInput F encM) encM)
    (hD : IsPPTOn (encMaskedOTDDHProbGuessInput F encM) encBool D) :
    IsPPTOn enc encBool fun a =>
      F.maskedOTToDDHProbDistinguisher (x a).secParam (x a).groupParameters
        (mask (x a).groupParameters) (unmask (x a).groupParameters) (S₂ a)
        (inputs a) (coins a)
        (fun r => D ⟨(x a).secParam, (x a).groupParameters, state a,
          r.1 ⟨1, Finset.mem_singleton_self 1⟩, r.2 1⟩)
        (x a).leftPublic (x a).rightPublic (x a).candidateShared := by
  obtain ⟨W, hW, hWeq⟩ := hD.exists_bool_factor (encMaskedOTDDHProbGuessInput_apply F encM)
  let encT := encProd encBits (encProd encBits encBits)
  have hd := F.encDDHInput_groupParameters_polyTime hx
  have hmk₀ := hmask.comp (encMaskedOTPadInput_mk_polyTime F encM hd hpad₀ hm₀)
  have hmk₁ := hmask.comp (encMaskedOTPadInput_mk_polyTime F encM hd hpad₁ hm₁)
  let σ : γ → Bool := fun a => inputs a 1
  have hcpad : ComputableInPolyTime (fun a => F.encode (x a).groupParameters
      (if σ a = true then (coins a 0).2 else (coins a 0).1)) enc encBits :=
    (hσ.ite' hpad₁ hpad₀).of_enc_eq fun a =>
      congrArg encBits (apply_ite (F.encode (x a).groupParameters) (σ a = true) _ _)
  have hfst := ComputableInPolyTime.fst enc encT
  have hsnd := ComputableInPolyTime.snd enc encT
  have _ := (hunmask.comp
    (encMaskedOTPadInput_mk_polyTime F encM hd hcpad (hσ.ite' hmk₁ hmk₀))).comp hfst
  have hpadView := F.ddhOTReceiverViewWordsOf_polyTime (hx.comp hfst) (hpad₀.comp hfst)
    (hpad₁.comp hfst) (hσ.comp hfst) hsnd.fst' hsnd.snd'.fst' hsnd.snd'.snd'
  have _ := (encMaskedOTDDHProbReceiverViewWords_mk_polyTime hpadView
    (hmk₀.comp hfst).encoding_comp (hmk₁.comp hfst).encoding_comp).encoding_comp
  have hcont : IsPPTOn (encProd enc encT) encBool (fun ⟨a, bBits, rBits, sBits⟩ =>
      W ((x a).secParam, (x a).groupParameters, state a,
        encMaskedOTDDHProbReceiverViewWords
          ⟨F.ddhOTReceiverViewWordsOf (x a) (F.encode _ (coins a 0).1)
              (F.encode _ (coins a 0).2) (σ a) bBits rBits sBits,
            encM (mask (x a).groupParameters (coins a 0).1 (inputs a 0).1),
            encM (mask (x a).groupParameters (coins a 0).2 (inputs a 0).2)⟩,
        unmask (x a).groupParameters
          (if σ a = true then (coins a 0).2 else (coins a 0).1)
          (if σ a = true then mask (x a).groupParameters (coins a 0).2 (inputs a 0).2
           else mask (x a).groupParameters (coins a 0).1 (inputs a 0).1))) :=
    hW.preprocess (by realize_ppt)
  refine ((F.isPPTOn_sampleExpTriple hx).bind_pair hcont).congr fun a => ?_
  simp only [maskedOTToDDHProbDistinguisher, ddhOTProbReduction, ddhOTReductionWithCoinsOf,
    maskedOTTransferDistinguisher, roundDistinguisher, kernelProg, maskedOTQuery, maskedOTMsg,
    maskedOTOutput, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun bBits => congrArg (PMF.bind _) (funext fun rBits =>
    congrArg (PMF.bind _) (funext fun sBits => ?_)))
  refine congrArg ProbComp.eval (Eq.trans (congrArg W ?_)
    (hWeq ⟨(x a).secParam, (x a).groupParameters, state a, _, _⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · refine congrArg encMaskedOTDDHProbReceiverViewWords ?_
    exact congrArg (fun pv => MaskedOTDDHProbReceiverViewWords.mk pv _ _)
      (F.ddhOTReceiverViewWordsOf_eq (x a) (coins a 0).1 (coins a 0).2 (σ a) bBits rBits sBits)
  · rfl

/-- Encoding of the first-stage output of a `DDHOTReceiverRoundEnv`: `encSum` tagging either a
decided bit (`encBool`) or a pair (`encProd`) of the encoded transfer input table
(`encDPi F.ddhOTEncoding.input.enc`) and the saved state word (`encBits`). -/
noncomputable abbrev encDDHOTReceiverRoundChoice :
    (Bool ⊕ (((i : Fin 2) → OTIn (List Bool) i) × List Bool)) ↪ List Bool :=
  encSum encBool (encProd (encDPi F.ddhOTEncoding.input.enc) encBits)

/-- A two-stage environment for a challenged fair-coin DDH oblivious transfer against a corrupted
receiver (`{1}`): given `(n, d)`, `choose` either decides a bit `Sum.inl b` or emits chosen
transfer inputs and a saved state word `Sum.inr c`; in the latter case `guess` receives `(n, d)`,
the saved state, the corrupted receiver's view, and all outputs, and returns a bit. -/
structure DDHOTReceiverRoundEnv where
  /-- First stage: decide a bit or stop at a transfer challenge with saved state. -/
  choose : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ InputChoice F.ddhOTProbFamily n d)
  /-- Second stage: distinguish from the saved state, receiver view, and all outputs. -/
  guess : (n : ℕ) → (d : F.Desc) → List Bool →
    ((i : ({1} : Finset (Fin 2))) →
      PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (ddhOTSchedule (F.Carrier d)) i) ×
    ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool

variable {F} in
/-- Realize a two-stage receiver round environment as a `RoundChallenge` environment whose every
challenge has corrupted coalition `{1}`. -/
@[expose] noncomputable def DDHOTReceiverRoundEnv.toRoundEnv (E : F.DDHOTReceiverRoundEnv)
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) :=
  (Sum.map id fun c => ⟨(), {1}, c.inputs, E.guess n d c.state⟩) <$> E.choose n d

variable {F} in
/-- Every challenge in the support of `E.toRoundEnv n d` has corrupted coalition `{1}`. -/
theorem DDHOTReceiverRoundEnv.coalition_eq_singleton (E : F.DDHOTReceiverRoundEnv) (n : ℕ)
    (d : F.Desc) (c : RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)))
    (hc : Sum.inr c ∈ (ProbComp.eval (E.toRoundEnv n d)).support) :
    c.coalition = {1} := by
  rw [DDHOTReceiverRoundEnv.toRoundEnv, ProbComp.eval_map, PMF.support_map] at hc
  rcases hc with ⟨_ | _, _, ⟨⟩⟩
  rfl

variable {F} in
/-- A two-stage receiver round environment is uniform strict PPT when its choosing stage is uniform
strict PPT into `F.encDDHOTReceiverRoundChoice` and its guessing stage is uniform strict PPT on
`encGuessInput F.ddhOTEncoding`. -/
structure DDHOTReceiverRoundEnv.IsPPT (E : F.DDHOTReceiverRoundEnv) : Prop where
  /-- The choosing stage is uniform strict PPT. -/
  choose : IsPPTOn (encProd encUnary F.encDesc) F.encDDHOTReceiverRoundChoice
    fun (n, d) =>
      (Sum.map id fun c =>
        ((fun i => F.ddhOTEncoding.input.rep n d i (c.inputs i)), c.state)) <$>
        E.choose n d
  /-- The guessing stage is uniform strict PPT. -/
  guess : IsPPTOn (encGuessInput F.ddhOTEncoding) encBool fun y =>
    E.guess y.secParam y.desc y.state (y.views, y.outputs)

/-- **`roundEnvToDDHDistinguisher` is uniform strict PPT** on every uniform strict-PPT two-stage
receiver round environment `E : F.DDHOTReceiverRoundEnv`. -/
theorem isPPT_roundEnvToDDHDistinguisher {E : F.DDHOTReceiverRoundEnv} (hE : E.IsPPT) :
    (F.roundEnvToDDHDistinguisher E.toRoundEnv).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ := hE.guess.exists_bool_factor (encGuessInput_apply F.ddhOTEncoding)
  let encC := encProd (encDPi F.ddhOTEncoding.input.enc) encBits
  have hchoose : IsPPTOn F.encDDHInput F.encDDHOTReceiverRoundChoice fun x =>
      (Sum.map id fun c =>
        ((fun i => F.ddhOTEncoding.input.rep x.secParam x.groupParameters i (c.inputs i)),
          c.state)) <$> E.choose x.secParam x.groupParameters :=
    hE.choose.preprocess
      (prepare := fun x : F.DDHInput => (x.secParam, x.groupParameters)) (by realize_ppt)
  let encT := encProd encBits (encProd encBits encBits)
  have hfst := ComputableInPolyTime.fst (encProd F.encDDHInput encC) encT
  have hsnd := ComputableInPolyTime.snd (encProd F.encDDHInput encC) encT
  have hm := (ComputableInPolyTime.dpi_apply F.ddhOTEncoding.input.enc 0).comp hfst.snd'.fst'
  have hinr : IsPPTOn (encProd F.encDDHInput encC) encBool (fun p => do
      let (bBits, rBits, sBits) ← (do
        let bBits ← F.sampleExpBits p.1.secParam p.1.groupParameters
        let rBits ← F.sampleExpBits p.1.secParam p.1.groupParameters
        let sBits ← F.sampleExpBits p.1.secParam p.1.groupParameters
        pure (bBits, rBits, sBits))
      let (inp, st) := p.2
      W (F.ddhOTReceiverGuessWords p.1 (inp 0).1 (inp 0).2 (inp 1) st bBits rBits sBits)) :=
    (F.isPPTOn_sampleExpTriple (ComputableInPolyTime.fst F.encDDHInput encC)).bind_pair
      (hW.preprocess (F.ddhOTReceiverGuessWords_polyTime hfst.fst' hm.fst' hm.snd'
        ((ComputableInPolyTime.dpi_apply F.ddhOTEncoding.input.enc 1).comp hfst.snd'.fst')
        hfst.snd'.snd' hsnd.fst' hsnd.snd'.fst' hsnd.snd'.snd'))
  refine (hchoose.bind_pair
    (IsPPTOn.sumElimSnd (ComputableInPolyTime.snd F.encDDHInput encBool).isPPTOn hinr)).congr
      fun x => ?_
  simp only [roundEnvToDDHDistinguisher, DDHOTReceiverRoundEnv.toRoundEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => rfl
  | inr c =>
    simp only [Sum.map_inr, Sum.elim_inr, ↓reduceDIte, ddhOTProbReduction,
      ddhOTReductionWithCoinsOf, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun bBits => congrArg (PMF.bind _) (funext fun rBits =>
      congrArg (PMF.bind _) (funext fun sBits => ?_)))
    exact congrArg ProbComp.eval (Eq.trans
      (congrArg W (F.ddhOTReceiverGuessWords_eq x c.inputs c.state bBits rBits sBits))
      (hWeq ⟨x.secParam, x.groupParameters, c.state, _, _⟩).symm)

/-- Under `F.DDH setup`, every uniform strict-PPT two-stage receiver round environment
`E : F.DDHOTReceiverRoundEnv` has negligible advantage between the ideal round game (with
`S₂ n d {1} = F.ddhOTReceiverSimProb n d`) and the real round game of `F.ddhOTProbProtocol`.
Step toward [LindellPinkas2009], Theorem 7 (#6045), not the cited result. -/
theorem DDH.negligible_bind_roundGame_ddhOTProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    {E : F.DDHOTReceiverRoundEnv} (hE : E.IsPPT) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind
        (roundGame fun op J q =>
          ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q)))
      ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind
        (roundGame fun _ J q =>
          (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) := by
  have hB := hDDH _ (F.isPPT_roundEnvToDDHDistinguisher hE)
  negligible using fun n => F.advantage_bind_roundGame_ddhOTProb_le setup n (S₂ n) (hS₂ n)
    E.toRoundEnv (E.coalition_eq_singleton n)

end Cslib.Crypto.PrimeOrderGroupFamily
