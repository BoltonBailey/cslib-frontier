/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Family
public import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Stand-alone semi-honest security of fair-coin DDH oblivious transfer with PPT simulators

`CslibFrontier/Crypto/Protocols/MPC/DDHOT/Family.lean` defines `ddhOTProbFamily`
(`ddhOTProbProtocol`), the three-message DDH oblivious transfer protocol over a
`PrimeOrderGroupFamily` `F` whose honest parties draw raw fair-coin bit strings via
`sampleExpBits n d` (Remark 23.5, p. 1059) and retain those unreduced bit strings in
`PartyView.coins`, together with the machine encoding `ddhOTEncoding` and the certified DDH
reduction `ddhOTReceiverToDDHDistinguisher`.

This module gives uniform strict-PPT simulator families for all four static coalitions
`I : Finset (Fin 2)` that likewise generate only raw fair-coin bit strings via `sampleExpBits n d`,
and proves stand-alone `ProtocolFamily.SemiHonestSecure` of `ddhOTProbFamily` under `F.DDH setup`
(`DDH.ddhOTProbFamily_semiHonestSecure`) as a step toward [BonehShoup2023], Section 23.5.7.2,
Theorem 23.7 (p. 1058; #5829, #5293):
* `I = ∅` (no corrupted parties): `SimulatorFamily.empty` reproduces the real joint distribution
  with zero advantage;
* `I = {0}` (corrupted sender): `ddhOTSenderSimProb` draws the sender's five raw bit strings from
  `sampleDDHOTSenderBitCoins n d` (matching the real sender's coin law with zero loss) and one
  receiver bit string from `sampleExpBits n d`, achieving unconditional statistical security with
  advantage at most `2 / 2 ^ n` against every environment, efficient or not
  (`advantage_ddhOTProbSenderGame_le`, `ddhOTProbFamily_semiHonestSecure_sender`);
* `I = {1}` (corrupted receiver): `ddhOTReceiverSimProb` draws the receiver's raw bit string from
  `sampleExpBits n d` (matching the real receiver's coin law with zero loss) and five sender/mask
  bit strings from `sampleExpBits n d`, within `5 / 2 ^ n` of `ddhOTReceiverSimOf`
  (`advantage_bind_ddhOTReceiverSimProb_le`), so every environment's advantage is at most the DDH
  advantage of `ddhOTReceiverToDDHDistinguisher setup Z` plus `14 / 2 ^ n`
  (`advantage_ddhOTProbReceiverGame_le`);
* `I = Finset.univ` (both parties corrupted): `ddhOTFullSimProb` runs `ddhOTProbProtocol`'s raw
  bit-string coin draws on both parties' inputs, reproducing the real joint distribution with zero
  advantage.

## Remaining gap to [BonehShoup2023], Theorem 23.7

`DDH.ddhOTProbFamily_semiHonestSecure` is a stand-alone semi-honest step toward [BonehShoup2023],
Section 23.5.7.2, Theorem 23.7 (p. 1058), not the cited result (#5829, #5293):

* **Execution model (`ProtocolFamily.SemiHonestSecure` vs. Section 23.5.6 & Definition 23.5,
  pp. 1043–1044, 1054–1056):** `SemiHonestSecure` is a two-stage stand-alone game in which a
  uniform strict-PPT environment chooses all inputs after seeing `(1ⁿ, d)` from `setup n` and
  distinguishes the corrupted coalition's final `(PartyView, outputs)` tuple, rather than
  exchanging interactive report and control messages during protocol execution to implement `F_ot`
  in the restricted UC framework of Section 23.5.6. In addition, `IsPPTOn` bounds running time on
  every execution rather than with overwhelming probability (Section 23.5.2.2, p. 1043).
* **Protocol variant (`ddhOTProbProtocol` vs. Figure 23.17, p. 1057):** as documented in
  `DDHOT.lean`, the sender derives `u = a • g` from a sampled exponent bit string (knowing `a`,
  whereas Figure 23.17 samples `d` from `G`), encrypts each branch `i` with independent coins
  `(rᵢ, sᵢ)` rather than a single shared exponent `β`, and performs the check `w₀ + w₁ = u` of
  Section 23.5.7.3, Remark 23.6 (p. 1061), sending zeros when violated.

Both parties and simulators draw raw fair-coin bit strings (`sampleExpBits n d`), and
`PartyView.coins` retains those unreduced bit strings verbatim, discharging the coin-representation
requirement of Section 23.5.7.2 ("Further assumptions about randomness", p. 1059) and
[Lindell2017], Section 4.2, Definition 4.1 (p. 7; up to the uniform post-setup input-choice
conventions of `ProtocolFamily.SemiHonestSecure` documented in
`CslibFrontier/Crypto/Protocols/MPC/Asymptotic.lean`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTSenderSimProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTReceiverSimProb`: the simulator families for `{0}` and
  `{1}` that draw raw fair-coin bit strings via `sampleExpBits`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbSimAll`: all-4-coalition simulator dispatcher for
  `F.ddhOTProbProtocol n d`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhOTSenderSimProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhOTReceiverSimProb`: the simulator families are
  uniform strict PPT for `ddhOTEncoding`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_ddhOTReceiverSimProb_le`: on every input,
  `ddhOTReceiverSimProb` is within statistical distance `5 / 2 ^ n` of `ddhOTReceiverSimOf`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhOTProbSenderGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhOTProbFamily_semiHonestSecure_sender`,
  `Cslib.Crypto.PrimeOrderGroupFamily.semiHonestAdvantage_ddhOTProb_sender_le`: against a corrupted
  sender, every environment or pointwise distinguisher (efficient or not) has advantage at most
  `2 / 2 ^ n`, giving unconditional stand-alone semi-honest security of `ddhOTProbFamily` at `{0}`
  (step toward Theorem 23.7).
* `Cslib.Crypto.PrimeOrderGroupFamily.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne`: exact
  real-vs-ideal joint equality for `ddhOTProbSimAll` at coalitions `J ∉ {{0}, {1}}`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhOTProbReceiverGame_le`: against a corrupted
  receiver, every environment has advantage at most the DDH advantage of
  `ddhOTReceiverToDDHDistinguisher setup Z` plus `14 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.ddhOTProbFamily_semiHonestSecure`: under `F.DDH setup`,
  `ddhOTProbFamily` satisfies stand-alone `ProtocolFamily.SemiHonestSecure` for every static
  coalition `I : Finset (Fin 2)` (step toward [BonehShoup2023], Theorem 23.7; #5829, #5293).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 23.5 (Section 23.5.2.2, p. 1043; Definition 23.5, p. 1044;
  Section 23.5.6, pp. 1054–1056; Figure 23.17, p. 1057; Theorem 23.7, p. 1058; Remark 23.5,
  p. 1059; Remark 23.6, p. 1061).
* [Y. Lindell, *How To Simulate It – A Tutorial on the Simulation Proof Technique*, ECCC
  TR17-112][Lindell2017], Section 2 (p. 3) and Section 4.2 (Definition 4.1, p. 7).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols.MPC
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### The simulator families -/

/-- Simulator family for a corrupted sender (`{0}`) in `ddhOTProbFamily`: draws the sender's five
raw fair-coin bit strings via `sampleDDHOTSenderBitCoins n d` (recording them unreduced in
`PartyView.coins`, with the exact same law as the real sender) and one bit string `bBits` via
`sampleExpBits n d` for the simulated Round 2 message. -/
@[expose] noncomputable def ddhOTSenderSimProb : SimulatorFamily F.ddhOTProbFamily {0} :=
  fun n d xI _ => do
    let c₀ ← F.sampleDDHOTSenderBitCoins n d
    let bBits ← F.sampleExpBits n d
    return ddhOTSenderSimWithCoinsOf (C₁ := List Bool) (F.generator d)
      (DDHOTSenderBitCoins.toSenderCoins (F.order d))
      c₀ (BitString.binaryValue bBits : ZMod (F.order d)) xI

/-- Simulator family for a corrupted receiver (`{1}`) in `ddhOTProbFamily`: draws six raw fair-coin
bit strings via `sampleExpBits n d`, recording `bBits` unreduced in the receiver's
`PartyView.coins` (with the exact same law as the real receiver) and using the remaining five bit
strings for `ddhOTReceiverSimWithCoinsOf`. -/
@[expose] noncomputable def ddhOTReceiverSimProb : SimulatorFamily F.ddhOTProbFamily {1} :=
  fun n d xI yI => do
    let aBits ← F.sampleExpBits n d
    let bBits ← F.sampleExpBits n d
    let rBits ← F.sampleExpBits n d
    let sBits ← F.sampleExpBits n d
    let kBits ← F.sampleExpBits n d
    let cBits ← F.sampleExpBits n d
    let q := F.order d
    return ddhOTReceiverSimWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod q))
      (BitString.binaryValue aBits : ZMod q) bBits
      (BitString.binaryValue rBits : ZMod q) (BitString.binaryValue sBits : ZMod q)
      (BitString.binaryValue kBits : ZMod q) (BitString.binaryValue cBits : ZMod q) xI yI

/-! ### Statistical closeness to `ddhOTReceiverSimOf` -/

/-- On every input, `ddhOTReceiverSimProb` and `ddhOTReceiverSimOf` (which shares the receiver's
exact `sampleExpBits n d` draw `bBits` and draws the five sender/mask exponents uniformly) are
within statistical distance `5 / 2 ^ n`. -/
theorem advantage_bind_ddhOTReceiverSimProb_le (n : ℕ) (d : F.Desc)
    (xI : (i : ({1} : Finset (Fin 2))) → OTIn (F.Carrier d) i)
    (yI : (i : ({1} : Finset (Fin 2))) → OTOut (F.Carrier d) i)
    (k : ((i : ({1} : Finset (Fin 2))) →
      PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (ddhOTSchedule (F.Carrier d)) i) → Game) :
    Game.advantage
      ((ProbComp.eval (ddhOTReceiverSimOf (F.generator d) (F.order d) (F.sampleExpBits n d)
        (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) xI yI)).bind k)
      ((ProbComp.eval (F.ddhOTReceiverSimProb n d xI yI)).bind k) ≤ 5 / 2 ^ n := by
  simp only [ddhOTReceiverSimOf, ddhOTReceiverSimProb, pmf_norm, ProbComp.eval_uniform]
  pmf_hoist (occ := 3) (ProbComp.eval (F.sampleExpBits n d))
  peel_binds bBits
  rw [Game.advantage_comm]
  simpa only [sampleDDHOTSenderBitCoins, DDHOTSenderBitCoins.toSenderCoins, sampleDDHOTSenderCoins,
    sampleDDHOTSenderCoinsWith, ProbComp.eval_uniform, pmf_norm] using
    F.advantage_bind_sampleDDHOTSenderBitCoins_le n d fun ⟨a, r, s, k', c⟩ =>
      k (ddhOTReceiverSimWithCoinsOf (C₀ := DDHOTSenderBitCoins) (F.generator d)
        (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
        a bBits r s k' c xI yI)

/-! ### Efficiency of the simulator families -/

/-- A simulator family for `ddhOTProbFamily` whose runs evaluate to six `sampleExpBits` draws
followed by a view table encoding to an efficiently computable function `W` of the simulator input
and the six bit strings is uniform strict PPT. -/
private theorem isPPTOn_sampleExpBits_six {I : Finset (Fin 2)}
    {S : SimulatorFamily F.ddhOTProbFamily I}
    {W : SimInput F.ddhOTProbFamily I →
      List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool}
    (hW : ∀ {γ : Type} {encγ : γ ↪ List Bool} {x : γ → SimInput F.ddhOTProbFamily I}
      {s₁ s₂ s₃ s₄ s₅ s₆ : γ → List Bool},
      ComputableInPolyTime x encγ (encSimInput F.ddhOTEncoding) →
      ComputableInPolyTime (fun c => (x c).desc) encγ F.encDesc →
      ComputableInPolyTime (fun c => F.encode (x c).desc (F.generator (x c).desc)) encγ encBits →
      ComputableInPolyTime s₁ encγ encBits → ComputableInPolyTime s₂ encγ encBits →
      ComputableInPolyTime s₃ encγ encBits → ComputableInPolyTime s₄ encγ encBits →
      ComputableInPolyTime s₅ encγ encBits → ComputableInPolyTime s₆ encγ encBits →
      ComputableInPolyTime (fun c => W (x c) (s₁ c) (s₂ c) (s₃ c) (s₄ c) (s₅ c) (s₆ c)) encγ
        encBits)
    {tail : (x : SimInput F.ddhOTProbFamily I) →
      List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
        ((i : I) → PartyView (OTIn (F.Carrier x.desc))
          (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier x.desc)) i)}
    (hS : ∀ x : SimInput F.ddhOTProbFamily I,
      ProbComp.eval (S x.secParam x.desc x.inputs x.outputs) =
        ProbComp.eval (do
          let s₁ ← F.sampleExpBits x.secParam x.desc
          let s₂ ← F.sampleExpBits x.secParam x.desc
          let s₃ ← F.sampleExpBits x.secParam x.desc
          let s₄ ← F.sampleExpBits x.secParam x.desc
          let s₅ ← F.sampleExpBits x.secParam x.desc
          let s₆ ← F.sampleExpBits x.secParam x.desc
          pure (tail x s₁ s₂ s₃ s₄ s₅ s₆)))
    (hW_eq : ∀ x s₁ s₂ s₃ s₄ s₅ s₆,
      W x s₁ s₂ s₃ s₄ s₅ s₆ =
        (encDPi fun i : I => F.ddhOTEncoding.view.enc i)
          (fun i => F.ddhOTEncoding.view.rep x.secParam x.desc i
            (tail x s₁ s₂ s₃ s₄ s₅ s₆ i))) :
    S.IsPPT F.ddhOTEncoding := by
  let eI := encSimInput (I := I) F.ddhOTEncoding
  have _ := F.isPPTOn_sampleExpBits (encSimInput_secParam_polyTime _ (.id' (encIn := eI)))
    (encSimInput_desc_polyTime _ (.id' (encIn := eI)))
  have hget (k : ℕ) : ComputableInPolyTime
      (fun q : SimInput F.ddhOTProbFamily I × List (List Bool) => q.2.getD k [])
      (encProd eI (encList encBits)) encBits := by
    realize_ppt
  have hd := encSimInput_desc_polyTime _ (.fst eI (encList encBits))
  have _ := hW (.fst eI (encList encBits)) hd (computableInPolyTime_encode_generator hd)
    (hget 0) (hget 1) (hget 2) (hget 3) (hget 4) (hget 5)
  refine isPPTOn_iff_encoded.mpr ((by realize_ppt : IsPPTOn eI encBits
    (fun x : SimInput F.ddhOTProbFamily I => do
      let ss ← OracleComp.replicate 6 (F.sampleExpBits x.secParam x.desc)
      pure (W x (ss.getD 0 []) (ss.getD 1 []) (ss.getD 2 []) (ss.getD 3 [])
        (ss.getD 4 []) (ss.getD 5 [])))).congr fun x => by
    simp only [hS x, OracleComp.replicate_succ, OracleComp.replicate_zero, pmf_norm,
      List.getD_cons_zero, List.getD_cons_succ, ← hW_eq])

/-- The view words that `ddhOTSenderSimProb` writes at group parameters `d` on the sender's
messages `m = (m₀, m₁)` and six raw bit strings `aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits, bBits`. -/
private def ddhOTSenderSimWords (d : F.Desc) (m : F.Carrier d × F.Carrier d)
    (aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits : List Bool) : DDHOTSenderViewWords :=
  let q := F.order d
  let g := F.generator d
  let a := BitString.binaryValue aBits
  let b := BitString.binaryValue bBits
  ⟨F.encode d m.1, F.encode d m.2, aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits,
    F.encode d ((b : ZMod q) • g), F.encode d ((a : ZMod q) • g - (b : ZMod q) • g)⟩

/-- The party `0` of the coalition `{0}`. -/
private abbrev sender : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩

/-- `ddhOTSenderSimProb` is uniform strict PPT for `ddhOTEncoding`. -/
theorem isPPT_ddhOTSenderSimProb : F.ddhOTSenderSimProb.IsPPT F.ddhOTEncoding := by
  let E := F.ddhOTEncoding
  refine F.isPPTOn_sampleExpBits_six
    (W := fun x aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits =>
      encPi encBits fun _ : ({0} : Finset (Fin 2)) =>
        encDDHOTSenderViewWords
          (F.ddhOTSenderSimWords x.desc (x.inputs sender)
            aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits))
    (fun hx hd hg haBits hr₀Bits hs₀Bits hr₁Bits hs₁Bits hbBits => ?_)
    (fun _ => by simp only [ddhOTSenderSimProb, sampleDDHOTSenderBitCoins, pmf_norm]; rfl)
    fun x aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits => ?_
  · have hm := E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E hx) sender
    refine (ComputableInPolyTime.pi fun _ => (encDDHOTSenderViewWords_mk_polyTime hm.fst' hm.snd'
      ?_ ?_ ?_ ?_ ?_ ?_ ?_).encoding_comp).encoding_comp <;> fun_prop
  · refine Eq.trans ?_ (E.view.encCoalition_singleton x.secParam x.desc 0 _).symm
    refine congrArg (encPi encBits) (funext fun _ => congrArg encDDHOTSenderViewWords ?_)
    obtain ⟨n, d, xs, ys⟩ := x
    change _ = F.ddhOTSenderViewWords d (ddhOTSenderViewWith (xs sender)
      ⟨aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits⟩
      ((BitString.binaryValue bBits : ZMod (F.order d)) • F.generator d,
        (BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d -
          (BitString.binaryValue bBits : ZMod (F.order d)) • F.generator d))
    rfl

/-- The view words that `ddhOTReceiverSimProb` writes at group parameters `d` on the choice bit
`σ`, the receiver's output `m` and six raw bit strings `aBits, bBits, rBits, sBits, kBits,
cBits`. -/
private def ddhOTReceiverSimWords (d : F.Desc) (σ : Bool) (m : F.Carrier d)
    (aBits bBits rBits sBits kBits cBits : List Bool) : DDHOTReceiverViewWords :=
  let q := F.order d
  let g := F.generator d
  let a := BitString.binaryValue aBits
  let b := BitString.binaryValue bBits
  let r := BitString.binaryValue rBits
  let s := BitString.binaryValue sBits
  let k := BitString.binaryValue kBits
  let c := BitString.binaryValue cBits
  let e := (r : ZMod q) • g + (s : ZMod q) • (a : ZMod q) • g
  let chosen₁ := F.encode d e
  let chosen₂ := F.encode d ((b : ZMod q) • e + m)
  let other₁ := F.encode d ((k : ZMod q) • g)
  let other₂ := F.encode d ((c : ZMod q) • g)
  ⟨σ, bBits, F.encode d ((a : ZMod q) • g), if σ then other₁ else chosen₁,
    if σ then other₂ else chosen₂, if σ then chosen₁ else other₁, if σ then chosen₂ else other₂⟩

/-- The party `1` of the coalition `{1}`. -/
private abbrev receiver : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩

/-- `ddhOTReceiverSimProb` is uniform strict PPT for `ddhOTEncoding`. -/
theorem isPPT_ddhOTReceiverSimProb : F.ddhOTReceiverSimProb.IsPPT F.ddhOTEncoding := by
  let E := F.ddhOTEncoding
  refine F.isPPTOn_sampleExpBits_six
    (W := fun x aBits bBits rBits sBits kBits cBits =>
      encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
        encDDHOTReceiverViewWords
          (F.ddhOTReceiverSimWords x.desc (x.inputs receiver) (x.outputs receiver)
            aBits bBits rBits sBits kBits cBits))
    (fun hx hd hg haBits hbBits hrBits hsBits hkBits hcBits => ?_) (fun _ => rfl)
    fun x aBits bBits rBits sBits kBits cBits => ?_
  · have hσ := E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E hx) receiver
    have hm := E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E hx) receiver
    -- the receiver's output `m` enters only through `hm`
    refine (ComputableInPolyTime.pi fun _ => (encDDHOTReceiverViewWords_mk_polyTime hσ hbBits ?_
      (hσ.ite' ?_ ?_) (hσ.ite' ?_ (computableInPolyTime_encode_add hd ?_ hm)) (hσ.ite' ?_ ?_)
      (hσ.ite' (computableInPolyTime_encode_add hd ?_ hm) ?_)).encoding_comp).encoding_comp <;>
      fun_prop
  · refine Eq.trans ?_ (E.view.encCoalition_singleton x.secParam x.desc 1 _).symm
    refine congrArg (encPi encBits) (funext fun _ => congrArg encDDHOTReceiverViewWords ?_)
    obtain ⟨n, d, xs, ys⟩ := x
    obtain ⟨σ, hσ⟩ : ∃ σ : Bool, xs receiver = σ := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : F.Carrier d, ys receiver = m := ⟨_, rfl⟩
    dsimp only; simp only [ddhOTReceiverSimWithCoinsOf]; rw [hσ, hm]
    let q := F.order d
    let g := F.generator d
    let e := (BitString.binaryValue rBits : ZMod q) • g +
      (BitString.binaryValue sBits : ZMod q) • (BitString.binaryValue aBits : ZMod q) • g
    change _ = F.ddhOTReceiverViewWords d (ddhOTReceiverViewWith σ bBits
      ((BitString.binaryValue aBits : ZMod q) • g)
      (if σ then (((BitString.binaryValue kBits : ZMod q) • g,
          (BitString.binaryValue cBits : ZMod q) • g),
          (e, (BitString.binaryValue bBits : ZMod q) • e + m))
        else ((e, (BitString.binaryValue bBits : ZMod q) • e + m),
          (((BitString.binaryValue kBits : ZMod q) • g,
            (BitString.binaryValue cBits : ZMod q) • g)))))
    cases σ <;> simp only [ddhOTReceiverSimWords, ddhOTReceiverViewWords, ddhOTReceiverViewWith,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ### Empty and full coalitions -/

/-- When no party is corrupted, `SimulatorFamily.empty` reproduces `ddhOTProbProtocol`'s real joint
law exactly. -/
theorem idealJoint_ddhOTProb_empty (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) ∅
        (SimulatorFamily.empty F.ddhOTProbFamily n d) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld ∅ x := by
  simp only [ddhOTProbProtocol, evalWith_ddhOTProtocolWith, Protocol.realJoint, eval_idealJoint,
    otFunctionality, Functionality.ofDeterministic, SimulatorFamily.empty, pmf_norm, Prod.map, id]
  have hconst (raw₀ : DDHOTSenderBitCoins) (bBits : List Bool) :
      (Finset.restrict ∅ (ddhOTViewsWith (F.generator d)
          (DDHOTSenderBitCoins.toSenderCoins (F.order d))
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) x raw₀ bBits),
        otOutputs x) =
        ((fun i : (∅ : Finset (Fin 2)) => isEmptyElim i), otOutputs x) :=
    Prod.ext (funext fun i => nomatch i.property) rfl
  simp only [hconst, PMF.bind_const]

/-- Parties `0` and `1` as members of `Finset.univ`. -/
private abbrev senderUniv : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
private abbrev receiverUniv : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩

/-- Simulator for `I = Finset.univ` (both parties corrupted): receives both parties' inputs and
runs the honest fair-coin protocol `ddhOTProbProtocol` directly on raw bit-string coins. -/
@[expose] noncomputable def ddhOTFullSimProb :
    SimulatorFamily F.ddhOTProbFamily Finset.univ :=
  fun n d xI _ => do
    let c₀ ← F.sampleDDHOTSenderBitCoins n d
    let bBits ← F.sampleExpBits n d
    return Finset.univ.restrict (ddhOTViewsWith (F.generator d)
      (DDHOTSenderBitCoins.toSenderCoins (F.order d))
      (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d)))
      (fun i => xI ⟨i, Finset.mem_univ i⟩) c₀ bBits)

/-- View words produced by `ddhOTFullSimProb` on six `sampleExpBits` draws. -/
private def ddhOTFullSimWords (d : F.Desc) (m : F.Carrier d × F.Carrier d) (σ : Bool)
    (aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits : List Bool)
    (i : (Finset.univ : Finset (Fin 2))) : DDHOTViewWords i :=
  let q := F.order d
  let g := F.generator d
  let a := BitString.binaryValue aBits
  let r₀ := BitString.binaryValue r₀Bits
  let s₀ := BitString.binaryValue s₀Bits
  let r₁ := BitString.binaryValue r₁Bits
  let s₁ := BitString.binaryValue s₁Bits
  let b := BitString.binaryValue bBits
  let u := (a : ZMod q) • g
  let v := (b : ZMod q) • g
  let uSubV := u - v
  let w₀ := cond σ uSubV v
  let w₁ := cond σ v uSubV
  let e₀ := (r₀ : ZMod q) • g + (s₀ : ZMod q) • u
  let c₀ := (r₀ : ZMod q) • w₀ + (s₀ : ZMod q) • ((a : ZMod q) • w₀) + m.1
  let e₁ := (r₁ : ZMod q) • g + (s₁ : ZMod q) • u
  let c₁ := (r₁ : ZMod q) • w₁ + (s₁ : ZMod q) • ((a : ZMod q) • w₁) + m.2
  Fin.cases (motive := fun j => DDHOTViewWords j)
    ⟨F.encode d m.1, F.encode d m.2, aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits,
      F.encode d w₀, F.encode d w₁⟩
    (fun _ => ⟨σ, bBits, F.encode d u, F.encode d e₀, F.encode d c₀, F.encode d e₁,
      F.encode d c₁⟩)
    i.val

/-- `ddhOTFullSimProb` is uniform strict PPT for `ddhOTEncoding`. -/
theorem isPPT_ddhOTFullSimProb : F.ddhOTFullSimProb.IsPPT F.ddhOTEncoding := by
  let E := F.ddhOTEncoding
  refine F.isPPTOn_sampleExpBits_six
    (W := fun x aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits =>
      encDPi (fun i : (Finset.univ : Finset (Fin 2)) => E.view.enc i.val)
        (F.ddhOTFullSimWords x.desc (x.inputs senderUniv) (x.inputs receiverUniv)
          aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits))
    (fun {γ encγ x aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits}
        hx hd hg haBits hr₀Bits hs₀Bits hr₁Bits hs₁Bits hbBits => ?_)
    (fun _ => by simp only [ddhOTFullSimProb, sampleDDHOTSenderBitCoins, pmf_norm]; rfl)
    fun x aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits => ?_
  · have hm := E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E hx) senderUniv
    have hσ : ComputableInPolyTime (fun c => ((x c).inputs receiverUniv : Bool)) encγ encBool :=
      E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E hx) receiverUniv
    refine (ComputableInPolyTime.dpi fun ⟨j, hj⟩ => ?_).encoding_comp
    fin_cases j
    · refine encDDHOTSenderViewWords_mk_polyTime hm.fst' hm.snd' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop
    · refine encDDHOTReceiverViewWords_mk_polyTime hσ ?_ ?_ ?_
        (computableInPolyTime_encode_add hd ?_ hm.fst') ?_
        (computableInPolyTime_encode_add hd ?_ hm.snd') <;> fun_prop
  · change encDPi (fun i : (Finset.univ : Finset (Fin 2)) => E.view.enc i.val) _ =
      encDPi (fun i : (Finset.univ : Finset (Fin 2)) => E.view.enc i.val) _
    refine congrArg (encDPi _) (funext fun ⟨j, hj⟩ => ?_)
    obtain ⟨n, d, xs, ys⟩ := x
    let q := F.order d
    let g := F.generator d
    obtain ⟨σ, hσ⟩ : ∃ σ : Bool, xs receiverUniv = σ := ⟨_, rfl⟩
    let c₀ : DDHOTSenderBitCoins := ⟨aBits, r₀Bits, s₀Bits, r₁Bits, s₁Bits⟩
    fin_cases j
    · change F.ddhOTFullSimWords d (xs senderUniv) (xs receiverUniv)
          aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits ⟨0, hj⟩ =
        F.ddhOTSenderViewWords d (ddhOTSenderViewWith (xs senderUniv) c₀
          (ddhOTReceiverMsg g (xs receiverUniv) (BitString.binaryValue bBits : ZMod q)
            ((c₀.toSenderCoins q).exponent • g)))
      rw [hσ]
      cases σ <;> simp only [ddhOTFullSimWords, ddhOTSenderViewWords, ddhOTSenderViewWith,
        DDHOTSenderBitCoins.toSenderCoins, ddhOTReceiverMsg, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · change F.ddhOTFullSimWords d (xs senderUniv) (xs receiverUniv)
          aBits r₀Bits s₀Bits r₁Bits s₁Bits bBits ⟨1, hj⟩ =
        F.ddhOTReceiverViewWords d (ddhOTReceiverViewWith (xs receiverUniv) bBits
          ((c₀.toSenderCoins q).exponent • g)
          (ddhOTSenderReplyUnchecked g (xs senderUniv) (c₀.toSenderCoins q)
            (ddhOTReceiverMsg g (xs receiverUniv) (BitString.binaryValue bBits : ZMod q)
              ((c₀.toSenderCoins q).exponent • g))))
      rw [hσ]
      cases σ <;> simp only [ddhOTFullSimWords, ddhOTReceiverViewWords, ddhOTReceiverViewWith,
        DDHOTSenderBitCoins.toSenderCoins, ddhOTSenderReplyUnchecked, ddhOTEncryptBranch,
        ddhOTReceiverMsg, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- When both parties are corrupted, `ddhOTFullSimProb` reproduces `ddhOTProbProtocol`'s real joint
law exactly. -/
theorem idealJoint_ddhOTProb_univ (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) Finset.univ
        (F.ddhOTFullSimProb n d) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld Finset.univ x := by
  simp only [ddhOTProbProtocol, evalWith_ddhOTProtocolWith, Protocol.realJoint, eval_idealJoint,
    otFunctionality, Functionality.ofDeterministic, ddhOTFullSimProb, pmf_norm, Prod.map, id]
  rfl

/-! ### Security -/

/-- **Concrete statistical sender security of `ddhOTProbFamily`**: against a corrupted sender
(`{0}`), every environment `Z`—with no running-time bound and no computational assumption—has
advantage at most `2 / 2 ^ n` between the fair-coin real game and the ideal game with
`ddhOTSenderSimProb` (`1 / 2 ^ n` from the honest receiver's `sampleExpBits` draw plus `1 / 2 ^ n`
from the simulator's `bBits` draw, while the sender's five raw bit strings are drawn from the exact
same law in both games). -/
theorem advantage_ddhOTProbSenderGame_le (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {0}) (n : ℕ) :
    Game.advantage (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {0} Z n)
      (F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {0}
        F.ddhOTSenderSimProb Z n) ≤ 2 / 2 ^ n := by
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, ddhOTProbProtocol,
    evalWith_ddhOTProtocolWith, Protocol.realJoint, eval_idealJoint, otFunctionality,
    Functionality.ofDeterministic, ddhOTSenderSimProb, pmf_norm, Prod.map, id, restrict_singleton]
  peel_binds d
  simp only [d_mem, ↓reduceDIte]
  peel_binds c
  let q := F.order d
  let g := F.generator d
  let realMid : Game :=
    (ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun raw₀ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        ProbComp.eval (Z.guess n d c.state
          (singletonView (ddhOTSenderViewWith (c.inputs 0) raw₀
            (ddhOTReceiverMsg g (c.inputs 1) b ((raw₀.toSenderCoins q).exponent • g))),
            otOutputs c.inputs))
  let idealMid : Game :=
    (ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun raw₀ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
        ProbComp.eval (Z.guess n d c.state
          (ddhOTSenderSimWithCoinsOf (C₁ := List Bool) g (DDHOTSenderBitCoins.toSenderCoins q)
            raw₀ b (Finset.restrict {0} c.inputs), otOutputs c.inputs))
  have hmid : realMid = idealMid := by
    have h := idealJoint_ddhOT_sender_with (C₁ := List Bool) g q
      (F.sampleDDHOTSenderBitCoins n d) (DDHOTSenderBitCoins.toSenderCoins q) c.inputs
    simpa only [realMid, idealMid, pmf_norm] using
      congrArg (fun p => p.bind (Z.guess n d c.state · |>.eval)) h.symm
  game_trans [realMid, idealMid] using [_, hmid, _]
  · refine (?_ : _ ≤ (1 : ℝ≥0) / 2 ^ n)
    peel_binds raw₀
    exact F.advantage_bind_sampleExpBits_le n d fun b =>
      ProbComp.eval (Z.guess n d c.state
        (singletonView (ddhOTSenderViewWith (c.inputs 0) raw₀
          (ddhOTReceiverMsg g (c.inputs 1) b ((raw₀.toSenderCoins q).exponent • g))),
          otOutputs c.inputs))
  · refine (?_ : _ ≤ (1 : ℝ≥0) / 2 ^ n)
    rw [Game.advantage_comm]
    peel_binds raw₀
    exact F.advantage_bind_sampleExpBits_le n d fun b =>
      ProbComp.eval (Z.guess n d c.state
        (ddhOTSenderSimWithCoinsOf (C₁ := List Bool) g (DDHOTSenderBitCoins.toSenderCoins q)
          raw₀ b (Finset.restrict {0} c.inputs), otOutputs c.inputs))
  · exact le_of_eq (by ring)

/-- Step toward the corrupted-sender case of [BonehShoup2023], Section 23.5.7.2, Theorem 23.7
(pp. 1058, 1060), not the cited result: this proves two-stage stand-alone
`ProtocolFamily.SemiHonestSecure` at `{0}` for the checked per-branch-coin variant
`ddhOTProbFamily` rather than Section 23.5.6 interactive emulation of `F_ot` for Figure 23.17
(#5829, #5293). `F.ddhOTProbFamily` is semi-honest secure against a corrupted sender (`{0}`) for
every setup law `setup`, with no hardness assumption (`advantage_ddhOTProbSenderGame_le`,
`≤ 2 / 2 ^ n`). -/
theorem ddhOTProbFamily_semiHonestSecure_sender (setup : ℕ → PMF F.Desc) :
    F.ddhOTProbFamily.SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup {0} F.ddhOTEncoding :=
  ⟨F.ddhOTSenderSimProb, F.isPPT_ddhOTSenderSimProb, fun Z _ => by
    negligible using F.advantage_ddhOTProbSenderGame_le setup Z⟩

/-- **Concrete receiver reduction bound for `ddhOTProbFamily`**: against a corrupted receiver
(`{1}`), every environment `Z` has advantage between the fair-coin real game and the ideal game
with `ddhOTReceiverSimProb` at most the DDH advantage of `ddhOTReceiverToDDHDistinguisher setup Z`
plus `14 / 2 ^ n` (`9 / 2 ^ n` from `advantage_ddhOTReceiverGame_le` plus `5 / 2 ^ n` from
`advantage_bind_ddhOTReceiverSimProb_le`, with zero loss on the receiver's raw coin bit string). -/
theorem advantage_ddhOTProbReceiverGame_le (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1}) (n : ℕ) :
    Game.advantage (F.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {1} Z n)
        (F.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (F.Carrier d)) setup {1}
          F.ddhOTReceiverSimProb Z n) ≤
      Game.advantage (F.ddhRealGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n)
        (F.ddhRandomGame setup (F.ddhOTReceiverToDDHDistinguisher setup Z) n) + 14 / 2 ^ n := by
  refine ((Game.advantage_triangle _ _ _).trans (add_le_add
    (F.advantage_ddhOTReceiverGame_le setup Z n)
    (ProtocolFamily.advantage_idealGame_le
      (F.advantage_bind_ddhOTReceiverSimProb_le n) Z))).trans_eq (by ring)

/-- Step toward [BonehShoup2023], Section 23.5.7.2, Theorem 23.7 (p. 1058), not the cited result:
this proves two-stage stand-alone `ProtocolFamily.SemiHonestSecure` for the checked
per-branch-coin variant `ddhOTProbFamily` rather than execution indistinguishability against
interactive report/control environments implementing `F_ot` in the restricted framework of
Section 23.5.6 (pp. 1054–1056) for Figure 23.17 (#5829, #5293).

Under `F.DDH setup`, `F.ddhOTProbFamily`—whose parties draw raw fair-coin bit strings via
`sampleExpBits` and record those unreduced bit strings in `PartyView.coins`, as in Remark 23.5
(p. 1059) and [Lindell2017], Section 4.2, Definition 4.1 (p. 7)—satisfies
`ProtocolFamily.SemiHonestSecure` across every static coalition `I : Finset (Fin 2)` with
certified uniform strict-PPT simulators and DDH reduction:
* `I = ∅` (no corruption): exact simulation (`SimulatorFamily.empty`, advantage `0`);
* `I = {0}` (corrupted sender): unconditional statistical simulation (`ddhOTSenderSimProb`,
  advantage `≤ 2 / 2 ^ n`);
* `I = {1}` (corrupted receiver): computational simulation (`ddhOTReceiverSimProb`) via the
  certified reduction `ddhOTReceiverToDDHDistinguisher` (advantage `≤ ddhAdv + 14 / 2 ^ n`);
* `I = Finset.univ` (full corruption): exact simulation (`ddhOTFullSimProb`, advantage `0`). -/
theorem DDH.ddhOTProbFamily_semiHonestSecure {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) (I : Finset (Fin 2)) :
    F.ddhOTProbFamily.SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (F.Carrier d)) setup I F.ddhOTEncoding := by
  have hcases : ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by decide
  rcases hcases I with rfl | rfl | rfl | rfl
  · exact ProtocolFamily.SemiHonestSecure.of_perfect
      (SimulatorFamily.isPPT_empty _) F.idealJoint_ddhOTProb_empty
  · exact F.ddhOTProbFamily_semiHonestSecure_sender setup
  · refine ⟨F.ddhOTReceiverSimProb, F.isPPT_ddhOTReceiverSimProb, fun Z hZ => ?_⟩
    have := hDDH (F.ddhOTReceiverToDDHDistinguisher setup Z)
      (F.isPPT_ddhOTReceiverToDDHDistinguisher hZ)
    negligible using F.advantage_ddhOTProbReceiverGame_le setup Z
  · exact ProtocolFamily.SemiHonestSecure.of_perfect
      F.isPPT_ddhOTFullSimProb F.idealJoint_ddhOTProb_univ

/-! ### All-coalition simulator dispatcher and pointwise sender bound -/

/-- All-4-coalition simulator dispatcher for fair-coin `F.ddhOTProbProtocol n d`, reusing
`ddhOTReceiverSimProb`, `ddhOTSenderSimProb`, `ddhOTFullSimProb`, and `SimulatorFamily.empty`. -/
noncomputable def ddhOTProbSimAll (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h1 : J = {1} then h1 ▸ F.ddhOTReceiverSimProb n d
  else if h0 : J = {0} then h0 ▸ F.ddhOTSenderSimProb n d
  else if hu : J = Finset.univ then hu ▸ F.ddhOTFullSimProb n d
  else
    ((show ∀ K : Finset (Fin 2), K ≠ {1} → K ≠ {0} → K ≠ Finset.univ → K = ∅ by decide)
      J h1 h0 hu) ▸ SimulatorFamily.empty F.ddhOTProbFamily n d

/-- Receiver-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_receiver (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    F.ddhOTProbSimAll n d {1} = F.ddhOTReceiverSimProb n d := by
  simp [ddhOTProbSimAll]

/-- Sender-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_sender (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    F.ddhOTProbSimAll n d {0} = F.ddhOTSenderSimProb n d := by
  simp [ddhOTProbSimAll, show ({0} : Finset (Fin 2)) ≠ {1} by decide]

/-- Full-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_univ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    F.ddhOTProbSimAll n d Finset.univ = F.ddhOTFullSimProb n d := by
  simp [ddhOTProbSimAll, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide]

/-- Empty-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_empty (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    F.ddhOTProbSimAll n d ∅ = SimulatorFamily.empty F.ddhOTProbFamily n d := by
  simp [ddhOTProbSimAll, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide]

/-- For every coalition `J ∉ {{0}, {1}}`, `F.ddhOTProbSimAll n d J` reproduces the real joint
distribution of `F.ddhOTProbProtocol n d` identically. -/
theorem idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {J : Finset (Fin 2)} (h1 : J ≠ {1}) (h0 : J ≠ {0})
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J (F.ddhOTProbSimAll n d J) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld J x := by
  by_cases hu : J = Finset.univ
  · subst hu
    rw [ddhOTProbSimAll_univ]
    exact F.idealJoint_ddhOTProb_univ n d x
  · obtain rfl : J = ∅ :=
      (show ∀ K : Finset (Fin 2), K ≠ {1} → K ≠ {0} → K ≠ Finset.univ → K = ∅ by decide)
        J h1 h0 hu
    rw [ddhOTProbSimAll_empty]
    exact F.idealJoint_ddhOTProb_empty n d x

/-- Pointwise statistical sender privacy of `F.ddhOTProbProtocol n d` (`≤ 2 / 2 ^ n`), derived
directly from `F.advantage_ddhOTProbSenderGame_le`. -/
theorem semiHonestAdvantage_ddhOTProb_sender_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    semiHonestAdvantage (F.ddhOTProbProtocol n d) noOracleWorld (otFunctionality (F.Carrier d))
      {0} (F.ddhOTSenderSimProb n d) x D ≤ 2 / 2 ^ n := by
  classical
  let Z : Environment F.ddhOTProbFamily (fun _ => PMF.pure d) {0} :=
    { choose := fun _ d' hd' =>
        have h : d' = d := (PMF.mem_support_pure_iff _ _).mp hd'
        pure ⟨h ▸ x, []⟩
      guess := fun _ d' _ r =>
        if h : d' = d then D (h ▸ r) else pure false }
  have h := F.advantage_ddhOTProbSenderGame_le (fun _ => PMF.pure d) Z n
  rw [Game.advantage_comm] at h
  simpa only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
    PrimeOrderGroupFamily.ddhOTProbFamily, semiHonestAdvantage, Z, pmf_norm,
    PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte] using h

end Cslib.Crypto.PrimeOrderGroupFamily
