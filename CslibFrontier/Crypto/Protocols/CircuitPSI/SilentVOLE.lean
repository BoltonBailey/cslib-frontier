/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CircuitPSI.Realization
public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse

/-!
# Silent-VOLE Instantiation for RS-OPPRF and VOLE Circuit-PSI

Instantiates the generic `VOLERealization` correctness and corrupt-sender NPROM security lifts of
two-stage Rindal–Schoppmann VOLE-OPPRF
(`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Realization`) and composed VOLE Circuit-PSI
(`CslibFrontier.Crypto.Protocols.CircuitPSI.Realization`) with both concrete 3-layer Silent-VOLE
constructions (`CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE` and
`CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse`, grounded in [RindalSchoppmann2021],
[GarimellaPinkasRosulekTrieuYanai2021], [BoyleCouteauGilboaIshaiKohlScholl2019], and
[BoyleCGIKS2019]):

* **Forward Silent-VOLE correctness (`[CharP F 2]`):** plugs `silentVoleRealization` into
  `OPPRF.rsOpprf_correct_closeTo_of_vole` and `circuitPSIVole_correct_closeTo_of_vole`, bounding
  output total-variation error by `ot1.failProb + t * ot2.failProb` plus the ideal-VOLE protocol
  error (`rsOpprf_forwardSilentVole_correct_closeTo`,
  `circuitPSIVole_forwardSilentVole_correct_closeTo`).
* **Reverse-Gilboa Silent-VOLE correctness (arbitrary finite `[CommRing F]`):** plugs
  `revSilentVoleRealization` into `OPPRF.rsOpprf_correct_closeTo_of_vole` and
  `circuitPSIVole_correct_closeTo_of_vole` with no `CharP F 2` restriction, bounding output
  total-variation error by `t * ot1.failProb + t * ot2.failProb` plus the ideal-VOLE protocol
  error (`rsOpprf_revSilentVole_correct_closeTo`, `circuitPSIVole_revSilentVole_correct_closeTo`).
* **Non-compressive statistical (`CloseTo`) corrupt-sender NPROM step lemmas (arbitrary finite
  `[CommRing F]`):** composes `revSilentVoleRealization` and `revSilentVoleFsReceiverSim` with
  the RS-OPPRF and Circuit-PSI realization lifts, discharging `fsVoleCorruptReceiverAdvantage` via
  `revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo` under caller-supplied `CloseTo`
  (total-variation) bounds `εOT1`, `εOT2`, `εLPN`. These `_of_closeTo` step lemmas fall short of
  compressive Silent-VOLE security (`t ≪ mBase`), which requires `IsOraclePPT` composition against
  `VOLE.SilentVOLE.UniformReverse` and registered `RingDualLPN`/`SampledOTSenderInd` (#5293,
  #13167).

This is an original instantiation composing the library's existing RS-OPPRF, Circuit-PSI, and
3-layer Silent-VOLE modules; no correspondence to a numbered theorem of the cited papers is
claimed.

## Scope and limitations

* **Corrupt-VOLE-sender (RS-OPPRF / Circuit-PSI receiver) privacy at `dPprf ≥ 1` is strictly
  computational:** any `dPprf ≥ 1` GGM PPRF is information-theoretically distinguishable with
  advantage at least `1 / 2`, so a statistical `CloseTo` premise cannot apply in the non-degenerate
  regime. Asymptotic uniform strict-PPT `F_sVOLE` security is proven in
  `CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformReverse` via
  `RevSilentVOLEFamily.negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg`, and uniform
  `IsOraclePPT` PROM/NPROM composition as well as replacing the ideal `F_EQ` gate
  (`idealEqMuxDist`) are tracked under #5293 and #13167.
* **Statistical `hLPN` non-compressive / high-entropy regime:** the corrupt-VOLE-receiver
  (RS-OPPRF / Circuit-PSI sender) NPROM bounds discharge the all-distinguisher `VOLERealization`
  premise via `revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo` under statistical
  (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN`. Statistical dual-LPN (`hLPN`) holds in the
  non-compressive / high-entropy regime (e.g., `t ≥ mBase`), whereas compressive Silent-VOLE
  (`t ≪ mBase`) relies on computational dual-LPN
  (`RevSilentVOLEFamily.negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn`) and requires an
  `IsOraclePPT` random-oracle layer (#5293, #13167).
* **Declared-transcript / declared-state Base-OT semantics, ideal `F_EQ`, and inherited model/trace
  omissions:** inherits `BaseOTScheme`'s declared-transcript / declared-state views,
  `VOLE.SilentVOLE.Reverse`'s omission of `uDist`'s internal sampling coins from the sender trace,
  `CircuitPSI.Realization`'s ideal `F_EQ` gate (`idealEqMuxDist`, #13167), and `CircuitPSI.VOLE`'s
  inherited boundaries (`CircuitPSIVoleValid`, explicit seed leakage, uncertified simulators,
  query-bounded unbounded-time distinguishers, double `baseOkvs.failBound` in corrupt-sender NPROM,
  and omitted RO-recomputable RS-OPPRF fields).
* **Algebraic requirements:** Reverse-Gilboa correctness and corrupt-sender NPROM bounds hold
  over arbitrary finite `[CommRing F]` (with `[NeZero dDelta]` for security); Forward Silent-VOLE
  correctness requires `[CharP F 2]`. Concrete non-vacuity witnesses exercising all six theorems
  (including genuinely failing OT and strict `< 1` bounds) live in
  `CslibFrontierTests.Crypto.VOLE`.

## Main results

All declarations live in namespace `Cslib.Crypto.Protocols.CircuitPSI`.

* `rsOpprf_forwardSilentVole_correct_closeTo`, `rsOpprf_revSilentVole_correct_closeTo`:
  statistical TV output correctness for Forward and Reverse-Gilboa Silent-VOLE RS-OPPRF.
* `rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound_of_closeTo`:
  non-compressive statistical (`CloseTo`) step lemma for Reverse-Gilboa Silent-VOLE RS-OPPRF
  corrupt-sender marginal NPROM privacy over arbitrary finite `[CommRing F]` (falls short of
  compressive Silent-VOLE security; #5293, #13167).
* `circuitPSIVole_forwardSilentVole_correct_closeTo`,
  `circuitPSIVole_revSilentVole_correct_closeTo`: statistical TV joint outcome correctness
  (`⟨out₀, out₁, senderView.seed, receiverView.seed⟩` against `circuitPSIFunctionality`) for
  Forward and Reverse-Gilboa Silent-VOLE Circuit-PSI.
* `circuitPSIVole_revSilentVole_sender_nprom_bound_of_closeTo`:
  non-compressive statistical (`CloseTo`) step lemma for Reverse-Gilboa Silent-VOLE Circuit-PSI
  corrupt-sender joint NPROM security over arbitrary finite `[CommRing F]` (falls short of
  compressive Silent-VOLE security; #5293, #13167).

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.CircuitPSI

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE
open Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Silent-VOLE Instantiations for Two-Stage RS-OPPRF -/

section RsOpprfInstantiations

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg dDelta dPprf t κ : ℕ}

/-- **Forward Silent-VOLE RS-OPPRF Correctness (`[CharP F 2]`):** statistical TV output closeness
within `ot1.failProb + t * ot2.failProb + rsOpprfCorrectBound`. -/
theorem rsOpprf_forwardSilentVole_correct_closeTo [CharP F 2]
    {Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [Fintype Seed1] [Nonempty Seed1]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole C (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist)
        baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      ((ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        OPPRF.rsOpprfCorrectBound C baseOkvs progOkvs) :=
  (OPPRF.rsOpprf_correct_closeTo_of_vole (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist)
    baseOkvs progOkvs sIn rIn hsInj hrInj).mono
    (add_le_add (silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist)
      le_rfl)

/-- **Reverse-Gilboa Silent-VOLE RS-OPPRF Correctness (arbitrary finite `[CommRing F]`):**
statistical TV output closeness within `t * ot1.failProb + t * ot2.failProb + rsOpprfCorrectBound`.
-/
theorem rsOpprf_revSilentVole_correct_closeTo {TrS1 TrR1 TrS2 TrR2 : Type}
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      (OPPRF.rsOpprfRealOutputsOfVole C (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
        baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (OPPRF.rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      (((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        OPPRF.rsOpprfCorrectBound C baseOkvs progOkvs) :=
  (OPPRF.rsOpprf_correct_closeTo_of_vole (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    baseOkvs progOkvs sIn rIn hsInj hrInj).mono
    (add_le_add (revSilentVoleRealization_valid_fail_le bd ot1 G2 leaf ot2 Hmat uDist) le_rfl)

/-- Non-compressive statistical (`CloseTo`) step lemma for Reverse-Gilboa Silent-VOLE RS-OPPRF
corrupt-sender marginal NPROM privacy; falls short of compressive Silent-VOLE security (which
requires `IsOraclePPT` composition against `VOLE.SilentVOLE.UniformReverse` and registered
`RingDualLPN`/`SampledOTSenderInd`, tracked under #5293 and #13167). Holds over any finite
commutative ring `F` (`[NeZero dDelta]`), under declared-transcript / declared-state Base-OT
semantics and statistical (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN` (non-vacuous in the
non-compressive / high-entropy regime, e.g., `t ≥ mBase`). -/
theorem rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound_of_closeTo
    {TrS1 TrR1 TrS2 TrR2 : Type} [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin mBase → F)) εLPN)
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (sIn : OPPRF.RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hrInj : Function.Injective rIn) :
    Game.OracleAdvBound
      (Cslib.memoize fun _ : OPPRF.RsOpprfQuery K F => PMF.uniformOfFintype F)
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : OPPRF.RsOpprfQuery K F => PMF.uniformOfFintype F)
        ((OPPRF.rsOpprfFullSimSender C nS mBase mProg
          (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
          baseSeedComp progSeedComp).sim sIn PUnit.unit PUnit.unit) [])
      (OPPRF.rsOpprfRealSenderViewOfVole C
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) baseOkvs progOkvs sIn rIn)
      (fun _ _ =>
        ((t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN) + (min baseOkvs.failBound 1).toNNReal) :=
  OPPRF.rsOpprf_of_vole_sender_marginal_privacy_nprom_bound
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
    (revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo bd ot1 simOT1S G2 leaf ot2 simOT2S
      Hmat uDist hOT1 hOT2 hLPN)
    baseOkvs progOkvs baseSeedComp progSeedComp hbaseSeed hprogSeed sIn rIn hrInj

end RsOpprfInstantiations

/-! ## 2. Silent-VOLE Instantiations for Composed VOLE Circuit-PSI -/

section CircuitPSIInstantiations

variable {ID F CSeed SeedBase SeedProg : Type} [DecidableEq ID] [CommRing F] [Fintype F]
  [DecidableEq F] {p : CuckooParams} {nS C' mBase mProg dDelta dPprf t κ : ℕ}
  (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
  (baseOkvs : SeededLinearOKVS F F SeedBase p.numBins mBase)
  (progOkvs : SeededLinearOKVS F F SeedProg (nS * p.numHashes) mProg)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- **Forward Silent-VOLE Circuit-PSI Joint Outcome Correctness (`[CharP F 2]`):** statistical TV
closeness of `⟨out₀, out₁, senderView.seed, receiverView.seed⟩` to `circuitPSIFunctionality` within
`ot1.failProb + t * ot2.failProb + circuitPSIVoleCorrectBound`. -/
theorem circuitPSIVole_forwardSilentVole_correct_closeTo [CharP F 2]
    {Seed1 TrS1 TrR1 TrS2 TrR2 : Type} [Fintype Seed1] [Nonempty Seed1]
    (bd : RingBitDecomp F dDelta) (G1 : PRG.Generator Seed1 (Fin t → F))
    (ot1 : BaseOTScheme dDelta Seed1 TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      (circuitPSIVoleRealOutputsOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn)
      (circuitPSIFunctionality (Fin C' → F) S senderIn recvIn)
      ((ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) :=
  (circuitPSIVole_correct_closeTo_of_vole S deriveQueryKey baseOkvs progOkvs
    (silentVoleRealization bd G1 ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn hValid hColl).mono
    (add_le_add (silentVoleRealization_valid_fail_le_ennreal bd G1 ot1 G2 leaf ot2 Hmat uDist)
      le_rfl)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- **Reverse-Gilboa Silent-VOLE Circuit-PSI Joint Outcome Correctness (arbitrary finite
`[CommRing F]`):** statistical TV closeness of `⟨out₀, out₁, senderView.seed, receiverView.seed⟩`
to `circuitPSIFunctionality` within
`t * ot1.failProb + t * ot2.failProb + circuitPSIVoleCorrectBound`. -/
theorem circuitPSIVole_revSilentVole_correct_closeTo {TrS1 TrR1 TrS2 TrR2 : Type}
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    (senderIn : List (ID × (Fin C' → F))) (recvIn : List ID)
    (hValid : CircuitPSIVoleValid S nS senderIn recvIn) {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      (circuitPSIVoleRealOutputsOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn)
      (circuitPSIFunctionality (Fin C' → F) S senderIn recvIn)
      (((t : ℝ≥0) * ot1.failProb + (t : ℝ≥0) * ot2.failProb : ℝ≥0) +
        circuitPSIVoleCorrectBound F S keyCollErr nS C' baseOkvs progOkvs) :=
  (circuitPSIVole_correct_closeTo_of_vole S deriveQueryKey baseOkvs progOkvs
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist) senderIn recvIn hValid hColl).mono
    (add_le_add (revSilentVoleRealization_valid_fail_le bd ot1 G2 leaf ot2 Hmat uDist) le_rfl)

-- game-spelling: exempt[ennreal-in-signature] (matches CircuitPSI.Realization keyCollErr)
/-- Non-compressive statistical (`CloseTo`) step lemma for Reverse-Gilboa Silent-VOLE Circuit-PSI
corrupt-sender joint NPROM security; falls short of compressive Silent-VOLE security (which
requires `IsOraclePPT` composition against `VOLE.SilentVOLE.UniformReverse` and registered
`RingDualLPN`/`SampledOTSenderInd`, tracked under #5293 and #13167). Holds over any finite
commutative ring `F` (`[NeZero dDelta]`), under declared-transcript / declared-state Base-OT
semantics and statistical (`CloseTo`) bounds `εOT1`, `εOT2`, `εLPN` (non-vacuous in the
non-compressive / high-entropy regime, e.g., `t ≥ mBase`). -/
theorem circuitPSIVole_revSilentVole_sender_nprom_bound_of_closeTo {TrS1 TrR1 TrS2 TrR2 : Type}
    [NeZero dDelta]
    (bd : RingBitDecomp F dDelta) (ot1 : BaseOTScheme dDelta F TrS1 TrR1)
    (simOT1S : (Fin dDelta → Bool → F) → ProbComp TrS1)
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Hmat : Matrix (Fin mBase) (Fin (t * 2 ^ dPprf)) F) (uDist : ProbComp (Fin t → F))
    {εOT1 εOT2 εLPN : ℝ≥0}
    (hOT1 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot1.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT1S m)).map fun trS => (trS, fun i => m i (γ i))) εOT1)
    (hOT2 : ∀ m γ, CloseTo
      ((ProbComp.eval (ot2.exec m γ)).map fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (simOT2S m)).map fun trS => (trS, fun i => m i (γ i))) εOT2)
    (hLPN : CloseTo
      ((PMF.uniformOfFintype (Fin t → BitString dPprf)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin mBase → F)) εLPN)
    (cseedComp : ProbComp CSeed) (baseSeedComp : ProbComp SeedBase)
    (progSeedComp : ProbComp SeedProg) (hcseed : ProbComp.eval cseedComp = S.seedDist)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist)
    (keyCollErr : List (ID × (Fin C' → F)) → List ID → ℝ≥0∞)
    (hColl : ∀ senderIn recvIn, CircuitPSIVoleValid S nS senderIn recvIn →
      S.seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
        keyCollErr senderIn recvIn) :
    MPC.TwoPartyNPROMAdvBound
      (circuitPSIVoleRealSenderOfVole S deriveQueryKey nS C' baseOkvs progOkvs
        (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist))
      (circuitPSIFunctionalityComp (F := F) S C' cseedComp) 0
      (circuitPSIVoleFullSimSender (ID := ID) (F := F) (CSeed := CSeed) p C' mBase mProg
        (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat) baseSeedComp progSeedComp)
      (CircuitPSIVoleValid S nS)
      (fun senderIn recvIn _ _ =>
        ((t : ℝ≥0) * εOT1 + (t : ℝ≥0) * εOT2 + εLPN) +
          circuitPSIVoleSenderBound F S (keyCollErr senderIn recvIn) nS C' baseOkvs progOkvs) :=
  circuitPSIVole_of_vole_sender_nprom_bound
    (revSilentVoleRealization bd ot1 G2 leaf ot2 Hmat uDist)
    (revSilentVoleFsReceiverSim bd simOT1S G2 leaf simOT2S Hmat)
    (revSilentVole_fsVoleCorruptReceiverAdvantage_le_of_closeTo bd ot1 simOT1S G2 leaf ot2 simOT2S
      Hmat uDist hOT1 hOT2 hLPN)
    S deriveQueryKey baseOkvs progOkvs cseedComp baseSeedComp progSeedComp hcseed hbaseSeed
    hprogSeed keyCollErr hColl

end CircuitPSIInstantiations

end Cslib.Crypto.Protocols.CircuitPSI
