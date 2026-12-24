/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Composition
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Encodings
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.StepPPT

import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.Negligible

/-!
# Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-OT Composition for GMW

Concrete setup-averaged fair-coin reduction step toward #1212 (and #5293 for efficiency
certification): re-exports the modular composition and uniform strict-PPT certification layers in
`CslibFrontier/Crypto/Protocols/MPC/GMW/ProbDDH/` and instantiates them for deterministic and
randomized Boolean-circuit GMW protocols (`gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`) composed with `F.ddhOTProbProtocol nSec d`
(`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`) in `noOracleWorld`:

* `CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Composition`: static round-coalition indexing
  (`senderOracleRounds`, `AllReflOracleRounds`) and setup-averaged composition bounds
  (`advantage_bind_compose_ddhOTProb_le`, `advantage_bind_compose_ddhOTProb_le_mul_hybrid`,
  reflexive-oracle bounds).
* `CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Encodings` &
  `CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.StepPPT`: composed view encodings
  (`encDDHOTComposedGuessInput`), `OTBoolStepsPolyTime`, and uniform strict-PPT certificates
  (`isPPT_ddhOTProbRoundEnvProg`, `isPPT_ddhOTProbHybridDistinguisher`,
  `ddhOTProbRoundGuessSampler`, `DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb`).
* This module: `gmwDDHOTProbProtocol`, `gmwDDHOTProbRandomizedProtocol`, concrete setup-averaged
  and unconditional statistical bounds, GMW coin/message encodings and PPT witnesses, and
  fixed-circuit asymptotic `DDH` security corollaries.

## Scope and modeling boundaries

The concrete black-box reduction steps (`advantage_bind_compose_ddhOTProb_le`,
`advantage_gmwDDHOTProb_le`, `advantage_gmwDDHOTProbRandomized_le`) hold unconditionally for
arbitrary unbounded distinguishers `D` with unrestricted `ProbComp` simulators. Under `F.DDH setup`,
`DDH.negligible_advantage_gmwDDHOTProb` and `DDH.negligible_advantage_gmwDDHOTProbRandomized`
establish asymptotic `Negligible` security for fixed-circuit deterministic and randomized
plain-model fair-coin DDH-GMW against uniform strict-PPT distinguishers on
`encDDHOTComposedGuessInput` (fixed-circuit `setupSemiHonestAdvantage` steps toward #1212 and
#5293, not uniform circuit-family `ProtocolFamily.SemiHonestSecure` with PPT simulator
certification).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbSim`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedSim`,
  `Cslib.Crypto.Protocols.MPC.GMWOT14Coins`,
  `Cslib.Crypto.Protocols.MPC.GMWOT12CoinsWith`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12MessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12CoinsEnc`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedCoinsEnc`.

## Main results

* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_empty`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProbRandomized_le`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_gmwOT12SampleCoins`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_gmwOT12RandomizedSampleCoins`,
  `Cslib.Crypto.Protocols.MPC.otBoolStepsPolyTime_gmwOT12`,
  `Cslib.Crypto.Protocols.MPC.otBoolStepsPolyTime_gmwOT12Randomized`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProb`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProbRandomized`.

## References

Background references motivating the semi-honest GMW framework and fair-coin DDH oblivious
transfer (no primary-source theorem/section locators are claimed for this original composition
step):

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 23.5.7 (for the fair-coin DDH oblivious transfer in
  `CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### Plain-Model Fair-Coin DDH-GMW Instantiations -/

section ProbDDH

variable (F : PrimeOrderGroupFamily)

/-- Deterministic plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol (F.generator d) m n k C).compose (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbProtocol` (unrestricted `ProbComp` simulator). -/
@[expose] noncomputable def gmwDDHOTProbSim (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol (F.generator d) m n k C)
    (gmwGroupOTSim (F.generator d) m n k C I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for deterministic plain-model GMW
(`noOracleWorld`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`, no `IsPPTOn` claim;
step toward #1212 and #5293). See `DDH.negligible_advantage_gmwDDHOTProb` for the certified
asymptotic `DDH` corollary on uniform strict-PPT distinguishers. -/
theorem advantage_gmwDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m n k C
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTProtocol (F.generator d) m n k C) _ I
    (fun d => gmwGroupOTSim (F.generator d) m n k C I) x
    (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d)) D

/-- Unconditional statistical bound when no OT round has corrupted receiver `{1}`: with no DDH
assumption and against arbitrary unbounded distinguishers (unrestricted `ProbComp` simulator
`gmwDDHOTProbSim`, no `IsPPTOn` claim; step toward #1212 and #5293), the setup-averaged advantage
is at most `|senderOracleRounds I sc₀| * (2 / 2 ^ nSec)`. -/
theorem advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : PMF F.Desc) (nSec m n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) x D ≤
      ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec) :=
  fun D => by
    simpa only [hno, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add,
      add_zero] using
      advantage_gmwDDHOTProb_le F (fun _ => setup) nSec m n k C I (fun _ => x) (fun _ => D)

/-- Unconditional statistical negligibility in `nSec` whenever `receiverOracleRounds = ∅`
(`noOracleWorld`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`, no `IsPPTOn` claim, no DDH
assumption, unbounded distinguishers, fixed circuit `C`; step toward #1212 and #5293). -/
theorem negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    ∀ D : ℕ → _, Negligible fun nSec =>
        setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
          (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
          (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  intro D
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d m n k C) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 : ℕ) : ℝ≥0) / 2 ^ nSec :=
    fun nSec => by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec m n k C I hno (x nSec)
          (D nSec)
  negligible using hle

/-- Exact zero setup-averaged advantage for the empty coalition `I = ∅`. -/
theorem advantage_gmwDDHOTProb_empty (setup : PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) ∅
        (fun d => gmwDDHOTProbSim F nSec d m n k C ∅) x D = 0 := by
  intro D
  exact nonpos_iff_eq_zero.mp (by
    simpa only [senderOracleRounds_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using
      advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C ∅
        (receiverOracleRounds_empty _) x D)

/-- Randomized plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedProtocol (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbRandomizedProtocol` (unrestricted `ProbComp`
simulator). -/
@[expose] noncomputable def gmwDDHOTProbRandomizedSim (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
    (gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for randomized plain-model GMW and every
proper static coalition `I ≠ Finset.univ` (`noOracleWorld`, unrestricted `ProbComp` simulator
`gmwDDHOTProbRandomizedSim`, no `IsPPTOn` claim; step toward #1212 and #5293). See
`DDH.negligible_advantage_gmwDDHOTProbRandomized` for the certified asymptotic `DDH` corollary on
uniform strict-PPT distinguishers. -/
theorem advantage_gmwDDHOTProbRandomized_le (setup : ℕ → PMF F.Desc) (nSec m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C) _ I
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) x
    (fun d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d)) D

end ProbDDH

/-! ### Fixed-Circuit Plain-Model Fair-Coin DDH-GMW Efficiency & Asymptotic Security -/

section GMWPPT

open Turing.MultiTapeTM

/-- Party `i`'s composed coin type in `gmwOT14Protocol m n k C`. -/
abbrev GMWOT14Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k)) :
    Fin m → Type :=
  Schedule.ComposedCoins
    (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
    (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
      (gmwCircuitSchedule m n k C))
    (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))

/-- Party `i`'s composed coin type in `gmwOT12Protocol m n k C`, parameterized by the outer
`gmwOT14` coin family `Coins₁` (either `GMWOT14Coins` or `fun i => BitString coins × GMWOT14Coins …`
for the randomized variant). -/
abbrev GMWOT12CoinsWith (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k))
    (Coins₁ : Fin m → Type) : Fin m → Type :=
  Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool) Coins₁
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))

/-- Outer message encodings for `gmwOT12Schedule m n k C`: `encBitString n` on Step 1 input-share
messages and `encBool` on Step 3 output-reconstruction messages. -/
@[expose] noncomputable def gmwOT12MessageEncodings (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).OuterMessageEncodings :=
  Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 3 Bool)
      (fun _ => Schedule.OuterMessageEncodings.ofReplicateOracle (spec := otSpec Bool) ()
        (Function.Embedding.refl (Fin 2)) 3) _ <|
    Schedule.OuterMessageEncodings.compose (sc₂ := fun _ => twoPartyMulSchedule) (fun _ => ()) _ <|
      Schedule.OuterMessageEncodings.compose
        (sc₂ := fun _ => multiPartyMulSchedule m)
        (fun _ => (orderedPairs m).recOn
          (motive := fun L => (pairsSchedule L).OuterMessageEncodings) () fun _ _ ih => ih) _ <|
        Schedule.OuterMessageEncodings.append _
          ((allPairs m).recOn
            (motive := fun L => Schedule.OuterMessageEncodings
              (L.map fun a => Round.message (spec := sharedMulSpec m) a.1 a.2 (BitString n)))
            () fun _ _ ih => (encBitString n, ih)) <|
          Schedule.OuterMessageEncodings.append _
            (C.program.recOn
              (motive := fun {_} p => (GMWCircuit.progSchedule m p).OuterMessageEncodings) ()
              fun _ line ih =>
                Schedule.OuterMessageEncodings.append _ ih <|
                  match line with
                  | ⟨.const _, _⟩ | ⟨.not, _⟩ | ⟨.and, _⟩ | ⟨.or, _⟩ => ())
            ((GMWCircuit.outCoords m k).recOn
              (motive := fun L => (GMWCircuit.outCoordsSchedule m L).OuterMessageEncodings) ()
              fun coord _ ih =>
                Schedule.OuterMessageEncodings.append _
                  ((List.finRange m).recOn
                    (motive := fun L => Schedule.OuterMessageEncodings
                      (L.map fun a => Round.message (spec := sharedMulSpec m) a coord.1 Bool))
                    () fun _ _ ih' => (encBool, ih'))
                  ih)

/-- Coin encoding for party `i` in `gmwOT12Protocol m n k C` via nested
`Schedule.encComposedCoins`. -/
@[expose] noncomputable def gmwOT12CoinsEnc (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C) i ↪ List Bool :=
  Schedule.encComposedCoins
    (Schedule.encComposedCoins
      (Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
      (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)

/-- Coin encoding for party `i` in `gmwOT12RandomizedProtocol m coins n k C`. -/
@[expose] noncomputable def gmwOT12RandomizedCoinsEnc (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
      (fun j => BitString coins ×
        GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j) i ↪
      List Bool :=
  Schedule.encComposedCoins
    (encProd (encBitString coins)
      (Schedule.encComposedCoins
        (Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
        (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)

private theorem isPPTOn_uniform_of_equiv_fin_bool {α : Type} [Fintype α] [Nonempty α] {k : ℕ}
    (e : α ≃ (Fin k → Bool)) (enc : α ↪ List Bool) :
    IsPPTOn encUnit enc (fun _ : Unit => ProbComp.uniform α) := by
  have hk : IsPPTOn encUnit (encBitString k) (fun _ : Unit => ProbComp.uniform (BitString k)) :=
    isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const k).uniformBitString
  refine (hk.map (ComputableInPolyTime.of_finite e.symm)).congr fun _ => ?_
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_uniform]
  ext a
  rw [PMF.map_apply, tsum_eq_single (e a)]
  · simp [Fintype.card_congr e]
  · intro b hb
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, e.apply_symm_apply]) hb.symm

private theorem finite_subCoins {m : ℕ} {spec₁ : MultiOracleSpec}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    [∀ op s, Finite (Coins₂ op s)] :
    (sc₁ : Schedule m spec₁) → (i : Fin m) → Finite (Schedule.SubCoins Coins₂ sc₁ i)
  | [], _ => inferInstance
  | .message _ _ _ :: rest, i => finite_subCoins rest i
  | .oracle op parties :: rest, i => by
    have := finite_subCoins (Coins₂ := Coins₂) rest i
    have : Finite ((s : Fin (spec₁.arity op)) → parties s = i → Coins₂ op s) := Pi.finite
    infer_instance

attribute [local instance] finite_subCoins

@[local simp]
private theorem finiteMessages_append {m : ℕ} {spec : MultiOracleSpec} {sc₁ sc₂ : Schedule m spec} :
    (sc₁ ++ sc₂).FiniteMessages ↔ sc₁.FiniteMessages ∧ sc₂.FiniteMessages := by
  induction sc₁ with
  | nil => simp [Schedule.FiniteMessages]
  | cons r rest ih =>
    cases r with
    | message _ _ _ =>
      change (_ ∧ Schedule.FiniteMessages (rest ++ sc₂)) ↔ (_ ∧ _) ∧ _
      rw [ih, and_assoc]
    | oracle _ _ => exact ih

private theorem finiteMessages_embed {k m : ℕ} {spec : MultiOracleSpec} (parties : Fin k ↪ Fin m)
    {sc : Schedule k spec} (h : sc.FiniteMessages) :
    Schedule.FiniteMessages (sc.map (Round.embed parties)) := by
  induction sc with
  | nil => trivial
  | cons r _ ih =>
    cases r with
    | message _ _ _ => exact ⟨h.1, ih h.2⟩
    | oracle _ _ => exact ih h

private theorem finiteMessages_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : sc₁.FiniteMessages) (h₂ : ∀ op, (sc₂ op).FiniteMessages) :
    (Schedule.compose sc₂ sc₁).FiniteMessages := by
  induction sc₁ with
  | nil => trivial
  | cons r _ ih =>
    cases r with
    | message _ _ _ => exact ⟨h₁.1, ih h₁.2⟩
    | oracle op parties =>
      exact finiteMessages_append.2 ⟨finiteMessages_embed parties (h₂ op), ih h₁⟩

@[local simp]
private theorem finiteMessages_mapMsg {m : ℕ} {spec : MultiOracleSpec} {α Msg : Type} [Finite Msg]
    (s r : α → Fin m) (L : List α) :
    Schedule.FiniteMessages (L.map fun a => Round.message (spec := spec) (s a) (r a) Msg) := by
  induction L with
  | nil => trivial
  | cons _ _ ih => exact ⟨inferInstance, ih⟩

private theorem finiteMessages_gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).FiniteMessages := by
  have hprog : ∀ {ic g : ℕ} (prog : Program Boolean.signature ic g),
      (GMWCircuit.progSchedule m prog).FiniteMessages := by
    intro _ _ prog
    induction prog with
    | empty => trivial
    | gate _ line ih =>
      rcases line with ⟨op, _⟩
      cases op <;> simp [GMWCircuit.progSchedule, GMWCircuit.lineSchedule, Schedule.FiniteMessages,
        ih]
  have hout : ∀ L : List (Fin m × Fin k), (GMWCircuit.outCoordsSchedule m L).FiniteMessages := by
    intro L
    induction L with
    | nil => trivial
    | cons _ _ ih =>
      simp [GMWCircuit.outCoordsSchedule, GMWCircuit.gatherSchedule, Schedule.FiniteMessages, ih]
  have hpairs : ∀ L : List (OrderedPair m), (pairsSchedule L).FiniteMessages := by
    intro L
    induction L with
    | nil => trivial
    | cons _ _ ih => exact ih
  refine finiteMessages_compose (finiteMessages_compose (finiteMessages_compose ?_
    (fun _ => hpairs _)) (fun _ => trivial)) (fun _ => finiteMessages_seqBatchOTSchedule 3 Bool)
  exact finiteMessages_append.2 ⟨finiteMessages_mapMsg (Msg := BitString n) Prod.fst Prod.snd _,
    finiteMessages_append.2 ⟨hprog C.program, hout _⟩⟩

private noncomputable abbrev gmwOT14CoinsEnc (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    GMWOT14Coins m n k C i ↪ List Bool :=
  Schedule.encComposedCoins
    (Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
    (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)

private noncomputable abbrev bcr2CoinsEnc (s : Fin 2) : BCRCoins 2 Bool s ↪ List Bool :=
  Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool) (encBitString 2) (fun _ => encUnit) s

private theorem isPPTOn_gmwOT14SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT14CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT14Protocol m n k C).sampleCoins i) := by
  refine isPPTOn_iff_encoded.mpr <| isPPTOn_sampleCoins_compose
    (fun _ : Unit => (gmwCircuitProtocol m n k C).compose (fun _ => multiPartyMulProtocol m))
    (fun _ _ => twoPartyMulProtocol)
    (fun _ _ => Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
    (fun _ _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)
    (fun j => ?_) (fun _ s => isPPTOn_iff_encoded.mp ?_) i
  · refine isPPTOn_sampleCoins_compose (fun _ => gmwCircuitProtocol m n k C)
      (fun _ _ => multiPartyMulProtocol m) (fun _ _ => encPi (encPi encBool))
      (fun _ _ _ => encUnit)
      (fun _ => isPPTOn_iff_encoded.mp <| isPPTOn_uniform_of_equiv_fin_bool
        ((Equiv.curry (Fin n) (Fin (m - 1)) Bool).symm.trans
          (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))) _)
      (fun _ _ => isPPTOn_iff_encoded.mp (ComputableInPolyTime.const ()).isPPTOn) j
  · fin_cases s
    · exact isPPTOn_uniform_bool encUnit
    · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem isPPTOn_bcr2SampleCoins (s : Fin 2) :
    IsPPTOn encUnit (bcr2CoinsEnc s)
      (fun _ : Unit => (bcrOT1NProtocol 2 Bool).sampleCoins s) := by
  fin_cases s
  · exact isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const 2).uniformBitString
  · exact (ComputableInPolyTime.const ()).isPPTOn

/-- Fixed-circuit single-instance fair-coin (dyadic) coin-sampler witness on `encUnit` for
`gmwOT12Protocol m n k C` (with `m`, `n`, `k`, and `C` fixed outside `IsPPTOn`, suitable for
`.preprocess (.const ())` in fixed-circuit `DDH.negligible_advantage_gmwDDHOTProb`). -/
theorem isPPTOn_gmwOT12SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT12Protocol m n k C).sampleCoins i) :=
  isPPTOn_iff_encoded.mpr <| isPPTOn_sampleCoins_compose
    (fun _ => gmwOT14Protocol m n k C) (fun _ _ => bcrOT1NProtocol 2 Bool)
    (fun _ => gmwOT14CoinsEnc m n k C) (fun _ _ => bcr2CoinsEnc)
    (fun j => isPPTOn_iff_encoded.mp (isPPTOn_gmwOT14SampleCoins m n k C j))
    (fun _ s => isPPTOn_iff_encoded.mp (isPPTOn_bcr2SampleCoins s)) i

/-- Fixed-circuit single-instance fair-coin (dyadic) coin-sampler witness on `encUnit` for
`gmwOT12RandomizedProtocol m coins n k C` (with `m`, `coins`, `n`, `k`, and `C` fixed outside
`IsPPTOn`, suitable for `.preprocess (.const ())` in fixed-circuit
`DDH.negligible_advantage_gmwDDHOTProbRandomized`). -/
theorem isPPTOn_gmwOT12RandomizedSampleCoins (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12RandomizedCoinsEnc m coins n k C i)
      (fun _ : Unit => (gmwOT12RandomizedProtocol m coins n k C).sampleCoins i) :=
  isPPTOn_iff_encoded.mpr <| isPPTOn_sampleCoins_compose
    (fun _ => gmwOT14RandomizedProtocol m coins n k C)
    (fun _ _ => bcrOT1NProtocol 2 Bool)
    (fun _ j => encProd (encBitString coins)
      (gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
    (fun _ _ => bcr2CoinsEnc)
    (fun j => isPPTOn_sampleCoins_randomizedWrapper (ComputableInPolyTime.const coins)
      (fun _ => (gmwOT14Protocol m (n + coins) k
        (C.comp (xorPreludeCircuit m n coins))).mapInput
        (fun _ (xr : BitString n × BitString coins) => Fin.append xr.1 xr.2))
      (fun _ => gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
      (fun j' => isPPTOn_iff_encoded.mp
        (isPPTOn_gmwOT14SampleCoins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j'))
      j)
    (fun _ s => isPPTOn_iff_encoded.mp (isPPTOn_bcr2SampleCoins s)) i

private theorem finite_gmwOT12Coins (m n k : ℕ) (C : Circuit Boolean.signature (m * n) (m * k))
    (Coins₁ : Fin m → Type) [∀ i, Finite (Coins₁ i)] (i : Fin m) :
    Finite (GMWOT12CoinsWith m n k C Coins₁ i) := by
  have : ∀ (op : ot14Spec.Op) (s : Fin (ot14Spec.arity op)), Finite (BCRCoins 2 Bool s) :=
    fun _ s => by
      fin_cases s
      · exact inferInstanceAs (Finite (Fin 2 → Bool))
      · exact inferInstanceAs (Finite Unit)
  infer_instance

private theorem finite_gmwOT14Coins (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    Finite (GMWOT14Coins m n k C i) := by
  have : ∀ (op : (sharedMulSpec 2).Op) (s : Fin ((sharedMulSpec 2).arity op)),
      Finite (Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s) := fun _ s => by
    fin_cases s <;> exact inferInstanceAs (Finite _)
  infer_instance

attribute [local instance] finite_gmwOT14Coins finite_gmwOT12Coins

/-- Polynomial-time step witness for `gmwOT12Protocol m n k C`. -/
theorem otBoolStepsPolyTime_gmwOT12 (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    OTBoolStepsPolyTime (fun i => encProd (encBitString n) (gmwOT12CoinsEnc m n k C i))
      (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C)
      (gmwOT12Protocol m n k C).steps :=
  otBoolStepsPolyTime_of_finite _ _ _ _ (fun _ => inferInstance)
    (finiteMessages_gmwOT12Schedule m n k C)

/-- Polynomial-time step witness for `gmwOT12RandomizedProtocol m coins n k C`. -/
theorem otBoolStepsPolyTime_gmwOT12Randomized (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    OTBoolStepsPolyTime
      (fun i => encProd (encBitString n) (gmwOT12RandomizedCoinsEnc m coins n k C i))
      (fun _ => encBitString k)
      (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
      (gmwOT12RandomizedProtocol m coins n k C).steps :=
  otBoolStepsPolyTime_of_finite _ _ _ _ (fun _ => inferInstance)
    (finiteMessages_gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))

/-- Asymptotic `DDH` security corollary for fixed-circuit deterministic plain-model fair-coin
DDH-GMW (`gmwDDHOTProbProtocol`), for every static coalition `I : Finset (Fin m)`, every
polynomial-time input family `x`, and every uniform strict-PPT distinguisher `D` on
`encDDHOTComposedGuessInput`. Step toward #1212 and #5293 (fixed circuit `C`, deterministic input
family `x`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`). -/
theorem DDH.negligible_advantage_gmwDDHOTProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : DDHOTComposedDist F (fun d => gmwGroupOTSchedule (F.Carrier d) m n k C)
      (fun _ _ => BitString n)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit)
        (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C)) (gmwOT12Schedule m n k C))
      (fun _ _ => BitString k) I}
    (hD : IsPPTOn (encBitOTDDHOTGuessInput F (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C)
        (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  let sc₀ := gmwOT12Schedule m n k C
  let P (d : F.Desc) := (gmwOT12Protocol m n k C).compose fun _ => bitOTOfGroupOT (F.generator d)
  have _ := hDDH _ (isPPT_ddhOTProbHybridDistinguisher F sc₀.oracleRounds (gmwOT12Protocol m n k C)
    (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C) (fun _ => encBitString k)
    (gmwOT12MessageEncodings m n k C) (isPPTOn_gmwOT12SampleCoins m n k C)
    (otBoolStepsPolyTime_gmwOT12 m n k C) I hx hD)
  have hle (nSec : ℕ) := (advantage_bind_compose_ddhOTProb_le_mul_hybrid F setup nSec P
    (.ofDeterministic (circuitFunctionality m n k C)) I
    (fun d => gmwGroupOTSim (F.generator d) m n k C I) x
    (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d))
    D).trans_eq (show _ =
      ((dyadicSize sc₀.oracleRounds : ℕ) : ℝ≥0) *
          Game.advantage
            (F.ddhRealGame setup (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec)
            (F.ddhRandomGame setup (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec) +
        (((senderOracleRounds I sc₀).card * 2 +
            (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) / 2 ^ nSec by
      push_cast
      ring)
  negligible using hle

/-- Asymptotic `DDH` security corollary for fixed-circuit randomized plain-model fair-coin
DDH-GMW (`gmwDDHOTProbRandomizedProtocol`), for every proper static coalition `I ≠ Finset.univ`,
every polynomial-time input family `x`, and every uniform strict-PPT distinguisher `D` on
`encDDHOTComposedGuessInput`. Step toward #1212 and #5293 (fixed circuit `C`, deterministic input
family `x`, unrestricted `ProbComp` simulator `gmwDDHOTProbRandomizedSim`). -/
theorem DDH.negligible_advantage_gmwDDHOTProbRandomized {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) {I : Finset (Fin m)}
    (hI : I ≠ Finset.univ)
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : DDHOTComposedDist F
      (fun d => gmwGroupOTSchedule (F.Carrier d) m (n + coins) k
        (C.comp (xorPreludeCircuit m n coins)))
      (fun _ _ => BitString n)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit)
        (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
          (fun j => BitString coins ×
            GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
        (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
      (fun _ _ => BitString k) I}
    (hD : IsPPTOn (encBitOTDDHOTGuessInput F (fun _ => encBitString n)
        (gmwOT12RandomizedCoinsEnc m coins n k C) (fun _ => encBitString k)
        (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) :=
  DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb hDDH
    (gmwOT12RandomizedProtocol m coins n k C) (fun _ => encBitString n)
    (gmwOT12RandomizedCoinsEnc m coins n k C) (fun _ => encBitString k)
    (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
    (isPPTOn_gmwOT12RandomizedSampleCoins m coins n k C)
    (otBoolStepsPolyTime_gmwOT12Randomized m coins n k C)
    (randomizedCircuitFunctionality m coins n k C) I
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) hx
    (fun nSec d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d))
    hD

end GMWPPT

end Cslib.Crypto.Protocols.MPC
