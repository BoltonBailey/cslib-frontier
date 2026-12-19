/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb
public import CslibFrontier.Languages.Probabilistic.UniformNat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Game.DyadicHybrid
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-OT Composition for GMW

Concrete setup-averaged fair-coin reduction step toward #1212 (and #5293 for efficiency
certification): composes the group-OT-hybrid GMW protocols
(`gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`) with the fair-coin bit-string DDH oblivious
transfer protocol `F.ddhOTProbProtocol nSec d` of a `PrimeOrderGroupFamily` `F`
(`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`,
`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`) in `noOracleWorld`:

1. **Static sender-round indexing (`senderOracleRounds`)**: indexes oracle rounds with corrupted
   sender sub-coalition `{0}`, complementing `receiverOracleRounds`
   (`CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH`) and the all-coalition fair-coin DDH-OT
   simulator dispatcher `F.ddhOTProbSimAll` (`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`).
2. **Setup-averaged composition bound (`advantage_bind_compose_ddhOTProb_le`)**: for any family of
   `otSpec (F.Carrier d)`-hybrid protocols over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _)
   sc₀` (for arbitrary base OT message type `M`) composed with `F.ddhOTProbProtocol nSec d`, bounds
   `setupSemiHonestAdvantage` (`CslibFrontier.Crypto.Protocols.MPC.Advantage`) by the sum over
   `receiverOracleRounds I sc₀` of the `F.ddhRealGame` vs `F.ddhRandomGame` advantages of
   `F.roundEnvToDDHDistinguisher` plus `|senderOracleRounds I sc₀| * (2 / 2 ^ nSec) +
   |receiverOracleRounds I sc₀| * (14 / 2 ^ nSec)`.
3. **Plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`, `gmwDDHOTProbRandomizedProtocol`)**:
   instantiates the bound for deterministic Boolean circuits (all static coalitions `I`) and
   randomized Boolean circuits (all proper static coalitions `I ≠ Finset.univ`), together with the
   unconditional statistical bound and `Negligible` corollary when `receiverOracleRounds = ∅`
   (`advantage_gmwDDHOTProb_of_receiverRounds_empty`,
   `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`, `advantage_gmwDDHOTProb_empty`).

## Scope and modeling boundaries

The concrete setup-averaged black-box reduction steps (`advantage_bind_compose_ddhOTProb_le`,
`advantage_gmwDDHOTProb_le`, `advantage_gmwDDHOTProbRandomized_le`) hold unconditionally for
arbitrary unbounded distinguishers `D` with unrestricted `ProbComp` simulators. In addition, for
any fixed-schedule `otSpec Bool`-hybrid protocol `Q` composed with `bitOTOfGroupOT (F.generator d)`
whose coin samplers and steps are polynomial time, `isPPT_ddhOTProbRoundEnvProg` certifies that
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F ... j)` is uniform strict PPT
(`DDHDistinguisher.IsPPT`) on `encDDHOTComposedGuessInput`, yielding asymptotic `Negligible`
security corollaries under `F.DDH setup` for general `bitOTOfGroupOT` compositions and for
fixed-circuit deterministic and randomized plain-model fair-coin DDH-GMW
(`DDH.negligible_advantage_gmwDDHOTProb`, `DDH.negligible_advantage_gmwDDHOTProbRandomized`).
These are fixed-circuit `setupSemiHonestAdvantage` steps toward #1212 and #5293 (not uniform
circuit-family `ProtocolFamily.SemiHonestSecure` with PPT simulator certification).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.senderOracleRounds`: oracle round indices with sub-coalition `{0}`.
* `Cslib.Crypto.Protocols.MPC.AllReflOracleRounds`: predicate for schedules whose oracle rounds
  preserve party slot indices.
* `Cslib.Crypto.Protocols.MPC.ddhOTProbRoundEnvProg`: programmatic `j`-th hybrid round environment
  for composing an `otSpec (F.Carrier d)`-hybrid protocol family with `F.ddhOTProbProtocol`.
* `Cslib.Crypto.Protocols.MPC.ddhOTProbHybridDistinguisher`: single-distinguisher dyadic-index
  hybrid DDH reduction for composing an `otSpec (F.Carrier d)`-hybrid protocol family with
  `F.ddhOTProbProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbSim`: deterministic plain-model fair-coin DDH-GMW
  protocol and simulator.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedSim`: randomized plain-model fair-coin DDH-GMW
  protocol and simulator.
* `Cslib.Crypto.Protocols.MPC.DDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.encDDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.OTBoolStepsPolyTime`,
  `Cslib.Crypto.Protocols.MPC.Schedule.FiniteMessages`,
  `Cslib.Crypto.Protocols.MPC.GMWOT14Coins`,
  `Cslib.Crypto.Protocols.MPC.GMWOT12CoinsWith`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12MessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12CoinsEnc`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedCoinsEnc`: word encodings, coin-type abbreviations,
  and polynomial-time step predicate for certifying `ddhOTProbRoundEnvProg` and plain-model
  fair-coin DDH-GMW.

## Main results

* `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_replicate_refl`,
  `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_compose`,
  `Cslib.Crypto.Protocols.MPC.nthOracleSubCoalition_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.senderOracleRounds_of_allReflOracleRounds`:
  reflexive-oracle schedule tracking for 2-party protocols.
* `Cslib.Crypto.Protocols.MPC.finiteMessages_seqBatchOTSchedule`,
  `Cslib.Crypto.Protocols.MPC.otBoolStepsPolyTime_of_finite`:
  reusable finite-message and polynomial-time witnesses for `otSpec Bool` step machines.
* `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le_mul_hybrid`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le_add`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le`: general setup-averaged
  fair-coin DDH-OT composition bounds for `seqBatchOTSchedule 1` and `AllReflOracleRounds`
  protocols.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProbRandomized_le`: concrete setup-averaged
  reduction bounds for deterministic and randomized fair-coin DDH-GMW.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_empty`: unconditional statistical sender-only
  and empty-coalition bounds.
* `Cslib.Crypto.Protocols.MPC.isPPT_ddhOTProbRoundEnvProg`,
  `Cslib.Crypto.Protocols.MPC.isPPT_ddhOTProbHybridDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb`:
  uniform strict-PPT certificates for `ddhOTProbRoundEnvProg` and `ddhOTProbHybridDistinguisher`
  and asymptotic `DDH` corollary for `bitOTOfGroupOT`-composed protocols.
* `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProb`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProbRandomized`: asymptotic `DDH`
  security corollaries for fixed-circuit deterministic and randomized plain-model fair-coin
  DDH-GMW.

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

/-! ### Static Sender/Receiver Round Indexing under `seqBatchOTSchedule 1` -/

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{0}` (corrupted sender). -/
@[expose] def senderOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {0}

private theorem nthOracleSubCoalition_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) (j : ℕ) :
    nthOracleSubCoalition I (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc) j =
      nthOracleSubCoalition I sc j := by
  induction sc generalizing j with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message s r T => exact ih j
    | oracle op parties =>
      cases j with
      | zero =>
        change some (subCoalition ((Function.Embedding.refl (Fin 2)).trans parties) I) =
          some (subCoalition parties I)
        rfl
      | succ j' => exact ih j'

/-- Single-round `seqBatchOTSchedule 1 G` composition preserves `receiverOracleRounds`. -/
theorem receiverOracleRounds_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) :
    receiverOracleRounds I (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc) =
      receiverOracleRounds I sc := by
  ext j
  rw [receiverOracleRounds, receiverOracleRounds, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_range, Finset.mem_range,
    Schedule.oracleRounds_compose_const sc (fun _ => seqBatchOTSchedule 1 G) 1
      (fun _ => oracleRounds_seqBatchOTSchedule 1 G),
    one_mul, nthOracleSubCoalition_compose_one]

private theorem nthOracleSubCoalition_empty_ne_singleton {m : ℕ} {G : Type}
    (sc : Schedule m (otSpec G)) (j : ℕ) (p : Fin 2) :
    nthOracleSubCoalition (∅ : Finset (Fin m)) sc j ≠ some {p} := by
  induction sc generalizing j with
  | nil => rintro ⟨⟩
  | cons step rest ih =>
    cases step with
    | message _ _ _ => exact ih j
    | oracle _ parties =>
      cases j with
      | zero =>
        intro h
        have hp : p ∈ subCoalition parties (∅ : Finset (Fin m)) := by
          rw [Option.some.inj h]
          exact Finset.mem_singleton_self p
        simp [subCoalition] at hp
      | succ j' => exact ih j'

/-- When `I = ∅`, no oracle round has corrupted receiver `{1}`. -/
@[simp] theorem receiverOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    receiverOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [receiverOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- When `I = ∅`, no oracle round has corrupted sender `{0}`. -/
@[simp] theorem senderOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    senderOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [senderOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- A schedule whose oracle rounds all preserve slot indices (`(parties s).val = s.val`). -/
@[expose] def AllReflOracleRounds {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) : Prop :=
  ∀ r ∈ sc, ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    r = .oracle op parties → ∀ s : Fin (spec.arity op), (parties s).val = s.val

/-- `AllReflOracleRounds` holds for `List.replicate k (.oracle op parties)` when `parties`
preserves slot indices. -/
theorem allReflOracleRounds_replicate_refl {m : ℕ} {spec : MultiOracleSpec} (k : ℕ) (op : spec.Op)
    (parties : Fin (spec.arity op) ↪ Fin m) (hp : ∀ s, (parties s).val = s.val) :
    AllReflOracleRounds (List.replicate k (Round.oracle op parties)) := by
  intro r hr op' parties' heq s
  rw [List.eq_of_mem_replicate hr] at heq
  cases heq
  exact hp s

/-- `AllReflOracleRounds` is preserved by `Schedule.compose`. -/
theorem allReflOracleRounds_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : AllReflOracleRounds sc₁) (h₂ : ∀ op, AllReflOracleRounds (sc₂ op)) :
    AllReflOracleRounds (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => h₁ r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      intro r' hr' op' parties heq
      rcases List.mem_cons.mp hr' with rfl | hmem
      · cases heq
      · exact ih hrest r' hmem op' parties heq
    | oracle op parties =>
      have hp := h₁ (.oracle op parties) List.mem_cons_self op parties rfl
      intro r' hr' op' parties' heq s
      rcases List.mem_append.mp hr' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨r₀, hr₀, rfl⟩
        cases r₀ with
        | message _ _ _ => cases heq
        | oracle op₀ parties₀ =>
          cases heq
          change (parties (parties₀ s)).val = s.val
          rw [hp (parties₀ s)]
          exact h₂ op _ hr₀ _ _ rfl s
      · exact ih hrest r' hmem op' parties' heq s

/-- Under `AllReflOracleRounds`, every `otSpec G` oracle round `j < sc.oracleRounds` has static
sub-coalition `some I`. -/
theorem nthOracleSubCoalition_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) (j : ℕ) :
    nthOracleSubCoalition I sc j = if j < sc.oracleRounds then some I else none := by
  induction sc generalizing j with
  | nil => simp [Schedule.oracleRounds]; rfl
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => hrefl r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg => exact ih hrest j
    | oracle op parties =>
      have hp : parties = Function.Embedding.refl (Fin 2) :=
        Function.Embedding.ext fun s => Fin.ext
          (hrefl (.oracle op parties) List.mem_cons_self op parties rfl s)
      subst hp
      cases j with
      | zero =>
        change some (subCoalition (Function.Embedding.refl (Fin 2)) I) =
          if 0 < Schedule.oracleRounds rs + 1 then some I else none
        rw [ite_eq_left (Nat.zero_lt_succ _)]
        congr 1
        ext s
        simp [subCoalition]
      | succ j =>
        change nthOracleSubCoalition I rs j =
          if j + 1 < Schedule.oracleRounds rs + 1 then some I else none
        simpa only [Nat.succ_lt_succ_iff] using ih hrest j

/-- Under `AllReflOracleRounds`, `receiverOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {1}` and `∅` otherwise. -/
theorem receiverOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    receiverOracleRounds I sc = if I = {1} then Finset.range sc.oracleRounds else ∅ := by
  ext j
  simp only [receiverOracleRounds, Finset.mem_filter, Finset.mem_range]
  by_cases hI : I = {1}
  · simp [hI, nthOracleSubCoalition_of_allReflOracleRounds hrefl]
  · simp only [hI, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
    intro hj
    rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl, ite_eq_left hj]
    exact fun h => hI (Option.some.inj h)

/-- Under `AllReflOracleRounds`, `senderOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {0}` and `∅` otherwise. -/
theorem senderOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    senderOracleRounds I sc = if I = {0} then Finset.range sc.oracleRounds else ∅ := by
  ext j
  simp only [senderOracleRounds, Finset.mem_filter, Finset.mem_range]
  by_cases hI : I = {0}
  · simp [hI, nthOracleSubCoalition_of_allReflOracleRounds hrefl]
  · simp only [hI, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
    intro hj
    rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl, ite_eq_left hj]
    exact fun h => hI (Option.some.inj h)

/-! ### Setup-Averaged Fair-Coin DDH-OT Composition -/

private theorem sum_receiver_sender_eq_range_static (R : ℕ)
    (sub : ℕ → Option (Finset (Fin 2))) (ddh : ℕ → ℝ≥0) (cS cR : ℝ≥0) :
    (∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}), ddh j) +
        (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * cS +
        (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) * cR =
      ∑ j ∈ Finset.range R,
        (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) := by
  have hdisj : ∀ j ∈ Finset.range R,
      (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) =
      (if sub j = some {1} then ddh j else 0) +
      (if sub j = some {0} then cS else 0) +
      (if sub j = some {1} then cR else 0) := fun j _ => by
    by_cases h1 : sub j = some {1} <;> by_cases h0 : sub j = some {0} <;> simp [h1, h0]
  rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Programmatic `j`-th hybrid round environment for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool)
    (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (P d) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
    (fun _ => F.ddhOTProbSimAll n d) I (x n d) (D n d) j

/-- Single dyadic-index hybrid DDH distinguisher for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`: draws `j` uniformly from
`0, ..., dyadicSize R - 1` via `ProbComp.sampleDyadicIndex R`, runs
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)` when `j < R`, and returns
`false` otherwise. -/
@[expose] noncomputable def ddhOTProbHybridDistinguisher (F : PrimeOrderGroupFamily) (R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    F.DDHDistinguisher :=
  fun n d u v w => do
    let j ← ProbComp.sampleDyadicIndex R
    if j < R then
      F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w
    else pure false

private theorem setupSemiHonestAdvantage_eq_zero_of_support (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (d : F.Desc) → (i : Fin m) → In d i)
    (hP : ∀ d ∈ setup.support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x d))
    (D : (d : F.Desc) → ((i : I) → PartyView (In d) (Coins₁ d) (sc₁ d) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage setup P (fun d => otWorld (F.Carrier d)) f I S₁ x D = 0 := by
  unfold setupSemiHonestAdvantage
  rw [PMF.bind_congr_on_support setup _ _ fun d hd => by rw [hP d hd], Game.advantage_self]

private theorem advantage_ddhOTProb_roundGame_ne_receiver_le (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (nSec : ℕ) (subJ : Option (Finset (Fin 2))) (hrecv : subJ ≠ some {1})
    (env : (d : F.Desc) → PMF (Bool ⊕ RoundChallenge
      (spec₁ := otSpec (F.Carrier d)) (spec₂ := noOracleSpec)
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (hcoal : ∀ d c, Sum.inr c ∈ (env d).support → subJ = some c.coalition) :
    Game.advantage
      (setup.bind fun d => (env d).bind (roundGame fun op J q =>
        ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)))
      (setup.bind fun d => (env d).bind (roundGame fun _ J q =>
        (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q)) ≤
      if subJ = some {0} then (2 / 2 ^ nSec : ℝ≥0) else 0 := by
  peel_binds d r
  cases r with
  | inl b => simp [roundGame]
  | inr c =>
    by_cases hsend : subJ = some {0}
    · rcases c with ⟨op, J, query, guess⟩
      obtain rfl : J = {0} := Option.some.inj ((hcoal d _ r_mem).symm.trans hsend)
      simpa only [hsend, ↓reduceIte, roundGame, Sum.elim_inr, otWorld, semiHonestAdvantage,
        ProbComp.eval_bind, F.ddhOTProbSimAll_sender] using
        F.semiHonestAdvantage_ddhOTProb_sender_le nSec d query guess
    · simpa only [hsend, ↓reduceIte, roundGame, Sum.elim_inr, otWorld,
        F.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne nSec d
          (fun h1 => hrecv ((hcoal d c r_mem).trans (congrArg some h1)))
          (fun h0 => hsend ((hcoal d c r_mem).trans (congrArg some h0))) c.query] using
        (Game.advantage_self _).le

private theorem setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec) (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        Game.advantage
          ((setup nSec).bind fun d =>
            (composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
              (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
              I (x nSec d) (D nSec d) 0).bind (roundGame fun op J q =>
                ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J
                  (F.ddhOTProbSimAll nSec d J) q)))
          ((setup nSec).bind fun d =>
            (composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
              (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
              I (x nSec d) (D nSec d) R).bind (roundGame fun op J q =>
                ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J
                  (F.ddhOTProbSimAll nSec d J) q))) := by
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
    I (x nSec d) (D nSec d) j
  let idealG (d : F.Desc) := roundGame fun op J q =>
    ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)
  let H (j : ℕ) : Game := (setup nSec).bind fun d => (env j d).bind (idealG d)
  have houter : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval (idealJoint (f d) I
        (composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec d))).bind
        fun r => ProbComp.eval (D nSec d r)) (H 0) =
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
        (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
          (D nSec d)) := by
    unfold setupSemiHonestAdvantage H env idealG
    exact congrArg₂ Game.advantage
      (congrArg _ (funext fun d => by
        rw [← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind]))
      (congrArg _ (funext fun d => composeRoundEnv_zero_bind_roundGame _ _ _ _ _ _ _ _))
  have hreal : ((setup nSec).bind fun d =>
        (((P d).compose fun _ => F.ddhOTProbProtocol nSec d).realJoint
          noOracleWorld I (x nSec d)).bind fun r => ProbComp.eval (D nSec d r)) = H R :=
    congrArg _ (funext fun d =>
      (composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ (hR d)).symm)
  rw [setupSemiHonestAdvantage, hreal]
  exact (Game.advantage_triangle _ (H 0) _).trans (add_le_add houter.le le_rfl)

private theorem advantage_bind_compose_ddhOTProb_static_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R)
    (sub : ℕ → Option (Finset (Fin 2)))
    (hsub : ∀ d j J, nthOracleSubCoalition I (sc₁ d) j = some J → sub j = some J)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        ((∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}),
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * (2 / 2 ^ nSec) +
          (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) *
            (14 / 2 ^ nSec)) := by
  let E := ddhOTProbRoundEnvProg F P I x D
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
    I (x nSec d) (D nSec d) j
  let idealG (d : F.Desc) := roundGame fun op J q =>
    ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)
  let H (j : ℕ) : Game := (setup nSec).bind fun d => (env j d).bind (idealG d)
  refine (setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid F setup nSec R P f I S₁ x hR D
    ).trans (add_le_add le_rfl ((Game.advantage_hybrid_le_sum H R).trans ?_))
  rw [sum_receiver_sender_eq_range_static]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show H (j + 1) = (setup nSec).bind fun d => (env j d).bind (roundGame fun _ J q =>
      (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q) from
    congrArg (setup nSec).bind (funext fun d =>
      composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ _)]
  have heval (d : F.Desc) : ProbComp.eval (E j nSec d) = env j d :=
    eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _
  have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (env j d).support) : sub j = some c.coalition :=
    hsub d j c.coalition (mem_support_composeRoundEnv_coalition_eq _ _ _ _ _ _ _ _ _ hc)
  by_cases hrecv : sub j = some {1}
  · simp only [hrecv, ↓reduceIte]
    simpa only [H, idealG, heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d) (E j)
      fun d c hc => Option.some.inj ((hcoal d c (heval d ▸ hc)).symm.trans hrecv)
  · rw [ite_eq_right hrecv]
    exact advantage_ddhOTProb_roundGame_ne_receiver_le F (setup nSec) nSec (sub j) hrecv (env j)
      hcoal

private theorem oracleRounds_compose_seqBatchOT_one {m : ℕ} {M : Type} (sc₀ : Schedule m (otSpec M))
    (G : Type) :
    (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc₀).oracleRounds = sc₀.oracleRounds := by
  simpa [one_mul] using Schedule.oracleRounds_compose_const sc₀ _ 1
    fun _ => oracleRounds_seqBatchOTSchedule 1 G

/-- General setup-averaged concrete bound for composing any family of `otSpec (F.Carrier d)`-hybrid
protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _) sc₀` with
`F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    {m : ℕ} {M : Type} {sc₀ : Schedule m (otSpec M)}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out I)
    (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld)
        (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  have h := advantage_bind_compose_ddhOTProb_static_le F setup nSec sc₀.oracleRounds P
    (fun _ => f) I S₁ x (fun d => (oracleRounds_compose_seqBatchOT_one sc₀ (F.Carrier d)).le)
    (nthOracleSubCoalition I sc₀)
    (fun _ j _ h => (nthOracleSubCoalition_compose_one I sc₀ j).symm.trans h) D
  rw [setupSemiHonestAdvantage_eq_zero_of_support F (setup nSec) P (fun _ => f) I S₁ (x nSec)
    (fun d _ => hP d), zero_add] at h
  exact h

private theorem bind_sampleDyadicIndex_comm {α : Type} (R : ℕ) (μ : PMF α) (f : ℕ → α → PMF Bool) :
    (μ.bind fun a => (ProbComp.eval (ProbComp.sampleDyadicIndex R)).bind fun j =>
      if j < R then f j a else PMF.pure false) =
    (ProbComp.eval (ProbComp.sampleDyadicIndex R)).bind fun j =>
      if j < R then μ.bind (f j) else PMF.pure false := by
  pmf_swap
  split_ifs <;> simp [PMF.bind_const]

private theorem abs_sub_sub_le_advantage_add {H₀ H₁ G₀ G₁ : Game} {a b : ℝ≥0}
    (h₁ : Game.advantage H₀ G₁ ≤ a) (h₂ : Game.advantage G₀ H₁ ≤ b) :
    |((Game.succProbability H₀ : ℝ) - Game.succProbability H₁) -
      ((Game.succProbability G₁ : ℝ) - Game.succProbability G₀)| ≤ ((a + b : ℝ≥0) : ℝ) := by
  rw [show ((Game.succProbability H₀ : ℝ) - Game.succProbability H₁) -
        ((Game.succProbability G₁ : ℝ) - Game.succProbability G₀) =
      ((Game.succProbability H₀ : ℝ) - Game.succProbability G₁) +
      ((Game.succProbability G₀ : ℝ) - Game.succProbability H₁) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [← Game.coe_advantage, ← Game.coe_advantage, NNReal.coe_add]
  exact add_le_add (NNReal.coe_le_coe.mpr h₁) (NNReal.coe_le_coe.mpr h₂)

private theorem advantage_hybrid_telescope_le (R : ℕ) (H realG randG : ℕ → Game)
    (hybReal hybRand : Game) (err : ℕ → ℝ≥0)
    (hreal : (dyadicSize R : ℝ) * (Game.succProbability hybReal : ℝ) =
      ∑ j ∈ Finset.range R, (Game.succProbability (realG j) : ℝ))
    (hrand : (dyadicSize R : ℝ) * (Game.succProbability hybRand : ℝ) =
      ∑ j ∈ Finset.range R, (Game.succProbability (randG j) : ℝ))
    (herr : ∀ j ∈ Finset.range R,
      |((Game.succProbability (H j) : ℝ) - (Game.succProbability (H (j + 1)) : ℝ)) -
        ((Game.succProbability (randG j) : ℝ) - (Game.succProbability (realG j) : ℝ))| ≤
      (err j : ℝ)) :
    Game.advantage (H 0) (H R) ≤
      (dyadicSize R : ℝ≥0) * Game.advantage hybReal hybRand + ∑ j ∈ Finset.range R, err j := by
  have htele : (Game.succProbability (H 0) : ℝ) - (Game.succProbability (H R) : ℝ) =
      ∑ j ∈ Finset.range R,
        ((Game.succProbability (H j) : ℝ) - (Game.succProbability (H (j + 1)) : ℝ)) :=
    (Finset.sum_range_sub' (fun j => (Game.succProbability (H j) : ℝ)) R).symm
  have hhyb : (dyadicSize R : ℝ) *
      ((Game.succProbability hybRand : ℝ) - (Game.succProbability hybReal : ℝ)) =
      ∑ j ∈ Finset.range R,
        ((Game.succProbability (randG j) : ℝ) - (Game.succProbability (realG j) : ℝ)) := by
    rw [mul_sub, hrand, hreal, Finset.sum_sub_distrib]
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  have hsplit : (Game.succProbability (H 0) : ℝ) - (Game.succProbability (H R) : ℝ) =
      (dyadicSize R : ℝ) *
        ((Game.succProbability hybRand : ℝ) - (Game.succProbability hybReal : ℝ)) +
      (((Game.succProbability (H 0) : ℝ) - (Game.succProbability (H R) : ℝ)) -
        (dyadicSize R : ℝ) *
          ((Game.succProbability hybRand : ℝ) - (Game.succProbability hybReal : ℝ))) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sum]
  refine add_le_add ?_ ?_
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm, ← Game.coe_advantage]
  · rw [htele, hhyb, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr)

/-- Single-distinguisher setup-averaged concrete bound for composing any family of
`otSpec (F.Carrier d)`-hybrid protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule
1 _) sc₀` with `F.ddhOTProbProtocol nSec d`, reducing to the single dyadic-index hybrid
distinguisher `ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D`. -/
theorem advantage_bind_compose_ddhOTProb_le_mul_hybrid (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    {m : ℕ} {M : Type} {sc₀ : Schedule m (otSpec M)}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out I)
    (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld)
        (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      (dyadicSize sc₀.oracleRounds : ℝ≥0) *
          Game.advantage
            (F.ddhRealGame setup
              (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec)
            (F.ddhRandomGame setup
              (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  let R := sc₀.oracleRounds
  let E := ddhOTProbRoundEnvProg F P I x D
  let dist (j : ℕ) := F.roundEnvToDDHDistinguisher (E j)
  let hybrid := ddhOTProbHybridDistinguisher F R P I x D
  let H (j : ℕ) : Game := (setup nSec).bind fun d =>
    (composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
      I (x nSec d) (D nSec d) j).bind (roundGame fun op J q =>
        ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q))
  let err (j : ℕ) : ℝ≥0 :=
    if nthOracleSubCoalition I sc₀ j = some {1} then 14 / 2 ^ nSec
    else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ nSec else 0
  refine (setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid F setup nSec R P (fun _ => f) I
    S₁ x (fun d => (oracleRounds_compose_seqBatchOT_one sc₀ (F.Carrier d)).le) D).trans ?_
  rw [setupSemiHonestAdvantage_eq_zero_of_support F (setup nSec) P (fun _ => f) I S₁ (x nSec)
    (fun d _ => hP d), zero_add]
  have htele := advantage_hybrid_telescope_le R H
    (fun j => F.ddhRealGame setup (dist j) nSec) (fun j => F.ddhRandomGame setup (dist j) nSec)
    (F.ddhRealGame setup hybrid nSec) (F.ddhRandomGame setup hybrid nSec) err
    (by
      simpa only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
        hybrid, ddhOTProbHybridDistinguisher, ProbComp.eval_bind, apply_ite ProbComp.eval,
        ProbComp.eval_pure, bind_sampleDyadicIndex_comm] using
        Game.succProbability_bind_sampleDyadicIndex_ite_lt R
          (fun j => F.ddhRealGame setup (dist j) nSec))
    (by
      simpa only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
        hybrid, ddhOTProbHybridDistinguisher, ProbComp.eval_bind, apply_ite ProbComp.eval,
        ProbComp.eval_pure, bind_sampleDyadicIndex_comm] using
        Game.succProbability_bind_sampleDyadicIndex_ite_lt R
          (fun j => F.ddhRandomGame setup (dist j) nSec))
    fun j _ => by
      have heval (d : F.Desc) := eval_composeRoundEnvProg (P d) (otWorld (F.Carrier d))
        noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q)
        (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d) (D nSec d) j
      have hHsucc : H (j + 1) = (setup nSec).bind fun d => (ProbComp.eval (E j nSec d)).bind
          (roundGame fun _ J q => (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q) :=
        congrArg (setup nSec).bind (funext fun d =>
          (composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ _).trans
            (congrArg (PMF.bind · _) (heval d).symm))
      have hHeval : H j = (setup nSec).bind fun d => (ProbComp.eval (E j nSec d)).bind
          (roundGame fun op J q => ProbComp.eval
            (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)) :=
        congrArg (setup nSec).bind (funext fun d => congrArg (PMF.bind · _) (heval d).symm)
      have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support) :
          nthOracleSubCoalition I sc₀ j = some c.coalition :=
        (nthOracleSubCoalition_compose_one I sc₀ j).symm.trans
          (mem_support_composeRoundEnv_coalition_eq _ _ _ _ _ _ _ _ _ (heval d ▸ hc))
      by_cases hrecv : nthOracleSubCoalition I sc₀ j = some {1}
      · simp only [err, hrecv, ↓reduceIte]
        have hEc : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support → c.coalition = {1} :=
          fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
        rw [show (14 : ℝ≥0) = 7 + 7 by norm_num, add_div]
        exact abs_sub_sub_le_advantage_add
          (hHeval.symm ▸ F.advantage_bind_roundGame_ddhOTProb_ideal_le setup nSec
            (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d)
            (E j) hEc)
          (hHsucc.symm ▸ F.advantage_bind_roundGame_ddhOTProb_real_le setup nSec (E j) hEc)
      · simp only [err, hrecv, ↓reduceIte]
        dsimp only [dist]
        rw [F.ddhRealGame_roundEnvToDDHDistinguisher_eq_ddhRandomGame setup nSec (E j)
            (fun d c hc h1 => hrecv ((hcoal d c hc).trans (congrArg some h1))),
          sub_self, sub_zero, ← Game.coe_advantage, hHeval, hHsucc]
        exact NNReal.coe_le_coe.mpr (advantage_ddhOTProb_roundGame_ne_receiver_le F (setup nSec)
          nSec (nthOracleSubCoalition I sc₀ j) hrecv (fun d => ProbComp.eval (E j nSec d)) hcoal)
  have hsum := sum_receiver_sender_eq_range_static R (nthOracleSubCoalition I sc₀) (fun _ => 0)
    (2 / 2 ^ nSec) (14 / 2 ^ nSec)
  simp only [Finset.sum_const_zero, zero_add] at hsum
  simpa only [R, err, senderOracleRounds, receiverOracleRounds, ← hsum, ← add_assoc] using htele

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds` and at most `R` oracle rounds with fair-coin
`F.ddhOTProbProtocol nSec d`, retaining the outer `setupSemiHonestAdvantage` term (unrestricted
`ProbComp` simulators, no `IsPPTOn` certificate; tracked under #1212 and #5293). -/
theorem advantage_bind_compose_ddhOTProb_refl_le_add (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc₁ : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d)) (I : Finset (Fin 2))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin 2) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        if I = {1} then
          (∑ j ∈ Finset.range R,
            Game.advantage
              (F.ddhRealGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
              (F.ddhRandomGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
            (R : ℝ≥0) * (14 / 2 ^ nSec)
        else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_static_le F setup nSec R P f I S₁ x hR
    (fun _ => some I) (fun d j J hJ => by
      rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at hJ
      split_ifs at hJ with hj
      exact hJ) D
  refine h.trans_eq (congrArg _ ?_)
  by_cases h1 : I = {1}
  · subst h1
    simp [show ({1} : Finset (Fin 2)) ≠ {0} by decide]
  · by_cases h0 : I = {0}
    · subst h0
      simp [show ({0} : Finset (Fin 2)) ≠ {1} by decide]
    · simp [h1, h0]

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds`, at most `R` oracle rounds, and exact outer
privacy on `(setup nSec).support` with `F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_refl_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc₁ : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d)) (I : Finset (Fin 2))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)
    (hP : ∀ d ∈ (setup nSec).support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin 2) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      if I = {1} then
        (∑ j ∈ Finset.range R,
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (R : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_refl_le_add F setup nSec R P f I S₁ x hR hrefl D
  rw [setupSemiHonestAdvantage_eq_zero_of_support F (setup nSec) P f I S₁ (x nSec) hP,
    zero_add] at h
  exact h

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
  have h := advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C ∅
    (receiverOracleRounds_empty _) x D
  rw [senderOracleRounds_empty] at h
  exact nonpos_iff_eq_zero.mp (by simpa only [Finset.card_empty, Nat.cast_zero, zero_mul] using h)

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

/-! ### Uniform Strict-PPT Certification of `ddhOTProbRoundEnvProg` and Asymptotic DDH Security -/

section PPTCertification

open Turing.MultiTapeTM

/-- Extract `PlainViewWords` from party `i`'s view in an outer protocol composed with
`F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTComposedViewWords (F : PrimeOrderGroupFamily) {m : ℕ} {d : F.Desc}
    {sc₁ : Schedule m (otSpec (F.Carrier d))} {In Coins₁ : Fin m → Type}
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₁ : (i : Fin m) → Coins₁ i ↪ List Bool)
    (encMsg : sc₁.OuterMessageEncodings) (i : Fin m)
    (v : PartyView In
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)) Coins₁ sc₁)
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i) :
    PlainViewWords where
  input := encIn i v.input
  coins := Schedule.encComposedCoins (encCoins₁ i) (fun _ => ddhOTSlotCoinsEnc) v.coins
  received := Schedule.receivedWords _
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) sc₁ encMsg) v.received

/-- Encoding of a coalition's composed views as a table (`encPi`) of `encPlainViewWords`. -/
@[expose] noncomputable def encDDHOTComposedViews (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ : F.Desc → Fin m → Type}
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings)
    (I : Finset (Fin m)) (d : F.Desc) :
    ((i : I) → PartyView (In d)
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Coins₁ d) (sc₁ d))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ↪ List Bool where
  toFun vs := encPi encPlainViewWords fun i =>
    ddhOTComposedViewWords F (encIn d) (encCoins₁ d) (encMsg d) i.val (vs i)
  inj' _ _ h := funext fun i => by
    rcases PlainViewWords.mk.inj
        (congrFun ((encPi encPlainViewWords).injective h) i) with ⟨hin, hco, hrec⟩
    exact PartyView.ext ((encIn d i.val).injective hin)
      ((Schedule.encComposedCoins (encCoins₁ d i.val) (fun _ => ddhOTSlotCoinsEnc)).injective hco)
      (Schedule.receivedWords_injective _ _ hrec)

/-- The input passed to a distinguisher of an outer protocol composed with `F.ddhOTProbProtocol`:
unary security parameter `secParam`, group parameters `desc`, coalition views `views`, and all
parties' outputs `outputs`. -/
structure DDHOTComposedGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type} (I : Finset (Fin m)) where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- The public group parameters. -/
  desc : F.Desc
  /-- The corrupted coalition's composed views. -/
  views : (i : I) → PartyView (In desc)
    (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (Coins₁ desc) (sc₁ desc))
    (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier desc)) (sc₁ desc)) i
  /-- All parties' outputs. -/
  outputs : (i : Fin m) → Out desc i

section EncDDHOTComposedGuessInput

variable {m : ℕ} {F : PrimeOrderGroupFamily}
  {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
  {In Coins₁ Out : F.Desc → Fin m → Type}

noncomputable section

/-- Encoding of `DDHOTComposedGuessInput`: unary `secParam`, `F.encDesc`, `encDDHOTComposedViews`,
and `encDPi (encOut desc)`, all but the last framed. -/
enc_structure encDDHOTComposedGuessInput
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encOut : (d : F.Desc) → (i : Fin m) → Out d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings)
    (I : Finset (Fin m)) :
    DDHOTComposedGuessInput F (sc₁ := sc₁) (In := In) (Coins₁ := Coins₁) (Out := Out) I where
  secParam : encUnary, desc : F.encDesc,
  views : (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc)
    using (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc).injective,
  outputs : (encDPi (encOut desc)) using (encDPi (encOut desc)).injective

end

end EncDDHOTComposedGuessInput

/-- Per-slot encoding of `OTIn Bool`: pair of Booleans for slot `0`, Boolean for slot `1`. -/
@[expose] def encOTInBool : (s : Fin 2) → OTIn Bool s ↪ List Bool :=
  Fin.cases (motive := fun s => OTIn Bool s ↪ List Bool) (encProd encBool encBool)
    (fun _ => encBool)

/-- Encoding of a party's received record for an `otSpec Bool` oracle round. -/
@[expose] def encRoundOracleBoolReceived {m : ℕ} (parties : Fin 2 ↪ Fin m) (i : Fin m) :
    (Round.oracle (spec := otSpec Bool) () parties).Received i ↪ List Bool where
  toFun recv := if h : parties 1 = i then encBool (recv 1 h) else []
  inj' f g h := Round.received_oracle_ext fun s hs => by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
    · rfl
    · obtain rfl := Fin.fin_one_eq_zero s
      have hs' : parties 1 = i := hs
      simp only [dite_eq_left hs'] at h
      exact encBool.injective h

/-- Structural polynomial-time computability of `Steps State Out sc₀` over `otSpec Bool` relative
to state, output, and outer message encodings. -/
@[expose, reducible] def OTBoolStepsPolyTime {m : ℕ} :
    {sc₀ : Schedule m (otSpec Bool)} → {State Out : Fin m → Type} →
    ((i : Fin m) → State i ↪ List Bool) → ((i : Fin m) → Out i ↪ List Bool) →
    sc₀.OuterMessageEncodings → Steps State Out sc₀ → Prop
  | [], _, _, encState, encOut, _, .done output =>
    ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i)
  | .message s₀ _ _ :: rest, _, _, encState, encOut, (em, er), .message send next =>
    ComputableInPolyTime send (encState s₀) em ∧
      OTBoolStepsPolyTime (sc₀ := rest)
        (fun i => encProd (encState i) (encRoundMessageReceived em i))
        encOut er next
  | .oracle () parties :: rest, _, _, encState, encOut, er, .oracle query next =>
    (∀ s, ComputableInPolyTime (query s) (encState (parties s)) (encOTInBool s)) ∧
      OTBoolStepsPolyTime (sc₀ := rest)
        (fun i => encProd (encState i) (encRoundOracleBoolReceived parties i))
        encOut er next

/-- Every point-to-point message type in `sc` is finite. -/
@[expose] def Schedule.FiniteMessages {m : ℕ} {spec : MultiOracleSpec} : Schedule m spec → Prop
  | [] => True
  | .message _ _ Msg :: rest => Finite Msg ∧ Schedule.FiniteMessages rest
  | .oracle _ _ :: rest => Schedule.FiniteMessages rest

/-- Every `seqBatchOTSchedule t M` has no message rounds and hence satisfies `FiniteMessages`. -/
theorem finiteMessages_seqBatchOTSchedule (t : ℕ) (M : Type) :
    (seqBatchOTSchedule t M).FiniteMessages := by
  induction t with
  | zero => trivial
  | succ _ ih => exact ih

private theorem finite_roundMessageReceived {m : ℕ} {spec : MultiOracleSpec} {s r : Fin m}
    {Msg : Type} [Finite Msg] (i : Fin m) :
    Finite ((Round.message (spec := spec) s r Msg).Received i) := by
  dsimp only [Round.Received]
  infer_instance

private theorem finite_roundOracleBoolReceived {m : ℕ} (parties : Fin 2 ↪ Fin m) (i : Fin m) :
    Finite ((Round.oracle (spec := otSpec Bool) () parties).Received i) := by
  have : ∀ s : Fin 2, Finite (OTOut Bool s) := fun s => by
    fin_cases s
    · change Finite Unit; infer_instance
    · change Finite Bool; infer_instance
  exact Pi.finite

/-- Any `Steps` over an `otSpec Bool` schedule with finite states and finite message types
satisfies `OTBoolStepsPolyTime` via `ComputableInPolyTime.of_finite`. -/
theorem otBoolStepsPolyTime_of_finite {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {State Out : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool) (encMsg : sc₀.OuterMessageEncodings)
    (steps : Steps State Out sc₀) (hSt : ∀ i, Finite (State i)) (hMsg : sc₀.FiniteMessages) :
    OTBoolStepsPolyTime encState encOut encMsg steps := by
  induction steps with
  | done output =>
    intro i
    have := hSt i
    exact ComputableInPolyTime.of_finite (output i)
  | @message _ _ s₀ r₀ Msg _ send next ih =>
    have := hSt s₀
    have := hMsg.1
    refine ⟨ComputableInPolyTime.of_finite send,
      ih _ encOut encMsg.2 (fun i => by
        have := hSt i
        have := finite_roundMessageReceived (spec := otSpec Bool) (s := s₀) (r := r₀) (Msg := Msg) i
        infer_instance)
        hMsg.2⟩
  | @oracle _ _ op parties _ query next ih =>
    refine ⟨fun s => by
      have := hSt (parties s)
      exact ComputableInPolyTime.of_finite (query s),
      ih _ encOut encMsg (fun i => by
        have := hSt i
        have := finite_roundOracleBoolReceived parties i
        infer_instance) hMsg⟩

/-! #### Fair-coin DDH-OT subprotocol word kernels -/

/-- Extract a DDH-OT slot's coin word from its `DDHOTViewWords`. -/
private def ddhOTViewCoinWord : (s : Fin 2) → DDHOTViewWords s → List Bool :=
  Fin.cases (motive := fun s => DDHOTViewWords s → List Bool)
    (fun sv => encDDHOTSenderBitCoins
      ⟨sv.exponentBits, sv.coinR₀Bits, sv.coinS₀Bits, sv.coinR₁Bits, sv.coinS₁Bits⟩)
    (fun _ rv => rv.coinBits)

/-- Extract a DDH-OT slot's received message words from its `DDHOTViewWords`. -/
private def ddhOTViewRecvWords : (s : Fin 2) → DDHOTViewWords s → List (List Bool) :=
  Fin.cases (motive := fun s => DDHOTViewWords s → List (List Bool))
    (fun sv => [encProd encBits encBits (sv.branchKey₀, sv.branchKey₁)])
    (fun _ rv => [rv.firstMessage,
      encProd (encProd encBits encBits) (encProd encBits encBits)
        ((rv.ephemeral₀, rv.body₀), (rv.ephemeral₁, rv.body₁))])

private theorem ddhOTViewCoinWord_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) :
    ddhOTViewCoinWord s (F.ddhOTEncoding.view.rep n d s v) = ddhOTSlotCoinsEnc s v.coins := by
  fin_cases s <;> rfl

private theorem ddhOTViewRecvWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) :
    ddhOTViewRecvWords s (F.ddhOTEncoding.view.rep n d s v) =
      Schedule.receivedWords (ddhOTSchedule (F.Carrier d))
        (ddhOTMessageEncodings F d) v.received := by
  fin_cases s <;> rfl

private theorem ddhOTViewCoinWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (s : Fin 2) {f : γ → DDHOTViewWords s}
    (hf : ComputableInPolyTime f enc (F.ddhOTEncoding.view.enc s)) :
    ComputableInPolyTime (fun a => ddhOTViewCoinWord s (f a)) enc encBits := by
  fin_cases s
  · change ComputableInPolyTime
      (fun a => encDDHOTSenderBitCoins
        ⟨(f a).exponentBits, (f a).coinR₀Bits, (f a).coinS₀Bits,
          (f a).coinR₁Bits, (f a).coinS₁Bits⟩)
      enc encBits
    have _ : ComputableInPolyTime f enc encDDHOTSenderViewWords := hf
    realize_ppt
  · change ComputableInPolyTime (fun a => (f a).coinBits) enc encBits
    have _ : ComputableInPolyTime f enc encDDHOTReceiverViewWords := hf
    realize_ppt

private theorem ddhOTViewRecvWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (s : Fin 2) {f : γ → DDHOTViewWords s}
    (hf : ComputableInPolyTime f enc (F.ddhOTEncoding.view.enc s)) :
    ComputableInPolyTime (fun a => ddhOTViewRecvWords s (f a)) enc (encList encBits) := by
  fin_cases s
  · change ComputableInPolyTime
      (fun a => [encProd encBits encBits ((f a).branchKey₀, (f a).branchKey₁)])
      enc (encList encBits)
    have _ : ComputableInPolyTime f enc encDDHOTSenderViewWords := hf
    realize_ppt
  · change ComputableInPolyTime
      (fun a => [(f a).firstMessage,
        encProd (encProd encBits encBits) (encProd encBits encBits)
          (((f a).ephemeral₀, (f a).body₀), ((f a).ephemeral₁, (f a).body₁))])
      enc (encList encBits)
    have _ : ComputableInPolyTime f enc encDDHOTReceiverViewWords := hf
    realize_ppt

/-- Coin words appended to each party `i : I` by one DDH-OT oracle round along `parties`. -/
private def ddhOTSlotCoinWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (vw : (s : subCoalition parties I) → DDHOTViewWords s.val) (i : I) : List (List Bool) :=
  if h0 : parties 0 = i.val then
    [ddhOTViewCoinWord 0 (vw ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩)]
  else if h1 : parties 1 = i.val then
    [ddhOTViewCoinWord 1 (vw ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩)]
  else []

/-- Received message words appended to each party `i : I` by one DDH-OT oracle round along
`parties`. -/
private def ddhOTSlotRecvWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (vw : (s : subCoalition parties I) → DDHOTViewWords s.val) (i : I) : List (List Bool) :=
  if h0 : parties 0 = i.val then
    ddhOTViewRecvWords 0 (vw ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩)
  else if h1 : parties 1 = i.val then
    ddhOTViewRecvWords 1 (vw ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩)
  else []

private theorem ddhOTSlotCoinWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {vw : (a : γ) → (s : subCoalition parties I) → DDHOTViewWords s.val}
    (hvw : ComputableInPolyTime vw enc
      (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)) :
    ComputableInPolyTime (fun a => ddhOTSlotCoinWords I parties (vw a)) enc
      (encPi (encList encBits)) := by
  refine ComputableInPolyTime.pi fun i => ?_
  unfold ddhOTSlotCoinWords
  by_cases h0 : parties 0 = i.val
  · simp only [dite_eq_left h0]
    have _ := ddhOTViewCoinWord_polyTime F 0 ((ComputableInPolyTime.dpi_apply
      (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
      ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩).comp hvw)
    realize_ppt
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simp only [dite_eq_left h1]
      have _ := ddhOTViewCoinWord_polyTime F 1 ((ComputableInPolyTime.dpi_apply
        (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
        ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩).comp hvw)
      realize_ppt
    · simp only [dite_eq_right h1]
      realize_ppt

private theorem ddhOTSlotRecvWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {vw : (a : γ) → (s : subCoalition parties I) → DDHOTViewWords s.val}
    (hvw : ComputableInPolyTime vw enc
      (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)) :
    ComputableInPolyTime (fun a => ddhOTSlotRecvWords I parties (vw a)) enc
      (encPi (encList encBits)) := by
  refine ComputableInPolyTime.pi fun i => ?_
  unfold ddhOTSlotRecvWords
  by_cases h0 : parties 0 = i.val
  · simp only [dite_eq_left h0]
    exact ddhOTViewRecvWords_polyTime F 0 ((ComputableInPolyTime.dpi_apply
      (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
      ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩).comp hvw)
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simp only [dite_eq_left h1]
      exact ddhOTViewRecvWords_polyTime F 1 ((ComputableInPolyTime.dpi_apply
        (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
        ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩).comp hvw)
    · simp only [dite_eq_right h1]
      exact .const []

private theorem ddhOTSlotCoinWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (i : I) :
    ddhOTSlotCoinWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s)) i =
      (List.finRange 2).filterMap (fun s =>
        if h : parties s = i.val then
          some (ddhOTSlotCoinsEnc s
            (pushTupleRestrict parties I (fun t => (v t).coins) i s h))
        else none) := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  rw [hfr]
  unfold ddhOTSlotCoinWords
  simp only [List.filterMap_cons, List.filterMap_nil, pushTupleRestrict]
  by_cases h0 : parties 0 = i.val
  · have h1 : parties 1 ≠ i.val := fun h1 =>
      absurd (parties.injective (h0.trans h1.symm)) (by decide)
    simp only [h0, h1, ↓reduceDIte]
    exact congrArg (· :: []) (ddhOTViewCoinWord_eq F n d 0 _)
  · by_cases h1 : parties 1 = i.val
    · simp only [h0, h1, ↓reduceDIte]
      exact congrArg (· :: []) (ddhOTViewCoinWord_eq F n d 1 _)
    · simp only [h0, h1, ↓reduceDIte]

private theorem ddhOTSlotRecvWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (i : I) :
    ddhOTSlotRecvWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s)) i =
      Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
          (ddhOTMessageEncodings F d))
        (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
          (fun s => (v s).received) i) := by
  unfold ddhOTSlotRecvWords
  by_cases h0 : parties 0 = i.val
  · simp only [dite_eq_left h0]
    exact (ddhOTViewRecvWords_eq F n d 0 _).trans
      (Schedule.receivedWords_pushRestrict parties I i 0 h0
        (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
        (fun s => (v s).received)).symm
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simp only [dite_eq_left h1]
      exact (ddhOTViewRecvWords_eq F n d 1 _).trans
        (Schedule.receivedWords_pushRestrict parties I i 1 h1
          (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
          (fun s => (v s).received)).symm
    · simp only [dite_eq_right h1]
      exact (Schedule.receivedWords_embed_of_forall_ne parties
        (fun s => by fin_cases s <;> assumption) _ _ _).symm

private theorem ddhOT_receivedWords_oracle (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (encMsg : rest.OuterMessageEncodings) (i : Fin m)
    (rHead : Schedule.Received ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) i)
    (rTail : Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i) :
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
        (.oracle () parties :: rest)))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.compose (fun _ => ()) (.oracle () parties :: rest) encMsg))
      (Schedule.Received.append
        (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) rHead rTail) =
    Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
      (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
        (ddhOTMessageEncodings F d)) rHead ++
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.compose (fun _ => ()) rest encMsg)) rTail := by
  have h := Schedule.receivedWords_append
    ((ddhOTSchedule (F.Carrier d)).map
      (Round.embed ((Function.Embedding.refl (Fin 2)).trans parties)))
    (Schedule.MessageEncodings.embed ((Function.Embedding.refl (Fin 2)).trans parties)
      (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d))
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d)
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)
      (Schedule.OuterMessageEncodings.compose (fun _ => ()) rest encMsg))
    rHead rTail
  exact h.trans (congrArg (· ++ _) rfl)

/-- Group-element OT query induced by a Boolean OT query via `bitToGroup (F.generator d)`. -/
private def bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) : (s : Fin 2) → OTIn (F.Carrier d) s :=
  Fin.cases (motive := fun s => OTIn (F.Carrier d) s)
    (bitToGroup (F.generator d) (q 0).1, bitToGroup (F.generator d) (q 0).2) (fun _ => q 1)

private theorem otOutputs_bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) (s : Fin 2) :
    otOutputs (bitOTGroupQuery F d q) s =
      Fin.cases (motive := fun s => OTOut (F.Carrier d) s) ()
        (fun _ => (bitToGroup (F.generator d) (otOutputs q 1 : Bool) : F.Carrier d)) s := by
  fin_cases s
  · rfl
  · let b : Bool := q 1
    change (if b then bitToGroup (F.generator d) (q 0).2
      else bitToGroup (F.generator d) (q 0).1) =
      bitToGroup (F.generator d) (if b then (q 0).2 else (q 0).1)
    cases b <;> rfl

private theorem encode_bitToGroup_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {b : γ → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => F.encode (d a) (bitToGroup (F.generator (d a)) (b a)))
      enc encBits :=
  (hb.ite' (F.computableInPolyTime_encode_generator hd)
    (F.computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by cases b a <;> rfl

private theorem otOutputs_bool_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {q : γ → (s : Fin 2) → OTIn Bool s}
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime (fun a => (otOutputs (q a) 1 : Bool)) enc encBool := by
  let f0 : γ → Bool × Bool := fun a => q a 0
  let f1 : γ → Bool := fun a => q a 1
  have _ : ComputableInPolyTime f0 enc (encProd encBool encBool) :=
    (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have _ : ComputableInPolyTime f1 enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  exact (by realize_ppt : ComputableInPolyTime
      (fun a => if f1 a then (f0 a).2 else (f0 a).1) enc encBool).of_enc_eq fun _ => rfl

private theorem simInput_bitOTGroupQuery_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a =>
        ({ secParam := n a
           desc := d a
           inputs := J.restrict (bitOTGroupQuery F (d a) (q a))
           outputs := J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))) } :
          SimInput F.ddhOTProbFamily J))
      enc (encSimInput F.ddhOTEncoding) := by
  have hq0 : ComputableInPolyTime (fun a => (q a 0 : Bool × Bool)) enc (encProd encBool encBool) :=
    (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have hq1 : ComputableInPolyTime (fun a => (q a 1 : Bool)) enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  have _ := encode_bitToGroup_polyTime F hd
    (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).1) enc encBool)
  have _ := encode_bitToGroup_polyTime F hd
    (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).2) enc encBool)
  have hin : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.input.encCoalition (n a) (d a) J
        (J.restrict (bitOTGroupQuery F (d a) (q a)))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.input.rep (n a) (d a) s.val (bitOTGroupQuery F (d a) (q a) s.val))
      (enc := fun s : J => F.ddhOTEncoding.input.enc s.val)
      fun ⟨s, _⟩ => by
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
        · change ComputableInPolyTime
            (fun a => (F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).1),
              F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).2)))
            enc (encProd encBits encBits)
          realize_ppt
        · obtain rfl := Fin.fin_one_eq_zero s
          exact hq1).encoding_comp
  have hout : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.output.encCoalition (n a) (d a) J
        (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.output.rep (n a) (d a) s.val
          (otOutputs (bitOTGroupQuery F (d a) (q a)) s.val))
      (enc := fun s : J => F.ddhOTEncoding.output.enc s.val)
      fun ⟨s, _⟩ => by
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
        · exact .const ()
        · obtain rfl := Fin.fin_one_eq_zero s
          exact (encode_bitToGroup_polyTime F hd (otOutputs_bool_polyTime hq)).of_enc_eq fun a => by
            change F.encode (d a) (otOutputs (bitOTGroupQuery F (d a) (q a)) 1) = _
            rw [otOutputs_bitOTGroupQuery]
            rfl).encoding_comp
  exact encSimInput_mk_polyTime F.ddhOTEncoding hn hd hin hout

/-- Uniform strict-PPT witness for `F.ddhOTProbSimAll` on a Boolean OT query lifted by
`bitToGroup`. -/
private theorem isPPTOn_ddhOTProbSimAll_bitOT {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (v s)) <$>
        F.ddhOTProbSimAll (n a) (d a) J
          (J.restrict (bitOTGroupQuery F (d a) (q a)))
          (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a)))) := by
  have hsim : IsPPTOn (encSimInput F.ddhOTEncoding)
      (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun y =>
        (fun v s => F.ddhOTEncoding.view.rep y.secParam y.desc s.val (v s)) <$>
          F.ddhOTProbSimAll y.secParam y.desc J y.inputs y.outputs := by
    have hcases : ∀ K : Finset (Fin 2), K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = Finset.univ := by decide
    rcases hcases J with rfl | rfl | rfl | rfl
    · exact (SimulatorFamily.isPPT_empty F.ddhOTEncoding).congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_empty]
    · exact F.isPPT_ddhOTSenderSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_sender]
    · exact F.isPPT_ddhOTReceiverSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_receiver]
    · exact F.isPPT_ddhOTFullSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_univ]
  exact hsim.preprocess (simInput_bitOTGroupQuery_polyTime F J hn hd hq)

/-- Uniform strict-PPT witness for `(F.ddhOTProbProtocol n d).realJointProg noOracleWorld J` on a
Boolean OT query lifted by `bitToGroup`, returning the encoded view words of `J`. -/
private theorem isPPTOn_ddhOTRealJoint_bitOT {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun r s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 s)) <$>
        (F.ddhOTProbProtocol (n a) (d a)).realJointProg noOracleWorld J
          (bitOTGroupQuery F (d a) (q a)) := by
  have hfull := F.isPPT_ddhOTFullSimProb.preprocess
    (simInput_bitOTGroupQuery_polyTime F Finset.univ hn hd hq)
  refine (hfull.map (ComputableInPolyTime.dpi fun s =>
    ComputableInPolyTime.dpi_apply (fun t : (Finset.univ : Finset (Fin 2)) =>
      F.ddhOTEncoding.view.enc t.val) ⟨s.val, Finset.mem_univ _⟩)).congr fun a => ?_
  have huniv := congrArg (PMF.map fun r (s : J) =>
      F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 ⟨s.val, Finset.mem_univ _⟩))
    (F.idealJoint_ddhOTProb_univ (n a) (d a) (bitOTGroupQuery F (d a) (q a)))
  simpa only [Protocol.eval_realJointProg, Protocol.realJoint, idealJoint, otFunctionality,
    Functionality.ofDeterministic, PMF.map, Prod.map, Finset.restrict, pmf_norm, Function.comp_def]
    using huniv

/-- DDH challenge kernel (`ddhOTProbReduction` without continuation) at a corrupted-receiver round
`J = {1}` on a Boolean OT query lifted by `bitToGroup`. -/
private noncomputable def ddhOTChallengeViewProg (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (q : (s : Fin 2) → OTIn Bool s) :
    ProbComp ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier x.groupParameters))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier x.groupParameters)) s.val) := do
  let bBits ← F.sampleExpBits x.secParam x.groupParameters
  let rBits ← F.sampleExpBits x.secParam x.groupParameters
  let sBits ← F.sampleExpBits x.secParam x.groupParameters
  let d := x.groupParameters
  let qord := F.order d
  let b : ZMod qord := (BitString.binaryValue bBits : ZMod qord)
  let r : ZMod qord := (BitString.binaryValue rBits : ZMod qord)
  let s : ZMod qord := (BitString.binaryValue sBits : ZMod qord)
  let qg := bitOTGroupQuery F d q
  let σ : Bool := q 1
  let e := r • F.generator d + s • x.leftPublic
  let c_σ := b • e + if σ then (qg 0).2 else (qg 0).1
  let c_other := x.candidateShared - b • x.rightPublic + if σ then (qg 0).1 else (qg 0).2
  let reply := if σ then ((x.rightPublic, c_other), (e, c_σ))
    else ((e, c_σ), (x.rightPublic, c_other))
  return singletonView
    (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits x.leftPublic reply)

private theorem isPPTOn_ddhOTChallengeViewProg {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2)) (hJ : J = {1})
    {x : γ → F.DDHInput} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (x a).secParam (x a).groupParameters s.val
        (v ⟨s.val, hJ ▸ s.property⟩)) <$> ddhOTChallengeViewProg F (x a) (q a) := by
  subst hJ
  have _ := F.isPPTOn_sampleExpBits (F.encDDHInput_secParam_polyTime hx)
    (F.encDDHInput_groupParameters_polyTime hx)
  have hd := F.encDDHInput_groupParameters_polyTime hx
  have hq0 : ComputableInPolyTime (fun a => (q a 0 : Bool × Bool)) enc (encProd encBool encBool) :=
    (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have _ := encode_bitToGroup_polyTime F hd
    (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).1) enc encBool)
  have _ := encode_bitToGroup_polyTime F hd
    (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).2) enc encBool)
  have _ : ComputableInPolyTime (fun a => (q a 1 : Bool)) enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  have hview : IsPPTOn enc encDDHOTReceiverViewWords (fun a => do
      let b ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let r ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let s ← F.sampleExpBits (x a).secParam (x a).groupParameters
      pure (F.ddhOTReceiverViewWordsOf (x a)
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).1))
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).2))
        (q a 1) b r s)) := by
    realize_ppt
  refine (hview.map (ComputableInPolyTime.dpi
    (values := fun v (i : ({1} : Finset (Fin 2))) => (Finset.mem_singleton.mp i.property).symm ▸ v)
    (enc := fun s : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc s.val) fun ⟨s, hs⟩ => by
      obtain rfl := Finset.mem_singleton.mp hs
      exact .id')).congr fun a => ?_
  simp only [ddhOTChallengeViewProg, PMF.map, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun r =>
    congrArg (PMF.bind _) (funext fun s => congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_))))
  obtain rfl := Finset.mem_singleton.mp hi
  exact F.ddhOTReceiverViewWordsOf_eq (x a) _ _ (q a 1) b r s

/-! #### Structural PPT inductions for `bitOTOfGroupOT`-composed `Steps` -/

/-- Word-level output of running `Steps.compose (fun _ => bitOTOfGroupOT (F.generator d)) steps`
under a DDH-OT kernel: each corrupted party's subcoin words and received message words, plus all
parties' outputs. -/
private abbrev KernelWords {m : ℕ} (I : Finset (Fin m)) (Out : Fin m → Type) : Type :=
  ((i : I) → List (List Bool)) × ((i : I) → List (List Bool)) × ((i : Fin m) → Out i)

private noncomputable abbrev encKernelWords {m : ℕ} (I : Finset (Fin m)) {Out : Fin m → Type}
    (encOut : (i : Fin m) → Out i ↪ List Bool) : KernelWords I Out ↪ List Bool :=
  encProd (encPi (encList encBits)) (encProd (encPi (encList encBits)) (encDPi encOut))

/-- Project the typed result of `kernelProg` along `Steps.compose (fun _ => bitOTOfGroupOT _)` to
`KernelWords`. -/
private noncomputable def kernelResWords (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (sc₀ : Schedule m (otSpec Bool)) (encMsg : sc₀.OuterMessageEncodings)
    {Out : Fin m → Type}
    (res : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i.val) ×
      ((i : Fin m) → Out i)) : KernelWords I Out :=
  (fun i => Schedule.subCoinsWords (fun _ => ddhOTSlotCoinsEnc) _ (res.1 i).1,
   fun i => Schedule.receivedWords _
     (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
       (Schedule.OuterMessageEncodings.compose (fun _ => ()) sc₀ encMsg)) (res.1 i).2,
   res.2)

private theorem stateAfterMessage_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    {st : (a : γ) → (i : Fin m) → State i} {msg : γ → Msg}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hmsg : ComputableInPolyTime msg enc em) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
        (receiver := r₀) (msg a) i))
      enc (encDPi fun i => encProd (encState i) (encRoundMessageReceived em i)) := by
  refine ComputableInPolyTime.dpi fun i => ?_
  have _ := (ComputableInPolyTime.dpi_apply encState i).comp hst
  have _ : ComputableInPolyTime
      (fun a => Round.deliverMessage (spec := otSpec Bool) (sender := s₀) (receiver := r₀)
        (msg a) i)
      enc (encRoundMessageReceived em i) := by
    by_cases hi : i = r₀
    · exact hmsg.of_enc_eq fun a => by simp [encRoundMessageReceived, hi]
    · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun a => by
        simp [encRoundMessageReceived, hi]
  realize_ppt

private theorem stateAfterOracleBool_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (parties : Fin 2 ↪ Fin m) {st : (a : γ) → (i : Fin m) → State i}
    {q : (a : γ) → (s : Fin 2) → OTIn Bool s}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs (q a)) i))
      enc (encDPi fun i => encProd (encState i) (encRoundOracleBoolReceived parties i)) := by
  have hans := otOutputs_bool_polyTime hq
  refine ComputableInPolyTime.dpi fun i => ?_
  have _ := (ComputableInPolyTime.dpi_apply encState i).comp hst
  have _ : ComputableInPolyTime
      (fun a => Round.deliverOracle (spec := otSpec Bool) (op := ()) parties (otOutputs (q a)) i)
      enc (encRoundOracleBoolReceived parties i) := by
    by_cases hi : parties 1 = i
    · exact hans.of_enc_eq fun a => by
        simp only [encRoundOracleBoolReceived, Function.Embedding.coeFn_mk, dite_eq_left hi,
          Round.deliverOracle_apply]
        rfl
    · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun a => by
        simp [encRoundOracleBoolReceived, hi]
  realize_ppt

private theorem bitOTGroupQuery_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) :
    (fun s : Fin 2 =>
      Fin.cases (motive := fun s => OTIn Bool s × Unit → OTIn (F.Carrier d) s)
        (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (F.generator d) m₀, bitToGroup (F.generator d) m₁))
        (fun _ ⟨b, _⟩ => b) s (q s, ())) = bitOTGroupQuery F d q := by
  funext s; fin_cases s <;> rfl

private theorem bitOTNextState_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    {State : Fin m → Type} (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (query : (s : Fin 2) → State (parties s) → OTIn Bool s) (st : (i : Fin m) → State i)
    (i : Fin m) :
    ((st i,
        fun (s : Fin 2) (hs : parties s = i) =>
          Fin.cases (motive := fun s =>
              OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
            (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator d) (ans 0)) s
            (query s (hs.symm ▸ st i), ())
            (Fin.cons
              (otOutputs (bitOTGroupQuery F d (fun s => query s (st (parties s)))) s) Fin.elim0)),
      Schedule.unitSubCoins rest i) =
    ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i), Schedule.unitSubCoins rest i) := by
  refine Prod.ext (Prod.ext rfl (funext fun s => funext fun hs => ?_)) rfl
  fin_cases s
  · rfl
  · change groupToBit (F.generator d)
        (otOutputs (bitOTGroupQuery F d (fun s => query s (st (parties s)))) 1) =
      otOutputs (fun s => query s (st (parties s))) 1
    rw [otOutputs_bitOTGroupQuery]
    exact groupToBit_leftInverse (F.generator_ne_zero d) _

private theorem bitOTNextState_raw_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    {State : Fin m → Type} (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (query : (s : Fin 2) → State (parties s) → OTIn Bool s) (st : (i : Fin m) → State i) :
    (fun i : Fin m => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i), Schedule.unitSubCoins rest i)) =
    fun i : Fin m => ((st i, fun (s : Fin 2) (hs : parties s = i) =>
        Fin.cases (motive := fun s =>
            OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
          (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator d) (ans 0)) s
          (query s (hs.symm ▸ st i), ())
          (Fin.cons (otOutputs (fun s => Fin.cases
            (motive := fun s => OTIn Bool s × Unit → OTIn (F.Carrier d) s)
            (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (F.generator d) m₀, bitToGroup (F.generator d) m₁))
            (fun _ ⟨b, _⟩ => b) s (query s (st (parties s)), ())) s) Fin.elim0)),
      Schedule.unitSubCoins rest i) := by
  funext i
  rw [bitOTGroupQuery_eq]
  exact (bitOTNextState_eq F d parties rest query st i).symm

private def prependMsgWord {m : ℕ} {I : Finset (Fin m)} {Out : Fin m → Type}
    (r₀ : Fin m) (msgWord : List Bool) (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (c, (fun i : I => if i.val = r₀ then msgWord :: r i else r i), o)

private def prependDDHOTSlotWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {Out : Fin m → Type} (vw : (s : subCoalition parties I) → DDHOTViewWords s.val)
    (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (fun i => ddhOTSlotCoinWords I parties vw i ++ c i,
   fun i => ddhOTSlotRecvWords I parties vw i ++ r i, o)

private abbrev prependOracleRes (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type}
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :=
  (fun i : I =>
    ((pushTupleRestrict parties I (fun s => (v s).coins) i, (res.1 i).1),
      Schedule.Received.append
        (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
          (fun s => (v s).received) i) (res.1 i).2), res.2)

private abbrev prependMsgRes (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) {s₀ r₀ : Fin m} {Msg : Type} (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type} (msg : Msg)
    (res : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :=
  (fun i : I => ((res.1 i).1, (Round.deliverMessage (spec := noOracleSpec)
    (sender := s₀) (receiver := r₀) msg i.val, (res.1 i).2)), res.2)

private theorem kernelResWords_message_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    (rest : Schedule m (otSpec Bool)) (er : rest.OuterMessageEncodings) {Out : Fin m → Type}
    (msg : Msg)
    (res : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :
    prependMsgWord r₀ (em msg) (kernelResWords F d I rest er res) =
    kernelResWords F d I (.message s₀ r₀ Msg :: rest) (em, er)
      (prependMsgRes F d I rest (s₀ := s₀) (r₀ := r₀) msg res) :=
  Prod.ext rfl (Prod.ext (funext fun i => by
    by_cases hi : i.val = r₀ <;>
      simp [prependMsgWord, kernelResWords, Schedule.OuterMessageEncodings.compose,
        Schedule.MessageEncodings.compose, Schedule.receivedWords, hi]) rfl)

private theorem kernelResWords_oracle_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type} (encMsg : rest.OuterMessageEncodings)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :
    prependDDHOTSlotWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s))
        (kernelResWords F d I rest encMsg res) =
    kernelResWords F d I (.oracle () parties :: rest) encMsg
      (prependOracleRes F d I parties rest v res) :=
  Prod.ext
    (funext fun i => by
      simp only [prependDDHOTSlotWords, kernelResWords, ddhOTSlotCoinWords_eq]
      rfl)
    (Prod.ext (funext fun i =>
      (congrArg (· ++ _) (ddhOTSlotRecvWords_eq F n d I parties v i)).trans
        (ddhOT_receivedWords_oracle F d parties rest encMsg i.val _ _).symm) rfl)

private theorem prependMsgWord_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool)
    {Msg : Type} (em : Msg ↪ List Bool) (r₀ : Fin m) {msg : γ → Msg}
    (hmsg : ComputableInPolyTime msg enc em) :
    let encW := encKernelWords I encOut
    ComputableInPolyTime (fun p : γ × KernelWords I Out => prependMsgWord r₀ (em (msg p.1)) p.2)
      (encProd enc encW) encW := by
  intro encW
  have _ : ComputableInPolyTime (fun p : γ × KernelWords I Out => em (msg p.1))
      (encProd enc encW) encBits := (hmsg.comp (ComputableInPolyTime.fst enc encW)).encoding_comp
  have _ : ComputableInPolyTime
      (fun ⟨a, _, r, _⟩ => fun i : I => if i.val = r₀ then em (msg a) :: r i else r i)
      (encProd enc encW) (encPi (encList encBits)) := by
    refine ComputableInPolyTime.pi fun i => ?_
    have _ : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r i) (encProd enc encW) (encList encBits) :=
      (ComputableInPolyTime.pi_apply (encList encBits) i).comp
        (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r)
          (encProd enc encW) (encPi (encList encBits)))
    by_cases hi : i.val = r₀
    · simp only [hi, ↓reduceIte]; realize_ppt
    · simp only [hi, ↓reduceIte]; realize_ppt
  realize_ppt [prependMsgWord]

private theorem prependDDHOTSlotWords_polyTime (F : PrimeOrderGroupFamily) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) {Out : Fin m → Type}
    (encOut : (i : Fin m) → Out i ↪ List Bool) :
    let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun p : ((s : subCoalition parties I) → DDHOTViewWords s.val) × KernelWords I Out =>
        prependDDHOTSlotWords I parties p.1 p.2)
      (encProd encV encW) encW := by
  intro encV encW
  have hheadC := ddhOTSlotCoinWords_polyTime F I parties (ComputableInPolyTime.fst encV encW)
  have hheadR := ddhOTSlotRecvWords_polyTime F I parties (ComputableInPolyTime.fst encV encW)
  have htailC : ComputableInPolyTime (fun ⟨_, c, _, _⟩ => c)
      (encProd encV encW) (encPi (encList encBits)) := by realize_ppt
  have htailR : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r)
      (encProd encV encW) (encPi (encList encBits)) := by realize_ppt
  have _ : ComputableInPolyTime
      (fun ⟨vw, c, _, _⟩ => fun i : I => ddhOTSlotCoinWords I parties vw i ++ c i)
      (encProd encV encW) (encPi (encList encBits)) := ComputableInPolyTime.pi fun i => by
    have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp hheadC
    have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp htailC
    realize_ppt
  have _ : ComputableInPolyTime
      (fun ⟨vw, _, r, _⟩ => fun i : I => ddhOTSlotRecvWords I parties vw i ++ r i)
      (encProd encV encW) (encPi (encList encBits)) := ComputableInPolyTime.pi fun i => by
    have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp hheadR
    have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp htailR
    realize_ppt
  realize_ppt [prependDDHOTSlotWords]

private theorem kernelWords_done_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    {output : (i : Fin m) → State i → Out i} {st : γ → (i : Fin m) → State i}
    (hout : ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i))
    (hst : ComputableInPolyTime st enc (encDPi encState)) :
    ComputableInPolyTime
      (fun a : γ => ((fun _ : I => []), (fun _ : I => []), fun i => output i (st a i)))
      enc (encKernelWords I encOut) := by
  have _ : ComputableInPolyTime (fun a i => output i (st a i)) enc (encDPi encOut) :=
    ComputableInPolyTime.dpi fun i =>
      (hout i).comp ((ComputableInPolyTime.dpi_apply encState i).comp hst)
  realize_ppt

/-- Ideal DDH-OT kernel execution on `steps` composed with `bitOTOfGroupOT`, projected to
`KernelWords`. -/
private noncomputable def bitOTIdealKernelResProg (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)}
    {State Out : Fin m → Type} (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (st : (i : Fin m) → State i) : ProbComp (KernelWords I Out) :=
  kernelResWords F d I sc₀ encMsg <$>
    kernelProg (fun _ J q => idealJoint (otWorld (F.Carrier d) ()) J (F.ddhOTProbSimAll n d J) q)
      I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator d)) steps)
      (fun i => (st i, Schedule.unitSubCoins sc₀ i))

private theorem isPPTOn_bitOTIdealKernelProg {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : OTBoolStepsPolyTime encState encOut encMsg steps) :
    ∀ {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
      {st : (a : γ) → (i : Fin m) → State i},
      ComputableInPolyTime n enc encUnary →
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn enc (encKernelWords I encOut) fun a =>
        bitOTIdealKernelResProg F (n a) (d a) I encMsg steps (st a) := by
  induction steps with
  | done output =>
    intro γ enc n d st _ _ hst
    have _ := kernelWords_done_polyTime I encState encOut hsteps hst
    refine (by realize_ppt : IsPPTOn enc (encKernelWords I encOut) fun a =>
        pure (fun _ => [], fun _ => [], fun i => output i (st a i))).congr fun a => by
      simp [bitOTIdealKernelResProg, kernelProg, Steps.compose, kernelResWords, Schedule.compose,
        Schedule.subCoinsWords, Schedule.receivedWords]
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    intro γ enc n d st hn hd hst
    rcases encMsg with ⟨em, er⟩
    rcases hsteps with ⟨hsend, hnext⟩
    have hmsg := hsend.comp ((ComputableInPolyTime.dpi_apply encState s₀).comp hst)
    have _ := ih _ encOut er hnext hn hd
      (stateAfterMessage_polyTime encState (s₀ := s₀) (r₀ := r₀) em hst hmsg)
    have _ := prependMsgWord_polyTime I encOut em r₀ hmsg
    refine (by realize_ppt : IsPPTOn enc (encKernelWords I encOut) fun a => do
        let w ← bitOTIdealKernelResProg F (n a) (d a) I (sc₀ := rest) er next
          (fun i => (st a i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
            (receiver := r₀) (send (st a s₀)) i))
        pure (prependMsgWord r₀ (em (send (st a s₀))) w)).congr fun a => ?_
    simp only [bitOTIdealKernelResProg, Steps.compose, kernelProg, kernelProg_mapState, pmf_norm]
    exact congrArg (PMF.map · _) (funext fun res =>
      kernelResWords_message_eq F (d a) I em rest er (send (st a s₀)) res)
  | @oracle _ _ op parties rest query next ih =>
    intro γ enc n d st hn hd hst
    rcases op with ⟨⟩
    rcases hsteps with ⟨hquery, hnext⟩
    have hq := ComputableInPolyTime.dpi fun s =>
      (hquery s).comp ((ComputableInPolyTime.dpi_apply encState (parties s)).comp hst)
    let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
    have hsim := isPPTOn_ddhOTProbSimAll_bitOT F (subCoalition parties I) hn hd hq
    have htail := (ih _ encOut encMsg hnext hn hd
      (stateAfterOracleBool_polyTime encState parties hst hq)).preprocess (.fst enc encV)
    have _ := prependDDHOTSlotWords_polyTime F I parties encOut
    refine (hsim.bind_pair (htail.map_pair
      (by realize_ppt : ComputableInPolyTime
        (fun ⟨⟨_, vw⟩, w⟩ => prependDDHOTSlotWords I parties vw w)
        (encProd (encProd enc encV) (encKernelWords I encOut))
        (encKernelWords I encOut)))).congr fun a => ?_
    simp only [bitOTIdealKernelResProg, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
      Steps.embed, Steps.mapState, Steps.append, kernelProg, kernelProg_mapState, idealJoint,
      otWorld, otFunctionality, Functionality.ofDeterministic, Schedule.unitSubCoins,
      pullRoundReceived, pmf_norm, ← bitOTGroupQuery_eq]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [bitOTNextState_raw_eq F (d a) parties rest query (st a)]
    exact congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (kernelResWords_oracle_eq F (n a) (d a) I parties rest encMsg v_sub res))

/-- Post-processing applied by `F.roundEnvToDDHDistinguisher` to a `roundEnvProg` outcome. -/
private noncomputable def ddhRoundPost (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    (e : Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier x.groupParameters))
      (fun _ => ddhOTSchedule (F.Carrier x.groupParameters))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) : ProbComp Bool :=
  match e with
  | .inl b => pure b
  | .inr c =>
    if h : c.coalition = {1} then
      F.ddhOTProbReduction x.secParam x.groupParameters c.query
        (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2))
        x.leftPublic x.rightPublic x.candidateShared
    else pure false

/-- Fused `roundEnvProg ... >>= ddhRoundPost` program along `bitOTOfGroupOT`-composed `steps`
with a word-level continuation `W`. -/
private noncomputable def bitOTRoundEnvDDHProg (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    {m : ℕ} (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀) (j : ℕ)
    (st : (i : Fin m) → State i) (W : KernelWords I Out → ProbComp Bool) : ProbComp Bool :=
  roundEnvProg (otWorld (F.Carrier x.groupParameters))
      (fun _ => F.ddhOTProbSimAll x.secParam x.groupParameters)
      (fun _ J q => (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg
        noOracleWorld J q)
      I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) steps) j
      (fun i => (st i, Schedule.unitSubCoins sc₀ i))
      (fun res => W (kernelResWords F x.groupParameters I sc₀ encMsg res)) >>=
    ddhRoundPost F x

/-- Option-returning typed `roundEnvProg ... >>= ddhRoundPost` sampler along
`bitOTOfGroupOT`-composed `steps` without any distinguisher `W` or `D`: evaluates to `none` iff
the challenged round `j` has non-receiver coalition `≠ {1}`. -/
private noncomputable def bitOTRoundEnvDDHTypedOpt (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    {m : ℕ} (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (j : ℕ) (st : (i : Fin m) → State i) :
    ProbComp (Option (((i : I) →
        Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀)
          i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier x.groupParameters))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀))
          i.val) × ((i : Fin m) → Out i))) :=
  match steps, j with
  | .done output, _ =>
    pure (some (fun _ => ((), ()), fun i => output i (st i)))
  | .message (sender := s₀) (receiver := r₀) send next, j =>
    (Option.map (prependMsgRes F x.groupParameters I _ (send (st s₀)))) <$>
      bitOTRoundEnvDDHTypedOpt F x I next j fun i =>
        (st i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i)
  | .oracle (op := op) (parties := parties) (sc := rest) query next, 0 =>
    match op with
    | () =>
      if hc : subCoalition parties I = ({1} : Finset (Fin 2)) then do
        let v ← ddhOTChallengeViewProg F x fun s => query s (st (parties s))
        let res ← kernelProg (fun _ J q =>
            idealJoint (otWorld (F.Carrier x.groupParameters) ()) J
              (F.ddhOTProbSimAll x.secParam x.groupParameters J) q)
          I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) next)
          fun i => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
            (otOutputs fun s => query s (st (parties s))) i), Schedule.unitSubCoins rest i)
        pure (some (prependOracleRes F x.groupParameters I parties rest
          (fun s => v ⟨s.val, hc ▸ s.property⟩) res))
      else
        pure none
  | .oracle (op := op) (parties := parties) (sc := rest) query next, j + 1 =>
    match op with
    | () => do
      let r ← (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg noOracleWorld
        (subCoalition parties I) (bitOTGroupQuery F x.groupParameters fun s =>
          query s (st (parties s)))
      let res? ← bitOTRoundEnvDDHTypedOpt F x I next j fun i =>
        (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
          (otOutputs fun s => query s (st (parties s))) i)
      pure (res?.map (prependOracleRes F x.groupParameters I parties rest r.1))

/-- Every output tuple in the support of `(F.ddhOTProbProtocol n d).realJointProg` equals
`otOutputs q`. -/
private theorem realJointProg_ddhOT_snd_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn (F.Carrier d) s)
    {r : ((s : J) → PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (ddhOTSchedule (F.Carrier d)) s.val) × ((s : Fin 2) → OTOut (F.Carrier d) s)}
    (hr : r ∈ (ProbComp.eval ((F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)).support) :
    r.2 = otOutputs q := by
  supp_cases hr [Protocol.eval_realJointProg, Protocol.realJoint,
    PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith] with
      ⟨⟨_, _⟩, ⟨_, -, _, -, hpair⟩, rfl⟩
  exact congrArg Prod.snd hpair

private theorem steps_compose_bitOT_oracle {G : Type} [Zero G] [DecidableEq G] {m : ℕ}
    {State Out : Fin m → Type} {parties : Fin 2 ↪ Fin m} {rest : Schedule m (otSpec Bool)}
    {query : (s : Fin 2) → State (parties s) → OTIn Bool s}
    {next : Steps (fun i => State i × (Round.oracle (spec := otSpec Bool) () parties).Received i)
      Out rest}
    (g : G) :
    Steps.compose (fun _ => bitOTOfGroupOT g) (.oracle (op := ()) (sc := rest) query next) =
      (((Steps.embed parties (fun i => State i × Schedule.SubCoins (fun _ _ => Unit) rest i)
          (mappedOT (bitToGroup g) (groupToBit g)).steps).mapState
        (fun i st_i =>
          ((st_i.1, st_i.2.2),
            fun (s : Fin 2) (hs : parties s = i) =>
              (query s (hs.symm ▸ st_i.1), st_i.2.1 s hs)))).append
        ((Steps.compose (fun _ => bitOTOfGroupOT g) next).mapState fun _ st_i =>
          ((st_i.1.1, st_i.2), st_i.1.2))) :=
  rfl

private theorem eval_roundEnvProg_ddh_eq_typedOpt (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    {m : ℕ} (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (j : ℕ) (st : (i : Fin m) → State i)
    (K : ((i : I) →
        Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀)
          i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier x.groupParameters))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀))
          i.val) × ((i : Fin m) → Out i) → ProbComp Bool) :
    ProbComp.eval
        (roundEnvProg (otWorld (F.Carrier x.groupParameters))
            (fun _ => F.ddhOTProbSimAll x.secParam x.groupParameters)
            (fun _ J q => (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg
              noOracleWorld J q)
            I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) steps) j
            (fun i => (st i, Schedule.unitSubCoins sc₀ i)) K >>= ddhRoundPost F x) =
      ProbComp.eval
        (bitOTRoundEnvDDHTypedOpt F x I steps j st >>= fun r? => r?.elim (pure false) K) := by
  induction steps generalizing j with
  | done output =>
    simp [bitOTRoundEnvDDHTypedOpt, Steps.compose, roundEnvProg, ddhRoundPost, pmf_norm]
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    simp only [bitOTRoundEnvDDHTypedOpt, Steps.compose, roundEnvProg, roundEnvProg_mapState]
    have hih := ih j (fun i => (st i, Round.deliverMessage (spec := otSpec Bool)
      (sender := s₀) (receiver := r₀) (send (st s₀)) i))
      (fun res => K (prependMsgRes F x.groupParameters I rest (s₀ := s₀) (r₀ := r₀)
        (send (st s₀)) res))
    erw [hih]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun r? => by cases r? <;> rfl)
  | @oracle _ Out' op parties rest query next ih =>
    rcases op with ⟨⟩
    cases j with
    | zero =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · simp only [bitOTRoundEnvDDHTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
          Steps.embed, Steps.mapState, Steps.append, Schedule.unitSubCoins, pullRoundReceived,
          Function.Embedding.refl_trans, roundEnvProg, ddhRoundPost, dite_eq_left hc,
          PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf,
          ddhOTChallengeViewProg, roundDistinguisher, kernelProg_mapState, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => ?_)))
        rw [bitOTNextState_raw_eq F x.groupParameters parties rest query st]
        rfl
      · simp [bitOTRoundEnvDDHTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
          Steps.embed, Steps.mapState, Steps.append, Schedule.unitSubCoins, pullRoundReceived,
          Function.Embedding.refl_trans, roundEnvProg, ddhRoundPost, dite_eq_right hc, pmf_norm]
    | succ j =>
      rw [steps_compose_bitOT_oracle]
      simp only [bitOTRoundEnvDDHTypedOpt, mappedOT, seqOTSteps, Steps.embed, Steps.mapState,
        Steps.append, Schedule.unitSubCoins, pullRoundReceived, Function.Embedding.refl_trans,
        roundEnvProg, roundEnvProg_mapState, pmf_norm, ← bitOTGroupQuery_eq]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hr' : r ∈ (ProbComp.eval ((F.ddhOTProbProtocol x.secParam
          x.groupParameters).realJointProg noOracleWorld (subCoalition parties I)
          (bitOTGroupQuery F x.groupParameters fun s => query s (st (parties s))))).support := by
        rw [← bitOTGroupQuery_eq]
        exact hr
      have hr2 := realJointProg_ddhOT_snd_eq F x.secParam x.groupParameters
        (subCoalition parties I) _ hr'
      have hst_eq : (fun i : Fin _ => ((st i, fun s (hs : parties s = i) =>
          Fin.cases (motive := fun s =>
              OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier x.groupParameters) s) → OTOut Bool s)
            (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator x.groupParameters) (ans 0)) s
            (query s (hs.symm ▸ st i), ())
            (Fin.cons (Round.deliverOracle (spec := otSpec (F.Carrier x.groupParameters)) (op := ())
              parties r.2 i s hs) Fin.elim0)), Schedule.unitSubCoins rest i)) =
          fun i => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
            (otOutputs fun s => query s (st (parties s))) i), Schedule.unitSubCoins rest i) := by
        rw [hr2]
        exact funext (bitOTNextState_eq F x.groupParameters parties rest query st)
      rw [hst_eq]
      have hih := ih j
        (fun i => (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
          (otOutputs fun s => query s (st (parties s))) i))
        (fun res => K (prependOracleRes F x.groupParameters I parties rest r.1 res))
      rw [ProbComp.eval_bind] at hih
      refine Eq.trans ?_ (hih.trans ?_)
      · rfl
      · rw [ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun r? => by cases r? <;> rfl)

private theorem isSome_of_mem_support_bitOTRoundEnvDDHTypedOpt {F : PrimeOrderGroupFamily}
    {x : F.DDHInput} {m : ℕ} {I : Finset (Fin m)} {sc₀ : Schedule m (otSpec Bool)}
    {State Out : Fin m → Type} (steps : Steps State Out sc₀) (j : ℕ) (st : (i : Fin m) → State i)
    (hj : nthOracleSubCoalition I sc₀ j = some {1}) {r? : Option _}
    (hr : r? ∈ (ProbComp.eval (bitOTRoundEnvDDHTypedOpt F x I steps j st)).support) :
    r?.isSome = true := by
  induction steps generalizing j with
  | done _ =>
    simp [nthOracleSubCoalition] at hj
  | @message _ _ s₀ r₀ Msg rest send next ih =>
    simp only [bitOTRoundEnvDDHTypedOpt, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨r₀?, hr₀, rfl⟩
    simpa [Option.isSome_map] using ih j _ hj hr₀
  | @oracle _ _ op parties rest query next ih =>
    rcases op with ⟨⟩
    cases j with
    | zero =>
      have hc : subCoalition parties I = ({1} : Finset (Fin 2)) := by
        simpa [nthOracleSubCoalition] using hj
      simp only [bitOTRoundEnvDDHTypedOpt, dite_eq_left hc] at hr
      supp_cases hr
      rfl
    | succ j =>
      simp only [bitOTRoundEnvDDHTypedOpt, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      rcases hr with ⟨_, _, res?, hres, rfl⟩
      cases res? with
      | none => exact ih j _ hj hres
      | some res => rfl

private theorem isPPTOn_bitOTRoundEnvDDHWordOpt {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : OTBoolStepsPolyTime encState encOut encMsg steps) :
    ∀ (j : ℕ) {γ : Type} {enc : γ ↪ List Bool} {x : γ → F.DDHInput}
      {st : (a : γ) → (i : Fin m) → State i},
      ComputableInPolyTime x enc F.encDDHInput →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
        Option.map (kernelResWords F (x a).groupParameters I sc₀ encMsg) <$>
          bitOTRoundEnvDDHTypedOpt F (x a) I steps j (st a) := by
  induction steps with
  | done output =>
    intro j γ enc x st _ hst
    have _ := kernelWords_done_polyTime I encState encOut hsteps hst
    refine (by realize_ppt : IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
        pure (some (fun _ => [], fun _ => [], fun i => output i (st a i)))).congr fun a => by
      simp [bitOTRoundEnvDDHTypedOpt, kernelResWords, Schedule.compose, Schedule.subCoinsWords,
        Schedule.receivedWords, pmf_norm]
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    intro j γ enc x st hx hst; rcases encMsg with ⟨em, er⟩; rcases hsteps with ⟨hsend, hnext⟩
    have hmsg := hsend.comp ((ComputableInPolyTime.dpi_apply encState s₀).comp hst)
    have hih := ih _ encOut er hnext j hx
      (stateAfterMessage_polyTime encState (s₀ := s₀) (r₀ := r₀) em hst hmsg)
    have hprep : ComputableInPolyTime
        (fun p : (γ × Option (KernelWords I Out')) × KernelWords I Out' => (p.1.1, p.2))
        (encProd (encProd enc (encSilentOption (encKernelWords I encOut)))
          (encKernelWords I encOut)) (encProd enc (encKernelWords I encOut)) := by realize_ppt
    have hmap := (ComputableInPolyTime.optionMapWithInput
      (f := fun (p : γ × Option (KernelWords I Out')) w =>
        prependMsgWord r₀ (em (send (st p.1 s₀))) w)
      (.snd enc (encSilentOption (encKernelWords I encOut)))
      ((prependMsgWord_polyTime I encOut em r₀ hmsg).comp hprep |>.of_enc_eq fun _ => rfl)).isPPTOn
    refine (hih.bind_pair hmap).congr fun a => ?_
    simp only [bitOTRoundEnvDDHTypedOpt, pmf_norm, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r? => ?_)
    cases r? with
    | none => rfl
    | some r => exact congrArg (PMF.pure ∘ some) (kernelResWords_message_eq F (x a).groupParameters
        I em rest er (s₀ := s₀) (r₀ := r₀) (send (st a s₀)) r).symm
  | @oracle _ Out' op parties rest query next ih =>
    intro j γ enc x st hx hst; rcases op with ⟨⟩; rcases hsteps with ⟨hquery, hnext⟩
    have hq := ComputableInPolyTime.dpi fun s =>
      (hquery s).comp ((ComputableInPolyTime.dpi_apply encState (parties s)).comp hst)
    have hst' := stateAfterOracleBool_polyTime encState parties hst hq
    let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
    let encW := encKernelWords I encOut
    cases j with
    | zero =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · have _ := prependDDHOTSlotWords_polyTime F I parties encOut
        have hchal := isPPTOn_ddhOTChallengeViewProg F (subCoalition parties I) hc hx hq
        have htail := (isPPTOn_bitOTIdealKernelProg F I (sc₀ := rest) _ encOut encMsg next hnext
          (F.encDDHInput_secParam_polyTime hx) (F.encDDHInput_groupParameters_polyTime hx)
          hst').preprocess (.fst enc encV)
        refine (hchal.bind_pair (htail.bind_pair (by realize_ppt :
          IsPPTOn (encProd (encProd enc encV) encW) (encSilentOption encW)
            fun ⟨⟨_, vw⟩, w⟩ => pure (some (prependDDHOTSlotWords I parties vw w))))).congr
            fun a => ?_
        simp only [bitOTRoundEnvDDHTypedOpt, bitOTIdealKernelResProg, dite_eq_left hc, pmf_norm,
          Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun res =>
          congrArg (PMF.pure ∘ some) (kernelResWords_oracle_eq F (x a).secParam
            (x a).groupParameters I parties rest encMsg _ res)))
      · refine ((ComputableInPolyTime.const (encIn := enc)
            (encOut := encSilentOption encW) none).isPPTOn).congr fun a => by
          simp [bitOTRoundEnvDDHTypedOpt, dite_eq_right hc, pmf_norm]
    | succ j =>
      have hreal := isPPTOn_ddhOTRealJoint_bitOT F (subCoalition parties I)
        (F.encDDHInput_secParam_polyTime hx) (F.encDDHInput_groupParameters_polyTime hx) hq
      have hih := ih _ encOut encMsg hnext j (hx.comp (.fst enc encV)) (hst'.comp (.fst enc encV))
      have _ := prependDDHOTSlotWords_polyTime F I parties encOut
      have hmap := (ComputableInPolyTime.optionMapWithInput
        (f := fun (p : (γ × ((s : subCoalition parties I) → DDHOTViewWords s.val)) ×
            Option (KernelWords I Out')) w => prependDDHOTSlotWords I parties p.1.2 w)
        (.snd (encProd enc encV) (encSilentOption encW)) (by realize_ppt)).isPPTOn
      refine (hreal.bind_pair (hih.bind_pair hmap)).congr fun a => ?_
      simp only [bitOTRoundEnvDDHTypedOpt, pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun res? => ?_))
      cases res? with
      | none => rfl
      | some res => exact congrArg (PMF.pure ∘ some) (kernelResWords_oracle_eq F (x a).secParam
          (x a).groupParameters I parties rest encMsg r.1 res)

/-- Direct continuation-passing PPT induction for `bitOTRoundEnvDDHProg`. -/
private theorem isPPTOn_roundEnvProg_ddh {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : OTBoolStepsPolyTime encState encOut encMsg steps) :
    ∀ (j : ℕ) {γ : Type} {enc : γ ↪ List Bool} {x : γ → F.DDHInput}
      {st : (a : γ) → (i : Fin m) → State i} {W : γ × KernelWords I Out → ProbComp Bool},
      ComputableInPolyTime x enc F.encDDHInput →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn (encProd enc (encKernelWords I encOut)) encBool W →
      IsPPTOn enc encBool fun a =>
        bitOTRoundEnvDDHProg F (x a) I encMsg steps j (st a) fun w => W (a, w) := by
  intro j γ enc x st W hx hst hW
  have hopt := isPPTOn_bitOTRoundEnvDDHWordOpt F I encState encOut encMsg steps hsteps j hx hst
  have helim := IsPPTOn.optionElim
    (opt := (Prod.snd : γ × Option (KernelWords I Out) → Option (KernelWords I Out)))
    (onSome := fun (a : γ × Option (KernelWords I Out)) w => W (a.1, w))
    (ComputableInPolyTime.snd enc (encOption (encKernelWords I encOut)))
    (ComputableInPolyTime.const (encOut := encBool) false).isPPTOn
    (hW.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : (γ × Option (KernelWords I Out)) × KernelWords I Out => (p.1.1, p.2))
      (encProd (encProd enc (encOption (encKernelWords I encOut))) (encKernelWords I encOut))
      (encProd enc (encKernelWords I encOut))))
  refine (hopt.bind_pair helim).congr fun a => ?_
  rw [bitOTRoundEnvDDHProg, eval_roundEnvProg_ddh_eq_typedOpt, ProbComp.eval_bind,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res? => ?_)
  cases res? <;> rfl

/-- Assemble the flat `encDDHOTComposedGuessInput` field tuple from DDH input `a`, outer coins
`c₀`, inputs `x`, and `KernelWords`. -/
private noncomputable def ddhOTGuessTuple (F : PrimeOrderGroupFamily) {m : ℕ}
    {In Coins₀ Out : Fin m → Type} (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i) (a : F.DDHInput) (c₀ : (i : Fin m) → Coins₀ i)
    (w : KernelWords I Out) : ℕ × F.Desc × List Bool × List Bool :=
  let (c, r, o) := w
  (a.secParam, a.groupParameters,
    encPi encPlainViewWords fun i : I =>
      ⟨encIn i.val (x i.val),
        encProd encBits (encList encBits) (encCoins₀ i.val (c₀ i.val), c i), r i⟩,
    encDPi encOut o)

private theorem ddhOTGuessTuple_polyTime (F : PrimeOrderGroupFamily) {m : ℕ}
    {In Coins₀ Out : Fin m → Type} (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (I : Finset (Fin m)) {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) :
    let encC := encDPi encCoins₀
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun ⟨⟨a, c₀⟩, w⟩ => ddhOTGuessTuple F encIn encCoins₀ encOut I
        (x a.secParam a.groupParameters) a c₀ w)
      (encProd (encProd F.encDDHInput encC) encW)
      (encProd encUnary (encProd F.encDesc (encProd encBits encBits))) := by
  intro encC encW
  have _ := F.encDDHInput_secParam_polyTime (ComputableInPolyTime.id' (encIn := F.encDDHInput))
  have _ := F.encDDHInput_groupParameters_polyTime
    (ComputableInPolyTime.id' (encIn := F.encDDHInput))
  have hx' : ComputableInPolyTime (fun a : F.DDHInput => x a.secParam a.groupParameters)
      F.encDDHInput (encDPi encIn) := by realize_ppt
  have hA : ComputableInPolyTime (fun ⟨⟨a, _⟩, _⟩ => a)
      (encProd (encProd F.encDDHInput encC) encW) F.encDDHInput := by realize_ppt
  have _ := F.encDDHInput_secParam_polyTime hA
  have _ := F.encDDHInput_groupParameters_polyTime hA
  have _ := @encPlainViewWords_mk_polyTime
  have _ : ComputableInPolyTime
      (fun ⟨⟨a, c₀⟩, c, r, _⟩ => encPi encPlainViewWords fun i : I =>
        ⟨encIn i.val (x a.secParam a.groupParameters i.val),
          encProd encBits (encList encBits) (encCoins₀ i.val (c₀ i.val), c i), r i⟩)
      (encProd (encProd F.encDDHInput encC) encW) encBits :=
    (ComputableInPolyTime.pi fun i : I => by
      have _ := (ComputableInPolyTime.dpi_apply encIn i.val).comp (hx'.comp hA)
      have _ := (ComputableInPolyTime.dpi_apply encCoins₀ i.val).comp
        (by realize_ppt : ComputableInPolyTime (fun ⟨⟨_, c₀⟩, _⟩ => c₀)
          (encProd (encProd F.encDDHInput encC) encW) encC)
      have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp
        (by realize_ppt : ComputableInPolyTime (fun ⟨_, c, _, _⟩ => c)
          (encProd (encProd F.encDDHInput encC) encW) (encPi (encList encBits)))
      have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp
        (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r)
          (encProd (encProd F.encDDHInput encC) encW) (encPi (encList encBits)))
      realize_ppt).encoding_comp
  realize_ppt [ddhOTGuessTuple]

private theorem isPPTOn_sampleCoinsWithDDHInput {F : PrimeOrderGroupFamily} {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool) (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) :
    IsPPTOn F.encDDHInput (encDPi encCoins₀) (fun _ => OracleComp.pi Q.sampleCoins) ∧
      ComputableInPolyTime
        (fun p : F.DDHInput × ((i : Fin m) → Coins₀ i) =>
          fun i => (x p.1.secParam p.1.groupParameters i, p.2 i))
        (encProd F.encDDHInput (encDPi encCoins₀))
        (encDPi fun i => encProd (encIn i) (encCoins₀ i)) := by
  let encC := encDPi encCoins₀
  refine ⟨(IsPPTOn.dpi hcoins).preprocess (.const ()), ?_⟩
  have _ := F.encDDHInput_secParam_polyTime (ComputableInPolyTime.id' (encIn := F.encDDHInput))
  have _ := F.encDDHInput_groupParameters_polyTime
    (ComputableInPolyTime.id' (encIn := F.encDDHInput))
  have hx' : ComputableInPolyTime (fun a : F.DDHInput => x a.secParam a.groupParameters)
      F.encDDHInput (encDPi encIn) := by realize_ppt
  exact ComputableInPolyTime.dpi fun i => by
    have _ : ComputableInPolyTime
        (fun p : F.DDHInput × ((j : Fin m) → Coins₀ j) => x p.1.secParam p.1.groupParameters i)
        (encProd F.encDDHInput encC) (encIn i) :=
      (ComputableInPolyTime.dpi_apply encIn i).comp (hx'.comp (.fst F.encDDHInput encC))
    have _ : ComputableInPolyTime
        (fun p : F.DDHInput × ((j : Fin m) → Coins₀ j) => p.2 i)
        (encProd F.encDDHInput encC) (encCoins₀ i) :=
      (ComputableInPolyTime.dpi_apply encCoins₀ i).comp (.snd F.encDDHInput encC)
    realize_ppt

/-- **Uniform strict-PPT certificate for `ddhOTProbRoundEnvProg`:** for any fixed-schedule
`otSpec Bool`-hybrid protocol `Q` composed with `bitOTOfGroupOT (F.generator d)` whose coin
samplers (`hcoins`) and steps (`hsteps`) are polynomial time, any polynomial-time input family `x`,
and any uniform strict-PPT distinguisher `D` on `encDDHOTComposedGuessInput`, the DDH distinguisher
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F ... I x D j)` is uniform strict PPT
(`DDHDistinguisher.IsPPT`). -/
theorem isPPT_ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m))
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (fun _ => encOut)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs))
    (j : ℕ) :
    (F.roundEnvToDDHDistinguisher
      (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
        I x D j)).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ :=
    hD.exists_bool_factor (encDDHOTComposedGuessInput_apply (F := F) _ _ _ _ I)
  let encC := encDPi encCoins₀
  obtain ⟨hpi, hst⟩ := isPPTOn_sampleCoinsWithDDHInput Q encIn encCoins₀ hcoins hx
  have hddh := isPPTOn_roundEnvProg_ddh F I _ encOut encMsg Q.steps hsteps j
    (ComputableInPolyTime.fst F.encDDHInput encC) hst
    (hW.preprocess (ddhOTGuessTuple_polyTime F encIn encCoins₀ encOut I hx))
  refine (hpi.bind_pair hddh).congr fun a => ?_
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, ddhOTProbRoundEnvProg,
    composeRoundEnvProg, Protocol.compose, bitOTRoundEnvDDHProg, ddhRoundPost, pmf_norm]
  rw [ProbComp.eval_pi_congr (q := fun i => (fun c₁ => (c₁, Schedule.unitSubCoins sc₀ i)) <$>
      Q.sampleCoins i) (fun i => by
        have := Schedule.subsingleton_unitSubCoins sc₀ i
        simp only [ProbComp.eval_bind, Probability.PMF.eq_of_subsingleton _
          (PMF.pure (Schedule.unitSubCoins sc₀ i)), pmf_norm]
        rfl),
    ProbComp.eval_pi_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  simp only [Function.comp_apply, roundEnvProg_mapState]
  have hD_eq : (fun res => W (ddhOTGuessTuple F encIn encCoins₀ encOut I
        (x a.secParam a.groupParameters) a c₀
        (kernelResWords F a.groupParameters I sc₀ encMsg res))) =
      fun res => D a.secParam a.groupParameters
        (fun i : I => ⟨x a.secParam a.groupParameters i.val,
          ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩, res.2) :=
    funext fun res => (hWeq ⟨a.secParam, a.groupParameters,
      fun i : I => ⟨x a.secParam a.groupParameters i.val,
        ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩, res.2⟩).symm
  rw [hD_eq]
  exact congrArg (PMF.bind _) (funext fun e => by cases e <;> rfl)

private theorem isPPTOn_nat_lt_dispatch {α : Type} {enc : α ↪ List Bool}
    (f : ℕ → α → ProbComp Bool) (R : ℕ) (hf : ∀ j < R, IsPPTOn enc encBool (f j)) :
    IsPPTOn (encProd enc encUnary) encBool
      (fun p : α × ℕ => if p.2 < R then f p.2 p.1 else pure false) := by
  induction R with
  | zero =>
    refine IsPPTOn.congr (program := fun _ => pure false) (by realize_ppt) fun p => ?_
    simp only [Nat.not_lt_zero, ↓reduceIte]
  | succ k ih =>
    have hprev := ih fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have hcur := hf k (Nat.lt_succ_self k)
    refine IsPPTOn.congr (program := fun p : α × ℕ =>
      if p.2 = k then f k p.1 else if p.2 < k then f p.2 p.1 else pure false)
      (by realize_ppt) fun p => ?_
    by_cases h : p.2 = k
    · simp [h]
    · simp [Nat.le_iff_lt_or_eq, h]

/-- Uniform strict-PPT certificate for the single-distinguisher dyadic-index hybrid reduction
`ddhOTProbHybridDistinguisher F R (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))`
for any fixed-schedule `otSpec Bool`-hybrid protocol `Q` with PPT coin samplers and polynomial-time
steps. -/
theorem isPPT_ddhOTProbHybridDistinguisher (F : PrimeOrderGroupFamily) (R : ℕ) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m))
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (fun _ => encOut)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    (ddhOTProbHybridDistinguisher F R
      (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d)) I x D).IsPPT := by
  have hsamp : IsPPTOn F.encDDHInput encUnary
      (fun _ : F.DDHInput => ProbComp.sampleDyadicIndex R) :=
    isPPTOn_sampleDyadicIndex (ComputableInPolyTime.const R)
  have hdisp := isPPTOn_nat_lt_dispatch (enc := F.encDDHInput)
    (fun j a => F.roundEnvToDDHDistinguisher
      (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
        I x D j) a.secParam a.groupParameters a.leftPublic a.rightPublic a.candidateShared)
    R fun j _ => isPPT_ddhOTProbRoundEnvProg F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx
      hD j
  exact hsamp.bind_pair hdisp

private noncomputable def ddhOTProbRoundTypedOpt (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (j : ℕ) (a : F.DDHInput) :
    ProbComp (Option (DDHOTComposedGuessInput (F := F)
      (sc₁ := fun d => Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)
      (In := fun _ => In)
      (Coins₁ := fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
      (Out := fun _ => Out) I)) := do
  let c₀ ← OracleComp.pi Q.sampleCoins
  let res? ← bitOTRoundEnvDDHTypedOpt F a I Q.steps j fun i =>
    (x a.secParam a.groupParameters i, c₀ i)
  return res?.map fun res =>
    { secParam := a.secParam
      desc := a.groupParameters
      views := fun i =>
        ⟨x a.secParam a.groupParameters i.val,
          ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩
      outputs := res.2 }

private theorem isSome_of_mem_support_ddhOTProbRoundTypedOpt (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput)
    {y? : Option _}
    (hy : y? ∈ (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a)).support) :
    y?.isSome = true := by
  have hj' : nthOracleSubCoalition I sc₀ j = some {1} := (Finset.mem_filter.mp hj).2
  simp only [ddhOTProbRoundTypedOpt] at hy
  supp_cases hy with ⟨c₀, _, res?, hres, rfl⟩
  simpa [Option.isSome_map] using
    isSome_of_mem_support_bitOTRoundEnvDDHTypedOpt Q.steps j _ hj' hres

private noncomputable def defaultDDHOTComposedGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    DDHOTComposedGuessInput (F := F)
      (sc₁ := fun d => Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)
      (In := fun _ => In)
      (Coins₁ := fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
      (Out := fun _ => Out) I :=
  Classical.choose
    (show ∃ y, some y ∈ (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a)).support by
    obtain ⟨y?, hy⟩ := PMF.support_nonempty (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a))
    cases y? with
    | none =>
      have h := isSome_of_mem_support_ddhOTProbRoundTypedOpt F Q I x j hj a hy
      exact absurd h Bool.false_ne_true
    | some y => exact ⟨y, hy⟩)

/-- Optionless typed DDH-OT round-`j` challenge sampler for a fixed-schedule `otSpec Bool`
protocol `Q` composed with `bitOTOfGroupOT`, producing a `DDHOTComposedGuessInput` directly for
any corrupted-receiver round `j ∈ receiverOracleRounds I sc₀` without branching on `D`. -/
noncomputable def ddhOTProbRoundGuessSampler (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    ProbComp (DDHOTComposedGuessInput (F := F)
      (sc₁ := fun d => Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)
      (In := fun _ => In)
      (Coins₁ := fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
      (Out := fun _ => Out) I) :=
  (fun o => o.getD (defaultDDHOTComposedGuessInput F Q I x j hj a)) <$>
    ddhOTProbRoundTypedOpt F Q I x j a

/-- Uniform strict-PPT certificate for `ddhOTProbRoundGuessSampler` into
`encDDHOTComposedGuessInput`. -/
theorem isPPTOn_ddhOTProbRoundGuessSampler (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m))
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) :
    IsPPTOn F.encDDHInput
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (fun _ => encOut)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I)
      (ddhOTProbRoundGuessSampler F Q I x j hj) := by
  let encC := encDPi encCoins₀
  let encW := encKernelWords I encOut
  let encFields := encDDHOTComposedGuessInputFields (F := F) (fun _ => encIn)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ => encOut)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I
  obtain ⟨hpi, hst⟩ := isPPTOn_sampleCoinsWithDDHInput Q encIn encCoins₀ hcoins hx
  have hwordopt := isPPTOn_bitOTRoundEnvDDHWordOpt F I _ encOut encMsg Q.steps hsteps j
    (ComputableInPolyTime.fst F.encDDHInput encC) hst
  have htuple := (ddhOTGuessTuple_polyTime F encIn encCoins₀ encOut I hx).comp
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((F.DDHInput × ((i : Fin m) → Coins₀ i)) × Option (KernelWords I Out)) ×
          KernelWords I Out => (p.1.1, p.2))
      (encProd (encProd (encProd F.encDDHInput encC) (encSilentOption encW)) encW)
      (encProd (encProd F.encDDHInput encC) encW))
  have hmap : ComputableInPolyTime
      (fun p : (F.DDHInput × ((i : Fin m) → Coins₀ i)) × Option (KernelWords I Out) =>
        (p.2.map (ddhOTGuessTuple F encIn encCoins₀ encOut I
          (x p.1.1.secParam p.1.1.groupParameters) p.1.1 p.1.2)).getD
          (0, p.1.1.groupParameters, [], []))
      (encProd (encProd F.encDDHInput encC) (encSilentOption encW)) encFields := by
    have hoptmap := ComputableInPolyTime.optionMapWithInput
      (f := fun (p : (F.DDHInput × ((i : Fin m) → Coins₀ i)) × Option (KernelWords I Out)) w =>
        ddhOTGuessTuple F encIn encCoins₀ encOut I
          (x p.1.1.secParam p.1.1.groupParameters) p.1.1 p.1.2 w)
      (ComputableInPolyTime.snd (encProd F.encDDHInput encC) (encSilentOption encW))
      (htuple.of_enc_eq fun _ => rfl)
    have hfall : ComputableInPolyTime
        (fun p : (F.DDHInput × ((i : Fin m) → Coins₀ i)) × Option (KernelWords I Out) =>
          (0, p.1.1.groupParameters, [], []))
        (encProd (encProd F.encDDHInput encC) (encSilentOption encW)) encFields := by
      have _ := F.encDDHInput_groupParameters_polyTime
        (by realize_ppt : ComputableInPolyTime
          (fun p : (F.DDHInput × ((i : Fin m) → Coins₀ i)) × Option (KernelWords I Out) => p.1.1)
          (encProd (encProd F.encDDHInput encC) (encSilentOption encW)) F.encDDHInput)
      realize_ppt
    exact ComputableInPolyTime.optionGetDWithInput hoptmap hfall
  have hsamp : IsPPTOn F.encDDHInput encFields (fun a =>
      (OracleComp.pi Q.sampleCoins) >>= fun c₀ =>
        (Option.map (kernelResWords F a.groupParameters I sc₀ encMsg) <$>
          bitOTRoundEnvDDHTypedOpt F a I Q.steps j fun i =>
            (x a.secParam a.groupParameters i, c₀ i)) >>= fun w? =>
        pure ((w?.map (ddhOTGuessTuple F encIn encCoins₀ encOut I
          (x a.secParam a.groupParameters) a c₀)).getD (0, a.groupParameters, [], []))) :=
    hpi.bind_pair (hwordopt.bind_pair hmap.isPPTOn)
  refine hsamp.congr_enc id (fun _ => rfl) fun a => ?_
  have hj' : nthOracleSubCoalition I sc₀ j = some {1} := (Finset.mem_filter.mp hj).2
  simp only [id_eq, ddhOTProbRoundGuessSampler, ddhOTProbRoundTypedOpt, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun res? hres => ?_
  have hsome := isSome_of_mem_support_bitOTRoundEnvDDHTypedOpt Q.steps j _ hj' hres
  cases res? with
  | none => exact absurd hsome Bool.false_ne_true
  | some res =>
    simp only [Option.map_some, Option.getD_some]
    rw [encDDHOTComposedGuessInput_apply]
    rfl

/-- Equivalence between `F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg ...)` and running any
`D` directly on `ddhOTProbRoundGuessSampler`, for every `j ∈ receiverOracleRounds I sc₀` and
every `D` (without requiring `D` to be PPT). -/
theorem eval_roundEnvToDDHDistinguisher_eq_bind_ddhOTProbRoundGuessSampler
    (F : PrimeOrderGroupFamily) {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {In Coins₀ Out : Fin m → Type} (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)
        a.secParam a.groupParameters a.leftPublic a.rightPublic a.candidateShared) =
      (ProbComp.eval (ddhOTProbRoundGuessSampler F Q I x j hj a)).bind fun y =>
        ProbComp.eval (D y.secParam y.desc (y.views, y.outputs)) := by
  have hj' : nthOracleSubCoalition I sc₀ j = some {1} := (Finset.mem_filter.mp hj).2
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, ddhOTProbRoundEnvProg,
    composeRoundEnvProg, Protocol.compose, ddhOTProbRoundGuessSampler, pmf_norm]
  rw [ProbComp.eval_pi_congr (q := fun i => (fun c₁ => (c₁, Schedule.unitSubCoins sc₀ i)) <$>
      Q.sampleCoins i) (fun i => by
        have := Schedule.subsingleton_unitSubCoins sc₀ i
        simp only [ProbComp.eval_bind, Probability.PMF.eq_of_subsingleton _
          (PMF.pure (Schedule.unitSubCoins sc₀ i)), pmf_norm]
        rfl),
    ProbComp.eval_pi_map, ddhOTProbRoundTypedOpt]
  simp only [pmf_norm, roundEnvProg_mapState]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  have hev := eval_roundEnvProg_ddh_eq_typedOpt F a I Q.steps j
    (fun i => (x a.secParam a.groupParameters i, c₀ i))
    (fun res => D a.secParam a.groupParameters
      (fun i : I => ⟨x a.secParam a.groupParameters i.val,
        ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩, res.2))
  refine (congrArg (PMF.bind _) (funext (g := fun e => ProbComp.eval (ddhRoundPost F a e))
    fun e => ?_)).trans ?_
  · cases e with
    | inl b => rfl
    | inr c => dsimp only [ddhRoundPost]
  rw [← ProbComp.eval_bind, hev]
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun res? hres => ?_
  have hsome := isSome_of_mem_support_bitOTRoundEnvDDHTypedOpt Q.steps j _ hj' hres
  cases res? with
  | none => exact absurd hsome Bool.false_ne_true
  | some res => simp only [Option.elim, Option.map_some, Option.getD_some]

/-- Asymptotic `DDH` security corollary for composing any fixed-schedule perfectly private
`otSpec Bool`-hybrid protocol `Q` (with PPT coin samplers and polynomial-time steps) with
`bitOTOfGroupOT (F.generator d)` and `F.ddhOTProbProtocol`. Step toward #1212 and #5293. -/
theorem DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In
      (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) Out I)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    (hP : ∀ nSec d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint (otWorld (F.Carrier d)) I
        (x nSec d))
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (fun _ => encOut)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
          fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ => noOracleWorld) (fun _ => f) I
        (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
          (fun _ => F.ddhOTProbSimAll nSec d))
        (x nSec) (D nSec) := by
  let term (j nSec : ℕ) : ℝ≥0 :=
    Game.advantage
      (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)) nSec)
      (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)) nSec)
  have hterm : ∀ j : ℕ, Negligible (term j) := fun j =>
    hDDH _ (isPPT_ddhOTProbRoundEnvProg F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx hD j)
  have hsum : Negligible fun nSec => ∑ j ∈ receiverOracleRounds I sc₀, term j nSec := by
    generalize receiverOracleRounds I sc₀ = S
    induction S using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using (by negligible : Negligible fun _ : ℕ => (0 : ℝ≥0))
    | cons a s _ ih =>
      exact ((hterm a).add ih).congr fun nSec => by simp only [Pi.add_apply, Finset.sum_cons]
  have hle : ∀ nSec,
      setupSemiHonestAdvantage (setup nSec)
          (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
            fun _ => F.ddhOTProbProtocol nSec d)
          (fun _ => noOracleWorld) (fun _ => f) I
          (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
            (fun _ => F.ddhOTProbSimAll nSec d))
          (x nSec) (D nSec) ≤
        (∑ j ∈ receiverOracleRounds I sc₀, term j nSec) +
          (((senderOracleRounds I sc₀).card * 2 +
              (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) /
            2 ^ nSec := fun nSec => by
    refine (advantage_bind_compose_ddhOTProb_le F setup nSec
      (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d)) f I S₁ x (hP nSec) D).trans_eq ?_
    push_cast
    ring
  negligible using hle

/-! #### Instantiation for Fixed-Circuit Plain-Model Fair-Coin DDH-GMW -/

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
                  | ⟨.const _, _⟩ => ()
                  | ⟨.not, _⟩ => ()
                  | ⟨.and, _⟩ => ()
                  | ⟨.or, _⟩ => ())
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

private theorem finiteMessages_append {m : ℕ} {spec : MultiOracleSpec} {sc₁ sc₂ : Schedule m spec}
    (h₁ : sc₁.FiniteMessages) (h₂ : sc₂.FiniteMessages) : (sc₁ ++ sc₂).FiniteMessages := by
  induction sc₁ with
  | nil => exact h₂
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h₁.1, ih h₁.2⟩
    | oracle _ _ => exact ih h₁

private theorem finiteMessages_embed {k m : ℕ} {spec : MultiOracleSpec} (parties : Fin k ↪ Fin m)
    {sc : Schedule k spec} (h : sc.FiniteMessages) :
    Schedule.FiniteMessages (sc.map (Round.embed parties)) := by
  induction sc with
  | nil => trivial
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h.1, ih h.2⟩
    | oracle _ _ => exact ih h

private theorem finiteMessages_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : sc₁.FiniteMessages) (h₂ : ∀ op, (sc₂ op).FiniteMessages) :
    (Schedule.compose sc₂ sc₁).FiniteMessages := by
  induction sc₁ with
  | nil => trivial
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h₁.1, ih h₁.2⟩
    | oracle op parties =>
      exact finiteMessages_append (finiteMessages_embed parties (h₂ op)) (ih h₁)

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
    intro ic g prog
    induction prog with
    | empty => trivial
    | gate p line ih =>
      refine finiteMessages_append ih ?_
      rcases line with ⟨op, _⟩
      cases op <;> trivial
  have hout : ∀ L : List (Fin m × Fin k), (GMWCircuit.outCoordsSchedule m L).FiniteMessages := by
    intro L
    induction L with
    | nil => trivial
    | cons coord L ih =>
      exact finiteMessages_append (finiteMessages_mapMsg id (fun _ => coord.1) (List.finRange m)) ih
  have hpairs : ∀ L : List (OrderedPair m), (pairsSchedule L).FiniteMessages := by
    intro L; induction L with | nil => trivial | cons _ _ ih => exact ih
  exact finiteMessages_compose
    (finiteMessages_compose
      (finiteMessages_compose
        (finiteMessages_append
          (finiteMessages_mapMsg (Msg := BitString n) Prod.fst Prod.snd (allPairs m))
          (finiteMessages_append (hprog C.program) (hout (GMWCircuit.outCoords m k))))
        (fun _ => hpairs (orderedPairs m)))
      (fun _ => trivial))
    (fun _ => finiteMessages_seqBatchOTSchedule 3 Bool)

private noncomputable abbrev gmwOT14CoinsEnc (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    GMWOT14Coins m n k C i ↪ List Bool :=
  Schedule.encComposedCoins
    (Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
    (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)

private theorem isPPTOn_gmwOT14SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT14CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT14Protocol m n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose
    ((gmwCircuitProtocol m n k C).compose (fun _ => multiPartyMulProtocol m))
    (fun _ => twoPartyMulProtocol)
    (fun _ => Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
    (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)
    (fun j => ?_) (fun _ s => ?_) i
  · refine isPPTOn_sampleCoins_compose (gmwCircuitProtocol m n k C)
      (fun _ => multiPartyMulProtocol m) (fun _ => encPi (encPi encBool)) (fun _ _ => encUnit)
      (fun l => ?_) (fun _ _ => (ComputableInPolyTime.const ()).isPPTOn) j
    exact isPPTOn_uniform_of_equiv_fin_bool
      ((Equiv.curry (Fin n) (Fin (m - 1)) Bool).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))) _
  · fin_cases s
    · exact isPPTOn_uniform_bool encUnit
    · exact (ComputableInPolyTime.const ()).isPPTOn

/-- Coin sampler PPT witness for `gmwOT12Protocol m n k C`. -/
theorem isPPTOn_gmwOT12SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT12Protocol m n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose (gmwOT14Protocol m n k C)
    (fun _ => bcrOT1NProtocol 2 Bool) (gmwOT14CoinsEnc m n k C)
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)
    (isPPTOn_gmwOT14SampleCoins m n k C) (fun _ s => ?_) i
  fin_cases s
  · exact isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const 2).uniformBitString
  · exact (ComputableInPolyTime.const ()).isPPTOn

/-- Coin sampler PPT witness for `gmwOT12RandomizedProtocol m coins n k C`. -/
theorem isPPTOn_gmwOT12RandomizedSampleCoins (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12RandomizedCoinsEnc m coins n k C i)
      (fun _ : Unit => (gmwOT12RandomizedProtocol m coins n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose (gmwOT14RandomizedProtocol m coins n k C)
    (fun _ => bcrOT1NProtocol 2 Bool)
    (fun j => encProd (encBitString coins)
      (gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)
    (fun j => ?_) (fun _ s => ?_) i
  · exact isPPTOn_sampleCoins_randomizedWrapper coins
      ((gmwOT14Protocol m (n + coins) k (C.comp (xorPreludeCircuit m n coins))).mapInput
        (fun _ (xr : BitString n × BitString coins) => Fin.append xr.1 xr.2))
      (gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
      (isPPTOn_gmwOT14SampleCoins m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) j
  · fin_cases s
    · exact isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const 2).uniformBitString
    · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem finite_gmwOT12CoinsWith (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (Extra : Fin m → Type) [∀ i, Finite (Extra i)]
    (i : Fin m) :
    Finite (GMWOT12CoinsWith m n k C (fun j => Extra j × GMWOT14Coins m n k C j) i) := by
  have : ∀ (op : (sharedMulSpec 2).Op) (s : Fin ((sharedMulSpec 2).arity op)),
      Finite (Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s) := fun _ s => by
    fin_cases s
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Unit)
  have : ∀ (op : ot14Spec.Op) (s : Fin (ot14Spec.arity op)), Finite (BCRCoins 2 Bool s) :=
    fun _ s => by
      fin_cases s
      · exact inferInstanceAs (Finite (Fin 2 → Bool))
      · exact inferInstanceAs (Finite Unit)
  have := finite_subCoins (Coins₂ := fun _ _ => Unit) (gmwCircuitSchedule m n k C) i
  have := finite_subCoins
    (Coins₂ := fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
    (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)) i
  have := finite_subCoins (Coins₂ := fun _ => BCRCoins 2 Bool)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))) i
  infer_instance

/-- Polynomial-time step witness for `gmwOT12Protocol m n k C`. -/
theorem otBoolStepsPolyTime_gmwOT12 (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    OTBoolStepsPolyTime (fun i => encProd (encBitString n) (gmwOT12CoinsEnc m n k C i))
      (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C)
      (gmwOT12Protocol m n k C).steps :=
  otBoolStepsPolyTime_of_finite _ _ _ _
    (fun i => by
      have := finite_gmwOT12CoinsWith m n k C (fun _ => Unit) i
      refine Finite.of_injective (fun ⟨a, b, c⟩ => (a, (((), b), c))) ?_
      rintro ⟨a₁, a₂₁, a₂₂⟩ ⟨b₁, b₂₁, b₂₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨_, rfl⟩, rfl⟩
      rfl)
    (finiteMessages_gmwOT12Schedule m n k C)

/-- Polynomial-time step witness for `gmwOT12RandomizedProtocol m coins n k C`. -/
theorem otBoolStepsPolyTime_gmwOT12Randomized (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    OTBoolStepsPolyTime
      (fun i => encProd (encBitString n) (gmwOT12RandomizedCoinsEnc m coins n k C i))
      (fun _ => encBitString k)
      (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
      (gmwOT12RandomizedProtocol m coins n k C).steps :=
  otBoolStepsPolyTime_of_finite _ _ _ _
    (fun i => by
      have := finite_gmwOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
        (fun _ => BitString coins) i
      infer_instance)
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
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m n k C (GMWOT14Coins m n k C))
            (gmwOT12Schedule m n k C))
          (gmwGroupOTSchedule (F.Carrier d) m n k C))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m n k C)) i) ×
      ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F)
        (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins (sc₀ := gmwOT12Schedule m n k C) (gmwOT12CoinsEnc m n k C))
        (fun _ _ => encBitString k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (gmwOT12Schedule m n k C) (gmwOT12MessageEncodings m n k C)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  have hddh := hDDH _ (isPPT_ddhOTProbHybridDistinguisher F (gmwOT12Schedule m n k C).oracleRounds
    (gmwOT12Protocol m n k C) (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C)
    (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C)
    (isPPTOn_gmwOT12SampleCoins m n k C) (otBoolStepsPolyTime_gmwOT12 m n k C) I hx hD)
  have hle : ∀ nSec,
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
          (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
          (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
        ((dyadicSize (gmwOT12Schedule m n k C).oracleRounds : ℕ) : ℝ≥0) *
            Game.advantage
              (F.ddhRealGame setup
                (ddhOTProbHybridDistinguisher F (gmwOT12Schedule m n k C).oracleRounds
                  (fun d => (gmwOT12Protocol m n k C).compose fun _ =>
                    bitOTOfGroupOT (F.generator d)) I x D) nSec)
              (F.ddhRandomGame setup
                (ddhOTProbHybridDistinguisher F (gmwOT12Schedule m n k C).oracleRounds
                  (fun d => (gmwOT12Protocol m n k C).compose fun _ =>
                    bitOTOfGroupOT (F.generator d)) I x D) nSec) +
          (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 +
              (receiverOracleRounds I (gmwOT12Schedule m n k C)).card * 14 : ℕ) : ℝ≥0) /
            2 ^ nSec := fun nSec => by
    refine (advantage_bind_compose_ddhOTProb_le_mul_hybrid F setup nSec
      (fun d => (gmwOT12Protocol m n k C).compose fun _ => bitOTOfGroupOT (F.generator d))
      (.ofDeterministic (circuitFunctionality m n k C)) I
      (fun d => gmwGroupOTSim (F.generator d) m n k C I) x
      (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d))
      D).trans_eq ?_
    push_cast
    ring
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
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (GMWOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
              (fun j => BitString coins ×
                GMWOT14Coins m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
            (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
        i) ×
      ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F)
        (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins
          (sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
          (gmwOT12RandomizedCoinsEnc m coins n k C))
        (fun _ _ => encBitString k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
          (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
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

end PPTCertification

end Cslib.Crypto.Protocols.MPC
