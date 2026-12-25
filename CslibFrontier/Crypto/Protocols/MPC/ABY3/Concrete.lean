/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Conversions
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Truncation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete-Security Bounds, Perturbation Stability, and Sharpness for ABY3

This module lifts the information-theoretic 3-party replicated secret-sharing (`RSS3`) protocols,
domain conversions, and probabilistic truncation guarantees of
`CslibFrontier/Crypto/Protocols/MPC/ABY3/` to concrete resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over arbitrary `{Resource, Within}`,
alongside `CloseTo` imperfect-randomness stability and explicit advantage refutations.

## Scope

* **Standalone concrete formalization:** all concrete simulation/input-privacy lifts, truncation
  bounds, `CloseTo` stability results, and refutations here are standalone library formalizations
  motivated by [MohasselRindal2018] rather than numbered cited theorem statements.
* **Static `t = 1` passive model without PPT simulator certificates (`#5293`):**
  all positive `jointIdealGame` vs. `jointRealGame` simulation bounds hold in `noOracleWorld` for
  static coalitions `I.card ≤ 1` using the unrestricted `noncomputable` `ProbComp` single-party
  simulators from `Reshare.lean` and `Conversions.lean`.
* **Local truncation bounds and distributional views (non-`Protocol`):**
  `trunc1WrapGame` / `trunc2WrapGame` and `trunc1ErrorGame` / `trunc2ErrorGame` isolate the
  probabilistic wrap-around and 1-bit precision error over `ZMod (2 ^ k)` (before end-to-end
  circuit composition). `a2bCarryViewRealGame` lifts the distributional statement
  `a2b_carryView_eq_uniform` (not a full `Protocol` simulation) and **omits party `i`'s incoming
  output-refresh coin `d (i + 1)`** needed to form its output share. `trunc2ViewRealGame` models
  only `(partyHold rShare i, reconstruct x + reconstruct rShare)` (omitting `rTrunc` shares and full
  `Protocol` execution); `Trunc1` (local) and `Y2B` (2-party XOR extraction) have no privacy games
  here.
* **`2`-of-`3` secret-level `RSS3Share` sharpness:** exact fresh-sharing recovery for replicated
  secrets (`advantage_rss3Share_reconstructTwo_eq_one`) resides in
  `CslibFrontier/Crypto/Protocols/MPC/Replicated3PC/Concrete.lean`; below we establish the
  `2`-of-`3` breaks specific to `Trunc2` opening (`I = {i, j}`) and `B2Y` inactive-label transcript
  recovery (`I = {1, 2}` vs `I = ∅, {2}`), alongside single-party zero-randomness / fixed-mask
  breaks (`Trunc2`, `B2A`, `B2Y` zero-pad leakage to `P₁`, and `B2Y` fixed `perm = 0` leakage to
  `P₂`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY3.b2yPartyViewGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2ySetupRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryViewRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryViewIdealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewIdealGame`: concrete single-party view, shared-garbler
  setup, and view-uniformity games for `B2Y`, `A2B` carry gates, and `Trunc2` masked openings.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc1WrapGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1ErrorGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ErrorGame`: concrete wrap-around and 1-bit precision
  failure games against arbitrary bounded integer-sampling adversaries.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewNoisyRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapNoisyGame`: imperfect-randomness `Trunc2` variants
  bounded by `CloseTo` statistical distance.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc2TwoPartyRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2TwoPartyDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yTwoPartyDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yZeroPadDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yEvaluatorColorDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ZeroMaskDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aZeroCoinsDist`: explicit distinguishers witnessing `2`-of-`3`
  coalition recovery (`Trunc2` and `B2Y` inactive labels) and zero-mask / zero-coin / fixed-mask
  single-party leakage (`Trunc2`, `B2A`, and `B2Y`).

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY3.reshareProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.mulProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_fixedLabel_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yPartyView_garbler_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2ySetup_evaluator_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_inputIndistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` simulation, real-vs-real input-privacy, and view-uniformity
  lifts.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Wrap_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Error_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Wrap_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Error_succWithin`: unconditional concrete `(B n / 2 ^ k n)`
  truncation wrap-around and 1-bit precision failure bounds (yielding `(2 : ℝ≥0)⁻¹ ^ s < 1` for
  `B n ≤ 2 ^ b n`, `k n = b n + s`, and `0 < s`).
* `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_perturbedCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_perturbedCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_noisy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Wrap_noisy_succWithin`: `CloseTo` stability under
  perturbed per-party coin samplers and imperfect `Trunc2` masks.
* `Cslib.Crypto.Protocols.MPC.ABY3.advantage_trunc2TwoParty_eq_one`,
  `Cslib.Crypto.Protocols.MPC.ABY3.advantage_b2yTwoParty_eq_one`,
  `Cslib.Crypto.Protocols.MPC.ABY3.advantage_b2yZeroPad_garblerOne_eq_one`,
  `Cslib.Crypto.Protocols.MPC.ABY3.advantage_b2yFixedZeroPerm_evaluator_eq_one`,
  `Cslib.Crypto.Protocols.MPC.ABY3.advantage_trunc2ZeroMask_eq_one`,
  `Cslib.Crypto.Protocols.MPC.ABY3.advantage_b2aZeroCoins_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc1Wrap_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc2Wrap_succWithin_of_lt`: exact advantage-`1` /
  `(1 - 2 ^ (-(k + 1)))` threshold, zero-randomness, and fixed-mask separations, and sharp
  `|x| / 2 ^ k n₀` (`= 1` at `|x| = 2 ^ k n₀`) wrap-probability refutations.

## References

* [P. Mohassel and P. Rindal, *ABY3: A Mixed Protocol Framework for Machine
  Learning*][MohasselRindal2018].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY3

open Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete `0`-error 1-privacy, input privacy, and view uniformity -/

/-- **Concrete `0`-error 1-privacy of `reshareProtocol`:** for every static coalition `I` with
`I.card ≤ 1` and every finite additive commutative group `R`, `jointIdealGame` against
`rss3ViewFunctionality` and `jointRealGame` in `noOracleWorld` are `0`-indistinguishable
(`#5293`). -/
theorem reshareProtocol_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (loc : (i : Fin 3) → In i → R)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x : (i : Fin 3) → In i)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R) In (fun _ => R)
      (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun y => loc 0 (y 0) + loc 1 (y 1) + loc 2 (y 2))
        I (singlePartySim (fun _ => R) (reshareSimView loc) I) x)
      (jointRealGame (reshareProtocol loc) noOracleWorld I x) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (reshareProtocol_one_private loc I hI x) Within

/-- **Concrete `0`-error 1-privacy of `mulProtocol`:** for every static coalition `I` with
`I.card ≤ 1` and finite ring `R` (including `ZMod (2 ^ k)`), `jointIdealGame` and `jointRealGame`
are `0`-indistinguishable (`#5293`). -/
theorem mulProtocol_indistinguishableWithin (R : Type) [Ring R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x : Fin 3 → (R × R) × (R × R))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (R × R) × (R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        rss3MulLocalOfHold (inp 0).fst (inp 0).snd 0 +
        rss3MulLocalOfHold (inp 1).fst (inp 1).snd 0 +
        rss3MulLocalOfHold (inp 2).fst (inp 2).snd 0)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => rss3MulLocalOfHold p.fst p.snd 0) I) x)
      (jointRealGame (mulProtocol R) noOracleWorld I x) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (mulProtocol_one_private R I hI x) Within

/-- **Concrete `0`-error 1-privacy of `dotProdProtocol`:** independent of vector length `m`,
`jointIdealGame` and `jointRealGame` are `0`-indistinguishable for every `I.card ≤ 1` (`#5293`). -/
theorem dotProdProtocol_indistinguishableWithin (m : ℕ) (R : Type) [Ring R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (x : Fin 3 → (Fin m → R × R) × (Fin m → R × R))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => dotProdLocal p.fst p.snd) I) x)
      (jointRealGame (dotProdProtocol m R) noOracleWorld I x) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (dotProdProtocol_one_private m R I hI x) Within

/-- **Concrete `0`-error real-vs-real input privacy of `dotProdProtocol`:** for any coalition
`I : Finset (Fin 3)`, consistent vector sharings `(x₀, y₀)` and `(x₁, y₁)` whose coalition
shares and dot-product sums agree have `0`-indistinguishable real executions (`#5293`). (Non-trivial
when `I.card ≤ 1`; for `1 < I.card`, `hres` already fixes `(x₀, y₀) = (x₁, y₁)` via
`Replicated3PC.eq_of_partyHold_eq_of_ne`.) -/
theorem dotProdProtocol_inputIndistinguishableWithin {m : ℕ} {R : Type} [CommRing R] [Fintype R]
    (I : Finset (Fin 3)) (x₀ y₀ x₁ y₁ : Fin m → RSS3Share R)
    (hres : I.restrict (fun i => (fun j => partyHold (x₀ j) i, fun j => partyHold (y₀ j) i)) =
      I.restrict (fun i => (fun j => partyHold (x₁ j) i, fun j => partyHold (y₁ j) i)))
    (hdot : ∑ j : Fin m, reconstruct (x₀ j) * reconstruct (y₀ j) =
      ∑ j : Fin m, reconstruct (x₁ j) * reconstruct (y₁ j))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointRealGame (dotProdProtocol m R) noOracleWorld I
        (fun i => (fun j => partyHold (x₀ j) i, fun j => partyHold (y₀ j) i)))
      (jointRealGame (dotProdProtocol m R) noOracleWorld I
        (fun i => (fun j => partyHold (x₁ j) i, fun j => partyHold (y₁ j) i)))
      Within (fun _ _ => 0) := by
  by_cases hI : I.card ≤ 1
  · have hsum : ∀ x y : Fin m → RSS3Share R,
        dotProdLocal (fun j => partyHold (x j) 0) (fun j => partyHold (y j) 0) +
        dotProdLocal (fun j => partyHold (x j) 1) (fun j => partyHold (y j) 1) +
        dotProdLocal (fun j => partyHold (x j) 2) (fun j => partyHold (y j) 2) =
        ∑ j : Fin m, reconstruct (x j) * reconstruct (y j) := fun x y => by
      simpa only [reconstruct, dotProdShare, Pi.zero_apply, add_zero] using
        reconstruct_dotProdShare x y 0 reconstruct_zero
    refine jointReal_eq_of_ideal_eq
      (dotProdProtocol_one_private m R I hI _) (dotProdProtocol_one_private m R I hI _) hres ?_
    simp only [rss3ViewFunctionality, hsum, hdot]
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hI)
    have hi_eq := congrFun hres ⟨i, hi⟩
    have hj_eq := congrFun hres ⟨j, hj⟩
    simp only [Finset.restrict_def, Prod.mk.injEq] at hi_eq hj_eq
    have hx : x₀ = x₁ := funext fun k =>
      eq_of_partyHold_eq_of_ne hij (congrFun hi_eq.1 k) (congrFun hj_eq.1 k)
    have hy : y₀ = y₁ := funext fun k =>
      eq_of_partyHold_eq_of_ne hij (congrFun hi_eq.2 k) (congrFun hj_eq.2 k)
    subst hx hy
    exact Game.IndistinguishableWithin.refl _ _

/-- **Concrete `0`-error 1-privacy of `b2aProtocol`:** on every consistent `RSS3Share (BitString k)`
sharing `b` and `I.card ≤ 1`, `jointIdealGame` and `jointRealGame` are `0`-indistinguishable
(`#5293`). -/
theorem b2aProtocol_indistinguishableWithin (k : ℕ) (b : RSS3Share (BitString k))
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString k × BitString k =>
          bitsToZMod (2 ^ k) (reconstruct fun j => (x j).fst))
        I (singlePartySim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) I)
        (fun i => partyHold b i))
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun i => partyHold b i))
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (b2aProtocol_one_private k b I hI) Within

/-- **Concrete `0`-error fixed-label OT transfer 1-privacy of `b2yProtocol`:** on every consistent
`RSS3Share (BitString k)`, shared garbler material `(lbl, perm)` held by `P₀` and `P₁`, and
`I.card ≤ 1`, `jointIdealGame` against `Functionality.ofDeterministic (b2yIdealOut k L)` and
`jointRealGame` are `0`-indistinguishable (`#5293`). Hiding `reconstruct b` from evaluator `P₂`
requires uniform `(lbl, perm)` (see `b2ySetup_evaluator_inputIndistinguishableWithin`). -/
theorem b2yProtocol_fixedLabel_indistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L]
    [Fintype L] (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L)
      (B2YOut k L) I → Prop) :
    let inp := b2yPartyIn b lbl perm
    Game.IndistinguishableWithin
      (jointIdealGame (Functionality.ofDeterministic (b2yIdealOut k L))
        I (singlePartySim (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L) I) inp)
      (jointRealGame (b2yProtocol k L) noOracleWorld I inp) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_idealJoint_eq (b2yProtocol_fixedLabel_one_private b lbl perm I hI)
    Within

/-- **Concrete `0`-error real-vs-real input privacy of `b2yProtocol`:** for `I.card ≤ 1`,
garbling instances `(b₀, lbl₀, perm₀)` and `(b₁, lbl₁, perm₁)` agreeing on `I`'s inputs (`hres`)
and on the active wire labels and color bits `(lbl j (reconstruct b j), perm j + reconstruct b j)`
have `0`-indistinguishable real `B2Y` executions (`#5293`). In particular, for `I = {2}` (evaluator
`P₂` alone) or `I = ∅`, `lbl₀` and `lbl₁` can differ arbitrarily on inactive wires, whereas pooling
`P₁` and `P₂` (`I = {1, 2}`) recovers inactive labels from the OT transcripts with advantage `1`
(see `advantage_b2yTwoParty_eq_one`). -/
theorem b2yProtocol_inputIndistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b₀ b₁ : RSS3Share (BitString k)) (lbl₀ lbl₁ : Fin k → Bool → L) (perm₀ perm₁ : BitString k)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (hres : I.restrict (b2yPartyIn b₀ lbl₀ perm₀) = I.restrict (b2yPartyIn b₁ lbl₁ perm₁))
    (hout : ∀ j : Fin k,
      (lbl₀ j (reconstruct b₀ j), perm₀ j + reconstruct b₀ j) =
      (lbl₁ j (reconstruct b₁ j), perm₁ j + reconstruct b₁ j))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L)
      (B2YOut k L) I → Prop) :
    Game.IndistinguishableWithin
      (jointRealGame (b2yProtocol k L) noOracleWorld I (b2yPartyIn b₀ lbl₀ perm₀))
      (jointRealGame (b2yProtocol k L) noOracleWorld I (b2yPartyIn b₁ lbl₁ perm₁))
      Within (fun _ _ => 0) := by
  refine jointReal_eq_of_ideal_eq
    (b2yProtocol_fixedLabel_one_private b₀ lbl₀ perm₀ I hI)
    (b2yProtocol_fixedLabel_one_private b₁ lbl₁ perm₁ I hI)
    hres ?_
  dsimp only [Functionality.ofDeterministic]
  rw [ProbComp.eval_pure, ProbComp.eval_pure]
  congr 1
  ext i
  fin_cases i
  · rfl
  · rfl
  · funext j
    simp only [b2yIdealOut, b2yPartyIn, partyHold, Fin.reduceAdd]
    have h0 : b₀ 1 j + (b₀ 0 j + b₀ 2 j) = reconstruct b₀ j := by
      change b₀ 1 j + (b₀ 0 j + b₀ 2 j) = b₀ 0 j + b₀ 1 j + b₀ 2 j
      abel
    have h1 : b₁ 1 j + (b₁ 0 j + b₁ 2 j) = reconstruct b₁ j := by
      change b₁ 1 j + (b₁ 0 j + b₁ 2 j) = b₁ 0 j + b₁ 1 j + b₁ 2 j
      abel
    simpa only [h0, h1] using hout j

/-- Concrete single-party real-view game for `b2yProtocol` under coin sampler `sampleCoins`,
exposing party `i`'s `PartyView` without revealing honest parties' private outputs outside `{i}`. -/
@[expose] noncomputable def b2yPartyViewGame (k : ℕ) (L : Type) [AddCommGroup L] [Fintype L]
    (sampleCoins : (j : Fin 3) → ProbComp (B2YCoins k L j))
    (i : Fin 3) (inp : (j : Fin 3) → B2YIn k L j)
    (D : PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) i → ProbComp Bool)
    (_n : ℕ) : Game :=
  let proto : Protocol 3 noOracleSpec (b2ySchedule k L) (B2YIn k L) (B2YCoins k L) (B2YOut k L) :=
    { b2yProtocol k L with sampleCoins := sampleCoins }
  ((proto.evalWith noOracleWorld inp).map fun res => res.1 i).bind fun v => ProbComp.eval (D v)

/-- **Concrete `0`-error garbler view privacy of `b2yProtocol`:** for either garbler `i ∈ {0, 1}`
(`i ≠ 2`) holding fixed shared garbler material `(lbl, perm)`, any two binary sharings `b₀, b₁`
agreeing on `partyHold b i` yield `0`-indistinguishable single-party real views (so `P₁` at `i = 1`
learns nothing about `b 0` even while knowing `(lbl, perm)`, provided `P₀`'s one-time pad is
uniform; cf. `advantage_b2yZeroPad_garblerOne_eq_one`). -/
theorem b2yPartyView_garbler_inputIndistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L]
    [Fintype L] (b₀ b₁ : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (i : Fin 3) (hi : i ≠ 2) (hhold : partyHold b₀ i = partyHold b₁ i)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) i → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (b2yPartyViewGame k L (b2yProtocol k L).sampleCoins i (b2yPartyIn b₀ lbl perm))
      (b2yPartyViewGame k L (b2yProtocol k L).sampleCoins i (b2yPartyIn b₁ lbl perm))
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [b2yPartyViewGame]
    have hin : b2yPartyIn b₀ lbl perm i = b2yPartyIn b₁ lbl perm i := by
      fin_cases i
      · exact congrArg (·, lbl, perm) hhold
      · exact congrArg (·, lbl, perm) hhold
      · exact absurd rfl hi
    have hout : b2yIdealOut k L (b2yPartyIn b₀ lbl perm) i =
        b2yIdealOut k L (b2yPartyIn b₁ lbl perm) i := by
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    change Game.advantage
      ((((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b₀ lbl perm)).map
        fun res => res.1 i).bind fun v => ProbComp.eval (D v))
      ((((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b₁ lbl perm)).map
        fun res => res.1 i).bind fun v => ProbComp.eval (D v)) ≤ 0
    rw [b2yProtocol_partyView_eq b₀ lbl perm i, b2yProtocol_partyView_eq b₁ lbl perm i, hin, hout]
    exact (Game.advantage_self _).le

/-- Concrete `B2Y` real execution game under a shared `{0, 1}` garbler-material sampler
`sampleGarbler : ProbComp ((Fin k → Bool → L) × BitString k)`. -/
@[expose] noncomputable def b2ySetupRealGame (k : ℕ) (L : Type) [AddCommGroup L] [Fintype L]
    (sampleGarbler : ProbComp ((Fin k → Bool → L) × BitString k))
    (I : Finset (Fin 3)) (b : RSS3Share (BitString k))
    (D : JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L) (B2YOut k L) I)
    (_n : ℕ) : Game :=
  (ProbComp.eval sampleGarbler).bind fun gp =>
    ((b2yProtocol k L).realJoint noOracleWorld I (b2yPartyIn b gp.1 gp.2)).bind
      fun r => ProbComp.eval (D r)

/-- **Concrete `0`-error evaluator secret privacy of `B2Y` under uniform shared garbler setup:**
when garblers `P₀, P₁` sample `(lbl, perm)` uniformly, evaluator `P₂` (`I = {2}`) has `0`
advantage distinguishing any two sharings `b₀, b₁` agreeing on `partyHold b 2`, hiding `b 1` and
`reconstruct b` (unlike fixed `perm = 0`, see `advantage_b2yFixedZeroPerm_evaluator_eq_one`). -/
theorem b2ySetup_evaluator_inputIndistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L]
    [Fintype L] (b₀ b₁ : RSS3Share (BitString k)) (hhold : partyHold b₀ 2 = partyHold b₁ 2)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L)
      (B2YOut k L) ({2} : Finset (Fin 3)) → Prop) :
    Game.IndistinguishableWithin
      (b2ySetupRealGame k L (ProbComp.uniform ((Fin k → Bool → L) × BitString k))
        ({2} : Finset (Fin 3)) b₀)
      (b2ySetupRealGame k L (ProbComp.uniform ((Fin k → Bool → L) × BitString k))
        ({2} : Finset (Fin 3)) b₁)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    let lift2 : PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) 2 × (Fin k → L × Bool) →
        (((i : ({2} : Finset (Fin 3))) →
          PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) i) ×
          ((i : Fin 3) → B2YOut k L i)) :=
      fun p =>
        (fun ⟨i, hi⟩ =>
          cast (congrArg (PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L))
            (Finset.mem_singleton.mp hi).symm) p.1,
         fun i => match i with | 0 => () | 1 => () | 2 => p.2)
    have hjoint : ∀ (b : RSS3Share (BitString k)) (gp : (Fin k → Bool → L) × BitString k),
        (b2yProtocol k L).realJoint noOracleWorld ({2} : Finset (Fin 3))
          (b2yPartyIn b gp.1 gp.2) =
        (((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b gp.1 gp.2)).map
          fun res => (res.1 2, res.2 2)).map lift2 := fun b gp => by
      rw [Protocol.realJoint, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun res => Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (funext fun i => ?_))
      · have hi2 : i = 2 := Finset.mem_singleton.mp hi
        subst hi2
        rfl
      · fin_cases i <;> rfl
    have hev : ∀ b : RSS3Share (BitString k),
        b2ySetupRealGame k L (ProbComp.uniform ((Fin k → Bool → L) × BitString k))
          ({2} : Finset (Fin 3)) b D 0 =
        ((PMF.uniformOfFintype ((Fin k → L × Bool) × (Fin k → Bool → L × Bool))).map
          fun ⟨act, pad⟩ => (b2ySimView k L 2 (partyHold b 2) act pad, act)).bind
          fun p => ProbComp.eval (D (lift2 p)) := fun b => by
      dsimp only [b2ySetupRealGame]
      rw [ProbComp.eval_uniform]
      simp_rw [hjoint b, PMF.bind_map _ lift2]
      rw [← PMF.bind_bind, b2yProtocol_evaluator_uniform b]
      rfl
    change Game.advantage
      (b2ySetupRealGame k L (ProbComp.uniform ((Fin k → Bool → L) × BitString k))
        ({2} : Finset (Fin 3)) b₀ D 0)
      (b2ySetupRealGame k L (ProbComp.uniform ((Fin k → Bool → L) × BitString k))
        ({2} : Finset (Fin 3)) b₁ D 0) ≤ 0
    rw [hev b₀, hev b₁, hhold]
    exact (Game.advantage_self _).le

/-- Distributional real game exposing party `i`'s `A2B` mask, carry-gate triples, own refresh coin
`d i`, and the output sharing `a2bShare x m α β` (from `a2b_carryView_eq_uniform`; this is not a
full `Protocol` execution and omits party `i`'s incoming refresh coin `d (i + 1)`). -/
@[expose] noncomputable def a2bCarryViewRealGame (k : ℕ) (x : RSS3Share (ZMod (2 ^ k)))
    (i : Fin 3)
    (D : (BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool)
    (_n : ℕ) : Game :=
  let Aof (m : BitString k) : RSS3Share (BitString k) := fun p => match p with
    | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => 0
  let B : RSS3Share (BitString k) := fun p => match p with
    | 0 => 0 | 1 => 0 | 2 => zmodToBits (x 2)
  let mVis : BitString k → BitString k := fun m => match i with
    | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => m
  ((PMF.uniformOfFintype (BitString k × (Fin 3 → BitString k) × (Fin 3 → BitString k))).map
      fun ⟨m, c, d⟩ =>
        ((mVis m, rippleCarryView (Aof m) B i c, d i),
          a2bShare x m (fun j p => c p j + c (p + 1) j) (fun p => d p + d (p + 1)))).bind
    fun r => ProbComp.eval (D r)

/-- Ideal game sampling uniform `A2B` carry-view components independently paired with a fresh
`shareOfPair` of `zmodToBits (reconstruct x)`. -/
@[expose] noncomputable def a2bCarryViewIdealGame (k : ℕ) (x : RSS3Share (ZMod (2 ^ k)))
    (D : (BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString k × (Fin k → Bool × Bool × Bool) × BitString k ×
      (BitString k × BitString k))).map
      fun ⟨mv, t, di, op⟩ => ((mv, t, di), shareOfPair (zmodToBits (reconstruct x)) op)).bind
    fun r => ProbComp.eval (D r)

/-- **Concrete `0`-error `A2B` carry-view uniformity:** party `i`'s `A2B` mask, carry-gate triples,
own refresh coin `d i`, and output sharing are `0`-indistinguishable from uniform coins paired with
an independent `RSS3Share` of `zmodToBits (reconstruct x)`. (Distributional lift of
`a2b_carryView_eq_uniform`, not a full `Protocol` simulation: the incoming refresh coin `d (i + 1)`
is omitted from the view tuple.) -/
theorem a2bCarryView_indistinguishableWithin (k : ℕ) (x : RSS3Share (ZMod (2 ^ k))) (i : Fin 3)
    {Resource : Type*}
    (Within : ℕ → Resource → ((BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (a2bCarryViewRealGame k x i) (a2bCarryViewIdealGame k x)
      Within (fun _ _ => 0) :=
  fun _ _ D _ =>
    have hunif := congrArg (PMF.bind · fun r => ProbComp.eval (D r)) (a2b_carryView_eq_uniform x i)
    le_of_eq ((congrArg (fun g => Game.advantage g _) hunif).trans (Game.advantage_self _))

/-- Concrete distributional game exposing party `i`'s held share pair of `rShare` together with the
opened masked value `reconstruct x + reconstruct rShare` in `Trunc2` (omitting `rTrunc` shares and
full `Protocol` execution). -/
@[expose] noncomputable def trunc2ViewRealGame {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (RSS3Share R)).map fun rShare =>
    (partyHold rShare i, reconstruct x + reconstruct rShare)).bind fun v => ProbComp.eval (D v)

/-- Ideal uniform game for a single party's `Trunc2` opening view `(R × R) × R`. -/
@[expose] noncomputable def trunc2ViewIdealGame (R : Type) [Fintype R] [Nonempty R]
    (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((R × R) × R)).bind fun v => ProbComp.eval (D v)

/-- **Concrete `0`-error 1-privacy of `Trunc2` opening:** any single party `i`'s held pair of the
mask sharing `rShare` and the opened value `reconstruct x + reconstruct rShare` are jointly
`0`-indistinguishable from uniform `(R × R) × R` (omitting `rTrunc` shares and full `Protocol`
execution). -/
theorem trunc2View_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) {Resource : Type*}
    (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewRealGame x i) (trunc2ViewIdealGame R)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [trunc2ViewRealGame, trunc2ViewIdealGame]
    rw [eval_trunc2View_uniform x i]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error input privacy of `Trunc2` opening:** for any two secret sharings
`x₀, x₁ : RSS3Share R`, party `i`'s `Trunc2` opening views `(partyHold rShare i, reconstruct x +
reconstruct rShare)` are `0`-indistinguishable unconditionally. -/
theorem trunc2View_inputIndistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x₀ x₁ : RSS3Share R) (i : Fin 3) {Resource : Type*}
    (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewRealGame x₀ i) (trunc2ViewRealGame x₁ i)
      Within (fun _ _ => 0) :=
  ((trunc2View_indistinguishableWithin x₀ i Within).trans
    (trunc2View_indistinguishableWithin x₁ i Within).symm).mono fun _ _ => by rw [add_zero]

/-! ### 2. Concrete truncation wrap-around error (`Game.SuccWithin`) -/

/-- Concrete `Trunc1` wrap-around failure game: an adversary chooses an integer distribution
`adv ()`, a uniform ring mask `u : ZMod (2 ^ k n)` is sampled, and success is `¬ Trunc1NoWrap`. -/
@[expose] noncomputable def trunc1WrapGame (k : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun u => decide (¬ Trunc1NoWrap (k n) x u)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc1` 1-bit precision failure game: tests whether deterministic pair-wise
truncation on `(u, x - u)` violates `|trunc1 (k n) (d n) u (x - u) - x / 2 ^ d n| ≤ 1`. -/
@[expose] noncomputable def trunc1ErrorGame (k d : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun u => decide (1 < |trunc1 (k n) (d n) u ((x : ZMod (2 ^ k n)) - u) -
      x / (2 ^ d n : ℤ)|)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc2` wrap-around failure game: an adversary chooses an integer distribution
`adv ()`, a uniform ring mask `r : ZMod (2 ^ k n)` is sampled, and success is `¬ Trunc2NoWrap`. -/
@[expose] noncomputable def trunc2WrapGame (k : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun r => decide (¬ Trunc2NoWrap (k n) x r)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc2` 1-bit precision failure game: tests whether `trunc2 (k n) (d n) (x + r) r`
violates `|trunc2 - x / 2 ^ d n| ≤ 1`. -/
@[expose] noncomputable def trunc2ErrorGame (k d : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun r => decide (1 < |trunc2 (k n) (d n) ((x : ZMod (2 ^ k n)) + r) r -
      x / (2 ^ d n : ℤ)|)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

private theorem succProb_wrap_eq_of_le (k : ℕ) (x : ℤ) (Q : ZMod (2 ^ k) → Bool)
    (hQ : ((PMF.uniformOfFintype (ZMod (2 ^ k))).map Q true).toReal =
      (|x| : ℝ) / (2 ^ k : ℝ)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (2 ^ k))).map Q) =
      (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k :=
  NNReal.coe_injective <| by
    rw [Game.coe_succProbability, hQ, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp

private theorem succProb_wrap_le_of_bound (k B : ℕ) (x : ℤ) (Q : ZMod (2 ^ k) → Bool)
    (hQ : |x| ≤ (2 ^ k : ℤ) →
      ((PMF.uniformOfFintype (ZMod (2 ^ k))).map Q true).toReal = (|x| : ℝ) / (2 ^ k : ℝ))
    (hxb : |x| ≤ (B : ℤ)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (2 ^ k))).map Q) ≤
      (B : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  by_cases hBk : B ≤ 2 ^ k
  · rw [succProb_wrap_eq_of_le k x Q (hQ (hxb.trans (by exact_mod_cast hBk)))]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.ofNat_le.mp (Int.abs_eq_natAbs x ▸ hxb)) (by positivity)
  · exact (Game.succProbability_le_one _).trans <|
      (one_le_div (by positivity)).mpr (by exact_mod_cast (not_le.mp hBk).le)

/-- **Concrete `Trunc1` wrap-probability bound (`Game.SuccWithin`):** for arbitrary `k B : ℕ → ℕ`,
if every input emitted by an admissible `Within`-adversary satisfies `|x| ≤ B n`, wrap-around
occurs with probability at most `B n / 2 ^ k n`. -/
theorem trunc1Wrap_succWithin (k B : ℕ → ℕ)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc1WrapGame k) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    simp only [trunc1WrapGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    simpa only [ProbComp.eval_map, ProbComp.eval_uniform] using
      succProb_wrap_le_of_bound (k n) (B n) x _ (fun hxk => trunc1WrapProb_eq hxk)
        (hW n r adv hw x hx)

/-- **Concrete `Trunc1` 1-bit precision failure bound:** for arbitrary `k d B : ℕ → ℕ`, whenever
`|x| ≤ B n`, `1 < |trunc1 (k n) (d n) u (x - u) - x / 2 ^ d n|` occurs with probability at most
`B n / 2 ^ k n`. -/
theorem trunc1Error_succWithin (k d B : ℕ → ℕ)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc1ErrorGame k d) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    refine le_trans ?_ (trunc1Wrap_succWithin k B Within hW n r adv hw)
    simp only [trunc1ErrorGame, trunc1WrapGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_uniform]
    refine Game.succProbability_bind_mono_on_support _ fun x _ =>
      Game.succProbability_mono (Cslib.Probability.PMF.map_true_mono _ fun u _ hu => by
        simp only [decide_eq_true_eq] at hu ⊢
        intro hno
        have hle := trunc1_error_le_one_of_noWrap (d := d n)
          (by ring : u + ((x : ZMod (2 ^ k n)) - u) = _) hno
        omega)

/-- **Concrete `Trunc2` wrap-probability bound (`Game.SuccWithin`):** for arbitrary `k B : ℕ → ℕ`,
if every input emitted by an admissible `Within`-adversary satisfies `|x| ≤ B n`, `Trunc2` wraps
with probability at most `B n / 2 ^ k n`. -/
theorem trunc2Wrap_succWithin (k B : ℕ → ℕ)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2WrapGame k) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    simp only [trunc2WrapGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    simpa only [ProbComp.eval_map, ProbComp.eval_uniform] using
      succProb_wrap_le_of_bound (k n) (B n) x _ (fun hxk => trunc2WrapProb_eq hxk)
        (hW n r adv hw x hx)

/-- **Concrete `Trunc2` 1-bit precision failure bound:** for arbitrary `k d B : ℕ → ℕ`, whenever
`|x| ≤ B n`, `1 < |trunc2 (k n) (d n) (x + r) r - x / 2 ^ d n|` occurs with probability at most
`B n / 2 ^ k n`. -/
theorem trunc2Error_succWithin (k d B : ℕ → ℕ)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2ErrorGame k d) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    refine le_trans ?_ (trunc2Wrap_succWithin k B Within hW n r adv hw)
    simp only [trunc2ErrorGame, trunc2WrapGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_uniform]
    refine Game.succProbability_bind_mono_on_support _ fun x _ =>
      Game.succProbability_mono (Cslib.Probability.PMF.map_true_mono _ fun r _ hr => by
        simp only [decide_eq_true_eq] at hr ⊢
        intro hno
        have hle := trunc2_error_le_one_of_noWrap (d := d n) hno
        omega)

/-! ### 3. Concrete `CloseTo` coin-sampler and `Trunc2`-mask stability -/

/-- **Concrete imperfect-randomness stability of `dotProdProtocol`:** if each party `i`'s
resharing coin sampler `sampleCoins' i` is within `CloseTo` distance `ε i` of
`PMF.uniformOfFintype R`, `1`-privacy holds within `ε 0 + ε 1 + ε 2` (`#5293`). -/
theorem dotProdProtocol_perturbedCoins_indistinguishableWithin
    (m : ℕ) (R : Type) [Ring R] [Fintype R] (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (x : Fin 3 → (Fin m → R × R) × (Fin m → R × R))
    (sampleCoins' : Fin 3 → ProbComp R) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i)) (PMF.uniformOfFintype R)
      (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => dotProdLocal p.fst p.snd) I) x)
      (jointRealGame { dotProdProtocol m R with sampleCoins := sampleCoins' } noOracleWorld I x)
      Within (fun _ _ => ε 0 + ε 1 + ε 2) := by
  have hsum :
      (fun (_ : ℕ) (_ : Resource) => ∑ i : Fin 3, ε i) = fun _ _ => ε 0 + ε 1 + ε 2 := by
    funext _ _
    simp [Fin.sum_univ_three, add_assoc]
  rw [← hsum]
  exact perturbedCoins_indistinguishableWithin (dotProdProtocol_one_private m R I hI x)
    sampleCoins' ε (fun i => by
      simpa only [dotProdProtocol, sampleCoins_reshareProtocol, ProbComp.eval_uniform] using
        hclose i) Within

/-- **Concrete imperfect-randomness stability of `b2aProtocol`:** perturbing each party's
`B2ACoins` sampler by `CloseTo` error `ε i` keeps `1`-privacy within `ε 0 + ε 1 + ε 2` (`#5293`). -/
theorem b2aProtocol_perturbedCoins_indistinguishableWithin
    (k : ℕ) (b : RSS3Share (BitString k)) (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (sampleCoins' : (i : Fin 3) → ProbComp (B2ACoins k i)) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval ((b2aProtocol k).sampleCoins i)) (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString k × BitString k =>
          bitsToZMod (2 ^ k) (reconstruct fun j => (x j).fst))
        I (singlePartySim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) I)
        (fun i => partyHold b i))
      (jointRealGame { b2aProtocol k with sampleCoins := sampleCoins' } noOracleWorld I
        (fun i => partyHold b i))
      Within (fun _ _ => ε 0 + ε 1 + ε 2) := by
  have hsum :
      (fun (_ : ℕ) (_ : Resource) => ∑ i : Fin 3, ε i) = fun _ _ => ε 0 + ε 1 + ε 2 := by
    funext _ _
    simp [Fin.sum_univ_three, add_assoc]
  rw [← hsum]
  exact perturbedCoins_indistinguishableWithin (b2aProtocol_one_private k b I hI)
    sampleCoins' ε hclose Within

/-- Concrete `Trunc2` view game under an arbitrary correlated mask distribution `μ`. -/
@[expose] noncomputable def trunc2ViewNoisyRealGame {R : Type} [AddCommGroup R]
    (x : RSS3Share R) (i : Fin 3) (μ : PMF (RSS3Share R))
    (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  (μ.map fun rShare => (partyHold rShare i, reconstruct x + reconstruct rShare)).bind
    fun v => ProbComp.eval (D v)

/-- **Concrete `Trunc2` view stability under imperfect mask generation:** if `μ` is `δ`-close in
`CloseTo` to `PMF.uniformOfFintype (RSS3Share R)`, then party `i`'s `Trunc2` opening view is
`δ`-close to uniform. -/
theorem trunc2View_noisy_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) (μ : PMF (RSS3Share R)) {δ : ℝ≥0}
    (hclose : CloseTo μ (PMF.uniformOfFintype (RSS3Share R)) (δ : ℝ≥0∞))
    {Resource : Type*} (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewNoisyRealGame x i μ) (trunc2ViewIdealGame R)
      Within (fun _ _ => δ) :=
  fun _ _ D _ => by
    dsimp only [trunc2ViewNoisyRealGame, trunc2ViewIdealGame]
    have hmap := hclose.map fun rShare => (partyHold rShare i, reconstruct x + reconstruct rShare)
    rw [eval_trunc2View_uniform x i] at hmap
    exact Game.advantage_bind_le_of_closeTo hmap fun v => ProbComp.eval (D v)

/-- Concrete `Trunc2` wrap-around game under an imperfect ring mask distribution `ν n`. -/
@[expose] noncomputable def trunc2WrapNoisyGame (k : ℕ → ℕ)
    (ν : ∀ n, PMF (ZMod (2 ^ k n))) (adv : Unit → ProbComp ℤ) (n : ℕ) : Game :=
  ((adv ()).eval.bind fun x =>
    (ν n).map fun r => decide (¬ Trunc2NoWrap (k n) x r))

/-- **Concrete `Trunc2` wrap bound under imperfect randomness:** for arbitrary `k B : ℕ → ℕ`, if
`ν n` is within statistical distance `δ n` of `PMF.uniformOfFintype (ZMod (2 ^ k n))` and every
adversary input obeys `|x| ≤ B n`, wrap-around occurs with probability at most
`B n / 2 ^ k n + δ n`. -/
theorem trunc2Wrap_noisy_succWithin (k B : ℕ → ℕ)
    (ν : ∀ n, PMF (ZMod (2 ^ k n))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (ν n) (PMF.uniformOfFintype (ZMod (2 ^ k n))) (δ n : ℝ≥0∞))
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2WrapNoisyGame k ν) Within
      (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n + δ n) :=
  fun n r adv hw => by
    dsimp only [trunc2WrapNoisyGame]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    have hadv := Game.succProbability_le_add_of_advantage_le
      (Game.advantage_map_le_of_closeTo (hclose n) fun t => decide (¬ Trunc2NoWrap (k n) x t))
    exact hadv.trans (add_le_add
      (succProb_wrap_le_of_bound (k n) (B n) x _ (fun hxk => trunc2WrapProb_eq hxk)
        (hW n r adv hw x hx)) le_rfl)

/-! ### 4. Concrete `t = 1` sharpness, degenerate randomness, and wrap-boundary refutations -/

/-- Two-party `Trunc2` joint game exposing `(partyHold r i, partyHold r j, reconstruct x +
reconstruct r)`. -/
@[expose] noncomputable def trunc2TwoPartyRealGame {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i j : Fin 3) (D : ((R × R) × (R × R)) × R → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (RSS3Share R)).map fun rShare =>
    ((partyHold rShare i, partyHold rShare j), reconstruct x + reconstruct rShare)).bind
    fun v => ProbComp.eval (D v)

/-- Explicit `2`-of-`3` `Trunc2` distinguisher reconstructing `r` via `reconstructTwo i j` and
checking whether `(reconstruct x + reconstruct r) - r = target`. -/
@[expose] def trunc2TwoPartyDist (R : Type) [AddCommGroup R] [DecidableEq R] (i j : Fin 3)
    (target : R) : ((R × R) × (R × R)) × R → ProbComp Bool :=
  fun ((sᵢ, sⱼ), z) => pure (decide (z - reconstructTwo i j sᵢ sⱼ = target))

/-- **Exact advantage-`1` recovery for `2`-of-`3` `Trunc2`:** pooling any two distinct parties'
`r`-share pairs with `reconstruct x + reconstruct r` distinguishes `reconstruct x₀ ≠ reconstruct x₁`
with exact advantage `1`. -/
theorem advantage_trunc2TwoParty_eq_one {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]
    {i j : Fin 3} (hij : i ≠ j) (x₀ x₁ : RSS3Share R)
    (hne : reconstruct x₀ ≠ reconstruct x₁) (n : ℕ) :
    Game.advantage
      (trunc2TwoPartyRealGame x₀ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) n)
      (trunc2TwoPartyRealGame x₁ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) n) = 1 := by
  have hev : ∀ (m : ℕ) (x : RSS3Share R),
      trunc2TwoPartyRealGame x i j (trunc2TwoPartyDist R i j (reconstruct x₀)) m =
        PMF.pure (decide (reconstruct x = reconstruct x₀)) := fun _ x => by
    simp only [trunc2TwoPartyRealGame, trunc2TwoPartyDist, PMF.bind_map, Function.comp_def,
      ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [reconstructTwo_partyHold r hij, add_sub_cancel_right]
  rw [hev n x₀, hev n x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- Explicit `2`-of-`3` (`I = {1, 2}`) distinguisher for `b2yProtocol` that combines `P₁`'s
garbled-table ciphertext with `P₂`'s one-time pad on the flipped selection bit
`!(P₁.input.fst.snd j₀)` to unmask the inactive wire label at bit `j₀` directly from the OT
transcripts, checking equality with `target`. -/
def b2yTwoPartyDist (k : ℕ) (L : Type) [AddCommGroup L] [DecidableEq L]
    (j₀ : Fin k) (target : L) :
    JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L) (B2YOut k L)
      ({1, 2} : Finset (Fin 3)) :=
  fun ⟨views, _⟩ =>
    let view1 : PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) 1 :=
      views ⟨1, by decide⟩
    let view2 : PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) 2 :=
      views ⟨2, by decide⟩
    let ((_, b2), _) := view1.input
    let (ctFn, _) := view1.received
    let (_, padFn, _) := view2.received
    let ct : Fin k → Bool → L × Bool := ctFn rfl
    let pad : Fin k → Bool → L × Bool := padFn rfl
    let d : Bool := !(b2 j₀)
    let (labelVal, _) := ct j₀ d - pad j₀ d
    pure (decide (labelVal = target))

/-- **Exact advantage-`1` inactive-label transcript recovery for `2`-of-`3` `B2Y`:** pooling `P₁`
and `P₂`'s received OT transcripts (`I = {1, 2}`) distinguishes two label tables `lbl₀, lbl₁`
differing on the inactive bit `!(reconstruct b j₀)` with exact advantage `1` via `b2yTwoPartyDist`,
whereas evaluator-only coalitions `I = ∅` and `I = {2}` have `0` advantage when active labels match
(`b2yProtocol_inputIndistinguishableWithin`). -/
theorem advantage_b2yTwoParty_eq_one {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    [DecidableEq L] (b : RSS3Share (BitString k)) (lbl₀ lbl₁ : Fin k → Bool → L)
    (perm : BitString k) (j₀ : Fin k)
    (hne : lbl₀ j₀ (!(reconstruct b j₀)) ≠ lbl₁ j₀ (!(reconstruct b j₀))) (n : ℕ) :
    let inp₀ := b2yPartyIn b lbl₀ perm
    let inp₁ := b2yPartyIn b lbl₁ perm
    let D := b2yTwoPartyDist k L j₀ (lbl₀ j₀ (!(reconstruct b j₀)))
    Game.advantage
      (jointRealGame (b2yProtocol k L) noOracleWorld ({1, 2} : Finset (Fin 3)) inp₀ D n)
      (jointRealGame (b2yProtocol k L) noOracleWorld ({1, 2} : Finset (Fin 3)) inp₁ D n) = 1 := by
  intro inp₀ inp₁ D
  have hev : ∀ (lbl : Fin k → Bool → L),
      jointRealGame (b2yProtocol k L) noOracleWorld ({1, 2} : Finset (Fin 3))
        (b2yPartyIn b lbl perm) D n =
        PMF.pure (decide (lbl j₀ (!(reconstruct b j₀)) = lbl₀ j₀ (!(reconstruct b j₀)))) := by
    intro lbl
    dsimp only [jointRealGame, D]
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.pure_bind]
    have hbit : b 1 j₀ + (b 0 j₀ + !(b 2 j₀)) = !(reconstruct b j₀) := by
      change b 1 j₀ + (b 0 j₀ + !(b 2 j₀)) = !(b 0 j₀ + b 1 j₀ + b 2 j₀)
      cases b 0 j₀ <;> cases b 1 j₀ <;> cases b 2 j₀ <;> rfl
    simp [b2yTwoPartyDist, b2yProtocol, stepsExecDet, b2yPartyIn, partyHold, hbit]
  rw [hev lbl₀, hev lbl₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- Explicit single-party (`P₁`) distinguisher on `PartyView ... 1` recovering `b 0 j₀` from an
unmasked (`pad = 0`) OT ciphertext `(ct j₀ false).2 + perm j₀ + b 1 j₀`. -/
@[expose] def b2yZeroPadDist (k : ℕ) (L : Type) (j₀ : Fin k) (target : Bool) :
    PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) 1 → ProbComp Bool :=
  fun view1 =>
    let ((b1, _), (_, perm)) := view1.input
    let (ctFn, _) := view1.received
    let bit := (ctFn rfl j₀ false).2 + perm j₀ + b1 j₀
    pure (decide (bit = target))

/-- **Exact advantage-`1` `b 0`-leakage to garbler `P₁` under zero OT pad:** when `P₀`'s one-time
pad coin is deterministically `0`, corrupted garbler `P₁` alone (`i = 1`, holding `(lbl, perm)` and
`(b 1, b 2)`) recovers `b 0 j₀` and distinguishes `b₀ 0 j₀ ≠ b₁ 0 j₀` with exact advantage `1`
(separating degenerate zero-pad execution from `b2yPartyView_garbler_inputIndistinguishableWithin`).
-/
theorem advantage_b2yZeroPad_garblerOne_eq_one {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b₀ b₁ : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (j₀ : Fin k) (hne : b₀ 0 j₀ ≠ b₁ 0 j₀) (n : ℕ) :
    let zeroPad : (j : Fin 3) → ProbComp (B2YCoins k L j) := fun j => match j with
      | 0 => pure 0 | 1 => pure () | 2 => pure ()
    let D := b2yZeroPadDist k L j₀ (b₀ 0 j₀)
    Game.advantage
      (b2yPartyViewGame k L zeroPad 1 (b2yPartyIn b₀ lbl perm) D n)
      (b2yPartyViewGame k L zeroPad 1 (b2yPartyIn b₁ lbl perm) D n) = 1 := by
  intro zeroPad D
  let c0 : (j : Fin 3) → B2YCoins k L j := fun j => match j with | 0 => 0 | 1 => () | 2 => ()
  have hpi : ProbComp.eval (OracleComp.pi zeroPad) = PMF.pure c0 := by
    have hz : zeroPad = fun j => pure (c0 j) := by ext j; fin_cases j <;> rfl
    rw [hz]
    exact ProbComp.eval_pi_pure c0
  have hev : ∀ b : RSS3Share (BitString k),
      b2yPartyViewGame k L zeroPad 1 (b2yPartyIn b lbl perm) D n =
        PMF.pure (decide (b 0 j₀ = b₀ 0 j₀)) := fun b => by
    dsimp only [b2yPartyViewGame, D]
    rw [Protocol.evalWith_eq, PMF.bind_map, hpi, PMF.pure_bind, stepsEvalWith_noOracle_eq_pure,
      PMF.pure_map, PMF.pure_bind]
    have hxor : (perm j₀ + (b 1 j₀ + (b 0 j₀ + false))) + perm j₀ + b 1 j₀ = b 0 j₀ := by
      cases b 0 j₀ <;> cases b 1 j₀ <;> cases perm j₀ <;> rfl
    simp [b2yZeroPadDist, b2yProtocol, stepsExecDet, b2yPartyIn, partyHold, c0, hxor]
  rw [hev b₀, hev b₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- Evaluator (`I = {2}`) output-color distinguisher reading `(r.2 2 j₀).2` against `target`,
witnessing secret leakage when `perm = 0` is fixed instead of uniformly sampled. -/
@[expose] def b2yEvaluatorColorDist (k : ℕ) (L : Type) (j₀ : Fin k) (target : Bool) :
    JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L) (B2YOut k L)
      ({2} : Finset (Fin 3)) :=
  fun r => pure (decide ((r.2 2 j₀).2 = target))

/-- **Exact advantage-`1` secret leakage to evaluator `P₂` under fixed `perm = 0`:** when garbler
material is deterministically `(lbl, 0)` instead of uniformly sampled, evaluator `P₂`'s output
color bit at `j₀` equals `reconstruct b j₀` in the clear, distinguishing
`reconstruct b₀ j₀ ≠ reconstruct b₁ j₀` with exact advantage `1` (separating fixed `perm = 0`
from `b2ySetup_evaluator_inputIndistinguishableWithin`). -/
theorem advantage_b2yFixedZeroPerm_evaluator_eq_one {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b₀ b₁ : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (j₀ : Fin k)
    (hne : reconstruct b₀ j₀ ≠ reconstruct b₁ j₀) (n : ℕ) :
    let D := b2yEvaluatorColorDist k L j₀ (reconstruct b₀ j₀)
    Game.advantage
      (b2ySetupRealGame k L (pure (lbl, 0)) ({2} : Finset (Fin 3)) b₀ D n)
      (b2ySetupRealGame k L (pure (lbl, 0)) ({2} : Finset (Fin 3)) b₁ D n) = 1 := by
  intro D
  have hev : ∀ b : RSS3Share (BitString k),
      b2ySetupRealGame k L (pure (lbl, 0)) ({2} : Finset (Fin 3)) b D n =
        PMF.pure (decide (reconstruct b j₀ = reconstruct b₀ j₀)) := fun b => by
    dsimp only [b2ySetupRealGame, D]
    rw [ProbComp.eval_pure, PMF.pure_bind, Protocol.realJoint, Protocol.evalWith_eq,
      PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.pure_bind]
    have hbit : b 1 j₀ + (b 0 j₀ + b 2 j₀) = reconstruct b j₀ := by
      change b 1 j₀ + (b 0 j₀ + b 2 j₀) = b 0 j₀ + b 1 j₀ + b 2 j₀
      abel
    simp [b2yEvaluatorColorDist, b2yProtocol, stepsExecDet, Protocol.outputOfView, Steps.outputAt,
      b2yPartyIn, partyHold, hbit]
  rw [hev b₀, hev b₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- Distinguisher for degenerate zero-mask `Trunc2` (`rShare = 0`), reading the opened secret
`v.2` directly against `target`. -/
@[expose] def trunc2ZeroMaskDist (R : Type) [DecidableEq R] (target : R) :
    (R × R) × R → ProbComp Bool :=
  fun v => pure (decide (v.2 = target))

/-- **Exact advantage-`1` break for zero-mask `Trunc2`:** when `rShare` is deterministically `0`,
`trunc2ZeroMaskDist` distinguishes `reconstruct x₀ ≠ reconstruct x₁` with exact advantage `1`. -/
theorem advantage_trunc2ZeroMask_eq_one {R : Type} [AddCommGroup R] [DecidableEq R]
    (x₀ x₁ : RSS3Share R) (i : Fin 3) (hne : reconstruct x₀ ≠ reconstruct x₁) (n : ℕ) :
    Game.advantage
      (trunc2ViewNoisyRealGame x₀ i (PMF.pure 0) (trunc2ZeroMaskDist R (reconstruct x₀)) n)
      (trunc2ViewNoisyRealGame x₁ i (PMF.pure 0) (trunc2ZeroMaskDist R (reconstruct x₀)) n) =
      1 := by
  have hev : ∀ (x : RSS3Share R),
      trunc2ViewNoisyRealGame x i (PMF.pure 0) (trunc2ZeroMaskDist R (reconstruct x₀)) n =
        PMF.pure (decide (reconstruct x = reconstruct x₀)) := fun x => by
    simp only [trunc2ViewNoisyRealGame, trunc2ZeroMaskDist, PMF.pure_map, PMF.pure_bind,
      ProbComp.eval_pure, reconstruct, Pi.zero_apply, add_zero]
    rfl
  rw [hev x₀, hev x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- Explicit single-party (`P₂`) distinguisher for `b2aProtocol`, checking whether `(r.2 2).2`
(`P₂`'s second output component in `r.2`, equal to the reshared element `z₀` received from `P₀`)
equals `target`. -/
@[expose] def b2aZeroCoinsDist (k : ℕ) (target : ZMod (2 ^ k)) :
    JointDistinguisher (b2aSchedule k) (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) ({2} : Finset (Fin 3)) :=
  fun r => pure (decide ((r.2 2).2 = target))

/-- **Single-party `B2A` break under deterministic zero coins:** when `b2aProtocol (k + 1)` uses
deterministic zero coins `(0, 0), 0, 0` on input `bFlip`, corrupted party `P₂` alone (`I = {2}`)
distinguishes the real execution from `jointIdealGame` against `rss3ViewFunctionality` with exact
advantage `1 - (2 : ℝ≥0)⁻¹ ^ (k + 1)` for *every* coalition simulator `S` (unlike honest uniform
coins, where `b2aProtocol_indistinguishableWithin` achieves advantage `0`). -/
theorem advantage_b2aZeroCoins_eq (k : ℕ)
    (S : CoalitionSimulator (b2aSchedule (k + 1))
      (fun _ => BitString (k + 1) × BitString (k + 1)) (B2ACoins (k + 1))
      (fun _ => ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) ({2} : Finset (Fin 3)))
    (n : ℕ) :
    let zeroCoins : (i : Fin 3) → ProbComp (B2ACoins (k + 1) i) := fun i => match i with
      | 0 => pure (0, 0) | 1 => pure 0 | 2 => pure 0
    let bFlip : RSS3Share (BitString (k + 1)) :=
      fun p j => if p = 1 ∧ j.val = 0 then true else false
    Game.advantage
      (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString (k + 1) × BitString (k + 1) =>
          bitsToZMod (2 ^ (k + 1)) (reconstruct fun j => (x j).fst))
        ({2} : Finset (Fin 3)) S (fun p => partyHold bFlip p)
        (b2aZeroCoinsDist (k + 1) 1) n)
      (jointRealGame { b2aProtocol (k + 1) with sampleCoins := zeroCoins }
        noOracleWorld ({2} : Finset (Fin 3)) (fun p => partyHold bFlip p)
        (b2aZeroCoinsDist (k + 1) 1) n) =
      1 - (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
  intro zeroCoins bFlip
  let c0 : (i : Fin 3) → B2ACoins (k + 1) i :=
    fun i => match i with | 0 => (0, 0) | 1 => 0 | 2 => 0
  have hpi : ProbComp.eval (OracleComp.pi zeroCoins) = PMF.pure c0 := by
    have hz : zeroCoins = fun i => pure (c0 i) := by ext i; fin_cases i <;> rfl
    rw [hz]
    exact ProbComp.eval_pi_pure c0
  have hloc : b2aLocal (k + 1) 0 (partyHold bFlip 0) 0 = 1 := by
    simp [b2aLocal, bFlip, partyHold, Fin.sum_univ_succ, bitVal,
      show (false + false : Bool) = false from rfl]
  have hreal :
      jointRealGame { b2aProtocol (k + 1) with sampleCoins := zeroCoins } noOracleWorld
        ({2} : Finset (Fin 3)) (fun p => partyHold bFlip p)
        (b2aZeroCoinsDist (k + 1) 1) n = PMF.pure true := by
    dsimp only [jointRealGame]
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, hpi, PMF.pure_bind,
      stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.pure_bind]
    simp [b2aZeroCoinsDist, b2aProtocol, stepsExecDet, Protocol.outputOfView, Steps.outputAt,
      Round.deliverMessage_apply, c0, hloc]
  have hideal :
      Game.succProbability (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString (k + 1) × BitString (k + 1) =>
          bitsToZMod (2 ^ (k + 1)) (reconstruct fun j => (x j).fst))
        ({2} : Finset (Fin 3)) S (fun p => partyHold bFlip p)
        (b2aZeroCoinsDist (k + 1) 1) n) = (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
    let g := jointIdealGame
      (rss3ViewFunctionality fun x : Fin 3 → BitString (k + 1) × BitString (k + 1) =>
        bitsToZMod (2 ^ (k + 1)) (reconstruct fun j => (x j).fst))
      ({2} : Finset (Fin 3)) S (fun p => partyHold bFlip p) (b2aZeroCoinsDist (k + 1) 1) n
    have hg : g = (PMF.uniformOfFintype (ZMod (2 ^ (k + 1)))).bind
        fun z => PMF.pure (decide ((1 : ZMod (2 ^ (k + 1))) = z)) := by
      dsimp only [g, jointIdealGame]
      rw [ProbComp.eval_bind, eval_idealJoint_rss3ViewFunctionality, eval_idealJoint]
      simp only [pmf_norm, ProbComp.eval_uniform, b2aZeroCoinsDist, partyHold, Fin.reduceAdd,
        shareOfPair]
      rw [← PMF.uniformOfFintype_prod_map_fst
        (α := ZMod (2 ^ (k + 1))) (β := ZMod (2 ^ (k + 1))), PMF.bind_map]
      congr 1
      funext a
      simp only [Function.comp_def, eq_comm]
      exact (PMF.bind_const _ _).symm
    have hpow : (Fintype.card (ZMod (2 ^ (k + 1))) : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
      simp [ZMod.card, inv_pow]
    change Game.succProbability g = _
    rw [Game.succProbability, hg, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, hpow]
  rw [hreal, Game.advantage_pure_true, Game.failProbability_eq, hideal]

/-- **Exact `Trunc1` wrap-probability sharpness:** for `hx : |x| ≤ 2 ^ k n₀`, any admissible
constant adversary `hW : Within n₀ r₀ (fun _ => pure x)` causes `trunc1WrapGame` to succeed (wrap)
with exact probability `(Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀` (equal to `1` at
`x = (2 ^ k n₀ : ℤ)`), refuting every bound `ε n₀ r₀` strictly below it. -/
theorem not_trunc1Wrap_succWithin_of_lt {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (x : ℤ) (hx : |x| ≤ (2 ^ k n₀ : ℤ))
    (hW : Within n₀ r₀ (fun _ => pure x))
    (hlt : ε n₀ r₀ < (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (trunc1WrapGame k) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ _ hW ?_
  simp only [trunc1WrapGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, ProbComp.eval_uniform]
  rw [succProb_wrap_eq_of_le (k n₀) x _ (trunc1WrapProb_eq hx)]
  exact hlt

/-- **Exact `Trunc2` wrap-probability sharpness:** for `hx : |x| ≤ 2 ^ k n₀`, any admissible
constant adversary `hW : Within n₀ r₀ (fun _ => pure x)` causes `trunc2WrapGame` to succeed (wrap)
with exact probability `(Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀` (equal to `1` at
`x = (2 ^ k n₀ : ℤ)`), refuting every bound `ε n₀ r₀` strictly below it. -/
theorem not_trunc2Wrap_succWithin_of_lt {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (x : ℤ) (hx : |x| ≤ (2 ^ k n₀ : ℤ))
    (hW : Within n₀ r₀ (fun _ => pure x))
    (hlt : ε n₀ r₀ < (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (trunc2WrapGame k) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ _ hW ?_
  simp only [trunc2WrapGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, ProbComp.eval_uniform]
  rw [succProb_wrap_eq_of_le (k n₀) x _ (trunc2WrapProb_eq hx)]
  exact hlt

end Cslib.Crypto.Protocols.MPC.ABY3
