/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import CslibFrontier.GameTheory.Strategic.Payoff
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite-Horizon Geometric-Termination Rational Secret Sharing

Infinite-horizon randomized geometric-termination rational secret-sharing protocol over arbitrary
`AccessScheme`s (and finite-field Shamir sharing via `shamirUniformAccessScheme`) with joint-view
share-pooling coalitions ([HalpernTeague2004]; [AbrahamDolevGonenHalpern2006]; [DodisRabin2007],
Section 8.5.2(b) and Theorem 8.9's `k < n` utility-dependent regime).

## Main definitions

* `reachProb`, `geometricExpectedUtility`: round survival probability and infinite-horizon expected
  utility under stopping probability `p` and round withholding probabilities `q`.
* `GeometricProtocol`, `GeometricProtocol.ofShamir`, `GeometricProtocol.CoalitionStrategy`,
  `GeometricProtocol.learnedFromCoalition`, `GeometricProtocol.coalitionPayoff`,
  `GeometricProtocol.IsJointCoalitionProofUpTo`: protocol semantics and pooled `k`-resilience.

## Main results

* `hasSum_reachProb_termination`, `uAll_sub_geometricExpectedUtility`: telescoping termination and
  exact infinite-horizon utility gap identity.
* `GeometricProtocol.roundCoalitionBroadcastDist_eq`,
  `GeometricProtocol.honestProfile_isJointCoalitionProof`,
  `GeometricProtocol.honestProfile_isJointCoalitionProofUpTo`,
  `GeometricProtocol.ofShamir_honestProfile_isJointCoalitionProofUpTo`,
  `GeometricProtocol.IsJointCoalitionProofUpTo.toPayoffGame`: share-indistinguishability bridge and
  `(t - 1)`-coalitional resilience against share-pooling coalitions.
* `GeometricProtocol.honestProfile_isJointCoalitionProofUpTo_iff`,
  `GeometricProtocol.payoff_lt_uAll_of_withholdProb_pos`,
  `GeometricProtocol.honestProfile_isPureNash_iff`: sharp no-honest-majority threshold, strict
  loss under positive-probability withholding, and exact `n`-out-of-`n` Nash characterization.
-/

public section

namespace Cslib.GameTheory.RationalCrypto

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open Finset Filter Topology

/-! ### Telescoping geometric-stopping expected utility -/

/-- Probability of reaching round `r` under independent round stopping probability `p` and
round-by-round withholding probabilities `q : ℕ → ℝ`: rounds `0, ..., r - 1` were all dummy rounds
and nobody withheld in those rounds. -/
def reachProb (p : ℝ) (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∏ m ∈ Finset.range r, (1 - p) * (1 - q m)

@[simp]
theorem reachProb_zero (p : ℝ) (q : ℕ → ℝ) : reachProb p q 0 = 1 := by rfl

theorem reachProb_succ (p : ℝ) (q : ℕ → ℝ) (r : ℕ) :
    reachProb p q (r + 1) = reachProb p q r * ((1 - p) * (1 - q r)) :=
  Finset.prod_range_succ _ r

theorem reachProb_nonneg {p : ℝ} {q : ℕ → ℝ} (hp1 : p ≤ 1) (hq1 : ∀ r, q r ≤ 1) (r : ℕ) :
    0 ≤ reachProb p q r :=
  Finset.prod_nonneg fun m _ => mul_nonneg (by linarith) (by linarith [hq1 m])

private theorem reachProb_le_pow {p : ℝ} {q : ℕ → ℝ} (hp1 : p ≤ 1)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) (r : ℕ) :
    reachProb p q r ≤ (1 - p) ^ r := by
  have h : ∏ m ∈ Finset.range r, (1 - p) * (1 - q m) ≤ ∏ _m ∈ Finset.range r, (1 - p) := by
    gcongr with m _
    · exact fun m _ => mul_nonneg (by linarith) (by linarith [hq1 m])
    · exact mul_le_of_le_one_right (by linarith) (by linarith [hq0 m])
  simpa [reachProb] using h

theorem summable_reachProb {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    Summable (reachProb p q) :=
  (summable_geometric_of_lt_one (by linarith) (by linarith)).of_nonneg_of_le
    (reachProb_nonneg hp1 hq1) (reachProb_le_pow hp1 hq0 hq1)

private theorem tendsto_reachProb_zero {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    Tendsto (reachProb p q) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
    (reachProb_nonneg hp1 hq1) (reachProb_le_pow hp1 hq0 hq1)

/-- Telescoping total termination probability: for `p ∈ (0, 1]` and `q r ∈ [0, 1]`, the round
termination weights `reachProb p q r * ((1 - q r) * p + q r)` sum to `1`. -/
theorem hasSum_reachProb_termination {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    HasSum (fun r => reachProb p q r * ((1 - q r) * p + q r)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun r =>
    mul_nonneg (reachProb_nonneg hp1 hq1 r)
      (add_nonneg (mul_nonneg (by linarith [hq1 r]) hp0.le) (hq0 r))]
  have hterm (r : ℕ) : reachProb p q r * ((1 - q r) * p + q r) =
      reachProb p q r - reachProb p q (r + 1) := by
    rw [reachProb_succ]
    ring
  simp only [hterm, Finset.sum_range_sub' (reachProb p q), reachProb_zero]
  simpa using tendsto_const_nhds.sub (tendsto_reachProb_zero hp0 hp1 hq0 hq1)

/-- Infinite-horizon expected utility of a player (when pivotal upon withholding) under stopping
probability `p` and round withholding probabilities `q : ℕ → ℝ`. -/
noncomputable def geometricExpectedUtility (prefs : SecretSharingPrefs) (p : ℝ)
    (q : ℕ → ℝ) : ℝ :=
  ∑' r : ℕ, reachProb p q r *
    ((1 - q r) * p * prefs.uAll + q r * (p * prefs.uPlus + (1 - p) * prefs.uMinus))

private theorem summable_reachProb_mul_q {p : ℝ} {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    Summable fun r => reachProb p q r * q r :=
  (summable_reachProb hp0 hp1 hq0 hq1).of_nonneg_of_le
    (fun r => mul_nonneg (reachProb_nonneg hp1 hq1 r) (hq0 r))
    (fun r => mul_le_of_le_one_right (reachProb_nonneg hp1 hq1 r) (hq1 r))

private theorem hasSum_geometricExpectedUtility (prefs : SecretSharingPrefs) {p : ℝ}
    {q : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    HasSum (fun r => reachProb p q r *
        ((1 - q r) * p * prefs.uAll + q r * (p * prefs.uPlus + (1 - p) * prefs.uMinus)))
      (prefs.uAll - (prefs.uAll - (p * prefs.uPlus + (1 - p) * prefs.uMinus)) *
        ∑' r : ℕ, reachProb p q r * q r) := by
  have h1 := (hasSum_reachProb_termination hp0 hp1 hq0 hq1).mul_right prefs.uAll
  have h2 := (summable_reachProb_mul_q hp0 hp1 hq0 hq1).hasSum.mul_left
    (prefs.uAll - (p * prefs.uPlus + (1 - p) * prefs.uMinus))
  rw [one_mul] at h1
  exact (h1.sub h2).congr_fun fun r => by ring

/-- **Exact telescoping utility gap identity**: for `p ∈ (0, 1]` and `q r ∈ [0, 1]`, the expected
utility shortfall below `uAll` factors as the per-round incentive margin `uAll - (p uPlus +
(1 - p) uMinus)` times `∑' r, reachProb p q r * q r`. -/
theorem uAll_sub_geometricExpectedUtility (prefs : SecretSharingPrefs) {p : ℝ} {q : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∀ r, q r ≤ 1) :
    prefs.uAll - geometricExpectedUtility prefs p q =
      (prefs.uAll - (p * prefs.uPlus + (1 - p) * prefs.uMinus)) *
        ∑' r : ℕ, reachProb p q r * q r := by
  have h : geometricExpectedUtility prefs p q =
      prefs.uAll - (prefs.uAll - (p * prefs.uPlus + (1 - p) * prefs.uMinus)) *
        ∑' r : ℕ, reachProb p q r * q r :=
    (hasSum_geometricExpectedUtility prefs hp0 hp1 hq0 hq1).tsum_eq
  linarith

/-- Honest participation (`q = 0`) achieves exact expected utility `uAll`. -/
@[simp]
theorem geometricExpectedUtility_zero (prefs : SecretSharingPrefs) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    geometricExpectedUtility prefs p (fun _ => 0) = prefs.uAll := by
  have h := uAll_sub_geometricExpectedUtility prefs hp0 hp1
    (q := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
  simp only [mul_zero, tsum_zero] at h
  linarith

/-! ### Infinite-horizon cryptographic geometric-termination protocol over `AccessScheme` -/

/-- **Infinite-horizon cryptographic geometric-termination protocol** ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2(b) and Theorem 8.9) instantiated
over an arbitrary `AccessScheme`: in each round `r : ℕ`, fresh shares are drawn from `source ∈
scheme.sources` for `genuine` (probability `stopProb ∈ (0, 1)`) or `dummy` (probability
`1 - stopProb`), and honest parties broadcast simultaneously under grim-trigger abort. -/
structure GeometricProtocol (ι Payload Key : Type*) (Share : ι → Type*) [Fintype ι] where
  /-- Rational secret-sharing preference levels `U⁺ > U > U⁻`. -/
  prefs : SecretSharingPrefs
  /-- Underlying secret-sharing scheme over `Payload`. -/
  scheme : AccessScheme Payload Key ι Share
  /-- Per-round randomness source in `scheme.sources`. -/
  source : PMF Key
  /-- Validity of `source` for perfect unauthorized-coalition privacy. -/
  source_mem : source ∈ scheme.sources
  /-- Payload shared in the genuine terminal round. -/
  genuine : Payload
  /-- Payload shared in dummy continuation rounds. -/
  dummy : Payload
  /-- Independent round stopping probability `p ∈ (0, 1)`. -/
  stopProb : ℝ
  /-- Positive genuine-round probability (`0 < p`). -/
  stopProb_pos : 0 < stopProb
  /-- Positive continuation probability (`p < 1`). -/
  stopProb_lt_one : stopProb < 1
  /-- The grand coalition of all parties is authorized to reconstruct the secret. -/
  univ_authorized : scheme.access.authorized Finset.univ

namespace GeometricProtocol

section ShamirConstructor

variable {F ι : Type*} [Field F] [Fintype F] [Nonempty F] [Fintype ι]
  (prefs : SecretSharingPrefs) (params : Shamir.Params F ι) (genuine dummy : F)
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- Canonical instantiation of `GeometricProtocol` from finite-field Shamir `(k + 1, n)` secret
sharing (`shamirUniformAccessScheme` from
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir`, matching [DodisRabin2007],
Section 8.1.2 and Theorem 8.9). -/
noncomputable def ofShamir :
    GeometricProtocol ι F (Shamir.Randomness params) (fun _ => F) where
  prefs := prefs
  scheme := shamirUniformAccessScheme params
  source := uniformOfFintype (Shamir.Randomness params)
  source_mem := Set.mem_singleton _
  genuine := genuine
  dummy := dummy
  stopProb := p
  stopProb_pos := hp0
  stopProb_lt_one := hp1
  univ_authorized := by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff, Finset.card_univ]
    exact params.threshold_lt_card

@[simp]
theorem ofShamir_prefs : (ofShamir prefs params genuine dummy p hp0 hp1).prefs = prefs := by rfl

@[simp]
theorem ofShamir_scheme :
    (ofShamir prefs params genuine dummy p hp0 hp1).scheme = shamirUniformAccessScheme params := by
  rfl

@[simp]
theorem ofShamir_source :
    (ofShamir prefs params genuine dummy p hp0 hp1).source =
      uniformOfFintype (Shamir.Randomness params) := by rfl

@[simp]
theorem ofShamir_genuine :
    (ofShamir prefs params genuine dummy p hp0 hp1).genuine = genuine := by rfl

@[simp]
theorem ofShamir_dummy : (ofShamir prefs params genuine dummy p hp0 hp1).dummy = dummy := by rfl

@[simp]
theorem ofShamir_stopProb : (ofShamir prefs params genuine dummy p hp0 hp1).stopProb = p := by rfl

end ShamirConstructor

section Semantics

variable {ι Payload Key : Type*} {Share : ι → Type*} [Fintype ι] [DecidableEq ι]
  (proto : GeometricProtocol ι Payload Key Share)

/-- Pure multi-round share-inspecting strategy of party `i`: at round `r : ℕ`, upon receiving its
round-`r` share `sh : Share i` (given no earlier abort occurred), decide whether to broadcast
(`true`) or withhold (`false`). -/
abbrev Strategy (i : ι) := ℕ → Share i → Bool

/-- Joint multi-round strategy of a coalition `C : Finset ι`: at round `r : ℕ`, all members of `C`
pool their round-`r` shares `(j : C) → Share j.1` and jointly choose each member's broadcast
action `C → Bool`. -/
abbrev CoalitionStrategy (C : Finset ι) := ℕ → ((j : C) → Share j.val) → (C → Bool)

/-- Lift an individual strategy family `τ` to a `CoalitionStrategy` where each member `j ∈ C`
depends solely on its own share. -/
def CoalitionStrategy.ofProfile (C : Finset ι) (τ : ∀ i, Strategy (Share := Share) i) :
    CoalitionStrategy (Share := Share) C :=
  fun r v j => τ j.val r (v j)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem CoalitionStrategy.ofProfile_apply (C : Finset ι)
    (τ : ∀ i, Strategy (Share := Share) i) (r : ℕ) (v : (j : C) → Share j.val) (j : C) :
    CoalitionStrategy.ofProfile C τ r v j = τ j.val r (v j) := by rfl

/-- The **honest simultaneous broadcast profile**: every party broadcasts its share in every active
round (combined with the protocol's grim-trigger abort if any party previously withheld). -/
def honestProfile : ∀ i, Strategy (Share := Share) i :=
  fun _ _ _ => true

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem honestProfile_apply (i : ι) (r : ℕ) (sh : Share i) :
    honestProfile (Share := Share) i r sh = true := by rfl

/-- Distribution of the simultaneous broadcast vector `ι → Bool` in round `r` when `payload` is
shared under `proto.source` and players run per-party strategies `σ`. -/
noncomputable def roundBroadcastDist (σ : ∀ i, Strategy (Share := Share) i)
    (r : ℕ) (payload : Payload) : PMF (ι → Bool) :=
  proto.source.map fun k j => σ j r (proto.scheme.share k payload j)

omit [DecidableEq ι] in
theorem roundBroadcastDist_eq_map (σ : ∀ i, Strategy (Share := Share) i)
    (r : ℕ) (payload : Payload) :
    proto.roundBroadcastDist σ r payload =
      proto.source.map fun k j => σ j r (proto.scheme.share k payload j) := by rfl

/-- Distribution of the simultaneous broadcast vector `ι → Bool` in round `r` when coalition `C`
pools its round-`r` shares via joint strategy `τC : CoalitionStrategy C` and all parties outside `C`
broadcast honestly (`true`). -/
noncomputable def roundCoalitionBroadcastDist (C : Finset ι)
    (τC : CoalitionStrategy (Share := Share) C) (r : ℕ) (payload : Payload) :
    PMF (ι → Bool) :=
  (proto.scheme.viewDist proto.source C payload).map fun v j =>
    if hj : j ∈ C then τC r v ⟨j, hj⟩ else true

theorem roundCoalitionBroadcastDist_ofProfile (C : Finset ι)
    (τ : ∀ i, Strategy (Share := Share) i) (r : ℕ) (payload : Payload) :
    proto.roundCoalitionBroadcastDist C (CoalitionStrategy.ofProfile C τ) r payload =
      proto.roundBroadcastDist (C.piecewise τ honestProfile) r payload := by
  simp only [roundCoalitionBroadcastDist, roundBroadcastDist, AccessScheme.viewDist,
    AccessStructure.viewDistOf, PMF.map_comp, CoalitionStrategy.ofProfile_apply]
  congr 1
  funext k j
  by_cases hj : j ∈ C <;> simp [Function.comp_apply, hj]

/-- **Cryptographic share-indistinguishability bridge for share-pooling coalitions**: when an
unauthorized coalition `C` (`¬ proto.scheme.access.authorized C`) pools its joint share view via
`τC : CoalitionStrategy C`, the induced round-`r` broadcast distribution `PMF (ι → Bool)` is
identical in genuine rounds and dummy rounds. -/
theorem roundCoalitionBroadcastDist_eq {C : Finset ι}
    (hC : ¬ proto.scheme.access.authorized C)
    (τC : CoalitionStrategy (Share := Share) C) (r : ℕ) :
    proto.roundCoalitionBroadcastDist C τC r proto.genuine =
      proto.roundCoalitionBroadcastDist C τC r proto.dummy := by
  simp only [roundCoalitionBroadcastDist,
    proto.scheme.viewDist_eq_of_not_authorized proto.source_mem hC proto.genuine proto.dummy]

/-- Specialization of `roundCoalitionBroadcastDist_eq` to per-party deviating strategies
`C.piecewise τ honestProfile`. -/
theorem roundBroadcastDist_piecewise_eq {C : Finset ι}
    (hC : ¬ proto.scheme.access.authorized C)
    (τ : ∀ i, Strategy (Share := Share) i) (r : ℕ) :
    proto.roundBroadcastDist (C.piecewise τ honestProfile) r proto.genuine =
      proto.roundBroadcastDist (C.piecewise τ honestProfile) r proto.dummy := by
  rw [← proto.roundCoalitionBroadcastDist_ofProfile, ← proto.roundCoalitionBroadcastDist_ofProfile]
  exact proto.roundCoalitionBroadcastDist_eq hC _ r

private theorem mem_support_roundCoalitionBroadcastDist {C : Finset ι}
    {τC : CoalitionStrategy (Share := Share) C} {r : ℕ} {payload : Payload} {b : ι → Bool}
    (hb : b ∈ (proto.roundCoalitionBroadcastDist C τC r payload).support) {j : ι} (hj : j ∉ C) :
    b j = true := by
  rw [roundCoalitionBroadcastDist, PMF.mem_support_map_iff] at hb
  obtain ⟨v, _, hv⟩ := hb
  simpa [hj] using (congrFun hv j).symm

/-- Set of players who reconstruct the secret when broadcast vector `b : ι → Bool` occurs in a
genuine round without coalition share-pooling: player `m` sees `insert m (broadcastSet b)`. -/
noncomputable def learnedFromVec (b : ι → Bool) : Finset ι :=
  open Classical in
  Finset.univ.filter fun m =>
    proto.scheme.access.authorized (insert m (ReconstructionGame.broadcastSet b))

@[simp]
theorem mem_learnedFromVec_iff {b : ι → Bool} {m : ι} :
    m ∈ proto.learnedFromVec b ↔
      proto.scheme.access.authorized (insert m (ReconstructionGame.broadcastSet b)) := by
  classical
  simp [learnedFromVec]

@[simp]
theorem learnedFromVec_const_true :
    proto.learnedFromVec (fun _ => true) = Finset.univ := by
  ext m
  simp [mem_learnedFromVec_iff, ReconstructionGame.broadcastSet_const_true, proto.univ_authorized]

/-- Set of players who reconstruct the secret in a genuine round when coalition `C` pools all of
its own unbroadcast shares with the publicly broadcast shares `broadcastSet b`: members `m ∈ C`
hold `C ∪ broadcastSet b`, while honest outsiders `m ∉ C` hold `insert m (broadcastSet b)`. -/
noncomputable def learnedFromCoalition (C : Finset ι) (b : ι → Bool) : Finset ι :=
  open Classical in
  Finset.univ.filter fun m =>
    proto.scheme.access.authorized
      (if m ∈ C then C ∪ ReconstructionGame.broadcastSet b
       else insert m (ReconstructionGame.broadcastSet b))

@[simp]
theorem mem_learnedFromCoalition_iff {C : Finset ι} {b : ι → Bool} {m : ι} :
    m ∈ proto.learnedFromCoalition C b ↔
      proto.scheme.access.authorized
        (if m ∈ C then C ∪ ReconstructionGame.broadcastSet b
         else insert m (ReconstructionGame.broadcastSet b)) := by
  classical
  simp [learnedFromCoalition]

@[simp]
theorem learnedFromCoalition_const_true (C : Finset ι) :
    proto.learnedFromCoalition C (fun _ => true) = Finset.univ := by
  ext m
  simp only [mem_learnedFromCoalition_iff, ReconstructionGame.broadcastSet_const_true,
    Finset.mem_univ, iff_true]
  split_ifs <;> simp [proto.univ_authorized]

@[simp]
theorem learnedFromCoalition_singleton (i : ι) (b : ι → Bool) :
    proto.learnedFromCoalition {i} b = proto.learnedFromVec b := by
  ext m
  by_cases hmi : m = i
  · subst hmi
    simp [Finset.singleton_union]
  · simp [hmi]

private theorem outcomeUtility_learnedFromVec_le_coalition {C : Finset ι} {h₀ : ι}
    (hh₀C : h₀ ∉ C) {b : ι → Bool} (hh₀B : h₀ ∈ ReconstructionGame.broadcastSet b)
    {i : ι} (hiC : i ∈ C) :
    proto.prefs.outcomeUtility (proto.learnedFromVec b) i ≤
      proto.prefs.outcomeUtility (proto.learnedFromCoalition C b) i := by
  by_cases hB : proto.scheme.access.authorized (ReconstructionGame.broadcastSet b)
  · have hLv : proto.learnedFromVec b = Finset.univ := Finset.eq_univ_iff_forall.mpr fun m =>
      (mem_learnedFromVec_iff ..).mpr (proto.scheme.access.mono (Finset.subset_insert m _) hB)
    have hLc : proto.learnedFromCoalition C b = Finset.univ := Finset.eq_univ_iff_forall.mpr
      fun m => (mem_learnedFromCoalition_iff ..).mpr <| by
        split_ifs
        exacts [proto.scheme.access.mono Finset.subset_union_right hB,
          proto.scheme.access.mono (Finset.subset_insert m _) hB]
    rw [hLv, hLc]
  · have hne : proto.learnedFromCoalition C b ≠ Finset.univ := fun h =>
      hB <| by
        simpa only [mem_learnedFromCoalition_iff, hh₀C, ↓reduceIte,
          Finset.insert_eq_of_mem hh₀B] using (Finset.eq_univ_iff_forall.mp h h₀)
    by_cases hiV : i ∈ proto.learnedFromVec b
    · have hiC' : i ∈ proto.learnedFromCoalition C b := (mem_learnedFromCoalition_iff ..).mpr <| by
        rw [ite_eq_left hiC]
        exact proto.scheme.access.mono
          (Finset.insert_subset (Finset.subset_union_left hiC) Finset.subset_union_right)
          ((mem_learnedFromVec_iff ..).mp hiV)
      rw [proto.prefs.outcomeUtility_of_mem_of_ne_univ hiC' hne]
      exact proto.prefs.outcomeUtility_le_uPlus _ i
    · rw [proto.prefs.outcomeUtility_of_not_mem hiV]
      exact proto.prefs.uMinus_le_outcomeUtility _ i

/-- Probability that all players broadcast in dummy round `r` under per-party strategies `σ`. -/
noncomputable def roundContinueProb (σ : ∀ i, Strategy (Share := Share) i) (r : ℕ) : ℝ :=
  (proto.roundBroadcastDist σ r proto.dummy (fun _ => true)).toReal

omit [DecidableEq ι] in
theorem roundContinueProb_eq (σ : ∀ i, Strategy (Share := Share) i) (r : ℕ) :
    proto.roundContinueProb σ r =
      (proto.roundBroadcastDist σ r proto.dummy (fun _ => true)).toReal := by rfl

/-- Probability that all players broadcast in dummy round `r` under coalition strategy `τC` against
honest outsiders. -/
noncomputable def coalitionContinueProb (C : Finset ι)
    (τC : CoalitionStrategy (Share := Share) C) (r : ℕ) : ℝ :=
  (proto.roundCoalitionBroadcastDist C τC r proto.dummy (fun _ => true)).toReal

@[simp]
theorem coalitionContinueProb_ofProfile (C : Finset ι)
    (τ : ∀ i, Strategy (Share := Share) i) (r : ℕ) :
    proto.coalitionContinueProb C (CoalitionStrategy.ofProfile C τ) r =
      proto.roundContinueProb (C.piecewise τ honestProfile) r := by
  simp only [coalitionContinueProb, roundContinueProb, roundCoalitionBroadcastDist_ofProfile]

/-- Expected payoff of player `i` conditioned on round `r` being the genuine round under per-party
strategies `σ`. -/
noncomputable def genuineStagePayoff (σ : ∀ i, Strategy (Share := Share) i)
    (r : ℕ) (i : ι) : ℝ :=
  ∑ b : ι → Bool, (proto.roundBroadcastDist σ r proto.genuine b).toReal *
    proto.prefs.outcomeUtility (proto.learnedFromVec b) i

/-- Expected payoff of player `i` conditioned on round `r` being the genuine round under joint
share-pooling coalition strategy `τC` (with pooled reconstruction `learnedFromCoalition C`). -/
noncomputable def coalitionGenuineStagePayoff (C : Finset ι)
    (τC : CoalitionStrategy (Share := Share) C) (r : ℕ) (i : ι) : ℝ :=
  ∑ b : ι → Bool, (proto.roundCoalitionBroadcastDist C τC r proto.genuine b).toReal *
    proto.prefs.outcomeUtility (proto.learnedFromCoalition C b) i

private noncomputable def evalHorizon (dGen dDum : ℕ → PMF (ι → Bool))
    (L : (ι → Bool) → Finset ι) (i : ι) : ℝ :=
  let q : ℕ → ℝ := fun r => 1 - (dDum r (fun _ => true)).toReal
  ∑' r : ℕ, reachProb proto.stopProb q r *
    (proto.stopProb *
        (∑ b : ι → Bool, (dGen r b).toReal * proto.prefs.outcomeUtility (L b) i) +
      (1 - proto.stopProb) * q r * proto.prefs.uMinus)

/-- Full infinite-horizon strategic game of `proto` over per-party share-inspecting strategies. -/
noncomputable def toPayoffGame : PayoffGame ι (Strategy (Share := Share)) where
  payoff i σ := proto.evalHorizon
    (fun r => proto.roundBroadcastDist σ r proto.genuine)
    (fun r => proto.roundBroadcastDist σ r proto.dummy)
    proto.learnedFromVec i

theorem toPayoffGame_payoff (σ : ∀ i, Strategy (Share := Share) i) (i : ι) :
    proto.toPayoffGame.payoff i σ =
      ∑' r : ℕ,
        reachProb proto.stopProb (fun m => 1 - proto.roundContinueProb σ m) r *
          (proto.stopProb * proto.genuineStagePayoff σ r i +
            (1 - proto.stopProb) * (1 - proto.roundContinueProb σ r) * proto.prefs.uMinus) := by
  rfl

/-- Infinite-horizon expected payoff of player `i` when coalition `C` pools its round-`r` shares via
`τC : CoalitionStrategy C`, outsiders play `honestProfile`, and `C` pools unbroadcast shares in the
genuine round (`learnedFromCoalition C`). -/
noncomputable def coalitionPayoff (C : Finset ι)
    (τC : CoalitionStrategy (Share := Share) C) (i : ι) : ℝ :=
  proto.evalHorizon
    (fun r => proto.roundCoalitionBroadcastDist C τC r proto.genuine)
    (fun r => proto.roundCoalitionBroadcastDist C τC r proto.dummy)
    (proto.learnedFromCoalition C) i

theorem coalitionPayoff_eq (C : Finset ι)
    (τC : CoalitionStrategy (Share := Share) C) (i : ι) :
    proto.coalitionPayoff C τC i =
      ∑' r : ℕ,
        reachProb proto.stopProb (fun m => 1 - proto.coalitionContinueProb C τC m) r *
          (proto.stopProb * proto.coalitionGenuineStagePayoff C τC r i +
            (1 - proto.stopProb) * (1 - proto.coalitionContinueProb C τC r) *
              proto.prefs.uMinus) := by rfl

/-- `honestProfile` is **jointly coalition-proof up to size `k`** (`k`-resilient against
share-pooling coalitions; [AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Theorem 8.9's `k < n`
regime) if no coalition `C` of cardinality at most `k` can strictly increase any member's expected
utility using any joint `CoalitionStrategy C` with pooled reconstruction
`learnedFromCoalition C`. -/
@[expose] def IsJointCoalitionProofUpTo (k : ℕ) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k → ∀ (τC : CoalitionStrategy (Share := Share) C), ∀ i ∈ C,
    proto.coalitionPayoff C τC i ≤ proto.toPayoffGame.payoff i honestProfile

omit [Fintype ι] [DecidableEq ι] in
private theorem continueProb_bounds (d : PMF (ι → Bool)) :
    0 ≤ 1 - (d (fun _ => true)).toReal ∧ 1 - (d (fun _ => true)).toReal ≤ 1 :=
  ⟨sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)),
    sub_le_self 1 ENNReal.toReal_nonneg⟩

/-- Under `honestProfile`, every player achieves exact expected utility `uAll`. -/
@[simp]
theorem payoff_honestProfile (i : ι) :
    proto.toPayoffGame.payoff i honestProfile = proto.prefs.uAll := by
  have hdist (r) (payload) :
      proto.roundBroadcastDist honestProfile r payload = PMF.pure (fun _ => true) :=
    PMF.map_const proto.source _
  rw [toPayoffGame_payoff]
  simp only [roundContinueProb, genuineStagePayoff, hdist, PMF.pure_apply, apply_ite ENNReal.toReal,
    ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero, sub_self, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, learnedFromVec_const_true,
    SecretSharingPrefs.outcomeUtility_univ, mul_zero, add_zero]
  simpa only [geometricExpectedUtility, sub_zero, one_mul, zero_mul, add_zero] using
    geometricExpectedUtility_zero proto.prefs proto.stopProb_pos proto.stopProb_lt_one.le

private theorem stage_le_of_eq (d : PMF (ι → Bool)) {L : (ι → Bool) → Finset ι}
    (hL : L (fun _ => true) = Finset.univ) (i : ι) :
    ∑ b : ι → Bool, (d b).toReal * proto.prefs.outcomeUtility (L b) i ≤
      (d (fun _ => true)).toReal * proto.prefs.uAll +
        (1 - (d (fun _ => true)).toReal) * proto.prefs.uPlus := by
  have hle : ∑ b : ι → Bool, (d b).toReal * proto.prefs.outcomeUtility (L b) i ≤
      ∑ b : ι → Bool, (d b).toReal *
        (proto.prefs.uPlus + if b = (fun _ => true) then proto.prefs.uAll - proto.prefs.uPlus
          else 0) :=
    sum_toReal_mul_mono_support d fun b _ => by
      split_ifs with hb
      · subst hb
        rw [hL, SecretSharingPrefs.outcomeUtility_univ]
        linarith
      · simpa using proto.prefs.outcomeUtility_le_uPlus (L b) i
  refine hle.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem summable_evalHorizon (dGen dDum : ℕ → PMF (ι → Bool))
    (L : (ι → Bool) → Finset ι) (i : ι) :
    let q : ℕ → ℝ := fun r => 1 - (dDum r (fun _ => true)).toReal
    Summable fun r => reachProb proto.stopProb q r *
      (proto.stopProb *
          (∑ b : ι → Bool, (dGen r b).toReal * proto.prefs.outcomeUtility (L b) i) +
        (1 - proto.stopProb) * q r * proto.prefs.uMinus) := by
  intro q
  let B : ℝ := max |proto.prefs.uPlus| |proto.prefs.uMinus|
  have hgen (r) :
      |∑ b : ι → Bool, (dGen r b).toReal * proto.prefs.outcomeUtility (L b) i| ≤ B :=
    abs_sum_toReal_mul_le_of_support (dGen r) fun b _ => abs_le.mpr
      ⟨by linarith [proto.prefs.uMinus_le_outcomeUtility (L b) i, neg_abs_le proto.prefs.uMinus,
          le_max_right |proto.prefs.uPlus| |proto.prefs.uMinus|],
        by linarith [proto.prefs.outcomeUtility_le_uPlus (L b) i, le_abs_self proto.prefs.uPlus,
          le_max_left |proto.prefs.uPlus| |proto.prefs.uMinus|]⟩
  refine Summable.of_norm_bounded ((summable_reachProb proto.stopProb_pos proto.stopProb_lt_one.le
    (fun r => (continueProb_bounds (dDum r)).1)
    (fun r => (continueProb_bounds (dDum r)).2)).mul_right B) fun r => ?_
  have hr := reachProb_nonneg proto.stopProb_lt_one.le (fun m => (continueProb_bounds (dDum m)).2) r
  have hq0 := (continueProb_bounds (dDum r)).1
  have hq_mul : (1 - proto.stopProb) * q r ≤ 1 - proto.stopProb :=
    mul_le_of_le_one_right (by linarith [proto.stopProb_lt_one]) (continueProb_bounds (dDum r)).2
  have hq_nn : 0 ≤ (1 - proto.stopProb) * q r :=
    mul_nonneg (sub_nonneg.mpr proto.stopProb_lt_one.le) hq0
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hr
  rw [abs_mul, abs_of_pos proto.stopProb_pos, abs_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr proto.stopProb_lt_one.le), abs_of_nonneg hq0]
  nlinarith [hgen r, le_max_right |proto.prefs.uPlus| |proto.prefs.uMinus|, hq_mul, hq_nn,
    abs_nonneg proto.prefs.uMinus, proto.stopProb_pos]

private theorem evalHorizon_le_geometricExpectedUtility {d : ℕ → PMF (ι → Bool)}
    {L : (ι → Bool) → Finset ι} (hL : L (fun _ => true) = Finset.univ) (i : ι) :
    proto.evalHorizon d d L i ≤
      geometricExpectedUtility proto.prefs proto.stopProb
        (fun r => 1 - (d r (fun _ => true)).toReal) := by
  refine (proto.summable_evalHorizon d d L i).tsum_le_tsum (fun r => ?_)
    (hasSum_geometricExpectedUtility proto.prefs proto.stopProb_pos proto.stopProb_lt_one.le
      (fun r => (continueProb_bounds (d r)).1) (fun r => (continueProb_bounds (d r)).2)).summable
  refine mul_le_mul_of_nonneg_left ?_
    (reachProb_nonneg proto.stopProb_lt_one.le (fun m => (continueProb_bounds (d m)).2) r)
  nlinarith [proto.stage_le_of_eq (d r) hL i, proto.stopProb_pos]

private theorem evalHorizon_le_of_learned_le {dGen dDum : ℕ → PMF (ι → Bool)}
    {L₁ L₂ : (ι → Bool) → Finset ι} {i : ι}
    (hL : ∀ r, ∀ b ∈ (dGen r).support,
      proto.prefs.outcomeUtility (L₁ b) i ≤ proto.prefs.outcomeUtility (L₂ b) i) :
    proto.evalHorizon dGen dDum L₁ i ≤ proto.evalHorizon dGen dDum L₂ i :=
  (proto.summable_evalHorizon dGen dDum L₁ i).tsum_le_tsum
    (fun r => mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (sum_toReal_mul_mono_support (dGen r) (hL r))
        proto.stopProb_pos.le) le_rfl)
      (reachProb_nonneg proto.stopProb_lt_one.le (fun m => (continueProb_bounds (dDum m)).2) r))
    (proto.summable_evalHorizon dGen dDum L₂ i)

/-- Upper bound on a deviating unauthorized coalition's infinite-horizon payoff under joint
share-pooling strategies `τC : CoalitionStrategy C` by `geometricExpectedUtility`. -/
theorem payoff_coalition_le_geometricExpectedUtility {C : Finset ι}
    (hC : ¬ proto.scheme.access.authorized C)
    (τC : CoalitionStrategy (Share := Share) C) (i : ι) :
    proto.coalitionPayoff C τC i ≤
      geometricExpectedUtility proto.prefs proto.stopProb
        (fun r => 1 - proto.coalitionContinueProb C τC r) := by
  unfold coalitionPayoff coalitionContinueProb
  simp_rw [proto.roundCoalitionBroadcastDist_eq hC τC]
  exact proto.evalHorizon_le_geometricExpectedUtility (proto.learnedFromCoalition_const_true C) i

/-- Upper bound on a deviating unauthorized coalition's infinite-horizon payoff under per-party
strategies `C.piecewise τ honestProfile` by `geometricExpectedUtility`. -/
theorem payoff_piecewise_le_geometricExpectedUtility {C : Finset ι}
    (hC : ¬ proto.scheme.access.authorized C)
    (τ : ∀ i, Strategy (Share := Share) i) (i : ι) :
    proto.toPayoffGame.payoff i (C.piecewise τ honestProfile) ≤
      geometricExpectedUtility proto.prefs proto.stopProb
        (fun r => 1 - proto.roundContinueProb (C.piecewise τ honestProfile) r) := by
  unfold toPayoffGame roundContinueProb
  dsimp only
  simp_rw [proto.roundBroadcastDist_piecewise_eq hC τ]
  exact proto.evalHorizon_le_geometricExpectedUtility proto.learnedFromVec_const_true i

/-- **Joint coalition strategies subsume independent per-party deviations**: for any coalition
`C ≠ Finset.univ` (`∃ h₀ ∉ C`), any per-party deviation `τ` yields member `i ∈ C` at most the
pooled coalition payoff `coalitionPayoff C (CoalitionStrategy.ofProfile C τ) i`. -/
theorem payoff_piecewise_le_coalitionPayoff {C : Finset ι} (hC : C ≠ Finset.univ)
    (τ : ∀ i, Strategy (Share := Share) i) {i : ι} (hi : i ∈ C) :
    proto.toPayoffGame.payoff i (C.piecewise τ honestProfile) ≤
      proto.coalitionPayoff C (CoalitionStrategy.ofProfile C τ) i := by
  obtain ⟨h₀, hh₀C⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hC)
  unfold toPayoffGame coalitionPayoff
  dsimp only
  simp_rw [← proto.roundCoalitionBroadcastDist_ofProfile C τ]
  exact proto.evalHorizon_le_of_learned_le fun r b hb =>
    proto.outcomeUtility_learnedFromVec_le_coalition hh₀C
      (ReconstructionGame.mem_broadcastSet_iff.mpr
        (proto.mem_support_roundCoalitionBroadcastDist hb hh₀C)) hi

omit [DecidableEq ι] in
private theorem geometricExpectedUtility_le_uAll
    (hp : proto.stopProb ≤ proto.prefs.criticalStoppingProb) (d : ℕ → PMF (ι → Bool)) :
    geometricExpectedUtility proto.prefs proto.stopProb
        (fun r => 1 - (d r (fun _ => true)).toReal) ≤ proto.prefs.uAll := by
  have hgap := uAll_sub_geometricExpectedUtility proto.prefs proto.stopProb_pos
    proto.stopProb_lt_one.le (fun r => (continueProb_bounds (d r)).1)
    (fun r => (continueProb_bounds (d r)).2)
  have htsum_nn : 0 ≤ ∑' r : ℕ,
      reachProb proto.stopProb (fun m => 1 - (d m (fun _ => true)).toReal) r *
        (1 - (d r (fun _ => true)).toReal) :=
    tsum_nonneg fun r => mul_nonneg (reachProb_nonneg proto.stopProb_lt_one.le
      (fun m => (continueProb_bounds (d m)).2) r) (continueProb_bounds (d r)).1
  nlinarith [proto.prefs.temptation_le_uAll_iff.mpr hp]

/-- **Cryptographic Geometric-Termination Coalition Resilience for Share-Pooling Coalitions**
([HalpernTeague2004]; [AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2(b) and
Theorem 8.9's `k < n` utility-dependent regime): when `stopProb ≤ prefs.criticalStoppingProb`, no
unauthorized coalition `C` (`¬ scheme.access.authorized C`) can increase any player's expected
utility above `uAll` by any joint multi-round share-inspecting deviation `CoalitionStrategy C` even
when pooling all coalition shares under `learnedFromCoalition`. -/
theorem honestProfile_isJointCoalitionProof
    (hp : proto.stopProb ≤ proto.prefs.criticalStoppingProb)
    {C : Finset ι} (hC : ¬ proto.scheme.access.authorized C)
    (τC : CoalitionStrategy (Share := Share) C) (i : ι) :
    proto.coalitionPayoff C τC i ≤ proto.toPayoffGame.payoff i honestProfile := by
  rw [proto.payoff_honestProfile i]
  exact (proto.payoff_coalition_le_geometricExpectedUtility hC τC i).trans
    (proto.geometricExpectedUtility_le_uAll hp _)

/-- **`(t - 1)`-coalitional resilience against share-pooling coalitions**
([AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Theorem 8.9's `k < n` regime): when
`proto.scheme` has threshold `t` (`1 ≤ t`) and `stopProb ≤ criticalStoppingProb`, `honestProfile`
is jointly coalition-proof against all share-pooling coalitions of size at most `t - 1`.
Unlike `[DodisRabin2007]`, Theorem 8.9, survival of iterated deletion of weakly dominated
strategies (`IDoWDS`) on multi-round `GeometricProtocol` is not claimed here (only stage-game
`IDoWDS` uniqueness is formalized in `ReconstructionGame.idowdsIter_geometricStageGame_one`). -/
theorem honestProfile_isJointCoalitionProofUpTo {t : ℕ} (ht : 1 ≤ t)
    (hacc : proto.scheme.access = AccessStructure.threshold ι t)
    (hp : proto.stopProb ≤ proto.prefs.criticalStoppingProb) :
    proto.IsJointCoalitionProofUpTo (t - 1) := fun C hC τC i _ =>
  proto.honestProfile_isJointCoalitionProof hp (by
    rw [hacc, AccessStructure.threshold_authorized_iff]
    omega) τC i

/-- Joint coalition-proofness up to `k < Fintype.card ι` implies `PayoffGame.IsCoalitionProofUpTo`
against independent per-party deviations. -/
theorem IsJointCoalitionProofUpTo.toPayoffGame {proto : GeometricProtocol ι Payload Key Share}
    {k : ℕ} (h : proto.IsJointCoalitionProofUpTo k) (hk : k < Fintype.card ι) :
    proto.toPayoffGame.IsCoalitionProofUpTo k honestProfile := fun C hC τ ⟨_, i, hiC, hlt⟩ =>
  ((proto.payoff_piecewise_le_coalitionPayoff (fun heq => by
    rw [heq, Finset.card_univ] at hC
    omega) τ hiC).trans (h C hC (CoalitionStrategy.ofProfile C τ) i hiC)).not_gt hlt

/-- **Theorem 2 (Cryptographic Geometric-Termination Coalition Resilience)**: when
`stopProb ≤ prefs.criticalStoppingProb`, no unauthorized coalition `C`
(`¬ scheme.access.authorized C`) can increase any player's expected utility above `uAll` by any
per-party multi-round share-inspecting deviation. -/
theorem honestProfile_isCoalitionProof (hp : proto.stopProb ≤ proto.prefs.criticalStoppingProb)
    {C : Finset ι} (hC : ¬ proto.scheme.access.authorized C)
    (τ : ∀ i, Strategy (Share := Share) i) (i : ι) :
    proto.toPayoffGame.payoff i (C.piecewise τ honestProfile) ≤
      proto.toPayoffGame.payoff i honestProfile := by
  rw [proto.payoff_honestProfile i]
  exact (proto.payoff_piecewise_le_geometricExpectedUtility hC τ i).trans
    (proto.geometricExpectedUtility_le_uAll hp _)

/-- **`(t - 1)`-coalitional resilience (`IsCoalitionProofUpTo (t - 1)`) for `(t, n)` threshold
schemes**: corollary of `honestProfile_isJointCoalitionProofUpTo`. -/
theorem honestProfile_isCoalitionProofUpTo {t : ℕ} (ht : 1 ≤ t)
    (hacc : proto.scheme.access = AccessStructure.threshold ι t)
    (hp : proto.stopProb ≤ proto.prefs.criticalStoppingProb) :
    proto.toPayoffGame.IsCoalitionProofUpTo (t - 1) honestProfile := by
  have ht_le : t ≤ Fintype.card ι := by
    simpa only [hacc, AccessStructure.threshold_authorized_iff, Finset.card_univ] using
      proto.univ_authorized
  exact (proto.honestProfile_isJointCoalitionProofUpTo ht hacc hp).toPayoffGame (by omega)

/-- Exact expected payoff of coalition member `i ∈ C` when a nonempty proper coalition `C` whose
complement `Finset.univ \ C` is unauthorized withholds unconditionally in round `0` (`fun _ _ _ =>
false`): `C` learns exclusively in genuine round `0` (`stopProb * uPlus + (1 - stopProb) * uMinus`).
-/
theorem coalitionPayoff_const_false {C : Finset ι} (hC_ne : C.Nonempty) (hC_univ : C ≠ Finset.univ)
    (hOut : ¬ proto.scheme.access.authorized (Finset.univ \ C)) {i : ι} (hi : i ∈ C) :
    proto.coalitionPayoff C (fun _ _ _ => false) i =
      proto.stopProb * proto.prefs.uPlus + (1 - proto.stopProb) * proto.prefs.uMinus := by
  let bC : ι → Bool := fun j => decide (j ∉ C)
  have hdist (r) (payload) :
      proto.roundCoalitionBroadcastDist C (fun _ _ _ => false) r payload = PMF.pure bC := by
    rw [roundCoalitionBroadcastDist]
    convert PMF.map_const _ bC
    split_ifs with hj <;> simp [bC, hj]
  have hbC_ne : bC ≠ (fun _ => true) :=
    let ⟨j₀, hj₀⟩ := hC_ne
    fun h => by simpa [bC, hj₀] using congrFun h j₀
  have hL : proto.learnedFromCoalition C bC = C := by
    have hB : ReconstructionGame.broadcastSet bC = Finset.univ \ C := by
      ext j
      simp [bC]
    ext m
    rw [mem_learnedFromCoalition_iff, hB]
    by_cases hm : m ∈ C
    · simp [hm, Finset.union_sdiff_of_subset (Finset.subset_univ C), proto.univ_authorized]
    · simp [hm, Finset.insert_eq_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩), hOut]
  rw [coalitionPayoff_eq, tsum_eq_single 0]
  · simp [coalitionContinueProb, coalitionGenuineStagePayoff, hdist, PMF.pure_apply,
      apply_ite ENNReal.toReal, hbC_ne.symm, hL,
      proto.prefs.outcomeUtility_of_mem_of_ne_univ hi hC_univ]
  · rintro (_ | m) hr
    · exact absurd rfl hr
    · simp [reachProb_succ, coalitionContinueProb, hdist, PMF.pure_apply, hbC_ne.symm]

/-- **Sharp no-honest-majority threshold characterization** ([AbrahamDolevGonenHalpern2006];
[DodisRabin2007]): in any `(t, n)` threshold scheme with `1 ≤ t` in the no-honest-majority regime
`Fintype.card ι < 2 * t - 1`, `honestProfile` is `(t - 1)`-coalitionally resilient against
share-pooling coalitions if and only if `stopProb ≤ prefs.criticalStoppingProb`. -/
theorem honestProfile_isJointCoalitionProofUpTo_iff {t : ℕ} (ht : 1 ≤ t)
    (hno_maj : Fintype.card ι < 2 * t - 1)
    (hacc : proto.scheme.access = AccessStructure.threshold ι t) :
    proto.IsJointCoalitionProofUpTo (t - 1) ↔
      proto.stopProb ≤ proto.prefs.criticalStoppingProb := by
  refine ⟨fun h => ?_, proto.honestProfile_isJointCoalitionProofUpTo ht hacc⟩
  have ht_le : t ≤ Fintype.card ι := by
    simpa only [hacc, AccessStructure.threshold_authorized_iff, Finset.card_univ] using
      proto.univ_authorized
  obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by
    rw [Finset.card_univ]
    omega : t - 1 ≤ (Finset.univ : Finset ι).card)
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨i, hi⟩ := hC_ne
  have hle := h C (by omega) (fun _ _ _ => false) i hi
  rw [proto.payoff_honestProfile i, proto.coalitionPayoff_const_false hC_ne
    (fun heq => by
      rw [heq, Finset.card_univ] at hCcard
      omega)
    (by
      rw [hacc, AccessStructure.threshold_authorized_iff, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ]
      omega) hi] at hle
  exact proto.prefs.temptation_le_uAll_iff.mp hle

/-- **Strict optimality of `honestProfile` for `stopProb < criticalStoppingProb`**: if singleton
`{i}` is unauthorized and player `i` deviates to any share-inspecting strategy `σ_i` that withholds
with positive probability in at least one round, player `i`'s expected utility is strictly less
than `uAll`. -/
theorem payoff_lt_uAll_of_withholdProb_pos
    (hp : proto.stopProb < proto.prefs.criticalStoppingProb)
    {i : ι} (hi : ¬ proto.scheme.access.authorized {i})
    {σ_i : Strategy (Share := Share) i}
    (hwithhold : ∃ r : ℕ,
      0 < 1 - proto.roundContinueProb (Function.update honestProfile i σ_i) r) :
    proto.toPayoffGame.payoff i (Function.update honestProfile i σ_i) <
      proto.toPayoffGame.payoff i honestProfile := by
  classical
  rw [proto.payoff_honestProfile i]
  set σ := Function.update honestProfile i σ_i
  set q : ℕ → ℝ := fun r => 1 - proto.roundContinueProb σ r
  have hq0 (r) : 0 ≤ q r := (continueProb_bounds _).1
  have hq1 (r) : q r ≤ 1 := (continueProb_bounds _).2
  have hreach_pos : 0 < reachProb proto.stopProb q (Nat.find hwithhold) :=
    Finset.prod_pos fun m hm => by
      have hm0 : q m = 0 := by linarith [Nat.find_min hwithhold (Finset.mem_range.mp hm), hq0 m]
      rw [hm0]
      linarith [proto.stopProb_lt_one]
  have htsum_pos : 0 < ∑' r : ℕ, reachProb proto.stopProb q r * q r :=
    (summable_reachProb_mul_q proto.stopProb_pos proto.stopProb_lt_one.le hq0 hq1).tsum_pos
      (fun r => mul_nonneg (reachProb_nonneg proto.stopProb_lt_one.le hq1 r) (hq0 r))
      (Nat.find hwithhold) (mul_pos hreach_pos (Nat.find_spec hwithhold))
  have hgap := uAll_sub_geometricExpectedUtility proto.prefs proto.stopProb_pos
    proto.stopProb_lt_one.le hq0 hq1
  have hle_geom : proto.toPayoffGame.payoff i σ ≤
      geometricExpectedUtility proto.prefs proto.stopProb q := by
    simpa only [σ, q, Finset.piecewise_singleton, Function.update_self] using
      proto.payoff_piecewise_le_geometricExpectedUtility hi σ i
  nlinarith [proto.prefs.temptation_lt_uAll_iff.mpr hp]

/-- **Exact Nash equilibrium characterization for `n`-out-of-`n` geometric protocol**: when
`proto.scheme.access = AccessStructure.all ι` and `2 ≤ Fintype.card ι`, `honestProfile` is a pure
Nash equilibrium of `proto.toPayoffGame` if and only if `stopProb ≤ prefs.criticalStoppingProb`
(and is `(n - 1)`-coalitionally resilient when that bound holds). -/
theorem honestProfile_isPureNash_iff
    (hall_acc : proto.scheme.access = AccessStructure.all ι) (hcard : 2 ≤ Fintype.card ι) :
    proto.toPayoffGame.IsPureNash honestProfile ↔
      proto.stopProb ≤ proto.prefs.criticalStoppingProb := by
  refine ⟨fun hnash => ?_, fun hp =>
    (proto.honestProfile_isCoalitionProofUpTo (by omega)
      (hall_acc.trans AccessStructure.all_eq_threshold) hp).isPureNash (by omega)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hpay_eq :
      proto.toPayoffGame.payoff i (Function.update honestProfile i fun _ _ => false) =
        proto.coalitionPayoff {i} (fun _ _ _ => false) i := by
    rw [← Finset.piecewise_singleton (f := fun _ _ _ => false)]
    unfold toPayoffGame coalitionPayoff
    simp_rw [← proto.roundCoalitionBroadcastDist_ofProfile {i} (fun _ _ _ => false),
      funext (proto.learnedFromCoalition_singleton i)]
    rfl
  have hle := hnash i fun _ _ => false
  rw [proto.payoff_honestProfile i, hpay_eq,
    proto.coalitionPayoff_const_false (Finset.singleton_nonempty i)
      (ne_of_apply_ne Finset.card (by
        rw [Finset.card_singleton, Finset.card_univ]
        omega))
      (by
        rw [hall_acc, AccessStructure.all_authorized_iff]
        exact fun h => (Finset.mem_sdiff.mp (h i)).2 (Finset.mem_singleton_self i))
      (Finset.mem_singleton_self i)] at hle
  exact proto.prefs.temptation_le_uAll_iff.mp hle

end Semantics

section ShamirResilience

variable {F ι : Type*} [Field F] [Fintype F] [Nonempty F] [Fintype ι] [DecidableEq ι]
  (prefs : SecretSharingPrefs) (params : Shamir.Params F ι) (genuine dummy : F)
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- In `GeometricProtocol.ofShamir`, when `p ≤ prefs.criticalStoppingProb`, `honestProfile` is
jointly coalition-proof up to Shamir polynomial degree `params.threshold` (`(t - 1)`-resilient
against share-pooling coalitions for `t = params.threshold + 1`). -/
theorem ofShamir_honestProfile_isJointCoalitionProofUpTo (hp : p ≤ prefs.criticalStoppingProb) :
    (ofShamir prefs params genuine dummy p hp0 hp1).IsJointCoalitionProofUpTo params.threshold :=
  (ofShamir prefs params genuine dummy p hp0 hp1).honestProfile_isJointCoalitionProofUpTo
    (Nat.succ_le_succ (Nat.zero_le _)) rfl hp

/-- In `GeometricProtocol.ofShamir`, when `p ≤ prefs.criticalStoppingProb`, `honestProfile` is
coalition-proof up to Shamir polynomial degree `params.threshold` (`(t - 1)`-resilient for
`t = params.threshold + 1`). -/
theorem ofShamir_honestProfile_isCoalitionProofUpTo (hp : p ≤ prefs.criticalStoppingProb) :
    (ofShamir prefs params genuine dummy p hp0 hp1).toPayoffGame.IsCoalitionProofUpTo
      params.threshold honestProfile :=
  (ofShamir_honestProfile_isJointCoalitionProofUpTo
    prefs params genuine dummy p hp0 hp1 hp).toPayoffGame params.threshold_lt_card

end ShamirResilience

end GeometricProtocol

end Cslib.GameTheory.RationalCrypto
