/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Protocols.Threshold.ShareMap
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

/-!
# Threshold signatures

Formalizes threshold signature schemes `(G, S, V, C)` and their security and reliability notions
following [BonehShoup2023], Version 0.6, Chapter 22 (Definitions 22.3--22.7, 22.25 and
Attack Games 22.1--22.2, 22.9): correctness, static-corruption unforgeability (per-party
unqueried-message and gap-secure threshold-quota freshness), accurate blaming, consistency,
robustness, and an original iterative culprit-eliminating combiner.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.Signature.CombineResult`: output of threshold combination
  (either a combined signature or a set of blamed parties).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme`: a threshold signature scheme
  `(threshold, keyGen, signShare, verify, combine)` with separate verification key `VK` and combiner
  public key `PKC` over a fixed finite party type `Party` (Definition 22.3, printed p. 930 /
  PDF p. 944, fixing `(Party, threshold)`).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Correct`: valid honest shares on any subset of
  size at least `t` combine to a verifying signature (Definition 22.3, p. 930, generalized from
  `|J| = t` to `|J| ≥ t`).
* `Cslib.Crypto.Protocols.Threshold.Signature.StaticForger`,
  `Cslib.Crypto.Protocols.Threshold.Signature.eufCmaExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.StaticEUFCMA`: static-corruption unqueried-message
  unforgeability using a per-party `(i, m)` oracle and `corrupt.card < threshold` (related to
  Attack Game 22.1 and Definition 22.4, §22.2.3, printed p. 935 / PDF p. 949, which use an
  all-`N`-shares message oracle, `|L| = t - 1`, and adversary-chosen `(N, t)`).
* `Cslib.Crypto.Protocols.Threshold.Signature.thresholdEufCmaExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.ThresholdStaticEUFCMA`: gap-secure threshold
  unforgeability under threshold-quota freshness `|L ∪ Map[m]| < t` ([BonehShoup2023],
  Version 0.6, §22.6.1, Attack Game 22.9 and Definition 22.25, printed pp. 988--989 / PDF
  pp. 1002--1003, with fixed `(Party, threshold)`).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.AccurateBlaming`: blaming on `≥ t` submitted
  shares always outputs a nonempty subset of submitted parties whose submitted shares lie outside
  the support of `signShare` (Definition 22.5, printed p. 936 / PDF p. 950, generalized from
  `|J| = t` to `|J| ≥ t`).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.consistencyExperiment`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Consistent`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.ExactConsistent`: consistency game and
  computational/exact consistency notions (Attack Game 22.2 and Definition 22.6, printed
  pp. 936--937 / PDF pp. 950--951, generalized from `|J| = t` to `|J| ≥ t`).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.Robust`: threshold robustness defined as
  accurate blaming together with computational consistency (Definition 22.7, printed p. 937 / PDF
  p. 951).
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.robustCombine`: original iterative
  culprit-eliminating combiner (not part of [BonehShoup2023]).

## Main results

* `Cslib.Crypto.Protocols.Threshold.Signature.succProbability_eufCmaExperiment_le_threshold`,
  `Cslib.Crypto.Protocols.Threshold.Signature.StaticEUFCMA.of_thresholdGame`,
  `Cslib.Crypto.Protocols.Threshold.Signature.eval_eufCmaExperiment_eq_threshold_of_maxCorrupt`:
  gap-secure threshold unforgeability (`ThresholdStaticEUFCMA`) implies unqueried-message
  unforgeability (`StaticEUFCMA`), and the two games induce equal distributions under maximal
  (`t - 1`) static corruption.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.ExactConsistent.consistent`,
  `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.correct_of_accurateBlaming_of_exactConsistent`:
  exact consistency implies computational consistency, and accurate blaming plus exact consistency
  imply `Scheme.Correct`.
* `Cslib.Crypto.Protocols.Threshold.Signature.Scheme.robustCombine_eq_signature`:
  original operational consequence showing that accurate blaming plus exact consistency guarantee
  that `Scheme.robustCombine` terminates with a verified signature whenever at least `t` valid
  honest shares are present.

## Scope

Static corruptions only (adaptive corruptions are out of scope). Both computational (`Admissible`
adversary-class) and unconditional/exact definitions are generic over `Party`, `VK`, `PKC`, `SK`,
`M`, `Share`, and `Sig`, without fixing polynomial-time encodings. Relative to [BonehShoup2023]
Version 0.6, Chapter 22, `Scheme` fixes `(Party, threshold)` rather than letting adversaries select
allowable `(N, t)` at setup; `Correct`, `AccurateBlaming`, `consistencyExperiment`, and
`ExactConsistent` accept submitted subsets of size `≥ threshold` rather than only exact size
`threshold`; a `ConsistencyAdversary` may abstain, which always loses; and `eufCmaExperiment` uses
the same per-party `(i, m)` oracle and `corrupt.card < threshold` bound as
`thresholdEufCmaExperiment` rather than Attack Game 22.1's all-`N`-shares message oracle and
`|L| = t - 1`. Unlike the sibling module
`Cslib.Crypto.Protocols.Threshold.AccessStructureSignature` (#10138, which models monotone
access-structure signatures and Attack Game 22.8 without `PKC`, blaming, robustness, or gap
security), `Scheme` adds Definition 22.3's separate `PKC` and `CombineResult.blame` for
`AccurateBlaming`, `Consistent`, `Robust`, and `robustCombine`, together with randomized two-stage
`StaticForger` adversaries and Attack Game 22.9 gap security (`ThresholdStaticEUFCMA`). Provides
definitions and structural implication theorems only; concrete threshold signature schemes (e.g.,
threshold BLS or Schnorr) are tracked in #5684.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Version 0.6
  (January 2023), Chapter 22, Definitions 22.3--22.7, 22.25 and Attack Games 22.1--22.2, 22.9
  (printed pp. 930--937, 988--989 / PDF pp. 944--951, 1002--1003).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Signature

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Output of combining threshold signature shares: either a combined signature or a set of blamed
culprit parties ([BonehShoup2023], Version 0.6, Definition 22.3, p. 930). -/
inductive CombineResult (Party Sig : Type) : Type where
  | signature (sig : Sig)
  | blame (culprits : Finset Party)

instance {Party Sig : Type} [DecidableEq Party] [DecidableEq Sig] :
    DecidableEq (CombineResult Party Sig)
  | .signature s₁, .signature s₂ =>
      if h : s₁ = s₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .blame c₁, .blame c₂ =>
      if h : c₁ = c₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .signature _, .blame _ => isFalse (fun heq => by cases heq)
  | .blame _, .signature _ => isFalse (fun heq => by cases heq)

/-- A threshold signature scheme `(G, S, V, C)` ([BonehShoup2023], Version 0.6, Definition 22.3,
printed p. 930 / PDF p. 944), parameterized by party identifiers `Party`, verification public keys
`VK` (passed to `verify`), combiner public keys `PKC` (passed to `combine`), secret signing-key
shares `SK`, messages `M`, signature shares `Share`, and combined signatures `Sig`. Unlike
Definition 22.3, `(Party, threshold)` is fixed in `Scheme` rather than chosen at key generation. -/
structure Scheme (Party VK PKC SK M Share Sig : Type) where
  /-- Threshold `t` of shares required to construct a signature. -/
  threshold : ℕ
  /-- Even the empty corruption must be eligible for the forgery game. -/
  threshold_pos : 0 < threshold
  /-- Some finite set of parties can actually reach the threshold. -/
  threshold_attainable : ∃ J : Finset Party, threshold ≤ J.card
  /-- Probabilistic key generation outputting `(vk, pkc, sk)` where `sk i` is party `i`'s secret
  key share. -/
  keyGen : ProbComp (VK × PKC × (Party → SK))
  /-- Probabilistic share generation algorithm taking `(sk_i, m)` to a signature share. -/
  signShare : SK → M → ProbComp Share
  /-- Deterministic signature verification algorithm taking only `vk : VK`. -/
  verify : VK → M → Sig → Bool
  /-- Deterministic share combination algorithm taking `pkc : PKC` and returning either a signature
  or blamed parties. -/
  combine : PKC → M → (Party → Option Share) → CombineResult Party Sig

section Correctness

variable {Party VK PKC SK M Share Sig : Type}

/-- Threshold correctness ([BonehShoup2023], Version 0.6, Definition 22.3, printed p. 930 / PDF
p. 944, generalized from `|J| = t` to `S.threshold ≤ J.card`): for every generated `(vk, pkc, sk)`,
message `m`, subset `J` of size at least `S.threshold`, and partial share map supported on `J`
whose `J`-entries come from `S.signShare (sk i) m`, `S.combine pkc m shares` outputs a signature
that `S.verify vk m` accepts. -/
@[expose] def Scheme.Correct
    (S : Scheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ (vk : VK) (pkc : PKC) (sk : Party → SK) (m : M) (J : Finset Party)
    (shares : Party → Option Share),
    (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support →
    S.threshold ≤ J.card →
    (∀ i ∈ J, ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) →
    (∀ i, i ∉ J → shares i = none) →
    ∃ sig, S.combine pkc m shares = .signature sig ∧ S.verify vk m sig = true

end Correctness

section Unforgeability

variable {Party VK PKC SK M Share Sig τ : Type}

/-- Two-stage static-corruption threshold signature adversary (per-party oracle variant of Attack
Game 22.1 / Attack Game 22.9 in [BonehShoup2023], Version 0.6, pp. 935, 988--989): Stage 1
(`choose`) selects the static corrupt set `corrupt` and state `st`; Stage 2 (`forge`) receives `st`,
`vk`, `pkc`, and the corrupt key shares `i ↦ some (sk i)` for `i ∈ corrupt`, queries a per-party
signing-share oracle `(i, m)`, and outputs `(m, sig)`. -/
structure StaticForger (Party VK PKC SK M Share Sig τ : Type) where
  /-- Stage 1: statically select the corrupted party set and internal state. -/
  choose : ProbComp (Finset Party × τ)
  /-- Stage 2: forge `(m, sig)` given `vk`, `pkc`, corrupt secret keys, and a `(Party × M)`
  signing-share oracle. -/
  forge : τ → VK → PKC → (Party → Option SK) →
    ProbOracleComp (fun _ : Party × M => Option Share) (M × Sig)

/-- Key view exposed to a static adversary: `some (sk i)` when `i ∈ corrupt`, `none` otherwise. -/
@[expose] def corruptKeys [DecidableEq Party] (corrupt : Finset Party)
    (sk : Party → SK) : Party → Option SK :=
  fun i => if i ∈ corrupt then some (sk i) else none

/-- Signing-share oracle policy for static corruption `corrupt`: queries `(i, m)` with
`i ∉ corrupt` are answered with `some <$> S.signShare (sk i) m` and logged; queries with
`i ∈ corrupt` are refused (`none`, returning `default = none` without logging). -/
@[expose] def signingSharePolicy [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) (corrupt : Finset Party) :
    Signer (Party → SK) (Party × M) (Option Share) :=
  fun sk _log (i, m) =>
    if i ∉ corrupt then some (some <$> S.signShare (sk i) m) else none

/-- Unqueried-message freshness: no logged signing-share query targeted message `m`. -/
@[expose] def freshUnqueriedMsg (log : List ((Party × M) × Option Share)) (m : M) : Prop :=
  ∀ entry ∈ log, match entry with | ((_, qm), _) => qm ≠ m

instance [DecidableEq M] (log : List ((Party × M) × Option Share)) (m : M) :
    Decidable (freshUnqueriedMsg log m) :=
  decidable_of_iff (∀ entry ∈ log, match entry with | ((_, qm), _) => qm ≠ m) Iff.rfl

/-- Distinct honest parties queried for a signing share on message `m` in `log`. -/
@[expose] def queriedHonestParties [DecidableEq Party] [DecidableEq M]
    (corrupt : Finset Party) (m : M)
    (log : List ((Party × M) × Option Share)) : Finset Party :=
  (log.filterMap fun entry =>
    match entry with
    | ((i, qm), _) => if i ∉ corrupt ∧ qm = m then some i else none).toFinset

/-- Threshold-quota freshness ([BonehShoup2023], Version 0.6, §22.6.1, Attack Game 22.9, printed
p. 988 / PDF p. 1002): the number of corrupted parties plus distinct honest parties queried on `m`
is strictly below `S.threshold`. -/
@[expose] def freshThresholdMsg [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK PKC SK M Share Sig) (corrupt : Finset Party)
    (log : List ((Party × M) × Option Share)) (m : M) : Prop :=
  corrupt.card + (queriedHonestParties corrupt m log).card < S.threshold

instance [DecidableEq Party] [DecidableEq M] (S : Scheme Party VK PKC SK M Share Sig)
    (corrupt : Finset Party) (log : List ((Party × M) × Option Share)) (m : M) :
    Decidable (freshThresholdMsg S corrupt log m) :=
  decidable_of_iff (corrupt.card + (queriedHonestParties corrupt m log).card < S.threshold) Iff.rfl

@[simp] theorem queriedHonestParties_of_freshUnqueriedMsg [DecidableEq Party] [DecidableEq M]
    {corrupt : Finset Party} {m : M} {log : List ((Party × M) × Option Share)}
    (hfresh : freshUnqueriedMsg log m) :
    queriedHonestParties corrupt m log = ∅ := by
  ext i
  simp only [queriedHonestParties, List.mem_toFinset, List.mem_filterMap, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro entry hmem hEq
  rcases entry with ⟨⟨j, qm⟩, resp⟩
  have hne := hfresh ((j, qm), resp) hmem
  dsimp only at hEq hne
  split_ifs at hEq with hc
  · exact hne hc.right

/-- Parameterized static-corruption forgery experiment accepting a caller-chosen freshness
predicate `fresh`. -/
@[expose] def unforgeableExperimentOn [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ)
    (fresh : Finset Party → List ((Party × M) × Option Share) → M → Prop)
    [∀ c log m, Decidable (fresh c log m)] : Experiment := do
  let (corrupt, st) ← A.choose
  let (vk, pkc, sk) ← S.keyGen
  let ((m, sig), log) ←
    (A.forge st vk pkc (corruptKeys corrupt sk)).runLogWith (signingSharePolicy S corrupt sk)
  return decide (corrupt.card < S.threshold) &&
    decide (fresh corrupt log m) &&
    S.verify vk m sig

/-- Static-corruption unqueried-message unforgeability experiment using the per-party `(i, m)`
signing-share oracle and `corrupt.card < S.threshold` (compare [BonehShoup2023], Version 0.6,
§22.2.3, Attack Game 22.1, p. 935, which uses an all-`N`-shares message oracle, `|L| = t - 1`,
and adversary-chosen `(N, t)`). -/
@[expose] def eufCmaExperiment [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) : Experiment :=
  unforgeableExperimentOn S A fun _ log m => freshUnqueriedMsg log m

/-- Static-corruption gap-secure threshold unforgeability experiment ([BonehShoup2023], Version 0.6,
§22.6.1, Attack Game 22.9, printed p. 988 / PDF p. 1002, with fixed `(Party, threshold)`): forbids
forging unless `corrupt.card + (queriedHonestParties corrupt m log).card < S.threshold`. -/
@[expose] def thresholdEufCmaExperiment [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) : Experiment :=
  unforgeableExperimentOn S A (freshThresholdMsg S)

/-- Asymptotic static-corruption unqueried-message unforgeability in the per-party `(i, m)` oracle
model against admissibility class `Admissible` (related to [BonehShoup2023], Version 0.6, §22.2.3,
Attack Game 22.1 and Definition 22.4, printed p. 935 / PDF p. 949, which use an all-`N`-shares
message oracle, `|L| = t - 1`, and adversary-chosen `(N, t)`). -/
@[expose] def StaticEUFCMA
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  (∃ (τ : ℕ → Type) (A : (κ : ℕ) →
      StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)),
    Admissible A) ∧
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval (eufCmaExperiment (S κ) (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

/-- Asymptotic gap-secure static-corruption threshold unforgeability ([BonehShoup2023],
Version 0.6, §22.6.1, Attack Game 22.9 and Definition 22.25, printed pp. 988--989 / PDF
pp. 1002--1003) against an admissibility class `Admissible`.

Deviations from [BonehShoup2023] Definition 22.25: `(Party, threshold)` is fixed per scheme rather
than adversary-chosen `(N, t)`; `(Party, VK, PKC, SK, M, Share, Sig)` are arbitrary types without
encodings or efficiency certificates; `Admissible` is an open caller-supplied predicate matching
Definition 22.25 only when instantiated with efficient adversaries (cited headlines cannot leave
`Admissible` open). Both notions require an admissible family, so a missing message or
signature type at a single index cannot make all forgeries negligible. -/
@[expose] def ThresholdStaticEUFCMA
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  (∃ (τ : ℕ → Type) (A : (κ : ℕ) →
      StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)),
    Admissible A) ∧
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval (thresholdEufCmaExperiment (S κ) (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

/-- Success probability in the per-party unqueried-message experiment is at most the success
probability in the gap-secure threshold-quota experiment. -/
theorem succProbability_eufCmaExperiment_le_threshold [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ) :
    (eufCmaExperiment S A).succProbability ≤ (thresholdEufCmaExperiment S A).succProbability := by
  simp only [eufCmaExperiment, thresholdEufCmaExperiment, Experiment.succProbability,
    unforgeableExperimentOn, ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨corrupt, st⟩ _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨vk, pkc, sk⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun ⟨⟨m, sig⟩, log⟩ _ => ?_
  simp only [ProbComp.eval_pure]
  by_cases hc : corrupt.card < S.threshold
  · by_cases hf₁ : freshUnqueriedMsg log m
    · have hf₂ : freshThresholdMsg S corrupt log m := by
        simpa only [freshThresholdMsg, queriedHonestParties_of_freshUnqueriedMsg hf₁,
          Finset.card_empty, add_zero] using hc
      cases S.verify vk m sig <;> simp [hc, hf₁, hf₂]
    · simp [Game.succProbability, hc, hf₁]
  · simp [Game.succProbability, hc]

/-- Any scheme family satisfying gap-secure threshold unforgeability (`ThresholdStaticEUFCMA`)
satisfies per-party unqueried-message unforgeability (`StaticEUFCMA`). -/
theorem StaticEUFCMA.of_thresholdGame
    {Party VK PKC SK M Share Sig : ℕ → Type}
    [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) → StaticForger (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ) (τ κ)) →
      Prop}
    (hsec : ThresholdStaticEUFCMA S Admissible) :
    StaticEUFCMA S Admissible :=
  ⟨hsec.1, fun {τ} => (hsec.2 (τ := τ)).of_succProbability_le fun A _ κ =>
    succProbability_eufCmaExperiment_le_threshold (S κ) (A κ)⟩

private theorem runLogWith_signingSharePolicy_mem_honest [DecidableEq Party] {α : Type}
    (S : Scheme Party VK PKC SK M Share Sig) (corrupt : Finset Party) (sk : Party → SK)
    (prog : ProbOracleComp (fun _ : Party × M => Option Share) α) :
    ∀ z ∈ (ProbComp.eval (prog.runLogWith (signingSharePolicy S corrupt sk))).support,
      match z with
      | (_, log) => ∀ entry ∈ log, match entry with | ((i, _), _) => i ∉ corrupt := by
  intro ⟨out, log⟩ hz entry hmem
  have hmem' : entry ∈ log := hmem
  refine ProbOracleComp.forall_mem_runLogWith
    (P := fun entry => match entry with | ((i, _), _) => i ∉ corrupt)
    (fun _ q program hprog _ _ => ?_) prog hz entry hmem'
  rcases q with ⟨i, qm⟩
  simp only [signingSharePolicy] at hprog
  split_ifs at hprog with hi
  exact hi

private theorem freshThresholdMsg_iff_freshUnqueriedMsg_of_maxCorrupt
    [DecidableEq Party] [DecidableEq M]
    {S : Scheme Party VK PKC SK M Share Sig} {corrupt : Finset Party}
    (hmax : corrupt.card < S.threshold → corrupt.card + 1 = S.threshold)
    (hc : corrupt.card < S.threshold)
    {log : List ((Party × M) × Option Share)}
    (hhon : ∀ entry ∈ log, match entry with | ((i, _), _) => i ∉ corrupt) (m : M) :
    freshThresholdMsg S corrupt log m ↔ freshUnqueriedMsg log m := by
  constructor
  · intro hthresh
    have hEq := hmax hc
    have hcard : (queriedHonestParties corrupt m log).card = 0 := by
      simp only [freshThresholdMsg] at hthresh
      omega
    have hempty : queriedHonestParties corrupt m log = ∅ := Finset.card_eq_zero.mp hcard
    intro entry hmem
    rcases entry with ⟨⟨i, qm⟩, resp⟩
    have hi : i ∉ corrupt := hhon ((i, qm), resp) hmem
    intro hqm
    have him : i ∈ queriedHonestParties corrupt m log := by
      simp only [queriedHonestParties, List.mem_toFinset, List.mem_filterMap]
      exact ⟨((i, qm), resp), hmem, by simp [hi, hqm]⟩
    rw [hempty] at him
    exact Finset.notMem_empty i him
  · intro hfresh
    simp only [freshThresholdMsg, queriedHonestParties_of_freshUnqueriedMsg hfresh,
      Finset.card_empty, add_zero]
    exact hc

/-- When a static forger always corrupts `S.threshold - 1` parties (whenever it chooses `< t`
corruptions), `eufCmaExperiment` and `thresholdEufCmaExperiment` induce identical output
distributions. -/
theorem eval_eufCmaExperiment_eq_threshold_of_maxCorrupt [DecidableEq Party] [DecidableEq M]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : StaticForger Party VK PKC SK M Share Sig τ)
    (hmax : ∀ corrupt st, (corrupt, st) ∈ (ProbComp.eval A.choose).support →
      corrupt.card < S.threshold → corrupt.card + 1 = S.threshold) :
    ProbComp.eval (eufCmaExperiment S A) =
      ProbComp.eval (thresholdEufCmaExperiment S A) := by
  simp only [eufCmaExperiment, thresholdEufCmaExperiment]
  simp only [unforgeableExperimentOn, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cst hcst => ?_
  rcases cst with ⟨corrupt, st⟩
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rcases keys with ⟨vk, pkc, sk⟩
  refine PMF.bind_congr_on_support _ _ _ fun outLog houtLog => ?_
  rcases outLog with ⟨⟨m, sig⟩, log⟩
  by_cases hc : corrupt.card < S.threshold
  · have hhon := runLogWith_signingSharePolicy_mem_honest S corrupt sk
      (A.forge st vk pkc (corruptKeys corrupt sk)) ((m, sig), log) houtLog
    have hiff := freshThresholdMsg_iff_freshUnqueriedMsg_of_maxCorrupt
      (fun h => hmax corrupt st hcst h) hc hhon m
    have hdec : decide (freshUnqueriedMsg log m) = decide (freshThresholdMsg S corrupt log m) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff.symm)
    simp [hc, hdec]
  · simp [hc]

end Unforgeability

section Blaming

variable {Party VK PKC SK M Share Sig : Type}

/-- Accurate blaming ([BonehShoup2023], Version 0.6, Definition 22.5, printed p. 936 / PDF p. 950,
generalized from `|J| = t` to `S.threshold ≤ (submittedParties shares).card`): for every supported
`(vk, pkc, sk)`, message `m`, and partial share vector `shares` with at least `S.threshold`
submitted entries, whenever `S.combine pkc m shares` outputs `.blame culprits`, `culprits` is a
nonempty subset of `submittedParties shares` and every blamed party submitted a share outside the
support of `S.signShare (sk j) m`. -/
@[expose] def Scheme.AccurateBlaming [Fintype Party]
    (S : Scheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ (vk : VK) (pkc : PKC) (sk : Party → SK) (m : M)
    (shares : Party → Option Share) (culprits : Finset Party),
    (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support →
    S.threshold ≤ (submittedParties shares).card →
    S.combine pkc m shares = .blame culprits →
    culprits.Nonempty ∧ culprits ⊆ submittedParties shares ∧
      ∀ j ∈ culprits, ∀ δ, shares j = some δ →
        δ ∉ (ProbComp.eval (S.signShare (sk j) m)).support

end Blaming

section Consistency

variable {Party VK PKC SK M Share Sig : Type}

/-- Adversary against threshold signature consistency ([BonehShoup2023], Version 0.6, Attack
Game 22.2, printed pp. 936--937 / PDF pp. 950--951): given `(vk, pkc, sk)`, it chooses a message
`m` and a partial share vector `shares`, or abstains with `none`.

Abstaining is not in the source. It always loses, so it gives no advantage where `M` is nonempty:
any fixed output does at least as well. It keeps this type inhabited when `M` is empty, so an
adversary family `(κ : ℕ) → ConsistencyAdversary …` exists even if some indices have no messages.
-/
abbrev ConsistencyAdversary (Party VK PKC SK M Share : Type) : Type :=
  VK → PKC → (Party → SK) → ProbComp (Option (M × (Party → Option Share)))

/-- Threshold signature consistency experiment ([BonehShoup2023], Version 0.6, Attack Game 22.2,
printed pp. 936--937 / PDF pp. 950--951, generalized from `|J| = t` to `S.threshold ≤ |submitted|`
and fixed `(Party, threshold)`): samples `(vk, pkc, sk) ← S.keyGen` and
`out ← A vk pkc sk`, winning iff `out = some (m, shares)`, at least `S.threshold` parties submitted
shares and `S.combine pkc m shares` outputs a signature rejected by `S.verify vk m`. An adversary
that abstains (`out = none`) loses. -/
@[expose] def Scheme.consistencyExperiment [Fintype Party]
    (S : Scheme Party VK PKC SK M Share Sig)
    (A : ConsistencyAdversary Party VK PKC SK M Share) : Experiment := do
  let (vk, pkc, sk) ← S.keyGen
  let out ← A vk pkc sk
  let won : Bool :=
    match out with
    | none => false
    | some (m, shares) =>
      match S.combine pkc m shares with
      | .signature sig =>
        decide (S.threshold ≤ (submittedParties shares).card) && !S.verify vk m sig
      | .blame _ => false
  return won

/-- Computational/asymptotic threshold signature consistency ([BonehShoup2023], Version 0.6,
Definition 22.6, printed p. 937 / PDF p. 951, with fixed `(Party, threshold)` and `|J| ≥ t`)
against an admissibility class `Admissible`.

At an index `κ` with `M κ` empty the adversary can only abstain, so that index contributes advantage
`0` and does not restrict the adversary at any other index. `Admissible` is supplied by the caller:
the notion says nothing if no family is admissible. -/
@[expose] def Scheme.Consistent
    {Party VK PKC SK M Share Sig : ℕ → Type} [∀ κ, Fintype (Party κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
        ConsistencyAdversary (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ)) →
      Prop) : Prop :=
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((S κ).consistencyExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Unconditional/exact consistency for a single scheme: on every supported key triple
`(vk, pkc, sk)`, message `m`, and partial share vector with at least `S.threshold` submitted shares,
any signature returned by `S.combine` verifies under `S.verify`. -/
@[expose] def Scheme.ExactConsistent [Fintype Party]
    (S : Scheme Party VK PKC SK M Share Sig) : Prop :=
  ∀ (vk : VK) (pkc : PKC) (sk : Party → SK) (m : M) (shares : Party → Option Share) (sig : Sig),
    (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support →
    S.threshold ≤ (submittedParties shares).card →
    S.combine pkc m shares = .signature sig →
    S.verify vk m sig = true

private theorem eval_consistencyExperiment_eq_pure_false_of_exactConsistent [Fintype Party]
    {S : Scheme Party VK PKC SK M Share Sig} (hcon : S.ExactConsistent)
    (A : ConsistencyAdversary Party VK PKC SK M Share) :
    ProbComp.eval (S.consistencyExperiment A) = PMF.pure false := by
  simp only [Scheme.consistencyExperiment, ProbComp.eval_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun keys hkey => ?_).trans
    (by simp)
  rcases keys with ⟨vk, pkc, sk⟩
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun msh _ => ?_).trans
    (by simp)
  rcases msh with _ | ⟨m, shares⟩
  · simp
  simp only [ProbComp.eval_pure]
  cases hcomb : S.combine pkc m shares with
  | blame _ => simp
  | signature sig =>
    by_cases hcard : S.threshold ≤ (submittedParties shares).card
    · have hver := hcon vk pkc sk m shares sig hkey hcard hcomb
      simp [hcard, hver]
    · simp [hcard]

/-- Pointwise exact consistency implies asymptotic consistency against every adversary class. -/
theorem Scheme.ExactConsistent.consistent
    {Party VK PKC SK M Share Sig : ℕ → Type} [∀ κ, Fintype (Party κ)]
    {S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ)}
    {Admissible : ((κ : ℕ) →
        ConsistencyAdversary (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ)) →
      Prop}
    (hcon : ∀ κ, (S κ).ExactConsistent) :
    Scheme.Consistent S Admissible := by
  intro A _
  simp [eval_consistencyExperiment_eq_pure_false_of_exactConsistent (hcon _)]

end Consistency

section Robustness

variable {Party VK PKC SK M Share Sig : Type}

/-- Accurate blaming and exact consistency directly imply threshold correctness (`Definition 22.3`).
-/
theorem Scheme.correct_of_accurateBlaming_of_exactConsistent [Fintype Party]
    {S : Scheme Party VK PKC SK M Share Sig}
    (hacc : S.AccurateBlaming) (hcon : S.ExactConsistent) :
    S.Correct := by
  intro vk pkc sk m J shares hkey hcard hhon hzero
  have hsub : submittedParties shares = J := by
    ext i
    rw [mem_submittedParties, Option.isSome_iff_ne_none]
    exact ⟨fun hne => by by_contra hi; exact hne (hzero i hi),
      fun hi => by obtain ⟨δ, _, hEq⟩ := hhon i hi; simp [hEq]⟩
  have hcard' : S.threshold ≤ (submittedParties shares).card := by simpa [hsub] using hcard
  cases hcomb : S.combine pkc m shares with
  | signature sig =>
    exact ⟨sig, rfl, hcon vk pkc sk m shares sig hkey hcard' hcomb⟩
  | blame culprits =>
    obtain ⟨⟨j, hj⟩, hsubC, hbad⟩ := hacc vk pkc sk m shares culprits hkey hcard' hcomb
    have hjJ : j ∈ J := hsub ▸ hsubC hj
    obtain ⟨δ, hδ, hEq⟩ := hhon j hjJ
    exact False.elim (hbad j hj δ hEq hδ)

/-- Threshold signature robustness ([BonehShoup2023], Version 0.6, Definition 22.7, printed p. 937
/ PDF p. 951): accurate blaming together with computational consistency. -/
@[expose] def Scheme.Robust
    {Party VK PKC SK M Share Sig : ℕ → Type} [∀ κ, Fintype (Party κ)]
    (S : (κ : ℕ) → Scheme (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
        ConsistencyAdversary (Party κ) (VK κ) (PKC κ) (SK κ) (M κ) (Share κ)) →
      Prop) : Prop :=
  (∀ κ, (S κ).AccurateBlaming) ∧ Scheme.Consistent S Admissible

/-- Original iterative culprit-elimination loop for robust share combination (not part of
[BonehShoup2023]): starting from pool `J`, repeatedly invokes `S.combine` on
`restrictShares J shares` and drops blamed nonempty subsets of `J` for at most `fuel` steps. -/
@[expose] def Scheme.robustCombineLoop [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) :
    ℕ → Finset Party → PKC → M → (Party → Option Share) → CombineResult Party Sig
  | 0, J, pkc, m, shares => S.combine pkc m (restrictShares J shares)
  | fuel + 1, J, pkc, m, shares =>
      match S.combine pkc m (restrictShares J shares) with
      | .signature sig => .signature sig
      | .blame culprits =>
          if culprits.Nonempty ∧ culprits ⊆ J then
            S.robustCombineLoop fuel (J \ culprits) pkc m shares
          else
            .blame culprits

/-- Original iterative combiner starting from the full party set `Finset.univ` with fuel
`Fintype.card Party`. -/
@[expose] def Scheme.robustCombine [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) (pkc : PKC) (m : M)
    (shares : Party → Option Share) : CombineResult Party Sig :=
  S.robustCombineLoop (Fintype.card Party) Finset.univ pkc m shares

private theorem Scheme.robustCombineLoop_spec [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK PKC SK M Share Sig}
    (hacc : S.AccurateBlaming) (hcon : S.ExactConsistent)
    {vk : VK} {pkc : PKC} {sk : Party → SK} {H : Finset Party} {m : M}
    {shares : Party → Option Share}
    (hkey : (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hmaj : S.threshold ≤ H.card)
    (hhon : ∀ i ∈ H, ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) :
    ∀ fuel (J : Finset Party),
      H ⊆ J →
      (J \ H).card ≤ fuel →
      ∃ sig,
        S.robustCombineLoop fuel J pkc m shares = .signature sig ∧ S.verify vk m sig = true := by
  have hsubCard : ∀ J : Finset Party, H ⊆ J →
      S.threshold ≤ (submittedParties (restrictShares J shares)).card := fun J hHJ =>
    hmaj.trans (Finset.card_le_card fun i hi => by
      obtain ⟨δ, _, hEq⟩ := hhon i hi
      simp [hHJ hi, hEq])
  have hculpDisj : ∀ J culprits, H ⊆ J →
      culprits ⊆ submittedParties (restrictShares J shares) →
      (∀ j ∈ culprits, ∀ δ, restrictShares J shares j = some δ →
        δ ∉ (ProbComp.eval (S.signShare (sk j) m)).support) →
      Disjoint culprits H := fun J culprits hHJ hsubJ hbad =>
    Finset.disjoint_left.mpr fun j hjC hjH => by
      obtain ⟨δ, hδ, hEq⟩ := hhon j hjH
      exact hbad j hjC δ (by simp [hHJ hjH, hEq]) hδ
  intro fuel
  induction fuel with
  | zero =>
    intro J hHJ hle
    have hdiff : J \ H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    simp only [Scheme.robustCombineLoop]
    cases hcomb : S.combine pkc m (restrictShares J shares) with
    | signature sig => exact ⟨sig, rfl, hcon vk pkc sk m _ sig hkey (hsubCard J hHJ) hcomb⟩
    | blame culprits =>
      obtain ⟨⟨j, hj⟩, hsubS, hbad⟩ := hacc vk pkc sk m _ culprits hkey (hsubCard J hHJ) hcomb
      have hjJ : j ∈ J :=
        (Finset.mem_inter.mp (submittedParties_restrictShares J shares ▸ hsubS hj)).right
      have hjH : j ∈ H := by
        by_contra hnH
        exact Finset.notMem_empty j (hdiff ▸ Finset.mem_sdiff.mpr ⟨hjJ, hnH⟩)
      exact False.elim (Finset.disjoint_left.mp (hculpDisj J culprits hHJ hsubS hbad) hj hjH)
  | succ fuel' ih =>
    intro J hHJ hle
    simp only [Scheme.robustCombineLoop]
    cases hcomb : S.combine pkc m (restrictShares J shares) with
    | signature sig => exact ⟨sig, rfl, hcon vk pkc sk m _ sig hkey (hsubCard J hHJ) hcomb⟩
    | blame culprits =>
      obtain ⟨hne, hsubS, hbad⟩ := hacc vk pkc sk m _ culprits hkey (hsubCard J hHJ) hcomb
      have hsubJ : culprits ⊆ J := fun x hx =>
        (Finset.mem_inter.mp (submittedParties_restrictShares J shares ▸ hsubS hx)).right
      have hdisj := hculpDisj J culprits hHJ hsubS hbad
      have hHJ' : H ⊆ J \ culprits := fun i hi =>
        Finset.mem_sdiff.mpr ⟨hHJ hi, Finset.disjoint_right.mp hdisj hi⟩
      have hlt : ((J \ culprits) \ H).card < (J \ H).card := by
        obtain ⟨x, hxC⟩ := hne
        have hxJH : x ∈ J \ H :=
          Finset.mem_sdiff.mpr ⟨hsubJ hxC, Finset.disjoint_left.mp hdisj hxC⟩
        rw [show (J \ culprits) \ H = (J \ H) \ culprits by
          ext a; simp only [Finset.mem_sdiff]; tauto]
        exact Finset.card_lt_card
          ⟨Finset.sdiff_subset, fun hsub => (Finset.mem_sdiff.mp (hsub hxJH)).right hxC⟩
      simp only [hne, hsubJ, and_self, ↓reduceIte]
      exact ih (J \ culprits) hHJ' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hle))

/-- Original operational consequence: when `S` has accurate blaming and exact consistency,
`S.robustCombine` succeeds with a verified signature whenever some pool `H` of size at least
`S.threshold` supplies valid shares. -/
theorem Scheme.robustCombine_eq_signature
    [Fintype Party] [DecidableEq Party]
    {S : Scheme Party VK PKC SK M Share Sig}
    (hacc : S.AccurateBlaming) (hcon : S.ExactConsistent)
    {vk : VK} {pkc : PKC} {sk : Party → SK} {H : Finset Party} {m : M}
    {shares : Party → Option Share}
    (hkey : (vk, pkc, sk) ∈ (ProbComp.eval S.keyGen).support)
    (hmaj : S.threshold ≤ H.card)
    (hhon : ∀ i ∈ H, ∃ δ ∈ (ProbComp.eval (S.signShare (sk i) m)).support, shares i = some δ) :
    ∃ sig, S.robustCombine pkc m shares = .signature sig ∧ S.verify vk m sig = true := by
  refine Scheme.robustCombineLoop_spec hacc hcon hkey hmaj hhon (Fintype.card Party) Finset.univ
    (fun _ _ => Finset.mem_univ _) ?_
  simpa using (Finset.card_le_univ (Finset.univ \ H))

end Robustness

end Cslib.Crypto.Protocols.Threshold.Signature
