/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Threshold.ShareMap
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Public-key threshold decryption schemes, security, blaming, consistency, and robustness

This module formalizes the syntax, correctness, security, and robustness framework for public-key
threshold decryption with associated data ([BonehShoup2023], Section 22.3, Definitions 22.11–22.15
and Attack Games 22.5–22.6):

1. **Threshold decryption schemes (`Scheme`, Definition 22.11, printed p. 944 / PDF p. 958)**: key
   generation outputs a public encryption key `pk`, a share-verification key `vk`, and per-party
   decryption key shares `sk`. Encryption takes `(pk, m, d)` with associated data `d`; partial
   decryption `shareDecrypt` produces a decryption share; deterministic `shareVerify` checks a
   single party's share; and deterministic `combine` combines a partial map of shares into
   `Option M`. `Scheme.Correct` requires both share verification and decryption recovery on every
   honestly encrypted ciphertext and every `threshold`-sized coalition. A bridge to
   `Cslib.Crypto.PKE` is provided.
2. **Threshold AD-only CCA security (`ccaADGameOn`, `ThresholdCCAADSecureOn`, Attack Game 22.5 &
   Definition 22.12, printed p. 952 / PDF p. 966)**: an adversary statically chooses a corrupted
   coalition `corrupt` with `corrupt.card < threshold`, receives `(pk, vk)` and corrupted secret-key
   shares, and makes adaptively interleaved encryption queries `(m₀, m₁, d)` and partial decryption
   queries `(i, c, d)` where partial decryption queries may not reuse associated data `d` submitted
   in earlier encryption queries.
3. **Accurate blaming (`Scheme.AccurateBlaming`, Definition 22.13, printed pp. 953–954 / PDF
   pp. 967–968)**:
   on every key tuple from `keyGen` and every `(c, d)` (including malformed/adversarial
   ciphertexts), every share produced by an honest party's `shareDecrypt` passes `shareVerify`.
4. **Consistent threshold decryption (`consistencyExperiment`, `consistencyGame`, `Consistent`,
   Attack Game 22.6 & Definition 22.14, printed p. 954 / PDF p. 968)**: no efficient adversary, even
   given all secret-key shares, can find a ciphertext, associated data, and two verified
   `threshold`-sized share maps whose `combine` outputs disagree.
5. **Robust threshold decryption (`Robust`, `robustnessExperiment`, `robustnessGame`,
   `OperationallyRobust`, Definition 22.15, printed p. 954 / PDF p. 968)**: a scheme is robust when
   it satisfies both accurate blaming and consistency. We also define an operational
   coalition-filtering robustness experiment and prove two original structural results
   (`AccurateBlaming` + `Consistent` implies `OperationallyRobust` via a strict PPT reduction on
   `WordSchemeFamily`, and `AccurateBlaming` is equivalent to zero failure probability against
   empty-corruption fixed-`(c, d)` robustness adversaries).

## Scope

* Tracks open issue #5684 ([BonehShoup2023], Section 22.3, Definitions 22.11–22.15 and Attack
  Games 22.5–22.6, printed pp. 944–954 / PDF pp. 958–968).
* **Per-share-verifiable specialization (5-algorithm syntax vs. 3-way combiner output).**
  [BonehShoup2023] Definition 22.11 (printed p. 944 / PDF p. 958) uses a 4-algorithm syntax whose
  combiner `C(pkc, c, d, J, {c'_j}_{j∈J})` outputs `m | reject | blame(J*)`, Definition 22.13
  constrains `C(...) = blame(J*)`, and Attack Game 22.6 defines valid share sets by
  `C(...) ∈ M ∪ {reject}`. Here `Scheme` instead uses a 5-algorithm per-share-verifiable
  specialization with explicit deterministic `shareVerify` and an `Option M`-valued `combine`:
  `Scheme.Correct` requires `shareVerify = true` on honest shares in addition to `combine = some m`,
  `Scheme.AccurateBlaming` requires honest shares to pass `shareVerify`, and `ValidShareMap` checks
  `shareVerify = true` on a `threshold`-sized share domain.
* **Fixed `(N, t)`, static corruption, and single-party partial-decryption queries.** `Party` is a
  fixed finite type (`[Fintype Party] [DecidableEq Party]`, with `[FinEnum Party]` for word-level
  encodings) and `(F n).threshold` is fixed per security parameter `n` rather than chosen by the
  adversary at runtime in Attack Games 22.5–22.6. Corruptions are chosen statically before
  `keyGen`, allowing any `corrupt.card < threshold` (whereas Attack Game 22.5 fixes `|L| = t - 1`).
  In `ccaADOracle`, `.shareDecrypt` queries one honest party `(i, c, d)` (`i ∉ corrupt`) at a time
  rather than Attack Game 22.5's all-`N`-shares decryption query returning
  `c'_{j,i} ← D(sk_i, ĉ_j, d̂_j)` for all `i = 1, ..., N`. For fixed finite `Party`, sequential
  honest-only `.shareDecrypt` queries simulate Attack Game 22.5's all-`N`-shares query (with
  corrupted shares `i ∈ corrupt` computable locally from `{sk_l}_{l ∈ corrupt}` when
  `shareDecrypt` is PPT), and `.shareDecrypt` rejects any query whose associated data `d` appeared
  in an earlier `.encrypt` query (matching Attack Game 22.5 on printed p. 952 / PDF p. 966 and
  Section 12.7.1 on printed p. 502 / PDF p. 518).
* **Perfect correctness and perfect accurate blaming.** `Scheme.Correct` and
  `Scheme.AccurateBlaming` require zero failure probability over `ProbComp.eval ... .support`
  (matching `Cslib.Crypto.PKE.Correct`), whereas a scheme with negligible honest decryption or
  blaming error would require statistical relaxation.
* **All-key consistency adversary (Attack Game 22.6).** `consistencyExperiment` and
  `consistencyGame` hand the adversary all key material `(pk, vk, sk)`, matching Attack Game 22.6
  so that any partial-decryption oracle in operational robustness is directly simulatable during
  the PPT reduction.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdDecryption.KeyMaterial`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.KeyView`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme`: per-share-verifiable public-key threshold
  decryption schemes (specializing Definition 22.11).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.Correct`: correctness (specializing
  Definition 22.11).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.AccurateBlaming`:
  accurate blaming (specializing Definition 22.13).
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.consistencyExperiment`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.consistencyGame`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.Consistent`: consistent threshold
  decryption (specializing Attack Game 22.6 & Definition 22.14).
* `Cslib.Crypto.Protocols.ThresholdDecryption.ccaADGameOn`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.ThresholdCCAADSecureOn`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.WordThresholdCCAADSecure`:
  threshold AD-only CCA security (Attack Game 22.5 & Definition 22.12).
* `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.Robust`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.robustnessExperiment`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.robustnessGame`,
  `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.OperationallyRobust`: robust
  threshold decryption and operational coalition filtering (Definition 22.15).

## Main results

* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.toPKEOf_correct`: reuse bridge to
  `Cslib.Crypto.PKE`.
* `Cslib.Crypto.Protocols.ThresholdDecryption.Scheme.Correct.honest_consistency`: on any honestly
  encrypted ciphertext, honest shares never trigger a consistency failure.
* `Scheme.AccurateBlaming.succProbability_robustnessExperiment_le`,
  `Scheme.no_honest_blaming_iff_accurateBlaming`:
  original structural robustness-to-consistency bound and exact empty-corruption blaming
  characterization.
* `Cslib.Crypto.Protocols.ThresholdDecryption.WordSchemeFamily.thresholdCPA_of_ccaAD`:
  threshold AD-only CCA security implies threshold CPA security.
* `WordSchemeFamily.operationallyRobust_of_accurateBlaming`:
  asymptotic robustness characterization (`AccurateBlaming` + `Consistent` implies
  `OperationallyRobust` whenever `shareDecrypt` and `threshold` are efficiently computable).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 22.3 (Definitions 22.11–22.15 and Attack Games 22.5–22.6,
  printed pp. 944–954 / PDF pp. 958–968) and Section 12.7.1 (printed p. 502).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdDecryption

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Threshold
open scoped NNReal ENNReal

/-! ### 1. Public-key threshold decryption schemes (Definition 22.11) -/

/-- Key material generated by a threshold decryption scheme's setup algorithm
([BonehShoup2023], Definition 22.11): public encryption key `pk`, share-verification key `vk`, and
per-party secret decryption key shares `sk`. -/
structure KeyMaterial (Party PK VK SK : Type) where
  /-- Public encryption key. -/
  pk : PK
  /-- Public share-verification key. -/
  vk : VK
  /-- Secret decryption key share for each party. -/
  sk : Party → SK

/-- Public view handed to a threshold adversary after corrupting a subset of parties: the public
encryption key `pk`, the share-verification key `vk`, and secret key shares only for corrupted
parties. -/
structure KeyView (Party PK VK SK : Type) where
  /-- Public encryption key. -/
  pk : PK
  /-- Public share-verification key. -/
  vk : VK
  /-- Secret decryption key shares revealed to the adversary (`none` for honest parties). -/
  corruptKeys : Party → Option SK

/-- Restrict full key material to the view of a corrupted coalition `corrupt`. -/
@[expose] def KeyMaterial.toView {Party PK VK SK : Type} [DecidableEq Party]
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party) : KeyView Party PK VK SK where
  pk := keys.pk
  vk := keys.vk
  corruptKeys := fun i => if i ∈ corrupt then some (keys.sk i) else none

/-- A `(threshold, |Party|)`-threshold public-key decryption scheme with associated data,
specializing [BonehShoup2023] Definition 22.11 (printed p. 944 / PDF p. 958) to a 5-algorithm
per-share-verifiable interface (`shareVerify` + `Option M`-valued `combine` in place of a single
combiner outputting `m | reject | blame(J*)`) with fixed finite party type `Party`. -/
structure Scheme (Party PK VK SK M AD C Share : Type)
    [Fintype Party] [DecidableEq Party] where
  /-- Reconstruction threshold `t`, satisfying `1 ≤ t ≤ |Party|`. -/
  threshold : ℕ
  /-- The threshold is at least `1`. -/
  threshold_pos : 1 ≤ threshold
  /-- The threshold is at most the total number of parties. -/
  threshold_le_card : threshold ≤ Fintype.card Party
  /-- Probabilistic key generation outputting `(pk, vk, sk)`. -/
  keyGen : ProbComp (KeyMaterial Party PK VK SK)
  /-- Probabilistic encryption taking `(pk, m, d)` and returning a ciphertext. -/
  encrypt : PK → M → AD → ProbComp C
  /-- Partial decryption taking `(pk, sk_i, c, d)` and returning a decryption share. -/
  shareDecrypt : PK → SK → C → AD → ProbComp Share
  /-- Deterministic share verification checking party `i`'s share against `(pk, vk, c, d)`. -/
  shareVerify : PK → VK → Party → C → AD → Share → Bool
  /-- Deterministic share-combining algorithm returning `some m` or rejection `none`. -/
  combine : PK → VK → C → AD → (Party → Option Share) → Option M

section Typed

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

section ShareMaps

variable {Party Share : Type}

/-- Package a party-indexed share function `σ` on coalition `J` into a partial map
`Party → Option Share`. -/
@[expose] def shareMap [DecidableEq Party] (J : Finset Party) (σ : Party → Share) :
    Party → Option Share :=
  fun i => if i ∈ J then some (σ i) else none

@[simp] theorem submittedParties_shareMap [Fintype Party] [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) :
    submittedParties (shareMap J σ) = J := by
  ext i
  simp [submittedParties, shareMap]

@[simp] theorem shareMap_apply_mem [DecidableEq Party] {J : Finset Party} {σ : Party → Share}
    {i : Party} (hi : i ∈ J) :
    shareMap J σ i = some (σ i) := by
  simp [shareMap, hi]

@[simp] theorem shareMap_apply_not_mem [DecidableEq Party] {J : Finset Party} {σ : Party → Share}
    {i : Party} (hi : i ∉ J) : shareMap J σ i = none := by
  simp [shareMap, hi]

@[simp] theorem restrictShares_shareMap [DecidableEq Party] (J : Finset Party)
    (σ : Party → Share) :
    restrictShares J (shareMap J σ) = shareMap J σ := by
  funext i
  by_cases hi : i ∈ J <;> simp [restrictShares, shareMap, hi]

end ShareMaps

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- A partial share map `shares` is valid for `(pk, vk, c, d)` when its support has cardinality
`E.threshold` and every present share passes `E.shareVerify`. -/
@[expose] def Scheme.ValidShareMap (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Prop :=
  (submittedParties shares).card = E.threshold ∧
    ∀ i σ, shares i = some σ → E.shareVerify pk vk i c d σ = true

/-- Boolean decision form of `Scheme.ValidShareMap`. -/
@[expose] def Scheme.validShareMapBool (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Bool :=
  decide ((submittedParties shares).card = E.threshold) &&
    decide (∀ i : Party, Option.elim (shares i) true (E.shareVerify pk vk i c d) = true)

theorem Scheme.validShareMapBool_eq_true_iff (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) :
    E.validShareMapBool pk vk c d shares = true ↔ E.ValidShareMap pk vk c d shares := by
  simp only [Scheme.validShareMapBool, Scheme.ValidShareMap, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hcard, hall⟩
    refine ⟨hcard, fun i σ hi => ?_⟩
    have h := hall i
    rw [hi] at h
    exact h
  · rintro ⟨hcard, hmem⟩
    refine ⟨hcard, fun i => ?_⟩
    cases h : shares i with
    | none => rfl
    | some σ => exact hmem i σ h

/-- Coalition-indexed share validity: `J` has cardinality `E.threshold` and every `i ∈ J` passes
`E.shareVerify`. -/
@[expose] def Scheme.ValidShareSet (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (J : Finset Party) (σ : Party → Share) : Prop :=
  J.card = E.threshold ∧ ∀ i ∈ J, E.shareVerify pk vk i c d (σ i) = true

@[simp] theorem Scheme.validShareMap_shareMap_iff (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (J : Finset Party) (σ : Party → Share) :
    E.ValidShareMap pk vk c d (shareMap J σ) ↔ E.ValidShareSet pk vk c d J σ := by
  simp only [Scheme.ValidShareMap, Scheme.ValidShareSet, submittedParties_shareMap]
  constructor
  · rintro ⟨hcard, hmem⟩
    exact ⟨hcard, fun i hi => hmem i (σ i) (by simp [shareMap, hi])⟩
  · rintro ⟨hcard, hmem⟩
    refine ⟨hcard, fun i s hi => ?_⟩
    by_cases h : i ∈ J
    · simp only [shareMap, h, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      exact hmem i h
    · simp [shareMap, h] at hi

/-- Correctness of a per-share-verifiable threshold decryption scheme (specializing
[BonehShoup2023] Definition 22.11, printed p. 944 / PDF p. 958): for every key tuple from
`keyGen`, every message `m` and associated data `d`, and every ciphertext `c` from
`encrypt pk m d`, every honest share from `shareDecrypt` passes `shareVerify`, and combining any
`threshold`-sized coalition of honest shares recovers `some m`. -/
@[expose] def Scheme.Correct (E : Scheme Party PK VK SK M AD C Share) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m d,
    ∀ c ∈ (ProbComp.eval (E.encrypt keys.pk m d)).support,
      (∀ i : Party, ∀ σ ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support,
        E.shareVerify keys.pk keys.vk i c d σ = true) ∧
      (∀ J : Finset Party, J.card = E.threshold → ∀ σ : Party → Share,
        (∀ i ∈ J, σ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support) →
        E.combine keys.pk keys.vk c d (shareMap J σ) = some m)

end Typed

section ToPKE

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Project a deterministic-share-decryption threshold scheme onto an ordinary `Cslib.Crypto.PKE`
for fixed associated data `d` and a fixed `threshold`-sized coalition `J`, using `KeyMaterial`
for the secret key. -/
@[expose] def Scheme.toPKEOf (E : Scheme Party PK VK SK M AD C Share)
    (detShareDecrypt : PK → SK → C → AD → Share) (d : AD) (J : Finset Party) :
    PKE (PK × VK) (KeyMaterial Party PK VK SK) M C where
  keyGen := do
    let keys ← E.keyGen
    return ((keys.pk, keys.vk), keys)
  encrypt pkvk m := E.encrypt pkvk.fst m d
  decrypt keys c :=
    E.combine keys.pk keys.vk c d
      (shareMap J (fun i => detShareDecrypt keys.pk (keys.sk i) c d))

/-- A correct threshold scheme with deterministic share decryption yields a `PKE.Correct`
public-key encryption scheme for any `threshold`-sized coalition `J` and associated data `d`. -/
theorem Scheme.toPKEOf_correct (E : Scheme Party PK VK SK M AD C Share)
    (detShareDecrypt : PK → SK → C → AD → Share)
    (hdet : ∀ pk sk c d, E.shareDecrypt pk sk c d = pure (detShareDecrypt pk sk c d))
    (d : AD) (J : Finset Party) (hJ : J.card = E.threshold)
    (hcorr : E.Correct) :
    (E.toPKEOf detShareDecrypt d J).Correct := by
  intro pair hpair m c hc
  dsimp only [Scheme.toPKEOf] at hpair hc ⊢
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpair hc
  obtain ⟨keys, hkeys, rfl⟩ := hpair
  have hcombine := (hcorr keys hkeys m d c hc).right J hJ
    (fun i => detShareDecrypt keys.pk (keys.sk i) c d)
  apply hcombine
  intro i _
  rw [hdet]
  simp

end ToPKE

/-! ### 2. Accurate blaming (Definition 22.13) -/

section AccurateBlaming

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Accurate blaming for a per-share-verifiable threshold decryption scheme (specializing
[BonehShoup2023] Definition 22.13, printed pp. 953–954 / PDF pp. 967–968): for every key tuple
from `keyGen`, every party `i`, and every ciphertext and associated data `(c, d)` (even invalid or
adversarially chosen ones), every share produced by an honest party's `shareDecrypt` passes
`shareVerify`. -/
@[expose] def Scheme.AccurateBlaming (E : Scheme Party PK VK SK M AD C Share) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ i : Party, ∀ c : C, ∀ d : AD,
    ∀ σ ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support,
      E.shareVerify keys.pk keys.vk i c d σ = true

/-- Parties whose submitted shares pass `shareVerify` for `(pk, vk, c, d)`. -/
@[expose] def Scheme.verifiedParties (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) : Finset Party :=
  Finset.univ.filter fun i =>
    (Option.elim (shares i) false (E.shareVerify pk vk i c d)) = true

@[simp] theorem Scheme.mem_verifiedParties (E : Scheme Party PK VK SK M AD C Share)
    (pk : PK) (vk : VK) (c : C) (d : AD) (shares : Party → Option Share) (i : Party) :
    i ∈ E.verifiedParties pk vk c d shares ↔
      ∃ σ, shares i = some σ ∧ E.shareVerify pk vk i c d σ = true := by
  simp only [Scheme.verifiedParties, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : shares i with
  | none => simp
  | some σ => simp

end AccurateBlaming

/-! ### 3. Typed Consistency (Attack Game 22.6) and Operational Robustness -/

section TypedGames

variable {Party PK VK SK M AD C Share : Type} [Fintype Party] [DecidableEq Party]

/-- Adversary output in Attack Game 22.6 ([BonehShoup2023]): a ciphertext, associated data, and
two candidate partial share maps. -/
structure ConsistencyOut (Party C AD Share : Type) where
  /-- Target ciphertext. -/
  ciphertext : C
  /-- Target associated data. -/
  associatedData : AD
  /-- First candidate partial share map. -/
  shares₁ : Party → Option Share
  /-- Second candidate partial share map. -/
  shares₂ : Party → Option Share

/-- Winning predicate of Attack Game 22.6 ([BonehShoup2023], printed p. 954 / PDF p. 968) under
the per-share-verifiable specialization: both share maps satisfy `ValidShareMap` (`threshold`-sized
domain with `shareVerify = true`) for `(ciphertext, associatedData)` and their `combine` outputs
differ. -/
@[expose] def Scheme.consistencyWin (E : Scheme Party PK VK SK M AD C Share)
    (keys : KeyMaterial Party PK VK SK) (out : ConsistencyOut Party C AD Share)
    [DecidableEq M] : Bool :=
  E.validShareMapBool keys.pk keys.vk out.ciphertext out.associatedData out.shares₁ &&
  E.validShareMapBool keys.pk keys.vk out.ciphertext out.associatedData out.shares₂ &&
  decide (E.combine keys.pk keys.vk out.ciphertext out.associatedData out.shares₁ ≠
    E.combine keys.pk keys.vk out.ciphertext out.associatedData out.shares₂)

/-- Typed single-parameter **Attack Game 22.6** (Consistent threshold decryption, [BonehShoup2023]):
generate all key material `(pk, vk, sk)`, hand it to the adversary, and test `consistencyWin`. -/
@[expose] def Scheme.consistencyExperiment (E : Scheme Party PK VK SK M AD C Share)
    [DecidableEq M]
    (adversary : KeyMaterial Party PK VK SK → ProbComp (ConsistencyOut Party C AD Share)) :
    Experiment := do
  let keys ← E.keyGen
  let out ← adversary keys
  return E.consistencyWin keys out

/-- **Honest consistency**: for any `Correct` scheme, any key tuple from `keyGen`, any honestly
encrypted ciphertext `c ← encrypt pk m d`, and any two `threshold`-sized coalitions `J₁, J₂`
whose shares are honestly drawn from `shareDecrypt`, both share maps are valid and `combine`
outputs agree (both equal `some m`), so `consistencyWin = false`. -/
theorem Scheme.Correct.honest_consistency (E : Scheme Party PK VK SK M AD C Share)
    [DecidableEq M] (hcorr : E.Correct)
    {keys : KeyMaterial Party PK VK SK} (hkeys : keys ∈ (ProbComp.eval E.keyGen).support)
    {m : M} {d : AD} {c : C} (hc : c ∈ (ProbComp.eval (E.encrypt keys.pk m d)).support)
    {J₁ J₂ : Finset Party} (hJ₁ : J₁.card = E.threshold) (hJ₂ : J₂.card = E.threshold)
    {σ₁ σ₂ : Party → Share}
    (hσ₁ : ∀ i ∈ J₁, σ₁ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support)
    (hσ₂ : ∀ i ∈ J₂, σ₂ i ∈ (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i) c d)).support) :
    E.ValidShareMap keys.pk keys.vk c d (shareMap J₁ σ₁) ∧
      E.ValidShareMap keys.pk keys.vk c d (shareMap J₂ σ₂) ∧
      E.consistencyWin keys ⟨c, d, shareMap J₁ σ₁, shareMap J₂ σ₂⟩ = false := by
  obtain ⟨hver, hcomb⟩ := hcorr keys hkeys m d c hc
  have hv₁ : E.ValidShareMap keys.pk keys.vk c d (shareMap J₁ σ₁) := by
    rw [E.validShareMap_shareMap_iff]
    exact ⟨hJ₁, fun i hi => hver i (σ₁ i) (hσ₁ i hi)⟩
  have hv₂ : E.ValidShareMap keys.pk keys.vk c d (shareMap J₂ σ₂) := by
    rw [E.validShareMap_shareMap_iff]
    exact ⟨hJ₂, fun i hi => hver i (σ₂ i) (hσ₂ i hi)⟩
  refine ⟨hv₁, hv₂, ?_⟩
  have hc₁ : E.combine keys.pk keys.vk c d (shareMap J₁ σ₁) = some m := hcomb J₁ hJ₁ σ₁ hσ₁
  have hc₂ : E.combine keys.pk keys.vk c d (shareMap J₂ σ₂) = some m := hcomb J₂ hJ₂ σ₂ hσ₂
  simp [Scheme.consistencyWin, hc₁, hc₂]

/-- Sample a table indexed by a finite type `Party` from `Party → ProbComp α` via
`OracleComp.pi`. -/
@[expose] noncomputable def samplePartyTable {α : Type} (f : Party → ProbComp α) :
    ProbComp (Party → α) := do
  let vec ← OracleComp.pi (fun i => f ((Fintype.equivFin Party).symm i))
  return fun p => vec (Fintype.equivFin Party p)

omit [DecidableEq Party] in
theorem mem_support_samplePartyTable_iff {α : Type} (f : Party → ProbComp α) (g : Party → α) :
    g ∈ (ProbComp.eval (samplePartyTable f)).support ↔
      ∀ p : Party, g p ∈ (ProbComp.eval (f p)).support := by
  simp only [samplePartyTable, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.mem_support_pi_iff]
  constructor
  · rintro ⟨vec, hvec, rfl⟩ p
    simpa using hvec (Fintype.equivFin Party p)
  · intro hg
    refine ⟨fun i => g ((Fintype.equivFin Party).symm i), fun i => hg _, ?_⟩
    funext p
    simp

section CanonicalSubset

omit [Fintype Party] in
/-- Canonical deterministic `k`-element subset of `S : Finset Party` chosen in `FinEnum.toList`
order. -/
@[expose] def canonicalSubset [FinEnum Party] (k : ℕ) (S : Finset Party) : Finset Party :=
  (((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).take k).toFinset

omit [Fintype Party] in
theorem canonicalSubset_subset [FinEnum Party] (k : ℕ) (S : Finset Party) :
    canonicalSubset k S ⊆ S := by
  intro i hi
  simp only [canonicalSubset, List.mem_toFinset] at hi
  have hmem := List.mem_of_mem_take hi
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  exact hmem.right

omit [Fintype Party] in
theorem card_canonicalSubset_eq [FinEnum Party] (k : ℕ) {S : Finset Party} (hk : k ≤ S.card) :
    (canonicalSubset k S).card = k := by
  have hnodup : (FinEnum.toList Party).Nodup := FinEnum.nodup_toList
  have hfiltNodup : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).Nodup :=
    hnodup.filter _
  have htakeNodup : (((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).take k).Nodup :=
    hfiltNodup.take
  have htoFinset : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).toFinset = S := by
    ext i
    simp [FinEnum.mem_toList]
  have hfiltLen : ((FinEnum.toList Party).filter (fun i => decide (i ∈ S))).length = S.card := by
    rw [← List.toFinset_card_of_nodup hfiltNodup, htoFinset]
  rw [canonicalSubset, List.toFinset_card_of_nodup htakeNodup, List.length_take, hfiltLen]
  exact Nat.min_eq_left hk

end CanonicalSubset

/-- Adversary output in the operational coalition-filtering robustness game: a target
`(ciphertext, associatedData)`, adversarial shares supplied by corrupted parties, and a candidate
`threshold`-sized coalition `targetSet` of verified parties. -/
structure RobustnessOut (Party C AD Share : Type) where
  /-- Target ciphertext. -/
  ciphertext : C
  /-- Target associated data. -/
  associatedData : AD
  /-- Shares supplied by corrupted parties. -/
  corruptShares : Party → Option Share
  /-- Candidate coalition chosen among verified parties. -/
  targetSet : Finset Party

/-- Typed adversary for the operational robustness game with partial decryption oracle access for
uncorrupted parties. -/
structure TypedRobustnessAdversary (Party PK VK SK C AD Share : Type) where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ProbComp (Finset Party)
  /-- Adaptive phase receiving `(pk, vk, corruptKeys)` and querying `shareDecrypt` on honest
  parties. -/
  attack : KeyView Party PK VK SK →
    ProbOracleComp (fun _ : Party × C × AD => Option Share) (RobustnessOut Party C AD Share)

/-- Typed partial-decryption oracle for `TypedRobustnessAdversary`: answers queries for
uncorrupted parties `i ∉ corrupt` with `some σ` and rejects `i ∈ corrupt` with `none`. -/
@[expose] def typedShareOracle (E : Scheme Party PK VK SK M AD C Share)
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party) :
    Party × C × AD → ProbComp (Option Share)
  | (i, c, d) =>
    if i ∈ corrupt then
      return none
    else do
      let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
      return some σ

/-- Winning condition of the operational robustness game:
1. either some honest party `i ∉ corrupt` fails `shareVerify` (false blaming / availability
   failure), or
2. `out.targetSet` is a `threshold`-sized subset of `verifiedParties` whose `combine` output
   disagrees with `combine` on `canonicalSubset E.threshold (univ \ corrupt)`. -/
@[expose] def Scheme.robustnessWin (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party] [DecidableEq M]
    (keys : KeyMaterial Party PK VK SK) (corrupt : Finset Party)
    (out : RobustnessOut Party C AD Share) (honestShares : Party → Share) : Bool :=
  let allShares : Party → Option Share :=
    fun i => if i ∈ corrupt then out.corruptShares i else some (honestShares i)
  let verified := E.verifiedParties keys.pk keys.vk out.ciphertext out.associatedData allShares
  let honestBlamed :=
    decide (∃ i : Party, i ∉ corrupt ∧
      E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData (honestShares i) = false)
  let honestSet := canonicalSubset E.threshold (Finset.univ \ corrupt)
  let targetDisagrees :=
    decide (out.targetSet.card = E.threshold ∧ out.targetSet ⊆ verified) &&
    decide (E.combine keys.pk keys.vk out.ciphertext out.associatedData
        (restrictShares out.targetSet allShares) ≠
      E.combine keys.pk keys.vk out.ciphertext out.associatedData
        (shareMap honestSet honestShares))
  honestBlamed || targetDisagrees

/-- Operational robustness experiment for a typed `Scheme`: the adversary statically chooses
`corrupt` leaving at least `E.threshold` honest parties, receives `(pk, vk)` and corrupted keys,
interacts with `typedShareOracle`, outputs `(c, d, corruptShares, targetSet)`, honest parties
generate `honestShares`, and `robustnessWin` tests for false blaming or inconsistent verified
combination. -/
@[expose] noncomputable def Scheme.robustnessExperiment (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party] [DecidableEq M]
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share) : Experiment := do
  let corrupt ← adversary.chooseCorrupt
  if E.threshold ≤ (Finset.univ \ corrupt).card then
    let keys ← E.keyGen
    let out ← ProbOracleComp.run (adversary.attack (keys.toView corrupt))
      (typedShareOracle E keys corrupt)
    let honestShares ← samplePartyTable
      (fun i => E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData)
    return E.robustnessWin keys corrupt out honestShares
  else
    return false

/-- Reduce a typed `TypedRobustnessAdversary` to a typed Attack Game 22.6 consistency adversary
by simulating `typedShareOracle` and `honestShares` using the full key material `keys`. -/
@[expose] noncomputable def Scheme.toConsistencyAdversary (E : Scheme Party PK VK SK M AD C Share)
    [FinEnum Party]
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share)
    (keys : KeyMaterial Party PK VK SK) : ProbComp (ConsistencyOut Party C AD Share) := do
  let corrupt ← adversary.chooseCorrupt
  let out : RobustnessOut Party C AD Share ←
    ProbOracleComp.run (adversary.attack (keys.toView corrupt)) (typedShareOracle E keys corrupt)
  let honestShares ← samplePartyTable
    (fun i => E.shareDecrypt keys.pk (keys.sk i)
      (RobustnessOut.ciphertext out) (RobustnessOut.associatedData out))
  let allShares : Party → Option Share :=
    fun i => if i ∈ corrupt then RobustnessOut.corruptShares out i else some (honestShares i)
  let honestSet := canonicalSubset E.threshold (Finset.univ \ corrupt)
  return ⟨RobustnessOut.ciphertext out, RobustnessOut.associatedData out,
    restrictShares (RobustnessOut.targetSet out) allShares, shareMap honestSet honestShares⟩

private theorem restrictShares_validShareMap {E : Scheme Party PK VK SK M AD C Share}
    {pk : PK} {vk : VK} {c : C} {d : AD} {allShares : Party → Option Share}
    {targetSet : Finset Party}
    (hcard : targetSet.card = E.threshold)
    (hsub : targetSet ⊆ E.verifiedParties pk vk c d allShares) :
    E.ValidShareMap pk vk c d (restrictShares targetSet allShares) := by
  have hdom : submittedParties (restrictShares targetSet allShares) = targetSet := by
    ext i
    simp only [mem_submittedParties, restrictShares]
    constructor
    · intro hi
      by_cases hmem : i ∈ targetSet
      · exact hmem
      · simp [hmem] at hi
    · intro hmem
      have hver := (E.mem_verifiedParties pk vk c d allShares i).mp (hsub hmem)
      rcases hver with ⟨σ, hσ, _⟩
      simp [hmem, hσ]
  refine ⟨by rw [hdom, hcard], fun i σ hi => ?_⟩
  by_cases hmem : i ∈ targetSet
  · simp only [restrictShares, hmem, ↓reduceIte] at hi
    rcases (E.mem_verifiedParties pk vk c d allShares i).mp (hsub hmem) with ⟨σ', hσ', hv⟩
    rw [hi] at hσ'
    cases hσ'
    exact hv
  · simp [restrictShares, hmem] at hi

private theorem robustnessWin_imp_consistencyWin
    {E : Scheme Party PK VK SK M AD C Share} [FinEnum Party] [DecidableEq M]
    (hblame : E.AccurateBlaming) {keys : KeyMaterial Party PK VK SK}
    (hkeys : keys ∈ (ProbComp.eval E.keyGen).support) {corrupt : Finset Party}
    (hthresh : E.threshold ≤ (Finset.univ \ corrupt).card)
    {out : RobustnessOut Party C AD Share} {honestShares : Party → Share}
    (hhonest : ∀ i, honestShares i ∈
      (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk i)
        out.ciphertext out.associatedData)).support)
    (hw : E.robustnessWin keys corrupt out honestShares = true) :
    E.consistencyWin keys
      ⟨out.ciphertext, out.associatedData,
        restrictShares out.targetSet
          (fun i => if i ∈ corrupt then out.corruptShares i else some (honestShares i)),
        shareMap (canonicalSubset E.threshold (Finset.univ \ corrupt)) honestShares⟩ = true := by
  have hnoblame : ∀ i, E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData
      (honestShares i) = true :=
    fun i => hblame keys hkeys i out.ciphertext out.associatedData (honestShares i) (hhonest i)
  have hblfalse : decide (∃ i : Party, i ∉ corrupt ∧
      E.shareVerify keys.pk keys.vk i out.ciphertext out.associatedData
        (honestShares i) = false) = false := by
    simp [hnoblame]
  simp only [Scheme.robustnessWin, hblfalse, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hcard, hsub⟩, hne⟩
  have hv₁ := restrictShares_validShareMap hcard hsub
  have hv₂ : E.ValidShareMap keys.pk keys.vk out.ciphertext out.associatedData
      (shareMap (canonicalSubset E.threshold (Finset.univ \ corrupt)) honestShares) := by
    rw [E.validShareMap_shareMap_iff]
    exact ⟨card_canonicalSubset_eq E.threshold hthresh, fun i _ => hnoblame i⟩
  simp only [Scheme.consistencyWin, Bool.and_eq_true, decide_eq_true_eq,
    E.validShareMapBool_eq_true_iff]
  exact ⟨⟨hv₁, hv₂⟩, hne⟩

/-- **Typed robustness-to-consistency bound** (original structural lemma, motivated by
[BonehShoup2023] Section 22.3.4.1, printed p. 953 / PDF p. 967): under accurate blaming, an
adversary's success probability in `robustnessExperiment` is at most the success probability of
`toConsistencyAdversary` in `consistencyExperiment`. -/
theorem Scheme.AccurateBlaming.succProbability_robustnessExperiment_le
    {E : Scheme Party PK VK SK M AD C Share} [FinEnum Party] [DecidableEq M]
    (hblame : E.AccurateBlaming)
    (adversary : TypedRobustnessAdversary Party PK VK SK C AD Share) :
    Game.succProbability (ProbComp.eval (E.robustnessExperiment adversary)) ≤
      Game.succProbability (ProbComp.eval
        (E.consistencyExperiment (E.toConsistencyAdversary adversary))) := by
  have hrob : ProbComp.eval (E.robustnessExperiment adversary) =
      (ProbComp.eval E.keyGen).bind fun keys =>
        (ProbComp.eval adversary.chooseCorrupt).bind fun corrupt =>
          if E.threshold ≤ (Finset.univ \ corrupt).card then
            (ProbComp.eval (ProbOracleComp.run (adversary.attack (keys.toView corrupt))
              (typedShareOracle E keys corrupt))).bind fun out =>
              (ProbComp.eval (samplePartyTable (fun i =>
                E.shareDecrypt keys.pk (keys.sk i) out.ciphertext out.associatedData))).bind
                fun honestShares => PMF.pure (E.robustnessWin keys corrupt out honestShares)
          else PMF.pure false := by
    rw [Scheme.robustnessExperiment, ProbComp.eval_bind]
    pmf_swap with corrupt
    by_cases h : E.threshold ≤ (Finset.univ \ corrupt).card
    · simp only [h, ↓reduceIte, pmf_norm]
    · simp only [h, ↓reduceIte, pmf_norm, PMF.bind_const]
  rw [hrob]
  simp only [Scheme.consistencyExperiment, Scheme.toConsistencyAdversary, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun keys hkeys =>
    Game.succProbability_bind_mono_on_support _ fun corrupt _ => ?_
  by_cases hthresh : E.threshold ≤ (Finset.univ \ corrupt).card
  · simp only [hthresh, ↓reduceIte]
    refine Game.succProbability_bind_mono_on_support _ fun out _ =>
      Game.succProbability_bind_mono_on_support _ fun honestShares hhonest => ?_
    have hmem := (mem_support_samplePartyTable_iff _ _).mp hhonest
    by_cases hw : E.robustnessWin keys corrupt out honestShares = true
    · simp [hw, robustnessWin_imp_consistencyWin hblame hkeys hthresh hmem hw]
    · simp [Game.succProbability, Bool.eq_false_iff.mpr hw]
  · simp [Game.succProbability, hthresh]

/-- **Exact typed blaming characterization** (original structural lemma, motivated by
[BonehShoup2023] Section 22.3.4.1, printed p. 953 / PDF p. 967): `E.AccurateBlaming` holds if and
only if every empty-corruption fixed-`(c, d)` robustness adversary has zero success probability
in `robustnessExperiment`. -/
theorem Scheme.no_honest_blaming_iff_accurateBlaming
    (E : Scheme Party PK VK SK M AD C Share) [FinEnum Party] [DecidableEq M] :
    E.AccurateBlaming ↔
      ∀ (c : C) (d : AD),
        let adv : TypedRobustnessAdversary Party PK VK SK C AD Share :=
          { chooseCorrupt := pure ∅
            attack := fun _ => pure ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ }
        Game.succProbability (ProbComp.eval (E.robustnessExperiment adv)) = 0 := by
  let mkAdv (c : C) (d : AD) : TypedRobustnessAdversary Party PK VK SK C AD Share :=
    { chooseCorrupt := pure ∅
      attack := fun _ => pure ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ }
  have hcard : E.threshold ≤ (Finset.univ \ (∅ : Finset Party)).card := by
    simpa using E.threshold_le_card
  have hzero_iff : ∀ c d,
      Game.succProbability (ProbComp.eval (E.robustnessExperiment (mkAdv c d))) = 0 ↔
        true ∉ (ProbComp.eval (E.robustnessExperiment (mkAdv c d))).support := by
    intro c d
    rw [Game.succProbability, ENNReal.toNNReal_eq_zero_iff]
    simp [PMF.apply_ne_top, PMF.mem_support_iff]
  constructor
  · intro hblame c d
    refine (hzero_iff c d).mpr fun hmem => ?_
    simp only [Scheme.robustnessExperiment, mkAdv, ProbComp.eval_bind, ProbComp.eval_pure,
      hcard, ↓reduceIte, ProbOracleComp.run_pure, pure_bind, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨keys, hkeys, hs, hhs, hwin⟩
    have hnoblame : ∀ j, E.shareVerify keys.pk keys.vk j c d (hs j) = true :=
      fun j => hblame keys hkeys j c d (hs j) ((mem_support_samplePartyTable_iff _ _).mp hhs j)
    have heq : restrictShares (canonicalSubset E.threshold Finset.univ)
        (fun j => if j ∈ (∅ : Finset Party) then none else some (hs j)) =
        shareMap (canonicalSubset E.threshold (Finset.univ \ ∅)) hs := by
      funext j; by_cases hj : j ∈ canonicalSubset E.threshold Finset.univ <;>
        simp [restrictShares, shareMap, hj]
    dsimp only [Scheme.robustnessWin] at hwin
    rw [heq] at hwin
    simp [hnoblame] at hwin
  · intro hno keys hkeys i c d σ hσ
    by_contra hbad
    have hbad' : E.shareVerify keys.pk keys.vk i c d σ = false := Bool.eq_false_iff.mpr hbad
    choose defaultShare hdefault using
      fun j => (ProbComp.eval (E.shareDecrypt keys.pk (keys.sk j) c d)).support_nonempty
    let hs : Party → Share := fun j => if j = i then σ else defaultShare j
    have hhs : hs ∈ (ProbComp.eval (samplePartyTable
        (fun j => E.shareDecrypt keys.pk (keys.sk j) c d))).support := by
      rw [mem_support_samplePartyTable_iff]
      intro j; by_cases hj : j = i <;> simp [hs, hj, hσ, hdefault]
    have hwin : E.robustnessWin keys ∅
        ⟨c, d, fun _ => none, canonicalSubset E.threshold Finset.univ⟩ hs = true := by
      simp only [Scheme.robustnessWin, Finset.notMem_empty, not_false_eq_true, true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨i, by simp [hs, hbad']⟩
    have hmem : true ∈ (ProbComp.eval (E.robustnessExperiment (mkAdv c d))).support := by
      simp only [Scheme.robustnessExperiment, mkAdv, ProbComp.eval_bind, ProbComp.eval_pure,
        hcard, ↓reduceIte, ProbOracleComp.run_pure, pure_bind, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨keys, hkeys, hs, hhs, hwin.symm⟩
    exact (hzero_iff c d).mp (hno c d) hmem

end TypedGames

/-! ### 4. Word-level asymptotic threshold decryption (Attack Games 22.5–22.6,
Definitions 22.12, 22.14, 22.15) -/

section Encodings

/-- Encode a `Finset Party` via its characteristic bit-table `Party → Bool`. -/
@[expose] noncomputable def encFinset (Party : Type) [Fintype Party] [DecidableEq Party] :
    Finset Party ↪ List Bool :=
  (⟨fun S i => decide (i ∈ S), fun S T h => by
    ext i
    have hi := congrFun h i
    simpa using hi⟩ : Finset Party ↪ (Party → Bool)).trans (encPi encBool)

@[simp] theorem encFinset_apply {Party : Type} [Fintype Party] [DecidableEq Party]
    (S : Finset Party) :
    encFinset Party S = encPi encBool (fun i => decide (i ∈ S)) := rfl

/-- Decode a bit word as a `Party` by scanning `FinEnum.toList Party`. -/
@[expose] def decodeParty (Party : Type) [FinEnum Party]
    (w : List Bool) : Option Party :=
  (FinEnum.toList Party).find? (fun i => encFinEnum Party i == w)

@[simp] theorem decodeParty_encFinEnum (Party : Type) [FinEnum Party]
    (i : Party) :
    decodeParty Party (encFinEnum Party i) = some i := by
  have hnodup : (FinEnum.toList Party).Nodup := FinEnum.nodup_toList
  have hmem : i ∈ FinEnum.toList Party := FinEnum.mem_toList i
  have huniq : ∀ j ∈ FinEnum.toList Party, (encFinEnum Party j == encFinEnum Party i) = true →
      j = i := by
    intro j _ hj
    exact (encFinEnum Party).injective (beq_iff_eq.mp hj)
  have hfind : ∃ x, (FinEnum.toList Party).find?
      (fun j => encFinEnum Party j == encFinEnum Party i) = some x ∧ x = i := by
    obtain ⟨x, hx⟩ : ∃ x, (FinEnum.toList Party).find?
        (fun j => encFinEnum Party j == encFinEnum Party i) = some x := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨i, hmem, by simp⟩
    have hxmem := List.mem_of_find?_eq_some hx
    have hxp := List.find?_some hx
    exact ⟨x, hx, huniq x hxmem hxp⟩
  rcases hfind with ⟨x, hx, rfl⟩
  exact hx

theorem computableInPolyTime_decodeParty (Party : Type) [FinEnum Party] :
    ComputableInPolyTime (decodeParty Party) encBits (encOption (encFinEnum Party)) := by
  have _ : ComputableInPolyTime (fun p : List Bool × Party => encFinEnum Party p.snd)
      (encProd encBits (encFinEnum Party)) encBits :=
    ComputableInPolyTime.encoding_comp (by realize_ppt)
  refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.const (FinEnum.toList Party))
    ((by realize_ppt : ComputableInPolyTime
      (fun p : List Bool × Party => decide (encFinEnum Party p.snd = p.fst))
      (encProd encBits (encFinEnum Party)) encBool).of_enc_eq fun p => by
        cases h : encFinEnum Party p.snd == p.fst <;> simp_all [beq_iff_eq])

@[local fun_prop]
theorem computableInPolyTime_mem_encFinset {Party : Type} [Fintype Party] [DecidableEq Party]
    {γ : Type} {encIn : γ ↪ List Bool} {S : γ → Finset Party} {i : γ → Party}
    {encP : Party ↪ List Bool}
    (hS : ComputableInPolyTime S encIn (encFinset Party))
    (hi : ComputableInPolyTime i encIn encP) :
    ComputableInPolyTime (fun a => decide (i a ∈ S a)) encIn encBool := by
  have hS' : ComputableInPolyTime (fun a j => decide (j ∈ S a)) encIn (encPi encBool) :=
    hS.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.pi_apply' hS' hi

private theorem computableInPolyTime_sdiff_univ_encFinset {Party : Type} [Fintype Party]
    [DecidableEq Party] :
    ComputableInPolyTime (fun S : Finset Party => Finset.univ \ S)
      (encFinset Party) (encFinset Party) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_canonicalSubset {Party : Type} [Fintype Party]
    [DecidableEq Party] [FinEnum Party] :
    ComputableInPolyTime (fun p : ℕ × Finset Party => canonicalSubset p.fst p.snd)
      (encProd encUnary (encFinset Party)) (encFinset Party) := by
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × Finset Party => (FinEnum.toList Party).filter (fun i => decide (i ∈ p.snd)))
      (encProd encUnary (encFinset Party)) (encList (encFinEnum Party)) := by realize_ppt
  have htake : ComputableInPolyTime
      (fun p : ℕ × Finset Party =>
        ((FinEnum.toList Party).filter (fun i => decide (i ∈ p.snd))).take p.fst)
      (encProd encUnary (encFinset Party)) (encList (encFinEnum Party)) := by
    exact (ComputableInPolyTime.takeUnary (encFinEnum Party)).comp (hfilt.prod (by realize_ppt))
  refine (ComputableInPolyTime.pi fun i =>
    (htake.anyWithInput (test := fun _ j => decide (j = i)) (by realize_ppt)).of_enc_eq
      fun p => congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp [canonicalSubset]) :
    ComputableInPolyTime
      (fun p : ℕ × Finset Party => fun i : Party => decide (i ∈ canonicalSubset p.fst p.snd))
      (encProd encUnary (encFinset Party)) (encPi encBool)).of_enc_eq fun _ => rfl

/-- Bit-string encoding of a party-indexed table of optional bit strings. -/
noncomputable abbrev encPartyOptionWords (Party : Type) [Fintype Party] :
    (Party → Option (List Bool)) ↪ List Bool :=
  encPi (encOption encBits)

section
variable {Party : Type} [Fintype Party]
noncomputable section

/-- Bit-string encoding of `KeyMaterial Party (List Bool) (List Bool) (List Bool)`. -/
enc_structure encKeyMaterial : KeyMaterial Party (List Bool) (List Bool) (List Bool) where
  pk : encBits, vk : encBits, sk : (encPi (Index := Party) encBits)

/-- Bit-string encoding of `KeyView Party (List Bool) (List Bool) (List Bool)`. -/
enc_structure encKeyView : KeyView Party (List Bool) (List Bool) (List Bool) where
  pk : encBits, vk : encBits, corruptKeys : (encPartyOptionWords Party)

/-- Bit-string encoding of `ConsistencyOut Party (List Bool) (List Bool) (List Bool)`. -/
enc_structure encConsistencyOut :
    ConsistencyOut Party (List Bool) (List Bool) (List Bool) where
  ciphertext : encBits, associatedData : encBits,
  shares₁ : (encPartyOptionWords Party), shares₂ : (encPartyOptionWords Party)

section
variable [DecidableEq Party]

/-- Bit-string encoding of `RobustnessOut Party (List Bool) (List Bool) (List Bool)`. -/
enc_structure encRobustnessOut :
    RobustnessOut Party (List Bool) (List Bool) (List Bool) where
  ciphertext : encBits, associatedData : encBits,
  corruptShares : (encPartyOptionWords Party), targetSet : (encFinset Party)

end
end
end

end Encodings

/-! ### 5. Word-level scheme families, Attack Game 22.5, Definitions 22.12, 22.14, 22.15 -/

section Asymptotic

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- A word-level threshold decryption scheme at a single security parameter. -/
abbrev WordScheme (Party : Type) [Fintype Party] [DecidableEq Party] : Type :=
  Scheme Party (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- A family of word-level threshold decryption schemes indexed by security parameter `n : ℕ`. -/
abbrev WordSchemeFamily (Party : Type) [Fintype Party] [DecidableEq Party] : Type :=
  ℕ → WordScheme Party

/-- Oracle operation channels in Attack Game 22.5 ([BonehShoup2023]): encryption challenge queries
`.encrypt` and partial decryption share queries `.shareDecrypt`. -/
inductive ThresholdCCAOp where
  /-- Left-or-right challenge encryption query `(m₀, m₁, d)`. -/
  | encrypt
  /-- Partial decryption query `(i, c, d)`. -/
  | shareDecrypt
  deriving DecidableEq, Repr

instance : FinEnum ThresholdCCAOp :=
  FinEnum.ofList [.encrypt, .shareDecrypt] (by rintro (_ | _) <;> decide)

/-- Adaptive threshold AD-only CCA adversary ([BonehShoup2023], Attack Game 22.5): chooses a
static corrupted coalition `corrupt`, then receives `(pk, vk, corruptKeys)` and interacts with
`ThresholdCCAOp` oracle before outputting a bit. -/
structure CCAADAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Adaptive distinguishing phase with encryption and partial-decryption oracle access. -/
  attack : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) →
    FunctionOracleComp ThresholdCCAOp Bool

/-- Uniform strict PPT admissibility for `CCAADAdversary`. -/
structure CCAADAdversary.IsPPT (adversary : CCAADAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT in `n`. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Attack phase is uniform strict oracle PPT in `(n, view)`. -/
  attack : IsOraclePPTOn (encProd encUnary encKeyView) encBool
    (fun p => adversary.attack p.fst p.snd)

/-- Challenger state for Attack Game 22.5 tracking associated data values submitted in valid
`.encrypt` queries so later `.shareDecrypt` queries cannot reuse them. -/
structure CCAADState where
  /-- Associated data values submitted in valid `.encrypt` queries so far. -/
  encADs : List (List Bool)
  deriving DecidableEq, Repr

/-- Stateful oracle handler for Attack Game 22.5 ([BonehShoup2023], printed p. 952 / PDF p. 966;
matching Section 12.7.1, printed p. 502):
* `.encrypt`: decodes `(m₀, m₁, d)` via `undelimit`/`dropDelimited`; if `valid m₀ m₁`, records `d`
  in `encADs`, encrypts `if bit then m₁ else m₀` under `d`, and returns `encOption encBits
  (some ct)`; otherwise returns `[]`. Earlier `.shareDecrypt` queries on `d` do not block
  `.encrypt`.
* `.shareDecrypt`: decodes `(partyWord, c, d)`; if `partyWord` decodes to `some i` with
  `i ∉ corrupt` and `d ∉ encADs`, runs `E.shareDecrypt keys.pk (keys.sk i) c d` and returns
  `encOption encBits (some σ)`; otherwise returns `[]`. -/
@[expose] def ccaADOracle [FinEnum Party] (E : WordScheme Party)
    (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool))
    (corrupt : Finset Party) (valid : List Bool → List Bool → Bool) (bit : Bool)
    (request : ThresholdCCAOp × List Bool) : StateT CCAADState ProbComp (List Bool) :=
  fun state =>
    match request.fst with
    | .encrypt =>
      let m₀ := undelimit request.snd
      let rest := dropDelimited request.snd
      let m₁ := undelimit rest
      let d := dropDelimited rest
      if valid m₀ m₁ then do
        let ct ← E.encrypt keys.pk (if bit then m₁ else m₀) d
        return (encOption encBits (some ct), { encADs := d :: state.encADs })
      else
        return ([], state)
    | .shareDecrypt =>
      let partyWord := undelimit request.snd
      let rest := dropDelimited request.snd
      let c := undelimit rest
      let d := dropDelimited rest
      match decodeParty Party partyWord with
      | none => return ([], state)
      | some i =>
        if !(decide (i ∈ corrupt)) && !(state.encADs.contains d) then do
          let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
          return (encOption encBits (some σ), state)
        else
          return ([], state)

/-- **Attack Game 22.5** (Threshold AD-only CCA experiment, [BonehShoup2023], printed p. 952 /
PDF p. 966): samples `corrupt ← adversary.chooseCorrupt n`, checks `corrupt.card < (F n).threshold`
(returning `false` in both worlds otherwise), runs `keyGen`, hands `keys.toView corrupt` to
`adversary.attack` against `ccaADOracle`, and outputs the adversary's bit. Fixed
`(Party, threshold)` per `n`, `corrupt.card < (F n).threshold` (vs. `|L| = t - 1`), and
single-party honest-only `.shareDecrypt` queries (simulating Attack Game 22.5's all-`N`-shares
query when `shareDecrypt` is PPT) specialize the source game. -/
@[expose] noncomputable def ccaADGameOn [FinEnum Party] (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) (adversary : CCAADAdversary Party)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if corrupt.card < (F n).threshold then
    let keys ← (F n).keyGen
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ccaADOracle (F n) keys corrupt (valid n) bit))
      (adversary.attack n (keys.toView corrupt))).run { encADs := [] }
    return out.fst
  else
    return false

/-- **Definition 22.12** (Threshold AD-only CCA security with admissibility predicate `valid`,
[BonehShoup2023], Attack Game 22.5 & Definition 22.12, printed p. 952 / PDF p. 966): specializes the
source to fixed `(Party, threshold)`, static corruptions `corrupt.card < (F n).threshold` (vs.
`|L| = t - 1`), single-party honest-only `.shareDecrypt` oracle queries (simulating Attack Game
22.5's all-`N`-shares query when `shareDecrypt` is PPT), and uniform strict oracle-PPT
adversaries. -/
@[expose] def WordSchemeFamily.ThresholdCCAADSecureOn [FinEnum Party] (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary false n))
    (fun adversary n => ProbComp.eval (ccaADGameOn F valid adversary true n))
    (CCAADAdversary.IsPPT (Party := Party))

/-- Standard equal-length threshold AD-only CCA security (`m₀.length == m₁.length`). -/
abbrev WordSchemeFamily.WordThresholdCCAADSecure [FinEnum Party] (F : WordSchemeFamily Party) :
    Prop :=
  F.ThresholdCCAADSecureOn (fun _ m₀ m₁ => m₀.length == m₁.length)

/-! #### Threshold CPA specialization & embedding into Attack Game 22.5 -/

/-- First-stage output of a threshold CPA adversary: challenge pair `(m₀, m₁)`, associated data,
and saved state. -/
structure CPAChoice where
  /-- Left challenge plaintext. -/
  m₀ : List Bool
  /-- Right challenge plaintext. -/
  m₁ : List Bool
  /-- Challenge associated data. -/
  associatedData : List Bool
  /-- Saved state passed to the guessing stage. -/
  state : List Bool

/-- Bit-string encoding of `CPAChoice`. -/
enc_structure encCPAChoice : CPAChoice where
  m₀ : encBits, m₁ : encBits, associatedData : encBits, state : encBits

/-- Threshold chosen-plaintext adversary (0 partial decryption queries, single challenge). -/
structure ThresholdCPAAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Choose challenge pair, associated data, and saved state given `(n, view)`. -/
  choose : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) → ProbComp CPAChoice
  /-- Output distinguishing bit given `(n, state, ct)`. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for `ThresholdCPAAdversary`. -/
structure ThresholdCPAAdversary.IsPPT (adversary : ThresholdCPAAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Challenge selection is uniform strict PPT. -/
  choose : IsPPTOn (encProd encUnary encKeyView) encCPAChoice
    (fun p => adversary.choose p.fst p.snd)
  /-- Guessing stage is uniform strict PPT. -/
  guess : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Single-challenge threshold CPA experiment (no partial decryption oracle). -/
@[expose] def cpaGameOn (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) (adversary : ThresholdCPAAdversary Party)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if corrupt.card < (F n).threshold then
    let keys ← (F n).keyGen
    let choice ← adversary.choose n (keys.toView corrupt)
    if valid n choice.m₀ choice.m₁ then
      let ct ← (F n).encrypt keys.pk (if bit then choice.m₁ else choice.m₀) choice.associatedData
      adversary.guess n choice.state ct
    else
      return false
  else
    return false

/-- Threshold CPA security with challenge admissibility predicate `valid`. -/
@[expose] def WordSchemeFamily.ThresholdCPASecureOn (F : WordSchemeFamily Party)
    (valid : ℕ → List Bool → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (cpaGameOn F valid adversary false n))
    (fun adversary n => ProbComp.eval (cpaGameOn F valid adversary true n))
    (ThresholdCPAAdversary.IsPPT (Party := Party))

/-- Polynomial prefix length bound used by `ThresholdCPAAdversary.toCCAADAdversary` to read the
full challenge ciphertext reply from the `.encrypt` oracle under strict oracle PPT. -/
private def cpaReplyLimit (c d n pkLen m₀Len m₁Len adLen : ℕ) : ℕ :=
  c * (2 * n + 2 * pkLen + 2 * (m₀Len + m₁Len) + 2 * adLen + 20) ^ d + 1

/-- Embed a 0-decryption-query `ThresholdCPAAdversary` as a single-`.encrypt`-query
`CCAADAdversary`, taking polynomial reply-length parameters `(c, d)` from `encrypt`. -/
noncomputable def ThresholdCPAAdversary.toCCAADAdversary
    (adversary : ThresholdCPAAdversary Party) (c d : ℕ) : CCAADAdversary Party where
  chooseCorrupt := adversary.chooseCorrupt
  attack n view := do
    let choice ← ProbOracleComp.sample (adversary.choose n view)
    let ctOpt ← List.take
      (cpaReplyLimit c d n view.pk.length choice.m₀.length choice.m₁.length
        choice.associatedData.length) <$>
      ProbOracleComp.query (spec := fun _ : ThresholdCCAOp × List Bool => List Bool)
        (.encrypt, encProd encBits (encProd encBits encBits)
          (choice.m₀, choice.m₁, choice.associatedData))
    if ctOpt.isEmpty then
      return false
    else
      ProbOracleComp.sample (adversary.guess n choice.state ctOpt.tail)

theorem ThresholdCPAAdversary.IsPPT.toCCAADAdversary
    {adversary : ThresholdCPAAdversary Party} (hA : adversary.IsPPT) (c d : ℕ) :
    (adversary.toCCAADAdversary c d).IsPPT := by
  refine ⟨hA.chooseCorrupt, ?_⟩
  have := hA.choose
  have := hA.guess
  have hisEmpty : ComputableInPolyTime (fun bs : List Bool => bs.isEmpty) encBits encBool :=
    (ComputableInPolyTime.listIsEmpty' encBool).comp ComputableInPolyTime.bitsToList
  have htail : ComputableInPolyTime (fun bs : List Bool => bs.tail) encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.listTail encBool).comp ComputableInPolyTime.bitsToList)
  realize_ppt [ThresholdCPAAdversary.toCCAADAdversary, cpaReplyLimit]

/-- Input encoding for `WordScheme.encrypt`: `(1ⁿ, pk, m, d)`. -/
abbrev encEncryptInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

theorem eval_ccaADGameOn_toCCAADAdversary [FinEnum Party]
    (F : WordSchemeFamily Party) (valid : ℕ → List Bool → List Bool → Bool)
    (adversary : ThresholdCPAAdversary Party) (bit : Bool) (n : ℕ)
    {c d : ℕ}
    (hlen : ∀ (k : ℕ) (pk m ad ct : List Bool),
      ct ∈ (ProbComp.eval ((F k).encrypt pk m ad)).support →
      ct.length ≤ c * ((encEncryptInput (k, pk, m, ad)).length + 1) ^ d) :
    ProbComp.eval (ccaADGameOn F valid (adversary.toCCAADAdversary c d) bit n) =
      ProbComp.eval (cpaGameOn F valid adversary bit n) := by
  simp only [ccaADGameOn, cpaGameOn, ThresholdCPAAdversary.toCCAADAdversary, ProbComp.eval_bind]
  congr 1
  funext corrupt
  by_cases hcard : corrupt.card < (F n).threshold
  · simp only [hcard, ↓reduceIte, ProbComp.eval_bind]
    congr 1
    funext keys
    simp only [runWith_norm, pmf_norm, ccaADOracle, undelimit_delimit_append,
      dropDelimited_delimit_append, encProd_apply, encBits_apply]
    congr 1
    funext choice
    by_cases hv : valid n choice.m₀ choice.m₁ = true
    · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm]
      ext out
      simp only [PMF.bind_apply]
      refine tsum_congr fun ct => ?_
      by_cases hct : ct ∈ (ProbComp.eval ((F n).encrypt keys.pk
          (if bit then choice.m₁ else choice.m₀) choice.associatedData)).support
      · have hctlen := hlen n keys.pk (if bit then choice.m₁ else choice.m₀)
          choice.associatedData ct hct
        have hsize : (encEncryptInput (n, keys.pk, (if bit then choice.m₁ else choice.m₀),
            choice.associatedData)).length + 1 ≤
            2 * n + 2 * keys.pk.length + 2 * (choice.m₀.length + choice.m₁.length) +
              2 * choice.associatedData.length + 20 := by
          have hm : (if bit then choice.m₁ else choice.m₀).length ≤
              choice.m₀.length + choice.m₁.length := by
            cases bit <;> simp
          simp only [encEncryptInput]
          enc_len
        have htake : List.take
            (cpaReplyLimit c d n (keys.toView corrupt).pk.length choice.m₀.length choice.m₁.length
              choice.associatedData.length)
            (encOption encBits (some ct)) = encOption encBits (some ct) := by
          rw [List.take_of_length_le]
          simp only [encOption_some, List.length_cons, cpaReplyLimit, KeyMaterial.toView,
            encBits_apply]
          have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
          omega
        rw [htake]
        simp only [encOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, runWith_norm, pmf_norm]
        congr 1
        rw [← PMF.bind_apply _ (fun a : Bool × CCAADState => PMF.pure a.fst), PMF.bind_map]
        simp only [Function.comp_def, PMF.bind_pure, encBits_apply]
      · have hzero : (ProbComp.eval ((F n).encrypt keys.pk
            (if bit then choice.m₁ else choice.m₀) choice.associatedData)) ct = 0 :=
          not_not.mp ((not_congr (PMF.mem_support_iff _ _)).mp hct)
        simp [hzero]
    · have hvf : valid n choice.m₀ choice.m₁ = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
        List.take_nil, List.isEmpty_nil]
  · simp [hcard]

/-- **Threshold AD-only CCA security implies threshold CPA security** under any challenge
admissibility predicate `valid` when `F`'s encryption algorithm is uniform strict PPT. -/
theorem WordSchemeFamily.thresholdCPA_of_ccaAD [FinEnum Party]
    {F : WordSchemeFamily Party} {valid : ℕ → List Bool → List Bool → Bool}
    (h : F.ThresholdCCAADSecureOn valid)
    (hencrypt : IsPPTOn encEncryptInput encBits
      (fun ⟨n, pk, m, d⟩ => (F n).encrypt pk m d)) :
    F.ThresholdCPASecureOn valid := by
  obtain ⟨c, d, hlen⟩ := hencrypt.length_le
  have hlen' : ∀ (k : ℕ) (pk m ad ct : List Bool),
      ct ∈ (ProbComp.eval ((F k).encrypt pk m ad)).support →
      ct.length ≤ c * ((encEncryptInput (k, pk, m, ad)).length + 1) ^ d :=
    fun k pk m ad ct hct => hlen (k, pk, m, ad) ct hct
  intro adversary hA
  have hsec := h (adversary.toCCAADAdversary c d) (hA.toCCAADAdversary c d)
  simpa only [eval_ccaADGameOn_toCCAADAdversary F valid adversary false _ hlen',
    eval_ccaADGameOn_toCCAADAdversary F valid adversary true _ hlen'] using hsec

/-! #### Attack Game 22.6 & Definition 22.14 (Consistent threshold decryption) -/

/-- Word-level consistency adversary (Attack Game 22.6, [BonehShoup2023]). -/
abbrev ConsistencyAdversary (Party : Type) : Type :=
  ℕ → KeyMaterial Party (List Bool) (List Bool) (List Bool) →
    ProbComp (ConsistencyOut Party (List Bool) (List Bool) (List Bool))

/-- Uniform strict PPT admissibility for `ConsistencyAdversary`. -/
@[expose] def ConsistencyAdversary.IsPPT (adversary : ConsistencyAdversary Party) : Prop :=
  IsPPTOn (encProd encUnary encKeyMaterial) encConsistencyOut
    (fun p => adversary p.fst p.snd)

/-- **Attack Game 22.6** at security parameter `n`. -/
@[expose] def consistencyGame (F : WordSchemeFamily Party)
    (adversary : ConsistencyAdversary Party) (n : ℕ) : ProbComp Bool :=
  (F n).consistencyExperiment (adversary n)

/-- **Definition 22.14** (Consistent threshold decryption, [BonehShoup2023], Attack Game 22.6 &
Definition 22.14, printed p. 954 / PDF p. 968): every uniform strict PPT consistency adversary
succeeds with negligible probability, specialized to fixed `(Party, threshold)` and per-share
`ValidShareMap` validity (`shareVerify = true`). -/
@[expose] def WordSchemeFamily.Consistent (F : WordSchemeFamily Party) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (consistencyGame F adversary n))
    (fun _ _ => PMF.pure false)
    (ConsistencyAdversary.IsPPT (Party := Party))

theorem WordSchemeFamily.consistent_iff_negligible (F : WordSchemeFamily Party) :
    F.Consistent ↔
      ∀ adversary : ConsistencyAdversary Party, adversary.IsPPT →
        Negligible (fun n => Game.succProbability
          (ProbComp.eval (consistencyGame F adversary n))) :=
  Game.indistinguishable_pure_false_iff _ _

/-! #### Definition 22.15 (Robust threshold decryption) & Characterization -/

/-- Uniform accurate blaming across all security parameters (Definition 22.13, printed
pp. 953–954 / PDF pp. 967–968). -/
@[expose] def WordSchemeFamily.AccurateBlaming (F : WordSchemeFamily Party) : Prop :=
  ∀ n, (F n).AccurateBlaming

/-- **Definition 22.15** (Robust threshold decryption, [BonehShoup2023], printed p. 954 /
PDF p. 968): a scheme family is robust when it satisfies both accurate blaming and consistency. -/
@[expose] def WordSchemeFamily.Robust (F : WordSchemeFamily Party) : Prop :=
  F.AccurateBlaming ∧ F.Consistent

/-- Word-level adversary for the operational coalition-filtering robustness game. -/
structure WordRobustnessAdversary (Party : Type) [Fintype Party] [DecidableEq Party] where
  /-- Static choice of corrupted parties. -/
  chooseCorrupt : ℕ → ProbComp (Finset Party)
  /-- Adaptive phase receiving `(n, view)` with partial decryption oracle access (`Unit` channel)
  for uncorrupted parties. -/
  attack : ℕ → KeyView Party (List Bool) (List Bool) (List Bool) →
    FunctionOracleComp Unit (RobustnessOut Party (List Bool) (List Bool) (List Bool))

/-- Uniform strict PPT admissibility for `WordRobustnessAdversary`. -/
structure WordRobustnessAdversary.IsPPT (adversary : WordRobustnessAdversary Party) : Prop where
  /-- Corruption selection is uniform strict PPT. -/
  chooseCorrupt : IsPPTOn encUnary (encFinset Party) adversary.chooseCorrupt
  /-- Attack phase is uniform strict oracle PPT. -/
  attack : IsOraclePPTOn (encProd encUnary encKeyView) encRobustnessOut
    (fun p => adversary.attack p.fst p.snd)

/-- Word-level partial decryption oracle for `wordShareOracle`: decodes `(partyWord, c, d)` via
`undelimit`/`dropDelimited` and `decodeParty`; rejects malformed parties or `i ∈ corrupt` with `[]`,
otherwise runs `E.shareDecrypt keys.pk (keys.sk i) c d` and returns `encOption encBits (some σ)`. -/
@[expose] def wordShareOracle [FinEnum Party] (E : WordScheme Party)
    (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool)) (corrupt : Finset Party)
    (request : Unit × List Bool) : StateT Unit ProbComp (List Bool) :=
  fun s =>
    let partyWord := undelimit request.snd
    let rest := dropDelimited request.snd
    let c := undelimit rest
    let d := dropDelimited rest
    match decodeParty Party partyWord with
    | none => pure ([], s)
    | some i =>
      if decide (i ∈ corrupt) then
        pure ([], s)
      else do
        let σ ← E.shareDecrypt keys.pk (keys.sk i) c d
        pure (encOption encBits (some σ), s)

/-- Operational coalition-filtering robustness game at security parameter `n`. -/
@[expose] noncomputable def robustnessGame [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : WordRobustnessAdversary Party) (n : ℕ) : ProbComp Bool := do
  let corrupt ← adversary.chooseCorrupt n
  if (F n).threshold ≤ (Finset.univ \ corrupt).card then
    let keys ← (F n).keyGen
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordShareOracle (F n) keys corrupt))
      (adversary.attack n (keys.toView corrupt))).run ()
    let honestShares ← samplePartyTable
      (fun i => (F n).shareDecrypt keys.pk (keys.sk i) out.fst.ciphertext out.fst.associatedData)
    return (F n).robustnessWin keys corrupt out.fst honestShares
  else
    return false

/-- Operational coalition-filtering robustness for `WordSchemeFamily`. -/
@[expose] def WordSchemeFamily.OperationallyRobust [FinEnum Party]
    (F : WordSchemeFamily Party) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (robustnessGame F adversary n))
    (fun _ _ => PMF.pure false)
    (WordRobustnessAdversary.IsPPT (Party := Party))

/-- Lift a `WordRobustnessAdversary` at security parameter `n` to a `TypedRobustnessAdversary` by
decoding each `wordShareOracle`-framed `(partyWord, c, d)` query into a typed `(i, c, d)` query. -/
@[expose] def WordRobustnessAdversary.toTyped [FinEnum Party]
    (adversary : WordRobustnessAdversary Party) (n : ℕ) :
    TypedRobustnessAdversary Party (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) where
  chooseCorrupt := adversary.chooseCorrupt n
  attack view :=
    ProbOracleComp.simulate
      (fun request : Unit × List Bool =>
        let partyWord := undelimit request.snd
        let rest := dropDelimited request.snd
        let c := undelimit rest
        let d := dropDelimited rest
        match decodeParty Party partyWord with
        | none => return []
        | some i => do
          let resp ← ProbOracleComp.query
            (spec := fun _ : Party × List Bool × List Bool => Option (List Bool)) (i, c, d)
          return encOption encBits resp)
      (adversary.attack n view)

/-- Word-level consistency reduction corresponding to `Scheme.toConsistencyAdversary`. -/
@[expose] noncomputable def WordSchemeFamily.toConsistencyAdversary [FinEnum Party]
    (F : WordSchemeFamily Party) (adversary : WordRobustnessAdversary Party) :
    ConsistencyAdversary Party :=
  fun n keys => (F n).toConsistencyAdversary (adversary.toTyped n) keys

private theorem eval_wordShareOracle_eq_typed [FinEnum Party]
    (E : WordScheme Party) (keys : KeyMaterial Party (List Bool) (List Bool) (List Bool))
    (corrupt : Finset Party)
    (program : FunctionOracleComp Unit (RobustnessOut Party (List Bool) (List Bool) (List Bool))) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordShareOracle E keys corrupt)) program).run ())).map Prod.fst =
      ProbComp.eval (ProbOracleComp.run
        (ProbOracleComp.simulate
          (fun request : Unit × List Bool =>
            match decodeParty Party (undelimit request.snd) with
            | none => return []
            | some i => do
              let resp ← ProbOracleComp.query
                (spec := fun _ : Party × List Bool × List Bool => Option (List Bool))
                (i, undelimit (dropDelimited request.snd),
                  dropDelimited (dropDelimited request.snd))
              return encOption encBits resp)
          program)
        (typedShareOracle E keys corrupt)) := by
  have horacle : ∀ q s,
      ProbComp.eval (wordShareOracle E keys corrupt q s) =
        (ProbComp.eval
          (match decodeParty Party (undelimit q.snd) with
          | none => pure []
          | some i =>
            if decide (i ∈ corrupt) then pure []
            else do
              let σ ← E.shareDecrypt keys.pk (keys.sk i)
                (undelimit (dropDelimited q.snd)) (dropDelimited (dropDelimited q.snd))
              pure (encOption encBits (some σ)))).map (·, s) := by
    intro q s
    dsimp only [wordShareOracle]
    cases decodeParty Party (undelimit q.snd) with
    | none => simp [pmf_norm]
    | some i =>
      by_cases hi : i ∈ corrupt <;> simp [hi, pmf_norm]
  simp only [runWith_norm, horacle, ProbOracleComp.runWith_memoryless, pmf_norm]
  congr 1
  funext q
  cases q with
  | inl m => simp
  | inr req =>
    simp only [OracleComp.sumHandler, typedShareOracle]
    cases decodeParty Party (undelimit req.snd) with
    | none => simp [runWith_norm, pmf_norm]
    | some i =>
      by_cases hi : i ∈ corrupt <;>
        simp [hi, runWith_norm, pmf_norm, encOption_none, encOption_some]

/-- Equality of `robustnessGame` with the typed `robustnessExperiment` on `adversary.toTyped n`. -/
theorem eval_robustnessGame_eq_robustnessExperiment [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : WordRobustnessAdversary Party) (n : ℕ) :
    ProbComp.eval (robustnessGame F adversary n) =
      ProbComp.eval ((F n).robustnessExperiment (adversary.toTyped n)) := by
  simp only [robustnessGame, Scheme.robustnessExperiment, WordRobustnessAdversary.toTyped,
    ProbComp.eval_bind]
  congr 1
  funext corrupt
  by_cases hcard : (F n).threshold ≤ (Finset.univ \ corrupt).card
  · simp only [hcard, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    congr 1
    funext keys
    have heq := eval_wordShareOracle_eq_typed (F n) keys corrupt
      (adversary.attack n (keys.toView corrupt))
    conv_rhs => rw [← heq, PMF.bind_map]
    rfl
  · simp [hcard]

private theorem isPPTOn_pi {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} :
    ∀ (k : ℕ) (f : Fin k → α → ProbComp β),
      (∀ i, IsPPTOn input output (f i)) →
      IsPPTOn input (encPi output) (fun a => OracleComp.pi (fun i => f i a))
  | 0, _, _ =>
    (ComputableInPolyTime.const (fun i : Fin 0 => i.elim0)).isPPTOn
  | k + 1, f, hf => by
    have hhead : IsPPTOn input output (f 0) := hf 0
    have htail : IsPPTOn input (encPi output)
        (fun a => OracleComp.pi (fun i : Fin k => f i.succ a)) :=
      isPPTOn_pi k (fun i => f i.succ) (fun i => hf i.succ)
    have hcons : ComputableInPolyTime
        (fun p : (α × β) × (Fin k → β) => Fin.cons p.fst.snd p.snd)
        (encProd (encProd input output) (encPi output)) (encPi output) := by
      refine ComputableInPolyTime.pi fun i =>
        Fin.cases (by simp only [Fin.cons_zero]; realize_ppt) (fun j => ?_) i
      exact (ComputableInPolyTime.pi_apply output j).comp (by realize_ppt)
    have hrun : IsPPTOn input (encPi output) (fun a => do
        let head ← f 0 a
        let tail ← OracleComp.pi (fun i : Fin k => f i.succ a)
        pure (Fin.cons head tail)) := by
      realize_ppt
    exact hrun.congr fun a => by
      simp [OracleComp.pi_succ, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map]

private theorem isPPTOn_samplePartyTable {Party α β : Type} [Fintype Party] {input : α ↪ List Bool}
    {output : β ↪ List Bool} {f : Party → α → ProbComp β}
    (hf : ∀ p, IsPPTOn input output (f p)) :
    IsPPTOn input (encPi output) (fun a => samplePartyTable (fun p => f p a)) := by
  have hfin : IsPPTOn input (encPi output)
      (fun a => OracleComp.pi (fun i => f ((Fintype.equivFin Party).symm i) a)) :=
    isPPTOn_pi (Fintype.card Party) (fun i a => f ((Fintype.equivFin Party).symm i) a)
      (fun i => hf _)
  have hmap : ComputableInPolyTime
      (fun g : Fin (Fintype.card Party) → β =>
        fun party : Party => g (Fintype.equivFin Party party))
      (encPi output) (encPi output) :=
    ComputableInPolyTime.pi fun party => ComputableInPolyTime.pi_apply output _
  realize_ppt [samplePartyTable]

/-- Input encoding for `WordScheme.shareDecrypt`: `(1ⁿ, pk, sk_i, c, d)`. -/
abbrev encShareDecryptInput :
    ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

private structure RobustnessCaller (Party : Type) [Fintype Party] [DecidableEq Party] where
  secParam : ℕ
  keys : KeyMaterial Party (List Bool) (List Bool) (List Bool)
  corrupt : Finset Party

section
variable {Party : Type} [Fintype Party] [DecidableEq Party]
noncomputable section

private enc_structure encRobustnessCaller : RobustnessCaller Party where
  secParam : encUnary, keys : (encKeyMaterial (Party := Party)), corrupt : (encFinset Party)

private theorem computableInPolyTime_toView :
    ComputableInPolyTime
      (fun caller : RobustnessCaller Party =>
        (caller.secParam, caller.keys.toView caller.corrupt))
      encRobustnessCaller (encProd encUnary encKeyView) := by
  refine (by realize_ppt : ComputableInPolyTime (fun c : RobustnessCaller Party => c.secParam)
    encRobustnessCaller encUnary).prod ?_
  refine encKeyView_mk_polyTime (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.pi fun i => ?_)
  have hmem : ComputableInPolyTime (fun c : RobustnessCaller Party => decide (i ∈ c.corrupt))
      encRobustnessCaller encBool :=
    computableInPolyTime_mem_encFinset (by realize_ppt)
      (ComputableInPolyTime.const i (encOut := encFinite Party))
  have hsk : ComputableInPolyTime (fun c : RobustnessCaller Party => c.keys.sk i)
      encRobustnessCaller encBits :=
    (ComputableInPolyTime.pi_apply encBits i).comp (by realize_ppt)
  simpa only [decide_eq_true_eq, Function.comp_apply] using ComputableInPolyTime.ite hmem
    ((ComputableInPolyTime.optionSome encBits).comp hsk) (ComputableInPolyTime.const none)

private theorem isPPTOn_wordShareOracle_some [FinEnum Party] {F : WordSchemeFamily Party}
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (i : Party) :
    IsPPTOn (encHandlerCall (encRobustnessCaller (Party := Party))
        (encFinEnum Unit) (encFinEnum Unit))
      (encProd encBits (encFinEnum Unit))
      (fun call =>
        if decide (i ∈ call.fst.corrupt) then pure ([], call.snd.snd)
        else do
          let σ ← (F call.fst.secParam).shareDecrypt call.fst.keys.pk (call.fst.keys.sk i)
            (undelimit (dropDelimited call.snd.fst.snd))
            (dropDelimited (dropDelimited call.snd.fst.snd))
          pure (encOption encBits (some σ), call.snd.snd)) := by
  have hmem : ComputableInPolyTime (fun S : Finset Party => decide (i ∈ S))
      (encFinset Party) encBool :=
    computableInPolyTime_mem_encFinset .id'
      (ComputableInPolyTime.const i (encOut := encFinEnum Party))
  have hsk : ComputableInPolyTime (fun f : Party → List Bool => f i)
      (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits i
  realize_ppt [encHandlerCall]

private theorem isPPTOn_wordShareOracle [FinEnum Party] {F : WordSchemeFamily Party}
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d)) :
    IsPPTOn (encHandlerCall (encRobustnessCaller (Party := Party))
        (encFinEnum Unit) (encFinEnum Unit))
      (encProd encBits (encFinEnum Unit))
      (fun call => wordShareOracle (F call.fst.secParam) call.fst.keys call.fst.corrupt
        call.snd.fst call.snd.snd) := by
  let Call := RobustnessCaller Party × ((Unit × List Bool) × Unit)
  let encCall : Call ↪ List Bool :=
    encHandlerCall encRobustnessCaller (encFinEnum Unit) (encFinEnum Unit)
  have hdp : ComputableInPolyTime
      (fun call : Call => decodeParty Party (undelimit call.snd.fst.snd))
      encCall (encOption (encFinEnum Party)) :=
    (computableInPolyTime_decodeParty Party).comp (by realize_ppt [encCall])
  let branch : Option Party → Call → ProbComp (List Bool × Unit) := fun choice call =>
    match choice with
    | none => pure ([], call.snd.snd)
    | some i =>
      if decide (i ∈ call.fst.corrupt) then pure ([], call.snd.snd)
      else do
        let σ ← (F call.fst.secParam).shareDecrypt call.fst.keys.pk (call.fst.keys.sk i)
          (undelimit (dropDelimited call.snd.fst.snd))
          (dropDelimited (dropDelimited call.snd.fst.snd))
        pure (encOption encBits (some σ), call.snd.snd)
  have hcases : IsOraclePPTOn (Operation := Empty) encCall (encProd encBits (encFinEnum Unit))
      (fun call => ProbOracleComp.sample
        (branch (decodeParty Party (undelimit call.snd.fst.snd)) call)) :=
    IsOraclePPTOn.finite_cases
      (tag := fun call => decodeParty Party (undelimit call.snd.fst.snd))
      (branch := fun choice call => ProbOracleComp.sample (branch choice call)) hdp fun
      | none => by realize_ppt [branch]
      | some i => (isPPTOn_wordShareOracle_some hdec i).isOraclePPTOn
  exact (IsOraclePPTOn.isPPTOn hcases).congr fun _ => rfl

private def consistencyExplProgram [FinEnum Party] (F : WordSchemeFamily Party)
    (adversary : WordRobustnessAdversary Party) (caller : RobustnessCaller Party) :
    ProbComp (ConsistencyOut Party (List Bool) (List Bool) (List Bool)) := do
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (wordShareOracle (F caller.secParam) caller.keys caller.corrupt))
    (adversary.attack caller.secParam (caller.keys.toView caller.corrupt))).run ()
  let honestShares ← samplePartyTable (fun i =>
    (F caller.secParam).shareDecrypt caller.keys.pk (caller.keys.sk i)
      out.fst.ciphertext out.fst.associatedData)
  let allShares : Party → Option (List Bool) :=
    fun i => if i ∈ caller.corrupt then out.fst.corruptShares i else some (honestShares i)
  let honestSet := canonicalSubset (F caller.secParam).threshold (Finset.univ \ caller.corrupt)
  return ⟨out.fst.ciphertext, out.fst.associatedData,
    restrictShares out.fst.targetSet allShares, shareMap honestSet honestShares⟩

private theorem isPPTOn_consistencyRun [FinEnum Party] {F : WordSchemeFamily Party}
    {adversary : WordRobustnessAdversary Party} (hA : adversary.IsPPT)
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d)) :
    IsPPTOn (encRobustnessCaller (Party := Party)) (encProd encRobustnessOut (encFinEnum Unit))
      (fun caller => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordShareOracle (F caller.secParam) caller.keys caller.corrupt))
        (adversary.attack caller.secParam (caller.keys.toView caller.corrupt))).run ()) :=
  hA.attack.run_interpret_preprocess_of_finite (operationEncoding := encFinEnum Unit)
    computableInPolyTime_toView (isPPTOn_wordShareOracle hdec) (ComputableInPolyTime.const ())

private theorem isPPTOn_consistencySample {F : WordSchemeFamily Party}
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d)) :
    IsPPTOn (encProd (encRobustnessCaller (Party := Party))
        (encProd (encRobustnessOut (Party := Party)) (encFinEnum Unit)))
      (encPi (Index := Party) encBits)
      (fun co => samplePartyTable (fun i =>
        (F co.fst.secParam).shareDecrypt co.fst.keys.pk (co.fst.keys.sk i)
          co.snd.fst.ciphertext co.snd.fst.associatedData)) := by
  refine isPPTOn_samplePartyTable fun i => ?_
  have hsk : ComputableInPolyTime (fun f : Party → List Bool => f i) (encPi encBits) encBits :=
    ComputableInPolyTime.pi_apply encBits i
  realize_ppt

private theorem computableInPolyTime_consistencyOut [FinEnum Party] {F : WordSchemeFamily Party}
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (RobustnessCaller Party ×
          (RobustnessOut Party (List Bool) (List Bool) (List Bool) × Unit)) ×
          (Party → List Bool) =>
        let allShares : Party → Option (List Bool) :=
          fun i => if i ∈ p.fst.fst.corrupt then p.fst.snd.fst.corruptShares i else some (p.snd i)
        let honestSet := canonicalSubset (F p.fst.fst.secParam).threshold
          (Finset.univ \ p.fst.fst.corrupt)
        (⟨p.fst.snd.fst.ciphertext, p.fst.snd.fst.associatedData,
          restrictShares p.fst.snd.fst.targetSet allShares,
          shareMap honestSet p.snd⟩ : ConsistencyOut Party (List Bool) (List Bool) (List Bool)))
      (encProd (encProd (encRobustnessCaller (Party := Party))
          (encProd (encRobustnessOut (Party := Party)) (encFinEnum Unit)))
        (encPi (Index := Party) encBits))
      encConsistencyOut := by
  refine encConsistencyOut_mk_polyTime (by realize_ppt) (by realize_ppt) ?_ ?_
  · refine ComputableInPolyTime.pi fun i => ?_
    have hmem : ComputableInPolyTime (fun S : Finset Party => decide (i ∈ S))
        (encFinset Party) encBool :=
      computableInPolyTime_mem_encFinset .id'
        (ComputableInPolyTime.const i (encOut := encFinite Party))
    have hcs : ComputableInPolyTime (fun f : Party → Option (List Bool) => f i)
        (encPartyOptionWords Party) (encOption encBits) :=
      ComputableInPolyTime.pi_apply (encOption encBits) i
    have hhs : ComputableInPolyTime (fun f : Party → List Bool => f i) (encPi encBits) encBits :=
      ComputableInPolyTime.pi_apply encBits i
    realize_ppt [restrictShares]
  · refine ComputableInPolyTime.pi fun i => ?_
    have := computableInPolyTime_canonicalSubset (Party := Party)
    have := computableInPolyTime_sdiff_univ_encFinset (Party := Party)
    have hmem : ComputableInPolyTime (fun S : Finset Party => decide (i ∈ S))
        (encFinset Party) encBool :=
      computableInPolyTime_mem_encFinset .id'
        (ComputableInPolyTime.const i (encOut := encFinite Party))
    have hhs : ComputableInPolyTime (fun f : Party → List Bool => f i) (encPi encBits) encBits :=
      ComputableInPolyTime.pi_apply encBits i
    realize_ppt [shareMap]

private theorem isPPTOn_consistencyExplProgram [FinEnum Party] {F : WordSchemeFamily Party}
    {adversary : WordRobustnessAdversary Party} (hA : adversary.IsPPT)
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    IsPPTOn (encRobustnessCaller (Party := Party)) encConsistencyOut
      (consistencyExplProgram F adversary) := by
  unfold consistencyExplProgram
  simp only [bind_pure_comp]
  exact (isPPTOn_consistencyRun hA hdec).bind_with
    ((isPPTOn_consistencySample hdec).map_with (computableInPolyTime_consistencyOut hthresh))

theorem WordRobustnessAdversary.IsPPT.toConsistencyAdversary [FinEnum Party]
    {F : WordSchemeFamily Party} {adversary : WordRobustnessAdversary Party}
    (hA : adversary.IsPPT)
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    (F.toConsistencyAdversary adversary).IsPPT := by
  have houter : IsPPTOn (encProd encUnary encKeyMaterial) encConsistencyOut
      (fun p => do
        let corrupt ← adversary.chooseCorrupt p.fst
        consistencyExplProgram F adversary ⟨p.fst, p.snd, corrupt⟩) := by
    have := hA.chooseCorrupt
    have := isPPTOn_consistencyExplProgram hA hdec hthresh
    realize_ppt
  refine houter.congr fun p => ?_
  dsimp only [consistencyExplProgram, WordSchemeFamily.toConsistencyAdversary,
    Scheme.toConsistencyAdversary, WordRobustnessAdversary.toTyped]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext corrupt
  have heq := eval_wordShareOracle_eq_typed (F p.fst) p.snd corrupt
    (adversary.attack p.fst (p.snd.toView corrupt))
  conv_rhs => rw [← heq, PMF.bind_map]
  rfl

end
end

/-- **Asymptotic robustness characterization** (original theorem, motivated by [BonehShoup2023]
Section 22.3.4.1, printed p. 953 / PDF p. 967): if a word-level scheme family `F` satisfies
accurate blaming and consistency, `shareDecrypt` is uniform strict PPT, and `threshold` is
computable in polynomial time in unary, then `F` satisfies `OperationallyRobust`. -/
theorem WordSchemeFamily.operationallyRobust_of_accurateBlaming [FinEnum Party]
    {F : WordSchemeFamily Party} (hblame : F.AccurateBlaming) (hcon : F.Consistent)
    (hdec : IsPPTOn encShareDecryptInput encBits
      (fun ⟨n, pk, sk, c, d⟩ => (F n).shareDecrypt pk sk c d))
    (hthresh : ComputableInPolyTime (fun n => (F n).threshold) encUnary encUnary) :
    F.OperationallyRobust := by
  unfold WordSchemeFamily.OperationallyRobust
  rw [Game.indistinguishable_pure_false_iff]
  intro adversary hA
  have hneg := (F.consistent_iff_negligible).mp hcon (F.toConsistencyAdversary adversary)
    (hA.toConsistencyAdversary hdec hthresh)
  refine negligible_of_le hneg fun n => ?_
  rw [eval_robustnessGame_eq_robustnessExperiment]
  exact (hblame n).succProbability_robustnessExperiment_le (adversary.toTyped n)

end Asymptotic

end Cslib.Crypto.Protocols.ThresholdDecryption
