/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GroupAction.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Group-action Sigma identification (Couveignes–Stolbunov / CSI-FiSh)

This module formalizes group-action Sigma identification protocols over a `HardHomogeneousSpace`
and proves asymptotic direct and eavesdropping impersonation security over a `GroupActionFamily`
under the `Vectorization` (GAIP) assumption, instantiating `Cslib.Crypto.Protocols.SigmaProtocol`
directly ([BonehShoup2023], Sections 19.4 and 19.6, Exercise 19.6; [Zhandry2025], Assumption 2.4,
p. 18; [DAlconzo2022], Definition 3, p. 4; [Smith2018], Definition 4, p. 15).

## Fixed-space Sigma protocols

Over a fixed `HardHomogeneousSpace G X`:

* **Binary group-action Sigma protocol** (`HardHomogeneousSpace.csifishSigma`): for public key
  `e = s ★ base`, the prover commits to `t = b ★ base` for uniform `b ← G`, receives challenge
  `c : Bool`, responds with `z = if c then b - s else b`, and the verifier checks
  `z ★ (if c then e else base) = t`. We prove completeness, special soundness (with extractor
  `csifishExtract`), and exact special HVZK (with simulator `csifishSimulate`).
* **Multi-key `N`-challenge generalization** (`HardHomogeneousSpace.csifishMultiSigma`): for
  `N` public elements `pk i = sk i ★ base`, challenge `c : Fin N`, and response `z = b - sk c`,
  we prove completeness, exact special HVZK, and special soundness extracting a pairwise
  displacement `MultiKeyWitness N G` with `src ≠ dst` and `shift ★ pk src = pk dst`.
* **`k`-fold parallel repetition** (`HardHomogeneousSpace.csifishParallelSigma`): instantiates
  `SigmaProtocol.parallelRepetition` directly, yielding concrete direct and eavesdropping bounds
  via `SigmaProtocol.succProbability_directAttack_le` and
  `SigmaProtocol.eavesdropAttack_eq_directAttack`.
* **Negative attack and non-vacuity witnesses**:
  * Without a witness, `csifishHalfCheatProver` wins the single-round binary game with exact
    probability `1 / 2`, and `csifishParallelCheatProver k` wins the `k`-fold parallel game with
    exact probability `1 / 2 ^ k` (`< 1` whenever `1 ≤ k`).
  * Reusing a single commitment across both binary challenges (`csifishReuseCommitGame`) extracts
    the exact secret key `s` with probability `1`.
  * Whenever `2 ≤ |G|`, the relation `csifishRel` admits both valid and invalid `(s, e)` pairs
    (`csifishRel_nonvacuous`).

## Asymptotic security from `GroupActionFamily.Vectorization`

Over a `GroupActionFamily` with challenge length `k : ℕ → ℕ` computable in unary polynomial time
and negligible soundness error `1 / 2 ^ k n`:

* **Direct impersonation security** (`GroupActionFamily.Vectorization.csifishDirectProb_secure`):
  any uniform strict-PPT `CSIFiShImpersonator` succeeds in the fair-coin direct impersonation game
  `csifishDirectProbGame` with negligible probability, via an explicit strict-PPT rewinding
  vectorization adversary `CSIFiShImpersonator.rewind` (`isPPT_csifishRewind`).
* **Eavesdropping impersonation security**
  (`GroupActionFamily.Vectorization.csifishEavesdropProb_secure`): any uniform strict-PPT
  `CSIFiShEavesdropper` seeing `Q n` fair-coin honest conversations succeeds in
  `csifishEavesdropProbGame` with negligible probability, via an explicit strict-PPT simulator
  reduction `CSIFiShEavesdropper.toDirect` (`isPPT_csifishEavesdropToDirect`) whose statistical
  distance from real transcripts is bounded by `2 * Q n * k n * F.sampleErr n`.

## Main definitions

* `Cslib.Crypto.HardHomogeneousSpace.csifishRel`, `csifishSigma`, `csifishExtract`,
  `csifishSimulate`: binary group-action Sigma protocol, extractor, and simulator.
* `Cslib.Crypto.HardHomogeneousSpace.MultiKeyWitness`, `csifishMultiSigma`, `csifishMultiExtract`,
  `csifishMultiSimulate`: multi-key `N`-challenge CSI-FiSh generalization.
* `Cslib.Crypto.HardHomogeneousSpace.csifishParallelSigma`, `csifishParallelExtract`,
  `csifishKeyGen`: `k`-fold parallel repetition, extractor, and uniform key generator.
* `Cslib.Crypto.HardHomogeneousSpace.csifishHalfCheatProver`, `csifishParallelCheatProver`,
  `csifishReuseCommitGame`: cheating prover and reused-commitment attack witnesses.
* `Cslib.Crypto.GroupActionFamily.CSIFiShImpersonator`, `CSIFiShEavesdropper`,
  `csifishDirectProbGame`, `csifishEavesdropProbGame`: uniform strict-PPT identification games.

## Main results

* `Cslib.Crypto.HardHomogeneousSpace.csifishSigma_complete`, `csifishSigma_specialSoundness`,
  `csifishSigma_specialHVZK`.
* `Cslib.Crypto.HardHomogeneousSpace.csifishMultiSigma_complete`,
  `csifishMultiSigma_specialSoundness`, `csifishMultiSigma_specialHVZK`.
* `Cslib.Crypto.HardHomogeneousSpace.succProbability_csifishParallelDirectAttack_le`,
  `csifishParallelEavesdropAttack_eq_directAttack`,
  `succProbability_csifishParallelEavesdropAttack_le`.
* `Cslib.Crypto.HardHomogeneousSpace.succProbability_csifishHalfCheatProver`,
  `succProbability_csifishParallelCheatProver`, `succProbability_csifishReuseCommitGame`.
* `Cslib.Crypto.GroupActionFamily.csifishVerifyList_of_mem_support_csifishRealTranscript`:
  completeness of fair-coin parallel transcripts under `csifishVerifyList`.
* `Cslib.Crypto.GroupActionFamily.isPPT_csifishRewind`,
  `Cslib.Crypto.GroupActionFamily.Vectorization.csifishDirectProb_secure`.
* `Cslib.Crypto.GroupActionFamily.isPPT_csifishEavesdropToDirect`,
  `Cslib.Crypto.GroupActionFamily.Vectorization.csifishEavesdropProb_secure`.
* `Cslib.Crypto.isPPT_zmodCSIFiShImpersonator`,
  `Cslib.Crypto.succProbability_csifishDirectProbGame_zmod`,
  `Cslib.Crypto.isPPT_zmodCSIFiShEavesdropper`,
  `Cslib.Crypto.succProbability_csifishEavesdropProbGame_zmod`: concrete PPT probability-`1`
  attack witnesses on `zmodTranslationFamily`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.4 (Definitions 19.3–19.5, printed pp. 772–774),
  Section 19.6 (Theorems 19.14–19.15, printed pp. 783–784), and Exercise 19.6 (printed p. 810).
* [M. Zhandry, *Quantum Money from Abelian Group Actions*][Zhandry2025], arXiv:2307.12120v5,
  Section 2.3 (Assumption 2.4, p. 18).
* [G. D'Alconzo, *A Note on the Hardness of Problems from Cryptographic Group
  Actions*][DAlconzo2022], arXiv:2202.13810v1, Section 1.1.2 (Definition 3, p. 4).
* [B. Smith, *Pre- and Post-Quantum Diffie–Hellman from Groups, Actions, and Isogenies*][Smith2018],
  arXiv:1809.04803v3, Section 9 (Definition 4, p. 15).
-/

public section

namespace Cslib.Crypto

open Probability Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fixed-space binary group-action Sigma protocol -/

namespace HardHomogeneousSpace

variable {G X : Type} [AddCommGroup G] [Fintype G] [Fintype X] (H : HardHomogeneousSpace G X)

/-- The vectorization relation for group-action identification: `s` is a secret key for public key
`e` iff `s ★ base = e`. -/
@[expose] def csifishRel (s : G) (e : X) : Prop :=
  H.act s H.base = e

/-- Decidability of `csifishRel` given decidable equality on `X`. -/
instance [DecidableEq X] (s : G) (e : X) : Decidable (H.csifishRel s e) :=
  inferInstanceAs (Decidable (H.act s H.base = e))

/-- Binary-challenge Couveignes–Stolbunov / CSI-FiSh Sigma protocol over `H`: commit to
`t = b ★ base` for uniform `b ← G`, answer challenge `c : Bool` with `if c then b - s else b`, and
verify `z ★ (if c then e else base) = t`. -/
@[expose] noncomputable def csifishSigma [DecidableEq X] : SigmaProtocol G X X Bool G where
  State := G
  commit _ _ := (PMF.uniformOfFintype G).map fun b => (H.act b H.base, b)
  respond s _ b c := if c then b - s else b
  verify e t c z := decide (H.act z (if c then e else H.base) = t)

/-- Special-soundness extractor for `csifishSigma`: given accepting responses `z, z'` for distinct
binary challenges `c ≠ c'`, output `z' - z` if `c = true` and `z - z'` if `c = false`. -/
def csifishExtract (_e _t : X) (c : Bool) (z : G) (_c' : Bool) (z' : G) : G :=
  if c then z' - z else z - z'

/-- Exact special-HVZK simulator for `csifishSigma`: sample uniform `z ← G` and set
`t = z ★ (if c then e else base)`. -/
noncomputable def csifishSimulate (e : X) (c : Bool) : PMF (X × G) :=
  (PMF.uniformOfFintype G).map fun z => (H.act z (if c then e else H.base), z)

/-- Acceptance characterization of `csifishSigma`. -/
@[simp, scoped grind =]
theorem csifishSigma_accepts_iff [DecidableEq X] {e t : X} {c : Bool} {z : G} :
    H.csifishSigma.Accepts e t c z ↔ H.act z (if c then e else H.base) = t := by
  simp only [SigmaProtocol.Accepts, csifishSigma, decide_eq_true_eq]

/-- **Completeness** of `csifishSigma`: honest executions always verify. -/
theorem csifishSigma_complete [DecidableEq X] : H.csifishSigma.Complete H.csifishRel := by
  intro s e hse c tz htz
  unfold csifishRel at hse
  supp_cases htz [SigmaProtocol.transcript, csifishSigma] with ⟨_, ⟨b, rfl⟩, rfl⟩
  rw [H.csifishSigma_accepts_iff]
  cases c <;> simp [← hse]

/-- **Special soundness** of `csifishSigma`: two accepting transcripts with the same commitment and
distinct binary challenges yield the secret key `s` with `s ★ base = e`. -/
theorem csifishSigma_specialSoundness [DecidableEq X] :
    H.csifishSigma.SpecialSoundness H.csifishRel (csifishExtract (G := G) (X := X)) := by
  intro e t c z c' z' hc hz hz'
  rw [H.csifishSigma_accepts_iff] at hz hz'
  cases c <;> cases c'
  · exact absurd rfl hc
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz
    simp only [↓reduceIte] at hz'
    change H.act (z - z') H.base = e
    refine (H.act_right_inj z').mp ?_
    rw [← H.add_act, add_sub_cancel, hz, hz']
  · simp only [↓reduceIte] at hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hz'
    change H.act (z' - z) H.base = e
    refine (H.act_right_inj z).mp ?_
    rw [← H.add_act, add_sub_cancel, hz', hz]
  · exact absurd rfl hc

/-- **Exact special HVZK** of `csifishSigma`: `csifishSimulate` outputs accepting transcripts whose
law matches the honest transcript at every fixed challenge `c : Bool`. -/
theorem csifishSigma_specialHVZK [DecidableEq X] :
    H.csifishSigma.SpecialHVZK H.csifishRel H.csifishSimulate where
  accepts e c tz htz := by
    supp_cases htz [csifishSimulate] with ⟨z, rfl⟩
    exact H.csifishSigma_accepts_iff.mpr rfl
  transcript_eq s e hse c := by
    unfold csifishRel at hse
    simp only [csifishSimulate, SigmaProtocol.transcript, csifishSigma, PMF.map_comp]
    cases c
    · rfl
    · simp only [↓reduceIte]
      relabel_uniform (· + s) with z
      simp only [Function.comp_apply, ← hse, H.add_act, add_sub_cancel_right]

/-! ### Multi-key `N`-challenge CSI-FiSh generalization -/

/-- Witness extracted from two accepting transcripts of the `N`-key CSI-FiSh Sigma protocol: a pair
of distinct public-key indices `(src, dst)` and the acting group element `shift` mapping `pk src`
to `pk dst`. -/
structure MultiKeyWitness (N : ℕ) (G : Type) where
  /-- Source public-key index. -/
  src : Fin N
  /-- Target public-key index. -/
  dst : Fin N
  /-- Group element mapping `pk src` to `pk dst`. -/
  shift : G

/-- Prover relation for `N`-key CSI-FiSh: every public key `pk i` equals `sk i ★ base`. -/
@[expose] def csifishMultiRel (N : ℕ) (sk : Fin N → G) (pk : Fin N → X) : Prop :=
  ∀ i : Fin N, H.act (sk i) H.base = pk i

/-- Pairwise displacement relation extracted by special soundness of `N`-key CSI-FiSh: distinct
indices `src ≠ dst` and `shift ★ pk src = pk dst`. -/
@[expose] def csifishMultiExtractRel (N : ℕ) (w : MultiKeyWitness N G) (pk : Fin N → X) : Prop :=
  w.src ≠ w.dst ∧ H.act w.shift (pk w.src) = pk w.dst

/-- Multi-key `N`-challenge CSI-FiSh Sigma protocol: commit to `t = b ★ base`, answer challenge
`c : Fin N` with `z = b - sk c`, and verify `z ★ pk c = t`. -/
@[expose] noncomputable def csifishMultiSigma [DecidableEq X] (N : ℕ) :
    SigmaProtocol (Fin N → G) (Fin N → X) X (Fin N) G where
  State := G
  commit _ _ := (PMF.uniformOfFintype G).map fun b => (H.act b H.base, b)
  respond sk _ b c := b - sk c
  verify pk t c z := decide (H.act z (pk c) = t)

/-- Special-soundness extractor for `csifishMultiSigma`: from accepting responses `z, z'` at
distinct challenges `c ≠ c'`, extract `⟨c, c', z - z'⟩`. -/
def csifishMultiExtract (N : ℕ) (_pk : Fin N → X) (_t : X) (c : Fin N) (z : G) (c' : Fin N)
    (z' : G) : MultiKeyWitness N G :=
  ⟨c, c', z - z'⟩

/-- Exact special-HVZK simulator for `csifishMultiSigma`: sample uniform `z ← G` and output
`(z ★ pk c, z)`. -/
noncomputable def csifishMultiSimulate (N : ℕ) (pk : Fin N → X) (c : Fin N) : PMF (X × G) :=
  (PMF.uniformOfFintype G).map fun z => (H.act z (pk c), z)

/-- Acceptance characterization of `csifishMultiSigma`. -/
@[simp, scoped grind =]
theorem csifishMultiSigma_accepts_iff [DecidableEq X] {N : ℕ} {pk : Fin N → X} {t : X}
    {c : Fin N} {z : G} :
    (H.csifishMultiSigma N).Accepts pk t c z ↔ H.act z (pk c) = t := by
  simp only [SigmaProtocol.Accepts, csifishMultiSigma, decide_eq_true_eq]

/-- **Completeness** of `csifishMultiSigma`. -/
theorem csifishMultiSigma_complete [DecidableEq X] (N : ℕ) :
    (H.csifishMultiSigma N).Complete (H.csifishMultiRel N) := by
  intro sk pk hrel c tz htz
  supp_cases htz [SigmaProtocol.transcript, csifishMultiSigma] with ⟨_, ⟨b, rfl⟩, rfl⟩
  rw [H.csifishMultiSigma_accepts_iff, ← hrel c, H.sub_act_act]

/-- **Special soundness** of `csifishMultiSigma` for the pairwise displacement relation
`csifishMultiExtractRel`. -/
theorem csifishMultiSigma_specialSoundness [DecidableEq X] (N : ℕ) :
    (H.csifishMultiSigma N).SpecialSoundness (H.csifishMultiExtractRel N)
      (csifishMultiExtract (G := G) (X := X) N) := by
  intro pk t c z c' z' hc hz hz'
  rw [H.csifishMultiSigma_accepts_iff] at hz hz'
  refine ⟨hc, ?_⟩
  change H.act (z - z') (pk c) = pk c'
  rw [sub_eq_add_neg, add_comm, H.add_act, hz, ← hz', H.neg_act_act]

/-- **Exact special HVZK** of `csifishMultiSigma`. -/
theorem csifishMultiSigma_specialHVZK [DecidableEq X] (N : ℕ) :
    (H.csifishMultiSigma N).SpecialHVZK (H.csifishMultiRel N) (H.csifishMultiSimulate N) where
  accepts pk c tz htz := by
    supp_cases htz [csifishMultiSimulate] with ⟨z, rfl⟩
    exact H.csifishMultiSigma_accepts_iff.mpr rfl
  transcript_eq sk pk hrel c := by
    simp only [csifishMultiSimulate, SigmaProtocol.transcript, csifishMultiSigma, PMF.map_comp]
    relabel_uniform (· + sk c) with z
    simp only [Function.comp_apply, ← hrel c, H.add_act, add_sub_cancel_right]

/-- **Non-vacuity of the multi-key prover relation**: whenever `1 ≤ N` and `2 ≤ |G|`,
`csifishMultiRel N` has both a satisfying pair and a non-satisfying pair. -/
theorem csifishMultiRel_nonvacuous {N : ℕ} (hN : 1 ≤ N) (hcard : 2 ≤ Fintype.card G) :
    (∃ sk pk, H.csifishMultiRel N sk pk) ∧ (∃ sk pk, ¬ H.csifishMultiRel N sk pk) := by
  have h1 : 1 < Fintype.card G := by omega
  obtain ⟨g, h, hgh⟩ := Fintype.exists_pair_of_one_lt_card h1
  refine ⟨⟨fun _ => 0, fun _ => H.base, fun _ => H.zero_act H.base⟩,
    ⟨fun _ => g - h, fun _ => H.base, fun hrel =>
      sub_ne_zero.mpr hgh (H.free (g - h) H.base (hrel ⟨0, hN⟩))⟩⟩

/-- **Non-vacuity of the multi-key extracted relation**: whenever `2 ≤ N`,
`csifishMultiExtractRel N` has both a satisfying pair and a non-satisfying pair. -/
theorem csifishMultiExtractRel_nonvacuous {N : ℕ} (hN : 2 ≤ N) :
    (∃ w pk, H.csifishMultiExtractRel N w pk) ∧ (∃ w pk, ¬ H.csifishMultiExtractRel N w pk) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  refine ⟨⟨⟨i₀, i₁, 0⟩, fun _ => H.base, hne, H.zero_act H.base⟩,
    ⟨⟨i₀, i₀, 0⟩, fun _ => H.base, fun h => h.1 rfl⟩⟩

/-! ### `k`-fold parallel repetition and fixed-space identification bounds -/

/-- `k`-fold parallel repetition of `csifishSigma`, directly instantiating
`SigmaProtocol.parallelRepetition` ([BonehShoup2023], Exercise 19.6, printed p. 810). -/
@[expose] noncomputable def csifishParallelSigma [DecidableEq X] (k : ℕ) :
    SigmaProtocol G X (Fin k → X) (Fin k → Bool) (Fin k → G) :=
  H.csifishSigma.parallelRepetition k

/-- Special-soundness extractor for `k`-fold parallel `csifishParallelSigma`, using `0 : G` as the
default fallback on empty tuples. -/
def csifishParallelExtract (k : ℕ) :
    X → (Fin k → X) → (Fin k → Bool) → (Fin k → G) → (Fin k → Bool) → (Fin k → G) → G :=
  @SigmaProtocol.parallelExtract Bool X X G _ G ⟨0⟩ (csifishExtract (G := G) (X := X)) k

/-- **Completeness** of `k`-fold parallel `csifishParallelSigma`. -/
theorem csifishParallelSigma_complete [DecidableEq X] (k : ℕ) :
    (H.csifishParallelSigma k).Complete H.csifishRel :=
  SigmaProtocol.parallelRepetition_complete H.csifishSigma_complete

/-- **Special soundness** of `k`-fold parallel `csifishParallelSigma`. -/
theorem csifishParallelSigma_specialSoundness [DecidableEq X] (k : ℕ) :
    (H.csifishParallelSigma k).SpecialSoundness H.csifishRel
      (csifishParallelExtract (G := G) (X := X) k) := by
  let : Inhabited G := ⟨0⟩
  exact SigmaProtocol.parallelRepetition_specialSoundness H.csifishSigma_specialSoundness

/-- **Exact special HVZK** of `k`-fold parallel `csifishParallelSigma`. -/
theorem csifishParallelSigma_specialHVZK [DecidableEq X] (k : ℕ) :
    (H.csifishParallelSigma k).SpecialHVZK H.csifishRel
      (SigmaProtocol.parallelSimulate H.csifishSimulate k) :=
  SigmaProtocol.parallelRepetition_specialHVZK H.csifishSigma_specialHVZK

/-- Uniform key generator for fixed-space group-action identification: sample uniform `s ← G` and
output `(s, s ★ base)`. -/
@[expose] noncomputable def csifishKeyGen : PMF (G × X) :=
  (PMF.uniformOfFintype G).map fun s => (s, H.act s H.base)

/-- Every key pair generated by `csifishKeyGen` satisfies `csifishRel`. -/
theorem mem_support_csifishKeyGen {key : G × X} (h : key ∈ H.csifishKeyGen.support) :
    H.csifishRel key.1 key.2 := by
  supp_cases h [csifishKeyGen] with ⟨s, rfl⟩
  rfl

/-- Concrete fixed-space direct impersonation bound for `k`-fold parallel `csifishParallelSigma`,
via `SigmaProtocol.succProbability_directAttack_le` ([BonehShoup2023], Theorem 19.14). -/
theorem succProbability_csifishParallelDirectAttack_le [DecidableEq X] (k : ℕ)
    (A : SigmaProtocol.Impersonator X (Fin k → X) (Fin k → Bool) (Fin k → G)) :
    (Game.succProbability ((H.csifishParallelSigma k).directAttack H.csifishKeyGen A) : ℝ) ≤
      1 / 2 ^ k + √(Game.succProbability (SigmaProtocol.oneWayGame H.csifishKeyGen H.csifishRel
        (A.rewind (csifishParallelExtract (G := G) (X := X) k)))) := by
  have h := SigmaProtocol.succProbability_directAttack_le
    ((H.csifishParallelSigma_specialSoundness k).specialSoundOn H.csifishKeyGen) A
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- Concrete fixed-space eavesdropping-to-direct equality for `k`-fold parallel
`csifishParallelSigma`, via `SigmaProtocol.eavesdropAttack_eq_directAttack`
([BonehShoup2023], Theorems 19.3 and 19.15). -/
theorem csifishParallelEavesdropAttack_eq_directAttack [DecidableEq X] (k Q : ℕ)
    (A : SigmaProtocol.Impersonator
      (X × (Fin Q → (Fin k → X) × (Fin k → Bool) × (Fin k → G)))
      (Fin k → X) (Fin k → Bool) (Fin k → G)) :
    (H.csifishParallelSigma k).eavesdropAttack H.csifishKeyGen Q A =
      (H.csifishParallelSigma k).directAttack H.csifishKeyGen
        (A.withSimulatedViews (SigmaProtocol.parallelSimulate H.csifishSimulate k)) :=
  SigmaProtocol.eavesdropAttack_eq_directAttack (H.csifishParallelSigma_specialHVZK k)
    (fun _ h => H.mem_support_csifishKeyGen h) A

/-- Concrete fixed-space eavesdropping impersonation bound for `k`-fold parallel
`csifishParallelSigma`, via `SigmaProtocol.succProbability_eavesdropAttack_le`. -/
theorem succProbability_csifishParallelEavesdropAttack_le [DecidableEq X] (k Q : ℕ)
    (A : SigmaProtocol.Impersonator
      (X × (Fin Q → (Fin k → X) × (Fin k → Bool) × (Fin k → G)))
      (Fin k → X) (Fin k → Bool) (Fin k → G)) :
    (Game.succProbability ((H.csifishParallelSigma k).eavesdropAttack H.csifishKeyGen Q A) : ℝ) ≤
      1 / 2 ^ k + √(Game.succProbability (SigmaProtocol.oneWayGame H.csifishKeyGen H.csifishRel
        ((A.withSimulatedViews (SigmaProtocol.parallelSimulate H.csifishSimulate k)).rewind
          (csifishParallelExtract (G := G) (X := X) k)))) := by
  have h := SigmaProtocol.succProbability_eavesdropAttack_le
    (H.csifishParallelSigma_specialSoundness k) (H.csifishParallelSigma_specialHVZK k)
    (fun _ h => H.mem_support_csifishKeyGen h) A
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-! ### Negative attack and non-vacuity witnesses -/

/-- Witness-free cheating prover for single-round `csifishSigma`: guesses `c = false` by committing
to `H.base` and answering `0` on `c = false` (always accepted) and a rejecting response on
`c = true` whenever `g₀ ≠ 0`. -/
noncomputable def csifishHalfCheatProver [DecidableEq X] (g₀ : G) :
    SigmaProtocol.Impersonator X X Bool G where
  State := X
  commit e := PMF.pure (H.base, e)
  respond e c := PMF.pure (if c then (if e = H.base then g₀ else 0) else 0)

/-- **Single-round cheating attack witness**: for any nonzero `g₀ : G` and any key distribution
`keyGen`, `csifishHalfCheatProver g₀` wins single-round `csifishSigma` with exact probability
`1 / 2` without knowing any witness. -/
theorem succProbability_csifishHalfCheatProver [DecidableEq X] {g₀ : G} (hg₀ : g₀ ≠ 0)
    (keyGen : PMF (G × X)) :
    Game.succProbability (H.csifishSigma.directAttack keyGen (H.csifishHalfCheatProver g₀)) =
      1 / 2 := by
  have hfree : H.act g₀ H.base ≠ H.base := fun h => hg₀ (H.free g₀ H.base h)
  have hver (e : X) (c : Bool) :
      H.csifishSigma.verify e H.base c (if c then (if e = H.base then g₀ else 0) else 0) = !c := by
    cases c
    · simp [csifishSigma]
    · by_cases he : e = H.base <;> simp [csifishSigma, he, hfree]
  have hlaw : H.csifishSigma.directAttack keyGen (H.csifishHalfCheatProver g₀) =
      (PMF.uniformOfFintype Bool).bind fun c => PMF.pure (!c) := by
    simp only [SigmaProtocol.directAttack, csifishHalfCheatProver, pmf_norm, hver, PMF.bind_const]
  rw [hlaw]
  have hprob : ((PMF.uniformOfFintype Bool).bind fun c => PMF.pure (!c)) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single false]
    · simp [PMF.uniformOfFintype_apply]
    · intro c hc
      cases c
      · exact absurd rfl hc
      · simp
  simp [Game.succProbability, hprob, ENNReal.toNNReal_ofNat]

/-- Witness-free cheating prover for `k`-fold parallel `csifishParallelSigma`: commits to `H.base`
in every coordinate and passes iff every challenge bit is `false` (when `g₀ ≠ 0`). -/
noncomputable def csifishParallelCheatProver [DecidableEq X] (k : ℕ) (g₀ : G) :
    SigmaProtocol.Impersonator X (Fin k → X) (Fin k → Bool) (Fin k → G) where
  State := X
  commit e := PMF.pure (fun _ => H.base, e)
  respond e c := PMF.pure fun j => if c j then (if e = H.base then g₀ else 0) else 0

/-- **`k`-round cheating attack witness**: for any nonzero `g₀ : G`, `k : ℕ`, and key distribution
`keyGen`, `csifishParallelCheatProver k g₀` wins `csifishParallelSigma k` with exact probability
`1 / 2 ^ k`. -/
theorem succProbability_csifishParallelCheatProver [DecidableEq X] (k : ℕ) {g₀ : G} (hg₀ : g₀ ≠ 0)
    (keyGen : PMF (G × X)) :
    Game.succProbability
        ((H.csifishParallelSigma k).directAttack keyGen (H.csifishParallelCheatProver k g₀)) =
      1 / 2 ^ k := by
  have hfree : H.act g₀ H.base ≠ H.base := fun h => hg₀ (H.free g₀ H.base h)
  have hver (e : X) (c : Fin k → Bool) :
      (H.csifishParallelSigma k).verify e (fun _ => H.base) c
        (fun j => if c j then (if e = H.base then g₀ else 0) else 0) =
      decide (c = fun _ => false) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [csifishParallelSigma, SigmaProtocol.parallelRepetition, List.all_eq_true,
      List.mem_finRange, forall_const, funext_iff]
    refine forall_congr' fun j => ?_
    cases hc : c j
    · simp [csifishSigma]
    · by_cases he : e = H.base <;> simp [csifishSigma, he, hfree]
  have hlaw :
      (H.csifishParallelSigma k).directAttack keyGen (H.csifishParallelCheatProver k g₀) =
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
          PMF.pure (decide (c = fun _ => false)) := by
    simp only [SigmaProtocol.directAttack, csifishParallelCheatProver, pmf_norm, hver,
      PMF.bind_const]
  rw [hlaw]
  have hprob :
      ((PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
          PMF.pure (decide (c = fun _ => false))) true =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single (fun _ : Fin k => false)]
    · simp [PMF.uniformOfFintype_apply]
    · intro c hc
      simp [hc]
  ennreal_to_nnreal [Game.succProbability, hprob]
  simp [one_div]

/-- **Non-vacuity of parallel cheating bound**: for `g₀ ≠ 0` and `1 ≤ k`, the cheating prover
succeeds with probability strictly less than `1`. -/
theorem succProbability_csifishParallelCheatProver_lt_one [DecidableEq X] {k : ℕ} (hk : 1 ≤ k)
    {g₀ : G} (hg₀ : g₀ ≠ 0) :
    Game.succProbability ((H.csifishParallelSigma k).directAttack H.csifishKeyGen
      (H.csifishParallelCheatProver k g₀)) < 1 := by
  rw [H.succProbability_csifishParallelCheatProver k hg₀ H.csifishKeyGen]
  have hpow : (1 : ℝ≥0) < (2 : ℝ≥0) ^ k := by
    have : (1 : ℕ) < 2 ^ k := Nat.one_lt_two_pow (by omega)
    exact_mod_cast this
  exact (div_lt_one (by positivity)).mpr hpow

/-- **Reused-commitment attack experiment**: if the honest prover generates `(s, e) ← csifishKeyGen`
and reuses one commitment randomness `b ← G` to answer both challenges `false` and `true`, then
`csifishExtract` recovers the exact secret key `s`. -/
noncomputable def csifishReuseCommitGame [DecidableEq G] [DecidableEq X] : Game := do
  let (s, e) ← H.csifishKeyGen
  let (t, b) ← H.csifishSigma.commit s e
  let z₀ := H.csifishSigma.respond s e b false
  let z₁ := H.csifishSigma.respond s e b true
  return decide (csifishExtract (G := G) (X := X) e t false z₀ true z₁ = s)

/-- **Reused-commitment key-recovery attack witness**: answering both binary challenges under the
same commitment reveals the exact secret key with probability `1`. -/
theorem succProbability_csifishReuseCommitGame [DecidableEq G] [DecidableEq X] :
    Game.succProbability H.csifishReuseCommitGame = 1 := by
  have hlaw : H.csifishReuseCommitGame = PMF.pure true := by
    simp only [csifishReuseCommitGame, csifishKeyGen, csifishSigma, csifishExtract,
      Bool.false_eq_true, ↓reduceIte, sub_sub_cancel, decide_true, pmf_norm, PMF.bind_const]
  simp [Game.succProbability, hlaw]

/-- **Relation non-vacuity**: whenever `2 ≤ |G|`, `csifishRel` has both a satisfying pair and a
non-satisfying pair. -/
theorem csifishRel_nonvacuous (hcard : 2 ≤ Fintype.card G) :
    (∃ s e, H.csifishRel s e) ∧ (∃ s e, ¬ H.csifishRel s e) := by
  have hne : ∃ g : G, g ≠ 0 := by
    have : 1 < Fintype.card G := by omega
    obtain ⟨g, h, hgh⟩ := Fintype.exists_pair_of_one_lt_card this
    exact ⟨g - h, sub_ne_zero.mpr hgh⟩
  obtain ⟨g, hg⟩ := hne
  refine ⟨⟨0, H.base, H.zero_act H.base⟩, ⟨g, H.base, fun h => hg (H.free g H.base h)⟩⟩

end HardHomogeneousSpace

/-! ### Asymptotic uniform strict-PPT identification over a `GroupActionFamily` -/

namespace GroupActionFamily

variable (F : GroupActionFamily)

/-! #### Documented adversary inputs, outputs, and transcript structures -/

/-- Commitment-stage input for a direct CSI-FiSh impersonator: security parameter, public
parameters `d`, and public key `pk = s ★ base`. -/
structure CSIFiShCommitInput where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- Public verification key `s ★ base`. -/
  publicKey : F.Elem params

/-- Encoding of `CSIFiShCommitInput` (`encCSIFiShCommitInput_apply`). -/
enc_structure encCSIFiShCommitInput (F : GroupActionFamily) : CSIFiShCommitInput F where
  secParam : encUnary, params : F.encDesc,
  publicKey : (F.encElem params) using ((F.encElem params).injective)

/-- Commitment-stage output for a CSI-FiSh impersonator: a list of commitments in `F.Elem d` and a
private bit-string state. -/
structure CSIFiShCommitOutput (d : F.Desc) where
  /-- List of parallel commitments `t_i`. -/
  commitments : List (F.Elem d)
  /-- Private prover state word passed to the response stage. -/
  state : List Bool

/-- Encoding of `CSIFiShCommitOutput` (`encCSIFiShCommitOutput_apply`). -/
enc_structure encCSIFiShCommitOutput (F : GroupActionFamily) (d : F.Desc) :
    CSIFiShCommitOutput F d where
  commitments : (encList (F.encElem d)), state : encBits

/-- Response-stage input for a CSI-FiSh impersonator: security parameter, public parameters,
private state word, and challenge bit list. -/
structure CSIFiShRespondInput where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- Private state word saved from the commitment stage. -/
  state : List Bool
  /-- Verifier challenge bit string. -/
  challenge : List Bool

/-- Encoding of `CSIFiShRespondInput` (`encCSIFiShRespondInput_apply`). -/
enc_structure encCSIFiShRespondInput (F : GroupActionFamily) : CSIFiShRespondInput F where
  secParam : encUnary, params : F.encDesc, state : encBits, challenge : encBits

/-- A single round `(commitment, challenge, response)` of binary CSI-FiSh over `d`. -/
structure CSIFiShRound (d : F.Desc) where
  /-- Round commitment `t`. -/
  commitment : F.Elem d
  /-- Round challenge bit `c`. -/
  challenge : Bool
  /-- Round response `z`. -/
  response : F.Group d

/-- A single `m`-round parallel CSI-FiSh conversation `(commitments, challenge, responses)`. -/
structure CSIFiShTranscript (d : F.Desc) where
  /-- Parallel commitments `t_i`. -/
  commitments : List (F.Elem d)
  /-- Challenge bit string `c`. -/
  challenge : List Bool
  /-- Parallel responses `z_i`. -/
  responses : List (F.Group d)

/-- Encoding of `CSIFiShTranscript` (`encCSIFiShTranscript_apply`). -/
enc_structure encCSIFiShTranscript (F : GroupActionFamily) (d : F.Desc) :
    CSIFiShTranscript F d where
  commitments : (encList (F.encElem d)), challenge : encBits,
  responses : (encList (F.encGroup d))

/-- Commitment-stage input for an eavesdropping CSI-FiSh adversary: security parameter, public
parameters, public key, and a list of overheard parallel transcripts. -/
structure CSIFiShEavesdropInput where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the hard homogeneous space. -/
  params : F.Desc
  /-- Public verification key `s ★ base`. -/
  publicKey : F.Elem params
  /-- Overheard honest parallel conversations. -/
  transcripts : List (F.CSIFiShTranscript params)

/-- Encoding of `CSIFiShEavesdropInput` (`encCSIFiShEavesdropInput_apply`). -/
enc_structure encCSIFiShEavesdropInput (F : GroupActionFamily) : CSIFiShEavesdropInput F where
  secParam : encUnary, params : F.encDesc,
  publicKey : (F.encElem params) using ((F.encElem params).injective),
  transcripts : (encList (F.encCSIFiShTranscript params)) using
    ((encList (F.encCSIFiShTranscript params)).injective)

/-! #### List-encoded parallel verifier, extractor, and Sigma protocol -/

/-- List-level `m`-round parallel CSI-FiSh verifier: checks that `t`, `c`, and `z` all have length
`m` and that each coordinate `i < m` satisfies `z_i ★ (if c_i then pk else base) = t_i`. -/
@[expose] def csifishVerifyList (d : F.Desc) (pk : F.Elem d) (m : ℕ) (t : List (F.Elem d))
    (c : List Bool) (z : List (F.Group d)) : Bool :=
  (t.length == m) && (c.length == m) && (z.length == m) &&
    (List.range m).all fun i =>
      decide (F.act d (z.getD i 0) (if c.getD i false then pk else F.base d) =
        t.getD i (F.base d))

/-- List-level special-soundness extractor for `m`-round parallel CSI-FiSh: finds the first index
`i < m` where `c` and `c'` differ (defaulting to `0` if none exists) and applies the binary
extractor at coordinate `i`. -/
@[expose] def csifishListExtract (d : F.Desc) (m : ℕ) (c : List Bool) (z : List (F.Group d))
    (c' : List Bool) (z' : List (F.Group d)) : F.Group d :=
  let idx := ((List.range m).find? fun i => c.getD i false != c'.getD i false).getD 0
  if c.getD idx false then z'.getD idx 0 - z.getD idx 0 else z.getD idx 0 - z'.getD idx 0

/-- Word-level implementation of `csifishListExtract` operating on lists of encoded group elements
without requiring any group decoder. -/
private def csifishListExtractWord (d : F.Desc) (m : ℕ) (c c' : List Bool)
    (z z' : List (List Bool)) : List Bool :=
  let idx := ((List.range m).find? fun i => c.getD i false != c'.getD i false).getD 0
  let zi := if idx < z.length then z.getD idx [] else F.zeroWord d
  let z'i := if idx < z'.length then z'.getD idx [] else F.zeroWord d
  if c.getD idx false then
    F.addWord (d, z'i, F.negWord (d, zi))
  else
    F.addWord (d, zi, F.negWord (d, z'i))

/-- `csifishListExtractWord` computes the encoding of `csifishListExtract` on encoded response
lists. -/
private theorem csifishListExtractWord_encode (d : F.Desc) (m : ℕ) (c : List Bool)
    (z : List (F.Group d)) (c' : List Bool) (z' : List (F.Group d)) :
    F.csifishListExtractWord d m c c' (z.map (F.encGroup d)) (z'.map (F.encGroup d)) =
      F.encGroup d (F.csifishListExtract d m c z c' z') := by
  have hget (l : List (F.Group d)) (i : ℕ) :
      (if i < (l.map (F.encGroup d)).length then (l.map (F.encGroup d)).getD i []
        else F.zeroWord d) = F.encGroup d (l.getD i 0) := by
    rw [List.length_map, F.zeroWord_eq d]
    split_ifs with hi
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
  unfold csifishListExtractWord csifishListExtract
  dsimp only
  rw [hget z, hget z']
  split_ifs <;> rw [F.negWord_encode, F.addWord_encode, sub_eq_add_neg]

/-- Fixed-parameter list-encoded `m`-round parallel CSI-FiSh Sigma protocol, connecting the word
impersonation games directly to `SigmaProtocol.directAttack`. -/
noncomputable def csifishListSigma (d : F.Desc) (m : ℕ) :
    SigmaProtocol (F.Group d) (F.Elem d) (List (F.Elem d)) (BitString m) (List (F.Group d)) where
  State := Fin m → F.Group d
  commit _ _ :=
    (PMF.iid (PMF.uniformOfFintype (F.Group d)) m).map fun bs =>
      (List.ofFn fun j => F.act d (bs j) (F.base d), bs)
  respond s _ bs c := List.ofFn fun j => if c j then bs j - s else bs j
  verify pk t c z := F.csifishVerifyList d pk m t (List.ofFn c) z

/-- Acceptance characterization of `csifishListSigma`. -/
theorem csifishListSigma_accepts_iff (d : F.Desc) {m : ℕ} (pk : F.Elem d) (t : List (F.Elem d))
    (c : BitString m) (z : List (F.Group d)) :
    (F.csifishListSigma d m).Accepts pk t c z ↔
      t.length = m ∧ z.length = m ∧
        ∀ i (hi : i < m),
          F.act d (z.getD i 0) (if c ⟨i, hi⟩ then pk else F.base d) = t.getD i (F.base d) := by
  simp only [SigmaProtocol.Accepts, csifishListSigma, csifishVerifyList, Bool.and_eq_true,
    beq_iff_eq, List.length_ofFn, and_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨⟨ht, hz⟩, hall⟩ => ⟨ht, hz, fun i hi => ?_⟩,
    fun ⟨ht, hz, hall⟩ => ⟨⟨ht, hz⟩, fun i hi => ?_⟩⟩
  · have hbit : (List.ofFn c).getD i false = c ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    simpa only [hbit] using hall i hi
  · have hbit : (List.ofFn c).getD i false = c ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    simpa only [hbit] using hall i hi

/-- **Special soundness** of `csifishListSigma` using `csifishListExtract`. -/
theorem csifishListSigma_specialSoundness (d : F.Desc) (m : ℕ) :
    (F.csifishListSigma d m).SpecialSoundness (F.space d).csifishRel
      (fun _ _ c z c' z' => F.csifishListExtract d m (List.ofFn c) z (List.ofFn c') z') := by
  intro pk t c z c' z' hc hz hz'
  rw [F.csifishListSigma_accepts_iff] at hz hz'
  have hbit (f : BitString m) (i : ℕ) (hi : i < m) :
      (List.ofFn f).getD i false = f ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  cases hfind : (List.range m).find? (fun i =>
      (List.ofFn c).getD i false != (List.ofFn c').getD i false) with
  | none =>
    exfalso
    apply hc
    funext ⟨i, hi⟩
    have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
    rw [hbit c i hi, hbit c' i hi] at hnone
    simpa using hnone
  | some i =>
    have hi : i < m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hne : c ⟨i, hi⟩ ≠ c' ⟨i, hi⟩ := by
      have hs := List.find?_some hfind
      rw [hbit c i hi, hbit c' i hi] at hs
      simpa using hs
    have hext : F.csifishListExtract d m (List.ofFn c) z (List.ofFn c') z' =
        HardHomogeneousSpace.csifishExtract (G := F.Group d) (X := F.Elem d)
          pk (t.getD i (F.base d)) (c ⟨i, hi⟩) (z.getD i 0) (c' ⟨i, hi⟩) (z'.getD i 0) := by
      simp only [csifishListExtract, hfind, Option.getD_some, hbit c i hi,
        HardHomogeneousSpace.csifishExtract]
    dsimp only
    rw [hext]
    exact (F.space d).csifishSigma_specialSoundness pk (t.getD i (F.base d))
      (c ⟨i, hi⟩) (z.getD i 0) (c' ⟨i, hi⟩) (z'.getD i 0) hne
      ((F.space d).csifishSigma_accepts_iff.mpr (hz.2.2 i hi))
      ((F.space d).csifishSigma_accepts_iff.mpr (hz'.2.2 i hi))

/-! #### Uniform strict-PPT direct impersonation and rewinding reduction -/

/-- A uniform direct impersonator against parallel CSI-FiSh over `F`: commits to a list of set
elements with a private bit-string state, then answers a challenge bit string with a list of group
elements. -/
structure CSIFiShImpersonator where
  /-- Commitment stage, outputting parallel commitments and private state. -/
  commit : (input : F.CSIFiShCommitInput) → ProbComp (F.CSIFiShCommitOutput input.params)
  /-- Response stage, outputting parallel group-element responses. -/
  respond : (input : F.CSIFiShRespondInput) → ProbComp (List (F.Group input.params))

variable {F} in
/-- Both stages of a `CSIFiShImpersonator` are uniform strict PPT under their declared encodings. -/
@[expose] def CSIFiShImpersonator.IsPPT (A : F.CSIFiShImpersonator) : Prop :=
  IsPPTOn F.encCSIFiShCommitInput encBits
      (fun input => F.encCSIFiShCommitOutput input.params <$> A.commit input) ∧
    IsPPTOn F.encCSIFiShRespondInput encBits
      (fun input => encList (F.encGroup input.params) <$> A.respond input)

/-- Fixed-parameter `SigmaProtocol.Impersonator` view of `A` at security parameter `n`, parameters
`d`, and challenge length `m`. -/
noncomputable def CSIFiShImpersonator.toImpersonator {F : GroupActionFamily}
    (A : F.CSIFiShImpersonator) (n : ℕ) (d : F.Desc) (m : ℕ) :
    SigmaProtocol.Impersonator (F.Elem d) (List (F.Elem d)) (BitString m) (List (F.Group d)) where
  State := List Bool
  commit pk := (ProbComp.eval (A.commit ⟨n, d, pk⟩)).map fun cs => (cs.commitments, cs.state)
  respond st c := ProbComp.eval (A.respond ⟨n, d, st, List.ofFn c⟩)

/-- **Rewinding vectorization adversary** built from a direct CSI-FiSh impersonator `A`: commit
once, run `A.respond` on two independent uniform `k n`-bit challenges from the same state, and
apply `csifishListExtract`. -/
noncomputable def CSIFiShImpersonator.rewind {F : GroupActionFamily} (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) : F.VecAdversary := fun n d pk => do
  let cs ← A.commit ⟨n, d, pk⟩
  let c ← BitString.sampleList (k n)
  let c' ← BitString.sampleList (k n)
  let z ← A.respond ⟨n, d, cs.state, c⟩
  let z' ← A.respond ⟨n, d, cs.state, c'⟩
  return F.csifishListExtract d (k n) c z c' z'

open scoped GroupActionFamily in
/-- **Uniform strict-PPT certificate for the rewinding extractor**: `(A.rewind k).IsPPT` whenever
`k` is computable in unary polynomial time and `A` is uniform strict PPT. -/
theorem isPPT_csifishRewind {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    {A : F.CSIFiShImpersonator} (hA : A.IsPPT) : (A.rewind k).IsPPT := by
  let comWord (input : F.CSIFiShCommitInput) : ProbComp (List (List Bool) × List Bool) :=
    (fun cs => (cs.commitments.map (F.encElem input.params), cs.state)) <$> A.commit input
  let respWord (input : F.CSIFiShRespondInput) : ProbComp (List (List Bool)) :=
    (List.map (F.encGroup input.params)) <$> A.respond input
  have hcom : IsPPTOn F.encCSIFiShCommitInput (encProd (encList encBits) encBits) comWord := by
    refine hA.1.congr_enc id (fun _ => rfl) fun i => ?_
    simp only [comWord, ProbComp.eval_map, PMF.map_comp]
    congr 1; funext cs
    simp [encCSIFiShCommitOutput_apply, encList_eq_encList_bits_map]
  have hresp : IsPPTOn F.encCSIFiShRespondInput (encList encBits) respWord := by
    refine hA.2.congr_enc id (fun _ => rfl) fun i => ?_
    simp only [respWord, ProbComp.eval_map, PMF.map_comp]
    congr 1; funext z
    simp [encList_eq_encList_bits_map]
  suffices hword : IsPPTOn F.encVecInput encBits (fun input => do
      let cs ← comWord ⟨input.secParam, input.params, input.target⟩
      let c ← BitString.sampleList (k input.secParam)
      let c' ← BitString.sampleList (k input.secParam)
      let z ← respWord ⟨input.secParam, input.params, cs.2, c⟩
      let z' ← respWord ⟨input.secParam, input.params, cs.2, c'⟩
      return F.csifishListExtractWord input.params (k input.secParam) c c' z z') by
    refine hword.congr fun i => ?_
    simp only [comWord, respWord, CSIFiShImpersonator.rewind, pmf_norm,
      F.csifishListExtractWord_encode]
  realize_ppt [csifishListExtractWord]

/-- Ideal-key direct impersonation game for `k n`-round parallel CSI-FiSh over `F`: draw
`d ← setup n` and run `SigmaProtocol.directAttack` on `csifishListSigma d (k n)` with uniform key
generation `csifishKeyGen`. -/
noncomputable def csifishDirectIdealGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) (n : ℕ) : Game := do
  let d ← setup n
  (F.csifishListSigma d (k n)).directAttack (F.space d).csifishKeyGen (A.toImpersonator n d (k n))

/-- Fair-coin direct impersonation game for `k n`-round parallel CSI-FiSh over `F`: draw
`d ← setup n`, sample the secret key via the strict-PPT sampler `F.sampleGroup n d`, and run the
impersonator against a uniform `k n`-bit challenge. -/
@[expose] noncomputable def csifishDirectProbGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) (n : ℕ) : Game := do
  let d ← setup n
  let s ← ProbComp.eval (F.sampleGroup n d)
  let pk := F.act d s (F.base d)
  let cs ← ProbComp.eval (A.commit ⟨n, d, pk⟩)
  let c ← BitString.uniformList (k n)
  let z ← ProbComp.eval (A.respond ⟨n, d, cs.state, c⟩)
  return F.csifishVerifyList d pk (k n) cs.commitments c z

/-- At fixed parameters `d`, the generic one-way game for the rewound impersonator equals the
vectorization experiment for `A.rewind k`. -/
private theorem oneWayGame_csifish_eq (d : F.Desc) (k : ℕ → ℕ) (A : F.CSIFiShImpersonator)
    (n : ℕ) :
    SigmaProtocol.oneWayGame (F.space d).csifishKeyGen (F.space d).csifishRel
        ((A.toImpersonator n d (k n)).rewind
          (fun _ _ c z c' z' => F.csifishListExtract d (k n) (List.ofFn c) z (List.ofFn c') z')) =
      ProbComp.eval ((F.space d).vecExperiment (A.rewind k n d)) := by
  simp only [SigmaProtocol.oneWayGame, HardHomogeneousSpace.csifishKeyGen,
    HardHomogeneousSpace.csifishRel, HardHomogeneousSpace.vecExperiment,
    SigmaProtocol.Impersonator.rewind, CSIFiShImpersonator.rewind,
    CSIFiShImpersonator.toImpersonator, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_uniform, pmf_norm]
  rfl

/-- Concrete ideal-key direct impersonation bound: `ε ≤ 1 / 2 ^ k n + √ε'`, where `ε'` is the
vectorization success probability of `A.rewind k`. -/
theorem succProbability_csifishDirectIdealGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) (n : ℕ) :
    (Game.succProbability (F.csifishDirectIdealGame setup k A n) : ℝ) ≤
      1 / 2 ^ k n + √(Game.succProbability (F.vecGame setup (A.rewind k) n)) := by
  let g (d : F.Desc) : Game :=
    (F.csifishListSigma d (k n)).directAttack (F.space d).csifishKeyGen
      (A.toImpersonator n d (k n))
  let vec (d : F.Desc) : Game := ProbComp.eval ((F.space d).vecExperiment (A.rewind k n d))
  have hsq : (Game.succProbability ((setup n).bind g) : ℝ) ^ 2 -
      (1 / 2 ^ k n : ℝ) * Game.succProbability ((setup n).bind g) ≤
      Game.succProbability ((setup n).bind vec) :=
    Game.sq_sub_mul_le_bind (setup n) g vec fun d _ => by
      have h := SigmaProtocol.sq_sub_le_oneWayGame_rewind
        ((F.csifishListSigma_specialSoundness d (k n)).specialSoundOn (F.space d).csifishKeyGen)
        (A.toImpersonator n d (k n))
      rw [F.oneWayGame_csifish_eq] at h
      simpa only [g, vec, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, div_eq_inv_mul, one_div, mul_one] using h
  change (Game.succProbability ((setup n).bind g) : ℝ) ≤
    1 / 2 ^ k n + √(Game.succProbability ((setup n).bind vec))
  by_cases hle : (Game.succProbability ((setup n).bind g) : ℝ) ≤ 1 / 2 ^ k n
  · linarith [Real.sqrt_nonneg (Game.succProbability ((setup n).bind vec) : ℝ)]
  · have hpos : (0 : ℝ) ≤ 1 / 2 ^ k n := by positivity
    have hdiff : ((Game.succProbability ((setup n).bind g) : ℝ) - 1 / 2 ^ k n) ^ 2 ≤
        Game.succProbability ((setup n).bind vec) := by nlinarith
    linarith [Real.le_sqrt_of_sq_le hdiff]

/-- Replacing fair-coin key generation in `csifishDirectProbGame` by uniform key generation in
`csifishDirectIdealGame` changes `Game.advantage` by at most `F.sampleErr n`. -/
theorem advantage_csifishDirectProbGame_ideal_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) (n : ℕ) :
    Game.advantage (F.csifishDirectProbGame setup k A n)
      (F.csifishDirectIdealGame setup k A n) ≤ F.sampleErr n := by
  unfold csifishDirectProbGame csifishDirectIdealGame
  peel_binds d
  simp only [SigmaProtocol.directAttack, csifishListSigma, HardHomogeneousSpace.csifishKeyGen,
    CSIFiShImpersonator.toImpersonator, BitString.uniformList, pmf_norm]
  exact F.advantage_bind_sampleGroup_le n d _

/-- **Concrete fair-coin direct impersonation bound**:
`ε ≤ F.sampleErr n + 1 / 2 ^ k n + √ε'`, where `ε'` is the vectorization success probability of
`A.rewind k`. -/
theorem succProbability_csifishDirectProbGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.CSIFiShImpersonator) (n : ℕ) :
    (Game.succProbability (F.csifishDirectProbGame setup k A n) : ℝ) ≤
      F.sampleErr n + 1 / 2 ^ k n + √(Game.succProbability (F.vecGame setup (A.rewind k) n)) := by
  game_trans using [F.advantage_csifishDirectProbGame_ideal_le setup k A n,
    F.succProbability_csifishDirectIdealGame_le setup k A n]

/-- **Direct impersonation security of parallel CSI-FiSh under `Vectorization`**: if
`F.Vectorization setup` holds, `k` is computable in unary polynomial time, and `1 / 2 ^ k n` is
negligible, then every uniform strict-PPT `CSIFiShImpersonator` succeeds in
`csifishDirectProbGame` with negligible probability. -/
theorem Vectorization.csifishDirectProb_secure {F : GroupActionFamily} {setup : ℕ → PMF F.Desc}
    (hVec : F.Vectorization setup) {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    (hchallenge : Negligible fun n => 1 / 2 ^ k n)
    {A : F.CSIFiShImpersonator} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.csifishDirectProbGame setup k A n) := by
  have hrewind := hVec _ (F.isPPT_csifishRewind hk hA)
  have herr := F.negligible_sampleErr
  negligible using fun n => F.succProbability_csifishDirectProbGame_le setup k A n

/-! #### Eavesdropping impersonation security via strict-PPT simulation -/

/-- A uniform eavesdropping adversary against parallel CSI-FiSh over `F`: sees the public key and a
list of overheard parallel transcripts before committing, then responds to a fresh challenge. -/
structure CSIFiShEavesdropper where
  /-- Commitment stage seeing the overheard transcripts. -/
  commit : (input : F.CSIFiShEavesdropInput) → ProbComp (F.CSIFiShCommitOutput input.params)
  /-- Response stage from the saved state and fresh challenge. -/
  respond : (input : F.CSIFiShRespondInput) → ProbComp (List (F.Group input.params))

variable {F} in
/-- Both stages of a `CSIFiShEavesdropper` are uniform strict PPT under their declared encodings.
-/
@[expose] def CSIFiShEavesdropper.IsPPT (A : F.CSIFiShEavesdropper) : Prop :=
  IsPPTOn F.encCSIFiShEavesdropInput encBits
      (fun input => F.encCSIFiShCommitOutput input.params <$> A.commit input) ∧
    IsPPTOn F.encCSIFiShRespondInput encBits
      (fun input => encList (F.encGroup input.params) <$> A.respond input)

/-- One fair-coin honest round of binary CSI-FiSh: sample `b ← sampleGroup n d`, `c ← Bool`, and
output `⟨b ★ base, c, if c then b - s else b⟩`. -/
@[expose] noncomputable def csifishRealRound (n : ℕ) (d : F.Desc) (s : F.Group d) :
    ProbComp (F.CSIFiShRound d) := do
  let b ← F.sampleGroup n d
  let c ← ProbComp.uniform Bool
  return ⟨F.act d b (F.base d), c, if c then b - s else b⟩

/-- One fair-coin simulated round of binary CSI-FiSh without the secret key: sample `c ← Bool`,
`z ← sampleGroup n d`, and output `⟨z ★ (if c then pk else base), c, z⟩`. -/
@[expose] noncomputable def csifishSimRound (n : ℕ) (d : F.Desc) (pk : F.Elem d) :
    ProbComp (F.CSIFiShRound d) := do
  let c ← ProbComp.uniform Bool
  let z ← F.sampleGroup n d
  return ⟨F.act d z (if c then pk else F.base d), c, z⟩

/-- Assemble a list of single-round records into a `CSIFiShTranscript`. -/
@[expose] def csifishAssembleTranscript (d : F.Desc) (rounds : List (F.CSIFiShRound d)) :
    F.CSIFiShTranscript d where
  commitments := rounds.map CSIFiShRound.commitment
  challenge := rounds.map CSIFiShRound.challenge
  responses := rounds.map CSIFiShRound.response

/-- Fair-coin honest `m`-round parallel CSI-FiSh transcript. -/
@[expose] noncomputable def csifishRealTranscript (n : ℕ) (d : F.Desc) (s : F.Group d) (m : ℕ) :
    ProbComp (F.CSIFiShTranscript d) :=
  F.csifishAssembleTranscript d <$> OracleComp.replicate m (F.csifishRealRound n d s)

/-- Fair-coin simulated `m`-round parallel CSI-FiSh transcript (without the secret key). -/
@[expose] noncomputable def csifishSimulatedTranscript (n : ℕ) (d : F.Desc) (pk : F.Elem d)
    (m : ℕ) : ProbComp (F.CSIFiShTranscript d) :=
  F.csifishAssembleTranscript d <$> OracleComp.replicate m (F.csifishSimRound n d pk)

/-- **Completeness of fair-coin parallel CSI-FiSh**: every transcript in the support of
`csifishRealTranscript n d s m` passes `csifishVerifyList` under public key `s ★ base`. -/
theorem csifishVerifyList_of_mem_support_csifishRealTranscript (n : ℕ) (d : F.Desc)
    (s : F.Group d) (m : ℕ) {tr : F.CSIFiShTranscript d}
    (htr : tr ∈ (ProbComp.eval (F.csifishRealTranscript n d s m)).support) :
    F.csifishVerifyList d (F.act d s (F.base d)) m tr.commitments tr.challenge tr.responses =
      true := by
  have hround : ∀ r ∈ (ProbComp.eval (F.csifishRealRound n d s)).support,
      F.act d r.response (if r.challenge then F.act d s (F.base d) else F.base d) =
        r.commitment := by
    intro r hr
    supp_cases hr [csifishRealRound] with ⟨b, -, c, -, rfl⟩
    cases c <;> simp [act]
  rw [csifishRealTranscript, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp] at htr
  supp_cases htr with ⟨rs, hrs, rfl⟩
  dsimp only [Function.comp_apply, csifishAssembleTranscript]
  simp only [csifishVerifyList, Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_ofFn,
    and_self, true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hmem : rs ⟨i, hi⟩ ∈ (ProbComp.eval (F.csifishRealRound n d s)).support :=
    (Probability.PMF.mem_support_iid_iff _ _).mp hrs ⟨i, hi⟩
  have hget {α : Type} (f : F.CSIFiShRound d → α) (x₀ : α) :
      ((List.ofFn rs).map f).getD i x₀ = f (rs ⟨i, hi⟩) := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_ofFn]
  rw [hget (fun r => r.response) 0, hget (fun r => r.challenge) false,
    hget (fun r => r.commitment) (F.base d)]
  exact hround (rs ⟨i, hi⟩) hmem

/-- One fair-coin honest round is within statistical distance `2 * F.sampleErr n` of one fair-coin
simulated round on `pk = s ★ base`. -/
theorem closeTo_csifishRealRound_simRound (n : ℕ) (d : F.Desc) (s : F.Group d) :
    CloseTo (ProbComp.eval (F.csifishRealRound n d s))
      (ProbComp.eval (F.csifishSimRound n d (F.act d s (F.base d))))
      (2 * F.sampleErr n : ℝ≥0) := by
  let idealHonest : PMF (F.CSIFiShRound d) :=
    (PMF.uniformOfFintype (F.Group d)).bind fun b =>
      (PMF.uniformOfFintype Bool).bind fun c =>
        PMF.pure ⟨F.act d b (F.base d), c, if c then b - s else b⟩
  let idealSim : PMF (F.CSIFiShRound d) :=
    (PMF.uniformOfFintype Bool).bind fun c =>
      (PMF.uniformOfFintype (F.Group d)).bind fun z =>
        PMF.pure ⟨F.act d z (if c then F.act d s (F.base d) else F.base d), c, z⟩
  have h1 : CloseTo (ProbComp.eval (F.csifishRealRound n d s)) idealHonest (F.sampleErr n) := by
    simpa only [csifishRealRound, idealHonest, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform] using (F.closeTo_sampleGroup n d).bind_left _
  have hmid : idealHonest = idealSim := by
    simp only [idealHonest, idealSim]
    pmf_swap with c
    cases c
    · rfl
    · simp only [↓reduceIte]
      relabel_uniform ← (· + s) with z
      simp only [(F.space d).add_act, add_sub_cancel_right]
  have h2 : CloseTo idealSim (ProbComp.eval (F.csifishSimRound n d (F.act d s (F.base d))))
      (F.sampleErr n) := by
    simp only [csifishSimRound, idealSim, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    peel_binds c
    exact (F.closeTo_sampleGroup n d).symm.bind_left _
  rw [hmid] at h1
  convert h1.trans h2 using 1
  rw [← ENNReal.coe_add, two_mul]

/-- One fair-coin `m`-round honest parallel transcript is within statistical distance
`2 * m * F.sampleErr n` of one simulated parallel transcript. -/
theorem closeTo_csifishRealTranscript_simulated (n : ℕ) (d : F.Desc) (s : F.Group d) (m : ℕ) :
    CloseTo (ProbComp.eval (F.csifishRealTranscript n d s m))
      (ProbComp.eval (F.csifishSimulatedTranscript n d (F.act d s (F.base d)) m))
      ((2 * m : ℕ) * F.sampleErr n : ℝ≥0) := by
  have hrep := (F.closeTo_csifishRealRound_simRound n d s).eval_replicate m
  have hε : (m : ℝ≥0∞) * ((2 * F.sampleErr n : ℝ≥0) : ℝ≥0∞) =
      (((2 * m : ℕ) * F.sampleErr n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast,
      Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (m : ℝ≥0∞) 2]
  rw [← hε]
  simpa only [csifishRealTranscript, csifishSimulatedTranscript, ProbComp.eval_map] using
    hrep.map (F.csifishAssembleTranscript d)

/-- `Q` independent fair-coin `m`-round honest parallel transcripts are within statistical distance
`2 * Q * m * F.sampleErr n` of `Q` simulated parallel transcripts. -/
theorem closeTo_replicate_csifishRealTranscript_simulated (n : ℕ) (d : F.Desc) (s : F.Group d)
    (m Q : ℕ) :
    CloseTo (ProbComp.eval (OracleComp.replicate Q (F.csifishRealTranscript n d s m)))
      (ProbComp.eval (OracleComp.replicate Q
        (F.csifishSimulatedTranscript n d (F.act d s (F.base d)) m)))
      ((2 * Q * m : ℕ) * F.sampleErr n : ℝ≥0) := by
  have h := (F.closeTo_csifishRealTranscript_simulated n d s m).eval_replicate Q
  convert h using 1
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat]
  ring

open scoped GroupActionFamily in
/-- Uniform strict-PPT certificate for an `m`-round simulated parallel transcript
`csifishSimulatedTranscript`. -/
theorem isPPTOn_csifishSimulatedTranscript {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    IsPPTOn F.encCSIFiShCommitInput encBits fun input =>
      F.encCSIFiShTranscript input.params <$>
        F.csifishSimulatedTranscript input.secParam input.params input.publicKey
          (k input.secParam) := by
  let simRoundWord (input : F.CSIFiShCommitInput) : ProbComp (List Bool × Bool × List Bool) := do
    let c ← ProbComp.uniform Bool
    let zWord ← F.encGroup input.params <$> F.sampleGroup input.secParam input.params
    let tWord := F.evalActWord (input.params, zWord,
      if c then F.encElem input.params input.publicKey else F.baseWord input.params)
    return (tWord, c, zWord)
  suffices hword : IsPPTOn F.encCSIFiShCommitInput encBits (fun input =>
      (fun rs => encProd (encList encBits) (encProd encBits (encList encBits))
        (rs.map (·.1), rs.map (·.2.1), rs.map (·.2.2))) <$>
      OracleComp.replicate (k input.secParam) (simRoundWord input)) by
    refine hword.congr fun input => ?_
    have hround : ProbComp.eval (simRoundWord input) =
        (ProbComp.eval (F.csifishSimRound input.secParam input.params input.publicKey)).map
          fun r => (F.encElem input.params r.commitment, r.challenge,
            F.encGroup input.params r.response) := by
      simp only [simRoundWord, csifishSimRound, pmf_norm, F.baseWord_eq]
      congr 1; funext c; congr 1; funext z
      cases c <;> simp [F.evalActWord_encode]
    simp only [csifishSimulatedTranscript, ProbComp.eval_map, ProbComp.eval_replicate_iid, hround,
      PMF.iid_map, PMF.map_comp]
    congr 1; funext rs
    simp [Function.comp_def, csifishAssembleTranscript, encCSIFiShTranscript_apply,
      encList_eq_encList_bits_map, List.map_map, List.map_ofFn]
  have _ := isPPTOn_uniform_bool F.encCSIFiShCommitInput
  realize_ppt [simRoundWord]

/-- Turn a CSI-FiSh eavesdropping adversary into a direct impersonator by simulating `Q n`
independent `k n`-round transcripts on the public key before running `A.commit`. -/
noncomputable def CSIFiShEavesdropper.toDirect {F : GroupActionFamily} (k Q : ℕ → ℕ)
    (A : F.CSIFiShEavesdropper) : F.CSIFiShImpersonator where
  commit input := do
    let views ← OracleComp.replicate (Q input.secParam)
      (F.csifishSimulatedTranscript input.secParam input.params input.publicKey (k input.secParam))
    A.commit ⟨input.secParam, input.params, input.publicKey, views⟩
  respond := A.respond

open scoped GroupActionFamily in
/-- **Uniform strict-PPT certificate for the eavesdropping-to-direct reduction**:
`(A.toDirect k Q).IsPPT` whenever `k`, `Q` are unary polynomial-time and `A` is uniform strict
PPT. -/
theorem isPPT_csifishEavesdropToDirect {k Q : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    {A : F.CSIFiShEavesdropper} (hA : A.IsPPT) : (A.toDirect k Q).IsPPT := by
  refine ⟨?_, hA.2⟩
  let simTrWord (input : F.CSIFiShCommitInput) : ProbComp (List Bool) :=
    F.encCSIFiShTranscript input.params <$>
      F.csifishSimulatedTranscript input.secParam input.params input.publicKey (k input.secParam)
  have hsim : IsPPTOn F.encCSIFiShCommitInput encBits simTrWord :=
    F.isPPTOn_csifishSimulatedTranscript hk
  have hprep : IsPPTOn F.encCSIFiShCommitInput F.encCSIFiShEavesdropInput fun input =>
      (fun views => (⟨input.secParam, input.params, input.publicKey, views⟩ :
        F.CSIFiShEavesdropInput)) <$>
        OracleComp.replicate (Q input.secParam)
          (F.csifishSimulatedTranscript input.secParam input.params input.publicKey
            (k input.secParam)) := by
    suffices hword : IsPPTOn F.encCSIFiShCommitInput encBits (fun input =>
        (fun vs => encProd encUnary (encProd F.encDesc (encProd encBits (encList encBits)))
          (input.secParam, input.params, F.encElem input.params input.publicKey, vs)) <$>
        OracleComp.replicate (Q input.secParam) (simTrWord input)) by
      refine hword.congr_enc id (fun _ => rfl) fun input => ?_
      simp only [simTrWord, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.iid_map,
        PMF.map_comp]
      congr 1; funext vs
      simp [Function.comp_def, encCSIFiShEavesdropInput_apply, encList_eq_encList_bits_map,
        List.map_ofFn]
    realize_ppt
  refine (hprep.bind hA.1).congr fun input => ?_
  simp only [CSIFiShEavesdropper.toDirect, pmf_norm]

/-- Fair-coin eavesdropping impersonation game for `k n`-round parallel CSI-FiSh over `F`:
sample `d ← setup n` and secret key `s ← sampleGroup n d`, provide `Q n` fair-coin honest
`k n`-round conversations, and run the eavesdropping adversary against a fresh `k n`-bit
challenge. -/
@[expose] noncomputable def csifishEavesdropProbGame (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (A : F.CSIFiShEavesdropper) (n : ℕ) : Game := do
  let d ← setup n
  let s ← ProbComp.eval (F.sampleGroup n d)
  let pk := F.act d s (F.base d)
  let views ← ProbComp.eval (OracleComp.replicate (Q n) (F.csifishRealTranscript n d s (k n)))
  let cs ← ProbComp.eval (A.commit ⟨n, d, pk, views⟩)
  let c ← BitString.uniformList (k n)
  let z ← ProbComp.eval (A.respond ⟨n, d, cs.state, c⟩)
  return F.csifishVerifyList d pk (k n) cs.commitments c z

/-- Replacing fair-coin key generation and `Q n` honest transcripts in `csifishEavesdropProbGame`
by uniform key generation and simulated transcripts in
`csifishDirectIdealGame setup k (A.toDirect k Q)` changes `Game.advantage` by at most
`(2 * Q n * k n + 1) * F.sampleErr n`. -/
theorem advantage_csifishEavesdropProbGame_directIdeal_le (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (A : F.CSIFiShEavesdropper) (n : ℕ) :
    Game.advantage (F.csifishEavesdropProbGame setup k Q A n)
      (F.csifishDirectIdealGame setup k (A.toDirect k Q) n) ≤
      ((2 * Q n * k n + 1 : ℕ) : ℝ≥0) * F.sampleErr n := by
  let hybrid : Game := do
    let d ← setup n
    let s ← ProbComp.eval (F.sampleGroup n d)
    let pk := F.act d s (F.base d)
    let views ← ProbComp.eval
      (OracleComp.replicate (Q n) (F.csifishSimulatedTranscript n d pk (k n)))
    let cs ← ProbComp.eval (A.commit ⟨n, d, pk, views⟩)
    let c ← BitString.uniformList (k n)
    let z ← ProbComp.eval (A.respond ⟨n, d, cs.state, c⟩)
    return F.csifishVerifyList d pk (k n) cs.commitments c z
  have h1 : Game.advantage (F.csifishEavesdropProbGame setup k Q A n) hybrid ≤
      ((2 * Q n * k n : ℕ) : ℝ≥0) * F.sampleErr n := by
    unfold csifishEavesdropProbGame
    dsimp only [hybrid]
    peel_binds d s
    exact Game.advantage_bind_le_of_closeTo
      (F.closeTo_replicate_csifishRealTranscript_simulated n d s (k n) (Q n)) _
  have h2 : Game.advantage hybrid (F.csifishDirectIdealGame setup k (A.toDirect k Q) n) ≤
      F.sampleErr n := by
    dsimp only [hybrid]
    unfold csifishDirectIdealGame
    peel_binds d
    simp only [SigmaProtocol.directAttack, csifishListSigma, HardHomogeneousSpace.csifishKeyGen,
      CSIFiShImpersonator.toImpersonator, CSIFiShEavesdropper.toDirect, BitString.uniformList,
      pmf_norm]
    exact F.advantage_bind_sampleGroup_le n d _
  calc
    Game.advantage (F.csifishEavesdropProbGame setup k Q A n)
        (F.csifishDirectIdealGame setup k (A.toDirect k Q) n)
      ≤ ((2 * Q n * k n : ℕ) : ℝ≥0) * F.sampleErr n + F.sampleErr n :=
        (Game.advantage_triangle _ hybrid _).trans (add_le_add h1 h2)
    _ = ((2 * Q n * k n + 1 : ℕ) : ℝ≥0) * F.sampleErr n := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Concrete fair-coin eavesdropping impersonation bound**:
`ε ≤ (2 * Q n * k n + 1) * F.sampleErr n + 1 / 2 ^ k n + √ε'`, where `ε'` is the vectorization
success probability of `(A.toDirect k Q).rewind k`. -/
theorem succProbability_csifishEavesdropProbGame_le (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (A : F.CSIFiShEavesdropper) (n : ℕ) :
    (Game.succProbability (F.csifishEavesdropProbGame setup k Q A n) : ℝ) ≤
      ((2 * Q n * k n + 1 : ℕ) : ℝ) * F.sampleErr n + 1 / 2 ^ k n +
        √(Game.succProbability (F.vecGame setup ((A.toDirect k Q).rewind k) n)) := by
  game_trans using [F.advantage_csifishEavesdropProbGame_directIdeal_le setup k Q A n,
    F.succProbability_csifishDirectIdealGame_le setup k (A.toDirect k Q) n]

/-- **Eavesdropping impersonation security of parallel CSI-FiSh under `Vectorization`**: if
`F.Vectorization setup` holds, `k` and `Q` are computable in unary polynomial time, and
`1 / 2 ^ k n` is negligible, then every uniform strict-PPT `CSIFiShEavesdropper` succeeds in
`csifishEavesdropProbGame` with negligible probability. -/
theorem Vectorization.csifishEavesdropProb_secure {F : GroupActionFamily} {setup : ℕ → PMF F.Desc}
    (hVec : F.Vectorization setup) {k Q : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hchallenge : Negligible fun n => 1 / 2 ^ k n)
    {A : F.CSIFiShEavesdropper} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.csifishEavesdropProbGame setup k Q A n) := by
  have hrewind := hVec _ (F.isPPT_csifishRewind hk (F.isPPT_csifishEavesdropToDirect hk hQ hA))
  have herr := F.negligible_sampleErr
  negligible using fun n => F.succProbability_csifishEavesdropProbGame_le setup k Q A n

/-! #### Family-generic PPT `< 1` non-vacuity witnesses for `csifishDirectProbGame` and
`csifishEavesdropProbGame` -/

/-- Dummy direct impersonator that commits to the empty list and answers with the empty list. -/
def emptyCSIFiShImpersonator : F.CSIFiShImpersonator where
  commit _ := pure ⟨[], []⟩
  respond _ := pure []

/-- `emptyCSIFiShImpersonator` is uniform strict PPT. -/
theorem isPPT_emptyCSIFiShImpersonator : F.emptyCSIFiShImpersonator.IsPPT := by
  refine ⟨?_, ?_⟩
  · have hc : ComputableInPolyTime
        (fun _ : F.CSIFiShCommitInput => encProd encBits encBits ([], []))
        F.encCSIFiShCommitInput encBits :=
      ComputableInPolyTime.const _
    refine hc.isPPTOn.congr fun input => ?_
    simp [emptyCSIFiShImpersonator, encCSIFiShCommitOutput_apply]
  · have hr : ComputableInPolyTime (fun _ : F.CSIFiShRespondInput => ([] : List Bool))
        F.encCSIFiShRespondInput encBits :=
      ComputableInPolyTime.const []
    refine hr.isPPTOn.congr fun input => ?_
    simp [emptyCSIFiShImpersonator]

/-- **Non-vacuity (`< 1`) on `csifishDirectProbGame`**: whenever `1 ≤ k n`, the dummy PPT
impersonator `emptyCSIFiShImpersonator` wins with probability `0` (strictly less than `1`). -/
theorem succProbability_csifishDirectProbGame_empty (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {n : ℕ} (hk : 1 ≤ k n) :
    Game.succProbability (F.csifishDirectProbGame setup k F.emptyCSIFiShImpersonator n) = 0 := by
  have hne : (0 == k n) = false := beq_false_of_ne (by omega)
  have hlaw : F.csifishDirectProbGame setup k F.emptyCSIFiShImpersonator n = PMF.pure false := by
    simp only [csifishDirectProbGame, emptyCSIFiShImpersonator, csifishVerifyList,
      List.length_nil, hne, Bool.false_and, pmf_norm, PMF.bind_const]
  simp [Game.succProbability, hlaw]

/-- Dummy eavesdropping adversary that commits to the empty list and answers with the empty list.
-/
def emptyCSIFiShEavesdropper : F.CSIFiShEavesdropper where
  commit _ := pure ⟨[], []⟩
  respond _ := pure []

/-- `emptyCSIFiShEavesdropper` is uniform strict PPT. -/
theorem isPPT_emptyCSIFiShEavesdropper : F.emptyCSIFiShEavesdropper.IsPPT := by
  refine ⟨?_, ?_⟩
  · have hc : ComputableInPolyTime
        (fun _ : F.CSIFiShEavesdropInput => encProd encBits encBits ([], []))
        F.encCSIFiShEavesdropInput encBits :=
      ComputableInPolyTime.const _
    refine hc.isPPTOn.congr fun input => ?_
    simp [emptyCSIFiShEavesdropper, encCSIFiShCommitOutput_apply]
  · have hr : ComputableInPolyTime (fun _ : F.CSIFiShRespondInput => ([] : List Bool))
        F.encCSIFiShRespondInput encBits :=
      ComputableInPolyTime.const []
    refine hr.isPPTOn.congr fun input => ?_
    simp [emptyCSIFiShEavesdropper]

/-- **Non-vacuity (`< 1`) on `csifishEavesdropProbGame`**: whenever `1 ≤ k n`, the dummy PPT
eavesdropper `emptyCSIFiShEavesdropper` wins with probability `0` (strictly less than `1`). -/
theorem succProbability_csifishEavesdropProbGame_empty (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    {n : ℕ} (hk : 1 ≤ k n) :
    Game.succProbability (F.csifishEavesdropProbGame setup k Q F.emptyCSIFiShEavesdropper n) =
      0 := by
  have hne : (0 == k n) = false := beq_false_of_ne (by omega)
  have hlaw : F.csifishEavesdropProbGame setup k Q F.emptyCSIFiShEavesdropper n =
      PMF.pure false := by
    simp only [csifishEavesdropProbGame, emptyCSIFiShEavesdropper, csifishVerifyList,
      List.length_nil, hne, Bool.false_and, pmf_norm, PMF.bind_const]
  simp [Game.succProbability, hlaw]

end GroupActionFamily

/-! ### Explicit PPT probability-`1` attacks on `zmodTranslationFamily` CSI-FiSh -/

/-- Negation in `zmodTranslationFamily.Group q` obtained by reading a bit string `st` as a natural
number modulo `q`. -/
private def zmodNegFromWord (q : zmodTranslationFamily.Desc) (st : List Bool) :
    zmodTranslationFamily.Group q :=
  -(ofBits st : ZMod (PNat.val q))

/-- Explicit PPT direct impersonator against parallel CSI-FiSh over `zmodTranslationFamily`:
commits to `k n` copies of `base`, saves the encoded public key in `state`, and answers each
challenge bit `b` with `if b then zmodNegFromWord params state else 0`. -/
noncomputable def zmodCSIFiShImpersonator (k : ℕ → ℕ) :
    zmodTranslationFamily.CSIFiShImpersonator where
  commit input :=
    pure ⟨List.replicate (k input.secParam) (zmodTranslationFamily.base input.params),
      zmodTranslationFamily.encElem input.params input.publicKey⟩
  respond input :=
    pure (input.challenge.map fun b =>
      if b then zmodNegFromWord input.params input.state else 0)

/-- `zmodNegWord` computes the encoding of `zmodNegFromWord q st` for every bit string `st`. -/
private theorem zmodNegWord_eq_negFromWord (q : zmodTranslationFamily.Desc) (st : List Bool) :
    zmodTranslationFamily.negWord (q, st) =
      zmodTranslationFamily.encGroup q (zmodNegFromWord q st) := by
  let q' : ℕ+ := q
  have : NeZero q'.val := ⟨q'.ne_zero⟩
  change ((q'.val - ofBits st % q'.val) % q'.val).bits = (-(ofBits st : ZMod q'.val)).val.bits
  congr 1
  rw [← ZMod.val_natCast q'.val, ZMod.natCast_sub_mod_eq_neg]

/-- On `zmodTranslationFamily`, the identity `0` (and base element `base q = 0`) encodes as `[]`. -/
private theorem zmodEncZero_eq_nil (q : zmodTranslationFamily.Desc) :
    zmodTranslationFamily.encGroup q 0 = [] ∧
      zmodTranslationFamily.encElem q (zmodTranslationFamily.base q) = [] := by
  let q' : ℕ+ := q
  have : NeZero q'.val := ⟨q'.ne_zero⟩
  constructor <;> (change (0 : ZMod q'.val).val.bits = []; simp)

open scoped GroupActionFamily in
/-- Commit phase of `zmodCSIFiShImpersonator k` is uniform strict PPT. -/
private theorem isPPT_zmodCSIFiShImpersonator_commit {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    IsPPTOn zmodTranslationFamily.encCSIFiShCommitInput encBits
      (fun input => zmodTranslationFamily.encCSIFiShCommitOutput input.params <$>
        (zmodCSIFiShImpersonator k).commit input) := by
  suffices hword : ComputableInPolyTime (fun input : zmodTranslationFamily.CSIFiShCommitInput =>
      encProd (encList encBits) encBits
        (List.replicate (k input.secParam) [],
          zmodTranslationFamily.encElem input.params input.publicKey))
      zmodTranslationFamily.encCSIFiShCommitInput encBits by
    refine hword.isPPTOn.congr fun input => ?_
    simp only [zmodCSIFiShImpersonator, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      GroupActionFamily.encCSIFiShCommitOutput_apply,
      GroupActionFamily.encCSIFiShCommitOutputFields, encProd_apply]
    rw [encList_eq_encList_bits_map (zmodTranslationFamily.encElem input.params),
      List.map_replicate, (zmodEncZero_eq_nil input.params).2]
  have hrep : ComputableInPolyTime (fun input : zmodTranslationFamily.CSIFiShCommitInput =>
      List.replicate (k input.secParam) ([] : List Bool))
      zmodTranslationFamily.encCSIFiShCommitInput (encList encBits) :=
    ComputableInPolyTime.replicate (hk.comp (by fun_prop)) (ComputableInPolyTime.const [])
  realize_ppt

open scoped GroupActionFamily in
/-- Response phase of `zmodCSIFiShImpersonator k` is uniform strict PPT. -/
private theorem isPPT_zmodCSIFiShImpersonator_respond (k : ℕ → ℕ) :
    IsPPTOn zmodTranslationFamily.encCSIFiShRespondInput encBits
      (fun input => encList (zmodTranslationFamily.encGroup input.params) <$>
        (zmodCSIFiShImpersonator k).respond input) := by
  suffices hword : ComputableInPolyTime (fun input : zmodTranslationFamily.CSIFiShRespondInput =>
      encList encBits (input.challenge.map fun b =>
        if b then zmodTranslationFamily.negWord (input.params, input.state) else []))
      zmodTranslationFamily.encCSIFiShRespondInput encBits by
    refine hword.isPPTOn.congr fun input => ?_
    simp only [zmodCSIFiShImpersonator, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rw [encList_eq_encList_bits_map (zmodTranslationFamily.encGroup input.params), List.map_map]
    congr 2
    refine List.map_congr_left fun b _ => ?_
    cases b
    · exact (zmodEncZero_eq_nil input.params).1.symm
    · exact zmodNegWord_eq_negFromWord input.params input.state
  realize_ppt

/-- `zmodCSIFiShImpersonator k` is uniform strict PPT whenever `k` is computable in unary
polynomial time. -/
theorem isPPT_zmodCSIFiShImpersonator {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    (zmodCSIFiShImpersonator k).IsPPT :=
  ⟨isPPT_zmodCSIFiShImpersonator_commit hk, isPPT_zmodCSIFiShImpersonator_respond k⟩

/-- On `zmodTranslationFamily`, `zmodCSIFiShImpersonator k` passes verification on every `m`-bit
challenge string. -/
private theorem zmodCSIFiShVerify_eq_true (q : zmodTranslationFamily.Desc)
    (s : zmodTranslationFamily.Group q) (m : ℕ) (c : BitString m) :
    zmodTranslationFamily.csifishVerifyList q
      (zmodTranslationFamily.act q s (zmodTranslationFamily.base q)) m
      (List.replicate m (zmodTranslationFamily.base q)) (List.ofFn c)
      ((List.ofFn c).map fun b =>
        if b then zmodNegFromWord q (zmodTranslationFamily.encElem q
          (zmodTranslationFamily.act q s (zmodTranslationFamily.base q))) else 0) =
      true := by
  have hneg : zmodNegFromWord q (zmodTranslationFamily.encElem q
      (zmodTranslationFamily.act q s (zmodTranslationFamily.base q))) = -s := by
    let q' : ℕ+ := q
    let s' : ZMod q'.val := s
    change -(ofBits (encNat (s' + 0).val) : ZMod q'.val) = -s'
    simp only [encNat_apply, add_zero, ofBits_bits, ZMod.natCast_zmod_val]
  rw [hneg]
  simp only [GroupActionFamily.csifishVerifyList, Bool.and_eq_true, beq_iff_eq,
    List.length_replicate, List.length_ofFn, List.length_map, and_self, true_and, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  intro i hi
  have hc : (List.ofFn c).getD i false = c ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  have ht : (List.replicate m (zmodTranslationFamily.base q)).getD i
      (zmodTranslationFamily.base q) = zmodTranslationFamily.base q := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  have hz : ((List.ofFn c).map fun b => if b then -s else (0 : zmodTranslationFamily.Group q)).getD
      i 0 = if c ⟨i, hi⟩ then -s else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_ofFn]
  rw [hc, ht, hz]
  cases c ⟨i, hi⟩ <;> simp [(zmodTranslationFamily.space q).zero_act,
    (zmodTranslationFamily.space q).neg_act_act]

/-- **PPT probability-`1` direct impersonation attack on `zmodTranslationFamily`**: for every
setup law `setup`, round schedule `k`, and parameter `n`, `zmodCSIFiShImpersonator k` wins
`csifishDirectProbGame` with exact probability `1`. -/
theorem succProbability_csifishDirectProbGame_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc)
    (k : ℕ → ℕ) (n : ℕ) :
    Game.succProbability
      (zmodTranslationFamily.csifishDirectProbGame setup k (zmodCSIFiShImpersonator k) n) = 1 := by
  have hlaw : zmodTranslationFamily.csifishDirectProbGame setup k (zmodCSIFiShImpersonator k) n =
      PMF.pure true := by
    simp only [GroupActionFamily.csifishDirectProbGame, zmodCSIFiShImpersonator,
      BitString.uniformList, pmf_norm, zmodCSIFiShVerify_eq_true, PMF.bind_const]
  simp [Game.succProbability, hlaw]

/-- **Refutation of direct impersonation security on `zmodTranslationFamily`**: the PPT
impersonator `zmodCSIFiShImpersonator k` succeeds with non-negligible probability `1`. -/
theorem not_csifishDirectProb_secure_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc)
    (k : ℕ → ℕ) :
    ¬ Negligible fun n =>
      Game.succProbability
        (zmodTranslationFamily.csifishDirectProbGame setup k (zmodCSIFiShImpersonator k) n) := by
  simp only [succProbability_csifishDirectProbGame_zmod]
  exact not_negligible_const one_ne_zero

/-- Explicit PPT eavesdropping adversary against parallel CSI-FiSh over `zmodTranslationFamily`:
extracts the secret directly from the public key via `zmodCSIFiShImpersonator k`. -/
noncomputable def zmodCSIFiShEavesdropper (k : ℕ → ℕ) :
    zmodTranslationFamily.CSIFiShEavesdropper where
  commit input :=
    (zmodCSIFiShImpersonator k).commit ⟨input.secParam, input.params, input.publicKey⟩
  respond := (zmodCSIFiShImpersonator k).respond

open scoped GroupActionFamily in
/-- `zmodCSIFiShEavesdropper k` is uniform strict PPT whenever `k` is computable in unary
polynomial time. -/
theorem isPPT_zmodCSIFiShEavesdropper {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    (zmodCSIFiShEavesdropper k).IsPPT := by
  have hImp := isPPT_zmodCSIFiShImpersonator hk
  refine ⟨?_, hImp.2⟩
  have hpre : ComputableInPolyTime (fun input : zmodTranslationFamily.CSIFiShEavesdropInput =>
      (⟨input.secParam, input.params, input.publicKey⟩ :
        zmodTranslationFamily.CSIFiShCommitInput))
      zmodTranslationFamily.encCSIFiShEavesdropInput
      zmodTranslationFamily.encCSIFiShCommitInput := by fun_prop
  exact hImp.1.preprocess hpre

/-- **PPT probability-`1` eavesdropping impersonation attack on `zmodTranslationFamily`**: for
every setup law `setup`, round schedule `k`, query count `Q`, and parameter `n`,
`zmodCSIFiShEavesdropper k` wins `csifishEavesdropProbGame` with exact probability `1`. -/
theorem succProbability_csifishEavesdropProbGame_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc)
    (k Q : ℕ → ℕ) (n : ℕ) :
    Game.succProbability
      (zmodTranslationFamily.csifishEavesdropProbGame setup k Q (zmodCSIFiShEavesdropper k) n) =
      1 := by
  have hlaw :
      zmodTranslationFamily.csifishEavesdropProbGame setup k Q (zmodCSIFiShEavesdropper k) n =
        PMF.pure true := by
    simp only [GroupActionFamily.csifishEavesdropProbGame, zmodCSIFiShEavesdropper,
      zmodCSIFiShImpersonator, BitString.uniformList, pmf_norm, zmodCSIFiShVerify_eq_true,
      PMF.bind_const]
  simp [Game.succProbability, hlaw]

/-- **Refutation of eavesdropping impersonation security on `zmodTranslationFamily`**: the PPT
eavesdropper `zmodCSIFiShEavesdropper k` succeeds with non-negligible probability `1`. -/
theorem not_csifishEavesdropProb_secure_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc)
    (k Q : ℕ → ℕ) :
    ¬ Negligible fun n =>
      Game.succProbability
        (zmodTranslationFamily.csifishEavesdropProbGame setup k Q
          (zmodCSIFiShEavesdropper k) n) := by
  simp only [succProbability_csifishEavesdropProbGame_zmod]
  exact not_negligible_const one_ne_zero

end Cslib.Crypto
