/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Encrypt
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith

/-!
# Concrete security, correctness, and reusability for fuzzy extractors

`FuzzyExtractor.ComputationallySecure`, `FuzzyExtractor.WeaklyReusable`, and
`FuzzyExtractor.StronglyReusable` quantify asymptotically over uniform PPT distinguishers and
oracle adversaries. This module supplies concrete resource-indexed counterparts using
`Game.IndistinguishableWithin` and `Game.SuccWithin`, together with:

* **Concrete-to-asymptotic and fixed-parameter bridges:** `Game.IndistinguishableWithin` bridges
  to `FuzzyExtractor.ComputationallySecureFor` and `FuzzyExtractor.StronglyReusable`.
* **Reproduction correctness as concrete one-sided `Game.SuccWithin` (`reproduceFailureGame`,
  `setupReproduceFailureGame`)** for general fuzzy extractors, `SecureSketch.sketchAndExtract`,
  `decodeThenExtract`, `commonMatrixFuzzyExtractor`, and `lweEncryptFuzzyExtractor`.
* **Concrete `SketchAndExtract`, uniform-additive, and conditional LWE FMR reduction steps:**
  concrete security of `SecureSketch.sketchAndExtract` from concrete extractor security on
  `(extractorRealLaw, extractorIdealLaw)`, exact zero distinguishing error for uniform-additive
  `decodeThenExtract`, conditional reduction step transferring concrete decisional LWE to
  `lweFuzzyExtractor`, and recovery back to `ComputationallySecure`.
* **Conditional weak and strong reusability steps:** concrete single-enrollment transfer from weak
  reusability, conditional concrete weak reusability steps for `commonMatrixFuzzyExtractor` (both
  FMR-relative and LWE-relative), conditional concrete strong reusability steps for
  `lweEncryptFuzzyExtractor` (both at a query schedule `Q` and via direct reduction-advantage
  bounds), and recovery back to `StronglyReusable`.
* **Concrete adversary-executing separations:** refutations of `Game.SuccWithin` /
  `Game.IndistinguishableWithin` for any resource class containing an explicit concrete attacker
  (non-strong-reusability of `commonMatrixFuzzyExtractor` via `commonMatrixStrongAttack`, key
  leakage in `decodeThenExtract` with `ext _ s := s`, and the none-decoder correctness barrier).

## Main definitions

* `reproduceFailureGame`, `setupReproduceFailureGame`: Boolean failure games (`true` iff key
  reproduction mismatches), matching `Game.SuccWithin`.
* `keyLeakageDistinguisher`: explicit key-comparison distinguisher against `decodeThenExtract` when
  the seed directly exposes the key.

## Main results

* `computationallySecureFor_of_indistinguishableWithin`,
  `stronglyReusable_of_indistinguishableWithin`: concrete-to-asymptotic and fixed-parameter
  extraction bridges.
* `succWithin_reproduceFailureGame_of_correctWithError`,
  `succWithin_reproduceFailureGame_sketchAndExtract`,
  `succWithin_reproduceFailureGame_decodeThenExtract`,
  `succWithin_setupReproduceFailureGame_of_setupCorrect`,
  `succWithin_setupReproduceFailureGame_commonMatrix`,
  `succWithin_setupReproduceFailureGame_lweEncrypt`: concrete `Game.SuccWithin` reproduction
  failure bounds.
* `indistinguishableWithin_sketchAndExtract`,
  `indistinguishableWithin_decodeThenExtract_add_uniform`: exact concrete `sketchAndExtract` and
  uniform-additive security transfers.
* `indistinguishableWithin_lweFuzzyExtractor_of_reduction_within`,
  `indistinguishableWithin_of_weakReuse_of_reduction_within`,
  `weakReuse_indistinguishableWithin_commonMatrix_of_fmr_of_reduction_within`,
  `weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors_of_reduction_within`,
  `strongReuse_indistinguishableWithin_lweEncrypt_of_lwe_of_reduction_within`,
  `strongReuse_indistinguishableWithin_lweEncrypt_of_reduction_le`: conditional Rule-2 concrete
  reduction steps and algebraic helper.
* `computationallySecure_lweFuzzyExtractor_of_lweWithErrorsWithin`,
  `stronglyReusable_lweEncrypt_of_lweWithin`: asymptotic recovery theorems routed through
  `DecodeThenExtract.Security` and `Reusable.Encrypt`.
* `not_strongReuseWithin_commonMatrix_of_attack`, `securityAdvantage_decodeThenExtract_id_eq`,
  `not_indistinguishableWithin_decodeThenExtract_id`,
  `succProbability_reproduceFailureGame_lwe_noneDecoder`,
  `not_succWithin_reproduceFailureGame_lwe_noneDecoder`: exact key leakage, non-strong-reusability,
  and none-decoder correctness separations.

## Scope

* **Conditional Rule-2 reduction steps (`#4088`, `#5285`):**
  `indistinguishableWithin_lweFuzzyExtractor_of_reduction_within`,
  `indistinguishableWithin_of_weakReuse_of_reduction_within`,
  `weakReuse_indistinguishableWithin_commonMatrix_of_fmr_of_reduction_within`,
  `weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors_of_reduction_within`, and
  `strongReuse_indistinguishableWithin_lweEncrypt_of_lwe_of_reduction_within` take caller-supplied
  reduction-admissibility witnesses (`hKey`, `hUniform`, `hEmbed`, `hSim`, `hReal`, `hIdeal`),
  and `strongReuse_indistinguishableWithin_lweEncrypt_of_reduction_le` takes direct concrete
  reduction-advantage bounds (`hRealBound`, `hIdealBound`). None certifies TM/Word-RAM step counts
  or `#5285` description sizes across abstract `{Within}` predicates, and none stands as a
  standalone `[FullerMengReyzin2020]` Theorem 4.11 or `[AponChoEldefrawyKatz2017]` Theorem 1 /
  Section 5 endpoint.
* **`#5285` description-size caveat:** under pointwise `Game.IndistinguishableWithin` and
  `Game.SuccWithin`, do not instantiate `{Within}` predicates with unbounded-description
  computational classes (`IsPPT`, `IsOraclePPT`, `IsPPTOn`, `Game.WithinUnboundedControlTime`,
  `Game.WithinOracleTime`, `Game.WithinTimeAndQueries`).
* **LWE modulus and Section 5 deviations (`#5293`):** asymptotic and concrete LWE results here
  use modulus `2 ^ w κ` (prime only when `w κ = 1`), use novel `DecisionLWEWithErrors` for joint
  error laws (`computationallySecure_lweFuzzyExtractor_of_lweWithErrorsWithin`), and inherit
  Section 5 `clampShift` and `2 ^ w κ` deviations (`stronglyReusable_lweEncrypt_of_lweWithin`).
* **Decoder-relative correctness (`#6040`):**
  `succWithin_reproduceFailureGame_decodeThenExtract`,
  `succWithin_setupReproduceFailureGame_commonMatrix`,
  `succWithin_setupReproduceFailureGame_lweEncrypt`, and
  `not_strongReuseWithin_commonMatrix_of_attack`
  take a caller-supplied `DecoderCorrectWithError` hypothesis; no concrete random-subset LWE
  decoder ([FullerMengReyzin2020], Construction 4.9 / Lemma 4.10) is formalized yet.

## References

* [B. Fuller, X. Meng, and L. Reyzin, *Computational Fuzzy Extractors*][FullerMengReyzin2020],
  Sections 2.1–2.2 (Definitions 2.1–2.4, Lemma 2.5) and Section 4 (Construction 4.1, Definition 4.5,
  Lemma 4.7, Construction 4.9, Lemma 4.10, Theorem 4.11).
* [D. Apon, C. Cho, K. Eldefrawy, and J. Katz, *Efficient, Reusable Fuzzy Extractors from
  LWE*][AponChoEldefrawyKatz2017], Sections 2.1–2.2 (Definitions 1–3), 3.3 (Theorem 1), and 5.
-/

public section

namespace Cslib.Crypto.FuzzyExtractor

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Single-enrollment concrete security and reproduction correctness -/

section SingleEnrollment

variable {M Key Helper : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]

/-- Extract fixed-parameter `FuzzyExtractor.ComputationallySecureFor` at security parameter `κ`
and resource budget `r` from concrete `Game.IndistinguishableWithin`. -/
theorem computationallySecureFor_of_indistinguishableWithin {Resource : Type*}
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    {sources : Set ((κ : ℕ) → PMF (M κ))}
    {Within : ℕ → Resource → ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (fe κ).realGame (source κ) (D κ))
      (fun D κ => (fe κ).idealGame (source κ) (D κ)) Within ε)
    (κ : ℕ) (r : Resource)
    {sourcesAt : Set (PMF (M κ))}
    (hsources : ∀ W ∈ sourcesAt, ∃ source ∈ sources, source κ = W)
    {AdmissibleAt : (Key κ → Helper κ → Experiment) → Prop}
    (hadm : ∀ D, AdmissibleAt D → ∃ Dfam, Within κ r Dfam ∧ Dfam κ = D) :
    ComputationallySecureFor (fe κ) sourcesAt AdmissibleAt (ε κ r) := by
  intro W hW D hD
  obtain ⟨source, hsource, hsrc⟩ := hsources W hW
  obtain ⟨Dfam, hw, hDfam⟩ := hadm D hD
  subst hsrc hDfam
  exact h source hsource κ r Dfam hw

end SingleEnrollment

section ReproductionGames

/-- Complemented reproduction game for concrete one-sided `Game.SuccWithin` bounds: since
`fe.reproduceGame w w'` outputs `true` on matching keys, mapping `Bool.not` yields `true` iff
reproduction fails. -/
@[expose] noncomputable def reproduceFailureGame {M Key Helper : Type} [DecidableEq Key]
    (fe : FuzzyExtractor M Key Helper) (w w' : M) : Game :=
  (fe.reproduceGame w w').map Bool.not

/-- The success probability of `reproduceFailureGame` equals the failure probability of
`reproduceGame`. -/
@[simp] theorem succProbability_reproduceFailureGame {M Key Helper : Type} [DecidableEq Key]
    (fe : FuzzyExtractor M Key Helper) (w w' : M) :
    Game.succProbability (reproduceFailureGame fe w w') =
      Game.failProbability (fe.reproduceGame w w') :=
  Game.succProbability_not (fe.reproduceGame w w')

/-- Any fuzzy extractor family with `CorrectWithError` at threshold `t κ` and error `δ κ`
satisfies `Game.SuccWithin` with error `δ κ` on `reproduceFailureGame` against every
reading-pair selector within distance `t κ`. -/
theorem succWithin_reproduceFailureGame_of_correctWithError
    {M Key Helper : ℕ → Type} [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    (dis : ∀ κ, M κ → M κ → ℕ) (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hcorr : ∀ κ, (fe κ).CorrectWithError (dis κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, M κ × M κ)
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → dis κ (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin (fun adv κ => reproduceFailureGame (fe κ) (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) := by
  intro κ r adv hw
  rw [succProbability_reproduceFailureGame]
  exact hcorr κ (select adv κ).1 (select adv κ).2 (hWithin κ r adv hw)

/-- Concrete `Game.SuccWithin` reproduction failure bound for `SecureSketch.sketchAndExtract`
from an error-`δ κ` sketch correctness bound (`SecureSketch.CorrectWithError.sketchAndExtract`). -/
theorem succWithin_reproduceFailureGame_sketchAndExtract
    {M Key Sketch Seed : ℕ → Type} [∀ κ, DecidableEq (M κ)] [∀ κ, DecidableEq (Key κ)]
    [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)]
    {Adversary Resource : Type*}
    (ss : (κ : ℕ) → SecureSketch (M κ) (Sketch κ))
    (ext : (κ : ℕ) → M κ → Seed κ → Key κ)
    (dis : ∀ κ, M κ → M κ → ℕ) (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hsketch : ∀ κ, (ss κ).CorrectWithError (dis κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, M κ × M κ)
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → dis κ (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => reproduceFailureGame ((ss κ).sketchAndExtract (ext κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_reproduceFailureGame_of_correctWithError dis t δ
    (fun κ => (hsketch κ).sketchAndExtract (ext κ)) select Within hWithin

/-- Concrete `Game.SuccWithin` reproduction failure bound for `decodeThenExtract` relative to a
caller-supplied decoder satisfying `DecoderCorrectWithError` (#6040). -/
theorem succWithin_reproduceFailureGame_decodeThenExtract
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {Seed Key : ℕ → Type} [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)]
    [∀ κ, Inhabited (Key κ)] [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (ext : (κ : ℕ) → (Fin (n κ) → ZMod (q κ)) → Seed κ → Key κ)
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv →
      hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => reproduceFailureGame
        (decodeThenExtract (m κ) (n κ) (q κ) (decode κ) (ext κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_reproduceFailureGame_of_correctWithError
    (fun _ w w' => hammingDist w w') t δ
    (fun κ => correctHammingWithError_decodeThenExtract_of_decoderCorrectWithError (hdec κ) (ext κ))
    select Within hWithin

end ReproductionGames

/-! ### Concrete `SketchAndExtract`, uniform-additive, and LWE FMR reduction steps -/

section Constructions

/-- Concrete advantage-transfer step for `SecureSketch.sketchAndExtract` (a step of
[FullerMengReyzin2020], Lemma 2.5): if the extractor's real and ideal helper/key distributions
`(extractorRealLaw, extractorIdealLaw)` are concretely `(Within, ε)`-indistinguishable for every
`source ∈ sources`, then `sketchAndExtract` satisfies `Game.IndistinguishableWithin` with the same
`(Within, ε)`. -/
theorem indistinguishableWithin_sketchAndExtract
    {M Key Sketch Seed : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]
    [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)] {Resource : Type*}
    (ss : (κ : ℕ) → SecureSketch (M κ) (Sketch κ))
    (ext : (κ : ℕ) → M κ → Seed κ → Key κ)
    (sources : Set ((κ : ℕ) → PMF (M κ)))
    (Within : ℕ → Resource →
      ((κ : ℕ) → Key κ → SketchHelper (Sketch κ) (Seed κ) → Experiment) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hExt : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (SecureSketch.extractorRealLaw (ext κ) ((ss κ).jointSketch (source κ))).bind
        fun (k, h) => ProbComp.eval (D κ k h))
      (fun D κ => (SecureSketch.extractorIdealLaw ((ss κ).jointSketch (source κ))).bind
        fun (k, h) => ProbComp.eval (D κ k h))
      Within ε) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => ((ss κ).sketchAndExtract (ext κ)).realGame (source κ) (D κ))
      (fun D κ => ((ss κ).sketchAndExtract (ext κ)).idealGame (source κ) (D κ))
      Within ε := by
  intro source hsource κ r D hw
  rw [← FuzzyExtractor.securityAdvantage,
    (ss κ).securityAdvantage_sketchAndExtract_eq (ext κ) (source κ) (D κ)]
  exact hExt source hsource κ r D hw

/-- When the reading `source κ` is uniform on `Fin (m κ) → ZMod (q κ)`, the additive-key
`decodeThenExtract` construction has zero concrete distinguishing error for every resource predicate
`Within`. -/
theorem indistinguishableWithin_decodeThenExtract_add_uniform
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (Within : ℕ → Resource → ((κ : ℕ) → (Fin (n κ) → ZMod (q κ)) →
      DecodeHelper (m κ) (n κ) (q κ) (Fin (n κ) → ZMod (q κ)) → Experiment) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
        fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).realGame
          (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      (fun D κ => (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
        fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).idealGame
          (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      Within (fun _ _ => 0) := by
  intro κ r D _
  change (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
      fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).securityAdvantage
    (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ) ≤ 0
  rw [securityAdvantage_decodeThenExtract_add_uniform_eq_zero]

/-- Conditional algebraic reduction step for `lweFuzzyExtractor` (`#4088`, `#5285`, `#5293`), and
not the cited `[FullerMengReyzin2020]` Theorem 4.11 endpoint: leaves TM/Word-RAM step-count and
`#5285` description-size preservation for `LWEFamily.keyReduction D` and
`LWEFamily.uniformReduction D` to caller-supplied hypotheses `hKey` and `hUniform` over abstract
predicates `LWEWithin` and `Within`. Uses novel `DecisionLWEWithErrors`-form concrete LWE at
modulus `2 ^ w κ` (`#5293`). -/
theorem indistinguishableWithin_lweFuzzyExtractor_of_reduction_within
    {m k l w : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → LWEFamily.Distinguisher m k l w → Prop}
    (mapKey mapUniform : ℕ → Resource → LWERes)
    (hKey : ∀ κ r D, Within κ r D →
      LWEWithin κ (mapKey κ r) (LWEFamily.keyReduction D))
    (hUniform : ∀ κ r D, Within κ r D →
      LWEWithin κ (mapUniform κ r) (LWEFamily.uniformReduction D)) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
        (source κ) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
        (source κ) (D κ))
      Within (fun κ r => εLWE κ (mapKey κ r) + εLWE κ (mapUniform κ r)) := by
  intro κ r D hw
  have h1 := hLWE κ (mapKey κ r) (LWEFamily.keyReduction D) (hKey κ r D hw)
  have h2 := hLWE κ (mapUniform κ r) (LWEFamily.uniformReduction D) (hUniform κ r D hw)
  have hle : (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).securityAdvantage
      (source κ) (D κ) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ))) (source κ)
        (LWEFamily.keyReduction D κ) +
      LWE.advantage (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ))) (source κ)
        (LWEFamily.uniformReduction D κ) :=
    securityAdvantage_lweFuzzyExtractor_le (decode κ) (source κ) (D κ)
  exact hle.trans (add_le_add h1 h2)

/-- Concrete-to-asymptotic recovery for `lweFuzzyExtractor` via
`computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors`: recovers asymptotic
`ComputationallySecure` over `sources` against `LWEFamily.Distinguisher.IsPPT` from concrete
decisional LWE indistinguishability along `PolyLWERes` schedules. Inherits `#5293` caveats (novel
`DecisionLWEWithErrors` at power-of-two modulus `2 ^ w κ`, prime only when `w κ = 1`, and
unformalized Construction 4.9 / Lemma 4.10 decoder `#6040`). -/
theorem computationallySecure_lweFuzzyExtractor_of_lweWithErrorsWithin
    {m k l w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))))
    {LWERes : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (PolyLWERes : (ℕ → LWERes) → Prop)
    (hLWE : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    (hsched : ∀ DLWE, LWE.Distinguisher.IsPPT DLWE →
      ∃ r : ℕ → LWERes, PolyLWERes r ∧ ∀ κ, LWEWithin κ (r κ) DLWE)
    (hneg : ∀ r : ℕ → LWERes, PolyLWERes r → Negligible (fun κ => εLWE κ (r κ))) :
    ComputationallySecure
      (fun κ => lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
      sources LWEFamily.Distinguisher.IsPPT :=
  computationallySecure_lweFuzzyExtractor_of_decisionLWEWithErrors hm hk hl hw decode
    fun source hsource => (hLWE source hsource).indistinguishable PolyLWERes
      (fun D hD =>
        let ⟨r, hr, hw⟩ := hsched D hD
        ⟨r, hr, Filter.Eventually.of_forall hw⟩)
      hneg

end Constructions

/-! ### Concrete weak and strong reusability -/

section ConcreteReusability

/-- Concrete-to-asymptotic bridge for strong reusability against word adversaries. -/
theorem stronglyReusable_of_indistinguishableWithin {PP Key Helper : ℕ → Type}
    [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)] {m w : ℕ → ℕ} {Resource : Type*}
    {setup : (κ : ℕ) → ProbComp (PP κ)}
    {fe : (κ : ℕ) → PP κ → FuzzyExtractor (Fin (m κ) → ZMod (2 ^ w κ)) (Key κ) (Helper κ)}
    {t : ℕ → ℕ} {sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    {encView : (κ : ℕ) → PP κ × Helper κ ↪ List Bool}
    {encHelper : (κ : ℕ) → Helper κ ↪ List Bool}
    {encKey : (κ : ℕ) → Key κ ↪ List Bool}
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {Admissible : WordReuseAdversary → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encProd (encHelper κ) (encKey κ)) (encKey κ)
          κ))
      (fun A κ => strongReuseIdealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encProd (encHelper κ) (encKey κ)) (encKey κ)
          κ))
      Within ε)
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    StronglyReusable setup fe t sources encView encHelper encKey Admissible :=
  fun source hsource => (h source hsource).indistinguishable PolyResource
    (fun A hA =>
      let ⟨r, hr, hw⟩ := hsched A hA
      ⟨r, hr, Filter.Eventually.of_forall hw⟩)
    hneg

/-- Conditional algebraic reduction step (`#4088`, `#5285`) relating concrete weak reusability of
a parameter-independent scheme `fun _ => fe₀ κ` to concrete single-enrollment
`Game.IndistinguishableWithin`: leaves admissibility preservation of the embedding
`WeakReuseAdversary.ofDistinguisher` to `hEmbed` over `mapRes : ℕ → SingleRes → ReuseRes`. -/
theorem indistinguishableWithin_of_weakReuse_of_reduction_within
    {PP Key Helper : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]
    {m q : ℕ → ℕ} {ReuseRes SingleRes : Type*}
    (setup : (κ : ℕ) → ProbComp (PP κ))
    (fe₀ : (κ : ℕ) → FuzzyExtractor (Fin (m κ) → ZMod (q κ)) (Key κ) (Helper κ))
    (t : ℕ → ℕ) (sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ))))
    (ReuseWithin : ℕ → ReuseRes →
      ((κ : ℕ) → WeakReuseAdversary (PP κ) (m κ) (q κ) (Key κ) (Helper κ) (Helper κ)) → Prop)
    (ε : ℕ → ReuseRes → ℝ≥0)
    (hReuse : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun adv κ => weakReuseRealGame (setup κ) (fun _ => fe₀ κ) (source κ) (t κ) (adv κ))
      (fun adv κ => weakReuseIdealGame (setup κ) (fun _ => fe₀ κ) (source κ) (t κ) (adv κ))
      ReuseWithin ε)
    {SingleWithin : ℕ → SingleRes → ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    (mapRes : ℕ → SingleRes → ReuseRes)
    (hEmbed : ∀ κ r D, SingleWithin κ r D →
      ReuseWithin κ (mapRes κ r) fun κ => WeakReuseAdversary.ofDistinguisher (D κ)) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (fe₀ κ).realGame (source κ) (D κ))
      (fun D κ => (fe₀ κ).idealGame (source κ) (D κ))
      SingleWithin (fun κ r => ε κ (mapRes κ r)) := by
  intro source hsource κ r D hw
  rw [← FuzzyExtractor.securityAdvantage,
    ← weakReuseAdvantage_ofDistinguisher_eq_securityAdvantage (setup κ) (fe₀ κ) (source κ) (t κ)
      (D κ)]
  exact hReuse source hsource κ (mapRes κ r) (fun κ => WeakReuseAdversary.ofDistinguisher (D κ))
    (hEmbed κ r D hw)

/-- Complemented setup-averaged reproduction game matching `Game.SuccWithin`. -/
@[expose] noncomputable def setupReproduceFailureGame {PP : Type} {m q : ℕ} {Key Helper : Type}
    [DecidableEq Key] (setup : ProbComp PP)
    (fe : PP → FuzzyExtractor (Fin m → ZMod q) Key Helper) (w w' : Fin m → ZMod q) : Game :=
  (setupReproduceGame setup fe w w').map Bool.not

/-- The success probability of `setupReproduceFailureGame` equals the failure probability of
`setupReproduceGame`. -/
@[simp] theorem succProbability_setupReproduceFailureGame {PP : Type} {m q : ℕ}
    {Key Helper : Type} [DecidableEq Key] (setup : ProbComp PP)
    (fe : PP → FuzzyExtractor (Fin m → ZMod q) Key Helper) (w w' : Fin m → ZMod q) :
    Game.succProbability (setupReproduceFailureGame setup fe w w') =
      Game.failProbability (setupReproduceGame setup fe w w') :=
  Game.succProbability_not (setupReproduceGame setup fe w w')

/-- Any family satisfying `SetupCorrectHammingWithError` at threshold `t κ` and error `δ κ`
satisfies `Game.SuccWithin` on `setupReproduceFailureGame` for all reading pairs within Hamming
distance `t κ`. -/
theorem succWithin_setupReproduceFailureGame_of_setupCorrect
    {PP : ℕ → Type} {m q : ℕ → ℕ} {Key Helper : ℕ → Type} [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    {setup : (κ : ℕ) → ProbComp (PP κ)}
    {fe : (κ : ℕ) → PP κ → FuzzyExtractor (Fin (m κ) → ZMod (q κ)) (Key κ) (Helper κ)}
    (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hcorr : ∀ κ, SetupCorrectHammingWithError (setup κ) (fe κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame (setup κ) (fe κ) (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) := by
  intro κ r adv hw
  rw [succProbability_setupReproduceFailureGame]
  exact hcorr κ (select adv κ).1 (select adv κ).2 (hWithin κ r adv hw)

/-- Concrete `Game.SuccWithin` setup correctness of `commonMatrixFuzzyExtractor` relative to a
caller-supplied decoder satisfying `DecoderCorrectWithError` (#6040). -/
theorem succWithin_setupReproduceFailureGame_commonMatrix
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_setupReproduceFailureGame_of_setupCorrect t δ
    (fun κ => setupCorrect_commonMatrixFuzzyExtractor_of_decoderCorrectWithError (hdec κ))
    select Within hWithin

/-- Concrete `Game.SuccWithin` setup correctness of `lweEncryptFuzzyExtractor` relative to a
caller-supplied decoder satisfying `DecoderCorrectWithError` (#6040), when every encryption error
vector coordinate satisfies `8 * (e i).valMinAbs.natAbs + 4 ≤ q κ`. -/
theorem succWithin_setupReproduceFailureGame_lweEncrypt
    {m n l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (q κ)))
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (herr : ∀ κ, ∀ e ∈ (ProbComp.eval (E κ)).support, ∀ i : Fin (l κ),
      8 * (e i).valMinAbs.natAbs + 4 ≤ q κ)
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (q κ) (E κ) (decode κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_setupReproduceFailureGame_of_setupCorrect t δ
    (fun κ => setupCorrect_lweEncryptFuzzyExtractor_of_decoderCorrectWithError (hdec κ) (herr κ))
    select Within hWithin

/-! ### Conditional common-matrix weak reusability and Section 5 strong reusability steps -/

/-- Conditional algebraic reduction step for `commonMatrixFuzzyExtractor` weak reusability from
concrete FMR security (`#4088`, `#5285`), and not the cited `[AponChoEldefrawyKatz2017]` Theorem 1
endpoint: transfers concrete security of `lweFuzzyExtractor` via `LWEFamily.commonMatrixSimulator`
with exact error preservation (`weakReuseAdvantage_commonMatrixFuzzyExtractor_eq`), leaving
step-count and `#5285` description-size admissibility transfer `hSim` to the caller. -/
theorem weakReuse_indistinguishableWithin_commonMatrix_of_fmr_of_reduction_within
    {m k l w : ℕ → ℕ} {t : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    {sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    {FMRRes Resource : Type*}
    {FMRWithin : ℕ → FMRRes → LWEFamily.Distinguisher m k l w → Prop}
    {εFMR : ℕ → FMRRes → ℝ≥0}
    (hFMR : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
        (source κ) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
        (source κ) (D κ))
      FMRWithin εFMR)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (mapSim : ℕ → Resource → FMRRes)
    (hSim : ∀ κ r A, Within κ r A →
      FMRWithin κ (mapSim κ r) (LWEFamily.commonMatrixSimulator t A)) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      Within (fun κ r => εFMR κ (mapSim κ r)) := by
  intro source hsource κ r A hw
  rw [← weakReuseAdvantage,
    weakReuseAdvantage_commonMatrixFuzzyExtractor_eq (decode κ) (source κ) (t κ) _]
  exact hFMR source hsource κ (mapSim κ r) (LWEFamily.commonMatrixSimulator t A) (hSim κ r A hw)

/-- Conditional algebraic reduction step for `commonMatrixFuzzyExtractor` weak reusability from
concrete decisional LWE (`#4088`, `#5285`, `#5293`), and not the cited `[AponChoEldefrawyKatz2017]`
Theorem 1 endpoint: combines `weakReuseAdvantage_commonMatrixFuzzyExtractor_le` with concrete
decisional LWE indistinguishability at modulus `2 ^ w κ`, leaving step-count and `#5285`
description-size certificates `hKey` / `hUniform` on the composed reductions to the caller. -/
theorem weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors_of_reduction_within
    {m k l w : ℕ → ℕ} {t : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (mapKey mapUniform : ℕ → Resource → LWERes)
    (hKey : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapKey κ r)
        (LWEFamily.keyReduction (LWEFamily.commonMatrixSimulator (k := k) t A)))
    (hUniform : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapUniform κ r)
        (LWEFamily.uniformReduction (LWEFamily.commonMatrixSimulator (k := k) t A))) :
    Game.IndistinguishableWithin
      (fun A κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      Within (fun κ r => εLWE κ (mapKey κ r) + εLWE κ (mapUniform κ r)) := by
  intro κ r A hw
  have h1 := hLWE κ (mapKey κ r) _ (hKey κ r A hw)
  have h2 := hLWE κ (mapUniform κ r) _ (hUniform κ r A hw)
  have hle := weakReuseAdvantage_commonMatrixFuzzyExtractor_le (decode κ) (source κ) (t κ)
    (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
      (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ)
  exact hle.trans (add_le_add h1 h2)

/-- Algebraic helper for `lweEncryptFuzzyExtractor` (`#4088`, `#5285`, `#5293`), and not the
cited `[AponChoEldefrawyKatz2017]` Section 5 result: bounds strong-reusability advantage at
`(κ, r)` directly from caller-supplied LWE reduction-advantage bounds `hRealBound` and
`hIdealBound` on `encryptRealReduction` and `encryptIdealReduction` over `m κ + (queries κ r + 1)
* l κ` samples at modulus `2 ^ w κ`. -/
theorem strongReuse_indistinguishableWithin_lweEncrypt_of_reduction_le
    {m n l w : ℕ → ℕ} {t : ℕ → ℕ}
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {Resource : Type*}
    (Within : ℕ → Resource → WordReuseAdversary → Prop)
    (queries : ℕ → Resource → ℕ)
    (hQueryBound : ∀ κ r A, Within κ r A →
      ∀ M pStar, ((LWEFamily.typedAdversary m n l w A κ).query M pStar).IsQueryBounded
        (queries κ r))
    (εReal εIdeal : ℕ → Resource → ℝ≥0)
    (hRealBound : ∀ κ r A, Within κ r A →
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (queries κ r + 1) * l κ) => χ κ)
        (encryptRealReduction (t κ) (queries κ r) (LWEFamily.typedAdversary m n l w A κ)) ≤
        εReal κ r)
    (hIdealBound : ∀ κ r A, Within κ r A →
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (queries κ r + 1) * l κ) => χ κ)
        (encryptIdealReduction (t κ) (queries κ r) (LWEFamily.typedAdversary m n l w A κ)) ≤
        εIdeal κ r) :
    Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ) (LWEFamily.typedAdversary m n l w A κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ) (LWEFamily.typedAdversary m n l w A κ))
      Within (fun κ r => εReal κ r + εIdeal κ r) := by
  intro κ r A hw
  have hle := strongReuseAdvantage_lweEncryptFuzzyExtractor_le (E κ) (decode κ)
    (PMF.pi fun _ => χ κ) (t κ) (queries κ r) (LWEFamily.typedAdversary m n l w A κ)
    (hQueryBound κ r A hw)
  rw [hE, encryptLWEErrorLaw_pi] at hle
  exact hle.trans (add_le_add (hRealBound κ r A hw) (hIdealBound κ r A hw))

/-- Conditional algebraic reduction step for `lweEncryptFuzzyExtractor` at a query schedule `Q`
(`#4088`, `#5285`, `#5293`), and not the cited `[AponChoEldefrawyKatz2017]` Section 5 endpoint:
leaves step-count and `#5285` description-size admissibility transfer for
`LWEFamily.encryptRealReduction` and `LWEFamily.encryptIdealReduction` to caller-supplied
hypotheses `hReal` and `hIdeal`. Uses modulus `2 ^ w κ` and `clampShift`. Derived from
`strongReuse_indistinguishableWithin_lweEncrypt_of_reduction_le`. -/
theorem strongReuse_indistinguishableWithin_lweEncrypt_of_lwe_of_reduction_within
    {m n l w : ℕ → ℕ} {t Q : ℕ → ℕ}
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher n (fun κ => m κ + (Q κ + 1) * l κ) w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (Q κ + 1) * l κ) => χ κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (hQueryBound : ∀ κ r A, Within κ r A →
      ∀ M pStar, ((LWEFamily.typedAdversary m n l w A κ).query M pStar).IsQueryBounded (Q κ))
    (mapReal mapIdeal : ℕ → Resource → LWERes)
    (hReal : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapReal κ r)
        (LWEFamily.encryptRealReduction (m := m) (n := n) (l := l) (w := w) t Q A))
    (hIdeal : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapIdeal κ r)
        (LWEFamily.encryptIdealReduction (m := m) (n := n) (l := l) (w := w) t Q A)) :
    Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ) (LWEFamily.typedAdversary m n l w A κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ) (LWEFamily.typedAdversary m n l w A κ))
      Within (fun κ r => εLWE κ (mapReal κ r) + εLWE κ (mapIdeal κ r)) :=
  strongReuse_indistinguishableWithin_lweEncrypt_of_reduction_le χ E hE decode Within
    (fun κ _ => Q κ) hQueryBound (fun κ r => εLWE κ (mapReal κ r))
    (fun κ r => εLWE κ (mapIdeal κ r))
    (fun κ r A hw => by
      simpa only [LWE.advantage, LWEFamily.encryptRealReduction] using
        hLWE κ (mapReal κ r)
          (LWEFamily.encryptRealReduction (m := m) (n := n) (l := l) (w := w) t Q A)
          (hReal κ r A hw))
    (fun κ r A hw => by
      simpa only [LWE.advantage, LWEFamily.encryptIdealReduction] using
        hLWE κ (mapIdeal κ r)
          (LWEFamily.encryptIdealReduction (m := m) (n := n) (l := l) (w := w) t Q A)
          (hIdeal κ r A hw))

/-- Concrete-to-asymptotic recovery for `lweEncryptFuzzyExtractor` via
`stronglyReusable_lweEncryptFuzzyExtractor`: recovers asymptotic `StronglyReusable` from concrete
decisional LWE indistinguishability along a negligible polynomial schedule `PolyLWERes`. Inherits
Section 5 `#5293` caveats (modulus `2 ^ w κ`, `clampShift`, and unformalized Construction 4.9 /
Lemma 4.10 decoder `#6040`). -/
theorem stronglyReusable_lweEncrypt_of_lweWithin
    {m n l w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {t : ℕ → ℕ} (ht : ComputableInPolyTime t encUnary encUnary) (Q : ℕ → ℕ)
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {LWERes : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher n (fun κ => m κ + (Q κ + 1) * l κ) w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (PolyLWERes : (ℕ → LWERes) → Prop)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (Q κ + 1) * l κ) => χ κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    (hsched : ∀ DLWE, LWE.Distinguisher.IsPPT DLWE →
      ∃ r : ℕ → LWERes, PolyLWERes r ∧ ∀ κ, LWEWithin κ (r κ) DLWE)
    (hneg : ∀ r : ℕ → LWERes, PolyLWERes r → Negligible (fun κ => εLWE κ (r κ))) :
    StronglyReusable
      (fun κ => ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (fun κ => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
      t {fun κ => PMF.pi fun _ => χ κ}
      (fun κ => encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
        (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
      (fun κ => encEncryptHelper (m κ) (n κ) (l κ) (w κ))
      (fun κ => encBitString (l κ))
      (fun A => A.IsPPT ∧ ∀ κ M pStar,
        ((LWEFamily.typedAdversary m n l w A κ).query M pStar).IsQueryBounded (Q κ)) :=
  stronglyReusable_lweEncryptFuzzyExtractor hm hn hl hw ht Q χ E hE decode
    (hLWE.indistinguishable PolyLWERes
      (fun D hD =>
        let ⟨r, hr, hw⟩ := hsched D hD
        ⟨r, hr, Filter.Eventually.of_forall hw⟩)
      hneg)

end ConcreteReusability

/-! ### Concrete adversary-executing separations and impossibility bounds -/

section Separations

/-- Non-strong-reusability separation for `commonMatrixFuzzyExtractor` relative to a caller-supplied
decoder (`#6040`): for any resource class `Within` admitting the 1-query attacker
`commonMatrixStrongAttack (decode κ)` at `(κ, r)` with decoder error
`hdec : DecoderCorrectWithError (decode κ) 0 δ`, concrete strong reusability cannot hold with
advantage bound strictly below `1 - δ - 1 / (q κ) ^ k κ`. -/
theorem not_strongReuseWithin_commonMatrix_of_attack
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (W : (κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ))) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      ((κ : ℕ) → StrongReuseAdversary (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)))
        (m κ) (q κ) (Fin (k κ) → ZMod (q κ)) (Fin (m κ) → ZMod (q κ))
        (Fin (k κ) → ZMod (q κ))) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource) {δ : ℝ≥0}
    (hdec : DecoderCorrectWithError (decode κ) 0 δ)
    (hw : Within κ r fun κ' => commonMatrixStrongAttack (decode κ'))
    (hlt : (ε κ r : ℝ) < 1 - (δ : ℝ) - 1 / (q κ : ℝ) ^ k κ) :
    ¬ Game.IndistinguishableWithin
      (fun adv κ' => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ')) (Fin (k κ' + l κ')) (ZMod (q κ'))))
        (commonMatrixFuzzyExtractor (m κ') (k κ') (l κ') (q κ') (decode κ'))
        (W κ') (t κ') (adv κ'))
      (fun adv κ' => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ')) (Fin (k κ' + l κ')) (ZMod (q κ'))))
        (commonMatrixFuzzyExtractor (m κ') (k κ') (l κ') (q κ') (decode κ'))
        (W κ') (t κ') (adv κ'))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (fun κ' => commonMatrixStrongAttack (decode κ')) hw
    (NNReal.coe_lt_coe.mp (hlt.trans_le (strongReuseAdvantage_commonMatrixStrongAttack_ge hdec
      (W κ) (t κ))))

/-- Explicit key-comparison distinguisher against a `decodeThenExtract` construction whose seed
is directly a `Key` element (`Seed = Key`): ignores the matrix and ciphertext and tests `r = s`. -/
@[expose] def keyLeakageDistinguisher {m n q : ℕ} {Key : Type} [DecidableEq Key]
    (r : Key) (h : DecodeHelper m n q Key) : Experiment :=
  return decide (r = h.seed)

/-- For `ext _ s := s` on `Seed = Key`, `keyLeakageDistinguisher` achieves distinguishing advantage
exactly `1 - 1 / |Key|` on every source `W`, because it accepts with probability `1` in `realGame`
and `1 / |Key|` in `idealGame`. -/
theorem securityAdvantage_decodeThenExtract_id_eq
    (m n q : ℕ) [NeZero q] (Key : Type) [Fintype Key] [Inhabited Key] [DecidableEq Key]
    (decode : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin n → ZMod q)))
    (W : PMF (Fin m → ZMod q)) :
    ((decodeThenExtract m n q decode (fun _ (s : Key) => s)).securityAdvantage W
        (keyLeakageDistinguisher (m := m) (n := n) (q := q)) : ℝ) =
      1 - 1 / (Fintype.card Key : ℝ) := by
  have hreal : (decodeThenExtract m n q decode (fun _ (s : Key) => s)).realGame W
      keyLeakageDistinguisher true = 1 := by
    simp [pmf_norm, FuzzyExtractor.realGame, Game.withSetup, FuzzyExtractor.realExperiment,
      decodeThenExtract, keyLeakageDistinguisher, ProbComp.eval_uniform, decide_true,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  have hideal : (decodeThenExtract m n q decode (fun _ (s : Key) => s)).idealGame W
      keyLeakageDistinguisher true = ((Fintype.card Key : ℝ≥0∞))⁻¹ := by
    simp only [pmf_norm, FuzzyExtractor.idealGame, Game.withSetup, FuzzyExtractor.idealExperiment,
      decodeThenExtract, keyLeakageDistinguisher, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
        Probability.PMF.bind_apply_of_forall _ fun _ =>
          Probability.PMF.bind_apply_of_forall _ fun _ => ?_
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]
  rw [FuzzyExtractor.securityAdvantage,
    Game.succProbability_eq_one_iff.mp
      (Game.succProbability_eq_iff_apply_true_eq.mpr (hreal.trans ENNReal.coe_one.symm)),
    Game.advantage_pure_true_left, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one _), Game.coe_succProbability, hideal]
  simp [ENNReal.toReal_inv, one_div]

/-- If `ext _ s := s` exposes the key in the public seed of `decodeThenExtract`, then no
concrete resource predicate admitting `keyLeakageDistinguisher` can certify
`Game.IndistinguishableWithin` with error `< 1 - 1 / |Key κ|`. -/
theorem not_indistinguishableWithin_decodeThenExtract_id
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Key : ℕ → Type}
    [∀ κ, Fintype (Key κ)] [∀ κ, Inhabited (Key κ)] [∀ κ, DecidableEq (Key κ)]
    {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource →
      ((κ : ℕ) → Key κ → DecodeHelper (m κ) (n κ) (q κ) (Key κ) → Experiment) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource)
    (hw : Within κ r fun _ => keyLeakageDistinguisher)
    (hlt : (ε κ r : ℝ) < 1 - 1 / (Fintype.card (Key κ) : ℝ)) :
    ¬ Game.IndistinguishableWithin
      (fun D κ' => (decodeThenExtract (m κ') (n κ') (q κ') (decode κ')
        (fun _ (s : Key κ') => s)).realGame (source κ') (D κ'))
      (fun D κ' => (decodeThenExtract (m κ') (n κ') (q κ') (decode κ')
        (fun _ (s : Key κ') => s)).idealGame (source κ') (D κ'))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (fun _ => keyLeakageDistinguisher) hw
    (NNReal.coe_lt_coe.mp (by
      simpa only [securityAdvantage_decodeThenExtract_id_eq] using hlt))

private theorem reproduceGame_lwe_noneDecoder_apply_true
    (m k l q : ℕ) [NeZero q] (w w' : Fin m → ZMod q) :
    (lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w' true =
      ((q : ℝ≥0∞) ^ k)⁻¹ := by
  simp only [pmf_norm, FuzzyExtractor.reproduceGame, FuzzyExtractor.reproduceCheck,
    lweFuzzyExtractor, decodeThenExtract, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
  refine Probability.PMF.bind_apply_of_forall _ fun _ => ?_
  change (((PMF.uniformOfFintype (Fin (k + l) → ZMod q)).bind
      ((fun s₁ => PMF.pure (decide ((default : Fin k → ZMod q) = s₁))) ∘
        fun s (i : Fin k) => s (Fin.castAddEmb l i))) true) = _
  rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castAddEmb l),
    Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
  simp [ZMod.card]

/-- For a failing decoder `fun _ _ => pure none`, `lweFuzzyExtractor` reproduces `default` on
every input, so `reproduceFailureGame` succeeds (reproduction fails) with exact probability
`1 - 1 / q ^ k` even when `w' = w`. -/
theorem succProbability_reproduceFailureGame_lwe_noneDecoder
    (m k l q : ℕ) [NeZero q] (w w' : Fin m → ZMod q) :
    (Game.succProbability
        (reproduceFailureGame (lweFuzzyExtractor m k l q fun _ _ => pure none) w w') : ℝ) =
      1 - 1 / (q : ℝ) ^ k := by
  rw [succProbability_reproduceFailureGame, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one _), Game.coe_succProbability,
    reproduceGame_lwe_noneDecoder_apply_true]
  simp [ENNReal.toReal_inv]

/-- No concrete `Game.SuccWithin` bound strictly below `1 - 1 / (q κ) ^ k κ` can hold for
`lweFuzzyExtractor` with the failing decoder `fun _ _ => pure none` whenever the resource
predicate admits at least one reading pair `(w, w')` (even at distance `0`). -/
theorem not_succWithin_reproduceFailureGame_lwe_noneDecoder
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (bound : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource) (adv : Adversary)
    (hw : Within κ r adv)
    (hlt : (bound κ r : ℝ) < 1 - 1 / (q κ : ℝ) ^ k κ) :
    ¬ Game.SuccWithin
      (fun a κ' => reproduceFailureGame
        (lweFuzzyExtractor (m κ') (k κ') (l κ') (q κ') fun _ _ => pure none)
        (select a κ').1 (select a κ').2)
      Within bound := by
  intro hSucc
  have hle : (Game.succProbability (reproduceFailureGame
      (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) fun _ _ => pure none)
      (select adv κ).1 (select adv κ).2) : ℝ) ≤ bound κ r :=
    NNReal.coe_le_coe.mpr (hSucc κ r adv hw)
  rw [succProbability_reproduceFailureGame_lwe_noneDecoder] at hle
  linarith

end Separations

end Cslib.Crypto.FuzzyExtractor
