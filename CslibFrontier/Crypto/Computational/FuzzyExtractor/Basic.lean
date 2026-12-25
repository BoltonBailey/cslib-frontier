/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Probability.MinEntropy.Average
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.MinEntropy.LeftoverHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.SuppCases

/-!
# Computational fuzzy extractors and secure sketches

A fuzzy extractor `(Gen, Rep)` over a metric space `(M, dis)` derives a reproducible key `r : Key`
and public helper value `p : Helper` from a noisy source reading `w : M`, and reproduces `r` from
any reading `w'` within distance `t` of `w` using `p` ([DodisOstrovskyReyzinSmith2008],
Section 3.2, Definition 5, and Section 8 for `δ`-error correctness; [FullerMengReyzin2020],
Section 2.1, Definitions 2.1 and 2.2).

In the computational setting of Fuller, Meng, and Reyzin ([FullerMengReyzin2020], Definition 2.2),
security is parameterized by a family of source distributions `sources : Set (PMF M)` and requires
that for every `W ∈ sources`, the joint distribution `(R, P)` produced by `Gen(W)` is
computationally indistinguishable from `(U, P)`, where `U` is uniform over `Key` and independent of
`P`.

This module also formalizes statistical fuzzy-extractor security ([FullerMengReyzin2020],
Definition 2.1, item 4), secure sketches with both correctness and average conditional min-entropy
security (Definition 2.3, items 1-4), average-case extractors (Definition 2.4), and the
sketch-and-extract construction (Lemma 2.5), proving that sketch-and-extract preserves both
zero-error and `δ`-error reproduction correctness and composes sketch residual-entropy security
with an average-case extractor into statistical and concrete computational fuzzy-extractor
security. Algorithm efficiency is not bundled in `FuzzyExtractor` or `SecureSketch`, and finite
nonempty types `Key` and `Seed` generalize `{0,1}^ℓ` and `{0,1}^d`.

## Main definitions

* `Cslib.Crypto.FuzzyExtractor`: syntax of a fuzzy extractor `(gen, rep)` as `ProbComp` programs.
* `Cslib.Crypto.FuzzyExtractor.reproduceCheck`, `Cslib.Crypto.FuzzyExtractor.reproduceGame`:
  the reproduction correctness experiment on `(w, w')`.
* `Cslib.Crypto.FuzzyExtractor.Correct`, `Cslib.Crypto.FuzzyExtractor.CorrectWithError`,
  `Cslib.Crypto.FuzzyExtractor.CorrectHamming`,
  `Cslib.Crypto.FuzzyExtractor.CorrectHammingWithError`: zero-error and `δ`-error correctness
  for general distance functions and for Hamming distance.
* `Cslib.Crypto.FuzzyExtractor.realDistribution`, `Cslib.Crypto.FuzzyExtractor.idealDistribution`:
  the real `(R, P)` and ideal `(U, P)` distributions on a source `W` (Definitions 2.1 and 2.2).
* `Cslib.Crypto.FuzzyExtractor.StatisticallySecure`: statistical security for all sources of
  min-entropy at least `m` (Definition 2.1, item 4).
* `Cslib.Crypto.FuzzyExtractor.realExperiment`, `Cslib.Crypto.FuzzyExtractor.idealExperiment`,
  `Cslib.Crypto.FuzzyExtractor.realGame`, `Cslib.Crypto.FuzzyExtractor.idealGame`,
  `Cslib.Crypto.FuzzyExtractor.securityAdvantage`,
  `Cslib.Crypto.FuzzyExtractor.ComputationallySecureFor`: the distinguishing experiments on a fixed
  reading, the games averaging them over `W` with `Cslib.Crypto.Game.withSetup`, the advantage, and
  computational security over a source family (Definition 2.2). Distinguishers are
  `Cslib.Crypto.Experiment` programs `Key → Helper → Experiment`.
* `Cslib.Crypto.FuzzyExtractor.ComputationallySecure`: its asymptotic form for a family of fuzzy
  extractors indexed by the security parameter, a set of source ensembles and a class of
  distinguisher families, with negligible advantage in place of the concrete bound.
* `Cslib.Crypto.SecureSketch`, `Cslib.Crypto.SketchHelper`,
  `Cslib.Crypto.SecureSketch.Secure`, `Cslib.Crypto.SecureSketch.IsAverageCaseExtractor`,
  `Cslib.Crypto.SecureSketch.sketchAndExtract`: syntax of a secure sketch (Definition 2.3,
  items 1-2), residual-entropy security (Definition 2.3, item 4), average-case extractors
  (Definition 2.4), and the sketch-and-extract fuzzy extractor (Lemma 2.5).

## Main results

* `Cslib.Crypto.FuzzyExtractor.Correct.unchanged` and
  `Cslib.Crypto.SecureSketch.Correct.unchanged`: unchanged-input recovery from zero diagonal
  distance; downstream corollaries are tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.FuzzyExtractor.Correct.reproduceGame_eq_pure_true`,
  `Cslib.Crypto.FuzzyExtractor.Correct.correctWithError`: zero-error correctness implies
  `reproduceGame w w' = PMF.pure true` and `CorrectWithError` for every `δ`.
* `Cslib.Crypto.FuzzyExtractor.CorrectWithError.one_sub_le_succProbability`: a failure bound `δ`
  implies reproduction success probability at least `1 - δ`.
* `Cslib.Crypto.FuzzyExtractor.realGame_eq_bind`, `Cslib.Crypto.FuzzyExtractor.idealGame_eq_bind`:
  the games are the distinguisher run on `realDistribution W` and `idealDistribution W`.
* `Cslib.Crypto.FuzzyExtractor.StatisticallySecure.computationallySecureFor`: statistical security
  implies concrete computational security against every distinguisher class.
* `Cslib.Crypto.FuzzyExtractor.securityAdvantage_eq_zero_of_realDistribution_eq`,
  `Cslib.Crypto.FuzzyExtractor.computationallySecureFor_zero_of_realDistribution_eq`:
  exact equality of `(R, P)` and `(U, P)` implies zero distinguishing advantage against all
  distinguishers.
* `Cslib.Crypto.FuzzyExtractor.computationallySecure_iff`,
  `Cslib.Crypto.FuzzyExtractor.ComputationallySecure.of_computationallySecureFor`: asymptotic
  security as negligible advantage, and from negligible concrete bounds.
* `Cslib.Crypto.SecureSketch.failProbability_reproduceGame_sketchAndExtract_le`,
  `Cslib.Crypto.SecureSketch.Correct.sketchAndExtract`,
  `Cslib.Crypto.SecureSketch.CorrectWithError.sketchAndExtract`,
  `Cslib.Crypto.SecureSketch.securityAdvantage_sketchAndExtract_eq`,
  `Cslib.Crypto.SecureSketch.isAverageCaseExtractor_of_isTwoUniversal`,
  `Cslib.Crypto.SecureSketch.Secure.sketchAndExtract_statisticallySecure`,
  `Cslib.Crypto.SecureSketch.Secure.sketchAndExtract_computationallySecureFor`: Lemma 2.5
  correctness, advantage-unfolding step, generalized leftover hash lemma, and composed statistical
  and concrete computational security for sketch-and-extract.

## References

* [Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys
  from Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008], Sections 2.5, 3.1-3.2,
  and 4.1 (Definitions 2-5, Lemma 2.4, Lemma 4.1; Section 8 for `δ`-error correctness).
* [B. Fuller, X. Meng, and L. Reyzin, *Computational Fuzzy Extractors*][FullerMengReyzin2020],
  Sections 2.1 and 2.2 (Definitions 2.1–2.4, Lemma 2.5).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open scoped ENNReal NNReal

/-- A fuzzy extractor `(Gen, Rep)` over a metric space `M` with extracted key type `Key` and
public helper type `Helper` ([FullerMengReyzin2020], Definitions 2.1 and 2.2). -/
structure FuzzyExtractor (M Key Helper : Type) where
  /-- Generation procedure `Gen(w)`, outputting an extracted key `r` and public helper `p`. -/
  gen : M → ProbComp (Key × Helper)
  /-- Reproduction procedure `Rep(w', p)`, recovering the key from a close reading `w'` and
  helper `p`. -/
  rep : M → Helper → ProbComp Key

namespace FuzzyExtractor

variable {M Key Helper : Type}

/-! ### Reproduction correctness (Definitions 2.1 and 2.2, item 3) -/

/-- The reproduction check program on original reading `w` and noisy reading `w'`: sample
`(r, p) ← Gen(w)`, sample `r' ← Rep(w', p)`, and test whether `r' = r`. -/
def reproduceCheck [DecidableEq Key] (fe : FuzzyExtractor M Key Helper) (w w' : M) :
    ProbComp Bool := do
  let (r, p) ← fe.gen w
  let r' ← fe.rep w' p
  return decide (r' = r)

/-- The reproduction correctness experiment on `(w, w')` as a Boolean `Game`. -/
noncomputable def reproduceGame [DecidableEq Key] (fe : FuzzyExtractor M Key Helper) (w w' : M) :
    Game :=
  ProbComp.eval (fe.reproduceCheck w w')

/-- Unfold `reproduceGame` into `PMF` bind form over `Gen(w)` and `Rep(w', p)`. -/
theorem reproduceGame_eq_bind [DecidableEq Key] (fe : FuzzyExtractor M Key Helper) (w w' : M) :
    fe.reproduceGame w w' = (do
      let (r, p) ← ProbComp.eval (fe.gen w)
      let r' ← ProbComp.eval (fe.rep w' p)
      pure (decide (r' = r))) := by
  simp only [reproduceGame, reproduceCheck, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with ⟨r, p⟩

/-- Zero-error reproduction correctness up to distance `t` with respect to `dis`:
whenever `dis w w' ≤ t`, every `(r, p)` in the support of `Gen(w)` and `r'` in the support of
`Rep(w', p)` satisfies `r' = r`. -/
def Correct (fe : FuzzyExtractor M Key Helper) (dis : M → M → ℕ) (t : ℕ) : Prop :=
  ∀ w w' : M, dis w w' ≤ t →
    ∀ r : Key, ∀ p : Helper, (r, p) ∈ (ProbComp.eval (fe.gen w)).support →
      ∀ r' ∈ (ProbComp.eval (fe.rep w' p)).support, r' = r

/-- Noise-free reproduction follows when the supplied distance vanishes on the diagonal.
The bare predicate treats `dis w w' ≤ t` as an arbitrary closeness relation. -/
theorem Correct.unchanged {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t : ℕ}
    (h : fe.Correct dis t) (hrefl : ∀ w, dis w w = 0) (w : M) :
    ∀ r : Key, ∀ p : Helper, (r, p) ∈ (ProbComp.eval (fe.gen w)).support →
      ∀ r' ∈ (ProbComp.eval (fe.rep w p)).support, r' = r :=
  h w w (by rw [hrefl]; exact Nat.zero_le _)

/-- Reproduction correctness with error `δ` up to distance `t` ([FullerMengReyzin2020],
Definition 2.1, item 3): whenever `dis w w' ≤ t`, `Rep(w', P)` fails to equal `R` with
probability at most `δ` over the coins of `Gen` and `Rep`. -/
def CorrectWithError [DecidableEq Key] (fe : FuzzyExtractor M Key Helper)
    (dis : M → M → ℕ) (t : ℕ) (δ : ℝ≥0) : Prop :=
  ∀ w w' : M, dis w w' ≤ t → Game.failProbability (fe.reproduceGame w w') ≤ δ

/-- Zero-error reproduction correctness for the Hamming metric on `Fin m → α`. -/
abbrev CorrectHamming {m : ℕ} {α : Type} [DecidableEq α]
    (fe : FuzzyExtractor (Fin m → α) Key Helper) (t : ℕ) : Prop :=
  fe.Correct hammingDist t

/-- Reproduction correctness with error `δ` for the Hamming metric on `Fin m → α`. -/
abbrev CorrectHammingWithError {m : ℕ} {α : Type} [DecidableEq α] [DecidableEq Key]
    (fe : FuzzyExtractor (Fin m → α) Key Helper) (t : ℕ) (δ : ℝ≥0) : Prop :=
  fe.CorrectWithError hammingDist t δ

/-- Under `CorrectWithError`, whenever `dis w w' ≤ t`, `Rep(w', P) = R` holds with probability
at least `1 - δ` ([FullerMengReyzin2020], Definition 2.1, item 3). -/
theorem CorrectWithError.one_sub_le_succProbability [DecidableEq Key]
    {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t : ℕ} {δ : ℝ≥0}
    (h : fe.CorrectWithError dis t δ) {w w' : M} (hdis : dis w w' ≤ t) :
    1 - δ ≤ Game.succProbability (fe.reproduceGame w w') :=
  Game.one_sub_le_succProbability_of_failProbability_le (h w w' hdis)

/-- Relaxing the error bound `δ` or shrinking the distance threshold `t` preserves
`CorrectWithError`. -/
theorem CorrectWithError.mono [DecidableEq Key]
    {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t₁ t₂ : ℕ} {δ₁ δ₂ : ℝ≥0}
    (h : fe.CorrectWithError dis t₂ δ₁) (ht : t₁ ≤ t₂) (hδ : δ₁ ≤ δ₂) :
    fe.CorrectWithError dis t₁ δ₂ :=
  fun w w' hdis => (h w w' (hdis.trans ht)).trans hδ

/-- Zero-error correctness makes `reproduceGame w w'` identically `PMF.pure true` whenever
`dis w w' ≤ t`. -/
theorem Correct.reproduceGame_eq_pure_true [DecidableEq Key]
    {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t : ℕ}
    (h : fe.Correct dis t) {w w' : M} (hdis : dis w w' ≤ t) :
    fe.reproduceGame w w' = PMF.pure true := by
  rw [reproduceGame_eq_bind]
  calc (ProbComp.eval (fe.gen w)).bind (fun rp =>
        (ProbComp.eval (fe.rep w' rp.2)).bind fun r' => PMF.pure (decide (r' = rp.1)))
      = (ProbComp.eval (fe.gen w)).bind fun _ => PMF.pure true :=
        PMF.bind_congr_on_support _ _ _ fun ⟨r, p⟩ hrp => by
          calc (ProbComp.eval (fe.rep w' p)).bind (fun r' => PMF.pure (decide (r' = r)))
              = (ProbComp.eval (fe.rep w' p)).bind fun _ => PMF.pure true :=
                PMF.bind_congr_on_support _ _ _ fun r' hr' => by simp [h w w' hdis r p hrp r' hr']
            _ = PMF.pure true := PMF.bind_const _ _
    _ = PMF.pure true := PMF.bind_const _ _

/-- Zero-error correctness implies `CorrectWithError` with error `0`. -/
theorem Correct.correctWithError_zero [DecidableEq Key]
    {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t : ℕ} (h : fe.Correct dis t) :
    fe.CorrectWithError dis t 0 :=
  fun _ _ hdis => by simp [Game.failProbability, h.reproduceGame_eq_pure_true hdis]

/-- Zero-error correctness implies `CorrectWithError` for every error bound `δ`. -/
theorem Correct.correctWithError [DecidableEq Key]
    {fe : FuzzyExtractor M Key Helper} {dis : M → M → ℕ} {t : ℕ}
    (h : fe.Correct dis t) (δ : ℝ≥0) :
    fe.CorrectWithError dis t δ :=
  h.correctWithError_zero.mono le_rfl zero_le

/-! ### Computational security (Definition 2.2, item 4) -/

/-- The real joint distribution `(R, P)` produced by `Gen(W)` on a source distribution `W : PMF M`
([FullerMengReyzin2020], Definition 2.2). -/
noncomputable def realDistribution (fe : FuzzyExtractor M Key Helper) (W : PMF M) :
    PMF (Key × Helper) :=
  W.bind fun w => ProbComp.eval (fe.gen w)

/-- The marginal distribution of the public helper string `P` produced by `Gen(W)`. -/
noncomputable def helperDistribution (fe : FuzzyExtractor M Key Helper) (W : PMF M) :
    PMF Helper :=
  (fe.realDistribution W).map Prod.snd

/-- The ideal joint distribution `(U, P)` for a source `W : PMF M`, where `P` is the helper string
from `Gen(W)` and `U` is uniform over `Key` and independent of `P`
([FullerMengReyzin2020], Definition 2.2). -/
noncomputable def idealDistribution [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (W : PMF M) : PMF (Key × Helper) := do
  let w ← W
  let (_, p) ← ProbComp.eval (fe.gen w)
  let u ← PMF.uniformOfFintype Key
  pure (u, p)

/-- The ideal distribution samples `p ← helperDistribution W` and `u ← uniformOfFintype Key`
independently. -/
theorem idealDistribution_eq_helperDistribution_bind [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (W : PMF M) :
    fe.idealDistribution W = (do
      let p ← fe.helperDistribution W
      let u ← PMF.uniformOfFintype Key
      pure (u, p)) := by
  simp only [idealDistribution, helperDistribution, realDistribution, pmf_norm]

/-- The real distinguishing experiment on a fixed reading `w`: sample `(r, p) ← Gen(w)` and run
`D r p`. -/
def realExperiment (fe : FuzzyExtractor M Key Helper) (w : M)
    (D : Key → Helper → Experiment) : Experiment := do
  let (r, p) ← fe.gen w
  D r p

/-- The ideal distinguishing experiment on a fixed reading `w`: sample `(_, p) ← Gen(w)` and an
independent uniform key `u`, and run `D u p`. -/
noncomputable def idealExperiment [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (w : M) (D : Key → Helper → Experiment) :
    Experiment := do
  let (_, p) ← fe.gen w
  let u ← ProbComp.uniform Key
  D u p

/-- The real distinguishing game for source `W` and distinguisher `D`: sample `w ← W` and run
`realExperiment w D`. -/
noncomputable def realGame (fe : FuzzyExtractor M Key Helper) (W : PMF M)
    (D : Key → Helper → Experiment) : Game :=
  Game.withSetup W fun w => fe.realExperiment w D

/-- The ideal distinguishing game for source `W` and distinguisher `D`: sample `w ← W` and run
`idealExperiment w D`. -/
noncomputable def idealGame [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (W : PMF M)
    (D : Key → Helper → Experiment) : Game :=
  Game.withSetup W fun w => fe.idealExperiment w D

/-- The real game runs `D` on a sample of `realDistribution W`. -/
theorem realGame_eq_bind (fe : FuzzyExtractor M Key Helper) (W : PMF M)
    (D : Key → Helper → Experiment) :
    fe.realGame W D = (fe.realDistribution W).bind fun rp => ProbComp.eval (D rp.1 rp.2) := by
  simp only [realGame, Game.withSetup, realExperiment, realDistribution, ProbComp.eval_bind,
    PMF.bind_bind]

/-- The ideal game runs `D` on a sample of `idealDistribution W`. -/
theorem idealGame_eq_bind [Fintype Key] [Nonempty Key] (fe : FuzzyExtractor M Key Helper)
    (W : PMF M) (D : Key → Helper → Experiment) :
    fe.idealGame W D = (fe.idealDistribution W).bind fun up => ProbComp.eval (D up.1 up.2) := by
  simp only [idealGame, Game.withSetup, idealExperiment, idealDistribution,
    ProbComp.eval_uniform, pmf_norm]

/-- The distinguishing advantage `δ^D((R, P), (U, P))` of `D` on source `W`
([FullerMengReyzin2020], Definition 2.2). -/
noncomputable abbrev securityAdvantage [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (W : PMF M)
    (D : Key → Helper → Experiment) : ℝ≥0 :=
  Game.advantage (fe.realGame W D) (fe.idealGame W D)

/-- Statistical security of a fuzzy extractor for all sources of min-entropy at least `m`
with statistical-distance error `ε` ([FullerMengReyzin2020], Definition 2.1, item 4): for
every source `W : PMF M` with `m ≤ PMF.minEntropy W`, the real joint distribution `(R, P)` is
within statistical distance `ε` (`CloseTo`) of the ideal distribution `(U, P)`. Generalizes
`{0,1}^ℓ` to any finite nonempty `Key` and discrete `M, Helper`, and does not bundle algorithm
efficiency. -/
def StatisticallySecure [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (m : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ W : PMF M, m ≤ PMF.minEntropy W →
    CloseTo (fe.realDistribution W) (fe.idealDistribution W) ε

/-- Concrete computational security of a fuzzy extractor for a source family `sources` against
a distinguisher class `Admissible` with advantage bound `ε`
([FullerMengReyzin2020], Definition 2.2, item 4, p. 6 of the ePrint revision of June 23, 2020).
The caller supplies the distinguisher class, where the source fixes `D_{s_sec}`, the randomized
circuits of size at most `s_sec` (p. 5), so this is the source's notion only for an instance that
supplies that class. Distinguishers are probabilistic programs reading the key and the helper, and
the ideal key is uniform on the finite type `Key` rather than on `{0,1}^ℓ`. -/
def ComputationallySecureFor [Fintype Key] [Nonempty Key]
    (fe : FuzzyExtractor M Key Helper) (sources : Set (PMF M))
    (Admissible : (Key → Helper → Experiment) → Prop) (ε : ℝ≥0) : Prop :=
  ∀ W ∈ sources, ∀ D, Admissible D → fe.securityAdvantage W D ≤ ε

/-- Statistical security implies concrete computational security with the same error `ε` on all
sources of min-entropy at least `m`, against every distinguisher class `Admissible`. -/
theorem StatisticallySecure.computationallySecureFor [Fintype Key] [Nonempty Key]
    {fe : FuzzyExtractor M Key Helper} {m : ℝ} {ε : ℝ≥0}
    (h : fe.StatisticallySecure m ε)
    (Admissible : (Key → Helper → Experiment) → Prop) :
    fe.ComputationallySecureFor {W : PMF M | m ≤ PMF.minEntropy W} Admissible ε := by
  intro W hW D _
  rw [securityAdvantage, realGame_eq_bind, idealGame_eq_bind]
  exact Game.advantage_bind_le_of_closeTo (h W hW) fun rp => ProbComp.eval (D rp.1 rp.2)

/-- When the real `(R, P)` and ideal `(U, P)` distributions coincide, every distinguisher
(regardless of computational resources) has advantage `0`. -/
theorem securityAdvantage_eq_zero_of_realDistribution_eq [Fintype Key] [Nonempty Key]
    {fe : FuzzyExtractor M Key Helper} {W : PMF M}
    (h : fe.realDistribution W = fe.idealDistribution W)
    (D : Key → Helper → Experiment) :
    fe.securityAdvantage W D = 0 := by
  simp only [securityAdvantage, realGame_eq_bind, idealGame_eq_bind, h, Game.advantage_self]

/-- Exact equality of real and ideal distributions on every source in `sources` implies
`ComputationallySecureFor` with error `0` against any class of distinguishers. -/
theorem computationallySecureFor_zero_of_realDistribution_eq [Fintype Key] [Nonempty Key]
    {fe : FuzzyExtractor M Key Helper} {sources : Set (PMF M)}
    (h : ∀ W ∈ sources, fe.realDistribution W = fe.idealDistribution W)
    (Admissible : (Key → Helper → Experiment) → Prop) :
    fe.ComputationallySecureFor sources Admissible 0 :=
  fun W hW D _ => by rw [securityAdvantage_eq_zero_of_realDistribution_eq (h W hW) D]

/-- Enlarging the error budget `ε`, shrinking the source family, or restricting the admissible
distinguishers preserves `ComputationallySecureFor`. -/
theorem ComputationallySecureFor.mono [Fintype Key] [Nonempty Key]
    {fe : FuzzyExtractor M Key Helper} {sources₁ sources₂ : Set (PMF M)}
    {Admissible₁ Admissible₂ : (Key → Helper → Experiment) → Prop} {ε₁ ε₂ : ℝ≥0}
    (h : fe.ComputationallySecureFor sources₂ Admissible₂ ε₁)
    (hs : sources₁ ⊆ sources₂)
    (ha : ∀ D, Admissible₁ D → Admissible₂ D)
    (hε : ε₁ ≤ ε₂) :
    fe.ComputationallySecureFor sources₁ Admissible₁ ε₂ :=
  fun W hW D hD => (h W (hs hW) D (ha D hD)).trans hε

/-! ### Asymptotic computational security -/

section Asymptotic

variable {M Key Helper : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]

/-- Asymptotic computational security of a family of fuzzy extractors `fe κ`, indexed by the
security parameter `κ`, for a set `sources` of source ensembles and a class `Admissible` of
distinguisher families ([FullerMengReyzin2020], Definition 2.2, item 4, in asymptotic form):
for every ensemble `source ∈ sources`, the real and ideal games of `fe κ` on `source κ` are
indistinguishable to admissible distinguishers. Equivalently, every
admissible `D` has negligible advantage `(fe κ).securityAdvantage (source κ) (D κ)`
(`computationallySecure_iff`). This is the asymptotic form of `ComputationallySecureFor`, with the
concrete bound `ε` replaced by negligibility in `κ`; each construction fixes its distinguisher
class, typically uniform strict PPT on an encoding of the key and helper. -/
def ComputationallySecure (fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ))
    (sources : Set ((κ : ℕ) → PMF (M κ)))
    (Admissible : ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop) : Prop :=
  ∀ source ∈ sources,
    Game.Indistinguishable (fun D κ => (fe κ).realGame (source κ) (D κ))
      (fun D κ => (fe κ).idealGame (source κ) (D κ)) Admissible

/-- `ComputationallySecure` states that every admissible distinguisher family has negligible
advantage on every source ensemble. -/
theorem computationallySecure_iff {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    {sources : Set ((κ : ℕ) → PMF (M κ))}
    {Admissible : ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop} :
    ComputationallySecure fe sources Admissible ↔
      ∀ source ∈ sources, ∀ D, Admissible D →
        Negligible fun κ => (fe κ).securityAdvantage (source κ) (D κ) :=
  Iff.rfl

/-- A negligible concrete bound gives asymptotic security: if at every parameter `κ` each
`fe κ` is `ε κ`-secure (`ComputationallySecureFor`) for the source `source κ` against the
`κ`-th members of the admissible families, and `ε` is negligible, then the family is
`ComputationallySecure`. -/
theorem ComputationallySecure.of_computationallySecureFor
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    {sources : Set ((κ : ℕ) → PMF (M κ))}
    {Admissible : ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop} {ε : ℕ → ℝ≥0}
    (hε : Negligible ε)
    (h : ∀ source ∈ sources, ∀ κ, (fe κ).ComputationallySecureFor {source κ}
      (fun D' => ∃ D, Admissible D ∧ D κ = D') (ε κ)) :
    ComputationallySecure fe sources Admissible :=
  fun source hsource D hD => negligible_of_le hε fun κ =>
    h source hsource κ (source κ) rfl (D κ) ⟨D, hD, rfl⟩

end Asymptotic

end FuzzyExtractor

/-! ### Secure sketches and the sketch-and-extract construction (Section 2.2) -/

/-- Syntax of a secure sketch `(SS, Rec)` over `M` with sketch type `Sketch`
([FullerMengReyzin2020], Definition 2.3, items 1 and 2). Recovery correctness is stated by
`Correct` / `CorrectWithError` (item 3), and residual-entropy security by `Secure` (item 4);
algorithm efficiency is not bundled. -/
structure SecureSketch (M Sketch : Type) where
  /-- Sketching procedure `SS(w)`, producing a public sketch `s`. -/
  sketch : M → ProbComp Sketch
  /-- Recovery procedure `Rec(w', s)`, recovering `w` from a close reading `w'` and sketch `s`. -/
  recover : M → Sketch → ProbComp M

/-- The public helper value `p = (s, x)` of the sketch-and-extract construction
([FullerMengReyzin2020], Lemma 2.5), pairing a sketch `s` with an extractor seed `x`. -/
structure SketchHelper (Sketch Seed : Type) where
  /-- The public sketch `s ← SS(w)`. -/
  sketch : Sketch
  /-- The public uniform extractor seed `x`. -/
  seed : Seed
  deriving DecidableEq, Repr

namespace SecureSketch

variable {M Sketch Seed Key : Type}

/-- The recovery check program on original reading `w` and noisy reading `w'`: sample
`s ← SS(w)`, sample `wHat ← Rec(w', s)`, and test whether `wHat = w`. -/
def recoverCheck [DecidableEq M] (ss : SecureSketch M Sketch) (w w' : M) : ProbComp Bool := do
  let s ← ss.sketch w
  let wHat ← ss.recover w' s
  return decide (wHat = w)

/-- The recovery correctness experiment on `(w, w')` as a Boolean `Game`. -/
noncomputable def recoverGame [DecidableEq M] (ss : SecureSketch M Sketch) (w w' : M) : Game :=
  ProbComp.eval (ss.recoverCheck w w')

/-- Zero-error recovery correctness up to distance `t` with respect to `dis`. -/
def Correct (ss : SecureSketch M Sketch) (dis : M → M → ℕ) (t : ℕ) : Prop :=
  ∀ w w' : M, dis w w' ≤ t →
    ∀ s ∈ (ProbComp.eval (ss.sketch w)).support,
      ∀ wHat ∈ (ProbComp.eval (ss.recover w' s)).support, wHat = w

/-- Noise-free recovery for a reflexive distance. -/
theorem Correct.unchanged {ss : SecureSketch M Sketch} {dis : M → M → ℕ} {t : ℕ}
    (h : ss.Correct dis t) (hrefl : ∀ w, dis w w = 0) (w : M) :
    ∀ s ∈ (ProbComp.eval (ss.sketch w)).support,
      ∀ wHat ∈ (ProbComp.eval (ss.recover w s)).support, wHat = w :=
  h w w (by rw [hrefl]; exact Nat.zero_le _)

/-- Recovery correctness with error `δ` up to distance `t` ([FullerMengReyzin2020],
Definition 2.3, item 3). -/
def CorrectWithError [DecidableEq M] (ss : SecureSketch M Sketch)
    (dis : M → M → ℕ) (t : ℕ) (δ : ℝ≥0) : Prop :=
  ∀ w w' : M, dis w w' ≤ t → Game.failProbability (ss.recoverGame w w') ≤ δ

/-- The sketch-and-extract fuzzy extractor of [FullerMengReyzin2020], Lemma 2.5:
* `Gen(w)` samples `s ← SS(w)` and uniform seed `x ← Seed`, and outputs `(ext w x, ⟨s, x⟩)`;
* `Rep(w', ⟨s, x⟩)` recovers `wHat ← Rec(w', s)` and outputs `ext wHat x`. -/
noncomputable def sketchAndExtract [Fintype Seed] [Nonempty Seed]
    (ss : SecureSketch M Sketch) (ext : M → Seed → Key) :
    FuzzyExtractor M Key (SketchHelper Sketch Seed) where
  gen w := do
    let s ← ss.sketch w
    let x ← ProbComp.uniform Seed
    return (ext w x, ⟨s, x⟩)
  rep w' p := do
    let wHat ← ss.recover w' p.sketch
    return ext wHat p.seed

/-- Zero-error correctness of `sketchAndExtract` ([FullerMengReyzin2020], Lemma 2.5):
if `ss` recovers `w` without error within distance `t`, then `ss.sketchAndExtract ext`
reproduces `r = ext w x` without error within distance `t`. -/
theorem Correct.sketchAndExtract [Fintype Seed] [Nonempty Seed]
    {ss : SecureSketch M Sketch} {dis : M → M → ℕ} {t : ℕ}
    (h : ss.Correct dis t) (ext : M → Seed → Key) :
    (ss.sketchAndExtract ext).Correct dis t := by
  intro w w' hdis r p hrp r' hr'
  change (r, p) ∈ (ProbComp.eval (do
    let s ← ss.sketch w
    let x ← ProbComp.uniform Seed
    return (ext w x, SketchHelper.mk s x))).support at hrp
  change r' ∈ (ProbComp.eval (do
    let wHat ← ss.recover w' p.sketch
    return ext wHat p.seed)).support at hr'
  supp_cases hrp with ⟨s, hs, _, rfl, rfl⟩
  supp_cases hr' with ⟨wHat, hwHat, rfl⟩
  rw [h w w' hdis s hs wHat hwHat]

/-- For every pair `(w, w')`, the reproduction failure probability of `ss.sketchAndExtract ext`
is at most the recovery failure probability of `ss`: whenever `Rec(w', s) = w`,
`ext (Rec(w', s)) x = ext w x` holds for every seed `x`. -/
theorem failProbability_reproduceGame_sketchAndExtract_le
    [DecidableEq M] [DecidableEq Key] [Fintype Seed] [Nonempty Seed]
    (ss : SecureSketch M Sketch) (ext : M → Seed → Key) (w w' : M) :
    Game.failProbability ((ss.sketchAndExtract ext).reproduceGame w w') ≤
      Game.failProbability (ss.recoverGame w w') := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [FuzzyExtractor.reproduceGame, FuzzyExtractor.reproduceCheck, recoverGame, recoverCheck,
    sketchAndExtract, ProbComp.eval_uniform, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ false fun s _ =>
    PMF.bind_apply_le_on_support _ fun _ _ =>
      PMF.bind_apply_mono_on_support _ false fun wHat _ => ?_
  by_cases hw : wHat = w
  · simp [hw]
  · simpa only [decide_eq_false hw, PMF.pure_apply_self] using PMF.coe_le_one _ _

/-- `δ`-error correctness of `sketchAndExtract` ([FullerMengReyzin2020], Lemma 2.5):
if `ss` recovers `w` with error at most `δ` within distance `t`, then `ss.sketchAndExtract ext`
reproduces `r` with error at most `δ` within distance `t`. -/
theorem CorrectWithError.sketchAndExtract
    [DecidableEq M] [DecidableEq Key] [Fintype Seed] [Nonempty Seed]
    {ss : SecureSketch M Sketch} {dis : M → M → ℕ} {t : ℕ} {δ : ℝ≥0}
    (h : ss.CorrectWithError dis t δ) (ext : M → Seed → Key) :
    (ss.sketchAndExtract ext).CorrectWithError dis t δ :=
  fun w w' hdis => (failProbability_reproduceGame_sketchAndExtract_le ss ext w w').trans
    (h w w' hdis)

/-- The joint distribution `(W, SS(W))` of a source reading and its sketch. -/
noncomputable def jointSketch (ss : SecureSketch M Sketch) (W : PMF M) : PMF (M × Sketch) := do
  let w ← W
  let s ← ProbComp.eval (ss.sketch w)
  pure (w, s)

/-- Residual-entropy security of a secure sketch ([FullerMengReyzin2020], Definition 2.3,
item 4): for every source `W : PMF M` with min-entropy at least `m`, the average conditional
min-entropy of `W` given `SS(W)` is at least `mTilde`. -/
def Secure (ss : SecureSketch M Sketch) (m mTilde : ℝ) : Prop :=
  ∀ W : PMF M, m ≤ PMF.minEntropy W →
    mTilde ≤ PMF.averageMinEntropy ((ss.jointSketch W).map Prod.swap)

/-- The real average-case extractor distribution `(ext(X, U_d), ⟨Y, U_d⟩)` on a joint source
`(X, Y) : PMF (M × Sketch)` (used in [FullerMengReyzin2020], Definition 2.4). -/
noncomputable def extractorRealLaw [Fintype Seed] [Nonempty Seed]
    (ext : M → Seed → Key) (XY : PMF (M × Sketch)) :
    PMF (Key × SketchHelper Sketch Seed) := do
  let (w, s) ← XY
  let x ← PMF.uniformOfFintype Seed
  pure (ext w x, ⟨s, x⟩)

/-- The ideal average-case extractor distribution `(U_Key, ⟨Y, U_d⟩)` on a joint source
`(X, Y) : PMF (M × Sketch)` (used in [FullerMengReyzin2020], Definition 2.4). -/
noncomputable def extractorIdealLaw [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    (XY : PMF (M × Sketch)) : PMF (Key × SketchHelper Sketch Seed) := do
  let (_, s) ← XY
  let x ← PMF.uniformOfFintype Seed
  let u ← PMF.uniformOfFintype Key
  pure (u, ⟨s, x⟩)

/-- An `(mTilde, ε)`-average-case extractor ([FullerMengReyzin2020], Definition 2.4;
[DodisOstrovskyReyzinSmith2008], Section 2.5, Definition 2, p. 10 of `arXiv:cs/0602007v4`): for
every side-information type `Sketch` and every joint distribution `XY : PMF (M × Sketch)` with
average conditional min-entropy at least `mTilde`, `extractorRealLaw ext XY` is within statistical
distance `ε` (`CloseTo`) of `extractorIdealLaw XY`. Generalizes `{0,1}^d → {0,1}^ℓ` to arbitrary
finite nonempty `Seed, Key` and arbitrary discrete `M` and `Sketch`. -/
def IsAverageCaseExtractor [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    (ext : M → Seed → Key) (mTilde : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ (Sketch : Type) (XY : PMF (M × Sketch)),
    mTilde ≤ PMF.averageMinEntropy (XY.map Prod.swap) →
    CloseTo (extractorRealLaw ext XY) (extractorIdealLaw XY) ε

/-- **Generalized leftover hash lemma** ([DodisOstrovskyReyzinSmith2008], Lemma 2.4): any
two-universal hash family `hash : Seed → M → Key` under the uniform seed is an
`(mTilde, √(|Key| · 2 ^ (-mTilde)) / 2)`-average-case extractor over arbitrary (possibly
infinite) side-information types `Sketch`. -/
theorem isAverageCaseExtractor_of_isTwoUniversal
    [Finite M] [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    {hash : Seed → M → Key} (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    (mTilde : ℝ) :
    IsAverageCaseExtractor (fun w x => hash x w) mTilde
      (Real.toNNReal (Real.sqrt (Fintype.card Key * 2 ^ (-mTilde)) / 2)) := by
  intro Sketch XY hXY
  let joint : PMF (Sketch × M) := XY.map Prod.swap
  let side : PMF Sketch := joint.map Prod.fst
  let seed : PMF Seed := PMF.uniformOfFintype Seed
  let idealSeedKey : PMF (Seed × Key) :=
    seed.bind fun x => (PMF.uniformOfFintype Key).map (x, ·)
  let toHelper (s : Sketch) : Seed × Key → Key × SketchHelper Sketch Seed :=
    fun ⟨x, k⟩ => (k, ⟨s, x⟩)
  let scale : ℝ := Real.sqrt (Fintype.card Key) / 2
  have hreal : side.bind (fun s => (seededHash seed (PMF.conditionalSnd joint s) hash).map
      (toHelper s)) = extractorRealLaw (fun w x => hash x w) XY := by
    have h1 := congrArg (fun p => p.map fun ⟨s, x, k⟩ => (k, SketchHelper.mk s x))
      (bind_conditionalSnd_seededHash joint seed hash)
    simpa only [side, joint, seed, toHelper, extractorRealLaw, pmf_norm, PMF.map, Function.comp_def,
      Prod.fst_swap, Prod.snd_swap] using h1
  have hideal : side.bind (fun s => idealSeedKey.map (toHelper s)) = extractorIdealLaw XY := by
    simp only [side, joint, seed, idealSeedKey, toHelper, extractorIdealLaw, pmf_norm, PMF.map,
      Function.comp_def, Prod.fst_swap]
  have hclose : CloseTo (extractorRealLaw (fun w x => hash x w) XY) (extractorIdealLaw XY)
      (∑' s : Sketch, side s * ENNReal.ofReal
        (scale * Real.sqrt (PMF.collisionProbability (PMF.conditionalSnd joint s)))) := by
    rw [← hreal, ← hideal]
    refine CloseTo.bind_right_tsum side fun s _ =>
      (closeTo_of_dist_le_ofReal ?_).map (toHelper s)
    refine (hhash.leftover_hash (PMF.conditionalSnd joint s)).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), div_mul_eq_mul_div]
  refine hclose.mono ?_
  calc ∑' s : Sketch, side s * ENNReal.ofReal
        (scale * Real.sqrt (PMF.collisionProbability (PMF.conditionalSnd joint s)))
      = ENNReal.ofReal scale * ∑' s : Sketch, side s *
          ENNReal.ofReal (Real.sqrt (PMF.collisionProbability (PMF.conditionalSnd joint s))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ scale), mul_left_comm]
    _ ≤ ENNReal.ofReal scale *
          ENNReal.ofReal (Real.sqrt (2 ^ (-PMF.averageMinEntropy joint))) := by
        gcongr
        exact PMF.tsum_mul_ofReal_sqrt_collisionProbability_conditionalSnd_le joint
    _ = ENNReal.ofReal (Real.sqrt (Fintype.card Key * 2 ^ (-PMF.averageMinEntropy joint)) / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ scale), div_mul_eq_mul_div,
          ← Real.sqrt_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.sqrt (Fintype.card Key * 2 ^ (-mTilde)) / 2) :=
        ENNReal.ofReal_le_ofReal (by gcongr; norm_num)

/-- The real distribution of `ss.sketchAndExtract ext` on `W` is the average-case extractor real
law on `(W, SS(W))`. -/
theorem realDistribution_sketchAndExtract [Fintype Seed] [Nonempty Seed]
    (ss : SecureSketch M Sketch) (ext : M → Seed → Key) (W : PMF M) :
    (ss.sketchAndExtract ext).realDistribution W =
      extractorRealLaw ext (ss.jointSketch W) := by
  simp only [FuzzyExtractor.realDistribution, sketchAndExtract, extractorRealLaw, jointSketch,
    ProbComp.eval_uniform, pmf_norm]

/-- The ideal distribution of `ss.sketchAndExtract ext` on `W` is the average-case extractor ideal
law on `(W, SS(W))`. -/
theorem idealDistribution_sketchAndExtract
    [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    (ss : SecureSketch M Sketch) (ext : M → Seed → Key) (W : PMF M) :
    (ss.sketchAndExtract ext).idealDistribution W =
      extractorIdealLaw (ss.jointSketch W) := by
  simp only [FuzzyExtractor.idealDistribution, sketchAndExtract, extractorIdealLaw, jointSketch,
    ProbComp.eval_uniform, pmf_norm]

/-- Advantage-unfolding step for `sketchAndExtract` (a step of [FullerMengReyzin2020], Lemma 2.5):
the fuzzy-extractor distinguishing advantage of `D` on source `W` equals the distinguishing
advantage of `D` between `extractorRealLaw ext (ss.jointSketch W)` and
`extractorIdealLaw (ss.jointSketch W)`. See `Secure.sketchAndExtract_statisticallySecure` and
`Secure.sketchAndExtract_computationallySecureFor` for the composed Lemma 2.5 security
guarantees. -/
theorem securityAdvantage_sketchAndExtract_eq
    [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    (ss : SecureSketch M Sketch) (ext : M → Seed → Key) (W : PMF M)
    (D : Key → SketchHelper Sketch Seed → Experiment) :
    (ss.sketchAndExtract ext).securityAdvantage W D =
      Game.advantage
        ((extractorRealLaw ext (ss.jointSketch W)).bind fun rp => ProbComp.eval (D rp.1 rp.2))
        ((extractorIdealLaw (ss.jointSketch W)).bind fun up => ProbComp.eval (D up.1 up.2)) := by
  simp only [FuzzyExtractor.securityAdvantage, FuzzyExtractor.realGame_eq_bind,
    FuzzyExtractor.idealGame_eq_bind, realDistribution_sketchAndExtract,
    idealDistribution_sketchAndExtract]

/-- Statistical security of `sketchAndExtract` ([FullerMengReyzin2020], Lemma 2.5): combining
an `(m, mTilde)`-secure sketch `ss` (`Secure`, Definition 2.3 item 4) with an
`(mTilde, ε)`-average-case extractor `ext` (`IsAverageCaseExtractor`, Definition 2.4) yields a
fuzzy extractor with statistical security `(m, ε)` (Definition 2.1 item 4). -/
theorem Secure.sketchAndExtract_statisticallySecure
    [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    {ss : SecureSketch M Sketch} {ext : M → Seed → Key} {m mTilde : ℝ} {ε : ℝ≥0}
    (hss : ss.Secure m mTilde) (hext : IsAverageCaseExtractor ext mTilde ε) :
    (ss.sketchAndExtract ext).StatisticallySecure m ε := by
  intro W hW
  rw [realDistribution_sketchAndExtract, idealDistribution_sketchAndExtract]
  exact hext Sketch (ss.jointSketch W) (hss W hW)

/-- Concrete computational security of `sketchAndExtract` ([FullerMengReyzin2020], Lemma 2.5
and Definition 2.2, item 4): combining an `(m, mTilde)`-secure sketch `ss` with an
`(mTilde, ε)`-average-case extractor `ext` yields concrete error `ε` on all sources of
min-entropy at least `m`, against every distinguisher class `Admissible`. -/
theorem Secure.sketchAndExtract_computationallySecureFor
    [Fintype Seed] [Nonempty Seed] [Fintype Key] [Nonempty Key]
    {ss : SecureSketch M Sketch} {ext : M → Seed → Key} {m mTilde : ℝ} {ε : ℝ≥0}
    (hss : ss.Secure m mTilde) (hext : IsAverageCaseExtractor ext mTilde ε)
    (Admissible : (Key → SketchHelper Sketch Seed → Experiment) → Prop) :
    (ss.sketchAndExtract ext).ComputationallySecureFor
      {W : PMF M | m ≤ PMF.minEntropy W} Admissible ε :=
  (hss.sketchAndExtract_statisticallySecure hext).computationallySecureFor Admissible

end SecureSketch

end Cslib.Crypto
