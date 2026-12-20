/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.Signcryption.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level two-fork discrete-log reductions for Zheng signcryption (`SDSS1` and `SDSS2`)

This module lifts the fixed-group two-fork discrete-log extractors `sdss1ExtractDLAdversary` and
`sdss2ExtractDLAdversary` of `CslibFrontier/Crypto/Protocols/Signcryption/Concrete.lean` to binary
words over any `PrimeOrderGroupFamily` `F`, certifies both reductions as uniform strict PPT
(`isPPTOn_sdss1ExtractDLAdversaryWord`, `isPPTOn_sdss2ExtractDLAdversaryWord`), and proves
asymptotic two-fork extraction security steps (`DiscreteLog.negligible_sdss1ForkGame`,
`DiscreteLog.negligible_sdss2ForkGame`) under `PrimeOrderGroupFamily.DiscreteLog`.

On every group description `d : F.Desc` and group element `yA : F.Carrier d`, the induced
fixed-group adversary `F.discreteLogAdversary (sdss1ExtractDLAdversaryWord F A) n d yA` agrees
unconditionally as a `ProbComp (ZMod (F.order d))` program with `sdss1ExtractDLAdversary` on the
typed view of `A` (`discreteLogAdversary_sdss1ExtractDLAdversaryWord_eq`), and analogously for
`SDSS2` (`discreteLogAdversary_sdss2ExtractDLAdversaryWord_eq`). Using
`PrimeOrderGroupFamily.extractNatOrZero` ensures exact agreement with `ZMod.inv_zero = 0` for
every prime order `q` (including `q = 2`).

## Scope and honest caveats

* `DiscreteLog.negligible_sdss1ForkGame` and `DiscreteLog.negligible_sdss2ForkGame` are asymptotic
  two-fork extraction steps toward Zheng's `SDSS1` / `SDSS2` unforgeability (Zheng, CRYPTO 1997):
  they bound two-fork adversaries that directly output a same-key transcript pair `(r₁, s₁, r₂, s₂)`
  with distinct denominators. Random-oracle rewinding, full adaptive EUF-CMA / IND-CCA2 games,
  and primary-source theorem-level registration remain tracked in `#5293`.
* Both games take a recipient secret-key family `xB : ∀ d : F.Desc, ZMod (F.order d)` assumed
  eventually nonzero on the support of `setup n` (always satisfiable, e.g. by `fun _ => 1` since
  every `F.order d` is prime).

## Main definitions

* `Cslib.Crypto.Protocols.Signcryption.ForkTranscriptWord`,
  `Cslib.Crypto.Protocols.Signcryption.encForkTranscriptWord`,
  `Cslib.Crypto.Protocols.Signcryption.ForkTranscriptWord.toForkTranscript`: word-level two-fork
  transcript structure, its framed binary encoding, and reduction modulo `q`.
* `Cslib.Crypto.Protocols.Signcryption.sdss1ExtractDLAdversaryWord`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2ExtractDLAdversaryWord`: explicit uniform strict-PPT
  discrete-logarithm extractors for `SDSS1` and `SDSS2`.
* `Cslib.Crypto.Protocols.Signcryption.sdss1ForkGame`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2ForkGame`: word-level two-fork key-recovery games over
  a `PrimeOrderGroupFamily` setup law.

## Main results

* `Cslib.Crypto.Protocols.Signcryption.isPPTOn_sdss1ExtractDLAdversaryWord`,
  `Cslib.Crypto.Protocols.Signcryption.isPPTOn_sdss2ExtractDLAdversaryWord`: uniform strict-PPT
  certificates for both word-level extractors.
* `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss1ForkGame_le_discreteLogGame`,
  `Cslib.Crypto.Protocols.Signcryption.succProbability_sdss2ForkGame_le_discreteLogGame`: concrete
  discrete-log upper bounds for `sdss1ForkGame` and `sdss2ForkGame`.
* `Cslib.Crypto.Protocols.Signcryption.DiscreteLog.negligible_sdss1ForkGame`,
  `Cslib.Crypto.Protocols.Signcryption.DiscreteLog.negligible_sdss2ForkGame`: asymptotic two-fork
  extraction steps under `PrimeOrderGroupFamily.DiscreteLog`.

## References

* Y. Zheng, *Digital Signcryption or How to Achieve Cost(Signature & Encryption) ≪ Cost(Signature)
  + Cost(Encryption)*, CRYPTO 1997.
-/

public section

namespace Cslib.Crypto.Protocols.Signcryption

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level two-fork transcripts and extractors -/

/-- Word-level two-fork transcript `(r₁, s₁, r₂, s₂)` output by a signcryption two-fork adversary,
with each scalar represented as a natural number read modulo the prime group order. -/
@[ext] structure ForkTranscriptWord where
  /-- First commitment hash scalar `r₁` (read modulo `q`). -/
  r₁ : ℕ
  /-- First signature scalar `s₁` (read modulo `q`). -/
  s₁ : ℕ
  /-- Second commitment hash scalar `r₂` (read modulo `q`). -/
  r₂ : ℕ
  /-- Second signature scalar `s₂` (read modulo `q`). -/
  s₂ : ℕ

/-- Canonical framed binary encoding of `ForkTranscriptWord`: `r₁`, `s₁`, `r₂` framed in binary,
followed by `s₂` in binary. -/
enc_structure encForkTranscriptWord : ForkTranscriptWord where
  r₁ : encNat, s₁ : encNat, r₂ : encNat, s₂ : encNat

/-- Reduce a `ForkTranscriptWord` modulo `q` to a typed `ForkTranscript q`. -/
@[expose] def ForkTranscriptWord.toForkTranscript (q : ℕ) (tr : ForkTranscriptWord) :
    ForkTranscript q :=
  ⟨(tr.r₁ : ZMod q), (tr.s₁ : ZMod q), (tr.r₂ : ZMod q), (tr.s₂ : ZMod q)⟩

/-- Explicit uniform strict-PPT discrete-logarithm extractor induced by a word-level `SDSS1`
two-fork adversary `A`: delegates extraction modulo `F.order input.1` to `sdss1ExtractDLAdversary`
and encodes the canonical `ZMod (F.order input.1)` representative in binary via `encNat`. -/
@[expose] def sdss1ExtractDLAdversaryWord (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  (fun x : ZMod (F.order input.1) => encNat x.val) <$>
    sdss1ExtractDLAdversary
      (fun y => ForkTranscriptWord.toForkTranscript (F.order input.1) <$> A n (input.1, y))
      input.2

/-- Explicit uniform strict-PPT discrete-logarithm extractor induced by a word-level `SDSS2`
two-fork adversary `A`: delegates extraction modulo `F.order input.1` to `sdss2ExtractDLAdversary`
and encodes the canonical `ZMod (F.order input.1)` representative in binary via `encNat`. -/
@[expose] def sdss2ExtractDLAdversaryWord (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  (fun x : ZMod (F.order input.1) => encNat x.val) <$>
    sdss2ExtractDLAdversary
      (fun y => ForkTranscriptWord.toForkTranscript (F.order input.1) <$> A n (input.1, y))
      input.2

/-- `sdss1ExtractDLAdversaryWord F A` is uniform strict PPT whenever `A` is. -/
theorem isPPTOn_sdss1ExtractDLAdversaryWord {F : PrimeOrderGroupFamily}
    {A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord}
    (hA : IsPPTOn F.encDiscreteLogInput encForkTranscriptWord (fun input => A input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => sdss1ExtractDLAdversaryWord F A input.1 input.2) := by
  have himpl : IsPPTOn F.encDiscreteLogInput encBits (fun input => do
      let tr ← A input.1 input.2
      return encNat (PrimeOrderGroupFamily.extractNatOrZero (F.order input.2.1) tr.s₁
        (tr.s₂ * tr.r₂) tr.s₂ (tr.s₁ * tr.r₁))) := by
    realize_ppt
  refine himpl.congr fun ⟨n, d, y⟩ => ?_
  simp only [sdss1ExtractDLAdversaryWord, sdss1ExtractDLAdversary, map_bind, bind_map_left,
    map_pure, extractSK1, ForkTranscriptWord.toForkTranscript,
    PrimeOrderGroupFamily.extractNatOrZero_eq_val, Nat.cast_mul]

/-- `sdss2ExtractDLAdversaryWord F A` is uniform strict PPT whenever `A` is. -/
theorem isPPTOn_sdss2ExtractDLAdversaryWord {F : PrimeOrderGroupFamily}
    {A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord}
    (hA : IsPPTOn F.encDiscreteLogInput encForkTranscriptWord (fun input => A input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => sdss2ExtractDLAdversaryWord F A input.1 input.2) := by
  have himpl : IsPPTOn F.encDiscreteLogInput encBits (fun input => do
      let tr ← A input.1 input.2
      return encNat (PrimeOrderGroupFamily.extractNatOrZero (F.order input.2.1) (tr.s₁ * tr.r₁)
        tr.s₂ (tr.s₂ * tr.r₂) tr.s₁)) := by
    realize_ppt
  refine himpl.congr fun ⟨n, d, y⟩ => ?_
  simp only [sdss2ExtractDLAdversaryWord, sdss2ExtractDLAdversary, map_bind, bind_map_left,
    map_pure, extractSK2, ForkTranscriptWord.toForkTranscript,
    PrimeOrderGroupFamily.extractNatOrZero_eq_val, Nat.cast_mul]

/-! ### Link to the fixed-group typed extractors -/

/-- The fixed-group `ForkTranscript` adversary view of a word-level two-fork adversary `A` at
security parameter `n` and group description `d`. -/
private noncomputable def typedForkAdversary (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord) (n : ℕ) (d : F.Desc)
    (yA : F.Carrier d) : ProbComp (ForkTranscript (F.order d)) := do
  let tr ← A n (d, F.encode d yA)
  return tr.toForkTranscript (F.order d)

/-- **The certified `SDSS1` word extractor runs `sdss1ExtractDLAdversary`.** For every prime-order
group family `F`, word adversary `A`, parameter `n`, group description `d`, and challenge element
`yA : F.Carrier d`, the induced fixed-group discrete-log adversary agrees as a program with
`sdss1ExtractDLAdversary (typedForkAdversary F A n d) yA`. -/
private theorem discreteLogAdversary_sdss1ExtractDLAdversaryWord_eq
    (F : PrimeOrderGroupFamily) (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord)
    (n : ℕ) (d : F.Desc) (yA : F.Carrier d) :
    F.discreteLogAdversary (sdss1ExtractDLAdversaryWord F A) n d yA =
      sdss1ExtractDLAdversary (typedForkAdversary F A n d) yA := by
  simp only [PrimeOrderGroupFamily.discreteLogAdversary, sdss1ExtractDLAdversaryWord,
    sdss1ExtractDLAdversary, typedForkAdversary, map_bind, bind_map_left, map_pure, bind_assoc,
    pure_bind, ofBits_encNat, ZMod.natCast_zmod_val]

/-- **The certified `SDSS2` word extractor runs `sdss2ExtractDLAdversary`.** For every prime-order
group family `F`, word adversary `A`, parameter `n`, group description `d`, and challenge element
`yA : F.Carrier d`, the induced fixed-group discrete-log adversary agrees as a program with
`sdss2ExtractDLAdversary (typedForkAdversary F A n d) yA`. -/
private theorem discreteLogAdversary_sdss2ExtractDLAdversaryWord_eq
    (F : PrimeOrderGroupFamily) (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord)
    (n : ℕ) (d : F.Desc) (yA : F.Carrier d) :
    F.discreteLogAdversary (sdss2ExtractDLAdversaryWord F A) n d yA =
      sdss2ExtractDLAdversary (typedForkAdversary F A n d) yA := by
  simp only [PrimeOrderGroupFamily.discreteLogAdversary, sdss2ExtractDLAdversaryWord,
    sdss2ExtractDLAdversary, typedForkAdversary, map_bind, bind_map_left, map_pure, bind_assoc,
    pure_bind, ofBits_encNat, ZMod.natCast_zmod_val]

/-! ### Word-level two-fork games and asymptotic DLog security steps -/

/-- Word-level `SDSS1` two-fork key-recovery game over `F` and `setup`: draw `d ← setup n` and
uniform sender secret `x ← ZMod (F.order d)`, give `A` the parameters `d` and encoded public key
`F.encode d (x • F.generator d)`, and accept when `A` outputs a same-key transcript pair with
`s₁ ≠ s₂` modulo `F.order d`. -/
@[expose] noncomputable def sdss1ForkGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (xB : ∀ d : F.Desc, ZMod (F.order d))
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let x ← $ᵗ ZMod (F.order d)
    let tr ← A n (d, F.encode d (x • F.generator d))
    let t := tr.toForkTranscript (F.order d)
    return decide
      (recoverKey1 (F.generator d) (x • F.generator d) (xB d) t.r₁ t.s₁ =
          recoverKey1 (F.generator d) (x • F.generator d) (xB d) t.r₂ t.s₂ ∧
        t.s₁ ≠ t.s₂)

/-- Word-level `SDSS2` two-fork key-recovery game over `F` and `setup`: draw `d ← setup n` and
uniform sender secret `x ← ZMod (F.order d)`, give `A` the parameters `d` and encoded public key
`F.encode d (x • F.generator d)`, and accept when `A` outputs a same-key transcript pair with
`s₁ * r₁ ≠ s₂ * r₂` modulo `F.order d`. -/
@[expose] noncomputable def sdss2ForkGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (xB : ∀ d : F.Desc, ZMod (F.order d))
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let x ← $ᵗ ZMod (F.order d)
    let tr ← A n (d, F.encode d (x • F.generator d))
    let t := tr.toForkTranscript (F.order d)
    return decide
      (recoverKey2 (F.generator d) (x • F.generator d) (xB d) t.r₁ t.s₁ =
          recoverKey2 (F.generator d) (x • F.generator d) (xB d) t.r₂ t.s₂ ∧
        t.s₁ * t.r₁ ≠ t.s₂ * t.r₂)

private theorem succProbability_withSetup_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (exp : F.Desc → Experiment)
    (D : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ)
    (hstep : ∀ d ∈ (setup n).support,
      Experiment.succProbability (exp d) ≤
        dlAdvantage (F.order d) (F.generator d) (F.discreteLogAdversary D n d)) :
    Game.succProbability (Game.withSetup (setup n) exp) ≤
      Game.succProbability (F.discreteLogGame setup D n) := by
  rw [F.discreteLogGame_eq]
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun d hd => ?_)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (hstep d hd)

/-- Concrete `SDSS1` word-level two-fork bound: when every recipient secret key `xB d` in the
support of `setup n` is nonzero, `sdss1ForkGame` succeeds with probability at most the discrete-log
success probability of `sdss1ExtractDLAdversaryWord F A`. -/
theorem succProbability_sdss1ForkGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (xB : ∀ d : F.Desc, ZMod (F.order d))
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord) (n : ℕ)
    (hxB : ∀ d ∈ (setup n).support, xB d ≠ 0) :
    Game.succProbability (sdss1ForkGame F setup xB A n) ≤
      Game.succProbability (F.discreteLogGame setup (sdss1ExtractDLAdversaryWord F A) n) := by
  refine succProbability_withSetup_le_discreteLogGame F setup _ _ n fun d hd => ?_
  have hexp : (do
      let x ← $ᵗ ZMod (F.order d)
      let tr ← A n (d, F.encode d (x • F.generator d))
      let t := tr.toForkTranscript (F.order d)
      return decide
        (recoverKey1 (F.generator d) (x • F.generator d) (xB d) t.r₁ t.s₁ =
            recoverKey1 (F.generator d) (x • F.generator d) (xB d) t.r₂ t.s₂ ∧
          t.s₁ ≠ t.s₂)) =
      sdss1ForkExperiment (F.generator d) (xB d) (typedForkAdversary F A n d) := by
    simp only [sdss1ForkExperiment_eq, typedForkAdversary, bind_assoc, pure_bind,
      F.generator_ne_zero d, ne_eq, not_false_eq_true, true_and]
  rw [hexp, show F.discreteLogAdversary (sdss1ExtractDLAdversaryWord F A) n d =
    sdss1ExtractDLAdversary (typedForkAdversary F A n d) from
      funext (discreteLogAdversary_sdss1ExtractDLAdversaryWord_eq F A n d)]
  exact succProbability_sdss1ForkExperiment_le (F.generator d) (xB d) (hxB d hd)
    (typedForkAdversary F A n d)

/-- Concrete `SDSS2` word-level two-fork bound: when every recipient secret key `xB d` in the
support of `setup n` is nonzero, `sdss2ForkGame` succeeds with probability at most the discrete-log
success probability of `sdss2ExtractDLAdversaryWord F A`. -/
theorem succProbability_sdss2ForkGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (xB : ∀ d : F.Desc, ZMod (F.order d))
    (A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord) (n : ℕ)
    (hxB : ∀ d ∈ (setup n).support, xB d ≠ 0) :
    Game.succProbability (sdss2ForkGame F setup xB A n) ≤
      Game.succProbability (F.discreteLogGame setup (sdss2ExtractDLAdversaryWord F A) n) := by
  refine succProbability_withSetup_le_discreteLogGame F setup _ _ n fun d hd => ?_
  have hexp : (do
      let x ← $ᵗ ZMod (F.order d)
      let tr ← A n (d, F.encode d (x • F.generator d))
      let t := tr.toForkTranscript (F.order d)
      return decide
        (recoverKey2 (F.generator d) (x • F.generator d) (xB d) t.r₁ t.s₁ =
            recoverKey2 (F.generator d) (x • F.generator d) (xB d) t.r₂ t.s₂ ∧
          t.s₁ * t.r₁ ≠ t.s₂ * t.r₂)) =
      sdss2ForkExperiment (F.generator d) (xB d) (typedForkAdversary F A n d) := by
    simp only [sdss2ForkExperiment_eq, typedForkAdversary, bind_assoc, pure_bind,
      F.generator_ne_zero d, ne_eq, not_false_eq_true, true_and]
  rw [hexp, show F.discreteLogAdversary (sdss2ExtractDLAdversaryWord F A) n d =
    sdss2ExtractDLAdversary (typedForkAdversary F A n d) from
      funext (discreteLogAdversary_sdss2ExtractDLAdversaryWord_eq F A n d)]
  exact succProbability_sdss2ForkExperiment_le (F.generator d) (xB d) (hxB d hd)
    (typedForkAdversary F A n d)

/-- **Step toward Zheng `SDSS1` unforgeability under `PrimeOrderGroupFamily.DiscreteLog`**
(two-fork extraction step after Zheng, CRYPTO 1997; random-oracle rewinding, full adaptive
EUF-CMA / IND-CCA2 games, and primary-source theorem-level registration remain tracked in `#5293`):
if `F.DiscreteLog setup` holds and every recipient secret key `xB d` in the support of `setup n` is
eventually nonzero, then every uniform strict-PPT two-fork adversary `A` wins `sdss1ForkGame` with
negligible probability. -/
theorem DiscreteLog.negligible_sdss1ForkGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {xB : ∀ d : F.Desc, ZMod (F.order d)}
    (hxB : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, xB d ≠ 0)
    {A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord}
    (hA : IsPPTOn F.encDiscreteLogInput encForkTranscriptWord (fun input => A input.1 input.2)) :
    Negligible fun n => Game.succProbability (sdss1ForkGame F setup xB A n) := by
  have _ := hDL (sdss1ExtractDLAdversaryWord F A) (isPPTOn_sdss1ExtractDLAdversaryWord hA)
  negligible eventually hxB.mono fun n hn =>
    succProbability_sdss1ForkGame_le_discreteLogGame F setup xB A n hn

/-- **Step toward Zheng `SDSS2` unforgeability under `PrimeOrderGroupFamily.DiscreteLog`**
(two-fork extraction step after Zheng, CRYPTO 1997; random-oracle rewinding, full adaptive
EUF-CMA / IND-CCA2 games, and primary-source theorem-level registration remain tracked in `#5293`):
if `F.DiscreteLog setup` holds and every recipient secret key `xB d` in the support of `setup n` is
eventually nonzero, then every uniform strict-PPT two-fork adversary `A` wins `sdss2ForkGame` with
negligible probability. -/
theorem DiscreteLog.negligible_sdss2ForkGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {xB : ∀ d : F.Desc, ZMod (F.order d)}
    (hxB : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, xB d ≠ 0)
    {A : ℕ → F.Desc × List Bool → ProbComp ForkTranscriptWord}
    (hA : IsPPTOn F.encDiscreteLogInput encForkTranscriptWord (fun input => A input.1 input.2)) :
    Negligible fun n => Game.succProbability (sdss2ForkGame F setup xB A n) := by
  have _ := hDL (sdss2ExtractDLAdversaryWord F A) (isPPTOn_sdss2ExtractDLAdversaryWord hA)
  negligible eventually hxB.mono fun n hn =>
    succProbability_sdss2ForkGame_le_discreteLogGame F setup xB A n hn

end Cslib.Crypto.Protocols.Signcryption
