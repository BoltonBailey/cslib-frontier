/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.MinEntropy.LeftoverHash
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Concrete Leftover Hash Lemma bounds for key derivation

Connects the two-universal Leftover Hash Lemma
(`CslibFrontier.Probability.MinEntropy.LeftoverHash`) to the key-derivation outputs
(`KeyDerivation.realOutput`, `KeyDerivation.idealOutput`) and concrete security predicate
`Game.IndistinguishableWithin` (`#4088`).

Specifically, this module packages a conditional weak-source sampler (`ExtractorSample`,
`extractorSample`) and states concrete `KeyDerivation` corollaries of
`IsTwoUniversal.leftover_hash_conditional_of_isSource` and
`IsTwoUniversal.leftover_hash_of_isSource_of_logb_le` over `n`-indexed type families (the
single-block `m = 1`, exact two-universal `α = 0` case after [BonehShoup2023], §8.10.4 and
[Vadhan2012], Ch. 6).

## Main definitions

* `Cslib.Crypto.KeyDerivation.ExtractorSample`: triple `(sideInfo, input, seed)` for a seeded
  extractor with public side information.
* `Cslib.Crypto.KeyDerivation.extractorSample`: joint `(sideInfo, input, seed)` law drawing
  `info ← side`, `x ← source info`, and independent `s ← seed`.

## Main results

* `Cslib.Crypto.KeyDerivation.advantage_extractorSample_le`: single-parameter `Game.advantage`
  bound for `extractorSample` under arbitrary distinguisher laws `Side × Seed → Output → PMF Bool`.
* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le`: concrete
  `Game.IndistinguishableWithin` corollaries of the Leftover Hash Lemma for `(k n, δ n)`-sources
  over `n`-indexed families.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.4 (pp. 334-335, single-block two-universal case).
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6.
-/

public section

namespace Cslib.Crypto.KeyDerivation

open Cslib Cslib.Probability
open Cslib.Probability.PMF
open scoped NNReal

section ExtractorKDF

/-- Sample record `(sideInfo, input, seed)` for a seeded extractor with public side
information. -/
structure ExtractorSample (Side Input Seed : Type) where
  /-- Public side information leaked about the conditional source. -/
  sideInfo : Side
  /-- Secret input drawn from the conditional source. -/
  input : Input
  /-- Independent public seed for the hash family. -/
  seed : Seed

/-- Joint `(sideInfo, input, seed)` secret distribution for a seeded two-universal extractor with
public side information: sample `info ← side`, conditional secret `x ← source info`, and an
independent public seed `s ← seed`. -/
@[expose] noncomputable def extractorSample {Side Input Seed : Type}
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed) :
    PMF (ExtractorSample Side Input Seed) :=
  side.bind fun info => (source info).bind fun x => seed.map fun s => ⟨info, x, s⟩

private theorem advantage_extractorSample_le_of_closeTo {Side Input Seed Output : Type}
    [Fintype Output] [Nonempty Output]
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed)
    (hash : Seed → Input → Output) (D : Side × Seed → Output → PMF Bool) {b : ℝ≥0}
    (hclose : CloseTo
      (side.bind fun info => (seededHash seed (source info) hash).map (info, ·))
      (side.bind fun info =>
        (seed.bind fun s => (uniformOfFintype Output).map (s, ·)).map (info, ·))
      b) :
    Game.advantage
      (realOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (fun p => hash p.seed p.input) D)
      (idealOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (uniformOfFintype Output) D) ≤ b := by
  have hreal :
      realOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (fun p => hash p.seed p.input) D =
      (side.bind fun info => (seededHash seed (source info) hash).map (info, ·)).bind
        fun ⟨info, s, y⟩ => D (info, s) y := by
    simp only [realOutput, extractorSample, seededHash_eq_bind, pmf_norm]
  have hideal :
      idealOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (uniformOfFintype Output) D =
      (side.bind fun info =>
        (seed.bind fun s => (uniformOfFintype Output).map (s, ·)).map (info, ·)).bind
        fun ⟨info, s, y⟩ => D (info, s) y := by
    simp only [idealOutput, extractorSample, pmf_norm, PMF.bind_const]
  rw [hreal, hideal]
  exact Game.advantage_bind_le_of_closeTo hclose _

/-- Single-parameter `KeyDerivation.realOutput`/`idealOutput` concrete advantage bound for
`extractorSample`: if every conditional distribution `(seed, hash seed x)` given
`info ∈ side.support` is within statistical distance `b` of `(seed, u)` for independent uniform
`u : Output`, then every (even computationally unbounded) distinguisher law
`D : Side × Seed → Output → PMF Bool` has advantage at most `b`. -/
theorem advantage_extractorSample_le {Side Input Seed Output : Type}
    [Fintype Seed] [Fintype Output] [Nonempty Output]
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed)
    (hash : Seed → Input → Output) (D : Side × Seed → Output → PMF Bool) (b : ℝ≥0)
    (hpoint : ∀ info ∈ side.support,
      dist (seededHash seed (source info) hash)
        (seed.bind fun s => (uniformOfFintype Output).map (s, ·)) ≤ b) :
    Game.advantage
      (realOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (fun p => hash p.seed p.input) D)
      (idealOutput (extractorSample side source seed) (fun p => (p.sideInfo, p.seed))
        (uniformOfFintype Output) D) ≤ b :=
  advantage_extractorSample_le_of_closeTo side source seed hash D
    (CloseTo.bind_right side fun info hinfo =>
      (closeTo_of_dist_le (hpoint info hinfo)).map (info, ·))

/-- Concrete `KeyDerivation` corollary of `IsTwoUniversal.leftover_hash_conditional_of_isSource`
over `n`-indexed type families (matching the single-block `m = 1`, exact two-universal `α = 0`
setting of [BonehShoup2023], §8.10.4, and [Vadhan2012], Ch. 6): hashing a conditional
`(k n, δ n)`-source with an independent two-universal family `hash n` yields unconditional concrete
`Game.IndistinguishableWithin` security against all distinguisher families
`D : ∀ n, Side n × Seed n → Output n → PMF Bool` with error
`δ n + Real.toNNReal (Real.sqrt (Fintype.card (Output n) * 2 ^ (-k n)) / 2)`. -/
theorem indistinguishableWithin_extractorKDF
    {Side Input Seed Output : ℕ → Type}
    [∀ n, Fintype (Input n)] [∀ n, Finite (Seed n)] [∀ n, Fintype (Output n)]
    [∀ n, Nonempty (Output n)]
    (side : ∀ n, PMF (Side n)) (source : ∀ n, Side n → PMF (Input n)) (seed : ∀ n, PMF (Seed n))
    (hash : ∀ n, Seed n → Input n → Output n) (hhash : ∀ n, IsTwoUniversal (seed n) (hash n))
    (k : ℕ → ℝ) (δ : ℕ → ℝ≥0)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) (k n) (δ n)) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n, Side n × Seed n → Output n → PMF Bool) n =>
        realOutput (extractorSample (side n) (source n) (seed n))
          (fun p => (p.sideInfo, p.seed)) (fun p => hash n p.seed p.input) (D n))
      (fun (D : ∀ n, Side n × Seed n → Output n → PMF Bool) n =>
        idealOutput (extractorSample (side n) (source n) (seed n))
          (fun p => (p.sideInfo, p.seed)) (uniformOfFintype (Output n)) (D n))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ =>
        δ n + Real.toNNReal (Real.sqrt ((Fintype.card (Output n) : ℝ) * 2 ^ (-k n)) / 2)) :=
  fun n _ D _ =>
    advantage_extractorSample_le_of_closeTo (side n) (source n) (seed n) (hash n) (D n)
      ((hhash n).leftover_hash_conditional_of_isSource (side n) (hsource n))

/-- Entropy-loss form of `indistinguishableWithin_extractorKDF`, a concrete `KeyDerivation`
corollary of `IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`: when every conditional source is
a `(k n, δ n)`-source with `log₂ |Output n| + 2 log₂ (η n)⁻¹ ≤ k n` and `0 < η n`, the
unconditional concrete advantage is at most `δ n + η n / 2`. -/
theorem indistinguishableWithin_extractorKDF_of_logb_le
    {Side Input Seed Output : ℕ → Type}
    [∀ n, Fintype (Input n)] [∀ n, Finite (Seed n)] [∀ n, Fintype (Output n)]
    [∀ n, Nonempty (Output n)]
    (side : ∀ n, PMF (Side n)) (source : ∀ n, Side n → PMF (Input n)) (seed : ∀ n, PMF (Seed n))
    (hash : ∀ n, Seed n → Input n → Output n) (hhash : ∀ n, IsTwoUniversal (seed n) (hash n))
    (k : ℕ → ℝ) (δ η : ℕ → ℝ≥0) (hη : ∀ n, 0 < η n)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) (k n) (δ n))
    (hk : ∀ n, Real.logb 2 (Fintype.card (Output n)) + 2 * Real.logb 2 (η n : ℝ)⁻¹ ≤ k n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n, Side n × Seed n → Output n → PMF Bool) n =>
        realOutput (extractorSample (side n) (source n) (seed n))
          (fun p => (p.sideInfo, p.seed)) (fun p => hash n p.seed p.input) (D n))
      (fun (D : ∀ n, Side n × Seed n → Output n → PMF Bool) n =>
        idealOutput (extractorSample (side n) (source n) (seed n))
          (fun p => (p.sideInfo, p.seed)) (uniformOfFintype (Output n)) (D n))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => δ n + η n / 2) := by
  intro n _ D _
  have := Fintype.ofFinite (Seed n)
  refine advantage_extractorSample_le (side n) (source n) (seed n) (hash n) (D n) _
    fun info hinfo => ?_
  push_cast
  exact (hhash n).leftover_hash_of_isSource_of_logb_le (hsource n info hinfo)
    (NNReal.coe_pos.mpr (hη n)) (hk n)

end ExtractorKDF

end Cslib.Crypto.KeyDerivation
