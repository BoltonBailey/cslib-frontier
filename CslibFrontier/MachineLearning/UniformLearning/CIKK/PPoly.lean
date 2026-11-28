/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Learner
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.AmpGeneratorDeMorgan

/-!
# Per-length query-count step toward the CIKK learner for De Morgan circuits

This module formalizes a per-length query-count step toward
[Carmosino et al., Theorem 5.1, p. 10:19][CarmosinoImpagliazzoKabanetsKolokolova2016] for `p = 2`
and fan-in-two De Morgan circuits of bounded size, not Theorem 5.1 itself: `cikkLearner` is
noncomputable with no running-time certificate, and deriving its slice hypotheses from
`NaturalProof.IsNatural` and `IsUseful` is not done here. Running-time certification
(`IsOraclePPTOn`) and odd `p` remain open on
[#798](https://github.com/cslib-community/cslib-frontier/issues/798), and the abstract
property-to-learner form of Theorem 5.1 remains open on
[#4635](https://github.com/cslib-community/cslib-frontier/issues/4635).

Every function `g_z` of the generator on the amplified target has De Morgan circuit complexity at
most `cikkPPolyBound n ℓ e g s` when the target has complexity at most `s`
(`Cslib.Crypto.PRG.NisanWigderson.complexity_generator_glAmp_le`, with `k = cikkK e g`). So a test
that accepts at least a `2 ^ (ℓ + 1 - g)` fraction of the functions on `ℓ` bits, all of complexity
above that bound, rejects every `g_z`. The CIKK learner with that test then learns the functions on
`n` bits of complexity at most `s`, with error `2^{-e}` and confidence `1 - 2^{-h}`
(`Cslib.MachineLearning.UniformLearning.learns_cikkLearner_of_lt_complexity`).

The bound is named so that statements built on it, such as the choice of `ℓ` from a natural
property, do not change when it is tightened; `cikkPPolyBound_def` unfolds it. Its constants are
this library's and are not tight. The form for constant-depth bases containing AC⁰[2] is
`CslibFrontier.MachineLearning.UniformLearning.CIKK.DenseTest`.

Gaps relative to Theorem 5.1 (tracked on
[#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
[#4635](https://github.com/cslib-community/cslib-frontier/issues/4635)):
* **Per-length form.** The set `D` is one slice of a property, and the usefulness hypothesis is
  stated at the bound at that length. Deriving it from
  `Cslib.Circuits.Boolean.NaturalProof.IsUseful` and choosing `ℓ` and `g` is not done here.
* **Density.** `D` may have any density at least `2 ^ (ℓ + 1 - g)`, where Theorem 5.1 assumes
  largeness `1 / 5`, as for `learns_cikkLearner`.
* **Size only.** The target class is bounded by De Morgan circuit size, with no depth bound, and
  Theorem 5.1's class `Λ` is replaced by this one class.
* **Queries, not time.** The learner's query count is certified
  (`Cslib.MachineLearning.UniformLearning.queriesAtMost_cikkLearner_two_pow`); its running time is
  not.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.cikkPPolyBound`: the De Morgan circuit size bound on the
  generator's functions.

## Main results

* `Cslib.MachineLearning.UniformLearning.learns_cikkLearner_of_lt_complexity`: per-length
  query-model step toward Theorem 5.1 for De Morgan circuits of complexity at most `s`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.1 (p. 10:19)][CarmosinoImpagliazzoKabanetsKolokolova2016]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

/-- The De Morgan circuit size `280 (ℓ + k s + 6 (k n + k)² + 3 + 1) ^ 3`, with
`k = cikkK e g`, that bounds every function of the CIKK generator on `ℓ` bits for a target on `n`
bits of De Morgan circuit complexity at most `s`
(`Cslib.Crypto.PRG.NisanWigderson.complexity_generator_glAmp_le`). -/
def cikkPPolyBound (n ℓ e g s : ℕ) : ℕ :=
  280 * (ℓ + (cikkK e g * s + 6 * (cikkK e g * n + cikkK e g) ^ 2 + 3) + 1) ^ 3

/-- `cikkPPolyBound` unfolded. -/
theorem cikkPPolyBound_def (n ℓ e g s : ℕ) :
    cikkPPolyBound n ℓ e g s =
      280 * (ℓ + (cikkK e g * s + 6 * (cikkK e g * n + cikkK e g) ^ 2 + 3) + 1) ^ 3 := by
  rw [cikkPPolyBound]

/-- A per-length query-model step toward
[Carmosino et al., Theorem 5.1, p. 10:19][CarmosinoImpagliazzoKabanetsKolokolova2016] for `p = 2`
and fan-in-two De Morgan circuits, not Theorem 5.1 itself. Suppose `D` holds at least
`2 ^ (2 ^ ℓ + ℓ + 1 - g)` functions on `ℓ` bits, each of De Morgan circuit complexity above
`cikkPPolyBound n ℓ e g s`. Then the noncomputable `cikkLearner` with test `truthTableTest D`
learns the functions on `n` bits of De Morgan circuit complexity at most `s`, with error `2^{-e}`
and confidence `1 - 2^{-h}`. Only queries are certified, not running time; the abstract
property-to-learner form and runtime certificate stay open on
[#4635](https://github.com/cslib-community/cslib-frontier/issues/4635) and
[#798](https://github.com/cslib-community/cslib-frontier/issues/798). -/
theorem learns_cikkLearner_of_lt_complexity {n ℓ : ℕ} (s e g h : ℕ) {D : Set (BooleanFunction ℓ)}
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * D.ncard)
    (huse : ∀ F ∈ D, cikkPPolyBound n ℓ e g s < complexity interpretation (single F)) :
    (cikkLearner n ℓ e g h (truthTableTest D)).Learns (cikkSeed n ℓ e g h)
      {f | complexity interpretation (single f) ≤ s} (1 / 2 ^ e) (1 / 2 ^ h) := by
  refine learns_cikkLearner e g h (by rwa [card_filter_truthTableTest]) ?_
  intro f hf z
  rw [Bool.eq_false_iff, ne_eq, truthTableTest_eq_true_iff]
  exact fun hmem => (huse _ hmem).not_ge (complexity_generator_glAmp_le hf (cikkK e g) ℓ z)

end Cslib.MachineLearning.UniformLearning
