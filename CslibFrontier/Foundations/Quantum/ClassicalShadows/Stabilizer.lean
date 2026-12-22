/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ClassicalShadows
public import CslibFrontier.Foundations.Quantum.StabilizerProjective3Design

/-!
# Global Stabilizer-Ensemble Classical Shadows on `n` Qubits

This module instantiates the projective 3-design classical shadow norm, variance, and sample
complexity guarantees ([HuangKuengPreskill2020], Theorem 1 & Proposition 1, pp. 13, 24) with the
unconditional `n`-qubit stabilizer projective 3-design
`Cslib.Quantum.stabilizerStatesProjective3Design` ([KuengGross2015], Corollary 1(2), p. 2).
Because the multi-qubit Clifford group generates an exact
unitary 3-design whose orbits cover stabilizer states as a projective 3-design, randomized
stabilizer shadow tomography estimates `M` Hermitian observables with Hilbert–Schmidt bound `B`
to additive error `ε` using `≤ 252 * B * log(M / δ) / ε ^ 2` copies of `ρ`, completely
independent of the qubit count `n`.

## Main results

* `Cslib.Quantum.stabilizerShadow_shadowNormSq_le`: stabilizer-ensemble shadow norm bound
  `‖tracelessPart O‖_shadow^2 ≤ 3 Tr(O₀²)` for all `n`-qubit Hermitian observables.
* `Cslib.Quantum.stabilizerShadow_var_le`: single-shot variance bound `≤ 3 Tr(O₀²)` for
  `stabilizerStatesProjective3Design n`.
* `Cslib.Quantum.stabilizerShadow_sampleComplexity`: `n`-independent simultaneous sample
  complexity bound `252 * B * Real.log (M / δ) / ε ^ 2` for `n`-qubit stabilizer classical shadows.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
* [R. Kueng and D. Gross, *Qubit stabilizer states are complex projective
  3-designs*][KuengGross2015].
-/

set_option autoImplicit false

namespace Cslib.Quantum

open Cslib.Probability

public section

/-- Stabilizer-ensemble shadow norm bound ([HuangKuengPreskill2020], Proposition 1, Eq. (S39),
p. 24; [KuengGross2015], Corollary 1(2), p. 2):
`‖tracelessPart O‖_shadow^2 ≤ 3 Tr((tracelessPart O)²)` for every `n`-qubit Hermitian observable
`O`. -/
theorem stabilizerShadow_shadowNormSq_le (n : ℕ)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : O.IsHermitian) :
    (stabilizerStatesProjective3Design n).shadowNormSq (tracelessPart O) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re :=
  (stabilizerStatesProjective3Design n).shadowNormSq_tracelessPart_le hO

/-- Single-shot variance bound `≤ 3 Tr((tracelessPart O)²)` for `n`-qubit stabilizer-ensemble
classical shadows ([HuangKuengPreskill2020], Proposition 1, p. 24). -/
theorem stabilizerShadow_var_le (n : ℕ)
    {ρ O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (hO : O.IsHermitian) :
    (∑ L : UnitStabilizerLabel n,
        (stabilizerStatesProjective3Design n).toPOVM.densityProb ρ L *
          ((O * (stabilizerStatesProjective3Design n).snapshot L).trace.re -
            (O * ρ).trace.re) ^ 2) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re :=
  (stabilizerStatesProjective3Design n).variance_estimator_le hρ hO

/-- **Global Stabilizer / Clifford Classical Shadows Sample Complexity** ([HuangKuengPreskill2020],
Theorem 1 & Proposition 1, pp. 13, 24; [KuengGross2015], Corollary 1(2), p. 2):
for any `n`-qubit state `ρ` and any `M` Hermitian observables `O m` with
`Tr((tracelessPart (O m))²) ≤ B`, median-of-means estimation over the `n`-qubit stabilizer
projective 3-design simultaneously predicts all `M` expectations within additive error `ε` with
failure probability `≤ δ` using at most `252 * B * Real.log (M / δ) / ε ^ 2` copies of `ρ`
(independent of qubit count `n`). -/
theorem stabilizerShadow_sampleComplexity (n : ℕ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {M : ℕ} (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hO : ∀ m : Fin M, (O m).IsHermitian)
    {B ε δ : ℝ} (hB : ∀ m : Fin M, (tracelessPart (O m) * tracelessPart (O m)).trace.re ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (hregB : ε ^ 2 ≤ 3 * B) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF ((stabilizerStatesProjective3Design n).toPOVM.measureDensity ρ hρ)
        (shadowMedianRounds M δ) (shadowBatchSize (3 * B) ε)).toOuterMeasure
      {x | ∃ m : Fin M,
        ε < |medianOfMeans (fun L =>
            (O m * (stabilizerStatesProjective3Design n).snapshot L).trace.re) x -
          (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize (3 * B) ε : ℝ) ≤
        252 * B * Real.log ((M : ℝ) / δ) / ε ^ 2 :=
  projective3Design_sampleComplexity (stabilizerStatesProjective3Design n) ρ hρ O hO hB
    hε hδ hregB hMδ

end

end Cslib.Quantum
