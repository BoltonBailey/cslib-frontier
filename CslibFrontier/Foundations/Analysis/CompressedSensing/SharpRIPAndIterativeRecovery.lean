/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.CaiZhang
public import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.DaviesGribonval
public import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.IterativeRecovery
public import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.RestrictedAdjoint
public import CslibFrontier.Init

/-!
# Sharp `1 / √2` RIP Theorem, Exact `1 / √2` Counterexamples, IHT, and CoSaMP

Umbrella module re-exporting the strictly zero-`Complex` (`assert_not_exists Complex`) resolution of
the sharp `δ_{2s} = 1 / √2` Restricted Isometry Property (RIP) threshold and greedy iterative sparse
recovery on `Fin N → ℝ`:

1. `RestrictedAdjoint`: RIP monotonicity (`HasRIP.mono`), off-diagonal restricted-adjoint
   contraction (`HasRIP.restricted_adj_sub_le`), and adjoint noise amplification
   (`HasRIP.restricted_adj_noise_le`) ([FoucartRauhut2013]).
2. `CaiZhang`: sparse polytope convex decomposition (`exists_sparse_polytope_convex_comb`;
   [CaiZhang2014], Lemma 1.1) and sharp `δ_{2s} < 1 / √2` `ℓ₂`-robust NSP
   (`cai_zhang_rip_robustNSP`) via skew polarization at `c = √2 - 1`, yielding exact uniform Basis
   Pursuit recovery (`cai_zhang_exact_basisPursuit`), the noiseless `t = 2` case of
   [CaiZhang2014], Theorem 2.1, and instance-optimal stable/noisy `ℓ₂` and `ℓ₁` recovery
   (`cai_zhang_noisy_basisPursuit_l2`). The noisy result is after that theorem and is not its
   `t = 2` case: it has the same threshold but different error constants, and only the `ℓ₂`
   constraint with radius equal to the noise bound.
3. `DaviesGribonval`: explicit `(4s - 1) × (4s)` Helmert-coupled matrices
   (`daviesGribonvalMatrix`, `daviesGribonvalShifted`) demonstrating non-unique Basis Pursuit
   recovery at exact `δ_{2s} = 1 / √2` (`daviesGribonvalMatrix_sharp_failure`) and strict `ℓ₁`-norm
   failure at `δ_{2s} ≤ 1 / √2 + ε` for every `s ≥ 1` and `ε > 0`
   (`daviesGribonvalPerturbed_strict_failure`) ([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).
4. `IterativeRecovery`: noncomputable specifications (`hardThreshold`, `ihtStep`, `ihtIter`,
   `cosampStep`, `cosampIter`) with explicit geometric contraction for strictly `s`-sparse signals
   under `δ_{3s} < 1 / 2` (`ihtIter_contraction`; [BlumensathDavies2009], [FoucartRauhut2013]) and
   `2 δ_{4s}² + 3 δ_{4s} < 1` (`cosampIter_contraction`; [NeedellTropp2009], [FoucartRauhut2013]).

## Design notes

* `hardThreshold`, `ihtStep`, `ihtIter`, `cosampStep`, and `cosampIter` are `noncomputable`
  mathematical specifications over `ℝ` built on `topSupport` and `leastSquaresOnSupport`, not
  executable algorithms or runtime bounds.
* `ihtIter_contraction` and `cosampIter_contraction` establish explicit finite-step contraction
  bounds for strictly `s`-sparse target signals under bounded additive measurement noise (rather
  than compressible signals with an additional tail error term `σ_s(x)₁`). The RIP thresholds
  `δ_{3s} < 1 / 2` and `2 δ_{4s}² + 3 δ_{4s} < 1` strictly improve on the original constants in
  [BlumensathDavies2009] and [NeedellTropp2009].

## Main definitions

* `Cslib.CompressedSensing.caiZhangRho`, `Cslib.CompressedSensing.caiZhangTau`: explicit
  `ℓ₂`-robust NSP contraction and stability parameters for `δ < 1 / √2`.
* `Cslib.CompressedSensing.daviesGribonvalShifted`,
  `Cslib.CompressedSensing.daviesGribonvalMatrix`: `(4s - 1) × (4s)` Helmert-coupled
  counterexample matrices.
* `Cslib.CompressedSensing.hardThreshold`, `Cslib.CompressedSensing.ihtStep`,
  `Cslib.CompressedSensing.ihtIter`: hard thresholding and `IHT` iteration specification.
* `Cslib.CompressedSensing.cosampStep`, `Cslib.CompressedSensing.cosampIter`,
  `Cslib.CompressedSensing.cosampRho`, `Cslib.CompressedSensing.cosampNoiseStep`: `CoSaMP`
  iteration specification and contraction/noise parameters.

## Main results

* `Cslib.CompressedSensing.HasRIP.mono`, `Cslib.CompressedSensing.HasRIP.restricted_adj_sub_le`,
  `Cslib.CompressedSensing.HasRIP.restricted_adj_noise_le`: RIP monotonicity and restricted-adjoint
  perturbation/noise bounds ([FoucartRauhut2013]).
* `Cslib.CompressedSensing.exists_sparse_polytope_convex_comb`: sparse polytope decomposition
  ([CaiZhang2014], Lemma 1.1).
* `Cslib.CompressedSensing.cai_zhang_rip_robustNSP`,
  `Cslib.CompressedSensing.cai_zhang_exact_basisPursuit`: sharp `δ_{2s} < 1 / √2` robust NSP, and
  the exact Basis Pursuit recovery it implies ([CaiZhang2014], Theorem 2.1, noiseless, `t = 2`).
* `Cslib.CompressedSensing.cai_zhang_noisy_basisPursuit_l2`: stable and noisy Basis Pursuit
  recovery for `δ_{2s} < 1 / √2`, after [CaiZhang2014], Theorem 2.1, with different error constants.
* `Cslib.CompressedSensing.daviesGribonvalMatrix_sharp_failure`,
  `Cslib.CompressedSensing.daviesGribonvalPerturbed_strict_failure`: exact `1 / √2` and
  `1 / √2 + ε` sharpness counterexamples ([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).
* `Cslib.CompressedSensing.ihtIter_contraction`: `IHT` finite-step geometric contraction for
  strictly `s`-sparse signals under `δ_{3s} < 1 / 2` ([BlumensathDavies2009], [FoucartRauhut2013]).
* `Cslib.CompressedSensing.cosampIter_contraction`: `CoSaMP` finite-step geometric contraction for
  strictly `s`-sparse signals under `2 δ_{4s}² + 3 δ_{4s} < 1` ([NeedellTropp2009],
  [FoucartRauhut2013]).

## References

* [BlumensathDavies2009]
* [CaiZhang2014]
* [DaviesGribonval2009]
* [FoucartRauhut2013]
* [NeedellTropp2009]
-/

assert_not_exists Complex
