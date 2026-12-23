/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG
public import CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG

/-!
# Low-Degree Polynomial Hitting Set Generators with Almost Optimal Density

generators (formalization after [Yankovitz2026]; exact locator not verified offline):

* `CslibFrontier/Probability/Fooling/LowDegreeHSG/F2HSG.lean`: algebraic `𝔽₂`-polynomial HSG on
  `Cslib.BitString.lowDegree (ZMod 2) (Fin n) d` (`Cslib.BitString.linearCombGen_density_ge`,
  `Cslib.BitString.f2LowDegreeHSG`, `Cslib.BitString.f2LowDegreeHSG_density_ge`) with seed length
  `O((d + t) * log n)` and density `(1 - 2 ^ (-t)) * 2 ^ (-d)`, together with the matching
  `2 ^ (-d)` optimality barrier (`Cslib.BitString.exists_lowDegree_density_le`) and reusable
  adaptive degree-reduction supermartingale (`Cslib.BitString.prob_pos_iterState_le`).
* `CslibFrontier/Probability/Fooling/LowDegreeHSG/LargeFieldHSG.lean`: elementary large-field HSG
  (no algebraic-geometry codes) over every finite field `F` with `d < Fintype.card F`
  (`Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG_density_ge`), hitting every nonzero
  `P : MvPolynomial (Fin n) F` of total degree `≤ d` with density
  `(1 - 2 ^ (-t)) * (1 - d / |F|)` (approaching the Schwartz–Zippel barrier `1 - d / |F|` as
  `t → ∞`, with seed length scaling as `Θ(((d + t) / (1 - d / |F|)) * log_{|F|} n)`), bridging
  directly to `Cslib.Circuits.Arithmetic.IsHittingSet`
  (`Cslib.Circuits.Arithmetic.largeFieldLowDegreeHittingSet`,
  `Cslib.Circuits.Arithmetic.card_largeFieldLowDegreeHittingSet_le`,
  `Cslib.Circuits.Arithmetic.isHittingSet_largeFieldLowDegreeHittingSet`) with polynomial-in-`n`
  cardinality strictly beating both `(d + 1) ^ n` and `|F| ^ n`
  (`Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow`), together with the
  `1 - d / |F|` optimality barrier (`Cslib.Circuits.Arithmetic.exists_largeField_density_le`).

## Source → Lean mapping and scope

Formalization after [Yankovitz2026]; exact locator not verified offline (only the public
ECCC TR26-267 abstract was consulted; primary PDF text was not inspected, so `register_result`
registration is deferred):

* `𝔽₂` low-degree HSG with density `(1 - 2 ^ (-t)) * 2 ^ (-d)` and seed `O((d + t) log n)` →
  `Cslib.BitString.linearCombGen`, `Cslib.BitString.linearCombGen_density_ge`,
  `Cslib.BitString.f2HSGSeedLen`, `Cslib.BitString.f2LowDegreeHSG`,
  `Cslib.BitString.f2LowDegreeHSG_density_ge`, `Cslib.BitString.exists_f2_lowDegree_hitting_point`,
  with optimality barrier `Cslib.BitString.exists_lowDegree_density_le`.
* Elementary large-field (`d < |F|`) HSG with density `(1 - 2 ^ (-t)) * (1 - d / |F|)` and
  polynomial-in-`n` hitting-set size → `Cslib.Circuits.Arithmetic.largeFieldLinearGen`,
  `Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge`,
  `Cslib.Circuits.Arithmetic.largeFieldSeedExp`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG_density_ge`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHittingSet`,
  `Cslib.Circuits.Arithmetic.card_largeFieldLowDegreeHittingSet_le`,
  `Cslib.Circuits.Arithmetic.isHittingSet_largeFieldLowDegreeHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow`, with optimality barrier
  `Cslib.Circuits.Arithmetic.exists_largeField_density_le`.
* **Scope limits:** `linearCombGen` and `f2LowDegreeHSG` are concrete computable maps (no
  noncomputable `Fintype.equivOfCardEq` in `f2LowDegreeHSG`), and uniform multi-tape
  Turing-machine polynomial-time evaluation of `f2LowDegreeHSG` on unary `(n, d, t)` and arbitrary
  seed words is certified in `CslibFrontier/Computability/PolyTime/BitString/LowDegreeHSG.lean`
  (`Cslib.BitString.f2LowDegreeHSGWord`, `Cslib.BitString.f2LowDegreeHSGWord_eq_ofFn`,
  `Cslib.BitString.f2LowDegreeHSGWord_polyTime`). By contrast, `largeFieldLowDegreeHSG`
  instantiates `largeFieldLinearGen` as a `noncomputable` generator over
  `Fin (largeFieldSeedExp |F| n d t) → F` using finite-field existence and
  `Fintype.equivOfCardEq`; machine-level evaluation complexity of `LargeFieldHSG` is not yet
  certified.

## References

* [T. Yankovitz, *Hitting Set Generators for low-degree 𝔽₂-polynomials with almost optimal
  density*, ECCC TR26-267 (2026)][Yankovitz2026]
-/
