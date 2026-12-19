/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.CenteredTheta
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.FractionalIdealShapeLattice
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.IdealElementDecomposition
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceDualIdeal
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceIdealDuality
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitFundamentalDomain
import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitSlabIntegration

open Cslib.ForMathlib.NumberTheory.NumberFieldTheta

/-!
# Collected results: Hecke's number-field lattice theta series and Poisson transformation
-/

register_result "hecke-trace-ideal-lattice-duality" where
  title := "Trace-normalized fractional ideal lattice duality for arbitrary number fields"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§1 (pp. 80–82, reciprocal ideal lattice basis and trace dual)",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 80–82" }
  ]
  theorems := [
    dualLattice_traceIdealLattice
  ]
  corollaries := [
    inner_traceEmbedding_traceConjugation,
    covolume_euclideanIdealLattice,
    coe_traceDualIdealUnit_eq_dual_one_mul_inv,
    absNorm_traceDualIdealUnit,
    absNorm_traceDual_one
  ]
  review := .agentReviewed
  reviewNote := "Primary source Hecke1917Zeta (14-page GDZ scan \
    https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1917/LOG_0010.pdf , \
    SHA-256 7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e, printed \
    pp. 80–89 = PDF pp. 5–14) inspected page-by-page across §1 pp. 80–82 (PDF pp. 5–7). \
    Independent non-author agent source check (not human review) passed at commit \
    54c0f46cebc0a3cd793c69793093ef4429e68ac9 by frontier-source-18136 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7862450853): \
    verified arbitrary number fields and fractional ideals (no machine/game/sampling/hardness \
    assumption), Hecke pp. 80–82 reciprocal basis spanning (D I)⁻¹ (crediting Landsberg \
    1898), √2 complex-coordinate scaling in traceEmbedding recovering Algebra.trace via \
    traceConjugation in dualLattice_traceIdealLattice, cancellation of 2^(-r₂) from \
    covolume_euclideanIdealLattice in covolume_traceIdealLattice, and absNorm_traceDual_one \
    supplying |discr K|⁻¹ alongside absNorm_traceDualIdealUnit (which stops at \
    absNorm 1* * (absNorm I)⁻¹). \
    Separate independent whole-PR review (APPROVED, not human review) at commit \
    781cd096f4c2be8c5a99276e9748be5e19010bd5 by schoppmp-rev-18136-r2 (@schoppmp) on \
    2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6418960313) \
    and delta APPROVED review at commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9 by \
    schoppmp-rev-18136-d1 (@schoppmp) on 2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6421276638). \
    Existing hold HOLD owner=schoppmp-rev-18136-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7860516234) \
    remains with its owner; all 8 CslibFrontier/Foundations/NumberTheory/NumberFieldTheta/*.lean \
    modules remain byte-identical to commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9."
  scope := "Formalizes Hecke1917Zeta §1 (pp. 80–82, crediting Landsberg 1898) for an arbitrary \
    number field K and nonzero fractional ideal unit I: traceEmbedding scales complex coordinates \
    by √2 into mixedEmbedding.euclidean.mixedSpace K so inner ℝ (traceEmbedding K x) \
    (traceConjugation K (traceEmbedding K y)) = Algebra.trace ℚ K (x * y), canceling the 2^(-r₂) \
    factor from covolume_euclideanIdealLattice in covolume_traceIdealLattice and proving that the \
    inner-product dual lattice of traceIdealLattice K I equals conjugateTraceIdealLattice K \
    (traceDualIdealUnit K I). In TraceDualIdeal.lean, coe_traceDualIdealUnit_eq_dual_one_mul_inv \
    gives I* = 1* · I⁻¹ and absNorm_traceDualIdealUnit stops at absNorm 1* · (absNorm I)⁻¹, \
    while absNorm_traceDual_one supplies the explicit discriminant factor absNorm 1* = \
    |discr K|⁻¹ (together yielding absNorm I* = |d_K|⁻¹ N(I)⁻¹). Hecke1917Zeta treats the \
    Dedekind zeta function ζ_K(s) (ray-class and Grössencharakter L-series appeared in Hecke's \
    subsequent papers); this entry does not formalize ζ_K(s) Mellin integrals, meromorphic \
    continuation, or the functional equation."

register_result "hecke-number-field-theta-poisson" where
  title := "Hecke's centered fractional-ideal lattice theta series and Poisson transformation"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§2 eq. (3) (pp. 82–84) and §3 (pp. 86–87)",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 82–87" }
  ]
  theorems := [
    mixedRadialTheta_poisson,
    mixedAngularAverage_poisson
  ]
  corollaries := [
    covolume_shapeIdealLattice_mixedThetaShape,
    fractionalShapeIdealTheta_poissonSummation,
    mixedRadialTheta_add_unitShift,
    integrableOn_mixedRadialTheta
  ]
  review := .agentReviewed
  reviewNote := "Primary source Hecke1917Zeta (14-page GDZ scan \
    https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1917/LOG_0010.pdf , \
    SHA-256 7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e, printed \
    pp. 80–89 = PDF pp. 5–14) inspected page-by-page across §2 eq. (3) pp. 82–84 and §3 \
    pp. 84–87 (PDF pp. 7–12, incl. p. 87 v ↦ -v). \
    Independent non-author agent source check (not human review) passed at commit \
    54c0f46cebc0a3cd793c69793093ef4429e68ac9 by frontier-source-18136 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7862450853): \
    verified arbitrary number fields, fractional ideals, and integrable functions (no \
    machine/game/sampling/hardness assumption), parameter matching C = √|d| N(I), n = [K : ℚ], \
    q_v = √τ_v / C^(1/n) in fractionalShapeIdealTheta_poissonSummation (complex places counted \
    twice, C(I*) = 1/C(I), nonzero signed scales via squares, sum includes 0), 1/t covolume \
    specialization with multiplier t and reversed angular coordinates u ↦ -u in \
    mixedRadialTheta_poisson (t > 0), and that mixedAngularAverage_poisson generalizes Hecke's \
    pp. 85–87 cubic rank-1 unit-interval split and p. 87 v ↦ -v symmetry to arbitrary rank via \
    Bochner integration over the half-open cube unitAngularParamSet K, \
    mixedRadialTheta_add_unitShift, and u ↦ 1 - u up to null faces. \
    Separate independent whole-PR review (APPROVED, not human review) at commit \
    781cd096f4c2be8c5a99276e9748be5e19010bd5 by schoppmp-rev-18136-r2 (@schoppmp) on \
    2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6418960313) \
    and delta APPROVED review at commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9 by \
    schoppmp-rev-18136-d1 (@schoppmp) on 2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6421276638). \
    Existing hold HOLD owner=schoppmp-rev-18136-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7860516234) \
    remains with its owner; all 8 CslibFrontier/Foundations/NumberTheory/NumberFieldTheta/*.lean \
    modules remain byte-identical to commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9."
  scope := "Distinguishes §2 eq. (3) from §3 for arbitrary number fields K of signature (r₁, r₂) \
    and n = [K : ℚ]: for §2 eq. (3) (pp. 82–84), putting C = √|d_K| N(I) and \
    q_v = √τ_v / C^(1/n) (complex places counted twice, C(I*) = 1 / C(I)), \
    fractionalShapeIdealTheta_poissonSummation in FractionalIdealShapeLattice.lean (bridged from \
    ZLattice.gaussianMass_zero_poisson_eq in GaussianLattice.lean; sum includes 0 and allows \
    nonzero signed scales because Gaussian uses squares) proves the Poisson identity, and \
    mixedRadialTheta_poisson specializes to covolume-t shapes (0 < t, \
    covolume_shapeIdealLattice_mixedThetaShape) giving mixedRadialTheta K I (1 / t) u = t * \
    mixedRadialTheta K I* t (-u) with covolume 1 / t at input 1 / t and reversed angular \
    coordinates. Distinguishing Hecke's cubic worked argument on pp. 85–87 (where Hecke gives \
    the general signature prescription after eq. (3), performs the unit-interval split in rank 1, \
    and uses v ↦ -v on p. 87), Lean generalizes these steps to arbitrary rank via \
    mixedRadialTheta_add_unitShift (unit-lattice periodicity), integrableOn_mixedRadialTheta \
    (Bochner integrability on the half-open cube unitAngularParamSet K = [0, 1)^{r₁ + r₂ - 1}), \
    and mixedAngularAverage_poisson closing mixedAngularAverage K I (1 / t) = t * \
    mixedAngularAverage K I* t via u ↦ 1 - u up to null boundary faces. Hecke1917Zeta treats the \
    Dedekind zeta function ζ_K(s) (ray-class / Grössencharakter L-series appeared in Hecke's \
    subsequent papers); this entry does not formalize Mellin-transform completed ζ_K(s) integrals, \
    meromorphic continuation, or the functional equation."

register_result "hecke-unit-fundamental-domain-unfolding" where
  title := "Log-unit fundamental-domain integral unfolding and torsion-free unit decomposition"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "§3 (pp. 84–87, unit-lattice unfolding on ℝ × [0, 1)^{r₁ + r₂ - 1})",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, pp. 84–87" }
  ]
  theorems := [
    integral_eq_tsum_setIntegral_add_unitCoordinateShift,
    bijective_unitDecompositionMap
  ]
  corollaries := [
    setIntegral_expMapBasis_image,
    expMapBasis_add_unitCoordinateShift,
    setIntegral_unitFundamentalParamSet_eq_radialAngular,
    injective_idealElementDecompositionMap,
    surjective_idealElementDecompositionMap,
    idealElementDecompositionEquiv_apply
  ]
  review := .agentReviewed
  reviewNote := "Primary source Hecke1917Zeta (14-page GDZ scan \
    https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1917/LOG_0010.pdf , \
    SHA-256 7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e, printed \
    pp. 80–89 = PDF pp. 5–14) inspected page-by-page across §3 pp. 84–87 (PDF pp. 9–12). \
    Independent non-author agent source check (not human review) passed at commit \
    54c0f46cebc0a3cd793c69793093ef4429e68ac9 by frontier-source-18136 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7862450853): \
    verified arbitrary number fields, fractional/integral ideals, and integrable functions (no \
    machine/game/sampling/hardness assumption); distinguished Hecke's cubic worked argument on \
    pp. 85–87 (general signature prescription after eq. (3), rank-1 unit-interval split, and \
    p. 87 v ↦ -v) from Lean's arbitrary-rank Bochner unfolding \
    (integral_eq_tsum_setIntegral_add_unitCoordinateShift, \
    setIntegral_unitFundamentalParamSet_eq_radialAngular); and verified that unitDecompositionMap \
    retains torsion K while idealElementDecompositionMap / idealElementDecompositionEquiv use \
    inverse free-unit shifts on unitShiftIndex K and retain |torsion K| multiplicity in \
    idealSet K J (consistent with the factor 1/2 in Hecke's cubic example rather than counting \
    every associate as a distinct principal ideal). \
    Separate independent whole-PR review (APPROVED, not human review) at commit \
    781cd096f4c2be8c5a99276e9748be5e19010bd5 by schoppmp-rev-18136-r2 (@schoppmp) on \
    2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6418960313) \
    and delta APPROVED review at commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9 by \
    schoppmp-rev-18136-d1 (@schoppmp) on 2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#pullrequestreview-6421276638). \
    Existing hold HOLD owner=schoppmp-rev-18136-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/18136#issuecomment-7860516234) \
    remains with its owner; all 8 CslibFrontier/Foundations/NumberTheory/NumberFieldTheta/*.lean \
    modules remain byte-identical to commit 54c0f46cebc0a3cd793c69793093ef4429e68ac9."
  scope := "Distinguishes Hecke's cubic worked argument on pp. 85–87 (where Hecke gives the \
    general signature prescription just after eq. (3), performs the unit-interval split in rank \
    1, and uses v ↦ -v on p. 87) from this arbitrary-rank, CFT-free Lean Bochner unfolding of \
    integrable functions over mixedEmbedding.realSpace K as a tsum of integrals over the \
    half-open fundamental slab unitFundamentalParamSet K = ℝ × [0, 1)^{r₁ + r₂ - 1} \
    (integral_eq_tsum_setIntegral_add_unitCoordinateShift), Bochner change of variables along \
    expMapBasis (setIntegral_expMapBasis_image), unit-shift action \
    (expMapBasis_add_unitCoordinateShift), radial-angular Fubini disintegration in \
    UnitSlabIntegration.lean (setIntegral_unitFundamentalParamSet_eq_radialAngular), and the \
    explicit bijection torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ \
    (unitDecompositionEquiv, bijective_unitDecompositionMap), where unitDecompositionMap retains \
    torsion K. In IdealElementDecomposition.lean, idealElementDecompositionEquiv \
    (injective_idealElementDecompositionMap, surjective_idealElementDecompositionMap, \
    idealElementDecompositionEquiv_apply) maps idealSet K J × unitShiftIndex K ≃ \
    nonzeroIdealElement K J using inverse free-unit shifts and retains |torsion K| multiplicity \
    in idealSet K J, consistent with the factor 1/2 in Hecke's example rather than counting \
    every associate as a distinct principal ideal. Dirichlet's unit theorem \
    (NumberField.Units.dirichletUnitTheorem.exist_unique_eq_mul_prod / fundSystem) and the \
    expMapBasis Jacobian (NumberField.mixedEmbedding.fundamentalCone.abs_det_fderiv_expMapBasis) \
    are inherited from Mathlib rather than proved from [Hecke1917Zeta]. Does not assemble the \
    Mellin-transform ζ_K(s) integral representation."
