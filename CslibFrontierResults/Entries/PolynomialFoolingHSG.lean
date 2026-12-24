/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.BitString.LowDegreeHSG
import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk
import CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG
import CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG
import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

/-!
# Collected results: clean-room polynomial fooling, HSGs, and modular Fourier growth
-/

register_result "expander-walk-fools-low-degree-f2-poly" where
  title := "Balanced-label spectral expander walks fool low-degree F₂-polynomials"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Cohen2026PolyPRG,
      theorem := unverified,
      locator := unverified },
    { paper := CohenPeriTaShma2021,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_polySign,
    Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_bitVal,
    Cslib.Probability.CohenPolyPRG.shearTranslationWalk_fools_lowDegree
  ]
  review := .recorded
  scope := "Clean-room formalization after the public ECCC TR26-243 abstract (Cohen2026PolyPRG) \
    and CohenPeriTaShma2021; primary PDFs were not locally inspected and no PDF theorem/page \
    locators are claimed. Every D-regular rotation map with spectral expansion ≤ λ and balanced \
    Boolean vertex labeling fools all degree-≤ d ZMod 2 polynomials within 256 * d * λ \
    (128 * d * λ for {0, 1}-valued acceptance), independent of walk length n. Any 1-bit-per-step \
    walk with |D| ≥ 2 uses ≥ n seed bits, so this is a pseudorandom-walk fooling step rather \
    than a < n-seed PRG; shearTranslationWalk_fools_lowDegree witnesses joint satisfiability."

register_result "f2-low-degree-hsg-almost-optimal-density" where
  title := "Algebraic F₂ low-degree polynomial hitting set generator with almost optimal density"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Yankovitz2026,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.BitString.card_filter_lowDegree_ne_zero_ge,
    Cslib.BitString.exists_lowDegree_density_le,
    Cslib.BitString.linearCombGen_density_ge,
    Cslib.BitString.f2LowDegreeHSG_density_ge,
    Cslib.BitString.exists_f2_lowDegree_hitting_point
  ]
  corollaries := [
    Cslib.BitString.f2LowDegreeHSGWord_eq_ofFn,
    Cslib.BitString.f2LowDegreeHSGWord_polyTime
  ]
  review := .recorded
  scope := "Clean-room construction inspired by the public ECCC TR26-267 abstract (Yankovitz2026; \
    primary report PDF not locally inspected, no PDF theorem/page locators claimed). Proves the \
    Reed–Muller 2^(-d) density optimality barrier, constructs the concrete computable \
    powering-backed linear-combination generator f2LowDegreeHSG hitting every nonzero n-variate \
    degree-≤ d polynomial over ZMod 2 with density ≥ (1 - 2^(-t)) * 2^(-d) and seed length \
    f2HSGSeedLen n d t = O((d + t) log n), and certifies uniform multi-tape Turing-machine \
    polynomial-time evaluation on unary (n, d, t) and arbitrary seed words via \
    f2LowDegreeHSGWord, f2LowDegreeHSGWord_eq_ofFn, and f2LowDegreeHSGWord_polyTime."

register_result "large-field-low-degree-hsg-almost-optimal-density" where
  title := "Elementary large-field low-degree polynomial HSG with almost optimal density"
  topic := "pseudorandomness and derandomization"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Arithmetic.exists_largeField_density_le,
    Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge,
    Cslib.Circuits.Arithmetic.isHittingSet_image_largeFieldLinearGen,
    Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG_density_ge,
    Cslib.Circuits.Arithmetic.card_largeFieldLowDegreeHittingSet_le,
    Cslib.Circuits.Arithmetic.isHittingSet_largeFieldLowDegreeHittingSet,
    Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow
  ]
  review := .recorded
  scope := "Self-contained elementary clean-room construction (without algebraic-geometry codes) \
    inspired by the public ECCC TR26-267 abstract (Yankovitz2026; primary report PDF not locally \
    inspected, registered with original := true and no claimed source locators). Over any finite \
    field F with d < |F|, proves the Schwartz-Zippel 1 - d/|F| optimality barrier, proves the \
    explicit algebraic density bound largeFieldLinearGen_density_ge and direct hitting-set \
    theorem isHittingSet_image_largeFieldLinearGen on the computable map largeFieldLinearGen for \
    any caller-supplied finite extension K / F with 2 * n ≤ |K| and nonzero τ : K →ₗ[F] F, and \
    wraps them into the noncomputable generator largeFieldLowDegreeHSG and hitting set \
    largeFieldLowDegreeHittingSet via Classical.choose on exists_finField_extension and \
    Fintype.equivOfCardEq (not a computable explicit generator on raw F-seeds). Achieves exact \
    density ≥ (1 - 2^(-t)) * (1 - d/|F|), which is trivial (= 0) at t = 0 and nontrivial only for \
    t ≥ 1 (approaching 1 - d/|F| as t → ∞, instantiated at t = 1 for the hitting sets), with seed \
    length largeFieldSeedExp q n d t = (4 * q / (q - d) + 1) * (d + t) * \
    (2 * max 1 ⌈log_q(2n)⌉ + 1) field elements (carrying an explicit (d + t) / (1 - d/q) factor \
    in q, d, t while remaining O_{q,d,t}(log_q n) in n and beating B^n for every B ≥ 2 and \
    sufficiently large n). Machine-level polynomial-time evaluation complexity is not certified."

register_result "mod-composite-low-degree-fourier-growth" where
  title := "Level-k Fourier L₁ growth bounds for low-degree modular polynomials"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := LeeLovettNareddyViola2026,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modulus_reduction,
    Cslib.Probability.ModCompositePolyPRG.levelOneNorm_domain_reduction,
    Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modLowDegree_le,
    Cslib.Probability.ModCompositePolyPRG.levelOneNorm_bool_lowDegree_le
  ]
  review := .recorded
  scope := "Clean-room formalization after the public ECCC TR26-251 abstract \
    (LeeLovettNareddyViola2026; primary report PDF not locally inspected, no PDF theorem/page \
    locators claimed). Proves via short-interval Lagrange interpolation, iterated discrete \
    derivatives, modulus reduction, and domain reduction that for every modulus m ≥ 2 (prime or \
    composite), alphabet 2 ≤ r ≤ m.minFac, degree d, and level k, every P ∈ modLowDegree r m ι d \
    satisfies Cslib.Fourier.levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ (2 * m ^ 2 * d)) ^ k \
    independently of |ι|, with specialization to lowDegree (ZMod m) ι d on the Boolean cube. \
    Downstream PRG constructions are not included."
