/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.HolomorphicContinuation
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealClassConeSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.MixedThetaMellin

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: Hecke meromorphic continuation of Dedekind zeta
-/

register_result "dedekind-zeta-continuation" where
  title := "Meromorphic continuation of the Dedekind zeta function of a number field"
  topic := "number theory"
  sources := [
    { paper := Hecke1917Zeta,
      theorem := "p. 77 and §§3–4, pp. 84–88 (meromorphic continuation and entire (s - 1) ζ_k(s))",
      locator := "Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. 1917, p. 77 and pp. 84–88" }
  ]
  theorems := [
    zetaContinuation
  ]
  corollaries := [
    partialDedekindZeta_eq_normalized_fundamentalConeZeta,
    sum_partialDedekindZeta,
    classThetaPair_lambda_eq_of_mk0
  ]
  review := .recorded
  reviewNote := "Primary source Hecke1917Zeta (GDZ scan PPN252457811_1917/LOG_0010.pdf, \
    SHA-256 7b66c08d545ef02194e0843355baba2f6c012a6c8419461e8a37cf7f82c28f7e, printed \
    pp. 77–89 = PDF pp. 2–14) inspected page-by-page across p. 77 and §§1–4, pp. 80–88 \
    (PDF pp. 2, 5–13): p. 77 states (s - 1) ζ_k(s) is entire; §3 pp. 84–88 decomposes zeta \
    into ideal-class sums, derives radial-angular Mellin unfolding eqs. (4)–(5) and cubic \
    Schlußformel (6) away from s = 0, 1; §4 p. 88 states arbitrary-degree n = r₁ + 2r₂ \
    completion Z(s) = s(1-s) A^s Γ(s)^{r₂} Γ(s/2)^{r₁} ζ_k(s) is entire and nonzero at \
    s = 0, 1, giving ζ_k(s) an (r₁ + r₂ - 1)-fold zero at s = 0. Outside-authoring-fleet \
    agent primary-source check (not human review) by hecke-source-18907-fallback (under \
    @edemaine) passed at fdf0514deead4ea2e62e55ab1336ef118008757d on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/18907#pullrequestreview-6429041499) \
    and was verified carried forward to 92ae49a0d630542ea6f5f04f92f97986d41561b8 in \
    https://github.com/cslib-community/cslib-frontier/pull/18907#issuecomment-7883839032."
  scope := "For any number field K, zetaContinuation establishes existence of f : ℂ → ℂ \
    holomorphic on ({1}ᶜ : Set ℂ), meromorphic at s = 1 (MeromorphicAt f 1), with an entire \
    function g : ℂ → ℂ satisfying (s - 1) * f s = g s for all s ≠ 1 (matching Hecke1917Zeta \
    p. 77), and agreeing with NumberField.dedekindZeta K s for 1 < s.re, using Mathlib's \
    WeakFEPair.Λ₀ and Complex.differentiableOn_dslope to cancel the simple pole at s = 0 via \
    zetaGammaReciprocal K. Unlike Hecke1917Zeta §§3–4 (eq. (6), p. 87; p. 88) and p. 89, the \
    statement does not assert entirety or nonvanishing at s = 0, 1 of Z(s) = s(1-s) A^s \
    Γ(s)^{r₂} Γ(s/2)^{r₁} f(s), the s ↔ 1 - s functional equation, the order bound |Z(s)| < \
    exp (a |s| log |s|), or transcendence and Hadamard factorization (p. 89). An explicit \
    general residue formula at s = 1 and nonvanishing of ζ_K(s) on Re(s) = 1 (not asserted \
    in Hecke1917Zeta) are likewise out of scope."
