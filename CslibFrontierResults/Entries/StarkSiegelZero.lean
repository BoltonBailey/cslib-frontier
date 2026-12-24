/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.StarkSiegelZero

/-! # Collected results: Stark (1974) Lemmas 1 and 2 -/

register_result "stark-siegel-zero" where
  title := "Stark (1974) Lemmas 1-2: Hadamard log-derivative formula and effective f(1) lower bound"
  topic := "number theory"
  sources := [
    { paper := Stark1974,
      theorem := "Section 2, Lemma 1 (Eq. (5)) and Lemma 2 (Eqs. (6)–(7))",
      locator := "Invent. Math. 23 (1974), pp. 137–139 (PDF pp. 3–5)" }
  ]
  theorems := [
    Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one,
    Cslib.NumberTheory.StarkSiegelZero.stark_lemma_two
  ]
  corollaries := [
    Cslib.NumberTheory.StarkSiegelZero.summable_pair_sub,
    Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one_tsum,
    Cslib.NumberTheory.StarkSiegelZero.stark_exceptional_zero_is_real
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check (agent review, not human \
    review) by src-comm-19239 (full 6-point check against GDZ Göttingen archival scan \
    PPN356556735_0023 / https://eudml.org/doc/142257 at commit \
    284680def7580e88d971aa243d1f633d15ff9a4d, \
    https://github.com/cslib-community/cslib-frontier/pull/19239#issuecomment-7886751070) and \
    src-comm-19239-d1 (delta SOURCE PASS at commit 1dc3c530c30d2b27713f06958454b0165ac88f8c, \
    https://github.com/cslib-community/cslib-frontier/pull/19239#issuecomment-7887672716). \
    Also Stark (1974) Section 2, Lemma 1 (p. 137, Eq. (5)) and Lemma 2 (pp. 137–139, \
    Eqs. (6)–(7)) inspected visually against rendered PNGs of Stark1974.pdf pp. 1–7 (18-page \
    published PDF, SHA-256 ae8d3fdf71206fb5fb63d8d5bab5903da0f80dc2514efb8e7d593391ad74851b; \
    rendered PNGs SHA-256 1fd42716934d9c83c3e4fea0306037063da51131b09ec470fa7999e1451cc12d .. \
    76921382773b7f4005de9ac58f179e40521d5d0ad9d790affbb8745c6b1e3c52)."
  scope := "Formalizes Lemma 1 (Eq. (5), p. 137) and Lemma 2 (Eqs. (6)–(7), pp. 137–139) of \
    [Stark1974] for completed entire functions g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s) \
    (a, b, c : ℕ, α > 0) of order at most 1 satisfying g(1 - s) = g(s), positivity of f on \
    (1, ∞), and zeros of g in 0 < Re ρ < 1 (bundled in CompletedLData). In Lemma 1, grouping \
    each zero p.val with conj p.val and halving yields HasSum (fun p => (1/2) * (1/(s - p.val) + \
    1/(s - conj p.val))) ((1/2) log α + (a/2) ψ(s/2) + (b/2) ψ((s+1)/2) + c ψ(s) + (f'/f)(s)) \
    (certifying unconditional convergence directly, with summable_pair_sub and \
    stark_lemma_one_tsum exposing summability and the tsum identity), eliminating the Hadamard \
    linear term via g(1 - s) = g(s) and real-axis symmetry. In Lemma 2, \
    stark_lemma_two proves the strict inequality (starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * \
    (D.f σ₀).re < (D.f 1).re with σ₀ = 1 + (4 log d)⁻¹ (from which Eq. (6)'s ≥ follows by .le), \
    explicit starkConst c₁ c₂ = exp (21/8 + c₁/2 - (c₂/8) * (Γ'(1/2)/Γ(1/2))) (Eq. (7)), and \
    starkZeroFactor D.f d = (1 - β₀) / (σ₀ - β₀) when D.f vanishes at β₀ in starkZeroRegion d \
    (or 1 otherwise), allowing 0 ≤ c₁ (matching Stark's Lemma 4 use c₁ = 0) and 1 < σ ≤ 5/4 in \
    (i) (avoiding the pole at σ = 1). Multiplicity-at-most-one in starkZeroRegion d is expressed \
    via subsingleton zero set and deriv D.f s ≠ 0; stark_exceptional_zero_is_real proves any \
    such zero is real in (0, 1). Non-vacuity is discharged unconditionally by the Riemann \
    s(s - 1)ζ(s) specialization (riemannCompletedLData, stark_lemma_one_riemannXi, \
    exists_stark_lemma_two_riemannXi for all d ≥ d₀ ≥ 3) and an inline simple-exceptional-zero \
    witness. Rearranging stark_lemma_two gives an upper bound on 1 - β₀; Stark's effective upper \
    bound on β₀ (keeping a Siegel zero away from 1) and Dedekind-zeta or Dirichlet-L \
    instantiations are not formalized here."
