/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.RiemannZetaConvexity

/-!
# Collected results: Rademacher convexity bounds for the Riemann zeta function
-/

register_result "riemann-zeta-convexity" where
  title := "Rademacher convexity bounds on vertical strips for the Riemann zeta function"
  topic := "number theory"
  sources := [
    { paper := Rademacher1959,
      theorem := "§7, Theorem 4 (case K = ℚ), eqs. (7.1)–(7.4)",
      locator := "Math. Z. 72 (1959), pp. 199–200 (PDF pp. 9–10)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_LFunctionTrivChar₁_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_rademacher
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_sub_one_mul_riemannZeta_le_rademacher,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_convex_log,
    Cslib.ForMathlib.NumberTheory.RiemannZetaConvexity.norm_riemannZeta_le_of_strip_eps
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews; outside-fleet \
    agent review, not human review): codex-source-19042-zeta-delta SOURCE PASS at commit \
    146f84623daa6d6d563d65c4dd34d888776fa531 \
    (https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6452249974, \
    2026-12-22), verifying the delta (norm_riemannZeta_le_of_strip_eps exponent \
    (1 - s.re) / 2 + ε / 2, shared norm_add_reflect_le_ratio extraction, and proof compression) \
    against prior codex-source-19042-r2 SOURCE PASS at commit \
    f3bcf567a3748b76df8843b5bc0fb991251a30ec \
    (https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6430403939, \
    delta vs 54e888a5aa9b8668dbf77a6aef9eb46bffdef3aa at \
    https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6429416585 \
    and cascade-verified at d4724ffec622173020e76797c98c2bf55160c8fa at \
    https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6435013111) \
    and Rademacher (1959) §7 Theorem 4 (Math. Z. 72, printed pp. 199–200 / PDF pp. 9–10 in \
    GDZ scan PPN266833020_0072, SHA-256 \
    4a665740901fa6534818e9428d5dc54748f95910969e9074a099bee1eb7ecad6)."
  scope := "Specializes Rademacher (1959) §7 Theorem 4 to K = ℚ (n = 1, r₁ = 1, r₂ = 0, d = 1) \
    on -η ≤ s.re ≤ 1 + η for 0 < η ≤ 1 / 2. DirichletCharacter.LFunctionTrivChar₁ 1 is the \
    entire pole-removed function with value 1 at s = 1, whereas Lean's raw product \
    (s - 1) * riemannZeta s has value 0 at s = 1; hence norm_LFunctionTrivChar₁_le_rademacher \
    and norm_riemannZeta_le_rademacher (excluding the pole s ≠ 1) are the main theorems, while \
    norm_sub_one_mul_riemannZeta_le_rademacher is listed under corollaries alongside the \
    critical-strip estimates norm_riemannZeta_le_convex_log \
    (72 * Real.log |s.im| * |s.im| ^ ((1 - s.re) / 2)) and norm_riemannZeta_le_of_strip_eps \
    ((27 / ε) * |s.im| ^ ((1 - s.re) / 2 + ε / 2)). Both main bounds match the Theorem 4 exponent \
    (1 + η - s.re) / 2 from eq. (7.4) and retain the sharper pre-rounded factor \
    ((1 + η) / (1 - η)) ^ ((1 + η - s.re) / (1 + 2 * η)) (which is ≤ 3 on the strip)."
