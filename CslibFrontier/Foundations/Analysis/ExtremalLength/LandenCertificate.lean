/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.Landen
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational certificates for the Landen bounds

The Landen bounds of `Landen.lean` end in a real inequality with `log` and `π`
(`Complex.le_mul_of_twoSlitCap_le_mul`). This file puts those transcendental pieces behind
rational enclosures with proved soundness (`Real.logLowerOk` from
`CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog`), so that a whole comparison
of two two-slit rings is a single Boolean check on `ℚ` that the kernel can decide.

* `Complex.LandenCert` is the certificate: an up-chain for the source ring, a down-chain and
  annulus parameter for the target ring, the grid and number of squarings of the `exp` upper
  bounds, two `log` lower bounds and an upper bound on `π`.
* `Complex.landenCertOk s s' d c` checks the two chains, the two `log` lower bounds, the bound
  on `π` (against Mathlib's `Real.pi_lt_d6`) and `d * 2 ^ (n + m) * p ^ 2 < ℓA * ℓB`. If it
  holds, then `twoSlitCap s ≤ d * twoSlitCap s'` is false (`Complex.not_twoSlitCap_le_mul`),
  ruling out rational maps of degree at most `d` that satisfy the condenser pull-back hypotheses
  for the two rings.

The last statement is the one a minimum-order checker calls: the filter theorem gives
`twoSlitCap s ≤ d * twoSlitCap s'` for a filter of degree `d`, and the certificate refutes it.

## Implementation notes

The comparison `(2 / π) log A / 2 ^ n ≤ d * 2 ^ m * (2 π / log B)` of
`Complex.le_mul_of_twoSlitCap_le_mul` is equivalent to `log A * log B ≤ d * 2 ^ (n + m) * π ^ 2`,
so only lower bounds on the two logarithms and an upper bound on `π` are needed.
-/

public section

open Real

namespace Complex

/-- A **Landen certificate** for `Complex.landenCertOk`: an up-chain for the source ring, a
down-chain and annulus parameter for the target ring, the grid and number of squarings of the
`exp` upper bounds, lower bounds on the two logarithms, and an upper bound on `π`. -/
structure LandenCert where
  /-- The up-chain parameters, for a lower bound on the capacity of the source ring. -/
  up : List ℚ
  /-- The down-chain parameters, for an upper bound on the capacity of the target ring. -/
  down : List ℚ
  /-- The annulus parameter that ends the down-chain. -/
  annulus : ℚ
  /-- The rounding grid `1 / grid` of the `exp` upper bounds. -/
  grid : ℕ
  /-- The number of squarings in the `exp` upper bounds. -/
  squarings : ℕ
  /-- A lower bound on `log ((1 + e) / (1 - e))` at the end `e` of the up-chain. -/
  logUp : ℚ
  /-- A lower bound on `log (1 / annulus)`. -/
  logDown : ℚ
  /-- An upper bound on `π`, at least `3.141593`. -/
  piUpper : ℚ
deriving Repr

/-- **The Landen certificate check.** For inner plates `s` and `s'` and a degree `d`, it checks
the up-chain `c.up` for `s`, the down-chain `c.down` with annulus parameter `c.annulus` for `s'`,
the lower bounds `c.logUp` on `log ((1 + e) / (1 - e))` (with `e = upEnd s c.up`) and
`c.logDown` on `log (1 / c.annulus)` (each by `logLowerOk` with grid `c.grid` and `c.squarings`
squarings), `3.141593 ≤ c.piUpper`, and `d * 2 ^ (n + m) * c.piUpper ^ 2 < c.logUp * c.logDown`,
where `n` and `m` are the chain lengths. -/
@[expose] def landenCertOk (s s' : ℚ) (d : ℕ) (c : LandenCert) : Bool :=
  upChainOk s c.up && downChainOk s' c.down c.annulus &&
    logLowerOk c.grid c.squarings ((1 + upEnd s c.up) / (1 - upEnd s c.up)) c.logUp &&
    logLowerOk c.grid c.squarings (1 / c.annulus) c.logDown &&
    decide ((3141593 : ℚ) / 1000000 ≤ c.piUpper) &&
    decide (d * 2 ^ (c.up.length + c.down.length) * c.piUpper ^ 2 < c.logUp * c.logDown)

/-- **Soundness of the Landen certificate.** If `landenCertOk` holds, then
`twoSlitCap s ≤ d * twoSlitCap s'` is false: no rational map of degree at most `d` sends the
two-slit ring with inner plate `[0, s]` into the one with inner plate `[0, s']` in the sense of
the pull-back lemma `Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational`. -/
theorem not_twoSlitCap_le_mul {s s' : ℚ} {d : ℕ} {c : LandenCert}
    (h : landenCertOk s s' d c = true) : ¬ twoSlitCap s ≤ d * twoSlitCap s' := by
  intro hcap
  simp only [landenCertOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hup, hdown⟩, hA⟩, hB⟩, hp⟩, hlt⟩ := h
  have key := le_mul_of_twoSlitCap_le_mul (ENNReal.natCast_ne_top d) hcap c.up c.down c.annulus
    hup hdown
  rw [ENNReal.toReal_natCast] at key
  have hA' := le_log_of_logLowerOk hA
  have hB' := le_log_of_logLowerOk hB
  have hA0 := nonneg_of_logLowerOk hA
  have hB0 := nonneg_of_logLowerOk hB
  push_cast at hA' hB'
  set n := c.up.length
  set m := c.down.length
  set LA := Real.log ((1 + (upEnd s c.up : ℝ)) / (1 - upEnd s c.up))
  set LB := Real.log (1 / (c.annulus : ℝ))
  -- the strict product inequality forces `0 < ℓB ≤ LB`
  have hLB : 0 < LB := by
    by_contra hneg
    have hB'' : (c.logDown : ℝ) ≤ 0 := hB'.trans (not_lt.mp hneg)
    cast_nlinarith [hlt, show (0 : ℝ) ≤ d * 2 ^ (n + m) * (c.piUpper : ℝ) ^ 2 by positivity]
  have hpi : π ≤ c.piUpper := by cast_linarith [hp, Real.pi_lt_d6]
  have hpos : 0 < π := Real.pi_pos
  -- `(2 / π) LA / 2 ^ n ≤ d 2 ^ m (2 π / LB)` gives `LA * LB ≤ d 2 ^ (n + m) π ^ 2`
  have hprod : LA * LB ≤ d * 2 ^ (n + m) * π ^ 2 := by
    have hc : 0 ≤ π * 2 ^ n * LB / 2 := by positivity
    have k2 := mul_le_mul_of_nonneg_right key hc
    have e1 : 2 / π * LA / 2 ^ n * (π * 2 ^ n * LB / 2) = LA * LB := by
      field_simp
    have e2 : (d : ℝ) * (2 ^ m * (2 * π / LB)) * (π * 2 ^ n * LB / 2) =
        d * 2 ^ (n + m) * π ^ 2 := by
      field_simp
      ring
    rw [e1, e2] at k2
    exact k2
  have h1 : (c.logUp : ℝ) * c.logDown ≤ LA * LB := mul_le_mul hA' hB' hB0 (hA0.trans hA')
  have h2 : (d : ℝ) * 2 ^ (n + m) * π ^ 2 ≤ d * 2 ^ (n + m) * (c.piUpper : ℝ) ^ 2 := by
    gcongr
  cast_linarith [hlt]

end Complex
