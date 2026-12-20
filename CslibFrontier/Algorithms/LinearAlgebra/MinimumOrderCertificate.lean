/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.FilterCapacity
public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate

/-!
# A generic minimum-order checker for low-pass specifications

A **low-pass specification** (`Cslib.LinearAlgebra.LowPassSpec`) gives, as rationals, a passband
edge `ω_p`, a stopband edge `ω_s` (both angular frequencies, in the unit of the transfer function's
variable), a passband ripple `r` and a stopband attenuation `a` in decibels. A real-rational
transfer function `P / Q` **satisfies** it (`Cslib.LinearAlgebra.LowPassSpec.Satisfies`) if, for
some reference level `c > 0`, `Q (i ω) ≠ 0` on both bands and its squared gain `G` lies in
`[c / 10 ^ (r / 10), c]` on `[0, ω_p]` and is at most `c / 10 ^ (a / 10)` on `[ω_s, ∞)`
(`Cslib.ForMathlib.Complex.MeetsGainSpec`). The reference level is existential, so a specification
read relative to the passband maximum and one read relative to any other level are both covered.
Ruling out the existential specification rules out both readings. The condition
`Q (i ω) ≠ 0` is on the given pair `P, Q`, not on the reduced fraction: `X / X`, whose
singularity at DC is removable, satisfies no specification with `0 ≤ ω_p`, although its reduced
form `1` has no pole there. Cancel common factors before applying it.

**The checker.** `Cslib.LinearAlgebra.minOrderCheck spec n cert` is a Boolean function of rational
data. It checks two rational enclosures of the decibel levels, `10 ^ (r / 10) ≤ 1 + e2` and
`a2 ≤ 10 ^ (a / 10)`, with the decibel checks `Cslib.LinearAlgebra.dbGe` and
`Cslib.LinearAlgebra.dbLe` of `FrequencyCertificate.lean`, and the filter certificate
`Cslib.ForMathlib.Complex.filterCertOk` for the band edges and `e2`, `a2`. Its soundness,
`Cslib.LinearAlgebra.LowPassSpec.not_satisfies_of_minOrderCheck`, says that if it returns `true`,
then no `P / Q` with `deg Q ≤ n` satisfies `spec`. No bound on `deg P` is needed: a transfer
function meeting a gain specification is proper
(`Cslib.ForMathlib.Complex.MeetsGainSpec.natDegree_le`). A
minimum-order claim for a concrete specification is then one `decide +kernel` call; a certificate
that is not tight enough makes the checker return `false`, which proves nothing. An untrusted
script chooses the certificate. Completeness (a certificate exists for every `n` below the sharp
bound) is a later item of milestone 6 and is not claimed here; since `Complex.landenCertOk`
compares `piUpper` with `3.141593`, it can hold only up to a relative margin of about
`2.2 · 10 ^ (-7)`.

This is the "generic minimum-order checker" of #10482, milestone 6. A bound on the number of
reactive elements of a circuit needs, besides this checker, the bound of the degree of a
circuit's transfer function by its number of reactive elements (#10482, milestone 5), which is not
here.

## Main definitions

* `Cslib.LinearAlgebra.LowPassSpec`, `Cslib.LinearAlgebra.LowPassSpec.Satisfies`: the
  specification with an arbitrary reference level.
* `Cslib.LinearAlgebra.MinOrderCert`, `Cslib.LinearAlgebra.minOrderCheck`: the certificate and the
  check.

## Main results

* `Cslib.LinearAlgebra.LowPassSpec.not_satisfies_of_minOrderCheck`: soundness of the checker.
-/

public section

open Polynomial
open Complex (LandenCert)
open Cslib.ForMathlib.Complex (MeetsGainSpec filterCertOk lt_max_natDegree_of_filterCertOk)

namespace Cslib.LinearAlgebra

/-- A **low-pass specification** with rational data: passband `[0, passEdge]`, stopband
`[stopEdge, ∞)` (angular frequencies, in the unit of the transfer function's variable), passband
ripple `ripple` and stopband attenuation `atten`, both in decibels. -/
structure LowPassSpec where
  /-- The passband edge `ω_p`. -/
  passEdge : ℚ
  /-- The stopband edge `ω_s`. -/
  stopEdge : ℚ
  /-- The passband ripple, in dB. -/
  ripple : ℚ
  /-- The stopband attenuation, in dB. -/
  atten : ℚ
deriving Repr

/-- `P / Q` **satisfies** the low-pass specification if, for some reference level `c > 0`,
`Q (i ω) ≠ 0` at every `ω` of both bands, its squared gain lies in `[c / 10 ^ (ripple / 10), c]` on
the passband and is at most `c / 10 ^ (atten / 10)` on the stopband. The condition is on the given
pair `P, Q`: a quotient with a common factor vanishing on a band, such as `X / X` at DC, does not
satisfy it, even when the reduced fraction has no pole there. -/
@[expose] def LowPassSpec.Satisfies (spec : LowPassSpec) (P Q : ℝ[X]) : Prop :=
  ∃ c > 0, MeetsGainSpec P Q spec.passEdge spec.stopEdge (10 ^ ((spec.ripple : ℝ) / 10))
    (10 ^ ((spec.atten : ℝ) / 10)) c

/-- A **minimum-order certificate**: an upper bound `e2` on the passband ratio minus one, a lower
bound `a2` on the stopband ratio, and the Landen certificate of `filterCertOk`. -/
structure MinOrderCert where
  /-- An upper bound on `10 ^ (ripple / 10) - 1`. -/
  e2 : ℚ
  /-- A lower bound on `10 ^ (atten / 10)`. -/
  a2 : ℚ
  /-- The Landen certificate for the two rings of the specification. -/
  landen : LandenCert
deriving Repr

/-- **The minimum-order check.** It checks the decibel enclosures `10 ^ (ripple / 10) ≤ 1 + e2`
and `a2 ≤ 10 ^ (atten / 10)` and the filter certificate refuting degree `n` for the band edges and
the ratios `1 + e2` and `a2`. -/
@[expose] def minOrderCheck (spec : LowPassSpec) (n : ℕ) (cert : MinOrderCert) : Bool :=
  dbGe (1 + cert.e2) spec.ripple && dbLe cert.a2 spec.atten &&
    filterCertOk spec.passEdge spec.stopEdge cert.e2 cert.a2 n cert.landen

/-- **Soundness of the minimum-order check.** If `minOrderCheck spec n cert` holds, then no
real-rational `P / Q` with `deg Q ≤ n` satisfies `spec`. (Such a `P / Q` has `deg P ≤ deg Q` by
`Cslib.ForMathlib.Complex.MeetsGainSpec.natDegree_le`.) -/
theorem LowPassSpec.not_satisfies_of_minOrderCheck {spec : LowPassSpec} {n : ℕ}
    {cert : MinOrderCert} (hcheck : minOrderCheck spec n cert = true) {P Q : ℝ[X]}
    (hQ : Q.natDegree ≤ n) : ¬ spec.Satisfies P Q := by
  rintro ⟨c, hc, hs⟩
  simp only [minOrderCheck, Bool.and_eq_true] at hcheck
  obtain ⟨⟨hL, hM⟩, hf⟩ := hcheck
  obtain ⟨-, hL⟩ := dbGe_eq_true_iff.mp hL
  obtain ⟨-, hM⟩ := dbLe_eq_true_iff.mp hM
  push_cast at hL
  have := lt_max_natDegree_of_filterCertOk hf hs hc (by positivity) hL hM
  exact absurd (max_le (hs.natDegree_le.trans hQ) hQ) (not_le.mpr this)

end Cslib.LinearAlgebra
