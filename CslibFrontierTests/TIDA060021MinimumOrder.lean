/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Algorithms.LinearAlgebra.MinimumOrderCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! # TIDA-060021: no filter of order at most 2 meets the normalized magnitude bands

The client item "Order ≤ 2 is impossible" of #10482, milestone 6, as three instances of the
generic minimum-order checker `Cslib.LinearAlgebra.minOrderCheck`. The bands are the **normalized
magnitude targets** of TI's TIDA-060021 board, TIDUEH7B Table 1 (p. 2): a pass band up to
`1.04 MHz` with ripple below `1 dB`, and `40 dB` of attenuation from `4.53 MHz` on, both relative
to a reference level of the transfer function itself. Every statement below is about **every**
pair of real polynomials `P, Q` with `deg Q ≤ 2` and `Q (i ω) ≠ 0` on both bands, whatever its
other poles (stable or not) and whatever circuit realizes it. No bound on `deg P` is assumed:
meeting the bands forces `deg P ≤ deg Q` (`Cslib.ForMathlib.Complex.MeetsGainSpec.natDegree_le`).

Table 1 lists more for the fourth-order board than these bands: an absolute gain of `40 dB` and
an input impedance of `412 ohms`. They are outside the claim, as in
`CslibFrontierTests.TIDA060021Order3`: the results here are about the normalized bands only, and
say nothing about the minimum order for the full board specification.

## How the specification is read

The table does not say relative to which level the ripple and the attenuation are measured (the
readings of `CslibFrontierTests.TIDA060021Board`). The squared gain is
`G ω = ‖P (i ω)‖ ^ 2 / ‖Q (i ω)‖ ^ 2` at the angular frequency `ω`, in rad/s; the passband is
`[0, 2π · 1.04 MHz]` and the stopband `[2π · 4.53 MHz, ∞)`. As in
`Cslib.LinearAlgebra.LowPassSpec.Satisfies`, the condition `Q (i ω) ≠ 0` on both bands is on the
given pair, not on the reduced fraction: `X / X` is excluded although its reduced form `1` has no
pole at DC.

* `not_meets_ripple_reading`: for no reference level `c > 0` does `G` stay in
  `[c / 10 ^ (1 / 10), c]` on the passband and at most `c / 10 ^ 4` on the stopband. With `c` the
  passband maximum this is the ripple read relative to the passband maximum.
* `not_meets_dc_reading`: `G` cannot stay within `1 dB` of the DC gain `G 0 > 0` (above or below)
  on the passband and `40 dB` below it on the stopband. The proof relaxes this reading to a ripple
  of `2 dB` about the level `c = 10 ^ (1 / 10) · G 0` (the proof's edge case 7 in #10482), which
  also widens the stopband bound from `G 0 / 10 ^ 4` to `c / 10 ^ 4`, and the check is made for
  that relaxed `2 dB` specification. A filter meeting the relaxation need not meet the DC reading.
* `not_meets_halfPower_reading`: `1.04 MHz` read as a lower bound on the half-power frequency,
  `c / 2 ≤ G ≤ c` on the passband, with the stopband as above. This does not place the half-power
  crossing at `1.04 MHz`. The check is made for a ripple of `3.02 dB`, a relaxation since
  `2 ≤ 10 ^ (3.02 / 10)`.

The checks use the rational bands `[0, 6534511]` and `[28462833, ∞)` in rad/s, inside
`[0, 2π · 1.04 MHz]` and `[2π · 4.53 MHz, ∞)` since `3.141592 < π < 3.141593`; a specification on
smaller bands is weaker (`Cslib.ForMathlib.Complex.MeetsGainSpec.mono`).

## Order 3 is attained, and why TI's design has order 4

Order 3 is attained in each of the three readings by one explicit design, certified by kernel
checks in `CslibFrontierTests.TIDA060021Order3` (#11064):
`CslibFrontierTests.TIDA060021Order3.meets_ripple_reading`, `meets_dc_reading` and
`meets_halfPower_reading` there state the readings above for the magnitude of its gain, in Hz, the
last one again as a lower bound on the half-power frequency. With the results here, the minimum
order for the normalized magnitude bands is exactly `3` in each reading, and the order `4` of TI's
board (two MFB stages; ten states with the op-amp macromodel of
`CslibFrontierTests.TIDA060021Board`) is not forced by those bands. TI gives its own reasons: two
cascaded MFB stages for `40 dB` of gain without inverting the input (TIDUEH7B §1, p. 2) and a
`0.05°` equiripple linear-phase response, between Bessel and Butterworth (§2.2.2, p. 4).

## The numbers

With `k = 1.04 / 4.53` and `A ^ 2 = 10 ^ 4`, the sharp elliptic lower bound on the order is
`N = 2.344` for the `1 dB` specification checked for the ripple reading, `2.201` for the relaxed
`2 dB` specification checked for the DC reading, and `2.106` for the relaxed `3.02 dB`
specification checked for the half-power reading. These values are untrusted numerics, not used
by any proof. They bound the order of the specifications that are checked; for the two relaxed
ones they say nothing about attainment of the original reading, which rests on the order-3
certificate above.

## The certificates

Each certificate (`rippleCert`, `dcCert`, `halfPowerCert`) was produced by an untrusted script: a
rational upper bound `e2` on `10 ^ (r / 10) - 1`, the exact `a2 = 10 ^ 4`, and a Landen certificate
with `n` up-steps and `m` down-steps whose parameters are 80-digit rationals. The certified lower
bounds on the order are `semi / (2 ^ (n + m) circ)`:

| reading | `(n, m)` | certified bound | sharp `N` |
|---|---|---|---|
| 1 dB (ripple) | `(4, 2)` | `2.112` | `2.344` |
| 2 dB (relaxed DC) | `(5, 2)` | `2.060` | `2.201` |
| 3.02 dB (relaxed half power) | `(6, 3)` | `2.036` | `2.106` |

## Kernel cost (`decide +kernel`, one thread)

Measured with `LEAN_NUM_THREADS=1`, six runs on a shared machine: `ripple_check` takes
`0.05–0.07 s`, `dc_check` `0.09–0.14 s` and `halfPower_check` `0.14–0.22 s`; type checking of the
whole file takes `0.45–0.58 s`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021MinimumOrder

open Real Polynomial Complex Cslib.ForMathlib.Polynomial Cslib.ForMathlib.Complex
  Cslib.LinearAlgebra

/-- The TIDA-060021 specification in rad/s with ripple `r` dB: passband `[0, 6534511]`, stopband
`[28462833, ∞)` and `40 dB` of attenuation. -/
def tidaSpec (r : ℚ) : LowPassSpec := ⟨6534511, 28462833, r, 40⟩

/-- The certificate for the `1 dB` reading: `4` up-steps and `2` down-steps. -/
def rippleCert : MinOrderCert where
  e2 := 51785082359 / 200000000000
  a2 := 10000
  landen :=
    { up := [
        22958048483789368401943685647876302404613061531858055029167335521379758648761351 / 10 ^ 80,
        77936431787247908301734522477198692042053546701810531037096416895566540511254331 / 10 ^ 80,
        99228260370771760303278346995429198003891288891784762197251140851089553476328193 / 10 ^ 80,
        99999249740761237989460925897405110607862666986123589505954179103260351618080576 / 10 ^ 80]
      down := [
        647386649422311367276174478733640016491485023100437039632442037906448009256 / 10 ^ 80,
        1047773684647573301307975458512241729171778713172661812733649046131877 / 10 ^ 80]
      annulus := 2744574235599880958906025928906772675997613504474763215728 / 10 ^ 80
      grid := 10 ^ 30
      squarings := 30
      logUp := 25679957 / 1000000
      logDown := 51949821 / 1000000
      piUpper := 3141593 / 1000000 }

/-- The certificate for the `2 dB` reading: `5` up-steps and `2` down-steps. -/
def dcCert : MinOrderCert where
  e2 := 292446596231 / 500000000000
  a2 := 10000
  landen :=
    { up := [
        22958048483789368401943685647876302404613061531858055029167335521379758648761351 / 10 ^ 80,
        77936431787247908301734522477198692042053546701810531037096416895566540511254331 / 10 ^ 80,
        99228260370771760303278346995429198003891288891784762197251140851089553476328193 / 10 ^ 80,
        99999249740761237989460925897405110607862666986123589505954179103260351618080576 / 10 ^ 80,
        99999999999296383564375422942558119119993364778394751218091031811631761544951133 / 10 ^ 80]
      down := [
        1462421991700267199736848472720748071988080509933279433750588237795829839138 / 10 ^ 80,
        5346695205093183958359193331979257733341811837242301894494564402388684 / 10 ^ 80]
      annulus := 71467874040416111179333954544443207765402840502331480334899 / 10 ^ 80
      grid := 10 ^ 30
      squarings := 30
      logUp := 53439347 / 1000000
      logDown := 48690199 / 1000000
      piUpper := 3141593 / 1000000 }

/-- The certificate for the `3.02 dB` reading: `6` up-steps and `3` down-steps. -/
def halfPowerCert : MinOrderCert where
  e2 := 502236013683 / 500000000000
  a2 := 10000
  landen :=
    { up := [
        22958048483789368401943685647876302404613061531858055029167335521379758648761351 / 10 ^ 80,
        77936431787247908301734522477198692042053546701810531037096416895566540511254331 / 10 ^ 80,
        99228260370771760303278346995429198003891288891784762197251140851089553476328193 / 10 ^ 80,
        99999249740761237989460925897405110607862666986123589505954179103260351618080576 / 10 ^ 80,
        99999999999296383564375422942558119119993364778394751218091031811631761544951133 / 10 ^ 80,
        99999999999999999999999381154889394352466002988578803968038219652572244949574124 / 10 ^ 80]
      down := [
        2511557365191474539760673496742386711610931233022117341888420637113292510882 / 10 ^ 80,
        15769801001592586986741270163581599976288254141597286121280153846362982 / 10 ^ 80,
        621716559074576399294568807706991115921997184987892836088480 / 10 ^ 80]
      annulus := 966328699568828114274050830910973391573 / 10 ^ 80
      grid := 10 ^ 30
      squarings := 30
      logUp := 54479073 / 500000
      logDown := 9444023 / 100000
      piUpper := 3141593 / 1000000 }

/-- No filter of degree at most `2` meets the `1 dB` specification. -/
theorem ripple_check : minOrderCheck (tidaSpec 1) 2 rippleCert = true := by decide +kernel

/-- No filter of degree at most `2` meets the `2 dB` specification. -/
theorem dc_check : minOrderCheck (tidaSpec 2) 2 dcCert = true := by decide +kernel

/-- No filter of degree at most `2` meets the `3.02 dB` specification. -/
theorem halfPower_check : minOrderCheck (tidaSpec (151 / 50)) 2 halfPowerCert = true := by
  decide +kernel

/-- A filter meeting the TIDA-060021 bands in rad/s with `40 dB` of attenuation and a passband
ratio `L ≤ 10 ^ (r / 10)` satisfies `tidaSpec r`. -/
theorem satisfies_of_meetsGainSpec {r : ℚ} {P Q : ℝ[X]} {L c : ℝ}
    (h : MeetsGainSpec P Q (2 * π * 1040000) (2 * π * 4530000) L (10 ^ 4) c) (hc : 0 < c)
    (hL : 0 < L) (hLr : L ≤ 10 ^ ((r : ℝ) / 10)) : (tidaSpec r).Satisfies P Q := by
  have hM : (10 : ℝ) ^ (((40 : ℚ) : ℝ) / 10) = 10 ^ 4 := by
    rw [show ((40 : ℚ) : ℝ) / 10 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨c, hc, h.mono ?_ ?_ hL hLr (by positivity) hM.le⟩
  · have := Real.pi_gt_d6
    norm_num [tidaSpec]
    linarith
  · have := Real.pi_lt_d6
    norm_num [tidaSpec]
    linarith

/-- **The ripple reading.** No real-rational filter `P / Q` with `deg Q ≤ 2` has its squared gain
in `[c / 10 ^ (1 / 10), c]` on `[0, 2π · 1.04 MHz]` and at most `c / 10 ^ 4` on
`[2π · 4.53 MHz, ∞)`, for any reference level `c > 0`. -/
theorem not_meets_ripple_reading {P Q : ℝ[X]} (hQ : Q.natDegree ≤ 2) {c : ℝ} (hc : 0 < c) :
    ¬ MeetsGainSpec P Q (2 * π * 1040000) (2 * π * 4530000) (10 ^ ((1 : ℝ) / 10)) (10 ^ 4) c :=
  fun h => LowPassSpec.not_satisfies_of_minOrderCheck ripple_check hQ
    (satisfies_of_meetsGainSpec h hc (by positivity) (by norm_num))

/-- **The DC reading.** No real-rational filter `P / Q` with `deg Q ≤ 2` and nonzero DC gain has
its squared gain within `1 dB` of the DC gain on `[0, 2π · 1.04 MHz]` and `40 dB` below it on
`[2π · 4.53 MHz, ∞)`, with no pole on either band. -/
theorem not_meets_dc_reading {P Q : ℝ[X]} (hQ : Q.natDegree ≤ 2) (h0 : 0 < gainSq P Q 0)
    (hpass : ∀ ω ∈ Set.Icc 0 (2 * π * 1040000), aeval ((ω : ℂ) * I) Q ≠ 0 ∧
      gainSq P Q 0 / 10 ^ ((1 : ℝ) / 10) ≤ gainSq P Q ω ∧
      gainSq P Q ω ≤ gainSq P Q 0 * 10 ^ ((1 : ℝ) / 10))
    (hstop : ∀ ω ∈ Set.Ici (2 * π * 4530000), aeval ((ω : ℂ) * I) Q ≠ 0 ∧
      gainSq P Q ω ≤ gainSq P Q 0 / 10 ^ 4) : False := by
  set t : ℝ := 10 ^ ((1 : ℝ) / 10)
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by norm_num)
  have htt : (10 : ℝ) ^ ((2 : ℝ) / 10) = t * t := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hspec : MeetsGainSpec P Q (2 * π * 1040000) (2 * π * 4530000) (t * t) (10 ^ 4)
      (gainSq P Q 0 * t) := by
    refine ⟨fun ω hω => ?_, fun ω hω => ?_⟩
    · obtain ⟨hQ0, h1, h2⟩ := hpass ω hω
      refine ⟨hQ0, ?_, h2⟩
      rwa [mul_div_mul_right _ _ (by positivity : t ≠ 0)]
    · obtain ⟨hQ0, h1⟩ := hstop ω hω
      refine ⟨hQ0, h1.trans ?_⟩
      gcongr
      exact le_mul_of_one_le_right h0.le ht
  exact LowPassSpec.not_satisfies_of_minOrderCheck dc_check hQ
    (satisfies_of_meetsGainSpec hspec (by positivity) (by positivity) (by rw [← htt]; norm_num))

/-- **The half-power reading.** No real-rational filter `P / Q` with `deg Q ≤ 2` has its squared
gain in `[c / 2, c]` on `[0, 2π · 1.04 MHz]` and at most `c / 10 ^ 4` on `[2π · 4.53 MHz, ∞)`, for
any reference level `c > 0`. This is `1.04 MHz` read as a lower bound on the half-power
frequency. -/
theorem not_meets_halfPower_reading {P Q : ℝ[X]} (hQ : Q.natDegree ≤ 2) {c : ℝ} (hc : 0 < c) :
    ¬ MeetsGainSpec P Q (2 * π * 1040000) (2 * π * 4530000) 2 (10 ^ 4) c := by
  intro h
  have h2 : (2 : ℝ) ≤ 10 ^ ((((151 / 50 : ℚ)) : ℝ) / 10) := by
    exact_mod_cast (dbLe_eq_true_iff (x := 2) (L := 151 / 50)).mp (by decide +kernel) |>.2
  exact LowPassSpec.not_satisfies_of_minOrderCheck halfPower_check hQ
    (satisfies_of_meetsGainSpec h hc (by norm_num) h2)

/-- A first-order low-pass separates the two readings. The level 5 works but the gain never
exceeds 1 and is still 1/26 at the stopband edge. -/
example :
    let spec : LowPassSpec := ⟨1, 5, 10, 20⟩
    spec.Satisfies 1 (1 + X) ∧
      ¬ ∃ c > 0,
        MeetsGainSpec 1 (1 + X) spec.passEdge spec.stopEdge
          (10 ^ ((spec.ripple : ℝ) / 10)) (10 ^ ((spec.atten : ℝ) / 10)) c ∧
        ∃ ω ∈ Set.Icc (0 : ℝ) spec.passEdge, gainSq 1 (1 + X) ω = c := by
  intro spec
  have hp : (spec.passEdge : ℝ) = 1 := by norm_num [spec]
  have hs : (spec.stopEdge : ℝ) = 5 := by norm_num [spec]
  have hL : (10 : ℝ) ^ ((spec.ripple : ℝ) / 10) = 10 := by
    rw [show (spec.ripple : ℝ) / 10 = 1 by norm_num [spec], Real.rpow_one]
  have hM : (10 : ℝ) ^ ((spec.atten : ℝ) / 10) = 100 := by
    rw [show (spec.atten : ℝ) / 10 = 2 by norm_num [spec], Real.rpow_two]
    norm_num
  have hQ (ω : ℝ) : aeval ((ω : ℂ) * I) (1 + X : ℝ[X]) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hgain (ω : ℝ) : gainSq 1 (1 + X) ω = 1 / (1 + ω ^ 2) := by
    unfold gainSq
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq]
  constructor
  · refine ⟨5, by norm_num, ?_⟩
    rw [hp, hs, hL, hM]
    constructor
    · rintro ω ⟨h0, h1⟩
      refine ⟨hQ ω, ?_, ?_⟩
      · rw [hgain, le_div_iff₀ (by positivity)]
        nlinarith
      · rw [hgain, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ω]
    · intro ω hω
      change (5 : ℝ) ≤ ω at hω
      refine ⟨hQ ω, ?_⟩
      rw [hgain, div_le_iff₀ (by positivity)]
      nlinarith
  · rintro ⟨c, _, h, ω, _, hpeak⟩
    have hc : c ≤ 1 := by
      rw [← hpeak, hgain, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ω]
    have h5 := (h.stop 5 (by rw [hs]; exact le_rfl)).2
    rw [hgain, hM] at h5
    norm_num at h5
    linarith

end CslibFrontierTests.TIDA060021MinimumOrder
