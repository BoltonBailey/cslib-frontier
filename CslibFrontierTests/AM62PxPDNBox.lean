/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import all CslibFrontierTests.AM62PxPDN

/-! # Violation witnesses of the AM62Px PDN target over a tolerance box

Part of the pilot #9376, after `CslibFrontierTests.AM62PxPDN`: the `VDD_CORE` power-delivery
network of TI's AM62Px with the baseline decoupling of SPRAC76H Table 7-9 (p. 37), with its
parameters ranging over a box instead of fixed. An untrusted search (ngspice 45 driven by Python,
Monte Carlo and a directed corner search) found points of the box at which the banded target
`|Z| ≤ 12 / 20 / 40 mΩ` fails. Each point below is a netlist text with exact rational values,
and the kernel (`decide +kernel`) checks the violation with the point checker of the frequency
certificate (`RatLTI.pointOk` and the exact squared gain `RatLTI.sqGainAt`). Sampling can only
find violations; these theorems certify them. They say nothing about the points the search did
not visit.

## The box

Per **group** of parts of one value (the `0.1`, `1`, `2.2` and `10 µF` parts): every part of a
group has the same values, so the group is one lumped branch with `ESR / m`, `(ESL + loop) / m`
and `m C`, as in `lumpText`. Such a point is also a point of the per-part box, so a violation
found per group is a violation per part.

* ESR in `[10, 100] mΩ` and intrinsic ESL in `[0.5, 1] nH`: the "typical" ranges of SPRAC76H
  (p. 12, stated there for `1–100 nF` parts; applied to every group, an **assumption**).
* Loop inductance in `[0, 1.5 nH]`: Table 7-9, notes 2 and 8.
* Capacitance `C_nom · (1 + t) · (1 - d)` with tolerance `t ∈ [-20 %, +10 %]` and DC-bias
  derating `d ∈ [0, 30 %]`: **assumptions** (no part numbers or manufacturer data).
* `R_eff ∈ [1, 3] mΩ` (the maximum is Table 7-9's, note 7; the minimum is assumed),
  `R_VRM ∈ [1, 3] mΩ` and `L_VRM` plus spreading in `[1.3, 3.3] nH`: **assumptions** around the
  values `2 mΩ` and `2 nH + 0.3 nH` of `CslibFrontierTests.AM62PxPDN`.

## What is certified

For each text, `…Text_check` (stability and the checked realization), `…_point` (the point
certificate: `pointOk` accepts `ω`, and the exact squared admittance at `ω` is below the square of
the reciprocal target) and `…_impedance_gt`: a frequency `f` in the stated Table 7-9 band at which
the port impedance of the checked realization exceeds the band's target. The point check is the
certificate; `lt_impedance_of_point` turns it into the impedance bound, and each
`…_impedance_gt` checks only that `f = ω / (2π)` lies in its band.

* `w1Text`, the worst point found for the `12 mΩ` band: `|Z| ≈ 43.8 mΩ` at `0.59 MHz`.
* `w2Text`, for the `20 mΩ` band: `|Z| ≈ 98.6 mΩ` at `19.94 MHz`.
* `w3Text`, for the `40 mΩ` band: `|Z| ≈ 99.6 mΩ` at `20.03 MHz`.
* `esr10Text`, one parameter moved from `lumpText`: the `10 µF` ESR at `100 mΩ` gives
  `|Z| ≈ 15.9 mΩ` at `0.79 MHz`, against `12 mΩ`.

That `m` identical branches in parallel have the admittance of the lumped branch is **not
formalized here** (as for `lumpText`), so the theorems are about the lumped texts.

## Kernel cost (`decide +kernel`, one thread)

Per witness: the reading 0.3–0.5 s, `checkText` 1.1–1.3 s and the point check 2.9–3.0 s (the
rows check is under 0.2 s); about 21 s and 2.3 GB for the file.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNBox

open Set Matrix Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.AM62PxPDN

/-! ### From a point certificate to the impedance -/

/-- **A point certificate bounds the impedance from below.** If `pointOk` accepts `ω` and the
exact squared admittance `G.sqGainAt 0 0 ω` is positive and below `(1 / c)²`, then at
`f = ω / (2π)` the port impedance of a realization equal to `G.toSystem` exceeds `c`. Whether `f`
lies in a given band is left to the caller. -/
theorem lt_impedance_of_point {n : ℕ} {G : RatLTI n 1 1} {S : LTISystem (Fin n) (Fin 1) (Fin 1)}
    (hS : S = G.toSystem) {B : FreqBand} {ω c : ℚ} (hc : 0 < c)
    (h : G.pointOk B ω = true ∧ 0 < G.sqGainAt 0 0 ω ∧ G.sqGainAt 0 0 ω < (1 / c) ^ 2) :
    (c : ℝ) < ‖impedance S (ω / (2 * π))‖ := by
  obtain ⟨hp, h0, h1⟩ := h
  have hx := (G.sq_norm_eq_sqGainAt hp 0 0).2.2
  have h0' := (Rat.cast_pos (K := ℝ)).2 h0
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  push_cast at h1'
  have hw : 2 * π * ((ω : ℝ) / (2 * π)) = (ω : ℝ) := by field_simp
  rw [impedance, hw, hS, norm_neg, norm_inv]
  exact lt_inv_of_sq_eq (norm_nonneg _) hx h0' h1' (by exact_mod_cast hc)

/-! ### `w1Text` -/

/-- The worst point found for the `12 mΩ` band (lumped per group): every part at the lowest ESR and
ESL, no loop inductance, `-20 %` tolerance and `30 %` derating, with `R_eff = R_VRM = 1 mΩ` and
`L_VRM = 3.3 nH`. -/
def w1Text : String := ".title AM62Px VDD_CORE PDN, box point w1, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 1m
LVRM s1 s2 3.3n
RVRM s2 0 1m
* 5 x 100n: ESR 10m, ESL 0.5n + loop 0n, tolerance -20 %, derating 30 %
R100N load 100na 2m
L100N 100na 100nb 0.1n
C100N 100nb 0 0.28u
* 16 x 1u: ESR 10m, ESL 0.5n + loop 0n, tolerance -20 %, derating 30 %
R1U load 1ua 0.625m
L1U 1ua 1ub 0.03125n
C1U 1ub 0 8.96u
* 1 x 2.2u: ESR 10m, ESL 0.5n + loop 0n, tolerance -20 %, derating 30 %
R2U2 load 2u2a 10m
L2U2 2u2a 2u2b 0.5n
C2U2 2u2b 0 1.232u
* 2 x 10u: ESR 10m, ESL 0.5n + loop 0n, tolerance -20 %, derating 30 %
R10U load 10ua 5m
L10U 10ua 10ub 0.25n
C10U 10ub 0 11.2u
.probe i V1
.end
"

/-- The netlist that `w1Text` describes. -/
abbrev w1Parsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (1/1000)⟩, ⟨2, 3,
    .inductor (33/10000000000)⟩, ⟨3, 0, .resistor (1/1000)⟩, ⟨1, 4, .resistor (1/500)⟩, ⟨4, 5,
    .inductor (1/10000000000)⟩, ⟨5, 0, .capacitor (7/25000000)⟩, ⟨1, 6, .resistor (1/1600)⟩, ⟨6,
    7, .inductor (1/32000000000)⟩, ⟨7, 0, .capacitor (7/781250)⟩, ⟨1, 8, .resistor (1/100)⟩, ⟨8,
    9, .inductor (1/2000000000)⟩, ⟨9, 0, .capacitor (77/62500000)⟩, ⟨1, 10, .resistor (1/200)⟩,
    ⟨10, 11, .inductor (1/4000000000)⟩, ⟨11, 0, .capacitor (7/625000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `w1Text`.** -/
theorem w1Text_parse : parse w1Text = .ok w1Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `w1Text`. -/
def w1Cert : NetlistCert where
  dec := {
    k := 9
    r := 18
    T := [[(23, 1)], [(13, 1)], [(17, 1)], [(20, 1)], [(26, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(18, 1)], [(21,
    1)], [(24, 1)]]
    Tᵢ := [[(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(1, 1)], [(22, 1)], [(23, 1)], [(5,
    1)], [(2, 1)], [(24, 1)], [(6, 1)], [(3, 1)], [(25, 1)], [(7, 1)], [(0, 1)], [(26, 1)], [(8,
    1)], [(4, 1)]]
    U := [[(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(2, 1)], [(24, 1)], [(3, 1)], [(25, 1)],
    [(0, 1)], [(26, 1)], [(4, 1)], [(9, 1)], [(10, 1)], [(1, 1)], [(11, 1)], [(12, 1)], [(5, 1)],
    [(13, 1)], [(14, 1)], [(6, 1)], [(15, 1)], [(16, 1)], [(7, 1)], [(17, 1)], [(18, 1)], [(8,
    1)], [(19, 1)]]
    Uᵢ := [[(8, 1)], [(13, 1)], [(4, 1)], [(6, 1)], [(10, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(21,
    1)], [(23, 1)], [(24, 1)], [(26, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7,
    1)], [(9, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UE := [[(0, (77/62500000 : ℚ))], [(1, (33/10000000000 : ℚ))], [(2, (7/25000000 : ℚ))], [(3,
    (7/781250 : ℚ))], [(4, (7/625000 : ℚ))], [(5, (1/10000000000 : ℚ))], [(6,
    (1/32000000000 : ℚ))], [(7, (1/2000000000 : ℚ))], [(8, (1/4000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(1, (-1/1000 : ℚ)), (11, (-1)), (12, 1)], [(2,
    (1/1000 : ℚ)), (13, 1)], [(3, (-1/500 : ℚ)), (11, (-1)), (14, 1)], [(5, (-1/1600 : ℚ)), (11,
    (-1)), (15, 1)], [(7, (-1/100 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/200 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(1, 1), (5, 1), (6, 1), (7, 1), (8, 1)], [(1, (-1))], [(1, (-1))], [(5, (-1))], [(5,
    (-1))], [(6, (-1))], [(6, (-1))], [(7, (-1))], [(7, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(1, (1/1000 : ℚ))], [(1, (-1/1000 : ℚ))], [(5, (1/500 : ℚ))], [(6, (1/1600 : ℚ))], [(7,
    (1/100 : ℚ))], [(8, (1/200 : ℚ))]]
    A := [[0, 0, 0, 0, 0, 0, 0, (62500000/77 : ℚ), 0], [0, (-20000000/33 : ℚ), 0, 0, 0, 0, 0, 0,
    0], [0, 0, 0, 0, 0, (25000000/7 : ℚ), 0, 0, 0], [0, 0, 0, 0, 0, 0, (781250/7 : ℚ), 0, 0], [0,
    0, 0, 0, 0, 0, 0, 0, (625000/7 : ℚ)], [0, 0, (-10000000000), 0, 0, (-20000000), 0, 0, 0], [0,
    0, 0, (-32000000000), 0, 0, (-20000000), 0, 0], [(-2000000000), 0, 0, 0, 0, 0, 0,
    (-20000000), 0], [0, 0, 0, 0, (-4000000000), 0, 0, 0, (-20000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))]]
            B := [[], [(0, (10000000000/33 : ℚ))], [], [], [], [(0, 10000000000)], [(0,
    32000000000)], [(0, 2000000000)], [(0, 4000000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(1540779/25000000000 : ℚ), 0, 0, 0, 0, 0, 0, (1/4000000000 : ℚ), 0], [0,
    (33/40000000 : ℚ), 0, 0, 0, 0, 0, 0, 0], [0, 0, (218829/3125000000 : ℚ), 0, 0,
    (1/20000000000 : ℚ), 0, 0, 0], [0, 0, 0, (35840139/5000000000 : ℚ), 0, 0,
    (1/64000000000 : ℚ), 0, 0], [0, 0, 0, 0, (1120053/1000000000 : ℚ), 0, 0, 0,
    (1/8000000000 : ℚ)], [0, 0, (1/20000000000 : ℚ), 0, 0, (2801/112000000000 : ℚ), 0, 0, 0], [0,
    0, 0, (1/64000000000 : ℚ), 0, 0, (286721/11468800000000 : ℚ), 0, 0], [(1/4000000000 : ℚ), 0,
    0, 0, 0, 0, 0, (493/19712000000 : ℚ), 0], [0, 0, 0, 0, (1/8000000000 : ℚ), 0, 0, 0,
    (44801/1792000000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, (5/7002528 : ℚ), 0, 0,
    1], [0, 0, 0, (5/2293768896 : ℚ), 0, 0, 1], [(25/6163116 : ℚ), 0, 0, 0, 0, 0, 0, 1], [0, 0,
    0, 0, (1/8960424 : ℚ), 0, 0, 0, 1]], [(1540779/25000000000 : ℚ), (33/40000000 : ℚ),
    (218829/3125000000 : ℚ), (35840139/5000000000 : ℚ), (1120053/1000000000 : ℚ),
    (196140809/7842831360000000 : ℚ), (2055224098841/82208677232640000000 : ℚ),
    (3798020081/151859178240000000 : ℚ), (2007179777/80285399040000000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `w1Text` is
exponentially stable, with the checked realization `w1Parsed.netlist.sparseRealization`. -/
theorem w1Text_check : checkText w1Text w1Cert = true := by decide +kernel

/-- The checked realization of `w1Text` as a rational model. -/
def w1LTI : RatLTI 9 1 1 where
  A := w1Cert.dec.A
  B := [[0], [(10000000000/33 : ℚ)], [0], [0], [0], [10000000000], [32000000000], [2000000000],
    [4000000000]]
  C := [[0, (-1), 0, 0, 0, (-1), (-1), (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `w1Text`
agree with `w1LTI`. -/
theorem w1_rows :
    eqSparse w1Cert.real.B (sparseOfRows w1LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows w1Cert.dec
        (w1Parsed.netlist.probeSparse w1Parsed.probes)) (sparseOfRows w1LTI.C) = true ∧
      eqSparse (w1Cert.real.feedthroughRows w1Cert.dec
        (w1Parsed.netlist.probeSparse w1Parsed.probes)) (sparseOfRows w1LTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `w1Text` is the rational model `w1LTI`.** -/
theorem w1_realization :
    w1Parsed.netlist.sparseRealization w1Cert.dec w1Cert.real w1Parsed.probes =
      w1LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse w1_rows.1,
    realOfSparse_eq_of_eqSparse w1_rows.2.1, realOfSparse_eq_of_eqSparse w1_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The one-point band `{ω = 3710357}` rad/s (about `0.5905 MHz`). -/
def w1Band : FreqBand := ⟨3710357, some 3710357⟩

/-- The exact squared admittance at the witness is positive and below `(1 / 12 mΩ)²`
(it is `|Y|² ≈ 521.661 S²`, so `|Z| ≈ 43.783 mΩ`). -/
theorem w1_point : w1LTI.pointOk w1Band 3710357 = true ∧
    0 < w1LTI.sqGainAt 0 0 3710357 ∧
      w1LTI.sqGainAt 0 0 3710357 < (1 / (12 / 1000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The `up to 1 MHz` band of Table 7-9 fails at this point of the box**: at
`f = 3710357 / (2π)` Hz (about `0.5905 MHz`), the port impedance of the checked realization of the
circuit read from `w1Text` exceeds `12 mΩ`. -/
theorem w1_impedance_gt : ∃ f : ℝ, 0 ≤ f ∧ f ≤ 10 ^ 6 ∧
    12 / 1000 < ‖impedance (w1Parsed.netlist.sparseRealization w1Cert.dec w1Cert.real
      w1Parsed.probes) f‖ := by
  refine ⟨3710357 / (2 * π), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have h := lt_impedance_of_point w1_realization (by norm_num) w1_point
  push_cast at h
  exact h

/-! ### `w2Text` -/

/-- The worst point found for the `20 mΩ` band (lumped per group): an anti-resonance between the
`0.1 µF` group (lowest ESL, no loop, `-19.2 %` tolerance and `30 %` derating) and the larger parts
(highest ESL and loop, `+10 %`, no derating), all ESRs `10 mΩ`, with `R_eff = R_VRM = 1 mΩ` and
`L_VRM = 3.3 nH`. -/
def w2Text : String := ".title AM62Px VDD_CORE PDN, box point w2, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 1m
LVRM s1 s2 3.3n
RVRM s2 0 1m
* 5 x 100n: ESR 10m, ESL 0.5n + loop 0n, tolerance -19.2 %, derating 30 %
R100N load 100na 2m
L100N 100na 100nb 0.1n
C100N 100nb 0 0.2828u
* 16 x 1u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R1U load 1ua 0.625m
L1U 1ua 1ub 0.15625n
C1U 1ub 0 17.6u
* 1 x 2.2u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R2U2 load 2u2a 10m
L2U2 2u2a 2u2b 2.5n
C2U2 2u2b 0 2.42u
* 2 x 10u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R10U load 10ua 5m
L10U 10ua 10ub 1.25n
C10U 10ub 0 22u
.probe i V1
.end
"

/-- The netlist that `w2Text` describes. -/
abbrev w2Parsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (1/1000)⟩, ⟨2, 3,
    .inductor (33/10000000000)⟩, ⟨3, 0, .resistor (1/1000)⟩, ⟨1, 4, .resistor (1/500)⟩, ⟨4, 5,
    .inductor (1/10000000000)⟩, ⟨5, 0, .capacitor (707/2500000000)⟩, ⟨1, 6, .resistor (1/1600)⟩,
    ⟨6, 7, .inductor (1/6400000000)⟩, ⟨7, 0, .capacitor (11/625000)⟩, ⟨1, 8, .resistor (1/100)⟩,
    ⟨8, 9, .inductor (1/400000000)⟩, ⟨9, 0, .capacitor (121/50000000)⟩, ⟨1, 10,
    .resistor (1/200)⟩, ⟨10, 11, .inductor (1/800000000)⟩, ⟨11, 0, .capacitor (11/500000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `w2Text`.** -/
theorem w2Text_parse : parse w2Text = .ok w2Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `w2Text`. -/
def w2Cert : NetlistCert where
  dec := {
    k := 9
    r := 18
    T := [[(17, 1)], [(23, 1)], [(13, 1)], [(20, 1)], [(26, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(18, 1)], [(21,
    1)], [(24, 1)]]
    Tᵢ := [[(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(2, 1)], [(22, 1)], [(23, 1)], [(5,
    1)], [(0, 1)], [(24, 1)], [(6, 1)], [(3, 1)], [(25, 1)], [(7, 1)], [(1, 1)], [(26, 1)], [(8,
    1)], [(4, 1)]]
    U := [[(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(0, 1)], [(24, 1)], [(3, 1)], [(25, 1)],
    [(1, 1)], [(26, 1)], [(4, 1)], [(9, 1)], [(10, 1)], [(2, 1)], [(11, 1)], [(12, 1)], [(5, 1)],
    [(13, 1)], [(14, 1)], [(6, 1)], [(15, 1)], [(16, 1)], [(7, 1)], [(17, 1)], [(18, 1)], [(8,
    1)], [(19, 1)]]
    Uᵢ := [[(4, 1)], [(8, 1)], [(13, 1)], [(6, 1)], [(10, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(21,
    1)], [(23, 1)], [(24, 1)], [(26, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7,
    1)], [(9, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UE := [[(0, (707/2500000000 : ℚ))], [(1, (121/50000000 : ℚ))], [(2, (33/10000000000 : ℚ))],
    [(3, (11/625000 : ℚ))], [(4, (11/500000 : ℚ))], [(5, (1/10000000000 : ℚ))], [(6,
    (1/6400000000 : ℚ))], [(7, (1/400000000 : ℚ))], [(8, (1/800000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(1, (-1/1000 : ℚ)), (11, (-1)), (12, 1)], [(2,
    (1/1000 : ℚ)), (13, 1)], [(3, (-1/500 : ℚ)), (11, (-1)), (14, 1)], [(5, (-1/1600 : ℚ)), (11,
    (-1)), (15, 1)], [(7, (-1/100 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/200 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(2, 1), (5, 1), (6, 1), (7, 1), (8, 1)], [(2, (-1))], [(2, (-1))], [(5, (-1))], [(5,
    (-1))], [(6, (-1))], [(6, (-1))], [(7, (-1))], [(7, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(2, (1/1000 : ℚ))], [(2, (-1/1000 : ℚ))], [(5, (1/500 : ℚ))], [(6, (1/1600 : ℚ))], [(7,
    (1/100 : ℚ))], [(8, (1/200 : ℚ))]]
    A := [[0, 0, 0, 0, 0, (2500000000/707 : ℚ), 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
    (50000000/121 : ℚ), 0], [0, 0, (-20000000/33 : ℚ), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
    (625000/11 : ℚ), 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, (500000/11 : ℚ)], [(-10000000000), 0, 0, 0,
    0, (-20000000), 0, 0, 0], [0, 0, 0, (-6400000000), 0, 0, (-4000000), 0, 0], [0, (-400000000),
    0, 0, 0, 0, 0, (-4000000), 0], [0, 0, 0, 0, (-800000000), 0, 0, 0, (-4000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))]]
            B := [[], [], [(0, (10000000000/33 : ℚ))], [], [], [(0, 10000000000)], [(0,
    6400000000)], [(0, 400000000)], [(0, 800000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(176813207/2500000000000 : ℚ), 0, 0, 0, 0, (1/20000000000 : ℚ), 0, 0, 0], [0,
    (1211371/10000000000 : ℚ), 0, 0, 0, 0, 0, (1/800000000 : ℚ), 0], [0, 0, (33/40000000 : ℚ), 0,
    0, 0, 0, 0, 0], [0, 0, 0, (28160261/2000000000 : ℚ), 0, 0, (1/12800000000 : ℚ), 0, 0], [0, 0,
    0, 0, (110009/50000000 : ℚ), 0, 0, 0, (1/1600000000 : ℚ)], [(1/20000000000 : ℚ), 0, 0, 0, 0,
    (2829/113120000000 : ℚ), 0, 0, 0], [0, 0, 0, (1/12800000000 : ℚ), 0, 0,
    (112641/901120000000 : ℚ), 0, 0], [0, (1/800000000 : ℚ), 0, 0, 0, 0, 0, (969/7744000000 : ℚ),
    0], [0, 0, 0, 0, (1/1600000000 : ℚ), 0, 0, 0, (17601/140800000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [(125/176813207 : ℚ), 0, 0,
    0, 0, 1], [0, 0, 0, (5/901128352 : ℚ), 0, 0, 1], [0, (25/2422742 : ℚ), 0, 0, 0, 0, 0, 1], [0,
    0, 0, 0, (1/3520288 : ℚ), 0, 0, 0, 1]], [(176813207/2500000000000 : ℚ),
    (1211371/10000000000 : ℚ), (33/40000000 : ℚ), (28160261/2000000000 : ℚ),
    (110009/50000000 : ℚ), (62525570237/2500138746980000000 : ℚ),
    (317199995929/2537577439232000000 : ℚ), (586909189/4690428512000000 : ℚ),
    (61960589/495656550400000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `w2Text` is
exponentially stable, with the checked realization `w2Parsed.netlist.sparseRealization`. -/
theorem w2Text_check : checkText w2Text w2Cert = true := by decide +kernel

/-- The checked realization of `w2Text` as a rational model. -/
def w2LTI : RatLTI 9 1 1 where
  A := w2Cert.dec.A
  B := [[0], [0], [(10000000000/33 : ℚ)], [0], [0], [10000000000], [6400000000], [400000000],
    [800000000]]
  C := [[0, 0, (-1), 0, 0, (-1), (-1), (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `w2Text`
agree with `w2LTI`. -/
theorem w2_rows :
    eqSparse w2Cert.real.B (sparseOfRows w2LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows w2Cert.dec
        (w2Parsed.netlist.probeSparse w2Parsed.probes)) (sparseOfRows w2LTI.C) = true ∧
      eqSparse (w2Cert.real.feedthroughRows w2Cert.dec
        (w2Parsed.netlist.probeSparse w2Parsed.probes)) (sparseOfRows w2LTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `w2Text` is the rational model `w2LTI`.** -/
theorem w2_realization :
    w2Parsed.netlist.sparseRealization w2Cert.dec w2Cert.real w2Parsed.probes =
      w2LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse w2_rows.1,
    realOfSparse_eq_of_eqSparse w2_rows.2.1, realOfSparse_eq_of_eqSparse w2_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The one-point band `{ω = 125257029}` rad/s (about `19.9353 MHz`). -/
def w2Band : FreqBand := ⟨125257029, some 125257029⟩

/-- The exact squared admittance at the witness is positive and below `(1 / 20 mΩ)²`
(it is `|Y|² ≈ 102.825 S²`, so `|Z| ≈ 98.617 mΩ`). -/
theorem w2_point : w2LTI.pointOk w2Band 125257029 = true ∧
    0 < w2LTI.sqGainAt 0 0 125257029 ∧
      w2LTI.sqGainAt 0 0 125257029 < (1 / (20 / 1000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The `1–20 MHz` band of Table 7-9 fails at this point of the box**: at
`f = 125257029 / (2π)` Hz (about `19.9353 MHz`),
    the port impedance of the checked realization of the
circuit read from `w2Text` exceeds `20 mΩ`. -/
theorem w2_impedance_gt : ∃ f : ℝ, 10 ^ 6 ≤ f ∧ f ≤ 2 * 10 ^ 7 ∧
    20 / 1000 < ‖impedance (w2Parsed.netlist.sparseRealization w2Cert.dec w2Cert.real
      w2Parsed.probes) f‖ := by
  refine ⟨125257029 / (2 * π), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have h := lt_impedance_of_point w2_realization (by norm_num) w2_point
  push_cast at h
  exact h

/-! ### `w3Text` -/

/-- The worst point found for the `40 mΩ` band (lumped per group): as `w2Text`, with the `0.1 µF`
tolerance at `-20 %`, which moves the anti-resonance just above `20 MHz`. -/
def w3Text : String := ".title AM62Px VDD_CORE PDN, box point w3, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 1m
LVRM s1 s2 3.3n
RVRM s2 0 1m
* 5 x 100n: ESR 10m, ESL 0.5n + loop 0n, tolerance -20 %, derating 30 %
R100N load 100na 2m
L100N 100na 100nb 0.1n
C100N 100nb 0 0.28u
* 16 x 1u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R1U load 1ua 0.625m
L1U 1ua 1ub 0.15625n
C1U 1ub 0 17.6u
* 1 x 2.2u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R2U2 load 2u2a 10m
L2U2 2u2a 2u2b 2.5n
C2U2 2u2b 0 2.42u
* 2 x 10u: ESR 10m, ESL 1n + loop 1.5n, tolerance 10 %, derating 0 %
R10U load 10ua 5m
L10U 10ua 10ub 1.25n
C10U 10ub 0 22u
.probe i V1
.end
"

/-- The netlist that `w3Text` describes. -/
abbrev w3Parsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (1/1000)⟩, ⟨2, 3,
    .inductor (33/10000000000)⟩, ⟨3, 0, .resistor (1/1000)⟩, ⟨1, 4, .resistor (1/500)⟩, ⟨4, 5,
    .inductor (1/10000000000)⟩, ⟨5, 0, .capacitor (7/25000000)⟩, ⟨1, 6, .resistor (1/1600)⟩, ⟨6,
    7, .inductor (1/6400000000)⟩, ⟨7, 0, .capacitor (11/625000)⟩, ⟨1, 8, .resistor (1/100)⟩, ⟨8,
    9, .inductor (1/400000000)⟩, ⟨9, 0, .capacitor (121/50000000)⟩, ⟨1, 10, .resistor (1/200)⟩,
    ⟨10, 11, .inductor (1/800000000)⟩, ⟨11, 0, .capacitor (11/500000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `w3Text`.** -/
theorem w3Text_parse : parse w3Text = .ok w3Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `w3Text`. -/
def w3Cert : NetlistCert where
  dec := {
    k := 9
    r := 18
    T := [[(23, 1)], [(13, 1)], [(20, 1)], [(26, 1)], [(17, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(18, 1)], [(21,
    1)], [(24, 1)]]
    Tᵢ := [[(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(1, 1)], [(22, 1)], [(23, 1)], [(5,
    1)], [(4, 1)], [(24, 1)], [(6, 1)], [(2, 1)], [(25, 1)], [(7, 1)], [(0, 1)], [(26, 1)], [(8,
    1)], [(3, 1)]]
    U := [[(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(4, 1)], [(24, 1)], [(2, 1)], [(25, 1)],
    [(0, 1)], [(26, 1)], [(3, 1)], [(9, 1)], [(10, 1)], [(1, 1)], [(11, 1)], [(12, 1)], [(5, 1)],
    [(13, 1)], [(14, 1)], [(6, 1)], [(15, 1)], [(16, 1)], [(7, 1)], [(17, 1)], [(18, 1)], [(8,
    1)], [(19, 1)]]
    Uᵢ := [[(8, 1)], [(13, 1)], [(6, 1)], [(10, 1)], [(4, 1)], [(16, 1)], [(19, 1)], [(22, 1)],
    [(25, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(21,
    1)], [(23, 1)], [(24, 1)], [(26, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7,
    1)], [(9, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UE := [[(0, (121/50000000 : ℚ))], [(1, (33/10000000000 : ℚ))], [(2, (11/625000 : ℚ))], [(3,
    (11/500000 : ℚ))], [(4, (7/25000000 : ℚ))], [(5, (1/10000000000 : ℚ))], [(6,
    (1/6400000000 : ℚ))], [(7, (1/400000000 : ℚ))], [(8, (1/800000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(1, (-1/1000 : ℚ)), (11, (-1)), (12, 1)], [(2,
    (1/1000 : ℚ)), (13, 1)], [(3, (-1/500 : ℚ)), (11, (-1)), (14, 1)], [(5, (-1/1600 : ℚ)), (11,
    (-1)), (15, 1)], [(7, (-1/100 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/200 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(1, 1), (5, 1), (6, 1), (7, 1), (8, 1)], [(1, (-1))], [(1, (-1))], [(5, (-1))], [(5,
    (-1))], [(6, (-1))], [(6, (-1))], [(7, (-1))], [(7, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(1, (1/1000 : ℚ))], [(1, (-1/1000 : ℚ))], [(5, (1/500 : ℚ))], [(6, (1/1600 : ℚ))], [(7,
    (1/100 : ℚ))], [(8, (1/200 : ℚ))]]
    A := [[0, 0, 0, 0, 0, 0, 0, (50000000/121 : ℚ), 0], [0, (-20000000/33 : ℚ), 0, 0, 0, 0, 0, 0,
    0], [0, 0, 0, 0, 0, 0, (625000/11 : ℚ), 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, (500000/11 : ℚ)], [0,
    0, 0, 0, 0, (25000000/7 : ℚ), 0, 0, 0], [0, 0, 0, 0, (-10000000000), (-20000000), 0, 0, 0],
    [0, 0, (-6400000000), 0, 0, 0, (-4000000), 0, 0], [(-400000000), 0, 0, 0, 0, 0, 0,
    (-4000000), 0], [0, 0, 0, (-800000000), 0, 0, 0, 0, (-4000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))]]
            B := [[], [(0, (10000000000/33 : ℚ))], [], [], [], [(0, 10000000000)], [(0,
    6400000000)], [(0, 400000000)], [(0, 800000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(1211371/10000000000 : ℚ), 0, 0, 0, 0, 0, 0, (1/800000000 : ℚ), 0], [0,
    (33/40000000 : ℚ), 0, 0, 0, 0, 0, 0, 0], [0, 0, (28160261/2000000000 : ℚ), 0, 0, 0,
    (1/12800000000 : ℚ), 0, 0], [0, 0, 0, (110009/50000000 : ℚ), 0, 0, 0, 0, (1/1600000000 : ℚ)],
    [0, 0, 0, 0, (218829/3125000000 : ℚ), (1/20000000000 : ℚ), 0, 0, 0], [0, 0, 0, 0,
    (1/20000000000 : ℚ), (2801/112000000000 : ℚ), 0, 0, 0], [0, 0, (1/12800000000 : ℚ), 0, 0, 0,
    (112641/901120000000 : ℚ), 0, 0], [(1/800000000 : ℚ), 0, 0, 0, 0, 0, 0, (969/7744000000 : ℚ),
    0], [0, 0, 0, (1/1600000000 : ℚ), 0, 0, 0, 0, (17601/140800000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, (5/7002528 : ℚ),
    1], [0, 0, (5/901128352 : ℚ), 0, 0, 0, 1], [(25/2422742 : ℚ), 0, 0, 0, 0, 0, 0, 1], [0, 0, 0,
    (1/3520288 : ℚ), 0, 0, 0, 0, 1]], [(1211371/10000000000 : ℚ), (33/40000000 : ℚ),
    (28160261/2000000000 : ℚ), (110009/50000000 : ℚ), (218829/3125000000 : ℚ),
    (196140809/7842831360000000 : ℚ), (317199995929/2537577439232000000 : ℚ),
    (586909189/4690428512000000 : ℚ), (61960589/495656550400000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `w3Text` is
exponentially stable, with the checked realization `w3Parsed.netlist.sparseRealization`. -/
theorem w3Text_check : checkText w3Text w3Cert = true := by decide +kernel

/-- The checked realization of `w3Text` as a rational model. -/
def w3LTI : RatLTI 9 1 1 where
  A := w3Cert.dec.A
  B := [[0], [(10000000000/33 : ℚ)], [0], [0], [0], [10000000000], [6400000000], [400000000],
    [800000000]]
  C := [[0, (-1), 0, 0, 0, (-1), (-1), (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `w3Text`
agree with `w3LTI`. -/
theorem w3_rows :
    eqSparse w3Cert.real.B (sparseOfRows w3LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows w3Cert.dec
        (w3Parsed.netlist.probeSparse w3Parsed.probes)) (sparseOfRows w3LTI.C) = true ∧
      eqSparse (w3Cert.real.feedthroughRows w3Cert.dec
        (w3Parsed.netlist.probeSparse w3Parsed.probes)) (sparseOfRows w3LTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `w3Text` is the rational model `w3LTI`.** -/
theorem w3_realization :
    w3Parsed.netlist.sparseRealization w3Cert.dec w3Cert.real w3Parsed.probes =
      w3LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse w3_rows.1,
    realOfSparse_eq_of_eqSparse w3_rows.2.1, realOfSparse_eq_of_eqSparse w3_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The one-point band `{ω = 125878411}` rad/s (about `20.0342 MHz`). -/
def w3Band : FreqBand := ⟨125878411, some 125878411⟩

/-- The exact squared admittance at the witness is positive and below `(1 / 40 mΩ)²`
(it is `|Y|² ≈ 100.764 S²`, so `|Z| ≈ 99.620 mΩ`). -/
theorem w3_point : w3LTI.pointOk w3Band 125878411 = true ∧
    0 < w3LTI.sqGainAt 0 0 125878411 ∧
      w3LTI.sqGainAt 0 0 125878411 < (1 / (40 / 1000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The `20–50 MHz` band of Table 7-9 fails at this point of the box**: at
`f = 125878411 / (2π)` Hz (about `20.0342 MHz`),
    the port impedance of the checked realization of the
circuit read from `w3Text` exceeds `40 mΩ`. -/
theorem w3_impedance_gt : ∃ f : ℝ, 2 * 10 ^ 7 ≤ f ∧ f ≤ 5 * 10 ^ 7 ∧
    40 / 1000 < ‖impedance (w3Parsed.netlist.sparseRealization w3Cert.dec w3Cert.real
      w3Parsed.probes) f‖ := by
  refine ⟨125878411 / (2 * π), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have h := lt_impedance_of_point w3_realization (by norm_num) w3_point
  push_cast at h
  exact h

/-! ### `esr10Text` -/

/-- `lumpText` with the ESR of the `10 µF` parts at `100 mΩ`, the top of the SPRAC76H p. 12 range
(one parameter moved from #9437's values). -/
def esr10Text : String := ".title AM62Px VDD_CORE PDN, 10u ESR 100m, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 3m
LVRM s1 s2 2.3n
RVRM s2 0 2m
* 5 x 100n: ESR 40m, ESL 0.5n + loop 1.5n, tolerance 0 %, derating 10 %
R100N load 100na 8m
L100N 100na 100nb 0.4n
C100N 100nb 0 0.45u
* 16 x 1u: ESR 20m, ESL 0.6n + loop 1.5n, tolerance 0 %, derating 10 %
R1U load 1ua 1.25m
L1U 1ua 1ub 0.13125n
C1U 1ub 0 14.4u
* 1 x 2.2u: ESR 15m, ESL 0.8n + loop 1.5n, tolerance 0 %, derating 10 %
R2U2 load 2u2a 15m
L2U2 2u2a 2u2b 2.3n
C2U2 2u2b 0 1.98u
* 2 x 10u: ESR 100m, ESL 1n + loop 1.5n, tolerance 0 %, derating 10 %
R10U load 10ua 50m
L10U 10ua 10ub 1.25n
C10U 10ub 0 18u
.probe i V1
.end
"

/-- The netlist that `esr10Text` describes. -/
abbrev esr10Parsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (3/1000)⟩, ⟨2, 3,
    .inductor (23/10000000000)⟩, ⟨3, 0, .resistor (1/500)⟩, ⟨1, 4, .resistor (1/125)⟩, ⟨4, 5,
    .inductor (1/2500000000)⟩, ⟨5, 0, .capacitor (9/20000000)⟩, ⟨1, 6, .resistor (1/800)⟩, ⟨6, 7,
    .inductor (21/160000000000)⟩, ⟨7, 0, .capacitor (9/625000)⟩, ⟨1, 8, .resistor (3/200)⟩, ⟨8,
    9, .inductor (23/10000000000)⟩, ⟨9, 0, .capacitor (99/50000000)⟩, ⟨1, 10, .resistor (1/20)⟩,
    ⟨10, 11, .inductor (1/800000000)⟩, ⟨11, 0, .capacitor (9/500000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `esr10Text`.** -/
theorem esr10Text_parse : parse esr10Text = .ok esr10Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `esr10Text`. -/
def esr10Cert : NetlistCert where
  dec := {
    k := 9
    r := 18
    T := [[(23, 1)], [(13, 1)], [(19, 1)], [(22, 1)], [(17, 1)], [(20, 1)], [(26, 1)], [(16, 1)],
    [(25, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(18, 1)], [(21,
    1)], [(24, 1)]]
    Tᵢ := [[(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(1, 1)], [(22, 1)], [(23, 1)], [(7,
    1)], [(4, 1)], [(24, 1)], [(2, 1)], [(5, 1)], [(25, 1)], [(3, 1)], [(0, 1)], [(26, 1)], [(8,
    1)], [(6, 1)]]
    U := [[(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(4, 1)], [(24, 1)], [(5, 1)], [(25, 1)],
    [(0, 1)], [(26, 1)], [(6, 1)], [(9, 1)], [(10, 1)], [(1, 1)], [(11, 1)], [(12, 1)], [(7, 1)],
    [(13, 1)], [(14, 1)], [(2, 1)], [(15, 1)], [(16, 1)], [(3, 1)], [(17, 1)], [(18, 1)], [(8,
    1)], [(19, 1)]]
    Uᵢ := [[(8, 1)], [(13, 1)], [(19, 1)], [(22, 1)], [(4, 1)], [(6, 1)], [(10, 1)], [(16, 1)],
    [(25, 1)], [(11, 1)], [(12, 1)], [(14, 1)], [(15, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(21,
    1)], [(23, 1)], [(24, 1)], [(26, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7,
    1)], [(9, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UE := [[(0, (99/50000000 : ℚ))], [(1, (23/10000000000 : ℚ))], [(2, (21/160000000000 : ℚ))],
    [(3, (23/10000000000 : ℚ))], [(4, (9/20000000 : ℚ))], [(5, (9/625000 : ℚ))], [(6,
    (9/500000 : ℚ))], [(7, (1/2500000000 : ℚ))], [(8, (1/800000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(1, (-3/1000 : ℚ)), (11, (-1)), (12, 1)], [(2,
    (1/500 : ℚ)), (13, 1)], [(3, (-1/125 : ℚ)), (11, (-1)), (14, 1)], [(5, (-1/800 : ℚ)), (11,
    (-1)), (15, 1)], [(7, (-3/200 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/20 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(1, 1), (2, 1), (3, 1), (7, 1), (8, 1)], [(1, (-1))], [(1, (-1))], [(7, (-1))], [(7,
    (-1))], [(2, (-1))], [(2, (-1))], [(3, (-1))], [(3, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(1, (3/1000 : ℚ))], [(1, (-1/500 : ℚ))], [(7, (1/125 : ℚ))], [(2, (1/800 : ℚ))], [(3,
    (3/200 : ℚ))], [(8, (1/20 : ℚ))]]
    A := [[0, 0, 0, (50000000/99 : ℚ), 0, 0, 0, 0, 0], [0, (-50000000/23 : ℚ), 0, 0, 0, 0, 0, 0,
    0], [0, 0, (-200000000/21 : ℚ), 0, 0, (-160000000000/21 : ℚ), 0, 0, 0],
    [(-10000000000/23 : ℚ), 0, 0, (-150000000/23 : ℚ), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
    (20000000/9 : ℚ), 0], [0, 0, (625000/9 : ℚ), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0,
    (500000/9 : ℚ)], [0, 0, 0, 0, (-2500000000), 0, 0, (-20000000), 0], [0, 0, 0, 0, 0, 0,
    (-800000000), 0, (-40000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))]]
            B := [[], [(0, (10000000000/23 : ℚ))], [(0, (160000000000/21 : ℚ))], [(0,
    (10000000000/23 : ℚ))], [], [], [], [(0, 2500000000)], [(0, 800000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(3965491/60000000000 : ℚ), 0, 0, (23/20000000000 : ℚ), 0, 0, 0, 0, 0], [0,
    (23/100000000 : ℚ), 0, 0, 0, 0, 0, 0, 0], [0, 0, (5376049/102400000000000 : ℚ), 0, 0,
    (21/320000000000 : ℚ), 0, 0, 0], [(23/20000000000 : ℚ), 0, 0, (455929/5940000000000 : ℚ), 0,
    0, 0, 0, 0], [0, 0, 0, 0, (140759/5000000000 : ℚ), 0, 0, (1/5000000000 : ℚ), 0], [0, 0,
    (21/320000000000 : ℚ), 0, 0, (11520123/2000000000 : ℚ), 0, 0, 0], [0, 0, 0, 0, 0, 0,
    (14437/80000000 : ℚ), 0, (1/1600000000 : ℚ)], [0, 0, 0, 0, (1/5000000000 : ℚ), 0, 0,
    (563/22500000000 : ℚ), 0], [0, 0, 0, 0, 0, 0, (1/1600000000 : ℚ), 0, (14401/1152000000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [(69/3965491 : ℚ), 0, 0, 1], [0, 0, 0, 0, 1], [0, 0,
    (960/768007 : ℚ), 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, (1/140759 : ℚ), 0, 0, 1], [0,
    0, 0, 0, 0, 0, (1/288740 : ℚ), 0, 1]], [(3965491/60000000000 : ℚ), (23/100000000 : ℚ),
    (5376049/102400000000000 : ℚ), (4519954687/58887541350000000 : ℚ), (140759/5000000000 : ℚ),
    (1769507020947/307202800000000 : ℚ), (14437/80000000 : ℚ), (1267957/50673240000000 : ℚ),
    (207907201/16631424000000000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `esr10Text` is
exponentially stable, with the checked realization `esr10Parsed.netlist.sparseRealization`. -/
theorem esr10Text_check : checkText esr10Text esr10Cert = true := by decide +kernel

/-- The checked realization of `esr10Text` as a rational model. -/
def esr10LTI : RatLTI 9 1 1 where
  A := esr10Cert.dec.A
  B := [[0], [(10000000000/23 : ℚ)], [(160000000000/21 : ℚ)], [(10000000000/23 : ℚ)], [0], [0],
    [0], [2500000000], [800000000]]
  C := [[0, (-1), (-1), (-1), 0, 0, 0, (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `esr10Text`
agree with `esr10LTI`. -/
theorem esr10_rows :
    eqSparse esr10Cert.real.B (sparseOfRows esr10LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows esr10Cert.dec
        (esr10Parsed.netlist.probeSparse esr10Parsed.probes)) (sparseOfRows esr10LTI.C) = true ∧
      eqSparse (esr10Cert.real.feedthroughRows esr10Cert.dec
        (esr10Parsed.netlist.probeSparse esr10Parsed.probes)) (sparseOfRows esr10LTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `esr10Text` is the rational model `esr10LTI`.** -/
theorem esr10_realization :
    esr10Parsed.netlist.sparseRealization esr10Cert.dec esr10Cert.real esr10Parsed.probes =
      esr10LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse esr10_rows.1,
    realOfSparse_eq_of_eqSparse esr10_rows.2.1, realOfSparse_eq_of_eqSparse esr10_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The one-point band `{ω = 4933619}` rad/s (about `0.7852 MHz`). -/
def esr10Band : FreqBand := ⟨4933619, some 4933619⟩

/-- The exact squared admittance at the witness is positive and below `(1 / 12 mΩ)²`
(it is `|Y|² ≈ 3943.69 S²`, so `|Z| ≈ 15.924 mΩ`). -/
theorem esr10_point : esr10LTI.pointOk esr10Band 4933619 = true ∧
    0 < esr10LTI.sqGainAt 0 0 4933619 ∧
      esr10LTI.sqGainAt 0 0 4933619 < (1 / (12 / 1000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The `up to 1 MHz` band of Table 7-9 fails at this point of the box**: at
`f = 4933619 / (2π)` Hz (about `0.7852 MHz`), the port impedance of the checked realization of the
circuit read from `esr10Text` exceeds `12 mΩ`. -/
theorem esr10_impedance_gt : ∃ f : ℝ, 0 ≤ f ∧ f ≤ 10 ^ 6 ∧
    12 / 1000 < ‖impedance (esr10Parsed.netlist.sparseRealization esr10Cert.dec esr10Cert.real
      esr10Parsed.probes) f‖ := by
  refine ⟨4933619 / (2 * π), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]
  have h := lt_impedance_of_point esr10_realization (by norm_num) esr10_point
  push_cast at h
  exact h

end CslibFrontierTests.AM62PxPDNBox
