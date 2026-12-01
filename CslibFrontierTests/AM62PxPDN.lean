/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Algorithms.LinearAlgebra.SparseLyapunovCertificate
import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
import CslibFrontier.Algorithms.LinearAlgebra.BlockDiagonalCertificate
import CslibFrontier.Languages.Electrical.SeriesBranch
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A power-delivery network against a banded target impedance, from netlist text

The first part of the pilot #9376: the PCB power-delivery network (PDN) of the `VDD_CORE` rail
of TI's AM62Px processor, with the baseline decoupling of TI's application note SPRAC76H
(*Sitara Processor Power Distribution Networks: Implementation and Analysis*, November 2022,
revised October 2025), written as netlist text that `Cslib.Electrical.Text.parse` reads and
checked by the kernel (`decide +kernel`). Every certificate below was produced by an untrusted
exact generator.

**Scope.** Both results are about the flattened baseline `pdnText`, one branch per capacitor
(49 states): it is certified **stable** (`pdn_guarantee`), and it **meets the banded target**,
with the three impedance bounds of `pdn_impedance_le`. The band certificates themselves are
checked on the separately parsed **lumped** netlist `lumpText` (9 states, `lump_impedance_le`),
in which each group of identical capacitors is one branch; the parallel sum proves that the two
netlists have the same port impedance on the bands (`impedance_pdn_eq`), which carries the
bounds over to `pdnText`.

## The target (SPRAC76H, Table 7-9, p. 37)

`|Z| ≤ 12 mΩ` up to `1 MHz`, `20 mΩ` on `1–20 MHz` and `40 mΩ` on `20–50 MHz`; the static
resistance from the regulator to the processor at most `3 mΩ` (note 7); the loop inductance of
each decoupling capacitor, excluding its own ESL, at most `1.5 nH` (notes 2 and 8); and the
baseline decoupling `5 × 0.1 µF`, `16 × 1 µF`, `1 × 2.2 µF`, `2 × 10 µF`, which TI calls "a
baseline recommendation only" for a specific PCB (note 9).

## The branch models (milestone 1 of #9376)

The network is a parallel connection of one-ports at the load node, all values exact rationals
in SI units:

* **VRM and static path.** The regulator as a series R–L (SPRAC76H §5.1, p. 11), `2 mΩ` and
  `2 nH`, in series with the static path `R_eff = 3 mΩ` (the Table 7-9 maximum) and a spreading
  inductance `0.3 nH`. The VRM and spreading values are **assumptions**; SPRAC76H gives none (it
  says only that the VRM's ESR and ESL are "very low"). The two inductances are one netlist
  inductor `LVRM = 2.3 nH`: two inductors in series with only resistors between them form an
  inductor-only cutset, which is not index one.
* **Capacitors.** One ESR–ESL–C branch per capacitor, with ESR and intrinsic ESL inside the
  "typical" ranges of SPRAC76H (`10–100 mΩ`, `0.5–1 nH`, p. 12, stated there for `1–100 nF`
  parts): `40 mΩ, 0.5 nH` (`0.1 µF`), `20 mΩ, 0.6 nH` (`1 µF`), `15 mΩ, 0.8 nH` (`2.2 µF`),
  `10 mΩ, 1 nH` (`10 µF`). The loop inductance `1.5 nH` (the Table 7-9 maximum) is added to every
  ESL in the same inductor, for the same cutset reason. The capacitances are derated by `10 %`
  for DC bias, an **assumption** (no part numbers or manufacturer data are used).

**The port.** The PDN impedance is improper: every branch is inductive at high frequency, so
`|Z(iω)|` grows without bound, and a current-source port at the load has no proper realization
(the inductor currents and the port current form a cutset). The port is therefore the voltage
source `V1` at the load with the probe `.probe i V1`: the checked realization is that of the
driving-point admittance, and the impedance is `Z = -1 / H` (`impedance`; the probe current flows
from the load through `V1`, so `H = -Y`). A lower bound `|Y| ≥ 1 / γ` on a band is an upper bound
`|Z| ≤ γ` there (`norm_impedance_le`).

**Trust boundary.** The texts and the semantics of `parse` are trusted; the branch models above
are assumptions, not measurements. The theorems are about the circuits the texts describe.

## What is certified

* `pdnText`: the flattened baseline, 76 branches, 49 states. `pdn_guarantee`: the guarantee of
  `Cslib.Electrical.Text.NetlistCert.Guarantee` (exponential stability of the operating point
  with the port shorted, and the zero-state response of the checked realization), through the
  sparse decoupling and a sparse Lyapunov certificate (`pdnSLyap_check`). With the port shorted
  the branches decouple, so the Lyapunov matrix is block diagonal and the residual is `I`.
* `pdn_impedance_le`: **the flattened baseline meets the banded target**, `|Z| ≤ 10.7, 9.5,
  26.3 mΩ` on the three bands, for the port impedance of the checked realization of `pdnText`.
  The route avoids the dense resolvent of the 49-state matrix. `pdn_groupCheck` checks that the
  realization `pdnLTI` is block diagonal by branch, with each block one of the branch models
  `Cslib.Electrical.seriesRL` and `Cslib.Electrical.seriesRLC`, so its transfer function is
  `D + Σ_g m_g H_g` (`Cslib.LinearAlgebra.RatLTI.transferFunction_eq_sum_groups`). The identity
  `m • H(R, L, C) = H(R / m, L / m, m C)` (`Cslib.Electrical.nsmul_seriesRLC_transferFunction`)
  turns this into the transfer function of `lumpText`'s realization (`pdn_transferFunction_eq`),
  so the band certificates of `lumpText` apply. `pdn_mispaired_rejected` checks that a partition
  with a valid state coverage but an off-block entry of `A` is rejected.
* `lumpText`: the lumped equivalent of the baseline, each group of `m` identical capacitors as
  one branch with `ESR / m`, `(ESL + loop) / m` and `m C` (9 states).
  `lump_impedance_le`: the same bounds for `lumpText`.
* `halfText` (8 instead of 16 parts of `1 µF`): `half_impedance_le`, `|Z| ≤ 11.2, 15.1,
  38.6 mΩ`: under these models, halving the `1 µF` count breaks no band.
* `no10Text` (no `10 µF` parts): `no10_band1_violated`, `no10_impedance_gt`: a violation witness
  of the `12 mΩ` band at `ω = 4.8 · 10⁶ rad/s` (about `0.764 MHz`), where the exact squared
  admittance gives `|Z| > 12 mΩ`.

The bands are checked in rad/s on rational bands slightly wider than the Table 7-9 bands
(`band₁`, `band₂`, `band₃`, with `3.1415 < π < 3.1416`), and stated in hertz.

## Kernel cost (`decide +kernel`, one thread)

Measured on this file: the reading of `pdnText` 4.0 s, the structural checks of the sparse route
7.1 s, the sparse Lyapunov check 2.6 s (the dense `LyapunovCert` route through `checkText` takes
19.9 s in all); each band check of a lumped instance 4–7 s. The parallel-sum route for
`pdnText` adds the realization rows `pdn_rows` (0.5 s) and the two group checks
`pdn_groupCheck` (0.5 s) and `lump_groupCheck` (under 0.05 s); it reuses the band checks of
`lumpText`. The rejected partition `pdn_mispaired_rejected` takes 0.13 s. About 50 s and
3.1 GB for the file.

The monolithic band check on flattened netlists, one band, by the number of states `n` (the
Sturm checks see polynomials of degree `n` in `ω²`):

| capacitor branches | `n` | kernel time | peak memory |
|---|---|---|---|
| 4 | 9 | 3.1 s | 2.2 GB |
| 6 | 13 | 9.8 s | 3.6 GB |
| 9 | 19 | 32.5 s | 8.3 GB |
| 11 | 23 | 79 s | 14.2 GB |
| 13 | 27 | out of memory at 14 GB | |
| 24 (baseline) | 49 | not attempted | |

The cost is dominated by the Faddeev–LeVerrier resolvent of the dense state matrix, so the
monolithic route stops being practical at about 11 capacitor branches. The parallel sum avoids
it for the flattened baseline because its branches are of only four types: the band checks see
the 9-state lumped model. With `d` *distinct* capacitor branches the lumped model has `2 d + 1`
states (its denominator is the product of the branch denominators), and one lumped band check
measured on synthetic models with distinct values costs 3.0 s and 3.1 GB (`d = 4`), 9.4 s and
4.4 GB (`d = 6`), 21.9 s and 7.0 GB (`d = 8`), 56.4 s and 11.5 GB (`d = 10`), and runs out of
memory at 14 GB for `d = 12`: the same growth in the state count as the monolithic route.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDN

open Set Matrix Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-- The netlist read from a text, if it is accepted (kernel-decidable, unlike equality in
`Except`). -/
def okOf : Except String ParsedNetlist → Option ParsedNetlist
  | .ok P => some P
  | .error _ => none

/-- A text whose reading `okOf` accepts parses to that netlist. -/
theorem eq_ok_of_okOf {e : Except String ParsedNetlist} {P : ParsedNetlist}
    (h : okOf e = some P) : e = .ok P := by
  cases e <;> simp_all [okOf]


/-! ### From admittance bounds to impedance bounds, in hertz -/

/-- The three bands of Table 7-9 in rad/s, widened to rational edges with
`3.1415 < π < 3.1416`: `[0, 2π · 1 MHz]`, `[2π · 1 MHz, 2π · 20 MHz]` and
`[2π · 20 MHz, 2π · 50 MHz]` lie inside them. -/
def band₁ : FreqBand := ⟨0, some 6283200⟩

/-- The second band, `1–20 MHz`, widened as `band₁`. -/
def band₂ : FreqBand := ⟨6283000, some 125664000⟩

/-- The third band, `20–50 MHz`, widened as `band₁`. -/
def band₃ : FreqBand := ⟨125660000, some 314160000⟩

/-- Frequencies up to `1 MHz` are in `band₁`. -/
theorem mem_band₁ {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 10 ^ 6) : band₁.Mem (2 * π * f) := by
  have := Real.pi_lt_d4
  refine ⟨by simp only [band₁, Rat.cast_zero]; positivity, fun b hb => ?_⟩
  simp only [band₁, Option.mem_def, Option.some.injEq] at hb
  subst hb
  rw [abs_of_nonneg (by positivity)]
  push_cast
  nlinarith [Real.pi_pos]

/-- Frequencies in `1–20 MHz` are in `band₂`. -/
theorem mem_band₂ {f : ℝ} (h₀ : 10 ^ 6 ≤ f) (h₁ : f ≤ 2 * 10 ^ 7) :
    band₂.Mem (2 * π * f) := by
  have := Real.pi_lt_d4
  have := Real.pi_gt_d4
  have hf : 0 ≤ f := by linarith
  refine ⟨?_, fun b hb => ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    simp only [band₂]
    push_cast
    nlinarith
  · simp only [band₂, Option.mem_def, Option.some.injEq] at hb
    subst hb
    rw [abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [Real.pi_pos]

/-- Frequencies in `20–50 MHz` are in `band₃`. -/
theorem mem_band₃ {f : ℝ} (h₀ : 2 * 10 ^ 7 ≤ f) (h₁ : f ≤ 5 * 10 ^ 7) :
    band₃.Mem (2 * π * f) := by
  have := Real.pi_lt_d4
  have := Real.pi_gt_d4
  have hf : 0 ≤ f := by linarith
  refine ⟨?_, fun b hb => ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    simp only [band₃]
    push_cast
    nlinarith
  · simp only [band₃, Option.mem_def, Option.some.injEq] at hb
    subst hb
    rw [abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [Real.pi_pos]

/-- **An admittance lower bound is an impedance upper bound.** If the lower gain check accepts
`(1 / γ)²` for the single entry of a rational model `G` on the band `B`, then at every `ω` of
the band the port impedance `-(H (iω))⁻¹`, with `H` the transfer function from the port voltage
to the probed source current, has `‖-(H (iω))⁻¹‖ ≤ γ`. -/
theorem norm_impedance_le {n : ℕ} {G : RatLTI n 1 1} {B : FreqBand} {γ : ℚ} (hγ : 0 < γ)
    (h : G.gainGe 0 0 B ((1 / γ) ^ 2) = true) {ω : ℝ} (hω : B.Mem ω) :
    ‖-(G.toSystem.transferFunction ((ω : ℂ) * Complex.I) 0 0)⁻¹‖ ≤ γ := by
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hle := G.le_norm_of_gainGe (by positivity) h hω
  push_cast at hle
  have hpos : 0 < ‖G.toSystem.transferFunction ((ω : ℂ) * Complex.I) 0 0‖ :=
    lt_of_lt_of_le (by positivity) hle
  rw [norm_neg, norm_inv]
  calc ‖G.toSystem.transferFunction ((ω : ℂ) * Complex.I) 0 0‖⁻¹ ≤ (1 / (γ : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hle
    _ = γ := by simp

/-! ### The flattened network: reading and stability -/

/-- The flattened PDN: the Table 7-9 baseline, one branch per capacitor. This string is the only
copy of the checked text; to export it to a `.cir` file (for example for ngspice), run this from
the repository root after `lake build CslibFrontierTests.AM62PxPDN`:

```
printf '%s\n' 'module' 'import all CslibFrontierTests.AM62PxPDN' \
  '#eval IO.print CslibFrontierTests.AM62PxPDN.pdnText' | lake env lean --stdin > AM62PxPDN.cir
```
-/
def pdnText : String := ".title AM62Px VDD_CORE PDN, SPRAC76H Table 7-9 baseline
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
* VRM (series R-L, SPRAC76H 5.1) and the static path to the load (Table 7-9).
* LVRM is the VRM inductance 2n plus the spreading inductance 0.3n (merged).
REFF load s1 3m
LVRM s1 s2 2.3n
RVRM s2 0 2m
* 5 x 100n: ESR 40m, ESL 0.5n + loop 1.5n, C 90n (derated)
R100N_01 load 100n_01a 40m
L100N_01 100n_01a 100n_01b 2n
C100N_01 100n_01b 0 90n
R100N_02 load 100n_02a 40m
L100N_02 100n_02a 100n_02b 2n
C100N_02 100n_02b 0 90n
R100N_03 load 100n_03a 40m
L100N_03 100n_03a 100n_03b 2n
C100N_03 100n_03b 0 90n
R100N_04 load 100n_04a 40m
L100N_04 100n_04a 100n_04b 2n
C100N_04 100n_04b 0 90n
R100N_05 load 100n_05a 40m
L100N_05 100n_05a 100n_05b 2n
C100N_05 100n_05b 0 90n
* 16 x 1u: ESR 20m, ESL 0.6n + loop 1.5n, C 0.9u (derated)
R1U_01 load 1u_01a 20m
L1U_01 1u_01a 1u_01b 2.1n
C1U_01 1u_01b 0 0.9u
R1U_02 load 1u_02a 20m
L1U_02 1u_02a 1u_02b 2.1n
C1U_02 1u_02b 0 0.9u
R1U_03 load 1u_03a 20m
L1U_03 1u_03a 1u_03b 2.1n
C1U_03 1u_03b 0 0.9u
R1U_04 load 1u_04a 20m
L1U_04 1u_04a 1u_04b 2.1n
C1U_04 1u_04b 0 0.9u
R1U_05 load 1u_05a 20m
L1U_05 1u_05a 1u_05b 2.1n
C1U_05 1u_05b 0 0.9u
R1U_06 load 1u_06a 20m
L1U_06 1u_06a 1u_06b 2.1n
C1U_06 1u_06b 0 0.9u
R1U_07 load 1u_07a 20m
L1U_07 1u_07a 1u_07b 2.1n
C1U_07 1u_07b 0 0.9u
R1U_08 load 1u_08a 20m
L1U_08 1u_08a 1u_08b 2.1n
C1U_08 1u_08b 0 0.9u
R1U_09 load 1u_09a 20m
L1U_09 1u_09a 1u_09b 2.1n
C1U_09 1u_09b 0 0.9u
R1U_10 load 1u_10a 20m
L1U_10 1u_10a 1u_10b 2.1n
C1U_10 1u_10b 0 0.9u
R1U_11 load 1u_11a 20m
L1U_11 1u_11a 1u_11b 2.1n
C1U_11 1u_11b 0 0.9u
R1U_12 load 1u_12a 20m
L1U_12 1u_12a 1u_12b 2.1n
C1U_12 1u_12b 0 0.9u
R1U_13 load 1u_13a 20m
L1U_13 1u_13a 1u_13b 2.1n
C1U_13 1u_13b 0 0.9u
R1U_14 load 1u_14a 20m
L1U_14 1u_14a 1u_14b 2.1n
C1U_14 1u_14b 0 0.9u
R1U_15 load 1u_15a 20m
L1U_15 1u_15a 1u_15b 2.1n
C1U_15 1u_15b 0 0.9u
R1U_16 load 1u_16a 20m
L1U_16 1u_16a 1u_16b 2.1n
C1U_16 1u_16b 0 0.9u
* 1 x 2.2u: ESR 15m, ESL 0.8n + loop 1.5n, C 1.98u (derated)
R2U2_01 load 2u2_01a 15m
L2U2_01 2u2_01a 2u2_01b 2.3n
C2U2_01 2u2_01b 0 1.98u
* 2 x 10u: ESR 10m, ESL 1n + loop 1.5n, C 9u (derated)
R10U_01 load 10u_01a 10m
L10U_01 10u_01a 10u_01b 2.5n
C10U_01 10u_01b 0 9u
R10U_02 load 10u_02a 10m
L10U_02 10u_02a 10u_02b 2.5n
C10U_02 10u_02b 0 9u
.probe i V1
.end
"


/-- The netlist that `pdnText` describes. -/
abbrev pdnParsed : ParsedNetlist where
  netlist := ⟨51, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (3/1000)⟩, ⟨2, 3,
    .inductor (23/10000000000)⟩, ⟨3, 0, .resistor (1/500)⟩, ⟨1, 4, .resistor (1/25)⟩, ⟨4, 5,
    .inductor (1/500000000)⟩, ⟨5, 0, .capacitor (9/100000000)⟩, ⟨1, 6, .resistor (1/25)⟩, ⟨6, 7,
    .inductor (1/500000000)⟩, ⟨7, 0, .capacitor (9/100000000)⟩, ⟨1, 8, .resistor (1/25)⟩, ⟨8, 9,
    .inductor (1/500000000)⟩, ⟨9, 0, .capacitor (9/100000000)⟩, ⟨1, 10, .resistor (1/25)⟩, ⟨10,
    11, .inductor (1/500000000)⟩, ⟨11, 0, .capacitor (9/100000000)⟩, ⟨1, 12, .resistor (1/25)⟩,
    ⟨12, 13, .inductor (1/500000000)⟩, ⟨13, 0, .capacitor (9/100000000)⟩, ⟨1, 14,
    .resistor (1/50)⟩, ⟨14, 15, .inductor (21/10000000000)⟩, ⟨15, 0, .capacitor (9/10000000)⟩,
    ⟨1, 16, .resistor (1/50)⟩, ⟨16, 17, .inductor (21/10000000000)⟩, ⟨17, 0,
    .capacitor (9/10000000)⟩, ⟨1, 18, .resistor (1/50)⟩, ⟨18, 19, .inductor (21/10000000000)⟩,
    ⟨19, 0, .capacitor (9/10000000)⟩, ⟨1, 20, .resistor (1/50)⟩, ⟨20, 21,
    .inductor (21/10000000000)⟩, ⟨21, 0, .capacitor (9/10000000)⟩, ⟨1, 22, .resistor (1/50)⟩,
    ⟨22, 23, .inductor (21/10000000000)⟩, ⟨23, 0, .capacitor (9/10000000)⟩, ⟨1, 24,
    .resistor (1/50)⟩, ⟨24, 25, .inductor (21/10000000000)⟩, ⟨25, 0, .capacitor (9/10000000)⟩,
    ⟨1, 26, .resistor (1/50)⟩, ⟨26, 27, .inductor (21/10000000000)⟩, ⟨27, 0,
    .capacitor (9/10000000)⟩, ⟨1, 28, .resistor (1/50)⟩, ⟨28, 29, .inductor (21/10000000000)⟩,
    ⟨29, 0, .capacitor (9/10000000)⟩, ⟨1, 30, .resistor (1/50)⟩, ⟨30, 31,
    .inductor (21/10000000000)⟩, ⟨31, 0, .capacitor (9/10000000)⟩, ⟨1, 32, .resistor (1/50)⟩,
    ⟨32, 33, .inductor (21/10000000000)⟩, ⟨33, 0, .capacitor (9/10000000)⟩, ⟨1, 34,
    .resistor (1/50)⟩, ⟨34, 35, .inductor (21/10000000000)⟩, ⟨35, 0, .capacitor (9/10000000)⟩,
    ⟨1, 36, .resistor (1/50)⟩, ⟨36, 37, .inductor (21/10000000000)⟩, ⟨37, 0,
    .capacitor (9/10000000)⟩, ⟨1, 38, .resistor (1/50)⟩, ⟨38, 39, .inductor (21/10000000000)⟩,
    ⟨39, 0, .capacitor (9/10000000)⟩, ⟨1, 40, .resistor (1/50)⟩, ⟨40, 41,
    .inductor (21/10000000000)⟩, ⟨41, 0, .capacitor (9/10000000)⟩, ⟨1, 42, .resistor (1/50)⟩,
    ⟨42, 43, .inductor (21/10000000000)⟩, ⟨43, 0, .capacitor (9/10000000)⟩, ⟨1, 44,
    .resistor (1/50)⟩, ⟨44, 45, .inductor (21/10000000000)⟩, ⟨45, 0, .capacitor (9/10000000)⟩,
    ⟨1, 46, .resistor (3/200)⟩, ⟨46, 47, .inductor (23/10000000000)⟩, ⟨47, 0,
    .capacitor (99/50000000)⟩, ⟨1, 48, .resistor (1/100)⟩, ⟨48, 49, .inductor (1/400000000)⟩,
    ⟨49, 0, .capacitor (9/1000000)⟩, ⟨1, 50, .resistor (1/100)⟩, ⟨50, 51,
    .inductor (1/400000000)⟩, ⟨51, 0, .capacitor (9/1000000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100n_01a".toList, "100n_01b".toList,
    "100n_02a".toList, "100n_02b".toList, "100n_03a".toList, "100n_03b".toList,
    "100n_04a".toList, "100n_04b".toList, "100n_05a".toList, "100n_05b".toList, "1u_01a".toList,
    "1u_01b".toList, "1u_02a".toList, "1u_02b".toList, "1u_03a".toList, "1u_03b".toList,
    "1u_04a".toList, "1u_04b".toList, "1u_05a".toList, "1u_05b".toList, "1u_06a".toList,
    "1u_06b".toList, "1u_07a".toList, "1u_07b".toList, "1u_08a".toList, "1u_08b".toList,
    "1u_09a".toList, "1u_09b".toList, "1u_10a".toList, "1u_10b".toList, "1u_11a".toList,
    "1u_11b".toList, "1u_12a".toList, "1u_12b".toList, "1u_13a".toList, "1u_13b".toList,
    "1u_14a".toList, "1u_14b".toList, "1u_15a".toList, "1u_15b".toList, "1u_16a".toList,
    "1u_16b".toList, "2u2_01a".toList, "2u2_01b".toList, "10u_01a".toList, "10u_01b".toList,
    "10u_02a".toList, "10u_02b".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N_01".toList,
    "L100N_01".toList, "C100N_01".toList, "R100N_02".toList, "L100N_02".toList,
    "C100N_02".toList, "R100N_03".toList, "L100N_03".toList, "C100N_03".toList,
    "R100N_04".toList, "L100N_04".toList, "C100N_04".toList, "R100N_05".toList,
    "L100N_05".toList, "C100N_05".toList, "R1U_01".toList, "L1U_01".toList, "C1U_01".toList,
    "R1U_02".toList, "L1U_02".toList, "C1U_02".toList, "R1U_03".toList, "L1U_03".toList,
    "C1U_03".toList, "R1U_04".toList, "L1U_04".toList, "C1U_04".toList, "R1U_05".toList,
    "L1U_05".toList, "C1U_05".toList, "R1U_06".toList, "L1U_06".toList, "C1U_06".toList,
    "R1U_07".toList, "L1U_07".toList, "C1U_07".toList, "R1U_08".toList, "L1U_08".toList,
    "C1U_08".toList, "R1U_09".toList, "L1U_09".toList, "C1U_09".toList, "R1U_10".toList,
    "L1U_10".toList, "C1U_10".toList, "R1U_11".toList, "L1U_11".toList, "C1U_11".toList,
    "R1U_12".toList, "L1U_12".toList, "C1U_12".toList, "R1U_13".toList, "L1U_13".toList,
    "C1U_13".toList, "R1U_14".toList, "L1U_14".toList, "C1U_14".toList, "R1U_15".toList,
    "L1U_15".toList, "C1U_15".toList, "R1U_16".toList, "L1U_16".toList, "C1U_16".toList,
    "R2U2_01".toList, "L2U2_01".toList, "C2U2_01".toList, "R10U_01".toList, "L10U_01".toList,
    "C10U_01".toList, "R10U_02".toList, "L10U_02".toList, "C10U_02".toList]

/-- **The reading of `pdnText`.** -/
theorem pdnText_parse : parse pdnText = .ok pdnParsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The decoupling, realization data and operating point of `pdnText`. The dense Lyapunov
fields are left empty: stability is certified by `pdnSLyap` instead. -/
def pdnCert : NetlistCert where
  dec := {
    k := 49
    r := 78
    T := [[(120, 1)], [(53, 1)], [(71, 1)], [(74, 1)], [(77, 1)], [(80, 1)], [(83, 1)], [(86,
    1)], [(89, 1)], [(92, 1)], [(95, 1)], [(98, 1)], [(101, 1)], [(104, 1)], [(107, 1)], [(110,
    1)], [(113, 1)], [(116, 1)], [(119, 1)], [(57, 1)], [(60, 1)], [(63, 1)], [(66, 1)], [(69,
    1)], [(72, 1)], [(75, 1)], [(78, 1)], [(81, 1)], [(84, 1)], [(87, 1)], [(90, 1)], [(93, 1)],
    [(96, 1)], [(99, 1)], [(102, 1)], [(105, 1)], [(108, 1)], [(111, 1)], [(114, 1)], [(117, 1)],
    [(123, 1)], [(126, 1)], [(56, 1)], [(59, 1)], [(62, 1)], [(65, 1)], [(68, 1)], [(122, 1)],
    [(125, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)],
    [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16,
    1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)],
    [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33,
    1)], [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)],
    [(42, 1)], [(43, 1)], [(44, 1)], [(45, 1)], [(46, 1)], [(47, 1)], [(48, 1)], [(49, 1)], [(50,
    1)], [(51, 1)], [(52, 1)], [(54, 1)], [(55, 1)], [(58, 1)], [(61, 1)], [(64, 1)], [(67, 1)],
    [(70, 1)], [(73, 1)], [(76, 1)], [(79, 1)], [(82, 1)], [(85, 1)], [(88, 1)], [(91, 1)], [(94,
    1)], [(97, 1)], [(100, 1)], [(103, 1)], [(106, 1)], [(109, 1)], [(112, 1)], [(115, 1)],
    [(118, 1)], [(121, 1)], [(124, 1)]]
    Tᵢ := [[(49, 1)], [(50, 1)], [(51, 1)], [(52, 1)], [(53, 1)], [(54, 1)], [(55, 1)], [(56,
    1)], [(57, 1)], [(58, 1)], [(59, 1)], [(60, 1)], [(61, 1)], [(62, 1)], [(63, 1)], [(64, 1)],
    [(65, 1)], [(66, 1)], [(67, 1)], [(68, 1)], [(69, 1)], [(70, 1)], [(71, 1)], [(72, 1)], [(73,
    1)], [(74, 1)], [(75, 1)], [(76, 1)], [(77, 1)], [(78, 1)], [(79, 1)], [(80, 1)], [(81, 1)],
    [(82, 1)], [(83, 1)], [(84, 1)], [(85, 1)], [(86, 1)], [(87, 1)], [(88, 1)], [(89, 1)], [(90,
    1)], [(91, 1)], [(92, 1)], [(93, 1)], [(94, 1)], [(95, 1)], [(96, 1)], [(97, 1)], [(98, 1)],
    [(99, 1)], [(100, 1)], [(101, 1)], [(1, 1)], [(102, 1)], [(103, 1)], [(42, 1)], [(19, 1)],
    [(104, 1)], [(43, 1)], [(20, 1)], [(105, 1)], [(44, 1)], [(21, 1)], [(106, 1)], [(45, 1)],
    [(22, 1)], [(107, 1)], [(46, 1)], [(23, 1)], [(108, 1)], [(2, 1)], [(24, 1)], [(109, 1)],
    [(3, 1)], [(25, 1)], [(110, 1)], [(4, 1)], [(26, 1)], [(111, 1)], [(5, 1)], [(27, 1)], [(112,
    1)], [(6, 1)], [(28, 1)], [(113, 1)], [(7, 1)], [(29, 1)], [(114, 1)], [(8, 1)], [(30, 1)],
    [(115, 1)], [(9, 1)], [(31, 1)], [(116, 1)], [(10, 1)], [(32, 1)], [(117, 1)], [(11, 1)],
    [(33, 1)], [(118, 1)], [(12, 1)], [(34, 1)], [(119, 1)], [(13, 1)], [(35, 1)], [(120, 1)],
    [(14, 1)], [(36, 1)], [(121, 1)], [(15, 1)], [(37, 1)], [(122, 1)], [(16, 1)], [(38, 1)],
    [(123, 1)], [(17, 1)], [(39, 1)], [(124, 1)], [(18, 1)], [(0, 1)], [(125, 1)], [(47, 1)],
    [(40, 1)], [(126, 1)], [(48, 1)], [(41, 1)]]
    U := [[(100, 1)], [(101, 1)], [(102, 1)], [(103, 1)], [(19, 1)], [(104, 1)], [(20, 1)],
    [(105, 1)], [(21, 1)], [(106, 1)], [(22, 1)], [(107, 1)], [(23, 1)], [(108, 1)], [(24, 1)],
    [(109, 1)], [(25, 1)], [(110, 1)], [(26, 1)], [(111, 1)], [(27, 1)], [(112, 1)], [(28, 1)],
    [(113, 1)], [(29, 1)], [(114, 1)], [(30, 1)], [(115, 1)], [(31, 1)], [(116, 1)], [(32, 1)],
    [(117, 1)], [(33, 1)], [(118, 1)], [(34, 1)], [(119, 1)], [(35, 1)], [(120, 1)], [(36, 1)],
    [(121, 1)], [(37, 1)], [(122, 1)], [(38, 1)], [(123, 1)], [(39, 1)], [(124, 1)], [(0, 1)],
    [(125, 1)], [(40, 1)], [(126, 1)], [(41, 1)], [(49, 1)], [(50, 1)], [(1, 1)], [(51, 1)],
    [(52, 1)], [(42, 1)], [(53, 1)], [(54, 1)], [(43, 1)], [(55, 1)], [(56, 1)], [(44, 1)], [(57,
    1)], [(58, 1)], [(45, 1)], [(59, 1)], [(60, 1)], [(46, 1)], [(61, 1)], [(62, 1)], [(2, 1)],
    [(63, 1)], [(64, 1)], [(3, 1)], [(65, 1)], [(66, 1)], [(4, 1)], [(67, 1)], [(68, 1)], [(5,
    1)], [(69, 1)], [(70, 1)], [(6, 1)], [(71, 1)], [(72, 1)], [(7, 1)], [(73, 1)], [(74, 1)],
    [(8, 1)], [(75, 1)], [(76, 1)], [(9, 1)], [(77, 1)], [(78, 1)], [(10, 1)], [(79, 1)], [(80,
    1)], [(11, 1)], [(81, 1)], [(82, 1)], [(12, 1)], [(83, 1)], [(84, 1)], [(13, 1)], [(85, 1)],
    [(86, 1)], [(14, 1)], [(87, 1)], [(88, 1)], [(15, 1)], [(89, 1)], [(90, 1)], [(16, 1)], [(91,
    1)], [(92, 1)], [(17, 1)], [(93, 1)], [(94, 1)], [(18, 1)], [(95, 1)], [(96, 1)], [(47, 1)],
    [(97, 1)], [(98, 1)], [(48, 1)], [(99, 1)]]
    Uᵢ := [[(46, 1)], [(53, 1)], [(71, 1)], [(74, 1)], [(77, 1)], [(80, 1)], [(83, 1)], [(86,
    1)], [(89, 1)], [(92, 1)], [(95, 1)], [(98, 1)], [(101, 1)], [(104, 1)], [(107, 1)], [(110,
    1)], [(113, 1)], [(116, 1)], [(119, 1)], [(4, 1)], [(6, 1)], [(8, 1)], [(10, 1)], [(12, 1)],
    [(14, 1)], [(16, 1)], [(18, 1)], [(20, 1)], [(22, 1)], [(24, 1)], [(26, 1)], [(28, 1)], [(30,
    1)], [(32, 1)], [(34, 1)], [(36, 1)], [(38, 1)], [(40, 1)], [(42, 1)], [(44, 1)], [(48, 1)],
    [(50, 1)], [(56, 1)], [(59, 1)], [(62, 1)], [(65, 1)], [(68, 1)], [(122, 1)], [(125, 1)],
    [(51, 1)], [(52, 1)], [(54, 1)], [(55, 1)], [(57, 1)], [(58, 1)], [(60, 1)], [(61, 1)], [(63,
    1)], [(64, 1)], [(66, 1)], [(67, 1)], [(69, 1)], [(70, 1)], [(72, 1)], [(73, 1)], [(75, 1)],
    [(76, 1)], [(78, 1)], [(79, 1)], [(81, 1)], [(82, 1)], [(84, 1)], [(85, 1)], [(87, 1)], [(88,
    1)], [(90, 1)], [(91, 1)], [(93, 1)], [(94, 1)], [(96, 1)], [(97, 1)], [(99, 1)], [(100, 1)],
    [(102, 1)], [(103, 1)], [(105, 1)], [(106, 1)], [(108, 1)], [(109, 1)], [(111, 1)], [(112,
    1)], [(114, 1)], [(115, 1)], [(117, 1)], [(118, 1)], [(120, 1)], [(121, 1)], [(123, 1)],
    [(124, 1)], [(126, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7, 1)], [(9, 1)],
    [(11, 1)], [(13, 1)], [(15, 1)], [(17, 1)], [(19, 1)], [(21, 1)], [(23, 1)], [(25, 1)], [(27,
    1)], [(29, 1)], [(31, 1)], [(33, 1)], [(35, 1)], [(37, 1)], [(39, 1)], [(41, 1)], [(43, 1)],
    [(45, 1)], [(47, 1)], [(49, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25,
    1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)],
    [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)], [(42,
    1)], [(43, 1)], [(44, 1)], [(45, 1)], [(46, 1)], [(47, 1)], [(48, 1)]]
    UE := [[(0, (99/50000000 : ℚ))], [(1, (23/10000000000 : ℚ))], [(2, (21/10000000000 : ℚ))],
    [(3, (21/10000000000 : ℚ))], [(4, (21/10000000000 : ℚ))], [(5, (21/10000000000 : ℚ))], [(6,
    (21/10000000000 : ℚ))], [(7, (21/10000000000 : ℚ))], [(8, (21/10000000000 : ℚ))], [(9,
    (21/10000000000 : ℚ))], [(10, (21/10000000000 : ℚ))], [(11, (21/10000000000 : ℚ))], [(12,
    (21/10000000000 : ℚ))], [(13, (21/10000000000 : ℚ))], [(14, (21/10000000000 : ℚ))], [(15,
    (21/10000000000 : ℚ))], [(16, (21/10000000000 : ℚ))], [(17, (21/10000000000 : ℚ))], [(18,
    (23/10000000000 : ℚ))], [(19, (9/100000000 : ℚ))], [(20, (9/100000000 : ℚ))], [(21,
    (9/100000000 : ℚ))], [(22, (9/100000000 : ℚ))], [(23, (9/100000000 : ℚ))], [(24,
    (9/10000000 : ℚ))], [(25, (9/10000000 : ℚ))], [(26, (9/10000000 : ℚ))], [(27,
    (9/10000000 : ℚ))], [(28, (9/10000000 : ℚ))], [(29, (9/10000000 : ℚ))], [(30,
    (9/10000000 : ℚ))], [(31, (9/10000000 : ℚ))], [(32, (9/10000000 : ℚ))], [(33,
    (9/10000000 : ℚ))], [(34, (9/10000000 : ℚ))], [(35, (9/10000000 : ℚ))], [(36,
    (9/10000000 : ℚ))], [(37, (9/10000000 : ℚ))], [(38, (9/10000000 : ℚ))], [(39,
    (9/10000000 : ℚ))], [(40, (9/1000000 : ℚ))], [(41, (9/1000000 : ℚ))], [(42,
    (1/500000000 : ℚ))], [(43, (1/500000000 : ℚ))], [(44, (1/500000000 : ℚ))], [(45,
    (1/500000000 : ℚ))], [(46, (1/500000000 : ℚ))], [(47, (1/400000000 : ℚ))], [(48,
    (1/400000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)],
    [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [(24, 1)], [(25,
    1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)],
    [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)], [(42,
    1)], [(43, 1)], [(44, 1)], [(45, 1)], [(46, 1)], [(47, 1)], [(48, 1)], [(49, 1)], [(50, 1)],
    [(51, 1)], [(1, (-3/1000 : ℚ)), (51, (-1)), (52, 1)], [(2, (1/500 : ℚ)), (53, 1)], [(3,
    (-1/25 : ℚ)), (51, (-1)), (54, 1)], [(5, (-1/25 : ℚ)), (51, (-1)), (55, 1)], [(7,
    (-1/25 : ℚ)), (51, (-1)), (56, 1)], [(9, (-1/25 : ℚ)), (51, (-1)), (57, 1)], [(11,
    (-1/25 : ℚ)), (51, (-1)), (58, 1)], [(13, (-1/50 : ℚ)), (51, (-1)), (59, 1)], [(15,
    (-1/50 : ℚ)), (51, (-1)), (60, 1)], [(17, (-1/50 : ℚ)), (51, (-1)), (61, 1)], [(19,
    (-1/50 : ℚ)), (51, (-1)), (62, 1)], [(21, (-1/50 : ℚ)), (51, (-1)), (63, 1)], [(23,
    (-1/50 : ℚ)), (51, (-1)), (64, 1)], [(25, (-1/50 : ℚ)), (51, (-1)), (65, 1)], [(27,
    (-1/50 : ℚ)), (51, (-1)), (66, 1)], [(29, (-1/50 : ℚ)), (51, (-1)), (67, 1)], [(31,
    (-1/50 : ℚ)), (51, (-1)), (68, 1)], [(33, (-1/50 : ℚ)), (51, (-1)), (69, 1)], [(35,
    (-1/50 : ℚ)), (51, (-1)), (70, 1)], [(37, (-1/50 : ℚ)), (51, (-1)), (71, 1)], [(39,
    (-1/50 : ℚ)), (51, (-1)), (72, 1)], [(41, (-1/50 : ℚ)), (51, (-1)), (73, 1)], [(43,
    (-1/50 : ℚ)), (51, (-1)), (74, 1)], [(45, (-3/200 : ℚ)), (51, (-1)), (75, 1)], [(47,
    (-1/100 : ℚ)), (51, (-1)), (76, 1)], [(49, (-1/100 : ℚ)), (51, (-1)), (77, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1)), (11, (-1)), (13,
    (-1)), (15, (-1)), (17, (-1)), (19, (-1)), (21, (-1)), (23, (-1)), (25, (-1)), (27, (-1)),
    (29, (-1)), (31, (-1)), (33, (-1)), (35, (-1)), (37, (-1)), (39, (-1)), (41, (-1)), (43,
    (-1)), (45, (-1)), (47, (-1)), (49, (-1))], [(1, 1)], [(2, (-1))], [(3, 1)], [(4, (-1))],
    [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10, (-1))], [(11, 1)], [(12,
    (-1))], [(13, 1)], [(14, (-1))], [(15, 1)], [(16, (-1))], [(17, 1)], [(18, (-1))], [(19, 1)],
    [(20, (-1))], [(21, 1)], [(22, (-1))], [(23, 1)], [(24, (-1))], [(25, 1)], [(26, (-1))],
    [(27, 1)], [(28, (-1))], [(29, 1)], [(30, (-1))], [(31, 1)], [(32, (-1))], [(33, 1)], [(34,
    (-1))], [(35, 1)], [(36, (-1))], [(37, 1)], [(38, (-1))], [(39, 1)], [(40, (-1))], [(41, 1)],
    [(42, (-1))], [(43, 1)], [(44, (-1))], [(45, 1)], [(46, (-1))], [(47, 1)], [(48, (-1))],
    [(49, 1)], [(50, (-1))], [(51, (-1))], [(52, (-1))], [(53, 1)], [(54, (-1))], [(55, (-1))],
    [(56, (-1))], [(57, (-1))], [(58, (-1))], [(59, (-1))], [(60, (-1))], [(61, (-1))], [(62,
    (-1))], [(63, (-1))], [(64, (-1))], [(65, (-1))], [(66, (-1))], [(67, (-1))], [(68, (-1))],
    [(69, (-1))], [(70, (-1))], [(71, (-1))], [(72, (-1))], [(73, (-1))], [(74, (-1))], [(75,
    (-1))], [(76, (-1))], [(77, (-1))]]
    K := [[(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11,
    1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (42, 1), (43, 1), (44, 1),
    (45, 1), (46, 1), (47, 1), (48, 1)], [(1, (-1))], [(1, (-1))], [(42, (-1))], [(42, (-1))],
    [(43, (-1))], [(43, (-1))], [(44, (-1))], [(44, (-1))], [(45, (-1))], [(45, (-1))], [(46,
    (-1))], [(46, (-1))], [(2, (-1))], [(2, (-1))], [(3, (-1))], [(3, (-1))], [(4, (-1))], [(4,
    (-1))], [(5, (-1))], [(5, (-1))], [(6, (-1))], [(6, (-1))], [(7, (-1))], [(7, (-1))], [(8,
    (-1))], [(8, (-1))], [(9, (-1))], [(9, (-1))], [(10, (-1))], [(10, (-1))], [(11, (-1))],
    [(11, (-1))], [(12, (-1))], [(12, (-1))], [(13, (-1))], [(13, (-1))], [(14, (-1))], [(14,
    (-1))], [(15, (-1))], [(15, (-1))], [(16, (-1))], [(16, (-1))], [(17, (-1))], [(17, (-1))],
    [(18, (-1))], [(18, (-1))], [(47, (-1))], [(47, (-1))], [(48, (-1))], [(48, (-1))], [], [(1,
    (3/1000 : ℚ))], [(1, (-1/500 : ℚ))], [(42, (1/25 : ℚ))], [(43, (1/25 : ℚ))], [(44,
    (1/25 : ℚ))], [(45, (1/25 : ℚ))], [(46, (1/25 : ℚ))], [(2, (1/50 : ℚ))], [(3, (1/50 : ℚ))],
    [(4, (1/50 : ℚ))], [(5, (1/50 : ℚ))], [(6, (1/50 : ℚ))], [(7, (1/50 : ℚ))], [(8,
    (1/50 : ℚ))], [(9, (1/50 : ℚ))], [(10, (1/50 : ℚ))], [(11, (1/50 : ℚ))], [(12, (1/50 : ℚ))],
    [(13, (1/50 : ℚ))], [(14, (1/50 : ℚ))], [(15, (1/50 : ℚ))], [(16, (1/50 : ℚ))], [(17,
    (1/50 : ℚ))], [(18, (3/200 : ℚ))], [(47, (1/100 : ℚ))], [(48, (1/100 : ℚ))]]
    A := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (50000000/99 : ℚ), 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0,
    (-50000000/23 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0,
    (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0], [0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], [0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (-200000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, (-10000000000/21 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0], [(-10000000000/23 : ℚ), 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-150000000/23 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, (100000000/9 : ℚ), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (100000000/9 : ℚ), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (100000000/9 : ℚ),
    0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (100000000/9 : ℚ), 0, 0, 0], [0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (100000000/9 : ℚ), 0, 0], [0, 0, (10000000/9 : ℚ), 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0,
    (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ),
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ),
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, (10000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1000000/9 : ℚ), 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1000000/9 : ℚ)], [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-500000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (-20000000), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (-500000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, (-20000000), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, (-500000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-20000000), 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-500000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-20000000),
    0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-500000000),
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-20000000), 0, 0], [0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, (-400000000), 0, 0, 0, 0, 0, 0, (-4000000), 0], [0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, (-400000000), 0, 0, 0, 0, 0, 0, (-4000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0, (-1))], [(0, (-1))], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))], [(0,
    (-1))]]
            B := [[], [(0, (10000000000/23 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0, (10000000000/21 : ℚ))], [(0,
    (10000000000/23 : ℚ))], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [(0, 500000000)], [(0, 500000000)], [(0, 500000000)], [(0,
    500000000)], [(0, 500000000)], [(0, 400000000)], [(0, 400000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  P := []
  lyap := ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- The sparse Lyapunov matrix of `pdnCert`, block diagonal. -/
def pdnSP : List (List (ℕ × ℚ)) := [[(0, (3965491/60000000000 : ℚ)), (18, (23/20000000000 : ℚ))],
    [(1, (23/100000000 : ℚ))], [(2, (21049/400000000000 : ℚ)), (24, (21/20000000000 : ℚ))], [(3,
    (21049/400000000000 : ℚ)), (25, (21/20000000000 : ℚ))], [(4, (21049/400000000000 : ℚ)), (26,
    (21/20000000000 : ℚ))], [(5, (21049/400000000000 : ℚ)), (27, (21/20000000000 : ℚ))], [(6,
    (21049/400000000000 : ℚ)), (28, (21/20000000000 : ℚ))], [(7, (21049/400000000000 : ℚ)), (29,
    (21/20000000000 : ℚ))], [(8, (21049/400000000000 : ℚ)), (30, (21/20000000000 : ℚ))], [(9,
    (21049/400000000000 : ℚ)), (31, (21/20000000000 : ℚ))], [(10, (21049/400000000000 : ℚ)), (32,
    (21/20000000000 : ℚ))], [(11, (21049/400000000000 : ℚ)), (33, (21/20000000000 : ℚ))], [(12,
    (21049/400000000000 : ℚ)), (34, (21/20000000000 : ℚ))], [(13, (21049/400000000000 : ℚ)), (35,
    (21/20000000000 : ℚ))], [(14, (21049/400000000000 : ℚ)), (36, (21/20000000000 : ℚ))], [(15,
    (21049/400000000000 : ℚ)), (37, (21/20000000000 : ℚ))], [(16, (21049/400000000000 : ℚ)), (38,
    (21/20000000000 : ℚ))], [(17, (21049/400000000000 : ℚ)), (39, (21/20000000000 : ℚ))], [(0,
    (23/20000000000 : ℚ)), (18, (455929/5940000000000 : ℚ))], [(19, (5759/5000000000 : ℚ)), (42,
    (1/1000000000 : ℚ))], [(20, (5759/5000000000 : ℚ)), (43, (1/1000000000 : ℚ))], [(21,
    (5759/5000000000 : ℚ)), (44, (1/1000000000 : ℚ))], [(22, (5759/5000000000 : ℚ)), (45,
    (1/1000000000 : ℚ))], [(23, (5759/5000000000 : ℚ)), (46, (1/1000000000 : ℚ))], [(2,
    (21/20000000000 : ℚ)), (24, (45123/2000000000 : ℚ))], [(3, (21/20000000000 : ℚ)), (25,
    (45123/2000000000 : ℚ))], [(4, (21/20000000000 : ℚ)), (26, (45123/2000000000 : ℚ))], [(5,
    (21/20000000000 : ℚ)), (27, (45123/2000000000 : ℚ))], [(6, (21/20000000000 : ℚ)), (28,
    (45123/2000000000 : ℚ))], [(7, (21/20000000000 : ℚ)), (29, (45123/2000000000 : ℚ))], [(8,
    (21/20000000000 : ℚ)), (30, (45123/2000000000 : ℚ))], [(9, (21/20000000000 : ℚ)), (31,
    (45123/2000000000 : ℚ))], [(10, (21/20000000000 : ℚ)), (32, (45123/2000000000 : ℚ))], [(11,
    (21/20000000000 : ℚ)), (33, (45123/2000000000 : ℚ))], [(12, (21/20000000000 : ℚ)), (34,
    (45123/2000000000 : ℚ))], [(13, (21/20000000000 : ℚ)), (35, (45123/2000000000 : ℚ))], [(14,
    (21/20000000000 : ℚ)), (36, (45123/2000000000 : ℚ))], [(15, (21/20000000000 : ℚ)), (37,
    (45123/2000000000 : ℚ))], [(16, (21/20000000000 : ℚ)), (38, (45123/2000000000 : ℚ))], [(17,
    (21/20000000000 : ℚ)), (39, (45123/2000000000 : ℚ))], [(40, (45017/100000000 : ℚ)), (47,
    (1/800000000 : ℚ))], [(41, (45017/100000000 : ℚ)), (48, (1/800000000 : ℚ))], [(19,
    (1/1000000000 : ℚ)), (42, (23/900000000 : ℚ))], [(20, (1/1000000000 : ℚ)), (43,
    (23/900000000 : ℚ))], [(21, (1/1000000000 : ℚ)), (44, (23/900000000 : ℚ))], [(22,
    (1/1000000000 : ℚ)), (45, (23/900000000 : ℚ))], [(23, (1/1000000000 : ℚ)), (46,
    (23/900000000 : ℚ))], [(40, (1/800000000 : ℚ)), (47, (3601/28800000000 : ℚ))], [(41,
    (1/800000000 : ℚ)), (48, (3601/28800000000 : ℚ))]]

/-- The sparse Lyapunov certificate of `pdnCert`: the residual is the identity. -/
def pdnSLyap : SparseLyapunovCert where
  At := [[(18, (-10000000000/23 : ℚ))], [(1, (-50000000/23 : ℚ))], [(2, (-200000000/21 : ℚ)),
    (24, (10000000/9 : ℚ))], [(3, (-200000000/21 : ℚ)), (25, (10000000/9 : ℚ))], [(4,
    (-200000000/21 : ℚ)), (26, (10000000/9 : ℚ))], [(5, (-200000000/21 : ℚ)), (27,
    (10000000/9 : ℚ))], [(6, (-200000000/21 : ℚ)), (28, (10000000/9 : ℚ))], [(7,
    (-200000000/21 : ℚ)), (29, (10000000/9 : ℚ))], [(8, (-200000000/21 : ℚ)), (30,
    (10000000/9 : ℚ))], [(9, (-200000000/21 : ℚ)), (31, (10000000/9 : ℚ))], [(10,
    (-200000000/21 : ℚ)), (32, (10000000/9 : ℚ))], [(11, (-200000000/21 : ℚ)), (33,
    (10000000/9 : ℚ))], [(12, (-200000000/21 : ℚ)), (34, (10000000/9 : ℚ))], [(13,
    (-200000000/21 : ℚ)), (35, (10000000/9 : ℚ))], [(14, (-200000000/21 : ℚ)), (36,
    (10000000/9 : ℚ))], [(15, (-200000000/21 : ℚ)), (37, (10000000/9 : ℚ))], [(16,
    (-200000000/21 : ℚ)), (38, (10000000/9 : ℚ))], [(17, (-200000000/21 : ℚ)), (39,
    (10000000/9 : ℚ))], [(0, (50000000/99 : ℚ)), (18, (-150000000/23 : ℚ))], [(42,
    (-500000000))], [(43, (-500000000))], [(44, (-500000000))], [(45, (-500000000))], [(46,
    (-500000000))], [(2, (-10000000000/21 : ℚ))], [(3, (-10000000000/21 : ℚ))], [(4,
    (-10000000000/21 : ℚ))], [(5, (-10000000000/21 : ℚ))], [(6, (-10000000000/21 : ℚ))], [(7,
    (-10000000000/21 : ℚ))], [(8, (-10000000000/21 : ℚ))], [(9, (-10000000000/21 : ℚ))], [(10,
    (-10000000000/21 : ℚ))], [(11, (-10000000000/21 : ℚ))], [(12, (-10000000000/21 : ℚ))], [(13,
    (-10000000000/21 : ℚ))], [(14, (-10000000000/21 : ℚ))], [(15, (-10000000000/21 : ℚ))], [(16,
    (-10000000000/21 : ℚ))], [(17, (-10000000000/21 : ℚ))], [(47, (-400000000))], [(48,
    (-400000000))], [(19, (100000000/9 : ℚ)), (42, (-20000000))], [(20, (100000000/9 : ℚ)), (43,
    (-20000000))], [(21, (100000000/9 : ℚ)), (44, (-20000000))], [(22, (100000000/9 : ℚ)), (45,
    (-20000000))], [(23, (100000000/9 : ℚ)), (46, (-20000000))], [(40, (1000000/9 : ℚ)), (47,
    (-4000000))], [(41, (1000000/9 : ℚ)), (48, (-4000000))]]
  P := ⟨[(0, [1]), (1, [1]), (2, [1]), (3, [1]), (4, [1]), (5, [1]), (6, [1]), (7, [1]), (8,
    [1]), (9, [1]), (10, [1]), (11, [1]), (12, [1]), (13, [1]), (14, [1]), (15, [1]), (16, [1]),
    (17, [1]), (0, [(69/3965491 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
    (19, [1]), (20, [1]), (21, [1]), (22, [1]), (23, [1]), (2, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (3, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (4, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (5, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (6, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1]), (7, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1]), (8, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1]), (9, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1]), (10, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]), (11, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
    (12, [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (13,
    [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (14,
    [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (15,
    [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (16,
    [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (17,
    [(60/3007 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (40,
    [1]), (41, [1]), (19, [(5/5759 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1]), (20, [(5/5759 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1]), (21, [(5/5759 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1]), (22, [(5/5759 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]), (23, [(5/5759 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]), (40, [(1/360136 : ℚ), 0, 0, 0, 0, 0, 0, 1]), (41, [(1/360136 : ℚ), 0, 0, 0, 0, 0, 0,
    1])], [(3965491/60000000000 : ℚ), (23/100000000 : ℚ), (21049/400000000000 : ℚ),
    (21049/400000000000 : ℚ), (21049/400000000000 : ℚ), (21049/400000000000 : ℚ),
    (21049/400000000000 : ℚ), (21049/400000000000 : ℚ), (21049/400000000000 : ℚ),
    (21049/400000000000 : ℚ), (21049/400000000000 : ℚ), (21049/400000000000 : ℚ),
    (21049/400000000000 : ℚ), (21049/400000000000 : ℚ), (21049/400000000000 : ℚ),
    (21049/400000000000 : ℚ), (21049/400000000000 : ℚ), (21049/400000000000 : ℚ),
    (4519954687/58887541350000000 : ℚ), (5759/5000000000 : ℚ), (5759/5000000000 : ℚ),
    (5759/5000000000 : ℚ), (5759/5000000000 : ℚ), (5759/5000000000 : ℚ),
    (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ),
    (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ),
    (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ),
    (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ),
    (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ), (27136947/1202800000000 : ℚ),
    (27136947/1202800000000 : ℚ), (45017/100000000 : ℚ), (45017/100000000 : ℚ),
    (52981/2073240000000 : ℚ), (52981/2073240000000 : ℚ), (52981/2073240000000 : ℚ),
    (52981/2073240000000 : ℚ), (52981/2073240000000 : ℚ), (12968497/103719168000000 : ℚ),
    (12968497/103719168000000 : ℚ)], []⟩
  Q := ⟨[(0, [1]), (1, [1]), (2, [1]), (3, [1]), (4, [1]), (5, [1]), (6, [1]), (7, [1]), (8,
    [1]), (9, [1]), (10, [1]), (11, [1]), (12, [1]), (13, [1]), (14, [1]), (15, [1]), (16, [1]),
    (17, [1]), (18, [1]), (19, [1]), (20, [1]), (21, [1]), (22, [1]), (23, [1]), (24, [1]), (25,
    [1]), (26, [1]), (27, [1]), (28, [1]), (29, [1]), (30, [1]), (31, [1]), (32, [1]), (33, [1]),
    (34, [1]), (35, [1]), (36, [1]), (37, [1]), (38, [1]), (39, [1]), (40, [1]), (41, [1]), (42,
    [1]), (43, [1]), (44, [1]), (45, [1]), (46, [1]), (47, [1]), (48, [1])], [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], []⟩

/-- The structural checks of the sparse route for `pdnText`: the netlist is well formed, the
structured decoupling and the realization data are accepted, and `pdnCert.z₀` is an operating
point. -/
theorem pdn_checks :
    pdnParsed.netlist.check = true ∧
      pdnCert.dec.check pdnParsed.netlist.size pdnParsed.netlist.eSparse
        pdnParsed.netlist.fSparse = true ∧
      pdnCert.real.check pdnCert.dec pdnParsed.netlist.size pdnParsed.netlist.eSparse
        pdnParsed.netlist.fSparse pdnParsed.netlist.gSparse = true ∧
      isEquilibriumSparse pdnParsed.netlist.size pdnParsed.netlist.fSparse
        pdnParsed.netlist.bList pdnCert.z₀ = true := by
  decide +kernel

/-- **The sparse Lyapunov certificate of the reduced matrix is accepted.** -/
theorem pdnSLyap_check : pdnSLyap.check 49 (sparseOfRows pdnCert.dec.A) pdnSP = true := by
  decide +kernel

/-- **Stability and input/output behaviour of the flattened network.** The guarantee of
`Cslib.Electrical.Text.NetlistCert.Guarantee` for the circuit read from `pdnText`, from the
sparse decoupling and the sparse Lyapunov certificate (the dense fields of `pdnCert` are not
used): the operating point is exponentially stable with the port shorted, and the zero-state
response from the port voltage to the port current is that of the checked realization. -/
theorem pdn_guarantee : pdnCert.Guarantee pdnParsed := by
  obtain ⟨hc, hd, he, hz⟩ := pdn_checks
  have hA := SparseLyapunovCert.isExponentiallyStable_of_check pdnSLyap_check
  rw [show (ofSparse 49 49 (sparseOfRows pdnCert.dec.A)).map ((↑) : ℚ → ℝ) =
    realOfRows pdnCert.dec.k pdnCert.dec.k pdnCert.dec.A from
    realOfSparse_sparseOfRows _ _ _] at hA
  obtain ⟨h₁, h₂, h₃⟩ := Netlist.isExponentiallyStable_of_sparseChecks hc hd hz hA
  exact ⟨h₁, h₂, h₃, fun u hu φ i hφ hx t ht =>
    hφ.probe_sub_eq_integral_sparse hc hd he hz pdnParsed.probes hu hx ht⟩

/-- The end-to-end form: the text parses, and the circuit it describes has the guarantee. -/
theorem pdnText_guarantee : ∃ P, parse pdnText = .ok P ∧ pdnCert.Guarantee P :=
  ⟨_, pdnText_parse, pdn_guarantee⟩


/-! ### `lumpText` -/

/-- The lumped equivalent of `pdnText`: each group of identical capacitors as one branch with `ESR /
m`, `(ESL + loop) / m` and `m C`. -/
def lumpText : String := ".title AM62Px VDD_CORE PDN, baseline, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 3m
LVRM s1 s2 2.3n
RVRM s2 0 2m
* 5 x 100n in parallel, as one branch
R100N load 100na 8m
L100N 100na 100nb 0.4n
C100N 100nb 0 0.45u
* 16 x 1u in parallel, as one branch
R1U load 1ua 1.25m
L1U 1ua 1ub 0.13125n
C1U 1ub 0 14.4u
* 1 x 2.2u in parallel, as one branch
R2U2 load 2u2a 15m
L2U2 2u2a 2u2b 2.3n
C2U2 2u2b 0 1.98u
* 2 x 10u in parallel, as one branch
R10U load 10ua 5m
L10U 10ua 10ub 1.25n
C10U 10ub 0 18u
.probe i V1
.end
"

/-- The netlist that `lumpText` describes. -/
abbrev lumpParsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (3/1000)⟩, ⟨2, 3,
    .inductor (23/10000000000)⟩, ⟨3, 0, .resistor (1/500)⟩, ⟨1, 4, .resistor (1/125)⟩, ⟨4, 5,
    .inductor (1/2500000000)⟩, ⟨5, 0, .capacitor (9/20000000)⟩, ⟨1, 6, .resistor (1/800)⟩, ⟨6, 7,
    .inductor (21/160000000000)⟩, ⟨7, 0, .capacitor (9/625000)⟩, ⟨1, 8, .resistor (3/200)⟩, ⟨8,
    9, .inductor (23/10000000000)⟩, ⟨9, 0, .capacitor (99/50000000)⟩, ⟨1, 10, .resistor (1/200)⟩,
    ⟨10, 11, .inductor (1/800000000)⟩, ⟨11, 0, .capacitor (9/500000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `lumpText`.** -/
theorem lumpText_parse : parse lumpText = .ok lumpParsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `lumpText`. -/
def lumpCert : NetlistCert where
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
    (-1)), (15, 1)], [(7, (-3/200 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/200 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(1, 1), (2, 1), (3, 1), (7, 1), (8, 1)], [(1, (-1))], [(1, (-1))], [(7, (-1))], [(7,
    (-1))], [(2, (-1))], [(2, (-1))], [(3, (-1))], [(3, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(1, (3/1000 : ℚ))], [(1, (-1/500 : ℚ))], [(7, (1/125 : ℚ))], [(2, (1/800 : ℚ))], [(3,
    (3/200 : ℚ))], [(8, (1/200 : ℚ))]]
    A := [[0, 0, 0, (50000000/99 : ℚ), 0, 0, 0, 0, 0], [0, (-50000000/23 : ℚ), 0, 0, 0, 0, 0, 0,
    0], [0, 0, (-200000000/21 : ℚ), 0, 0, (-160000000000/21 : ℚ), 0, 0, 0],
    [(-10000000000/23 : ℚ), 0, 0, (-150000000/23 : ℚ), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
    (20000000/9 : ℚ), 0], [0, 0, (625000/9 : ℚ), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0,
    (500000/9 : ℚ)], [0, 0, 0, 0, (-2500000000), 0, 0, (-20000000), 0], [0, 0, 0, 0, 0, 0,
    (-800000000), 0, (-4000000)]] }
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
    (180017/100000000 : ℚ), 0, (1/1600000000 : ℚ)], [0, 0, 0, 0, (1/5000000000 : ℚ), 0, 0,
    (563/22500000000 : ℚ), 0], [0, 0, 0, 0, 0, 0, (1/1600000000 : ℚ), 0, (14401/115200000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [(69/3965491 : ℚ), 0, 0, 1], [0, 0, 0, 0, 1], [0, 0,
    (960/768007 : ℚ), 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, (1/140759 : ℚ), 0, 0, 1], [0,
    0, 0, 0, 0, 0, (1/2880272 : ℚ), 0, 1]], [(3965491/60000000000 : ℚ), (23/100000000 : ℚ),
    (5376049/102400000000000 : ℚ), (4519954687/58887541350000000 : ℚ), (140759/5000000000 : ℚ),
    (1769507020947/307202800000000 : ℚ), (180017/100000000 : ℚ), (1267957/50673240000000 : ℚ),
    (41478797/331807334400000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `lumpText` is
exponentially stable, with the checked realization `lumpParsed.netlist.sparseRealization`. -/
theorem lumpText_check : checkText lumpText lumpCert = true := by decide +kernel

/-- The checked realization of `lumpText` as a rational model. -/
def lumpLTI : RatLTI 9 1 1 where
  A := lumpCert.dec.A
  B := [[0], [(10000000000/23 : ℚ)], [(160000000000/21 : ℚ)], [(10000000000/23 : ℚ)], [0], [0],
    [0], [2500000000], [800000000]]
  C := [[0, (-1), (-1), (-1), 0, 0, 0, (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `lumpText`
agree with `lumpLTI`. -/
theorem lump_rows :
    eqSparse lumpCert.real.B (sparseOfRows lumpLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows lumpCert.dec
        (lumpParsed.netlist.probeSparse lumpParsed.probes)) (sparseOfRows lumpLTI.C) = true ∧
      eqSparse (lumpCert.real.feedthroughRows lumpCert.dec
        (lumpParsed.netlist.probeSparse lumpParsed.probes)) (sparseOfRows lumpLTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `lumpText` is the rational model `lumpLTI`.** -/
theorem lump_realization :
    lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes =
      lumpLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse lump_rows.1,
    realOfSparse_eq_of_eqSparse lump_rows.2.1, realOfSparse_eq_of_eqSparse lump_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The admittance check of `lumpText` on `band₁` for `|Z| ≤ 10.7 mΩ`. -/
theorem lump_band1 : lumpLTI.gainGe 0 0 band₁ ((1 / (107/10000 : ℚ)) ^ 2) = true := by
  decide +kernel

/-- The admittance check of `lumpText` on `band₂` for `|Z| ≤ 9.5 mΩ`. -/
theorem lump_band2 : lumpLTI.gainGe 0 0 band₂ ((1 / (19/2000 : ℚ)) ^ 2) = true := by
  decide +kernel

/-- The admittance check of `lumpText` on `band₃` for `|Z| ≤ 26.3 mΩ`. -/
theorem lump_band3 : lumpLTI.gainGe 0 0 band₃ ((1 / (263/10000 : ℚ)) ^ 2) = true := by
  decide +kernel

/-! ### `halfText` -/

/-- `lumpText` with 8 instead of 16 capacitors of `1 µF`. -/
def halfText : String := ".title AM62Px VDD_CORE PDN, 8 x 1u, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 3m
LVRM s1 s2 2.3n
RVRM s2 0 2m
* 5 x 100n in parallel, as one branch
R100N load 100na 8m
L100N 100na 100nb 0.4n
C100N 100nb 0 0.45u
* 8 x 1u in parallel, as one branch
R1U load 1ua 2.5m
L1U 1ua 1ub 0.2625n
C1U 1ub 0 7.2u
* 1 x 2.2u in parallel, as one branch
R2U2 load 2u2a 15m
L2U2 2u2a 2u2b 2.3n
C2U2 2u2b 0 1.98u
* 2 x 10u in parallel, as one branch
R10U load 10ua 5m
L10U 10ua 10ub 1.25n
C10U 10ub 0 18u
.probe i V1
.end
"

/-- The netlist that `halfText` describes. -/
abbrev halfParsed : ParsedNetlist where
  netlist := ⟨11, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (3/1000)⟩, ⟨2, 3,
    .inductor (23/10000000000)⟩, ⟨3, 0, .resistor (1/500)⟩, ⟨1, 4, .resistor (1/125)⟩, ⟨4, 5,
    .inductor (1/2500000000)⟩, ⟨5, 0, .capacitor (9/20000000)⟩, ⟨1, 6, .resistor (1/400)⟩, ⟨6, 7,
    .inductor (21/80000000000)⟩, ⟨7, 0, .capacitor (9/1250000)⟩, ⟨1, 8, .resistor (3/200)⟩, ⟨8,
    9, .inductor (23/10000000000)⟩, ⟨9, 0, .capacitor (99/50000000)⟩, ⟨1, 10, .resistor (1/200)⟩,
    ⟨10, 11, .inductor (1/800000000)⟩, ⟨11, 0, .capacitor (9/500000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList, "10ua".toList, "10ub".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList, "R10U".toList, "L10U".toList, "C10U".toList]

/-- **The reading of `halfText`.** -/
theorem halfText_parse : parse halfText = .ok halfParsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `halfText`. -/
def halfCert : NetlistCert where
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
    UE := [[(0, (99/50000000 : ℚ))], [(1, (23/10000000000 : ℚ))], [(2, (21/80000000000 : ℚ))],
    [(3, (23/10000000000 : ℚ))], [(4, (9/20000000 : ℚ))], [(5, (9/1250000 : ℚ))], [(6,
    (9/500000 : ℚ))], [(7, (1/2500000000 : ℚ))], [(8, (1/800000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(10, 1)], [(11, 1)], [(1, (-3/1000 : ℚ)), (11, (-1)), (12, 1)], [(2,
    (1/500 : ℚ)), (13, 1)], [(3, (-1/125 : ℚ)), (11, (-1)), (14, 1)], [(5, (-1/400 : ℚ)), (11,
    (-1)), (15, 1)], [(7, (-3/200 : ℚ)), (11, (-1)), (16, 1)], [(9, (-1/200 : ℚ)), (11, (-1)),
    (17, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1)), (9, (-1))], [(1, 1)], [(2,
    (-1))], [(3, 1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, 1)], [(10,
    (-1))], [(11, (-1))], [(12, (-1))], [(13, 1)], [(14, (-1))], [(15, (-1))], [(16, (-1))],
    [(17, (-1))]]
    K := [[(1, 1), (2, 1), (3, 1), (7, 1), (8, 1)], [(1, (-1))], [(1, (-1))], [(7, (-1))], [(7,
    (-1))], [(2, (-1))], [(2, (-1))], [(3, (-1))], [(3, (-1))], [(8, (-1))], [(8, (-1))], [],
    [(1, (3/1000 : ℚ))], [(1, (-1/500 : ℚ))], [(7, (1/125 : ℚ))], [(2, (1/400 : ℚ))], [(3,
    (3/200 : ℚ))], [(8, (1/200 : ℚ))]]
    A := [[0, 0, 0, (50000000/99 : ℚ), 0, 0, 0, 0, 0], [0, (-50000000/23 : ℚ), 0, 0, 0, 0, 0, 0,
    0], [0, 0, (-200000000/21 : ℚ), 0, 0, (-80000000000/21 : ℚ), 0, 0, 0],
    [(-10000000000/23 : ℚ), 0, 0, (-150000000/23 : ℚ), 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0,
    (20000000/9 : ℚ), 0], [0, 0, (1250000/9 : ℚ), 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0,
    (500000/9 : ℚ)], [0, 0, 0, 0, (-2500000000), 0, 0, (-20000000), 0], [0, 0, 0, 0, 0, 0,
    (-800000000), 0, (-4000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0,
    (-1))], [(0, (-1))], [(0, (-1))], [(0, (-1))]]
            B := [[], [(0, (10000000000/23 : ℚ))], [(0, (80000000000/21 : ℚ))], [(0,
    (10000000000/23 : ℚ))], [], [], [], [(0, 2500000000)], [(0, 800000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(3965491/60000000000 : ℚ), 0, 0, (23/20000000000 : ℚ), 0, 0, 0, 0, 0], [0,
    (23/100000000 : ℚ), 0, 0, 0, 0, 0, 0, 0], [0, 0, (1344049/25600000000000 : ℚ), 0, 0,
    (21/160000000000 : ℚ), 0, 0, 0], [(23/20000000000 : ℚ), 0, 0, (455929/5940000000000 : ℚ), 0,
    0, 0, 0, 0], [0, 0, 0, 0, (140759/5000000000 : ℚ), 0, 0, (1/5000000000 : ℚ), 0], [0, 0,
    (21/160000000000 : ℚ), 0, 0, (2880123/2000000000 : ℚ), 0, 0, 0], [0, 0, 0, 0, 0, 0,
    (180017/100000000 : ℚ), 0, (1/1600000000 : ℚ)], [0, 0, 0, 0, (1/5000000000 : ℚ), 0, 0,
    (563/22500000000 : ℚ), 0], [0, 0, 0, 0, 0, 0, (1/1600000000 : ℚ), 0, (14401/115200000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [(69/3965491 : ℚ), 0, 0, 1], [0, 0, 0, 0, 1], [0, 0,
    (480/192007 : ℚ), 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, (1/140759 : ℚ), 0, 0, 1], [0,
    0, 0, 0, 0, 0, (1/2880272 : ℚ), 0, 1]], [(3965491/60000000000 : ℚ), (23/100000000 : ℚ),
    (1344049/25600000000000 : ℚ), (4519954687/58887541350000000 : ℚ), (140759/5000000000 : ℚ),
    (110600755347/76802800000000 : ℚ), (180017/100000000 : ℚ), (1267957/50673240000000 : ℚ),
    (41478797/331807334400000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]], [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `halfText` is
exponentially stable, with the checked realization `halfParsed.netlist.sparseRealization`. -/
theorem halfText_check : checkText halfText halfCert = true := by decide +kernel

/-- The checked realization of `halfText` as a rational model. -/
def halfLTI : RatLTI 9 1 1 where
  A := halfCert.dec.A
  B := [[0], [(10000000000/23 : ℚ)], [(80000000000/21 : ℚ)], [(10000000000/23 : ℚ)], [0], [0],
    [0], [2500000000], [800000000]]
  C := [[0, (-1), (-1), (-1), 0, 0, 0, (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `halfText`
agree with `halfLTI`. -/
theorem half_rows :
    eqSparse halfCert.real.B (sparseOfRows halfLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows halfCert.dec
        (halfParsed.netlist.probeSparse halfParsed.probes)) (sparseOfRows halfLTI.C) = true ∧
      eqSparse (halfCert.real.feedthroughRows halfCert.dec
        (halfParsed.netlist.probeSparse halfParsed.probes)) (sparseOfRows halfLTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `halfText` is the rational model `halfLTI`.** -/
theorem half_realization :
    halfParsed.netlist.sparseRealization halfCert.dec halfCert.real halfParsed.probes =
      halfLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse half_rows.1,
    realOfSparse_eq_of_eqSparse half_rows.2.1, realOfSparse_eq_of_eqSparse half_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The admittance check of `halfText` on `band₁` for `|Z| ≤ 11.2 mΩ`. -/
theorem half_band1 : halfLTI.gainGe 0 0 band₁ ((1 / (14/1250 : ℚ)) ^ 2) = true := by
  decide +kernel

/-- The admittance check of `halfText` on `band₂` for `|Z| ≤ 15.1 mΩ`. -/
theorem half_band2 : halfLTI.gainGe 0 0 band₂ ((1 / (151/10000 : ℚ)) ^ 2) = true := by
  decide +kernel

/-- The admittance check of `halfText` on `band₃` for `|Z| ≤ 38.6 mΩ`. -/
theorem half_band3 : halfLTI.gainGe 0 0 band₃ ((1 / (193/5000 : ℚ)) ^ 2) = true := by
  decide +kernel

/-! ### `no10Text` -/

/-- `lumpText` without the two `10 µF` capacitors. -/
def no10Text : String := ".title AM62Px VDD_CORE PDN, no 10u, lumped
* Port at the load: V1 drives the load node, .probe i V1 is the port current.
V1 load 0 dc 0 ac 1
REFF load s1 3m
LVRM s1 s2 2.3n
RVRM s2 0 2m
* 5 x 100n in parallel, as one branch
R100N load 100na 8m
L100N 100na 100nb 0.4n
C100N 100nb 0 0.45u
* 16 x 1u in parallel, as one branch
R1U load 1ua 1.25m
L1U 1ua 1ub 0.13125n
C1U 1ub 0 14.4u
* 1 x 2.2u in parallel, as one branch
R2U2 load 2u2a 15m
L2U2 2u2a 2u2b 2.3n
C2U2 2u2b 0 1.98u
.probe i V1
.end
"

/-- The netlist that `no10Text` describes. -/
abbrev no10Parsed : ParsedNetlist where
  netlist := ⟨9, 1, [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (3/1000)⟩, ⟨2, 3,
    .inductor (23/10000000000)⟩, ⟨3, 0, .resistor (1/500)⟩, ⟨1, 4, .resistor (1/125)⟩, ⟨4, 5,
    .inductor (1/2500000000)⟩, ⟨5, 0, .capacitor (9/20000000)⟩, ⟨1, 6, .resistor (1/800)⟩, ⟨6, 7,
    .inductor (21/160000000000)⟩, ⟨7, 0, .capacitor (9/625000)⟩, ⟨1, 8, .resistor (3/200)⟩, ⟨8,
    9, .inductor (23/10000000000)⟩, ⟨9, 0, .capacitor (99/50000000)⟩]⟩
  probes := [.current 0]
  nodeNames := ["load".toList, "s1".toList, "s2".toList, "100na".toList, "100nb".toList,
    "1ua".toList, "1ub".toList, "2u2a".toList, "2u2b".toList]
  branchNames := ["V1".toList, "REFF".toList, "LVRM".toList, "RVRM".toList, "R100N".toList,
    "L100N".toList, "C100N".toList, "R1U".toList, "L1U".toList, "C1U".toList, "R2U2".toList,
    "L2U2".toList, "C2U2".toList]

/-- **The reading of `no10Text`.** -/
theorem no10Text_parse : parse no10Text = .ok no10Parsed :=
  eq_ok_of_okOf (by decide +kernel)

/-- The certificate of `no10Text`. -/
def no10Cert : NetlistCert where
  dec := {
    k := 7
    r := 15
    T := [[(21, 1)], [(11, 1)], [(17, 1)], [(20, 1)], [(15, 1)], [(18, 1)], [(14, 1)], [(0, 1)],
    [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)],
    [(10, 1)], [(12, 1)], [(13, 1)], [(16, 1)], [(19, 1)]]
    Tᵢ := [[(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)],
    [(15, 1)], [(16, 1)], [(17, 1)], [(1, 1)], [(18, 1)], [(19, 1)], [(6, 1)], [(4, 1)], [(20,
    1)], [(2, 1)], [(5, 1)], [(21, 1)], [(3, 1)], [(0, 1)]]
    U := [[(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(4, 1)], [(20, 1)], [(5, 1)], [(21, 1)],
    [(0, 1)], [(7, 1)], [(8, 1)], [(1, 1)], [(9, 1)], [(10, 1)], [(6, 1)], [(11, 1)], [(12, 1)],
    [(2, 1)], [(13, 1)], [(14, 1)], [(3, 1)], [(15, 1)]]
    Uᵢ := [[(8, 1)], [(11, 1)], [(17, 1)], [(20, 1)], [(4, 1)], [(6, 1)], [(14, 1)], [(9, 1)],
    [(10, 1)], [(12, 1)], [(13, 1)], [(15, 1)], [(16, 1)], [(18, 1)], [(19, 1)], [(21, 1)], [(0,
    1)], [(1, 1)], [(2, 1)], [(3, 1)], [(5, 1)], [(7, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)]]
    UE := [[(0, (99/50000000 : ℚ))], [(1, (23/10000000000 : ℚ))], [(2, (21/160000000000 : ℚ))],
    [(3, (23/10000000000 : ℚ))], [(4, (9/20000000 : ℚ))], [(5, (9/625000 : ℚ))], [(6,
    (1/2500000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8,
    1)], [(9, 1)], [(1, (-3/1000 : ℚ)), (9, (-1)), (10, 1)], [(2, (1/500 : ℚ)), (11, 1)], [(3,
    (-1/125 : ℚ)), (9, (-1)), (12, 1)], [(5, (-1/800 : ℚ)), (9, (-1)), (13, 1)], [(7,
    (-3/200 : ℚ)), (9, (-1)), (14, 1)]]
    UF := [[(0, (-1)), (1, (-1)), (3, (-1)), (5, (-1)), (7, (-1))], [(1, 1)], [(2, (-1))], [(3,
    1)], [(4, (-1))], [(5, 1)], [(6, (-1))], [(7, 1)], [(8, (-1))], [(9, (-1))], [(10, (-1))],
    [(11, 1)], [(12, (-1))], [(13, (-1))], [(14, (-1))]]
    K := [[(1, 1), (2, 1), (3, 1), (6, 1)], [(1, (-1))], [(1, (-1))], [(6, (-1))], [(6, (-1))],
    [(2, (-1))], [(2, (-1))], [(3, (-1))], [(3, (-1))], [], [(1, (3/1000 : ℚ))], [(1,
    (-1/500 : ℚ))], [(6, (1/125 : ℚ))], [(2, (1/800 : ℚ))], [(3, (3/200 : ℚ))]]
    A := [[0, 0, 0, (50000000/99 : ℚ), 0, 0, 0], [0, (-50000000/23 : ℚ), 0, 0, 0, 0, 0], [0, 0,
    (-200000000/21 : ℚ), 0, 0, (-160000000000/21 : ℚ), 0], [(-10000000000/23 : ℚ), 0, 0,
    (-150000000/23 : ℚ), 0, 0, 0], [0, 0, 0, 0, 0, 0, (20000000/9 : ℚ)], [0, 0, (625000/9 : ℚ),
    0, 0, 0, 0], [0, 0, 0, 0, (-2500000000), 0, (-20000000)]] }
  real := { W := [[], [], [], [], [], [], [], [], [], [(0, (-1))], [(0, (-1))], [], [(0, (-1))],
    [(0, (-1))], [(0, (-1))]]
            B := [[], [(0, (10000000000/23 : ℚ))], [(0, (160000000000/21 : ℚ))], [(0,
    (10000000000/23 : ℚ))], [], [], [(0, 2500000000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(3965491/60000000000 : ℚ), 0, 0, (23/20000000000 : ℚ), 0, 0, 0], [0, (23/100000000 : ℚ),
    0, 0, 0, 0, 0], [0, 0, (5376049/102400000000000 : ℚ), 0, 0, (21/320000000000 : ℚ), 0],
    [(23/20000000000 : ℚ), 0, 0, (455929/5940000000000 : ℚ), 0, 0, 0], [0, 0, 0, 0,
    (140759/5000000000 : ℚ), 0, (1/5000000000 : ℚ)], [0, 0, (21/320000000000 : ℚ), 0, 0,
    (11520123/2000000000 : ℚ), 0], [0, 0, 0, 0, (1/5000000000 : ℚ), 0, (563/22500000000 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [0, 0, 1], [(69/3965491 : ℚ), 0, 0, 1], [0, 0, 0, 0, 1], [0, 0,
    (960/768007 : ℚ), 0, 0, 1], [0, 0, 0, 0, (1/140759 : ℚ), 0, 1]], [(3965491/60000000000 : ℚ),
    (23/100000000 : ℚ), (5376049/102400000000000 : ℚ), (4519954687/58887541350000000 : ℚ),
    (140759/5000000000 : ℚ), (1769507020947/307202800000000 : ℚ), (1267957/50673240000000 : ℚ)]⟩,
    ⟨[[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
    0, 1]], [1, 1, 1, 1, 1, 1, 1]⟩⟩

/-- **The certificate is accepted against the text**: the circuit of `no10Text` is
exponentially stable, with the checked realization `no10Parsed.netlist.sparseRealization`. -/
theorem no10Text_check : checkText no10Text no10Cert = true := by decide +kernel

/-- The checked realization of `no10Text` as a rational model. -/
def no10LTI : RatLTI 7 1 1 where
  A := no10Cert.dec.A
  B := [[0], [(10000000000/23 : ℚ)], [(160000000000/21 : ℚ)], [(10000000000/23 : ℚ)], [0], [0],
    [2500000000]]
  C := [[0, (-1), (-1), (-1), 0, 0, (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `no10Text`
agree with `no10LTI`. -/
theorem no10_rows :
    eqSparse no10Cert.real.B (sparseOfRows no10LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows no10Cert.dec
        (no10Parsed.netlist.probeSparse no10Parsed.probes)) (sparseOfRows no10LTI.C) = true ∧
      eqSparse (no10Cert.real.feedthroughRows no10Cert.dec
        (no10Parsed.netlist.probeSparse no10Parsed.probes)) (sparseOfRows no10LTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `no10Text` is the rational model `no10LTI`.** -/
theorem no10_realization :
    no10Parsed.netlist.sparseRealization no10Cert.dec no10Cert.real no10Parsed.probes =
      no10LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse no10_rows.1,
    realOfSparse_eq_of_eqSparse no10_rows.2.1, realOfSparse_eq_of_eqSparse no10_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-! ### The banded target -/

/-- The **port impedance** at the frequency `f` (in hertz) of a model `S` whose input is the port
voltage and whose output is the current of the port's source in the direction of its element law
(from the load node through `V1` to ground, so minus the current drawn by the network):
`Z (f) = -1 / H (2π f i)`. -/
noncomputable def impedance {n : Type*} [Fintype n] [DecidableEq n]
    (S : LTISystem n (Fin 1) (Fin 1)) (f : ℝ) : ℂ :=
  -(S.transferFunction (((2 * π * f : ℝ) : ℂ) * Complex.I) 0 0)⁻¹

/-- The three band checks give `|Z| ≤ γᵢ` on the three Table 7-9 bands, in hertz. -/
theorem impedance_le_of_bands {n : ℕ} {G : RatLTI n 1 1} {γ₁ γ₂ γ₃ : ℚ} (h₁' : 0 < γ₁)
    (h₂' : 0 < γ₂) (h₃' : 0 < γ₃) (h₁ : G.gainGe 0 0 band₁ ((1 / γ₁) ^ 2) = true)
    (h₂ : G.gainGe 0 0 band₂ ((1 / γ₂) ^ 2) = true)
    (h₃ : G.gainGe 0 0 band₃ ((1 / γ₃) ^ 2) = true) {f : ℝ} (hf : 0 ≤ f) :
    (f ≤ 10 ^ 6 → ‖impedance G.toSystem f‖ ≤ γ₁) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖impedance G.toSystem f‖ ≤ γ₂) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖impedance G.toSystem f‖ ≤ γ₃) :=
  ⟨fun h => norm_impedance_le h₁' h₁ (mem_band₁ hf h),
    fun h h' => norm_impedance_le h₂' h₂ (mem_band₂ h h'),
    fun h h' => norm_impedance_le h₃' h₃ (mem_band₃ h h')⟩

/-- **The lumped baseline meets the banded target of Table 7-9**, with the certified bounds
`10.7 mΩ ≤ 12 mΩ` up to `1 MHz`, `9.5 mΩ ≤ 20 mΩ` on `1–20 MHz` and `26.3 mΩ ≤ 40 mΩ` on
`20–50 MHz`, for the port impedance of the checked realization of the circuit read from
`lumpText` (`lumpText_check`). -/
theorem lump_impedance_le {f : ℝ} (hf : 0 ≤ f) :
    (f ≤ 10 ^ 6 → ‖impedance (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real
        lumpParsed.probes) f‖ ≤ 107 / 10000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖impedance (lumpParsed.netlist.sparseRealization
        lumpCert.dec lumpCert.real lumpParsed.probes) f‖ ≤ 19 / 2000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖impedance (lumpParsed.netlist.sparseRealization
        lumpCert.dec lumpCert.real lumpParsed.probes) f‖ ≤ 263 / 10000) := by
  rw [lump_realization]
  have h := impedance_le_of_bands (by norm_num) (by norm_num) (by norm_num) lump_band1
    lump_band2 lump_band3 hf
  push_cast at h
  exact h

/-- **Halving the `1 µF` count does not break the target** under the models of this file: with
8 instead of 16 capacitors of `1 µF`, the certified bounds are `11.2`, `15.1` and `38.6 mΩ`. -/
theorem half_impedance_le {f : ℝ} (hf : 0 ≤ f) :
    (f ≤ 10 ^ 6 → ‖impedance (halfParsed.netlist.sparseRealization halfCert.dec halfCert.real
        halfParsed.probes) f‖ ≤ 14 / 1250) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖impedance (halfParsed.netlist.sparseRealization
        halfCert.dec halfCert.real halfParsed.probes) f‖ ≤ 151 / 10000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖impedance (halfParsed.netlist.sparseRealization
        halfCert.dec halfCert.real halfParsed.probes) f‖ ≤ 193 / 5000) := by
  rw [half_realization]
  have h := impedance_le_of_bands (by norm_num) (by norm_num) (by norm_num) half_band1
    half_band2 half_band3 hf
  push_cast at h
  exact h

/-! ### The flattened network meets the banded target: the parallel sum -/

/-- The checked realization of `pdnText` as a rational model (49 states). -/
def pdnLTI : RatLTI 49 1 1 where
  A := pdnCert.dec.A
  B := [[0], [(10000000000/23 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)],
    [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)],
    [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)],
    [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)],
    [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)],
    [(10000000000/21 : ℚ)], [(10000000000/21 : ℚ)], [(10000000000/23 : ℚ)], [0], [0], [0], [0],
    [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0],
    [0], [500000000], [500000000], [500000000], [500000000], [500000000], [400000000], [400000000]]
  C := [[0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1),
    (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (-1), (-1), (-1), (-1), (-1), (-1), (-1)]]
  D := [[0]]

/-- The computed input, output and feedthrough rows of the realization of `pdnText`
agree with `pdnLTI`. -/
theorem pdn_rows :
    eqSparse pdnCert.real.B (sparseOfRows pdnLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows pdnCert.dec
        (pdnParsed.netlist.probeSparse pdnParsed.probes)) (sparseOfRows pdnLTI.C) = true ∧
      eqSparse (pdnCert.real.feedthroughRows pdnCert.dec
        (pdnParsed.netlist.probeSparse pdnParsed.probes)) (sparseOfRows pdnLTI.D) =
        true := by
  decide +kernel

/-- **The checked realization of `pdnText` is the rational model `pdnLTI`.** -/
theorem pdn_realization :
    pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real pdnParsed.probes =
      pdnLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse pdn_rows.1,
    realOfSparse_eq_of_eqSparse pdn_rows.2.1, realOfSparse_eq_of_eqSparse pdn_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The blocks of `pdnLTI`, one per branch, grouped by branch type: the `2.2 µF` part, the VRM
and static path (`REFF + RVRM = 5 mΩ`, `LVRM = 2.3 nH`), the sixteen `1 µF` parts, the five
`0.1 µF` parts and the two `10 µF` parts. Each part lists the capacitor voltage, then the
inductor current; the order of the states of `pdnLTI` is the decoupling's, not this one. -/
def pdnGroups : List (RatLTI.BlockGroup 49 1 1) :=
  [⟨2, seriesRLC (3/200) (23/10000000000) (99/50000000), [[0, 18]]⟩,
    ⟨1, seriesRL (1/200) (23/10000000000), [[1]]⟩,
    ⟨2, seriesRLC (1/50) (21/10000000000) (9/10000000), [[24, 2], [25, 3], [26, 4], [27, 5],
      [28, 6], [29, 7], [30, 8], [31, 9], [32, 10], [33, 11], [34, 12], [35, 13], [36, 14],
      [37, 15], [38, 16], [39, 17]]⟩,
    ⟨2, seriesRLC (1/25) (1/500000000) (9/100000000), [[19, 42], [20, 43], [21, 44], [22, 45],
      [23, 46]]⟩,
    ⟨2, seriesRLC (1/100) (1/400000000) (9/1000000), [[40, 47], [41, 48]]⟩]

/-- **`pdnLTI` is block diagonal by branch**, and its blocks are the branch models of
`pdnGroups`. -/
theorem pdn_groupCheck : pdnLTI.groupCheck pdnGroups = true := by decide +kernel

/-- The parts of `pdnGroups` with the inductor currents of the first two `1 µF` branches swapped:
`[24, 3]` and `[25, 2]` in place of `[24, 2]` and `[25, 3]`. Every state still occurs exactly
once, but the row of the capacitor voltage `24` has a nonzero entry in the column of its own
current `2`, which is now in another part. -/
def pdnMispaired : List (List (Fin 49)) :=
  [[24, 3], [25, 2]] ++
    (pdnGroups.flatMap RatLTI.BlockGroup.parts).filter fun b => b != [24, 2] && b != [25, 3]

/-- **`blockCheck` rejects an off-block entry when the state coverage is valid**: the partition
`pdnMispaired` covers every state exactly once, so the rejection comes from the block
condition on the rows of `A`. -/
theorem pdn_mispaired_rejected :
    (List.finRange 49).all (fun i => pdnMispaired.flatten.count i == 1) = true ∧
      pdnLTI.blockCheck pdnMispaired = false := by
  decide +kernel

/-- The blocks of `lumpLTI`, in the order of `pdnGroups`: each group of `pdnGroups` lumped into
one branch. -/
def lumpGroups : List (RatLTI.BlockGroup 9 1 1) :=
  [⟨2, seriesRLC (3/200) (23/10000000000) (99/50000000), [[0, 3]]⟩,
    ⟨1, seriesRL (1/200) (23/10000000000), [[1]]⟩,
    ⟨2, seriesRLC (1/800) (21/160000000000) (9/625000), [[5, 2]]⟩,
    ⟨2, seriesRLC (1/125) (1/2500000000) (9/20000000), [[4, 7]]⟩,
    ⟨2, seriesRLC (1/200) (1/800000000) (9/500000), [[6, 8]]⟩]

/-- `lumpLTI` is block diagonal by branch, with the blocks of `lumpGroups`. -/
theorem lump_groupCheck : lumpLTI.groupCheck lumpGroups = true := by decide +kernel

/-- **The flattened and the lumped baselines have the same transfer function**, wherever neither
has a pole: by the parallel sum, `H = D + Σ_g m_g H_g` for `pdnLTI` and `H = D + Σ_g H'_g` for
`lumpLTI`, and `m_g H_g = H'_g` because `m` equal R–L–C branches in parallel are one branch with
`R / m`, `L / m` and `m C` (`nsmul_seriesRLC_transferFunction`). -/
theorem pdn_transferFunction_eq {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix (Fin 49) (Fin 49) ℂ) - pdnLTI.toSystem.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix (Fin 9) (Fin 9) ℂ) - lumpLTI.toSystem.A.map (algebraMap ℝ ℂ))) :
    pdnLTI.toSystem.transferFunction s = lumpLTI.toSystem.transferFunction s := by
  rw [pdnLTI.transferFunction_eq_sum_groups pdn_groupCheck h₁,
    lumpLTI.transferFunction_eq_sum_groups lump_groupCheck h₂]
  simp only [pdnGroups, lumpGroups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  rw [nsmul_seriesRLC_transferFunction (k := 16) (by norm_num) _ _ _ (by norm_num) (by norm_num),
    nsmul_seriesRLC_transferFunction (k := 5) (by norm_num) _ _ _ (by norm_num) (by norm_num),
    nsmul_seriesRLC_transferFunction (k := 2) (by norm_num) _ _ _ (by norm_num) (by norm_num)]
  norm_num
  rfl

/-- If `ẋ = A x` is exponentially stable, `i ω I - A` is invertible at every real `ω`. -/
theorem isUnit_of_isExponentiallyStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (toEuclideanCLM (𝕜 := ℝ) A).IsExponentiallyStable) (ω : ℝ) :
    IsUnit (((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)) := by
  obtain ⟨_, α, hα, h⟩ := hA
  by_contra hu
  have hmem : (ω : ℂ) * Complex.I ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have := re_le_of_forall_norm_le h hmem
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_zero] at this
  linarith

/-- The flattened network is exponentially stable with the port shorted (`pdnSLyap_check`). -/
theorem pdnLTI_isExponentiallyStable :
    (toEuclideanCLM (𝕜 := ℝ) pdnLTI.toSystem.A).IsExponentiallyStable := by
  have hA := SparseLyapunovCert.isExponentiallyStable_of_check pdnSLyap_check
  rw [show (ofSparse 49 49 (sparseOfRows pdnCert.dec.A)).map ((↑) : ℚ → ℝ) =
    realOfRows 49 49 pdnCert.dec.A from realOfSparse_sparseOfRows _ _ _] at hA
  exact hA

/-- On a band where the lumped admittance check accepts, the port impedances of the flattened
and the lumped baselines agree. -/
theorem impedance_pdn_eq {B : FreqBand} {γsq : ℚ} (h : lumpLTI.gainGe 0 0 B γsq = true) {f : ℝ}
    (hf : B.Mem (2 * π * f)) : impedance pdnLTI.toSystem f = impedance lumpLTI.toSystem f := by
  unfold impedance
  rw [pdn_transferFunction_eq (isUnit_of_isExponentiallyStable pdnLTI_isExponentiallyStable _)
    (lumpLTI.isUnit_of_gainGe h hf)]

/-- **The flattened baseline meets the banded target of Table 7-9**, with the certified bounds
`10.7 mΩ ≤ 12 mΩ` up to `1 MHz`, `9.5 mΩ ≤ 20 mΩ` on `1–20 MHz` and `26.3 mΩ ≤ 40 mΩ` on
`20–50 MHz`, for the port impedance of the checked realization of the circuit read from
`pdnText` (49 states, one branch per capacitor; `pdnText_guarantee`). The band certificates are
those of `lumpText`, transferred by `impedance_pdn_eq`. -/
theorem pdn_impedance_le {f : ℝ} (hf : 0 ≤ f) :
    (f ≤ 10 ^ 6 → ‖impedance (pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real
        pdnParsed.probes) f‖ ≤ 107 / 10000) ∧
      (10 ^ 6 ≤ f → f ≤ 2 * 10 ^ 7 → ‖impedance (pdnParsed.netlist.sparseRealization
        pdnCert.dec pdnCert.real pdnParsed.probes) f‖ ≤ 19 / 2000) ∧
      (2 * 10 ^ 7 ≤ f → f ≤ 5 * 10 ^ 7 → ‖impedance (pdnParsed.netlist.sparseRealization
        pdnCert.dec pdnCert.real pdnParsed.probes) f‖ ≤ 263 / 10000) := by
  have h := lump_impedance_le hf
  rw [lump_realization] at h
  rw [pdn_realization]
  exact ⟨fun h₁ => impedance_pdn_eq lump_band1 (mem_band₁ hf h₁) ▸ h.1 h₁,
    fun h₁ h₂ => impedance_pdn_eq lump_band2 (mem_band₂ h₁ h₂) ▸ h.2.1 h₁ h₂,
    fun h₁ h₂ => impedance_pdn_eq lump_band3 (mem_band₃ h₁ h₂) ▸ h.2.2 h₁ h₂⟩

/-- If `x ≥ 0` and `x² = q` with `0 < q < (1 / c)²` and `c > 0`, then `c < x⁻¹`. -/
theorem lt_inv_of_sq_eq {x q c : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = q) (h0 : 0 < q)
    (h1 : q < (1 / c) ^ 2) (hc : 0 < c) : c < x⁻¹ := by
  have hx0 : 0 < x := by
    rcases hx.lt_or_eq with h' | h'
    · exact h'
    · subst h'; simp at h; linarith
  rw [lt_inv_comm₀ hc hx0]
  have : x < 1 / c := by nlinarith [one_div_pos.2 hc]
  simpa using this

/-! ### Negative client: without the `10 µF` capacitors -/

/-- A sub-band of `band₁` around the anti-resonance that the `10 µF` parts damp:
`4.8 · 10⁶ ≤ |ω| ≤ 4.9 · 10⁶` rad/s, about `0.764–0.780 MHz`. -/
def band₁ₐ : FreqBand := ⟨4800000, some 4900000⟩

/-- **The `12 mΩ` band fails without the `10 µF` parts**: the lower admittance verdict for
`|Z| ≤ 12 mΩ` on `band₁ₐ` is a violation at `ω = 4.8 · 10⁶` rad/s. -/
theorem no10_band1_violated :
    no10LTI.gainGeVerdict 0 0 band₁ₐ ((1 / (12 / 1000 : ℚ)) ^ 2) = .violated 4800000 := by
  decide +kernel

/-- The exact squared admittance at the witness is positive and below `(1 / 12 mΩ)²`. -/
theorem no10_point : no10LTI.pointOk band₁ₐ 4800000 = true ∧
    0 < no10LTI.sqGainAt 0 0 4800000 ∧
      no10LTI.sqGainAt 0 0 4800000 < (1 / (12 / 1000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The violation, as a statement about the circuit read from `no10Text`**: at
`ω = 4.8 · 10⁶` rad/s, which is below `2π · 1 MHz` (so in the `12 mΩ` band of Table 7-9), the
port impedance of the checked realization exceeds `12 mΩ`. -/
theorem no10_impedance_gt :
    (4800000 : ℝ) < 2 * π * 10 ^ 6 ∧
      12 / 1000 < ‖-((no10Parsed.netlist.sparseRealization no10Cert.dec no10Cert.real
        no10Parsed.probes).transferFunction ((((4800000 : ℚ) : ℝ) : ℂ) * Complex.I) 0 0)⁻¹‖ := by
  refine ⟨by nlinarith [Real.pi_gt_d4], ?_⟩
  obtain ⟨hp, h0, h1⟩ := no10_point
  have hx := (no10LTI.sq_norm_eq_sqGainAt hp 0 0).2.2
  have h0' := (Rat.cast_pos (K := ℝ)).2 h0
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  push_cast at h1'
  rw [no10_realization, norm_neg, norm_inv]
  exact lt_inv_of_sq_eq (norm_nonneg _) hx h0' h1' (by norm_num)

end CslibFrontierTests.AM62PxPDN
