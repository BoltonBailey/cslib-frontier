/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.NoiseBudget
import CslibFrontier.Languages.Electrical.SampledNoise

/-!
# A certified noise floor at an ADC tap, from netlist text

The client of `CslibFrontier.Languages.Electrical.NoiseFloor` (issue #10769, milestone 4b): an
analog noise source whose floor holds over an operating box. The netlist `noiseText` is

* the thermal noise current of `RN = 100 kΩ` (the source `IRN`, input `0`), amplified by a
  voltage amplifier of gain `{A}` (the VCVS `E1`), a symbolic value with `A ∈ [90, 110]`;
* the output resistance `RO = 1 kΩ` into the tap node `t`, with `CT = 100 pF` and `RT = 10 kΩ`
  to ground (the anti-alias pole is near `1.75 MHz`);
* the shot noise of a diode's DC current into the tap (the source `ID`, input `1`), with
  `|I| ≥ 100 µA` on the operating box; the diode's small-signal resistance is not modelled;
* the probe `v(t)`, the voltage at the tap.

The band is `|f| ≤ 1 MHz`, half the sampling rate of an ADC at `2 MS/s`, and the operating box
is `T ≥ 273 K`, `|I| ≥ 100 µA` and `A ∈ [90, 110]`. The noise of `RO`, `RT` and the amplifier is
not modelled: it only adds to the port density.

`noise_floor`: for every temperature, diode current and gain of the box, the one-sided port
density at the tap is at least `7.5 · 10⁻¹² V² / Hz` (about `2.7 µV / √Hz`) on the band. The
untrusted generator's minimum over the box and the widened band is about `7.61 · 10⁻¹² V² / Hz`,
almost all of it from `RN`. The adjugate certificate, the transfer functions and the gain
floors come from an untrusted exact generator; the kernel checks them.

`noise_advantage`, the client of `CslibFrontier.Languages.Electrical.SampledNoise`: an ADC samples
the tap at `f_s = 2 MS/s`, so the band reaches `f_s / 2` and the samples of a trace carry white
noise of variance at least `7.5 · 10⁻¹² · 2 · 10⁶ / 2 = 7.5 · 10⁻⁶ V²` (about `2.7 mV` RMS). If
every trace is Gaussian with the covariance of the sampling model of the port density at its own
operating point in the box, and the mean traces of two secrets differ by at most `10 µV` per trace
in Euclidean norm, then `18750` traces give every test advantage at most `1/4`. The Gaussian law
and the sampling model are hypotheses; the floor is certified from the netlist text.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NoiseFloor

open Set Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly Cslib.RealRoot Cslib.Electrical
  Cslib.Electrical.Text

/-- The netlist text: an amplified resistor noise source and a shot-noise source at the tap. -/
def noiseText : String := "Amplified resistor noise and diode shot noise at an ADC tap
* IRN: thermal noise current of RN; ID: shot noise of the diode current into the tap.
IRN 0 n1 ac 1
RN n1 0 100k
E1 a 0 n1 0 {A}
RO a t 1k
CT t 0 100p
RT t 0 10k
ID 0 t ac 1
.probe v t
.end
"

/-- The reading of `noiseText`: `A` is parameter `0`. -/
abbrev noiseParsed : ParsedParamNetlist where
  parsed := {
    netlist := { nodes := 3, inputs := 2
                 branches := [⟨0, 1, .currentSource 0 (some 0)⟩, ⟨1, 0, .resistor 100000⟩,
                   ⟨2, 0, .vcvs 1 1 0⟩, ⟨2, 3, .resistor 1000⟩,
                   ⟨3, 0, .capacitor (1 / 10000000000)⟩, ⟨3, 0, .resistor 10000⟩,
                   ⟨0, 3, .currentSource 0 (some 1)⟩] }
    probes := [.voltage 3 0]
    nodeNames := ["n1".toList, "a".toList, "t".toList]
    branchNames := ["IRN".toList, "RN".toList, "E1".toList, "RO".toList, "CT".toList,
      "RT".toList, "ID".toList] }
  paramNames := ["a".toList]
  params := [none, none, some 0, none, none, none, none]

theorem noiseText_parse : parseParam noiseText = .ok noiseParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The parametric netlist of `noiseText`. -/
abbrev noise : ParamNetlist := noiseParsed.toParamNetlist

/-- The certificate: the determinant and the adjugate of the symbolic pencil. -/
def noiseCert : ParamCert where
  den := [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩]
  adj := [
    [
      [⟨[], 1100000000⟩, ⟨[0], 100⟩], [], [], [⟨[], 1100000000⟩, ⟨[0], 100⟩],
      [⟨[], -11000⟩, ⟨[0], (-1/1000 : ℚ)⟩], [], [], [], [], []],
    [
      [⟨[1], 1100000000⟩, ⟨[0, 1], 100⟩], [], [], [⟨[1], 1100000000⟩, ⟨[0, 1], 100⟩],
      [⟨[1], -11000⟩, ⟨[0, 1], (-1/1000 : ℚ)⟩], [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩], [], [], [], []],
    [
      [⟨[1], 1000000000⟩], [], [⟨[], 10000000⟩], [⟨[1], 1000000000⟩], [⟨[1], -10000⟩],
      [⟨[], 10000⟩], [⟨[], 10000⟩], [⟨[], 10000000⟩], [⟨[], -1000⟩], [⟨[], 10000000⟩]],
    [
      [], [], [], [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩], [], [], [], [], [], []],
    [
      [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩], [], [], [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩], [], [], [],
      [], [], []],
    [
      [⟨[1], -100000⟩, ⟨[0, 1], (-1/10 : ℚ)⟩], [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩], [⟨[], 10000⟩],
      [⟨[1], -100000⟩, ⟨[0, 1], (-1/10 : ℚ)⟩], [⟨[1], 1⟩, ⟨[0, 1], (1/1000000 : ℚ)⟩],
      [⟨[], -1⟩, ⟨[0], (-1/1000000 : ℚ)⟩], [⟨[], -1⟩, ⟨[0], (-1/1000000 : ℚ)⟩], [⟨[], 10000⟩],
      [⟨[], -1⟩], [⟨[], 10000⟩]],
    [
      [⟨[1], 100000⟩, ⟨[0, 1], (1/10 : ℚ)⟩], [], [⟨[], -10000⟩],
      [⟨[1], 100000⟩, ⟨[0, 1], (1/10 : ℚ)⟩], [⟨[1], -1⟩, ⟨[0, 1], (-1/1000000 : ℚ)⟩],
      [⟨[], 1⟩, ⟨[0], (1/1000000 : ℚ)⟩], [⟨[], 1⟩, ⟨[0], (1/1000000 : ℚ)⟩], [⟨[], -10000⟩],
      [⟨[], 1⟩], [⟨[], -10000⟩]],
    [
      [⟨[0, 1], (1/10 : ℚ)⟩], [], [⟨[0], (1/1000 : ℚ)⟩], [⟨[0, 1], (1/10 : ℚ)⟩],
      [⟨[0, 1], (-1/1000000 : ℚ)⟩], [⟨[0], (1/1000000 : ℚ)⟩], [⟨[0], (1/1000000 : ℚ)⟩],
      [⟨[], -11000⟩], [⟨[0], (-1/10000000 : ℚ)⟩], [⟨[0], (1/1000 : ℚ)⟩]],
    [
      [⟨[1], 100000⟩], [], [⟨[], 1000⟩], [⟨[1], 100000⟩], [⟨[1], -1⟩], [⟨[], 1⟩], [⟨[], 1⟩],
      [⟨[], 1000⟩], [⟨[], 1⟩, ⟨[0], (1/10000000 : ℚ)⟩], [⟨[], 1000⟩]],
    [
      [], [], [], [], [], [], [], [], [], [⟨[], 11000⟩, ⟨[0], (1/1000 : ℚ)⟩]]]

theorem noise_check : noiseCert.check noise = true := by decide +kernel

/-- The transfer function from `IRN` to the tap: `10⁹ A / (11000 + s / 1000)`. -/
def tfRN : ParamTF := ⟨[[], [1000000000]], [[11000, 1 / 1000]]⟩

/-- The transfer function from `ID` to the tap: `10⁷ / (11000 + s / 1000)`. -/
def tfD : ParamTF := ⟨[[10000000]], [[11000, 1 / 1000]]⟩

/-- The band `|f| ≤ 1 MHz`. -/
def band : FreqBand := ⟨0, some 1000000⟩

/-- The declared sources: the thermal noise of `RN` and the shot noise of at least `100 µA`. -/
def sources : Fin 2 → NoiseSource := ![.thermal 100000, .shot (1 / 10000)]

/-- The source terms, with the source floors at `273 K` and the gain floors
`|H_RN|² ≥ 5 · 10¹³ Ω²` and `|H_D|² ≥ 6 · 10⁵ Ω²` on the band and the gain interval. -/
def terms : Fin 2 → NoiseTerm :=
  ![⟨tfRN, (sources 0).psdLo 273, 50000000000000, .leaf, .leaf⟩,
    ⟨tfD, (sources 1).psdLo 273, 600000, .leaf, .leaf⟩]

theorem noise_tfMatch (k : Fin noise.netlist.inputs) :
    noiseCert.tfMatch noise noiseParsed.parsed.probes 0 k (terms k).tf = true := by
  revert k; decide +kernel

theorem noise_floorCheck : floorCheck terms band 90 110 (75 / 10 ^ 13) = true := by
  decide +kernel

/-- **The noise floor at the tap.** For every temperature `T ≥ 273 K`, every DC diode current
with `|I| ≥ 100 µA` and every amplifier gain `A ∈ [90, 110]`, the one-sided density at the tap of
the thermal noise of `RN` and the shot noise of the diode, through the AC responses of the
netlist `noiseText` at `A`, is at least `7.5 · 10⁻¹² V² / Hz` for `|f| ≤ 1 MHz`. -/
theorem noise_floor {T I A : ℝ} (hT : 273 ≤ T) (hI : 1 / 10000 ≤ |I|) (hA : A ∈ Icc 90 110) :
    (⟨band, 75 / 10 ^ 13⟩ : PsdFloor).Holds (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes (ParamNetlist.pt s fun _ => (A : ℂ))
        0 k)
      (fun k _ => (sources k).psd T I)) := by
  refine ParamCert.holds_portPSD_of_floorCheck noise_check 0 noise_tfMatch noise_floorCheck
    (fun k _ _ => ?_) (by exact_mod_cast hA)
  fin_cases k
  · exact NoiseSource.psdLo_le_psd (src := .thermal 100000) (tLo := 273)
      (fun _ h => by cases h; norm_num) (by simpa [NoiseSource.InBox] using hT)
  · exact NoiseSource.psdLo_le_psd (src := .shot (1 / 10000)) (tLo := 273) (fun _ h => nomatch h)
      (by simpa [NoiseSource.InBox] using hI)

open MeasureTheory ProbabilityTheory WithLp in
/-- **An advantage bound from the netlist.** `18750` traces of `d` samples at `2 MS/s`, each with
Gaussian noise whose covariance follows the sampling model of the port density of `noiseText`
at an operating point `(T j, I j, A j)` of the box, and mean traces at most `10 µV` apart per
trace: every test has advantage at most `1/4`. -/
theorem noise_advantage {d : ℕ} {T I A : Fin 18750 → ℝ} (hT : ∀ j, 273 ≤ T j)
    (hI : ∀ j, 1 / 10000 ≤ |I j|) (hA : ∀ j, A j ∈ Icc 90 110)
    {K : Fin 18750 → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ j, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A j : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T j) (I j))) 2000000 (K j))
    {s₀ s₁ : Fin 18750 → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 100000) ^ 2)
    (B : Set (Fin 18750 → Fin d → ℝ)) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp).real B -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp).real B| ≤
      1 / 4 := by
  refine (PsdFloor.abs_measureReal_pi_multivariateGaussian_sub_le (F := ⟨band, 75 / 10 ^ 13⟩)
    (by norm_num) (by norm_num) (by simp [band]) (by simp [band]; norm_num)
    (fun j => noise_floor (hT j) (hI j) (hA j)) hK hs B).trans (le_of_eq ?_)
  rw [show ((18750 : ℕ) : ℝ) * (1 / 100000) ^ 2 /
      (2 * (((75 / 10 ^ 13 : ℚ)) : ℝ) * 2000000) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end CslibFrontierTests.NoiseFloor

/-! ## Band-by-band noise budget on a flicker source with a low-frequency floor -/

namespace CslibFrontierTests.NoiseBudget

open Set Polynomial Cslib.LinearAlgebra Cslib.RealRoot Cslib.Electrical

/-- A flicker source `S f ≤ 10⁻¹⁶ (1 + 1000 / |f|)` declared on `[0, ∞)` paired with a floor
`S f ≥ 2 · 10⁻¹⁶` on `|f| ≤ 1`, through the low-pass `1 / (1 + s / 600)`. -/
def flicker : ShapedSource where
  tf := ⟨[[1]], [[1, 1 / 600]]⟩
  upper := ⟨[⟨⟨0, none⟩, [1 / 10 ^ 16, 1 / 10 ^ 13]⟩]⟩
  floors := [⟨⟨0, some 1⟩, 2 / 10 ^ 16⟩]

/-- A requirement `portPSD ≤ 3 · 10⁻¹⁸` on `1 kHz ≤ |f| ≤ 10 kHz`, with `‖H‖² ≤ 1/100`. -/
def flickerRow : BudgetRow 1 :=
  ⟨⟨1000, some 10000⟩, 3 / 10 ^ 18, fun _ => ⟨0, 1 / 100, .leaf, .leaf⟩, none⟩

/-- `budgetCheck` proves `flickerRow` on `1–10 kHz`, while on `|f| ≤ 1` the limit `10⁻¹⁷` is
refuted (`violated 0`) with lower data and `inconclusive` without it (`envOk` rejects the
inverse-power envelope at `0`). -/
theorem flicker_checks :
    budgetCheck (fun _ : Fin 1 => flicker) 0 1 [flickerRow] = true ∧
      rowVerdict (fun _ : Fin 1 => flicker) 0 1
        ⟨⟨0, some 1⟩, 1 / 10 ^ 17, fun _ => ⟨0, 2, .leaf, .leaf⟩,
          some fun _ => ⟨0, 1 / 2, .leaf, .leaf⟩⟩ = .violated 0 ∧
      rowVerdict (fun _ : Fin 1 => flicker) 0 1
        ⟨⟨0, some 1⟩, 1 / 10 ^ 17, fun _ => ⟨0, 2, .leaf, .leaf⟩, none⟩ = .inconclusive := by
  decide +kernel

/-- `flicker` admits a density supported on `|f| ≤ 1` despite `p.band` containing `f = 0` (while a
constant piece on `|f| ≤ 1` still bounds `f = 0`), and `portPSD_le_of_budgetCheck` applies directly
from an external `module`. -/
theorem flicker_admits_and_budget :
    let S : ℝ → ℝ := fun f => if |f| ≤ 1 then 2 / 10 ^ 16 else 0
    flicker.Admits S ∧
      ¬ (⟨⟨0, some 1⟩, [1]⟩ : EnvPiece).Bounds (fun f => if f = 0 then 2 else 0) ∧
      ∀ f, flickerRow.band.Mem f →
        portPSD (fun _ : Fin 1 => flicker.tf.eval 0) (fun _ => S) f ≤ (3 / 10 ^ 18 : ℚ) := by
  intro S
  have hS0 : ∀ f, 0 ≤ S f := fun f => by
    dsimp only [S]
    split_ifs
    · positivity
    · exact le_rfl
  have hAdm : flicker.Admits S := by
    refine ⟨hS0, fun p hp f _ hnz => ?_, fun F hF f hf => ?_⟩
    · simp only [flicker, List.mem_singleton] at hp
      subst hp
      have hpos : 0 < |f| := abs_pos.2 (hnz.resolve_left (by decide))
      simp only [envVal, ofCoeffList_cons, ofCoeffList_nil, map_zero, map_add, map_mul, aeval_C,
        aeval_X, eq_ratCast, S]
      split_ifs with hle
      · have hinv : (1 : ℝ) ≤ |f|⁻¹ := (one_le_inv₀ hpos).2 hle
        norm_num
        linarith
      · positivity
    · simp only [flicker, List.mem_singleton] at hF
      subst hF
      have hle : |f| ≤ 1 := by simpa using hf.2 1 rfl
      simp only [S, hle, ↓reduceIte]
      norm_num
  have hConst : ¬ (⟨⟨0, some 1⟩, [1]⟩ : EnvPiece).Bounds (fun f => if f = 0 then 2 else 0) := by
    intro hB
    have h0 := hB 0 (by simp [FreqBand.Mem]) (Or.inl le_rfl)
    norm_num [envVal, ofCoeffList_cons] at h0
  exact ⟨hAdm, hConst, portPSD_le_of_budgetCheck flicker_checks.1 (fun _ => hAdm) (κ := 0)
    (by norm_num) (fun _ _ _ _ _ _ => rfl) flickerRow List.mem_cons_self⟩

end CslibFrontierTests.NoiseBudget
