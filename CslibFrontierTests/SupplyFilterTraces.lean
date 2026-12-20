/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads private fixtures: the LC filter `lcText`, `lcParsed`, `lcG`, `lcCert`, its
-- certified gain `lc_l1` and `lcText_check`/`lcText_parse` from `L1GainCertificate`, and the WDDL
-- half adder `halfAdder`, `encode`, `halfAdder_isWDDL`, `halfAdder_inputsValid` and
-- `halfAdder_stateValid` from `DualRail`.
import all CslibFrontierTests.L1GainCertificate
import all CslibFrontierTests.DualRail
import CslibFrontier.Languages.Digital.DualRailDeclared
import CslibFrontier.Foundations.Analysis.ODE.SingleInputGain
import CslibFrontier.Probability.Distinguishing
import CslibFrontier.Probability.Distinguishing.LinearSystem

/-! # Sampled rail voltages of an LC supply filter in Gaussian noise

The client of `Cslib.Probability.abs_measureReal_pi_gaussianReal_output_sub_le` and of
`Cslib.ForMathlib.LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`, on the LC supply filter
`lcText` of
`CslibFrontierTests.L1GainCertificate` (regulator, `1 µH` with `20 mΩ`, `100 µF` with `5 mΩ`
ESR, the load current as the input and the rail voltage as the output).

## The model

A load draws a current `i_b (t)` from the rail, where `b ∈ {0, 1}` is one of two hypotheses.
The two currents differ by at most `I` at every time, `|i₀ (t) - i₁ (t)| ≤ I`. The rail voltage
is observed at `d` sample times per run, with additive Gaussian noise of variance at least `σ²`,
independent across samples and runs, and `N` runs are recorded. All of this is a hypothesis of
the statements below; nothing here says which loads or instruments satisfy it.

## What is proved

* `lc_rail_sub_le`: two trajectories of the circuit from rest whose load currents differ by at
  most `I` have rail voltages within `ε I` of each other at every `t ≥ 0`, with
  `ε = 0.005 + 0.51085 Ω` from the certified `L¹` norm `lc_l1` and the feedthrough `|D| = 5 mΩ`.
* `lc_advantage_le`, `lc_trace_count`: every measurable test on `N` recorded runs of `d` samples
  has advantage at most `√(N d (ε I)² / (4 σ²))`; advantage `δ` needs `4 δ² σ² ≤ N d (ε I)²`.
* Numbers, for one sample per run and advantage `1/2`, with `σ = 100 µV`:
  - for `I = 1 mA` the bound says nothing: the certified rail deviation `ε I ≈ 0.52 mV` is five
    times the noise level, so `4 δ² σ² ≤ N d (ε I)²` already holds for `N = 1`;
  - `lc_trace_count_1uA`: for `I = 1 µA`, `N ≥ 37580`;
  - `lc_trace_count_injected`: for `I = 1 mA` with independent injected Gaussian noise of variance
    at least `10⁻⁴ V²` (`10 mV` rms) added to every sample, `N ≥ 376`.

## A WDDL half adder behind the filter

The client of `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`: the WDDL half adder
`halfAdder` of `CslibFrontierTests.DualRail` draws its supply current through the filter. Declared,
as hypotheses: the half adder runs at `100 MHz` (`T = 10 ns`) on a `1 V` rail with every load
capacitance in `[0.9 fF, 1.1 fF]`; every rising wire draws `C w * V` with the triangular pulse
`Cslib.Digital.trianglePulse T` of width `T`, height `2 / T` and area `1`; the load current is a
data-independent, continuous background plus the half adder's current on the input sequence of the
secret.

* `adderCurrent_sub_le`: on any two input sequences the two supply currents differ by at most
  `6 * (0.2 fF) * (1 V) * (2 / 10 ns) = 0.24 µA` at every time.
* `adder_trace_count`: with Gaussian noise of variance at least `(100 µV)²` on one sample of the
  rail per run, a test with advantage `1/2` needs at least `652428` runs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyFilterTraces

open Set Matrix MeasureTheory ProbabilityTheory Cslib.Probability
  CslibFrontierTests.L1GainCertificate
open scoped NNReal

/-- The certified gain from load current to rail voltage, `|D| + ‖h‖₁ ≤ 0.005 + 0.51085 Ω`. -/
theorem lc_gain_le : |lcG.toSystem.D 0 0| + ∫ t in Ioi 0, |lcG.toSystem.responseKernel t 0 0| ≤
    1 / 200 + 33479 / 65536 := by
  have hl := lc_l1.2.2
  push_cast at hl
  rw [lc_abs_D]
  linarith

/-- **The rail deviation between two load currents.** Two trajectories of the circuit from rest
(no inductor current, uncharged capacitor), driven by load currents continuous on `[0, ∞)` that
differ by at most `I`, have rail voltages within `(0.005 + 0.51085) I` at every `t ≥ 0`. -/
theorem lc_rail_sub_le {u₀ u₁ : ℝ → Fin lcParsed.netlist.inputs → ℝ}
    (hu₀ : ContinuousOn u₀ (Ici 0)) (hu₁ : ContinuousOn u₁ (Ici 0)) {I : ℝ}
    (hI : ∀ t, 0 ≤ t → |u₀ t 0 - u₁ t 0| ≤ I) {φ₀ φ₁ : ℝ → Fin lcParsed.netlist.nodes → ℝ}
    {i₀ i₁ : ℝ → Fin lcParsed.netlist.branches.length → ℝ}
    (h₀ : lcParsed.netlist.IsTrajectoryOn u₀ φ₀ i₀ (Ici 0)) (hi₀ : i₀ 0 1 = 0)
    (hφ₀ : φ₀ 0 2 = φ₀ 0 3) (h₁ : lcParsed.netlist.IsTrajectoryOn u₁ φ₁ i₁ (Ici 0))
    (hi₁ : i₁ 0 1 = 0) (hφ₁ : φ₁ 0 2 = φ₁ 0 3) {t : ℝ} (ht : 0 ≤ t) :
    |φ₀ t 2 - φ₁ t 2| ≤ (1 / 200 + 33479 / 65536) * I := by
  rw [lc_rail_eq hu₀ h₀ hi₀ hφ₀ ht, lc_rail_eq hu₁ h₁ hi₁ hφ₁ ht]
  exact Cslib.ForMathlib.LTISystem.abs_zeroStateOutput_sub_apply_le_of_single (S := lcG.toSystem) ht
    (hu₀.mono Icc_subset_Ici_self) (hu₁.mono Icc_subset_Ici_self) (j := 0)
    (fun _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) (fun s hs => hI s hs.1) 0 lc_l1.1
    lc_gain_le

/-- `N` runs of the circuit under the two hypotheses: in run `r`, trajectories from rest driven by
load currents `u₀ r`, `u₁ r`, continuous on `[0, ∞)`, that differ by at most `I`. -/
structure LoadPairs (N : ℕ) (I : ℝ) where
  /-- The load currents under hypothesis `0`. -/
  u₀ : Fin N → ℝ → Fin lcParsed.netlist.inputs → ℝ
  /-- The load currents under hypothesis `1`. -/
  u₁ : Fin N → ℝ → Fin lcParsed.netlist.inputs → ℝ
  /-- The node potentials under hypothesis `0`. -/
  φ₀ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The node potentials under hypothesis `1`. -/
  φ₁ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The branch currents under hypothesis `0`. -/
  i₀ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- The branch currents under hypothesis `1`. -/
  i₁ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- The load currents under hypothesis `0` are continuous on `[0, ∞)`. -/
  hu₀ : ∀ r, ContinuousOn (u₀ r) (Ici 0)
  /-- The load currents under hypothesis `1` are continuous on `[0, ∞)`. -/
  hu₁ : ∀ r, ContinuousOn (u₁ r) (Ici 0)
  /-- The two load currents differ by at most `I`. -/
  hI : ∀ r t, 0 ≤ t → |u₀ r t 0 - u₁ r t 0| ≤ I
  /-- Under hypothesis `0`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₀ : ∀ r, lcParsed.netlist.IsTrajectoryOn (u₀ r) (φ₀ r) (i₀ r) (Ici 0)
  /-- Under hypothesis `1`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₁ : ∀ r, lcParsed.netlist.IsTrajectoryOn (u₁ r) (φ₁ r) (i₁ r) (Ici 0)
  /-- Under hypothesis `0`, every run starts from rest (no inductor current, uncharged
  capacitor). -/
  rest₀ : ∀ r, i₀ r 0 1 = 0 ∧ φ₀ r 0 2 = φ₀ r 0 3
  /-- Under hypothesis `1`, every run starts from rest (no inductor current, uncharged
  capacitor). -/
  rest₁ : ∀ r, i₁ r 0 1 = 0 ∧ φ₁ r 0 2 = φ₁ r 0 3

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra Mathlib.Tactic.Matrix in
/-- `LoadPairs` has instances: in every run, both hypotheses sit at the operating point of the
circuit (all potentials and currents `0`) with no load current, so the trajectory and rest
conditions hold together. -/
example (N : ℕ) : Nonempty (LoadPairs N 0) := by
  obtain ⟨P, hP, g⟩ := exists_parse_of_checkText lcText_check
  rw [lcText_parse] at hP
  cases hP
  exact ⟨⟨fun _ => 0, fun _ => 0,
    fun _ _ j => realOfList _ lcCert.z₀ (Fin.castAdd _ j),
    fun _ _ j => realOfList _ lcCert.z₀ (Fin.castAdd _ j),
    fun _ _ b => realOfList _ lcCert.z₀ (Fin.natAdd _ b),
    fun _ _ b => realOfList _ lcCert.z₀ (Fin.natAdd _ b),
    fun _ => continuousOn_const, fun _ => continuousOn_const, fun _ _ _ => by simp,
    fun _ => g.1, fun _ => g.1, fun _ => by simp [realOfList, ofList_apply, lcCert],
    fun _ => by simp [realOfList, ofList_apply, lcCert]⟩⟩

/-- The law of the record: the rail voltage of run `r` at the sample times `τ r k`, plus Gaussian
noise of variance `v`, independent across samples and runs. -/
noncomputable def railLaw {N d : ℕ} (φ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ)
    (τ : Fin N → Fin d → ℝ) (v : ℝ≥0) : Measure (Fin N → Fin d → ℝ) :=
  Measure.pi fun r => Measure.pi fun k => gaussianReal (φ r (τ r k) 2) v

variable {N d : ℕ} {I σsq : ℝ} {v : ℝ≥0} {τ : Fin N → Fin d → ℝ} {A : Set (Fin N → Fin d → ℝ)}

/-- Every sample difference is at most `ε I`. -/
theorem LoadPairs.abs_sub_le (L : LoadPairs N I) (hτ : ∀ r k, 0 ≤ τ r k) (r : Fin N) (k : Fin d) :
    |L.φ₀ r (τ r k) 2 - L.φ₁ r (τ r k) 2| ≤ (1 / 200 + 33479 / 65536) * I :=
  lc_rail_sub_le (L.hu₀ r) (L.hu₁ r) (L.hI r) (L.h₀ r) (L.rest₀ r).1 (L.rest₀ r).2 (L.h₁ r)
    (L.rest₁ r).1 (L.rest₁ r).2 (hτ r k)

/-- **The advantage bound for the filter.** Every measurable test on `N` runs of `d` noisy samples
of the rail voltage has advantage at most `√(N d (ε I)² / (4 σ²))`, `ε = 0.005 + 0.51085`. -/
theorem lc_advantage_le (L : LoadPairs N I) (hτ : ∀ r k, 0 ≤ τ r k) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hA : MeasurableSet A) :
    |(railLaw L.φ₀ τ v).real A - (railLaw L.φ₁ τ v).real A| ≤
      √(N * d * ((1 / 200 + 33479 / 65536) * I) ^ 2 / (4 * σsq)) :=
  abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le hσ hv (L.abs_sub_le hτ) hA

/-- **The trace count for the filter.** A test with advantage at least `δ ≥ 0` needs
`4 δ² σ² ≤ N d (ε I)²`. -/
theorem lc_trace_count (L : LoadPairs N I) (hτ : ∀ r k, 0 ≤ τ r k) (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(railLaw L.φ₀ τ v).real A - (railLaw L.φ₁ τ v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * d * ((1 / 200 + 33479 / 65536) * I) ^ 2 :=
  four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le hσ hv
    (L.abs_sub_le hτ) hA hδ hadv

/-- **`I = 1 µA`, `σ = 100 µV`, one sample per run.** Advantage `1/2` needs `N ≥ 37580` runs. -/
theorem lc_trace_count_1uA {τ : Fin N → Fin 1 → ℝ} {A : Set (Fin N → Fin 1 → ℝ)}
    (L : LoadPairs N (1 / 10 ^ 6)) (hτ : ∀ r k, 0 ≤ τ r k) (hv : (1 / 10 ^ 8 : ℝ) ≤ v)
    (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤ |(railLaw L.φ₀ τ v).real A - (railLaw L.φ₁ τ v).real A|) :
    37580 ≤ N := by
  have h := lc_trace_count L hτ (by norm_num) hv hA (by norm_num) hadv
  have hN : (37579 : ℝ) < N := by norm_num at h; linarith
  exact_mod_cast hN

/-- **Injected noise.** With `I = 1 mA`, `σ = 100 µV`, one sample per run, and an independent
injected Gaussian noise of variance `w ≥ 10⁻⁴ V²` added to every sample (so a sample has law
`gaussianReal (v_rail) v ∗ gaussianReal 0 w`, which is `gaussianReal (v_rail) (v + w)` by
`ProbabilityTheory.gaussianReal_conv_gaussianReal`), advantage `1/2` needs `N ≥ 376` runs. -/
theorem lc_trace_count_injected {τ : Fin N → Fin 1 → ℝ} {A : Set (Fin N → Fin 1 → ℝ)}
    (L : LoadPairs N (1 / 1000)) (hτ : ∀ r k, 0 ≤ τ r k) (hv : (1 / 10 ^ 8 : ℝ) ≤ v) {w : ℝ≥0}
    (hw : (1 / 10 ^ 4 : ℝ) ≤ w) (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤
      |(Measure.pi fun r => Measure.pi fun k =>
          gaussianReal (L.φ₀ r (τ r k) 2) v ∗ gaussianReal 0 w).real A -
        (Measure.pi fun r => Measure.pi fun k =>
          gaussianReal (L.φ₁ r (τ r k) 2) v ∗ gaussianReal 0 w).real A|) :
    376 ≤ N := by
  simp_rw [gaussianReal_conv_gaussianReal, add_zero] at hadv
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le
    (σsq := 1 / 10 ^ 8 + 1 / 10 ^ 4) (by norm_num) (by push_cast; linarith) (L.abs_sub_le hτ) hA
    (by norm_num) hadv
  have hN : (375 : ℝ) < N := by norm_num at h; nlinarith
  exact_mod_cast hN

/-- The general statement `abs_measureReal_pi_gaussianReal_output_sub_le` for the realization
`lcG` itself, from any common initial state per run. -/
example {u₀ u₁ : Fin N → ℝ → Fin 1 → ℝ} {x₀ x₁ : Fin N → ℝ → Fin 2 → ℝ}
    (hx₀ : ∀ r, lcG.toSystem.IsSolutionOn (u₀ r) (x₀ r) (Ici 0))
    (hx₁ : ∀ r, lcG.toSystem.IsSolutionOn (u₁ r) (x₁ r) (Ici 0))
    (hu₀ : ∀ r, ContinuousOn (u₀ r) (Ici 0)) (hu₁ : ∀ r, ContinuousOn (u₁ r) (Ici 0))
    (h₀ : ∀ r, x₀ r 0 = x₁ r 0) (hI : ∀ r s, 0 ≤ s → |u₀ r s 0 - u₁ r s 0| ≤ I)
    (hτ : ∀ r k, 0 ≤ τ r k) (hσ : 0 < σsq) (hv : σsq ≤ v) (hA : MeasurableSet A) :
    |(Measure.pi fun r => Measure.pi fun k => gaussianReal
          ((lcG.toSystem.C *ᵥ x₀ r (τ r k) + lcG.toSystem.D *ᵥ u₀ r (τ r k)) 0) v).real A -
        (Measure.pi fun r => Measure.pi fun k => gaussianReal
          ((lcG.toSystem.C *ᵥ x₁ r (τ r k) + lcG.toSystem.D *ᵥ u₁ r (τ r k)) 0) v).real A| ≤
      √(N * d * ((1 / 200 + 33479 / 65536) * I) ^ 2 / (4 * σsq)) :=
  abs_measureReal_pi_gaussianReal_output_sub_le hx₀ hx₁ hu₀ hu₁ h₀
    (fun _ _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) hI 0 lc_l1.1 lc_gain_le hτ hσ hv hA

open Cslib Cslib.Digital CslibFrontierTests.DualRail

/-- The supply current of the half adder over `K` cycles of `10 ns` on a `1 V` rail, with the
load capacitances `C`, on the input sequence `ab`. -/
noncomputable def adderCurrent (C : ℕ → ℝ) (K : ℕ) (ab : ℕ → Bool × Bool) : ℝ → ℝ :=
  halfAdder.netlist.supplyCurrent C 1 (trianglePulse (1 / 10 ^ 8)) (1 / 10 ^ 8) K
    (fun k => encode (ab k).1 (ab k).2) ![]

/-- **The data-dependent current of the half adder**: with load capacitances in
`[0.9 fF, 1.1 fF]`, the supply currents on any two input sequences differ by at most
`0.24 µA = 3 / 12500000 A` at every time. -/
theorem adderCurrent_sub_le {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16)
    (K : ℕ) (ab ab' : ℕ → Bool × Bool) (t : ℝ) :
    |adderCurrent C K ab t - adderCurrent C K ab' t| ≤ 3 / 12500000 := by
  have h := DualRailNetlist.abs_sub_supplyCurrent_le halfAdder_isWDDL
    (fun k _ => halfAdder_inputsValid (ab k).1 (ab k).2) halfAdder_stateValid
    (fun k _ => halfAdder_inputsValid (ab' k).1 (ab' k).2) halfAdder_stateValid (fun w _ => hC w)
    zero_le_one
    (sum_abs_trianglePulse_le (T := 1 / 10 ^ 8) (by norm_num) K t)
  refine h.trans_eq ?_
  rw [show halfAdder.pairs.length = 6 from rfl]
  norm_num

/-- `N` runs of the filter, loaded by the half adder: in run `r`, the load current under secret `b`
is the background `bg r` plus the half adder's current on the input sequence `ab_b r`, and the
circuit runs from rest. -/
structure AdderRuns (N : ℕ) where
  /-- The load capacitances. -/
  C : ℕ → ℝ
  /-- Every load capacitance is in `[0.9 fF, 1.1 fF]`. -/
  hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16
  /-- The number of cycles. -/
  K : ℕ
  /-- The input sequences under secret `0`. -/
  ab₀ : Fin N → ℕ → Bool × Bool
  /-- The input sequences under secret `1`. -/
  ab₁ : Fin N → ℕ → Bool × Bool
  /-- The background current, the same under both secrets. -/
  bg : Fin N → ℝ → ℝ
  /-- The background current is continuous. -/
  hbg : ∀ r, Continuous (bg r)
  /-- The node potentials under secret `0`. -/
  φ₀ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The node potentials under secret `1`. -/
  φ₁ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The branch currents under secret `0`. -/
  i₀ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- The branch currents under secret `1`. -/
  i₁ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- Under secret `0`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₀ : ∀ r, lcParsed.netlist.IsTrajectoryOn (fun t _ => bg r t + adderCurrent C K (ab₀ r) t)
    (φ₀ r) (i₀ r) (Ici 0)
  /-- Under secret `1`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₁ : ∀ r, lcParsed.netlist.IsTrajectoryOn (fun t _ => bg r t + adderCurrent C K (ab₁ r) t)
    (φ₁ r) (i₁ r) (Ici 0)
  /-- Under secret `0`, every run starts from rest. -/
  rest₀ : ∀ r, i₀ r 0 1 = 0 ∧ φ₀ r 0 2 = φ₀ r 0 3
  /-- Under secret `1`, every run starts from rest. -/
  rest₁ : ∀ r, i₁ r 0 1 = 0 ∧ φ₁ r 0 2 = φ₁ r 0 3

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra Mathlib.Tactic.Matrix in
/-- `AdderRuns` has instances, for every `N`: capacitance `1 fF` (inside the box), no cycles
(`K = 0`, an empty pulse sum), no background, and every run at the operating point of the filter,
so the trajectory and rest conditions hold for each run. -/
example (N : ℕ) : Nonempty (AdderRuns N) := by
  obtain ⟨P, hP, g⟩ := exists_parse_of_checkText lcText_check
  rw [lcText_parse] at hP
  cases hP
  exact ⟨⟨fun _ => 1 / 10 ^ 15, fun _ => by norm_num, 0, fun _ _ => (false, false),
    fun _ _ => (false, false), fun _ _ => 0, fun _ => continuous_const,
    fun _ _ j => realOfList _ lcCert.z₀ (Fin.castAdd _ j),
    fun _ _ j => realOfList _ lcCert.z₀ (Fin.castAdd _ j),
    fun _ _ b => realOfList _ lcCert.z₀ (Fin.natAdd _ b),
    fun _ _ b => realOfList _ lcCert.z₀ (Fin.natAdd _ b),
    fun _ => by convert g.1 using 1; funext t j; simp [adderCurrent],
    fun _ => by convert g.1 using 1; funext t j; simp [adderCurrent],
    fun _ => by simp [realOfList, ofList_apply, lcCert],
    fun _ => by simp [realOfList, ofList_apply, lcCert]⟩⟩

/-- The load currents of `AdderRuns` differ by at most `0.24 µA`: they are load pairs of the
filter with `I = 3 / 12500000`. -/
noncomputable def AdderRuns.toLoadPairs {N : ℕ} (R : AdderRuns N) :
    LoadPairs N (3 / 12500000) where
  u₀ r t _ := R.bg r t + adderCurrent R.C R.K (R.ab₀ r) t
  u₁ r t _ := R.bg r t + adderCurrent R.C R.K (R.ab₁ r) t
  φ₀ := R.φ₀
  φ₁ := R.φ₁
  i₀ := R.i₀
  i₁ := R.i₁
  hu₀ r := (continuous_pi fun _ => (R.hbg r).add
    (Netlist.continuous_supplyCurrent _ _ _ (continuous_trianglePulse _) _ _ _ _)).continuousOn
  hu₁ r := (continuous_pi fun _ => (R.hbg r).add
    (Netlist.continuous_supplyCurrent _ _ _ (continuous_trianglePulse _) _ _ _ _)).continuousOn
  hI r t _ := by
    rw [add_sub_add_left_eq_sub]
    exact adderCurrent_sub_le R.hC _ _ _ t
  h₀ := R.h₀
  h₁ := R.h₁
  rest₀ := R.rest₀
  rest₁ := R.rest₁

/-- **The trace count for the half adder behind the filter.** With one sample of the rail per
run at a time `τ r 0 ≥ 0` and Gaussian noise of variance at least `(100 µV)²`, independent across
runs, a test with advantage `1/2` needs at least `652428` runs. -/
theorem adder_trace_count {N : ℕ} (R : AdderRuns N) {τ : Fin N → Fin 1 → ℝ}
    (hτ : ∀ r k, 0 ≤ τ r k) {v : ℝ≥0} (hv : (1 / 10 ^ 8 : ℝ) ≤ v)
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤ |(railLaw R.φ₀ τ v).real A - (railLaw R.φ₁ τ v).real A|) :
    652428 ≤ N := by
  have h := lc_trace_count R.toLoadPairs hτ (by norm_num) hv hA (by norm_num) hadv
  have hN : (652427 : ℝ) < N := by norm_num at h; linarith
  exact_mod_cast hN

/-- The WDDL half adder as a declared dual-rail implementation, at `100 MHz` on a `1 V` rail with
the triangular pulse of width `10 ns`. -/
private noncomputable def adderDecl (C : ℕ → ℝ) (K : ℕ) :
    DeclaredDualRail DualRail.halfAdder.ValidRun :=
  DualRail.halfAdder.toDeclared DualRail.halfAdder_isWDDL C zero_le_one (trianglePulse (1 / 10 ^ 8))
    (1 / 10 ^ 8) K (sum_abs_trianglePulse_le (by norm_num) K)

/-- Through `toDeclared`, the half adder's data-dependent current is at most `0.24 µA`, as in
`adderCurrent_sub_le`. -/
private example {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16) (K : ℕ)
    (r r' : DualRail.halfAdder.ValidRun) (t : ℝ) :
    |(adderDecl C K).current r t - (adderDecl C K).current r' t| ≤ 3 / 12500000 := by
  refine ((adderDecl C K).abs_current_sub_le (Cmin := 9 / 10 ^ 16)
    (Cmax := 11 / 10 ^ 16) (fun j b => ?_) r r' t).trans_eq ?_
  · cases b
    · exact hC _
    · exact hC _
  · simp only [adderDecl, DualRailNetlist.toDeclared,
      show DualRail.halfAdder.pairs.length = 6 from rfl]
    norm_num

/-- Through `toDeclared`, the half adder's supply current as the load current of the LC filter:
on two runs, from the same filter state, `d` samples of the rail voltage differ by at most
`d (ε · 0.24 µA)²` in squared Euclidean norm, with the certified gain `ε = 0.005 + 0.51085 Ω`. -/
private example {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16) (K : ℕ)
    {r₀ r₁ : DualRail.halfAdder.ValidRun} {u₀ u₁ : ℝ → Fin 1 → ℝ} {x₀ x₁ : ℝ → Fin 2 → ℝ}
    (hx₀ : lcG.toSystem.IsSolutionOn u₀ x₀ (Ici 0))
    (hx₁ : lcG.toSystem.IsSolutionOn u₁ x₁ (Ici 0)) (hu₀ : ContinuousOn u₀ (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (h₀ : x₀ 0 = x₁ 0)
    (hR₀ : ∀ s, 0 ≤ s → u₀ s 0 = (adderDecl C K).current r₀ s)
    (hR₁ : ∀ s, 0 ≤ s → u₁ s 0 = (adderDecl C K).current r₁ s) {d : ℕ} {τ : Fin d → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) :
    ∑ k, ((lcG.toSystem.C *ᵥ x₀ (τ k) + lcG.toSystem.D *ᵥ u₀ (τ k)) 0 -
        (lcG.toSystem.C *ᵥ x₁ (τ k) + lcG.toSystem.D *ᵥ u₁ (τ k)) 0) ^ 2 ≤
      d * ((1 / 200 + 33479 / 65536) * (3 / 12500000)) ^ 2 := by
  refine ((adderDecl C K).sum_sq_output_sub_le (Cmin := 9 / 10 ^ 16) (Cmax := 11 / 10 ^ 16)
    hx₀ hx₁ hu₀ hu₁ h₀ (fun _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) hR₀ hR₁
    (fun j b => ?_) 0 lc_l1.1 lc_gain_le hτ).trans_eq ?_
  · cases b
    · exact hC _
    · exact hC _
  · simp only [adderDecl, DualRailNetlist.toDeclared,
      show DualRail.halfAdder.pairs.length = 6 from rfl]
    norm_num

/-- With a residual charge whose per-cycle difference is at most `X ≥ 0` on every cycle `k < K`
(for example nets outside the rail pairs), the half adder's supply currents differ by at most
`(∑ |C t - C f| · 1 V + X) · 2 / 10 ns`. -/
private example (C : ℕ → ℝ) (K : ℕ) {res₀ res₁ : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hres : ∀ k < K, |res₀ k - res₁ k| ≤ X) (r r' : DualRail.halfAdder.ValidRun) (t : ℝ) :
    |((adderDecl C K).current r t + pulseTrain res₀ (trianglePulse (1 / 10 ^ 8)) (1 / 10 ^ 8) K t) -
        ((adderDecl C K).current r' t +
          pulseTrain res₁ (trianglePulse (1 / 10 ^ 8)) (1 / 10 ^ 8) K t)| ≤
      ((DualRail.halfAdder.pairs.map fun q => |C q.t - C q.f|).sum + X) * (2 / (1 / 10 ^ 8)) := by
  have h := (adderDecl C K).abs_current_add_sub_le_sum hX hres r r' t
  rw [adderDecl, DualRailNetlist.sum_abs_toDeclared_C] at h
  simpa only [adderDecl, DualRailNetlist.toDeclared, mul_one] using h

end CslibFrontierTests.SupplyFilterTraces
