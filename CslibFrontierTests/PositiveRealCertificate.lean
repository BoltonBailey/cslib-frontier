/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the positive-real certificates)

import CslibFrontier.Algorithms.LinearAlgebra.PositiveRealCertificate

/-! # Tests for positive-real certificates and passivity violation witnesses

A `module` client: every acceptance and rejection is closed by `decide +kernel`, and the real
statements come from the public soundness theorems. All models are admittances: the input is the
port voltage and the output the inward port current, so `⟪u, y⟫` is the power absorbed.

* **A passive RLC one-port.** A series `R`–`L`–`C` branch (`R = 2`, `L = 1`, `C = 1/2`) in
  parallel with a conductance `G = 1/4`. The state is the inductor current and the capacitor
  voltage; the stored energy `L i² / 2 + C v² / 2` gives the storage matrix `P = diag (L, C)`, and
  the negated positive-real matrix is `diag (2 R, 0, 2 G)`. The certificate proves
  `∫₀ᵀ ⟪u, y⟫ ≥ 0` and, with a Lyapunov certificate for `A`, `Re Y(i ω) ≥ 0` for all `ω`.
* **An active op-amp macromodel.** A one-pole op-amp with gain `K = 2` (time unit `1 / ω_a`)
  whose output follows `K v` and drives a unit resistor back to the port: `v̇ₒ = 2 v - vₒ`,
  `i = v - vₒ`, so `Y(s) = (s - 1) / (s + 1)`, a negative conductance below `ω = 1`. The witness
  `ω = 0`, `v = 1` has `Re Y(0) = -1 < 0`, so no positive-real certificate is accepted, and the
  constant input `u = 1` from rest makes `∫₀ᵀ u y < 0` for long `T`. The witness `ω = 1/2`,
  `Re Y(i / 2) = -3/5`, is accepted too, and its sinusoid `cos (t / 2)` from rest violates
  passivity. A witness at `ω = 2`, where `Re Y(2 i) = 3/5`, is rejected.
* **A two-port where only a combined excitation fails.** `Y(s) = (s + 1)⁻¹ [[1, 2], [2, 1]]`.
  Each port driven alone, with the other port shorted, is the one-port `1 / (s + 1)`, which is
  certified passive; the single-port witnesses at `ω = 0` are rejected. Driving both ports in
  antiphase, `v = (1, -1)`, gives `Re (v* Y(0) v) = -2 < 0`, so the two-port is not passive. So
  does the purely imaginary phasor `v = i (1, -1)`, whose sinusoid `Re v` at `ω = 0` is zero.
* **Feedback.** The negative-feedback loop of the first port of the two-port and the RLC
  one-port is passive.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PositiveRealCertificate

open Complex Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib.Matrix (IsHurwitz)
open Cslib.ForMathlib.LTISystem (IsPassive sinusoid feedback wellPosed_of_D_eq_zero)
open scoped ComplexOrder

/-! ### A passive RLC one-port -/

/-- `di/dt = u - 2 i - v`, `dv/dt = 2 i`, `y = i + u / 4`. -/
def rlc : RatLTI 2 1 1 :=
  ⟨[[-2, -1], [2, 0]], [[1], [0]], [[1, 0]], [[1 / 4]]⟩

/-- `P = diag (1, 1/2)`, the stored energy; the negated positive-real matrix is
`diag (4, 0, 1/2)`. -/
def rlcCert : PositiveRealCert :=
  ⟨[[1, 0], [0, 1 / 2]], ⟨[[1], [0, 1]], [1, 1 / 2]⟩,
    ⟨[[1], [0, 1], [0, 0, 1]], [4, 0, 1 / 2]⟩⟩

theorem rlc_check : rlcCert.check rlc = true := by decide +kernel

/-- **The RLC one-port is passive**: `∫₀ᵀ ⟪u, y⟫ ≥ 0` from rest, for every continuous input. -/
example : IsPassive rlc.toSystem := PositiveRealCert.isPassive rlc_check

/-- A Lyapunov certificate for `A`: `P = [[6, 4], [4, 7]]` with `-(Aᵀ P + P A) = 8 I`. -/
def rlcStable : LyapunovCert := ⟨⟨[[1], [2 / 3, 1]], [6, 13 / 3]⟩, ⟨[[1], [0, 1]], [8, 8]⟩⟩

theorem rlc_stable : rlcStable.check 2 rlc.A [[6, 4], [4, 7]] = true := by decide +kernel

/-- **The RLC admittance is positive real** on the whole imaginary axis. -/
example (ω : ℝ) : (rlc.toSystem.transferFunction (ω * I) +
    (rlc.toSystem.transferFunction (ω * I))ᴴ).PosSemidef :=
  PositiveRealCert.posSemidef_transferFunction_add_conjTranspose rlc_check
    (isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check rlc_stable)) ω

/-! ### An active op-amp macromodel -/

/-- `v̇ₒ = 2 v - vₒ`, `i = v - vₒ`: `Y(s) = (s - 1) / (s + 1)`. -/
def opamp : RatLTI 1 1 1 := ⟨[[-1]], [[2]], [[-1]], [[1]]⟩

/-- The port driven by a constant unit voltage. -/
def opampWitness : GainWitness := ⟨0, [1], []⟩

theorem opamp_witness : opampWitness.checkPassivity opamp = true := by decide +kernel

/-- No positive-real certificate is accepted for the op-amp model. -/
example (c : PositiveRealCert) : c.check opamp = false :=
  c.check_eq_false_of_checkPassivity opamp_witness

/-- Above `ω = 1` the model absorbs power: the witness at `ω = 2` is rejected. -/
example : (⟨2, [1], []⟩ : GainWitness).checkPassivity opamp = false := by decide +kernel

/-- Below `ω = 1` it delivers power: at `ω = 1/2`, `Re Y(i / 2) = -3/5 < 0`. -/
def opampWitnessHalf : GainWitness := ⟨1 / 2, [1], []⟩

theorem opamp_witness_half : opampWitnessHalf.checkPassivity opamp = true := by decide +kernel

theorem opamp_stable : (⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩ : LyapunovCert).check 1 opamp.A [[1]] = true :=
  by decide +kernel

theorem opamp_isHurwitz : IsHurwitz opamp.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check opamp_stable)

/-- **The op-amp model is not passive.** -/
example : ¬ IsPassive opamp.toSystem :=
  opampWitness.not_isPassive opamp_witness opamp_isHurwitz

/-- **A violating sinusoid.** From rest, `u(t) = cos (t / 2)` delivers net power over every long
horizon. -/
example {x : ℝ → Fin 1 → ℝ} (hx : opamp.toSystem.IsSolutionOn
    (sinusoid (opampWitnessHalf.vec 1) (opampWitnessHalf.ω : ℝ)) x (Set.Ici 0))
    (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, sinusoid (opampWitnessHalf.vec 1) (1 / 2) t ⬝ᵥ
      (opamp.toSystem.C *ᵥ x t +
        opamp.toSystem.D *ᵥ sinusoid (opampWitnessHalf.vec 1) (1 / 2) t) < 0 := by
  simpa [opampWitnessHalf] using opampWitnessHalf.exists_integral_lt_zero opamp_witness_half
    opamp_isHurwitz (Or.inl (by norm_num [opampWitnessHalf])) hx hx₀

/-- **An explicit violating input.** The input of the witness is the constant `u = 1`, and from
rest it delivers net power: `∫₀ᵀ u y < 0` for long `T`. -/
example {x : ℝ → Fin 1 → ℝ} (hx : opamp.toSystem.IsSolutionOn (fun _ => 1) x (Set.Ici 0))
    (hx₀ : x 0 = 0) :
    ∃ T₀, ∀ T ≥ T₀, ∫ t in 0..T, (fun _ => (1 : ℝ)) ⬝ᵥ
      (opamp.toSystem.C *ᵥ x t + opamp.toSystem.D *ᵥ fun _ => 1) < 0 := by
  have hu : sinusoid (opampWitness.vec 1) (opampWitness.ω : ℝ) = fun _ _ => 1 := by
    ext t j; simp [sinusoid, opampWitness, GainWitness.vec]
  have := opampWitness.exists_integral_lt_zero opamp_witness opamp_isHurwitz (Or.inr fun _ => rfl)
    (x := x) (by rwa [hu]) hx₀
  simpa [hu] using this

/-! ### A two-port where only a combined excitation fails -/

/-- `ẋ = -x + B u`, `y = x` with `B = [[1, 2], [2, 1]]`: `Y(s) = (s + 1)⁻¹ B`. -/
def twoPort : RatLTI 2 2 2 :=
  ⟨[[-1, 0], [0, -1]], [[1, 2], [2, 1]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]⟩

/-- Port 1 alone (port 2 shorted): input column 1 and output row 1 of `twoPort`. -/
def port₁ : RatLTI 2 1 1 := ⟨[[-1, 0], [0, -1]], [[1], [2]], [[1, 0]], [[0]]⟩

/-- Port 2 alone (port 1 shorted): input column 2 and output row 2 of `twoPort`. -/
def port₂ : RatLTI 2 1 1 := ⟨[[-1, 0], [0, -1]], [[2], [1]], [[0, 1]], [[0]]⟩

/-- `P = diag (1, 0)`, so that `P B = Cᵀ`; the negated positive-real matrix is `diag (2, 0, 0)`. -/
def port₁Cert : PositiveRealCert :=
  ⟨[[1, 0], [0, 0]], ⟨[[1], [0, 1]], [1, 0]⟩, ⟨[[1], [0, 1], [0, 0, 1]], [2, 0, 0]⟩⟩

/-- `P = diag (0, 1)`; the negated positive-real matrix is `diag (0, 2, 0)`. -/
def port₂Cert : PositiveRealCert :=
  ⟨[[0, 0], [0, 1]], ⟨[[1], [0, 1]], [0, 1]⟩, ⟨[[1], [0, 1], [0, 0, 1]], [0, 2, 0]⟩⟩

theorem port₁_check : port₁Cert.check port₁ = true := by decide +kernel
theorem port₂_check : port₂Cert.check port₂ = true := by decide +kernel

/-- **Each port alone is passive.** -/
example : IsPassive port₁.toSystem ∧ IsPassive port₂.toSystem :=
  ⟨PositiveRealCert.isPassive port₁_check, PositiveRealCert.isPassive port₂_check⟩

/-- The single-port witnesses at `ω = 0` are rejected. -/
example : (⟨0, [1, 0], []⟩ : GainWitness).checkPassivity twoPort = false ∧
    (⟨0, [0, 1], []⟩ : GainWitness).checkPassivity twoPort = false := by
  decide +kernel

/-- Both ports in antiphase at `ω = 0`. -/
def twoPortWitness : GainWitness := ⟨0, [1, -1], []⟩

theorem twoPort_witness : twoPortWitness.checkPassivity twoPort = true := by decide +kernel

theorem twoPort_stable :
    (⟨⟨[[1], [0, 1]], [1, 1]⟩, ⟨[[1], [0, 1]], [2, 2]⟩⟩ : LyapunovCert).check 2 twoPort.A
      [[1, 0], [0, 1]] = true := by
  decide +kernel

theorem twoPort_isHurwitz : IsHurwitz twoPort.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check twoPort_stable)

/-- **The two-port is not passive**, although each of its ports is. -/
example : ¬ IsPassive twoPort.toSystem :=
  twoPortWitness.not_isPassive twoPort_witness twoPort_isHurwitz

/-- A purely imaginary phasor at `ω = 0`, `v = i (1, -1)`, also has negative power; its own
sinusoid `Re v` is zero, and the refutation drives the ports with `Im v` instead. A phasor whose
real part has positive power, `v = (1, 1) + i (1, -1)`, is rejected. -/
def twoPortWitnessIm : GainWitness := ⟨0, [], [1, -1]⟩

theorem twoPort_witness_im : twoPortWitnessIm.checkPassivity twoPort = true ∧
    (⟨0, [1, 1], [1, -1]⟩ : GainWitness).checkPassivity twoPort = false := by
  decide +kernel

example : ¬ IsPassive twoPort.toSystem :=
  twoPortWitnessIm.not_isPassive twoPort_witness_im.1 twoPort_isHurwitz

/-! ### Feedback -/

theorem port₁_wf : port₁.check = true := by decide +kernel

/-- **The negative-feedback loop of port 1 and the RLC one-port is passive.** -/
example : IsPassive (feedback port₁.toSystem rlc.toSystem (-1)
    (wellPosed_of_D_eq_zero _ _ (port₁.toSystem_D port₁_wf))) :=
  PositiveRealCert.isPassive_feedback port₁_check rlc_check _

end CslibFrontierTests.PositiveRealCertificate
