/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the Schur stability certificates)

import CslibFrontier.Algorithms.LinearAlgebra.SchurCertificate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import CslibFrontier.Languages.Electrical.ChargePumpImpulse
import CslibFrontierTests.PLLBanerjee
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.Module

/-! # Tests for kernel-checked Schur stability certificates

A `module` client: every acceptance is closed by `decide +kernel`, and the real statements come
from the public soundness theorems.

* **A rotation scaled by `9/10`**, `Φ = (9/10) R` with `R` the rotation of cosine `3/5` and sine
  `4/5`. `P = 1` certifies Schur stability, and with rates both ways the spectral radius is
  exactly `9/10`: a rate certificate gives `ρ (Φ) ≤ 9/10` and an instability certificate with
  `P = -1` an eigenvalue of modulus at least `9/10`.
* **A Jordan block with eigenvalue `1`**, `!![1, 1; 0, 1]`. It has no Schur certificate at all:
  an instability certificate of rate `1` with the indefinite `P = !![0, -1; -1, 0]` shows that it
  is not Schur stable.
* **The sampled charge-pump PLL of #9896**: the impulse model of Banerjee's second-order loop of
  #9894, derived from the netlist text of #10413 (`CslibFrontierTests.PLLBanerjee.pll2Text`).
  * *The model.* The loop broken at the charge pump `GCP` (`gcpLoop`, accepted by
    `Cslib.Electrical.Text.loopText`, `gcp_loop`) has the checked realization `gcpLTI`: the free
    dynamics `A₀` of the filter and the VCO with the pump off, the pump's input column `1 / C1`
    into `v_C1`, and the averaged pump current `KPD θe` as output, in the state `(θe, v_C2, v_C1)`
    (`gcpLTI_rows`, `A0_components`). Closing it continuously gives the averaged loop of #9894
    (`closed_eq`). The sampled map is the impulse model
    `Cslib.Electrical.ChargePump.impulseMap`, whose documentation states the modelling
    assumptions, at the loop gain `κ K₀`: `Φ (κ) = exp (T A₀) (1 + κ B)`, with
    `B = -T B_cp C_cp = (KPD T / C1) e₃ e₁ᵀ` (`sampledMap`, `sampledMap_eq_exp`).
  * *The exponential.* `exp (T A₀)` is computed exactly (`exp_smul_F`): `A₀` has the simple
    eigenvalue `-1 / τ`, `τ = R2 C1 C2 / (C1 + C2)`, and a Jordan block for `0`, so
    `exp (T A₀) = E₀ + q E₁` with rational `E₀`, `E₁` and the irrational `q = exp (-T / τ)`
    (`q ≈ 0.0351`). Thus `Φ (κ)` is multi-affine in `(q, κ)` (`sampledMap_eq_toMatrix`), and boxes
    in `(q, κ)` that contain the true `q` (`q_mem_Icc`, `q_mem_Icc'`, `q_mem_Icc_tight`) are
    certified by their corners.
  * *Certificates.* Schur stability at the nominal gain, with spectral radius at most `3/5`
    (`sampled_nominal`; numerically, untrusted, `ρ ≈ 0.528`); for every gain in `[0.6, 1.4] K₀`,
    with spectral radius at most `19/20`, and geometric decay with one constant even when the
    gain changes from period to period (`sampled_box`, `sampled_box_decay`; numerically
    `ρ ≤ 0.753`); instability at `2 K₀` and at `1.6 K₀`, an eigenvalue of modulus at least `1`
    (`sampled_two`, `sampled_eight_fifths`; numerically `ρ ≈ 1.81` and `1.12`), by segment
    instability certificates in `q`.
  * *Two sampled gains near the limit.* Certified Schur stability at `1.5333 K₀`, with
    spectral radius at most `0.99996` (`sampled_crit_stable`), and certified instability at
    `1.5334 K₀`, from `det (1 + Φ) < 0` (`sampled_crit_unstable`). Two samples alone do not
    locate the first loss of stability as the gain grows; the bound on every stable gain comes
    from Gardner's Eq. (18) below.
  * *Gardner's third-order loop.* F. M. Gardner, "Charge-Pump Phase-Lock Loops", *IEEE Trans.
    Commun.* COM-28(11), 1980, treats this topology (his `C₃` is `C1` and his `C` is `C2`,
    §IV, Fig. 5, p. 1853). The characteristic polynomial of `Φ (κ)` is his Eq. (19), p. 1854
    (`sampled_charpoly`), and his stability limit Eq. (18), p. 1854, is exactly the Jury
    condition at `z = -1` (`gardner18_iff`), so it is necessary for Schur stability
    (`sampled_gardner18`). Evaluated for this design it lies strictly between the loop gains
    at the two sampled points (`gardnerLimit_mem`; `K < 1.53334 K₀` in floating point,
    untrusted). So every Schur-stable gain is below `1.5334 K₀` (`sampled_lt_of_isSchurStable`),
    and with `sampled_crit_stable` the supremum of the stable gains of the impulse model is in
    `[1.5333, 1.5334) K₀`, a relative width of `6.5 · 10⁻⁵`. Gardner's Eq. (18) is not claimed
    sufficient in general; here it is within that width of the supremum. The second-order
    limit, Eq. (14), is `Cslib.Electrical.ChargePump.isSchurStable_gardnerMap_iff`.

  These are statements about the impulse model, the small-error linearization of #9896, not
  about the exact loop with a state-dependent pulse width (#9897, #9898).

Kernel replay times are recorded in the PR description.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SchurCertificate

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra NormedSpace
open Cslib.ForMathlib.Matrix (IsSchurStable)
open Cslib.Electrical Cslib.Electrical.Text Cslib.Electrical.ChargePump
open scoped Real

/-! ### A rotation scaled by `9/10` -/

/-- `(9/10)` times the rotation of cosine `3/5` and sine `4/5`. -/
def rot : List (List ℚ) := [[(27/50 : ℚ), (-18/25 : ℚ)], [(18/25 : ℚ), (27/50 : ℚ)]]

/-- `P = 1`, with `P - Φᵀ P Φ = (19/100) 1`. -/
theorem rot_check : SchurCert.check ⟨⟨[[1], [0, 1]], [1, 1]⟩,
    ⟨[[1], [0, 1]], [(19/100 : ℚ), (19/100 : ℚ)]⟩⟩ 2 rot [[1, 0], [0, 1]] = true := by
  decide +kernel

example : IsSchurStable ((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)) :=
  SchurCert.isSchurStable_of_check rot_check

/-- The rate `9/10` with `P = 1`: the residual vanishes. -/
theorem rot_rate : PolytopeSchurCert.check ⟨(9/10 : ℚ), ⟨[[1], [0, 1]], [1, 1]⟩,
    [⟨[[1], [0, 1]], [0, 0]⟩]⟩ 2 [rot] [[1, 0], [0, 1]] = true := by
  decide +kernel

/-- The instability rate `9/10` with `P = -1` and `x₀ = (1, 0)`. -/
theorem rot_instability : SchurInstabilityCert.check ⟨(9/10 : ℚ), [1, 0],
    ⟨[[1], [0, 1]], [0, 0]⟩⟩ 2 rot [[-1, 0], [0, -1]] = true := by
  decide +kernel

/-- **The spectral radius of the scaled rotation is exactly `9/10`.** -/
example : spectralRadius ℂ (((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (9 / 10) ∧
    ∃ ν ∈ spectrum ℂ (((ofLists 2 2 rot).map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ)),
      9 / 10 ≤ ‖ν‖ := by
  refine ⟨?_, ?_⟩
  · simpa using PolytopeSchurCert.spectralRadius_le_of_check rot_rate
      (subset_convexHull ℝ _ ⟨rot, List.mem_singleton_self _, rfl⟩)
  · simpa using SchurInstabilityCert.exists_mem_spectrum_le_norm_of_check rot_instability

/-! ### A Jordan block -/

/-- The Jordan block of size `2` with eigenvalue `1`. -/
def jordan : List (List ℚ) := [[1, 1], [0, 1]]

/-- Rate `1`, `P = !![0, -1; -1, 0]`, `x₀ = (1, 1)`: `P - Jᵀ P J = !![0, 0; 0, 2]`. -/
theorem jordan_instability : SchurInstabilityCert.check ⟨1, [1, 1], ⟨[[1], [0, 1]], [0, 2]⟩⟩ 2
    jordan [[0, -1], [-1, 0]] = true := by
  decide +kernel

/-- **No Schur certificate exists for the Jordan block**, whatever `P` and witnesses. -/
theorem jordan_not_exists_check :
    ¬∃ (P : List (List ℚ)) (c : SchurCert), c.check 2 jordan P = true := fun ⟨_, _, h⟩ =>
  SchurInstabilityCert.not_isSchurStable_of_check jordan_instability le_rfl
    (SchurCert.isSchurStable_of_check h)

/-! ### The sampled charge-pump PLL -/

/-- The phase-detector gain `KPD = 1 mA` per cycle. -/
def KPD : ℚ := 1 / 1000
/-- The VCO gain `KVCO = 60 MHz/V`. -/
def KVCO : ℚ := 60000000
/-- The divider ratio `N = 39200`. -/
def N : ℚ := 39200
/-- `C1 = 0.145 nF`. -/
def C1 : ℚ := 145 / 10 ^ 12
/-- `C2 = 0.906 nF`. -/
def C2 : ℚ := 906 / 10 ^ 12
/-- `R2 = 47.776 kΩ`. -/
def R2 : ℚ := 47776
/-- The reference period `T = 1 / fPD = 20 µs`. -/
def T : ℚ := 1 / 50000
/-- The time constant `τ = R2 C1 C2 / (C1 + C2)` of the filter's fast mode. -/
def τ : ℚ := R2 * C1 * C2 / (C1 + C2)

/-! #### The loop broken at the charge pump, from the netlist of #10413 -/

/-- **The loop certificate of the charge pump `GCP`** of
`CslibFrontierTests.PLLBanerjee.pll2Text`: the decoupling and realization data of its loop netlist
(`Cslib.Electrical.Netlist.loopNetlist`), in which `GCP` becomes a current source driven by a test
input, and `IREF` is set to `0`. The state is `(θe, v_C2, v_C1)`, as in `PLLBanerjee.pll2Cert`. -/
def gcpLoop : LoopCert where
  dec := {
    k := 3
    r := 9
    T := [[(5, 1)], [(10, 1)], [(8, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(11, 1)]]
    Tᵢ := [[(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(0, 1)], [(9, 1)], [(10, 1)], [(2,
    1)], [(3, 1)], [(1, 1)], [(11, 1)]]
    U := [[(0, 1)], [(2, 1)], [(1, 1)], [(11, 1)], [(8, 1)], [(4, 1)], [(9, 1)], [(10, 1)], [(5,
    1)], [(3, 1)], [(6, 1)], [(7, 1)]]
    Uᵢ := [[(0, 1)], [(2, 1)], [(1, 1)], [(9, 1)], [(5, 1)], [(8, 1)], [(10, 1)], [(11, 1)], [(4,
    1)], [(6, 1)], [(7, 1)], [(3, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 39200)], [(1, (453/500000000000 : ℚ))], [(2, (29/200000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/47776 : ℚ)), (2, 1)], [(0, (-1/47776 : ℚ)), (3, 1)], [(4,
    1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)]]
    UF := [[(0, (-47776))], [(1, (-1)), (5, 1), (6, (-1))], [(2, (-1)), (7, 1)], [(3, (-1))],
    [(4, (-1))], [(5, (-1))], [(6, (-1))], [(7, (-1))], [(8, (-1))]]
    K := [[(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [(2, 60000000)], [(1, (-1/47776 : ℚ)), (2,
    (1/47776 : ℚ))], [(1, (1/47776 : ℚ)), (2, (-1/47776 : ℚ))], [], [], [(2, (-60000000))], [],
    [(2, (-60000000))]]
    A := [[0, 0, (-75000/49 : ℚ)], [0, (-15625000000/676329 : ℚ), (15625000000/676329 : ℚ)],
    [0, (6250000000/43297 : ℚ), (-6250000000/43297 : ℚ)]] }
  real := { W := [[], [(0, (-1))], [(1, (-1))], [], [], [(0, (-1))], [], [(1, (-1))], []]
            B := [[(0, (1/39200 : ℚ))], [], [(1, (200000000000/29 : ℚ))]] }

/-- **The loop broken at the charge pump is accepted** for the netlist text of #10413: through
`Cslib.Electrical.LoopCert.isTrajectoryOn_iff`, its realization describes exactly the Kirchhoff
trajectories of the circuit with the pump current replaced by an input. -/
theorem gcp_loop : loopText PLLBanerjee.pll2Text "GCP" gcpLoop = true := by decide +kernel

/-- `GCP` is branch `3` of the parsed netlist, and the loop certificate is accepted for it. -/
theorem gcp_check : PLLBanerjee.pll2Parsed.branchNames.idxOf? "GCP".toList = some 3 ∧
    gcpLoop.check PLLBanerjee.pll2Parsed.netlist 3 = true := by
  decide +kernel

/-- The loop broken at `GCP` (branch `3`) as a rational model: the free dynamics `A₀` of the
filter and the VCO with the pump off, the pump's input column, and the averaged pump current
`KPD θe` as the output, with the sign convention of the return ratio (`u = -y` when closed). -/
abbrev gcpLTI : RatLTI 3 1 1 := gcpLoop.loopLTI PLLBanerjee.pll2Parsed.netlist 3

/-- The rows of the free dynamics `A₀`. -/
def A0rows : List (List ℚ) := [[0, 0, (-75000/49 : ℚ)],
  [0, (-15625000000/676329 : ℚ), (15625000000/676329 : ℚ)],
  [0, (6250000000/43297 : ℚ), (-6250000000/43297 : ℚ)]]

/-- The computed realization of the loop broken at the pump: `A₀`, the pump input `1 / C1` into
`v_C1`, the output `-KPD θe` and no feedthrough. -/
theorem gcpLTI_rows : gcpLTI.A = A0rows ∧ gcpLTI.B = [[0], [0], [(200000000000/29 : ℚ)]] ∧
    gcpLTI.C = [[(-1/1000 : ℚ), 0, 0]] ∧ gcpLTI.D = [[0]] := by
  decide +kernel

/-- **The averaged loop is the loop broken at the pump, closed.** The state matrix of the checked
realization of `pll2Text` (`PLLBanerjee.pllLTI`) is `A₀ - B C`. -/
theorem closed_eq : PLLBanerjee.pll2Cert.dec.A =
    rowsMap₂ (· - ·) 3 3 A0rows (rowsMul 3 1 3 gcpLTI.B gcpLTI.C) := by
  decide +kernel

/-- `A₀` from the component values: `C1 v̇_C1 = (v_C2 - v_C1) / R2`, `C2 v̇_C2 = (v_C1 - v_C2) / R2`
and `θ̇e = -(KVCO / N) v_C1` (the divided VCO phase advances at `KVCO v_C1 / N` cycles per second
against the reference). -/
theorem A0_components : ofLists 3 3 A0rows =
    !![0, 0, -(KVCO / N); 0, -(1 / (R2 * C2)), 1 / (R2 * C2);
      0, 1 / (R2 * C1), -(1 / (R2 * C1))] := by
  decide +kernel

/-- The free dynamics, as a rational matrix. -/
def F : Matrix (Fin 3) (Fin 3) ℚ := ofLists 3 3 A0rows

/-- **The charge-pump impulse** at loop gain `K₀`: the charge `KPD T θₑ` raises `v_C1` by
`KPD T θₑ / C1`; it is `-T B C` of the loop broken at the pump (`B_eq`). -/
def B : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 0; KPD * T / C1, 0, 0]

theorem B_eq : -(T • (ofLists 3 1 gcpLTI.B * ofLists 1 3 gcpLTI.C)) = B := by
  decide +kernel

/-- **The sampled map of the impulse model** at loop gain `κ K₀`: the charge pump of the netlist
text delivers `κ` times its averaged charge of a period as an impulse at each reference edge, and
is off in between (`Cslib.Electrical.ChargePump.impulseMap`, whose documentation states the
assumptions), applied to the loop broken at `GCP`. -/
noncomputable def sampledMap (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  impulseMap gcpLTI.toSystem.A gcpLTI.toSystem.B (κ • gcpLTI.toSystem.C) (T : ℝ)

/-- `Φ (κ) = exp (T F) (1 + κ B)`. -/
theorem sampledMap_eq_exp (κ : ℝ) :
    sampledMap κ = exp ((T : ℝ) • F.map ((↑) : ℚ → ℝ)) * (1 + κ • B.map ((↑) : ℚ → ℝ)) := by
  have hBC : (T : ℝ) • ((ofLists 3 1 gcpLTI.B).map ((↑) : ℚ → ℝ) *
      (ofLists 1 3 gcpLTI.C).map ((↑) : ℚ → ℝ)) = -B.map ((↑) : ℚ → ℝ) := by
    rw [← Matrix.map_mul_ratCast, ← B_eq]
    ext i j
    simp
  have hA : gcpLTI.toSystem.A = F.map ((↑) : ℚ → ℝ) := by
    rw [RatLTI.toSystem, F, gcpLTI_rows.1]
  rw [sampledMap, impulseMap, hA]
  congr 1
  simp only [RatLTI.toSystem, Matrix.mul_smul, smul_comm (T : ℝ) κ, hBC, smul_neg, sub_neg_eq_add]

/-- The decay factor `q = exp (-T / τ)` of the fast filter mode over one period. -/
noncomputable def q : ℝ := Real.exp (-((T / τ : ℚ) : ℝ))

/-- The eigenvector basis of `F`: the second column is the eigenvector of `-1 / τ`, and
`(0, 1, 1)` and `e₁` span the Jordan block of `0`. -/
def S : Matrix (Fin 3) (Fin 3) ℚ := !![0, KVCO / N * τ, 1; 1, -(C1 / C2), 0; 1, 1, 0]

/-- The inverse of `S`. -/
def Sinv : Matrix (Fin 3) (Fin 3) ℚ := 
  !![0, (906/1051 : ℚ), (145/1051 : ℚ); 0, (-906/1051 : ℚ), (906/1051 : ℚ); 1,
    (26654802219/3382840562500 : ℚ), (-26654802219/3382840562500 : ℚ)]

/-- `F` in the basis `S`: `diagonal (0, -1 / τ, 0)` plus the nilpotent `-(KVCO / N) e₃ e₁ᵀ`. -/
def J : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, -(1 / τ), 0; -(KVCO / N), 0, 0]

theorem S_mul_Sinv : S * Sinv = 1 := by
  decide +kernel

theorem F_eq : F = S * J * Sinv := by
  decide +kernel

/-- The nilpotent part of `T J`. -/
def Nil : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 0; -(T * (KVCO / N)), 0, 0]

/-- The rows of `E₀ = S diag (1, 0, 1) (1 + T Nil) S⁻¹`, the constant part of `exp (T F)`. -/
def E0rows : List (List ℚ) :=
  [[1, (-62614510281/3382840562500 : ℚ), (-40941833469/3382840562500 : ℚ)], [0, (906/1051 : ℚ),
    (145/1051 : ℚ)], [0, (906/1051 : ℚ), (145/1051 : ℚ)]]

/-- The rows of `E₁ = S diag (0, 1, 0) (1 + T Nil) S⁻¹`, the part of `exp (T F)` that decays
with `q`. -/
def E1rows : List (List ℚ) :=
  [[0, (-26654802219/3382840562500 : ℚ), (26654802219/3382840562500 : ℚ)], [0, (145/1051 : ℚ),
    (-145/1051 : ℚ)], [0, (-906/1051 : ℚ), (906/1051 : ℚ)]]

/-- The rows of `E₀ B`. -/
def E0Brows : List (List ℚ) :=
  [[(-11294298888/6765681125 : ℚ), 0, 0], [(20000/1051 : ℚ), 0, 0], [(20000/1051 : ℚ), 0, 0]]

/-- The rows of `E₁ B`. -/
def E1Brows : List (List ℚ) :=
  [[(7353048888/6765681125 : ℚ), 0, 0], [(-20000/1051 : ℚ), 0, 0], [(3624000/30479 : ℚ), 0, 0]]

theorem E0_eq : S * diagonal ![1, 0, 1] * (1 + Nil) * Sinv = ofLists 3 3 E0rows := by
  decide +kernel

theorem E1_eq : S * diagonal ![0, 1, 0] * (1 + Nil) * Sinv = ofLists 3 3 E1rows := by
  decide +kernel

theorem E0B_eq : ofLists 3 3 E0rows * B = ofLists 3 3 E0Brows := by
  decide +kernel

theorem E1B_eq : ofLists 3 3 E1rows * B = ofLists 3 3 E1Brows := by
  decide +kernel

theorem Nil_eq : (T : ℚ) • J = diagonal ![0, -(T / τ), 0] + Nil := by
  decide +kernel

/-- `Φ (q, κ) = E₀ + q E₁ + κ E₀ B + q κ E₁ B`, multi-affine in `(q, κ)`. -/
def sampledF : MultiaffineRows 2 where
  terms := [⟨[], E0rows⟩, ⟨[0], E1rows⟩, ⟨[1], E0Brows⟩, ⟨[0, 1], E1Brows⟩]

/-- The real cast of rational `3 × 3` matrices, as a ring homomorphism. -/
private noncomputable abbrev castR : Matrix (Fin 3) (Fin 3) ℚ →+* Matrix (Fin 3) (Fin 3) ℝ :=
  (Rat.castHom ℝ).mapMatrix

private theorem Sr_mul_Sinvr : castR S * castR Sinv = 1 := by
  rw [← map_mul, S_mul_Sinv, map_one]

private theorem Sr_inv : (castR S)⁻¹ = castR Sinv := inv_eq_right_inv Sr_mul_Sinvr

private theorem diag_mul_Nil : diagonal ![0, -(T / τ), 0] * Nil = 0 := by
  decide +kernel

private theorem Nil_mul_diag : Nil * diagonal ![0, -(T / τ), 0] = 0 := by
  decide +kernel

private theorem Nil_mul_Nil : Nil * Nil = 0 := by
  decide +kernel

/-- `exp` of the nilpotent part: `Nil ^ 2 = 0`, so the series stops after two terms. -/
private theorem exp_Nil : exp (castR Nil) = 1 + castR Nil :=
  Matrix.exp_eq_one_add_of_mul_self_eq_zero (by rw [← map_mul, Nil_mul_Nil, map_zero])

/-- **The matrix exponential over one period**: `exp (T F) = E₀ + q E₁`, with
`q = exp (-T / τ)`. -/
theorem exp_smul_F : exp ((T : ℝ) • F.map ((↑) : ℚ → ℝ)) =
    (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) + q • (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) := by
  have hunit : IsUnit (castR S) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse Sr_mul_Sinvr)
  have hT : (T : ℝ) • F.map ((↑) : ℚ → ℝ) =
      castR S * (castR (diagonal ![0, -(T / τ), 0]) + castR Nil) * (castR S)⁻¹ := by
    rw [Sr_inv, ← map_add, ← Nil_eq, ← map_mul, ← map_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← F_eq]
    ext i j
    simp
  have hc : Commute (castR (diagonal ![0, -(T / τ), 0])) (castR Nil) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, diag_mul_Nil, Nil_mul_diag]
  have hd : castR (diagonal ![0, -(T / τ), 0]) = diagonal ![0, -((T / τ : ℚ) : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have he : (exp ![0, -((T / τ : ℚ) : ℝ), 0] : Fin 3 → ℝ) = ![1, q, 1] := by
    funext i
    fin_cases i <;> simp [Pi.coe_exp, q, ← Real.exp_eq_exp_ℝ]
  have hsplit : diagonal ![1, q, 1] =
      castR (diagonal ![1, 0, 1]) + q • castR (diagonal ![0, 1, 0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) =
      castR S * castR (diagonal ![1, 0, 1]) * (1 + castR Nil) * castR Sinv := by
    change castR (ofLists 3 3 E0rows) = _
    rw [← E0_eq, map_mul, map_mul, map_mul, map_add, map_one]
  have h1 : (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) =
      castR S * castR (diagonal ![0, 1, 0]) * (1 + castR Nil) * castR Sinv := by
    change castR (ofLists 3 3 E1rows) = _
    rw [← E1_eq, map_mul, map_mul, map_mul, map_add, map_one]
  rw [hT, Matrix.exp_conj _ _ hunit, Matrix.exp_add_of_commute _ _ hc, hd, exp_diagonal, he,
    exp_Nil, Sr_inv, hsplit, h0, h1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  module

/-- **The sampled map is multi-affine** in `(q, κ)`: `Φ (κ) = sampledF (q, κ)`. -/
theorem sampledMap_eq_toMatrix (κ : ℝ) : sampledMap κ = sampledF.toMatrix 3 ![q, κ] := by
  have hB0 : (ofLists 3 3 E0rows).map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) =
      (ofLists 3 3 E0Brows).map ((↑) : ℚ → ℝ) := by
    rw [← Matrix.map_mul_ratCast, E0B_eq]
  have hB1 : (ofLists 3 3 E1rows).map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) =
      (ofLists 3 3 E1Brows).map ((↑) : ℚ → ℝ) := by
    rw [← Matrix.map_mul_ratCast, E1B_eq]
  rw [sampledMap_eq_exp, exp_smul_F]
  simp only [MultiaffineRows.toMatrix, sampledF, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, add_zero, mul_one]
  rw [← hB0, ← hB1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- `exp (T / τ) ≥ 10`, so `0 ≤ q ≤ 1/10`. -/
theorem q_mem_Icc : q ∈ Icc (0 : ℝ) (1 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (x := ((T / τ : ℚ) : ℝ)) (by norm_num [T, τ, R2, C1, C2]) 4
  norm_num [Finset.sum_range_succ, T, τ, R2, C1, C2, Nat.factorial] at h
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [q, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  push_cast [T, τ, R2, C1, C2] at h ⊢
  linarith

/-- `25 ≤ exp (T / τ) ≤ exp 4 < 55`, so `1/55 ≤ q ≤ 1/25`. -/
theorem q_mem_Icc' : q ∈ Icc (1 / 55 : ℝ) (1 / 25) := by
  have h := Real.sum_le_exp_of_nonneg (x := ((T / τ : ℚ) : ℝ)) (by norm_num [T, τ, R2, C1, C2]) 7
  norm_num [Finset.sum_range_succ, T, τ, R2, C1, C2, Nat.factorial] at h
  have h4 : Real.exp ((T / τ : ℚ) : ℝ) < 55 := by
    calc Real.exp ((T / τ : ℚ) : ℝ) ≤ Real.exp 4 :=
          Real.exp_le_exp.2 (by norm_num [T, τ, R2, C1, C2])
      _ = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < 2.7182818286 ^ 4 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < 55 := by norm_num
  have hpos := Real.exp_pos ((T / τ : ℚ) : ℝ)
  rw [q, Real.exp_neg]
  push_cast [T, τ, R2, C1, C2] at h h4 hpos ⊢
  constructor
  · rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hpos]; linarith
  · rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith

private theorem vec_mem_Icc {lo hi : List ℚ} {x y : ℝ}
    (hx : x ∈ Icc ((lo.getD 0 0 : ℚ) : ℝ) (hi.getD 0 0))
    (hy : y ∈ Icc ((lo.getD 1 0 : ℚ) : ℝ) (hi.getD 1 0)) :
    ![x, y] ∈ Icc (fun j : Fin 2 => ((lo.getD j 0 : ℚ) : ℝ)) (fun j => (hi.getD j 0 : ℝ)) := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> fin_cases j
  exacts [hx.1, hy.1, hx.2, hy.2]

/-- For a fixed gain `κ`, the sampled map at `q ∈ [qlo, qhi]` lies on the segment between the
corners `qlo` and `qhi`. -/
private theorem toMatrix_mem_segment {qlo qhi κ : ℚ} (h : qlo < qhi) {x : ℝ}
    (hx : x ∈ Icc (qlo : ℝ) qhi) :
    sampledF.toMatrix 3 ![x, (κ : ℝ)] ∈
      segment ℝ ((ofLists 3 3 (sampledF.evalRows 3 ![qlo, κ])).map ((↑) : ℚ → ℝ))
        ((ofLists 3 3 (sampledF.evalRows 3 ![qhi, κ])).map ((↑) : ℚ → ℝ)) := by
  have hv : ∀ a : ℚ, (fun j => ((![a, κ] j : ℚ) : ℝ)) = ![(a : ℝ), (κ : ℝ)] := fun a => by
    funext j
    fin_cases j <;> rfl
  rw [MultiaffineRows.map_ofLists_evalRows, MultiaffineRows.map_ofLists_evalRows, hv, hv]
  have hd : (0 : ℝ) < qhi - qlo := sub_pos.2 (by exact_mod_cast h)
  have hst : (qhi - x) / (qhi - qlo) + (x - qlo) / (qhi - qlo) = (1 : ℝ) := by
    field_simp
    ring
  refine ⟨_, _, div_nonneg (by linarith [hx.2]) hd.le, div_nonneg (by linarith [hx.1]) hd.le,
    hst, ?_⟩
  have hu := sampledF.toMatrix_update (by decide +kernel) 3 ![x, (κ : ℝ)] 0 qlo qhi _ _ hst
  have e1 : ∀ y : ℝ, Function.update ![x, (κ : ℝ)] 0 y = ![y, (κ : ℝ)] := fun y => by
    funext j
    fin_cases j <;> simp
  rw [e1, e1, e1] at hu
  rw [← hu]
  congr 2
  field_simp
  ring

/-! #### Stability at the nominal gain and on the gain box -/

/-- The common `P` at the nominal gain. -/
def nominalP : List (List ℚ) :=
  [[(770669/100 : ℚ), (597943/2000 : ℚ), (4985267/500000 : ℚ)], [(597943/2000 : ℚ),
    (435059/25000 : ℚ), (-1151603/1000000 : ℚ)], [(4985267/500000 : ℚ), (-1151603/1000000 : ℚ),
    (1507743/1000000 : ℚ)]]

/-- Rate `3/5` at the corners of `q ∈ [0, 1/10]`, `κ = 1`. -/
def nominalCert : PolytopeSchurCert :=
  ⟨(3/5 : ℚ), ⟨[[1], [(597943/15413380 : ℚ), 1], [(4985267/3853345000 : ℚ),
    (-3951984276617/14910211992050 : ℚ), 1]], [(770669/100 : ℚ), (894612719523/154133800000 : ℚ),
    (202608904824916409941/186377649900625000000 : ℚ)]⟩, [⟨[[1],
    [(20450500529391815020577731/898781723927314921598844000 : ℚ), 1],
    [(-332468403437311619660797/141912903777997092884028000 : ℚ),
    (-231000601628176689187165414019419/2992718621219052708553328221743345 : ℚ), 1]],
    [(1348172585890972382398266/1144361027129531640625 : ℚ),
    (199514574747936847236888548116223/374492384969714550666185000000000 : ℚ),
    (186895207817858150867100322085292532265783/1558707615218256619038191782157992187500000 : ℚ)]⟩,
    ⟨[[1], [(2833120262801319582621602388389/107109105256200732421277891136000 : ℚ), 1],
    [(-40932978194401827065744852389/107109105256200732421277891136000 : ℚ),
    (-125778107531350564218437947923453520547/440891289890799032187353651736678939235 : ℚ), 1]],
    [(26777276314050183105319472784/24060190595398402744140625 : ℚ),
    (88178257978159806437470730347335787847/267772763140501831053194727840000000000 : ℚ),
    (96348394965928658970796444735312277653955958687/
      688892640454373487792740080838560842554687500000 : ℚ)]⟩, ⟨[[1],
    [(20450500529391815020577731/898781723927314921598844000 : ℚ), 1],
    [(-332468403437311619660797/141912903777997092884028000 : ℚ),
    (-231000601628176689187165414019419/2992718621219052708553328221743345 : ℚ), 1]],
    [(1348172585890972382398266/1144361027129531640625 : ℚ),
    (199514574747936847236888548116223/374492384969714550666185000000000 : ℚ),
    (186895207817858150867100322085292532265783/1558707615218256619038191782157992187500000 : ℚ)]⟩,
    ⟨[[1], [(2833120262801319582621602388389/107109105256200732421277891136000 : ℚ), 1],
    [(-40932978194401827065744852389/107109105256200732421277891136000 : ℚ),
    (-125778107531350564218437947923453520547/440891289890799032187353651736678939235 : ℚ), 1]],
    [(26777276314050183105319472784/24060190595398402744140625 : ℚ),
    (88178257978159806437470730347335787847/267772763140501831053194727840000000000 : ℚ),
    (96348394965928658970796444735312277653955958687/
      688892640454373487792740080838560842554687500000 : ℚ)]⟩]⟩

theorem nominal_checkBox : nominalCert.checkBox 3 sampledF [0, 1] [(1/10 : ℚ), 1] nominalP =
    true := by
  decide +kernel

/-- The common `P` on the gain box. -/
def boxP : List (List ℚ) :=
  [[(1716387/1000 : ℚ), (100987/3125 : ℚ), (2250879/100000 : ℚ)], [(100987/3125 : ℚ),
    (1837657/1000000 : ℚ), (5861187/100000000 : ℚ)], [(2250879/100000 : ℚ), (5861187/100000000 : ℚ),
    (9754309/10000000 : ℚ)]]

/-- Rate `19/20` at the corners of `q ∈ [0, 1/10]`, `κ ∈ [3/5, 7/5]`. -/
def boxCert : PolytopeSchurCert :=
  ⟨(19/20 : ℚ), ⟨[[1], [(807896/42909675 : ℚ), 1], [(750293/57212900 : ℚ),
    (-62678980451991/210981707035340 : ℚ), 1]], [(1716387/1000 : ℚ),
    (10549085351767/8581935000000 : ℚ), (12063109177087668965237/21098170703534000000000 : ℚ)]⟩,
    [⟨[[1], [(5463124110060432532298501468/535123745138975777694929046075 : ℚ), 1],
    [(42575709989030704712369033503/2140494980555903110779716184300 : ℚ),
    (-175952300218898395583935567538792168159/445751753267567020099558425834509213900 : ℚ), 1]],
    [(21404949805559031107797161843/18309776434072506250000000 : ℚ),
    (4457517532675670200995584258345092139/8561979922223612443118864737200000000 : ℚ),
    (3790499106226450925860013495651091625967749281333/
      17830070130702680803982337033380368556000000000000 : ℚ)]⟩, ⟨[[1],
    [(34740542966745705365585945214094/2870017733419268742155102619849225 : ℚ), 1],
    [(292368390239767152261913100196749/11480070933677074968620410479396900 : ℚ),
    (-446446235957883954661814648372669713883399/884978849477801004594273632610357454892900 : ℚ),
    1]], [(344402128010312249058612314381907/384963049526374443906250000000 : ℚ),
    (8849788494778010045942736326103574548929/15306761244902766624827213972529200000000 : ℚ),
    (2037871091793333285917916784081160534508296625447213/
      35399153979112040183770945304414298195716000000000000 : ℚ)]⟩, ⟨[[1],
    [(628847567967856626789737156/20046196329432243215781799725 : ℚ), 1],
    [(2500343758699034048294377001/80184785317728972863127198900 : ℚ),
    (-60165958632864816717923802229026648799/76513432355812309129177907081601007820 : ℚ), 1]],
    [(114549693311041389804467427/373668906817806250000000 : ℚ),
    (3825671617790615456458895354080050391/11225869944482056200837807846000000000 : ℚ),
    (757263069346391671917855016122386735328580841013/
      3060537294232492365167116283264040312800000000000 : ℚ)]⟩, ⟨[[1],
    [(4455834658172219961532702289094/382969170765216739231783474856525 : ℚ), 1],
    [(67428684741654046208577942209249/1531876683060866956927133899426100 : ℚ),
    (-226655338346074333494099194183933153943317/960133100281434576889237534729655457814060 : ℚ),
    1]], [(2188395261515524224181619856323/7856388765844376406250000000 : ℚ),
    (144019965042215186533385630209448318672109/214462735628521373969798745919654000000000 : ℚ),
    (7982412992399536187171900068228608272056462753395079/
      38405324011257383075569501389186218312562400000000000 : ℚ)]⟩]⟩

theorem box_checkBox : boxCert.checkBox 3 sampledF [0, (3/5 : ℚ)] [(1/10 : ℚ), (7/5 : ℚ)] boxP =
    true := by
  decide +kernel

/-- **Schur stability at the nominal gain.** The sampled map of the impulse model at `K₀` is
Schur stable, with spectral radius at most `3/5`. -/
theorem sampled_nominal : IsSchurStable (sampledMap 1) ∧
    spectralRadius ℂ ((sampledMap 1).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal (3 / 5) := by
  have hθ : ![q, 1] ∈ Icc (fun j : Fin 2 => (([0, 1] : List ℚ).getD j 0 : ℝ))
      (fun j => (([(1/10 : ℚ), 1] : List ℚ).getD j 0 : ℝ)) :=
    vec_mem_Icc (by simpa using q_mem_Icc) (by norm_num)
  rw [sampledMap_eq_toMatrix]
  refine ⟨PolytopeSchurCert.isSchurStable_of_checkBox nominal_checkBox (by
    norm_num [nominalCert]) hθ, ?_⟩
  simpa [nominalCert] using PolytopeSchurCert.spectralRadius_le_of_checkBox nominal_checkBox hθ

private theorem box_mem {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) :
    ![q, κ] ∈ Icc (fun j : Fin 2 => (([0, (3/5 : ℚ)] : List ℚ).getD j 0 : ℝ))
      (fun j => (([(1/10 : ℚ), (7/5 : ℚ)] : List ℚ).getD j 0 : ℝ)) :=
  vec_mem_Icc (by simpa using q_mem_Icc) (by simpa using hκ)

/-- **Schur stability on the gain box.** For every loop gain `κ K₀` with `κ ∈ [0.6, 1.4]`, the
sampled map of the impulse model is Schur stable, with spectral radius at most `19/20`. -/
theorem sampled_box {κ : ℝ} (hκ : κ ∈ Icc (3 / 5 : ℝ) (7 / 5)) :
    IsSchurStable (sampledMap κ) ∧
      spectralRadius ℂ ((sampledMap κ).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal (19 / 20) := by
  rw [sampledMap_eq_toMatrix]
  refine ⟨PolytopeSchurCert.isSchurStable_of_checkBox box_checkBox (by norm_num [boxCert])
    (box_mem hκ), ?_⟩
  simpa [boxCert] using PolytopeSchurCert.spectralRadius_le_of_checkBox box_checkBox (box_mem hκ)

/-- **Decay with a gain that changes every period.** There is a constant `C` such that, if the
loop gain is `κ j K₀` with `κ j ∈ [0.6, 1.4]` in period `j`, every solution of
`x (j + 1) = Φ (κ j) x j` satisfies `‖x j‖ ≤ C (19/20) ^ j ‖x 0‖` in the Euclidean norm. -/
theorem sampled_box_decay : ∃ C : ℝ, ∀ (κ : ℕ → ℝ) (x : ℕ → Fin 3 → ℝ),
    (∀ j, κ j ∈ Icc (3 / 5 : ℝ) (7 / 5)) → (∀ j, x (j + 1) = sampledMap (κ j) *ᵥ x j) →
    ∀ j, ‖WithLp.toLp 2 (x j)‖ ≤ C * (19 / 20) ^ j * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨C, hC⟩ := PolytopeSchurCert.exists_norm_le_pow_of_checkBox box_checkBox
  refine ⟨C, fun κ x hκ hx j => ?_⟩
  have h := hC (fun j => ![q, κ j]) x (fun j => box_mem (hκ j))
    (fun j => by rw [hx, sampledMap_eq_toMatrix]) j
  simpa [boxCert] using h

/-! #### Instability at `2 K₀` and `1.6 K₀` -/

/-- The indefinite `P` at `2 K₀`. -/
def twoP : List (List ℚ) :=
  [[(-1559691/1000 : ℚ), (159813/10000 : ℚ), (-1439909/500000 : ℚ)], [(159813/10000 : ℚ),
    (2684801/1000000 : ℚ), (-16569/80000000 : ℚ)], [(-1439909/500000 : ℚ), (-16569/80000000 : ℚ),
    (583517/1250000 : ℚ)]]

/-- Rate `1`, on the segment `q ∈ [0, 1/10]` at `κ = 2`. -/
def twoCert : SchurInstabilityCert :=
  ⟨1, [-1, (1023/100000 : ℚ), (-923/500000 : ℚ)], ⟨[[1],
    [(51511289327713296585149403/15494336934900590565612544000 : ℚ), 1],
    [(114380083139990882038483347/15494336934900590565612544000 : ℚ),
    (1532572154669524096014667833186855/67418236946693640999031824250170703 : ℚ), 1]],
    [(3873584233725147641403136/817400733663951171875 : ℚ),
    (67418236946693640999031824250170703/54230179272152066979643904000000000 : ℚ),
    (14163153794643960694635741864164853060216671/
      33709118473346820499515912125085351500000000 : ℚ)]⟩⟩

/-- The witness at the far end of the segment at `2 K₀`. -/
def twoQ₁ : LDLCert :=
  ⟨[[1], [(1235373655646924853178758177069/287580111910557648908807428912000 : ℚ), 1],
    [(3256930653611268566692279496681/287580111910557648908807428912000 : ℚ),
    (5461049898606821805135226215575056495/299907340720355799042966666340578951007 : ℚ), 1]],
    [(35947513988819706113600928614/17185850425284573388671875 : ℚ),
    (2699166066483202191386699997065210559063/2013060783373903542361652002384000000000 : ℚ),
    (54466416940490013764020582203685860329931732799/
      149953670360177899521483333170289475503500000000 : ℚ)]⟩

/-- The witness for `(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0` at `2 K₀`. -/
def twoD : LDLCert :=
  ⟨[[1], [(-29/8000 : ℚ), 1], [(29/8000 : ℚ), 0, 1]],
    [(2973287485796749517048395156/17185850425284573388671875 : ℚ), 0, 0]⟩

theorem two_checkSegment : twoCert.checkSegment twoQ₁ twoD 3 (sampledF.evalRows 3 ![0, 2])
    (sampledF.evalRows 3 ![(1/10 : ℚ), 2]) twoP = true := by
  decide +kernel

/-- **Instability at `2 K₀`.** The sampled map of the impulse model at twice the nominal loop
gain has an eigenvalue of modulus at least `1`, so it is not Schur stable. -/
theorem sampled_two : (∃ ν ∈ spectrum ℂ ((sampledMap 2).map (algebraMap ℝ ℂ)), 1 ≤ ‖ν‖) ∧
    ¬IsSchurStable (sampledMap 2) := by
  have hm : sampledMap 2 ∈ segment ℝ ((ofLists 3 3 (sampledF.evalRows 3 ![0, 2])).map
      ((↑) : ℚ → ℝ)) ((ofLists 3 3 (sampledF.evalRows 3 ![(1/10 : ℚ), 2])).map ((↑) : ℚ → ℝ)) := by
    rw [sampledMap_eq_toMatrix]
    have h := toMatrix_mem_segment (qlo := 0) (qhi := 1 / 10) (κ := 2) (by norm_num)
      (x := q) (by simpa using q_mem_Icc)
    push_cast at h
    exact h
  exact ⟨by simpa [twoCert] using
      SchurInstabilityCert.exists_mem_spectrum_le_norm_of_checkSegment two_checkSegment hm,
    SchurInstabilityCert.not_isSchurStable_of_checkSegment two_checkSegment
      (by norm_num [twoCert]) hm⟩

/-- The indefinite `P` at `1.6 K₀`. -/
def eightFifthsP : List (List ℚ) :=
  [[(-254469/200 : ℚ), (4030877/50000 : ℚ), (458073/200000 : ℚ)], [(4030877/50000 : ℚ),
    (2922671/500000 : ℚ), (4679997/5000000 : ℚ)], [(458073/200000 : ℚ), (4679997/5000000 : ℚ),
    (6134217/10000000 : ℚ)]]

/-- Rate `1`, on the segment `q ∈ [1/55, 1/25]` at `κ = 8/5`. -/
def eightFifthsCert : SchurInstabilityCert :=
  ⟨1, [-1, (3141/50000 : ℚ), (873/500000 : ℚ)], ⟨[[1],
    [(38555700131124730727657752053791/1502305268371100736010080567219400 : ℚ), 1],
    [(388196390749238287179816489056219/24036884293937611776161289075510400 : ℚ),
    (8270378423281881476443680667543233145/36016415564240633711665335843572698199 : ℚ), 1]],
    [(180276632204532088321209668066328/72782076551080168301025390625 : ℚ),
    (108049246692721901134996007530718094597/93894079273193796000630035451212500000 : ℚ),
    (1138754195251217285555020893009340199591555991/
      5762626490278501393866453734971631711840000000 : ℚ)]⟩⟩

/-- The witness at the far end of the segment at `1.6 K₀`. -/
def eightFifthsQ₁ : LDLCert :=
  ⟨[[1], [(59068548908399382769190836372233/1856705225096516459924198012507200 : ℚ), 1],
    [(73689967610078489750295826652409/3713410450193032919848396025014400 : ℚ),
    (15856253071407090394747962477276716415/148951804942540975783226229470887372798 : ℚ), 1]],
    [(27850578376447746898862970187608/15037619122124001715087890625 : ℚ),
    (223427707413811463674839344206331059197/232088153137064557490524751563400000000 : ℚ),
    (27457088085741054848579614300405827345001569/
      186189756178176219729032786838609215997500000 : ℚ)]⟩

/-- The witness for `(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0` at `1.6 K₀`. -/
def eightFifthsD : LDLCert :=
  ⟨[[1], [(-29/6400 : ℚ), 1], [(29/6400 : ℚ), 0, 1]],
    [(5117425799529803470258324211712/1819551913777004207525634765625 : ℚ), 0, 0]⟩

theorem eightFifths_checkSegment : eightFifthsCert.checkSegment eightFifthsQ₁ eightFifthsD 3
    (sampledF.evalRows 3 ![(1/55 : ℚ), (8/5 : ℚ)])
    (sampledF.evalRows 3 ![(1/25 : ℚ), (8/5 : ℚ)]) eightFifthsP = true := by
  decide +kernel

/-- **Instability at `1.6 K₀`.** The sampled map of the impulse model at `1.6` times the nominal
loop gain has an eigenvalue of modulus at least `1`, so it is not Schur stable: no Schur
certificate exists there, in agreement with Gardner's limit `K < 1.533 K₀`. -/
theorem sampled_eight_fifths :
    (∃ ν ∈ spectrum ℂ ((sampledMap (8 / 5)).map (algebraMap ℝ ℂ)), 1 ≤ ‖ν‖) ∧
      ¬IsSchurStable (sampledMap (8 / 5)) := by
  have hm : sampledMap (8 / 5) ∈ segment ℝ
      ((ofLists 3 3 (sampledF.evalRows 3 ![(1/55 : ℚ), (8/5 : ℚ)])).map ((↑) : ℚ → ℝ))
      ((ofLists 3 3 (sampledF.evalRows 3 ![(1/25 : ℚ), (8/5 : ℚ)])).map ((↑) : ℚ → ℝ)) := by
    rw [sampledMap_eq_toMatrix]
    have h := toMatrix_mem_segment (qlo := 1 / 55) (qhi := 1 / 25) (κ := 8 / 5) (by norm_num)
      (x := q) (by simpa using q_mem_Icc')
    push_cast at h
    exact h
  exact ⟨by simpa [eightFifthsCert] using
      SchurInstabilityCert.exists_mem_spectrum_le_norm_of_checkSegment eightFifths_checkSegment hm,
    SchurInstabilityCert.not_isSchurStable_of_checkSegment eightFifths_checkSegment
      (by norm_num [eightFifthsCert]) hm⟩

/-! #### Certified stable and unstable gains near the limit -/

/-- Tight rational bounds on `q`, of relative width `3 · 10⁻⁸`: 20 Taylor terms of `exp (T / τ)`
bound it below, and `Real.exp_bound'` on `exp (T / (4 τ))` bounds it above. -/
theorem q_mem_Icc_tight : q ∈ Icc ((35116320 / 10 ^ 9 : ℚ) : ℝ) ((35116321 / 10 ^ 9 : ℚ) : ℝ) := by
  have hr : ((T / τ : ℚ) : ℝ) = 65687500 / 19613541 := by
    norm_num [T, τ, R2, C1, C2]
  have hL : ((35116321 / 10 ^ 9 : ℝ))⁻¹ ≤ Real.exp ((T / τ : ℚ) : ℝ) :=
    le_trans (by rw [hr]; norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := ((T / τ : ℚ) : ℝ)) (by rw [hr]; norm_num) 20)
  have hU : Real.exp (((T / τ : ℚ) : ℝ) / 4) ≤ 1155028641 / 500000000 :=
    (Real.exp_bound' (x := ((T / τ : ℚ) : ℝ) / 4) (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (n := 14) (by norm_num)).trans (by rw [hr]; norm_num [Finset.sum_range_succ, Nat.factorial])
  have hpos := Real.exp_pos ((T / τ : ℚ) : ℝ)
  have h4 : Real.exp ((T / τ : ℚ) : ℝ) = Real.exp (((T / τ : ℚ) : ℝ) / 4) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hup : Real.exp ((T / τ : ℚ) : ℝ) ≤ ((35116320 / 10 ^ 9 : ℝ))⁻¹ := by
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hU 4).trans (by norm_num)
  have e1 : ((35116320 / 10 ^ 9 : ℚ) : ℝ) = 35116320 / 10 ^ 9 := by norm_num
  have e2 : ((35116321 / 10 ^ 9 : ℚ) : ℝ) = 35116321 / 10 ^ 9 := by norm_num
  rw [q, Real.exp_neg, e1, e2]
  exact ⟨(le_inv_comm₀ (by norm_num) hpos).2 hup, (inv_le_comm₀ hpos (by norm_num)).2 hL⟩

/-- The common `P` at `κ = 1.5333`. -/
def critP : List (List ℚ) :=
  [[(2262521469/500 : ℚ), (13251789/500 : ℚ), (1070436387/25000 : ℚ)], [(13251789/500 : ℚ),
    (1574679921/10000000 : ℚ), (2505036757/10000000 : ℚ)], [(1070436387/25000 : ℚ),
    (2505036757/10000000 : ℚ), (2030843797/5000000 : ℚ)]]

/-- Rate `49998/50000` at `κ = 1.5333`, for `q` in `[35116320, 35116321] · 10⁻⁹`. -/
def critCert : PolytopeSchurCert :=
  ⟨(24999/25000 : ℚ), ⟨[[1], [(4417263/754173823 : ℚ), 1], [(356812129/37708691150 : ℚ),
    (-2126470677300389/16849631351767983 : ℚ), 1]], [(2262521469/500 : ℚ),
    (16849631351767983/7541738230000000 : ℚ),
    (165164389391373341035511/168496313517679830000000 : ℚ)]⟩, [⟨[[1],
    [(40616509833135894700194669103011367213809945465/
      2169394862158732455502648263658552689963197154278 : ℚ), 1],
    [(62996458589579194420943127949801105559627554535/
      2169394862158732455502648263658552689963197154278 : ℚ),
    (-280268278334691360475891500575690841305688384309298212326029753/
      568470875447399481841789890709073221137402635444212009722127891 : ℚ), 1]],
    [(3254092293238098683253972395487829034944795731417/
      2349627987831875267982482910156250000000000000 : ℚ),
    (5116237879026595336576109016381658990236623718997908087499151019/
      6779358944246038923445775823932977156134991107118750000000000000 : ℚ),
    (34909015072887597101448615396568607427381618314654976312466290383896404542651/
      142117718861849870460447472677268305284350658861053002430531972750000000000000 : ℚ)]⟩, ⟨[[1],
    [(1039783299959076414119365454529909615162341830497985/
      55537676431165481893582781340725595848149313282405462 : ℚ), 1],
    [(1612717625678994396736768017168058355112658169502015/
      55537676431165481893582781340725595848149313282405462 : ℚ),
    (-64573217281945445096776520097014543426930502070717624008200807830633/
      130979971476209763382963470235860018431420865561690222381987104089251 : ℚ), 1]],
    [(83306514646748222840374172011088393772223969923608193/
      60150476488496006860351562500000000000000000000000 : ℚ),
    (130979971476209763382963470235860018431420865561690222381987104089251/
      173555238847392130917446191689767487025466604007517068750000000000000 : ℚ),
    (8044187131839426781440606702296289128404336381013940694219411333771703086515633611/
      32744992869052440845740867558965004607855216390422555595496776022312750000000000000 : ℚ)]⟩,
    ⟨[[1],
    [(40616509833135894700194669103011367213809945465/
      2169394862158732455502648263658552689963197154278 : ℚ), 1],
    [(62996458589579194420943127949801105559627554535/
      2169394862158732455502648263658552689963197154278 : ℚ),
    (-280268278334691360475891500575690841305688384309298212326029753/
      568470875447399481841789890709073221137402635444212009722127891 : ℚ), 1]],
    [(3254092293238098683253972395487829034944795731417/
      2349627987831875267982482910156250000000000000 : ℚ),
    (5116237879026595336576109016381658990236623718997908087499151019/
      6779358944246038923445775823932977156134991107118750000000000000 : ℚ),
    (34909015072887597101448615396568607427381618314654976312466290383896404542651/
      142117718861849870460447472677268305284350658861053002430531972750000000000000 : ℚ)]⟩, ⟨[[1],
    [(1039783299959076414119365454529909615162341830497985/
      55537676431165481893582781340725595848149313282405462 : ℚ), 1],
    [(1612717625678994396736768017168058355112658169502015/
      55537676431165481893582781340725595848149313282405462 : ℚ),
    (-64573217281945445096776520097014543426930502070717624008200807830633/
      130979971476209763382963470235860018431420865561690222381987104089251 : ℚ), 1]],
    [(83306514646748222840374172011088393772223969923608193/
      60150476488496006860351562500000000000000000000000 : ℚ),
    (130979971476209763382963470235860018431420865561690222381987104089251/
      173555238847392130917446191689767487025466604007517068750000000000000 : ℚ),
    (8044187131839426781440606702296289128404336381013940694219411333771703086515633611/
      32744992869052440845740867558965004607855216390422555595496776022312750000000000000 : ℚ)]⟩]⟩

theorem crit_checkBox : critCert.checkBox 3 sampledF [(35116320/10^9 : ℚ), (15333/10000 : ℚ)]
    [(35116321/10^9 : ℚ), (15333/10000 : ℚ)] critP = true := by
  decide +kernel

/-- **Schur stability at `1.5333 K₀`**, with spectral radius at most `0.99996`. -/
theorem sampled_crit_stable : IsSchurStable (sampledMap (15333 / 10000)) ∧
    spectralRadius ℂ ((sampledMap (15333 / 10000)).map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (24999 / 25000) := by
  have hθ : ![q, 15333 / 10000] ∈ Icc
      (fun j : Fin 2 => (([(35116320/10^9 : ℚ), (15333/10000 : ℚ)] : List ℚ).getD j 0 : ℝ))
      (fun j => (([(35116321/10^9 : ℚ), (15333/10000 : ℚ)] : List ℚ).getD j 0 : ℝ)) :=
    vec_mem_Icc (by simpa using q_mem_Icc_tight) (by norm_num)
  rw [sampledMap_eq_toMatrix]
  refine ⟨PolytopeSchurCert.isSchurStable_of_checkBox crit_checkBox (by
    norm_num [critCert]) hθ, ?_⟩
  simpa [critCert] using PolytopeSchurCert.spectralRadius_le_of_checkBox crit_checkBox hθ

/-- The sampled map, entry by entry, as a polynomial in `(q, κ)`. -/
theorem toMatrix_eq (x κ : ℝ) : sampledF.toMatrix 3 ![x, κ] =
    !![1 + (-11294298888 / 6765681125 : ℝ) * κ + (7353048888 / 6765681125 : ℝ) * x * κ,
      (-62614510281 / 3382840562500 : ℝ) + (-26654802219 / 3382840562500 : ℝ) * x,
      (-40941833469 / 3382840562500 : ℝ) + (26654802219 / 3382840562500 : ℝ) * x;
      (20000 / 1051 : ℝ) * κ + (-20000 / 1051 : ℝ) * x * κ, (906 / 1051 : ℝ) + (145 / 1051 : ℝ) * x,
      (145 / 1051 : ℝ) + (-145 / 1051 : ℝ) * x;
      (20000 / 1051 : ℝ) * κ + (3624000 / 30479 : ℝ) * x * κ,
      (906 / 1051 : ℝ) + (-906 / 1051 : ℝ) * x, (145 / 1051 : ℝ) + (906 / 1051 : ℝ) * x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MultiaffineRows.toMatrix, sampledF, E0rows, E1rows, E0Brows, E1Brows, ofLists_apply,
      ofList_apply] <;> ring

/-- `det (1 + Φ (κ))` as a polynomial in `(q, κ)`. -/
theorem det_one_add_sampledMap (κ : ℝ) : (1 + sampledMap κ).det =
    4 + 4 * q - κ * ((18647347776 : ℝ) - 10764847776 * q) / 6765681125 := by
  rw [sampledMap_eq_toMatrix, toMatrix_eq, det_fin_three]
  simp
  ring

/-- **Instability at `1.5334 K₀`**: `det (1 + Φ) < 0`, against the Jury condition
`Cslib.ForMathlib.Matrix.IsSchurStable.det_one_add_pos`. -/
theorem sampled_crit_unstable : ¬IsSchurStable (sampledMap (15334 / 10000)) := fun h => by
  have h1 := h.det_one_add_pos
  have hq := q_mem_Icc_tight
  rw [det_one_add_sampledMap] at h1
  push_cast at hq
  nlinarith [hq.1, hq.2]

/-! #### Gardner's formulas, Eqs. (18) and (19), for this design -/

/-- The input (reference) frequency `ωᵢ = 2 π / T` in rad/s. -/
noncomputable def ωᵢ : ℝ := 2 * π / (T : ℝ)

/-- Gardner's `τ₂ = R₂ C` (his `C` is Banerjee's `C2`). -/
noncomputable def τ₂ : ℝ := (R2 : ℝ) * C2

/-- Gardner's `b = 1 + C / C₃` (his `C₃` is Banerjee's `C1`), here `1051 / 145 ≈ 7.25`. -/
noncomputable def bG : ℝ := 1 + (C2 : ℝ) / C1

/-- Gardner's loop gain `K = K₀ Iₚ R₂ / (2 π)` (Eq. 9, p. 1851) at the loop gain `κ K₀`, with the
VCO gain `K₀ = 2 π KVCO / N` in rad/s/V of the divided output and the pump current
`Iₚ = κ KPD`, since `KPD` is in amperes per cycle of phase error. -/
noncomputable def gardnerK (κ : ℝ) : ℝ := 2 * π * KVCO / N * (κ * KPD) * R2 / (2 * π)

/-- Gardner's `a = exp (-2 π b / (ωᵢ τ₂))` (p. 1854). -/
noncomputable def aG : ℝ := Real.exp (-(2 * π * bG / (ωᵢ * τ₂)))

/-- **Gardner's characteristic polynomial, Eq. (19), p. 1854**, with
`G = 2 π K τ₂ (b - 1) / (b ωᵢ τ₂)`. -/
noncomputable def gardnerD (κ z : ℝ) : ℝ :=
  z ^ 3 + z ^ 2 * (-aG - 2 + 2 * π * gardnerK κ * τ₂ * (bG - 1) / (bG * (ωᵢ * τ₂)) *
      (2 * π / (ωᵢ * τ₂) + (1 - aG) * (bG - 1) / bG)) +
    z * (2 * aG + 1 - 2 * π * gardnerK κ * τ₂ * (bG - 1) / (bG * (ωᵢ * τ₂)) *
      (2 * π * aG / (ωᵢ * τ₂) + (1 - aG) * (bG - 1) / bG)) - aG

/-- **Gardner's stability limit, Eq. (18), p. 1854**: the right side of
`K τ₂ < 4 (1 + a) / ((2 π (b - 1) / (b ωᵢ τ₂)) (2 π (1 + a) / (ωᵢ τ₂) + 2 (1 - a) (b - 1) / b))`. -/
noncomputable def gardnerLimit : ℝ :=
  4 * (1 + aG) / (2 * π * (bG - 1) / (bG * (ωᵢ * τ₂)) *
    (2 * π * (1 + aG) / (ωᵢ * τ₂) + 2 * (1 - aG) * (bG - 1) / bG))

/-- Gardner's `a` is the decay factor `q` of the fast filter mode. -/
theorem aG_eq_q : aG = q := by
  rw [aG, q, ωᵢ, τ₂, bG]
  congr 2
  have hπ := Real.pi_pos
  push_cast [T, τ, R2, C1, C2]
  field_simp

/-- **The characteristic polynomial of the impulse model is Gardner's Eq. (19).** For every gain
factor `κ` and every `z`, `det (z - Φ (κ)) = D (z)`. -/
theorem sampled_charpoly (κ z : ℝ) : (z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - sampledMap κ).det =
    gardnerD κ z := by
  rw [sampledMap_eq_toMatrix, toMatrix_eq, det_fin_three, gardnerD, aG_eq_q, gardnerK, ωᵢ, τ₂, bG]
  have hπ := Real.pi_pos
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
    of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, cons_val, ne_eq,
    Fin.reduceEq, not_false_eq_true, one_apply_ne, mul_zero, zero_sub, neg_add_rev, zero_ne_one,
    one_ne_zero, add_sub_cancel_left]
  push_cast [KVCO, N, KPD, R2, C1, C2, T]
  field_simp
  ring

/-- `-D (-1) = 4 (1 + a) - G (2 π (1 + a) / (ωᵢ τ₂) + 2 (1 - a) (b - 1) / b)`, with `G` the loop
gain `K τ₂` times `2 π (b - 1) / (b ωᵢ τ₂)`. -/
private theorem neg_gardnerD_neg_one (κ : ℝ) : -gardnerD κ (-1) = 4 * (1 + aG) -
    gardnerK κ * τ₂ * (2 * π * (bG - 1) / (bG * (ωᵢ * τ₂))) *
      (2 * π * (1 + aG) / (ωᵢ * τ₂) + 2 * (1 - aG) * (bG - 1) / bG) := by
  rw [gardnerD]
  ring

/-- The positive factor `(2 π (b - 1) / (b ωᵢ τ₂)) (2 π (1 + a) / (ωᵢ τ₂) + 2 (1 - a) (b - 1) / b)`
of Gardner's limit. -/
private noncomputable def cW : ℝ := 2 * π * (bG - 1) / (bG * (ωᵢ * τ₂)) *
  (2 * π * (1 + aG) / (ωᵢ * τ₂) + 2 * (1 - aG) * (bG - 1) / bG)

private theorem cW_pos : 0 < cW := by
  have hq := q_mem_Icc
  have hπ := Real.pi_pos
  have hτ₂ : 0 < τ₂ := by rw [τ₂]; norm_num [R2, C2]
  have hω : 0 < ωᵢ := by rw [ωᵢ]; norm_num [T]; positivity
  have hb : 0 < bG - 1 := by rw [bG]; norm_num [C1, C2]
  have hb' : 0 < bG := by linarith
  have h1 : 0 < 1 - aG := by rw [aG_eq_q]; linarith [hq.2]
  have h2 : 0 < 1 + aG := by rw [aG_eq_q]; linarith [hq.1]
  rw [cW]
  positivity

/-- `det (1 + Φ (κ)) = c (K_lim - K τ₂)` for Gardner's limit `K_lim` and a positive `c`. -/
private theorem det_eq_limit (κ : ℝ) :
    (1 + sampledMap κ).det = cW * (gardnerLimit - gardnerK κ * τ₂) := by
  have hdet : (1 + sampledMap κ).det = -gardnerD κ (-1) := by
    rw [← sampled_charpoly, show ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - sampledMap κ) =
      -(1 + sampledMap κ) by module, det_neg]
    simp
    ring
  rw [hdet, neg_gardnerD_neg_one, gardnerLimit]
  set c := 2 * π * (bG - 1) / (bG * (ωᵢ * τ₂))
  set W := 2 * π * (1 + aG) / (ωᵢ * τ₂) + 2 * (1 - aG) * (bG - 1) / bG
  have hcW : c * W = cW := rfl
  have hc : c * W ≠ 0 := hcW ▸ cW_pos.ne'
  rw [← hcW, mul_sub, mul_div_cancel₀ _ hc]
  ring

/-- **Gardner's Eq. (18) is the Jury condition at `z = -1`.** `K τ₂` is below Gardner's limit
exactly when `det (1 + Φ (κ)) > 0`. -/
theorem gardner18_iff (κ : ℝ) : gardnerK κ * τ₂ < gardnerLimit ↔ 0 < (1 + sampledMap κ).det := by
  rw [det_eq_limit, mul_pos_iff_of_pos_left cW_pos, sub_pos]

/-- **Gardner's Eq. (18) is necessary for the impulse model.** If the sampled map at the gain
`κ K₀` is Schur stable, then `K τ₂` is below Gardner's limit. This is a theorem about the impulse
model, not about the exact loop (#9896). -/
theorem sampled_gardner18 {κ : ℝ} (h : IsSchurStable (sampledMap κ)) :
    gardnerK κ * τ₂ < gardnerLimit :=
  (gardner18_iff κ).2 h.det_one_add_pos

/-- **Gardner's limit lies between the two sampled gains.** Eq. (18), evaluated for Banerjee's
design, is strictly between the loop gains `K τ₂` at `1.5333 K₀`, where the sampled map is
certified Schur stable (`sampled_crit_stable`), and at `1.5334 K₀`, where it is unstable
(`sampled_crit_unstable`). The two samples alone do not bound the stable gains; with
`sampled_gardner18` this theorem does (`sampled_lt_of_isSchurStable`). -/
theorem gardnerLimit_mem : gardnerK (15333 / 10000) * τ₂ < gardnerLimit ∧
    gardnerLimit < gardnerK (15334 / 10000) * τ₂ := by
  have hq := q_mem_Icc_tight
  push_cast at hq
  have h1 := det_eq_limit (15333 / 10000)
  have h2 := det_eq_limit (15334 / 10000)
  rw [det_one_add_sampledMap] at h1 h2
  have hc := cW_pos
  constructor
  · by_contra! h
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 h), hq.1, hq.2]
  · by_contra! h
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 h), hq.1, hq.2]

/-- **Every stable gain is below `1.5334 K₀`.** If the sampled map at the gain `κ K₀` is Schur
stable, then `κ < 1.5334`, by Gardner's Eq. (18) (`sampled_gardner18`, `gardnerLimit_mem`). With
`sampled_crit_stable`, the supremum of the Schur-stable gains of the impulse model is in
`[1.5333, 1.5334) K₀`. -/
theorem sampled_lt_of_isSchurStable {κ : ℝ} (h : IsSchurStable (sampledMap κ)) :
    κ < 15334 / 10000 := by
  have h1 := (sampled_gardner18 h).trans gardnerLimit_mem.2
  have hτ₂ : 0 < τ₂ := by rw [τ₂]; norm_num [R2, C2]
  have hK : ∀ x, gardnerK x = x * gardnerK 1 := fun x => by rw [gardnerK, gardnerK]; ring
  have hK1 : 0 < gardnerK 1 := by
    rw [gardnerK]
    have hπ := Real.pi_pos
    push_cast [KVCO, N, KPD, R2]
    positivity
  rw [hK κ, hK (15334 / 10000)] at h1
  nlinarith [mul_pos hK1 hτ₂]

end CslibFrontierTests.SchurCertificate
