/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.OnePort
public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Sensitivity
import Mathlib.Tactic.FieldSimp

/-!
# Reflectometer error correction at one frequency

A reflectometer measures a device's scattering parameters through unknown error boxes; a vector
network analyzer is the usual instance. It solves for the boxes from measurements of known
standards, then inverts them. At one frequency this is exact algebra over a field `K` (the
complex numbers for the semantics, the Gaussian rationals for exact checks). This file re-exports
the one-port error model and OSL calibration
(`CslibFrontier.Languages.Electrical.ReflectometerCalibration.OnePort`) and OSL
definition-sensitivity identities and norm bounds
(`CslibFrontier.Languages.Electrical.ReflectometerCalibration.Sensitivity`), and establishes the
two-port 12-term model and SOLT calibration.

## Two ports: twelve terms, SOLT and the wave-matrix correction

`TwoPortError` holds the twelve terms: per port the three one-port terms, and per driven port
`i` the receiver match `L i`, transmission tracking `T i` and isolation `I i` (LibreVNA's
`L[i][j]`, `T[i][j]`, `I[i][j]`, `calibration.h`, lines 151–160). `TwoPortError.measure` is the
classical forward/reverse model. `TwoPortError.correct` is the correction `S = b a⁻¹` from the
incident and reflected wave matrices `a`, `b` built column by column from the raw data, as in
LibreVNA's `correctMeasurement` (`calibration.cpp`, lines 378–398).

* `TwoPortError.reflected_measure`: on measured data, `b = A a` column by column, where `A` is the
  device; so `TwoPortError.correct_measure` returns the device exactly whenever `a` is
  invertible.
* `TwoPortError.measure_rev_of_isolated`: on a device that does not transmit, the raw
  transmission is the isolation term; this is how the isolation is measured.
* `solt`: the SOLT solve. OSL at each port, then the receiver match and the transmission
  tracking from a defined through (any two-port with `S₁₂ S₂₁ ≠ 0`, like LibreVNA's `Sideal`,
  `calibration.cpp`, lines 854–856), and the measured isolation. `solt_measure`: **exact
  recovery** of all twelve terms under `SOLTRegular`. `correct_solt_measure` is the end-to-end
  statement.
* `soltNoRx_measure_eq_iff`: the solve without receiver match (`SOLTwithoutRxMatch`, lines
  863–872) returns the true terms iff the receiver match is zero: it assumes a perfectly matched
  receiver, and nothing else.

The closed forms are computable, so on Gaussian-rational data the solves and corrections are
checked exactly by the kernel; see `CslibFrontierTests.ReflectometerCalibration`.

## Main definitions

* `Cslib.Electrical.Reflectometer.OnePortError`, `OnePortError.measure`, `OnePortError.correct`,
  `oslDenom`, `oslSolve`.
* `OnePortError.toPGL`, `oslMatrix`, `oslMobius`.
* `inv2`: the closed-form `2 × 2` inverse (`inv2_eq`), used by the corrections.
* `TwoPortError`, `TwoPortError.measure`, `TwoPortError.correct`, `solt`, `soltNoRx`.
* `oslErrNum`, `oslErrDen`.

## Main results

* `oslDenom_mul_prod`, `oslDenom_ne_zero_iff`, `oslSolve_measure`.
* `OnePortError.one_sub_S_mul_correct`: the denominator `1 - S Γ` at a corrected value
  `Γ = e.correct m` is `R / (R + S (m - D))` (`TwoPort.one_sub_mul_deembed`).
* `OnePortError.toPGL_smul_coe`, `OnePortError.toPGL_inv_smul_coe`, `det_oslMatrix`,
  `oslMobius_smul_coe`, `oslDenom_ne_zero_iff_fixingSubgroup`.
* `TwoPortError.correct_measure`, `solt_measure`, `soltNoRx_measure_eq_iff`,
  `correct_solt_measure`.
* `correct_oslSolve_eq_smul`, `correct_oslSolve_sub`, `sub_correct_oslSolve`, `norm_oslErr_le`,
  `norm_sub_correct_oslSolve_le`.

## References

The error models are the classical ones of Hewlett-Packard, *Applying Error Correction to
Network Analyzer Measurements*, Application Note 1287-3, publication 5965-7709E, 1997: the
3-term one-port calibration from three standards (p. 4, "One-Port Calibration") and the 12-term
forward and reverse two-port model and its correction (p. 6, Figure 5). The proofs here do not
follow a source. The sensitivity identity and bound are not taken from a source; they are
proved here.

LibreVNA (jankae, `github.com/jankae/LibreVNA`, commit `e21e2fe218b7cc61dca85f3897a945711118389d`,
`Software/PC_Application/LibreVNA-GUI/Calibration/`), an open-source vector network analyzer, is
cited only for the choices it makes, by file and line. None of its code is used. Agreement of its
floating-point formulas with these closed forms is not claimed.
-/

public section

namespace Cslib.Electrical.Reflectometer

open TwoPort

variable {K : Type*} [Field K]

/-- The `2 × 2` inverse in closed form, `det⁻¹ [[d, -b], [-c, a]]`, so that it computes. -/
@[expose] def inv2 (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0]

/-- `inv2` is the matrix inverse. -/
theorem inv2_eq (A : Matrix (Fin 2) (Fin 2) K) : inv2 A = A⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv']
  rfl

/-! ## The two-port 12-term model -/

/-- A two-port seen from port `i`: `orient 0 A = A`, and `orient 1 A` swaps the port numbering,
so that `orient i A` has the driven port first. -/
@[expose] def orient (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![A i i, A i i.rev; A i.rev i, A i.rev i.rev]

/-- The **two-port (12-term) error terms** at one frequency. With port `i` driven and the other
port `i.rev` receiving:
* `port i` holds the directivity, source match and reflection tracking of port `i`;
* `L i` is the receiver (load) match presented at port `i.rev`;
* `T i` is the transmission tracking from port `i` to port `i.rev`;
* `I i` is the isolation (leakage) from port `i` to port `i.rev`.

These are LibreVNA's `D[i]`, `S[i]`, `R[i]` and `L[i][j]`, `T[i][j]`, `I[i][j]` with `j = i.rev`
(`calibration.h`, lines 151–160). -/
@[ext]
structure TwoPortError (K : Type*) where
  /-- The one-port error terms of each port. -/
  port : Fin 2 → OnePortError K
  /-- The receiver match at the other port, when port `i` is driven. -/
  L : Fin 2 → K
  /-- The transmission tracking from port `i` to the other port. -/
  T : Fin 2 → K
  /-- The isolation from port `i` to the other port. -/
  I : Fin 2 → K

namespace TwoPortError

/-- The input reflection coefficient of the device `A` driven at port `i` while its other port
is terminated by the receiver match `L i`. -/
@[expose] def loadedInput (E : TwoPortError K) (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : K :=
  terminate (orient i A) (E.L i)

/-- The transmitted wave, per unit of tracking, when port `i` is driven:
`A_ji / ((1 - S_i Γ_in) (1 - A_jj L_i))` with `j = i.rev`. -/
@[expose] def transmitted (E : TwoPortError K) (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : K :=
  A i.rev i / ((1 - (E.port i).S * E.loadedInput i A) * (1 - A i.rev i.rev * E.L i))

/-- The **12-term model**: the raw matrix measured on a device with scattering matrix `A`.
Column `i` is the experiment driving port `i`:
`M_ii = D_i + R_i Γ_in / (1 - S_i Γ_in)` with `Γ_in` the input reflection of `A` loaded by
`L_i`, and `M_ji = I_i + T_i A_ji / ((1 - S_i Γ_in) (1 - A_jj L_i))`. -/
@[expose] def measure (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then (E.port i).measure (E.loadedInput i A)
    else E.I i + E.T i * E.transmitted i A

/-- The incident-wave matrix of the correction: column `i` holds the waves incident on the
device in the experiment driving port `i`, `a_ii = 1 + (S_i / R_i) (M_ii - D_i)` and
`a_ji = L_i (M_ji - I_i) / T_i` (LibreVNA, `calibration.cpp`, lines 389–394). -/
@[expose] def incident (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then 1 + (E.port i).S / (E.port i).R * (M i i - (E.port i).D)
    else E.L i * (M r i - E.I i) / E.T i

/-- The reflected-wave matrix of the correction: `b_ii = (M_ii - D_i) / R_i` and
`b_ji = (M_ji - I_i) / T_i`. -/
@[expose] def reflected (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then (M i i - (E.port i).D) / (E.port i).R
    else (M r i - E.I i) / E.T i

/-- The **corrected** scattering matrix of a raw measurement `M`: `b a⁻¹` with the wave
matrices `reflected` and `incident` (LibreVNA, `calibration.cpp`, line 398), with the `2 × 2`
inverse in closed form, `det⁻¹ [[d, -b], [-c, a]]`, so that it computes. -/
@[expose] def correct (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  E.reflected M * inv2 (E.incident M)

/-- The correction is `b a⁻¹`. -/
theorem correct_eq (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    E.correct M = E.reflected M * (E.incident M)⁻¹ := by
  rw [correct, inv2_eq]

/-- The nondegeneracy of the model at a device `A`: nonzero tracking terms, and the two
loops of each experiment (source match against the loaded input, and the device's output against
the receiver match) are not resonant. -/
structure Regular (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) : Prop where
  /-- The reflection tracking terms are nonzero. -/
  R_ne_zero : ∀ i, (E.port i).R ≠ 0
  /-- The transmission tracking terms are nonzero. -/
  T_ne_zero : ∀ i, E.T i ≠ 0
  /-- The source match does not resonate with the loaded input. -/
  source_loop : ∀ i, 1 - (E.port i).S * E.loadedInput i A ≠ 0
  /-- The device's output does not resonate with the receiver match. -/
  load_loop : ∀ i, 1 - A i.rev i.rev * E.L i ≠ 0

private theorem rev_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

/-- One column of `reflected_measure`: the waves of the experiment driving port `i`. -/
private theorem reflected_measure_column {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K}
    {i : Fin 2} (hR : (E.port i).R ≠ 0) (hT : E.T i ≠ 0)
    (hs : 1 - (E.port i).S * E.loadedInput i A ≠ 0) (hl : 1 - A i.rev i.rev * E.L i ≠ 0) :
    E.reflected (E.measure A) i i = A i i * E.incident (E.measure A) i i +
        A i i.rev * E.incident (E.measure A) i.rev i ∧
      E.reflected (E.measure A) i.rev i = A i.rev i * E.incident (E.measure A) i i +
        A i.rev i.rev * E.incident (E.measure A) i.rev i := by
  have hA : A i i = E.loadedInput i A - A i i.rev * A i.rev i * E.L i /
      (1 - A i.rev i.rev * E.L i) := by
    simp [loadedInput, terminate, orient]
  simp only [reflected, incident, measure, transmitted, Matrix.of_apply, ite_true, rev_ne i,
    ite_false, OnePortError.measure_eq]
  generalize E.loadedInput i A = Γ at hs hA ⊢
  rw [hA]
  have hs' : 1 - Γ * (E.port i).S ≠ 0 := by rwa [mul_comm]
  have hl' : 1 - E.L i * A i.rev i.rev ≠ 0 := by rwa [mul_comm]
  constructor <;> field_simp <;> ring

/-- **The wave matrices of a measurement are the device's waves**: on data measured through a
regular model, `reflected = A * incident`, column by column. -/
theorem reflected_measure {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K}
    (h : E.Regular A) : E.reflected (E.measure A) = A * E.incident (E.measure A) := by
  have c0 := reflected_measure_column (h.R_ne_zero 0) (h.T_ne_zero 0) (h.source_loop 0)
    (h.load_loop 0)
  have c1 := reflected_measure_column (h.R_ne_zero 1) (h.T_ne_zero 1) (h.source_loop 1)
    (h.load_loop 1)
  simp only [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl] at c0 c1
  ext r i
  fin_cases r <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, c0.1, c0.2, c1.1, c1.2] <;> ring

/-- **Exact two-port correction**: on data measured through a regular 12-term model, the
correction `b a⁻¹` returns the device's scattering matrix, whenever the incident-wave matrix `a`
is invertible. -/
theorem correct_measure {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K} (h : E.Regular A)
    (ha : (E.incident (E.measure A)).det ≠ 0) : E.correct (E.measure A) = A := by
  rw [correct_eq, reflected_measure h, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ha), Matrix.mul_one]

/-- The raw reflection measured at the driven port. -/
theorem measure_diag (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    E.measure A i i = (E.port i).measure (E.loadedInput i A) := by
  simp [measure]

/-- The raw transmission measured at the receiving port. -/
theorem measure_rev (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    E.measure A i.rev i = E.I i + E.T i * E.transmitted i A := by
  simp [measure, rev_ne]

/-- **Isolation**: on a device that does not transmit from port `i` (`A_ji = 0`), the raw
transmission measurement is the isolation term. -/
theorem measure_rev_of_isolated (E : TwoPortError K) {A : Matrix (Fin 2) (Fin 2) K} {i : Fin 2}
    (h : A i.rev i = 0) : E.measure A i.rev i = E.I i := by
  simp [measure_rev, transmitted, h]

end TwoPortError

/-! ## SOLT: short, open, load and a defined through -/

/-- The input reflection coefficient of the through seen from port `i`, corrected with that
port's OSL terms. -/
@[expose] def thruInput (c m : Fin 2 → Fin 3 → K) (Mt : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    K :=
  (oslSolve (c i) (m i)).correct (Mt i i)

/-- The receiver match solved from the through: the load that the through `St`, seen from port
`i`, transforms into the corrected input reflection `thruInput`. -/
@[expose] def soltL (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    K :=
  deembed (orient i St) (thruInput c m Mt i)

/-- The transmission tracking solved from the through, given the receiver match `L`:
`(Mt_ji - I_i) (1 - S_i Γ_in) (1 - St_jj L_i) / St_ji`. -/
@[expose] def soltT (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso L : Fin 2 → K) (i : Fin 2) : K :=
  (Mt i.rev i - iso i) *
      ((1 - (oslSolve (c i) (m i)).S * thruInput c m Mt i) * (1 - St i.rev i.rev * L i)) /
    St i.rev i

/-- The **SOLT solve**. Inputs: at each port `i`, the defined reflection coefficients `c i` of
three standards and their raw measurements `m i`; the defined scattering matrix `St` of the
through (any two-port with `St₁₂ St₂₁ ≠ 0`) and its raw measurement `Mt`; and the measured
isolation `iso` (zero when no isolation standard is measured). -/
@[expose] def solt (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso : Fin 2 → K) : TwoPortError K :=
  ⟨fun i => oslSolve (c i) (m i), soltL c m St Mt, soltT c m St Mt iso (soltL c m St Mt), iso⟩

/-- The SOLT solve **without receiver match**: `solt`, with the receiver match then replaced by
`0` (as LibreVNA's `SOLTwithoutRxMatch` does, `calibration.cpp`, lines 863–872; the transmission
tracking is still solved with the receiver match). -/
@[expose] def soltNoRx (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso : Fin 2 → K) : TwoPortError K :=
  { solt c m St Mt iso with L := 0 }

section SOLT

variable {E : TwoPortError K} {c : Fin 2 → Fin 3 → K} {St : Matrix (Fin 2) (Fin 2) K}

/-- The hypotheses of exact SOLT recovery: a regular model at the through, the OSL hypotheses at
each port, and a through that transmits both ways. -/
structure SOLTRegular (E : TwoPortError K) (c : Fin 2 → Fin 3 → K)
    (St : Matrix (Fin 2) (Fin 2) K) : Prop where
  /-- The model is regular at the through. -/
  regular : E.Regular St
  /-- The source match does not resonate with any reflect standard. -/
  source_ne : ∀ i k, 1 - (E.port i).S * c i k ≠ 0
  /-- The reflect standards of each port are pairwise distinct. -/
  distinct : ∀ i, c i 0 ≠ c i 1 ∧ c i 1 ≠ c i 2 ∧ c i 2 ≠ c i 0
  /-- The through transmits both ways. -/
  thru : St 0 1 * St 1 0 ≠ 0

private theorem SOLTRegular.port (h : SOLTRegular E c St) (i : Fin 2) :
    oslSolve (c i) (fun k => (E.port i).measure (c i k)) = E.port i :=
  oslSolve_measure (h.regular.R_ne_zero i) (h.source_ne i) (h.distinct i)

private theorem SOLTRegular.thruInput (h : SOLTRegular E c St) (i : Fin 2) :
    thruInput c (fun i k => (E.port i).measure (c i k)) (E.measure St) i = E.loadedInput i St := by
  rw [Reflectometer.thruInput, h.port i, E.measure_diag]
  exact OnePortError.correct_measure (h.regular.R_ne_zero i) (h.regular.source_loop i)

private theorem SOLTRegular.soltL (h : SOLTRegular E c St) (i : Fin 2) :
    soltL c (fun i k => (E.port i).measure (c i k)) St (E.measure St) i = E.L i := by
  rw [Reflectometer.soltL, h.thruInput i, TwoPortError.loadedInput]
  have hl := h.regular.load_loop i
  refine deembed_terminate ?_ (by simpa [orient] using hl)
  obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 h.thru
  fin_cases i <;> simp [orient, h01, h10]

private theorem SOLTRegular.soltT (h : SOLTRegular E c St) (i : Fin 2) :
    soltT c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I E.L i = E.T i := by
  have hji : St i.rev i ≠ 0 := by
    obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 h.thru
    fin_cases i <;> simp [h01, h10]
  have hs := h.regular.source_loop i
  have hl := h.regular.load_loop i
  rw [Reflectometer.soltT, h.thruInput i, h.port i, E.measure_rev, TwoPortError.transmitted]
  field_simp
  ring

/-- **Exact SOLT recovery**: if the reflect standards and the through are measured through a
12-term model `E` satisfying `SOLTRegular`, and the isolation is measured exactly, the SOLT solve
returns `E`. -/
theorem solt_measure (h : SOLTRegular E c St) :
    solt c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I = E := by
  ext1
  · exact funext h.port
  · exact funext h.soltL
  · simp only [solt, funext h.soltL]
    exact funext h.soltT
  · rfl

/-- **What `SOLTwithoutRxMatch` assumes**: on data measured through a 12-term model satisfying
`SOLTRegular`, the solve without receiver match returns the model **iff its receiver match is
zero** in both directions. -/
theorem soltNoRx_measure_eq_iff (h : SOLTRegular E c St) :
    soltNoRx c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I = E ↔ E.L = 0 := by
  rw [soltNoRx, solt_measure h]
  refine ⟨fun hE => (congrArg TwoPortError.L hE).symm, fun hL => ?_⟩
  ext1 <;> simp [hL]

/-- **End-to-end exactness**: calibrating by SOLT on exact standards and then correcting the raw
measurement of a device `A` returns `A`, whenever the model is regular at `A` and the
incident-wave matrix is invertible. -/
theorem correct_solt_measure (h : SOLTRegular E c St) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : E.Regular A) (ha : (E.incident (E.measure A)).det ≠ 0) :
    (solt c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I).correct
      (E.measure A) = A := by
  rw [solt_measure h, TwoPortError.correct_measure hA ha]

end SOLT

end Cslib.Electrical.Reflectometer
