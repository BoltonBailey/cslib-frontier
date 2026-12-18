/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import CslibFrontier.Foundations.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# One-port reflectometer error box, OSL calibration, and Möbius representation

Defines the three-term error box of a one-port reflectometer (a vector network analyzer port is
the usual instance) (`OnePortError`, `OnePortError.measure`, `OnePortError.correct`,
`OnePortError.toPGL`) and the closed-form three-standard open-short-load (OSL) solve
(`oslDenom`, `oslSolve`, `oslMatrix`, `oslMobius`), proving exact recovery
(`oslSolve_measure`), uniqueness (`oslSolve_eq_of_measure`), the Vandermonde factorization
(`oslDenom_mul_prod`), and equivalence with `OnePoint` Möbius identifiability
(`oslDenom_ne_zero_iff_fixingSubgroup`).

## Main definitions

* `Cslib.Electrical.Reflectometer.OnePortError`,
  `Cslib.Electrical.Reflectometer.OnePortError.measure`,
  `Cslib.Electrical.Reflectometer.OnePortError.correct`,
  `Cslib.Electrical.Reflectometer.OnePortError.toPGL`: three-term one-port error box and its
  `PGL(2, K)` action.
* `Cslib.Electrical.Reflectometer.oslDenom`, `Cslib.Electrical.Reflectometer.oslNumD`,
  `Cslib.Electrical.Reflectometer.oslNumS`, `Cslib.Electrical.Reflectometer.oslNumδ`,
  `Cslib.Electrical.Reflectometer.oslSolve`: Cramer's-rule OSL solve.
* `Cslib.Electrical.Reflectometer.oslMatrix`, `Cslib.Electrical.Reflectometer.oslMobius`: Cramer
  matrix and projective OSL solve.

## Main results

* `Cslib.Electrical.Reflectometer.OnePortError.correct_measure`,
  `Cslib.Electrical.Reflectometer.OnePortError.one_sub_S_mul_correct`,
  `Cslib.Electrical.Reflectometer.OnePortError.toPGL_smul_coe`,
  `Cslib.Electrical.Reflectometer.OnePortError.toPGL_inv_smul_coe`: exact one-port correction
  and Möbius equivalences.
* `Cslib.Electrical.Reflectometer.oslDenom_mul_prod`,
  `Cslib.Electrical.Reflectometer.oslDenom_ne_zero_iff`,
  `Cslib.Electrical.Reflectometer.oslSolve_measure`,
  `Cslib.Electrical.Reflectometer.det_oslMatrix`,
  `Cslib.Electrical.Reflectometer.oslMobius_smul_coe`,
  `Cslib.Electrical.Reflectometer.oslDenom_ne_zero_iff_fixingSubgroup`: nonsingularity, exact
  recovery, and projective correctness of OSL calibration.

## References

* Hewlett-Packard, *Applying Error Correction to Network Analyzer Measurements*, Application Note
  1287-3, publication 5965-7709E, 1997 (p. 4, "One-Port Calibration").
-/

public section

namespace Cslib.Electrical.Reflectometer

open TwoPort

open scoped MatrixGroups OnePoint

variable {K : Type*} [Field K]

/-! ## The one-port error box -/

/-- The **one-port (3-term) error terms** at one frequency: the reflection coefficient `Γ` at the
reference plane is measured as `D + R Γ / (1 - S Γ)`. -/
@[ext]
structure OnePortError (K : Type*) where
  /-- The directivity `e₀₀`. -/
  D : K
  /-- The source match `e₁₁`. -/
  S : K
  /-- The reflection tracking `e₁₀ e₀₁`. -/
  R : K

namespace OnePortError

/-- The error box as a two-port between the instrument (port 1) and the reference plane
(port 2), normalized so that `S₂₁ = 1`; only the product `S₁₂ S₂₁ = R` is observable. -/
@[expose] def box (e : OnePortError K) : Matrix (Fin 2) (Fin 2) K := !![e.D, e.R; 1, e.S]

/-- The **measured** reflection coefficient of a load `Γ` at the reference plane:
`D + R Γ / (1 - S Γ)`, the termination of the error box by `Γ`. -/
@[expose] def measure (e : OnePortError K) (Γ : K) : K := terminate e.box Γ

/-- The **corrected** reflection coefficient of a measured value `m`: the de-embedding
`(m - D) / (R + S (m - D))` of the error box. -/
@[expose] def correct (e : OnePortError K) (m : K) : K := deembed e.box m

/-- The 3-term error box of a general error adapter `A`: only `A₁₂ A₂₁` is observable. -/
@[expose] def ofAdapter (A : Matrix (Fin 2) (Fin 2) K) : OnePortError K :=
  ⟨A 0 0, A 1 1, A 0 1 * A 1 0⟩

/-- The measurement in closed form. -/
theorem measure_eq (e : OnePortError K) (Γ : K) :
    e.measure Γ = e.D + e.R * Γ / (1 - e.S * Γ) := by
  simp [measure, terminate, box]

/-- The correction in closed form. -/
theorem correct_eq (e : OnePortError K) (m : K) :
    e.correct m = (m - e.D) / (e.R + e.S * (m - e.D)) := by
  simp [correct, deembed, box]

/-- Terminating any error adapter `A` is measuring with its 3-term error box. -/
theorem terminate_eq_measure (A : Matrix (Fin 2) (Fin 2) K) (Γ : K) :
    terminate A Γ = (ofAdapter A).measure Γ := by
  simp only [measure_eq, ofAdapter, terminate]

/-- **Exact one-port correction**: correcting the measurement of `Γ` returns `Γ`, when the
reflection tracking `R` is nonzero and `1 - S Γ ≠ 0`. It is the identity `g⁻¹ • g • Γ = Γ` of the
Möbius map `g = e.toPGL hR` (`toPGL_smul_coe`, `toPGL_inv_smul_coe`). -/
theorem correct_measure {e : OnePortError K} (hR : e.R ≠ 0) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.correct (e.measure Γ) = Γ :=
  deembed_terminate (by simpa [box] using hR) (by simpa [box] using hΓ)

/-- Measuring a corrected value returns it, when `R ≠ 0` and `R + S (m - D) ≠ 0`. -/
theorem measure_correct {e : OnePortError K} (hR : e.R ≠ 0) {m : K}
    (hm : e.R + e.S * (m - e.D) ≠ 0) : e.measure (e.correct m) = m :=
  terminate_deembed (by simpa [box] using hR) (by simpa [box] using hm)

/-- The denominator `1 - S Γ` at a corrected value `Γ = e.correct m`: it is `R / (R + S (m - D))`
(`TwoPort.one_sub_mul_deembed`). -/
theorem one_sub_S_mul_correct {e : OnePortError K} {m : K} (hm : e.R + e.S * (m - e.D) ≠ 0) :
    1 - e.S * e.correct m = e.R / (e.R + e.S * (m - e.D)) := by
  simpa [correct, box] using one_sub_mul_deembed (S := e.box) (by simpa [box] using hm)

/-- A corrected value `Γ = e.correct m` has `1 - S Γ ≠ 0`, when `R ≠ 0` and `R + S (m - D) ≠ 0`. -/
theorem one_sub_S_mul_correct_ne_zero {e : OnePortError K} (hR : e.R ≠ 0) {m : K}
    (hm : e.R + e.S * (m - e.D) ≠ 0) : 1 - e.S * e.correct m ≠ 0 := by
  rw [one_sub_S_mul_correct hm]
  exact div_ne_zero hR hm

/-! ### The error box as a Möbius map -/

section Mobius

variable [DecidableEq K]

/-- The error box as a **Möbius map** of the extended line `OnePoint K`: the class in
`PGL(2, K)` of `!![R - D S, D; -S, 1]`, whose determinant is `R`. -/
def toPGL (e : OnePortError K) (hR : e.R ≠ 0) : PGL(2, K) :=
  Matrix.ProjGenLinGroup.mk <| Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![e.R - e.D * e.S, e.D; -e.S, 1]
    (by rwa [Matrix.det_fin_two_of, show (e.R - e.D * e.S) * 1 - e.D * -e.S = e.R by ring])

/-- The Möbius map of the error box takes a load `Γ` to its measurement, when
`1 - S Γ ≠ 0`. -/
theorem toPGL_smul_coe {e : OnePortError K} (hR : e.R ≠ 0) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.toPGL hR • (Γ : OnePoint K) = (e.measure Γ : OnePoint K) := by
  have hΓ' : -e.S * Γ + 1 ≠ 0 := by rwa [neg_mul, neg_add_eq_sub]
  simp only [toPGL, OnePoint.pgl_mk_smul, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ite_eq_right hΓ']
  congr 1
  rw [measure_eq, eq_comm, add_div' _ _ _ hΓ, div_eq_div_iff hΓ hΓ']
  ring

/-- The inverse Möbius map corrects a measurement `m`, when `R + S (m - D) ≠ 0`. -/
theorem toPGL_inv_smul_coe {e : OnePortError K} (hR : e.R ≠ 0) {m : K}
    (hm : e.R + e.S * (m - e.D) ≠ 0) :
    (e.toPGL hR)⁻¹ • (m : OnePoint K) = (e.correct m : OnePoint K) := by
  rw [inv_smul_eq_iff, toPGL_smul_coe hR (one_sub_S_mul_correct_ne_zero hR hm),
    measure_correct hR hm]

end Mobius

/-- The measurement equation with its denominator cleared:
`m (1 - S Γ) = D (1 - S Γ) + R Γ`, when `1 - S Γ ≠ 0`. -/
private theorem measure_mul (e : OnePortError K) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.measure Γ * (1 - e.S * Γ) = e.D * (1 - e.S * Γ) + e.R * Γ := by
  rw [measure_eq, add_mul, div_mul_cancel₀ _ hΓ]

/-- The measurement equation is **linear in `D`, `S` and `δ = D S - R`**:
`m = D + Γ m S - Γ δ`, when `1 - S Γ ≠ 0`. -/
theorem measure_linear (e : OnePortError K) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.measure Γ = e.D + Γ * e.measure Γ * e.S - Γ * (e.D * e.S - e.R) := by
  linear_combination e.measure_mul hΓ

end OnePortError

/-! ## Open-short-load: the three-standard solve -/

/-- The determinant of the OSL solve, for defined reflection coefficients `c` and measured values
`m` of three standards (in LibreVNA's order: short, open, load):
`c₂ c₁ (m₁ - m₂) + c₂ c₀ (m₂ - m₀) + c₁ c₀ (m₀ - m₁)`. -/
@[expose] def oslDenom (c m : Fin 3 → K) : K :=
  c 2 * c 1 * (m 1 - m 2) + c 2 * c 0 * (m 2 - m 0) + c 1 * c 0 * (m 0 - m 1)

/-- Cramer numerator of the directivity in the OSL solve. -/
@[expose] def oslNumD (c m : Fin 3 → K) : K :=
  m 0 * c 1 * c 2 * (m 1 - m 2) + m 1 * c 0 * c 2 * (m 2 - m 0) + m 2 * c 0 * c 1 * (m 0 - m 1)

/-- Cramer numerator of the source match in the OSL solve. -/
@[expose] def oslNumS (c m : Fin 3 → K) : K :=
  c 0 * (m 2 - m 1) + c 1 * (m 0 - m 2) + c 2 * (m 1 - m 0)

/-- Cramer numerator of `δ = D S - R` in the OSL solve. -/
@[expose] def oslNumδ (c m : Fin 3 → K) : K :=
  m 1 * m 2 * (c 2 - c 1) + m 0 * m 2 * (c 0 - c 2) + m 0 * m 1 * (c 1 - c 0)

/-- The **OSL solve**: the error terms that map the defined reflection coefficients `c` of three
standards to their measured values `m`, by Cramer's rule on the linear system
`mᵢ = D + cᵢ mᵢ S - cᵢ δ`, and `R = D S - δ`. -/
@[expose] def oslSolve (c m : Fin 3 → K) : OnePortError K :=
  let d := oslDenom c m
  ⟨oslNumD c m / d, oslNumS c m / d, oslNumD c m / d * (oslNumS c m / d) - oslNumδ c m / d⟩

/-- Cramer's rule for the OSL system: any `(D, S, δ)` satisfying the three linear equations is
`oslSolve`'s numerators over `oslDenom`. -/
private theorem osl_cramer {c m : Fin 3 → K} {D S δ : K}
    (h : ∀ i, m i = D + c i * m i * S - c i * δ) :
    D * oslDenom c m = oslNumD c m ∧ S * oslDenom c m = oslNumS c m ∧
      δ * oslDenom c m = oslNumδ c m := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [oslDenom, oslNumD, oslNumS, oslNumδ]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(c 1 * c 2 * (m 1 - m 2))) * h0 - c 0 * c 2 * (m 2 - m 0) * h1 -
      c 0 * c 1 * (m 0 - m 1) * h2
  · linear_combination (c 2 - c 1) * h0 + (c 0 - c 2) * h1 + (c 1 - c 0) * h2
  · linear_combination (c 2 * m 2 - c 1 * m 1) * h0 + (c 0 * m 0 - c 2 * m 2) * h1 +
      (c 1 * m 1 - c 0 * m 0) * h2

/-- The OSL system with denominators cleared: `oslDenom`, `oslNumD`, `oslNumS` and `oslNumδ`
satisfy `d mᵢ - n_D = cᵢ (n_S mᵢ - n_δ)` for each standard. -/
private theorem oslDenom_mul_sub {c m : Fin 3 → K} (i : Fin 3) :
    oslDenom c m * m i - oslNumD c m = c i * (oslNumS c m * m i - oslNumδ c m) := by
  fin_cases i <;> simp [oslDenom, oslNumD, oslNumS, oslNumδ] <;> ring

/-- The OSL solve satisfies its linear system whenever `oslDenom c m ≠ 0`. -/
private theorem oslSolve_linear {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) (i : Fin 3) :
    m i = (oslSolve c m).D + c i * m i * (oslSolve c m).S -
      c i * ((oslSolve c m).D * (oslSolve c m).S - (oslSolve c m).R) := by
  simp only [oslSolve]
  rw [show ∀ a b r : K, a * b - (a * b - r) = r by
    intro a b r
    ring]
  field_simp
  linear_combination oslDenom_mul_sub (c := c) (m := m) i

/-- **The OSL solve reproduces the measurements**: when `oslDenom c m ≠ 0`, the solved error box
measures each standard `cᵢ` as `mᵢ` (where `1 - S cᵢ ≠ 0` for the solved `S`). -/
theorem measure_oslSolve {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) {i : Fin 3}
    (hi : 1 - (oslSolve c m).S * c i ≠ 0) : (oslSolve c m).measure (c i) = m i := by
  have h := oslSolve_linear hd i
  rw [OnePortError.measure_eq, add_div' _ _ _ hi, div_eq_iff hi]
  linear_combination -h

/-- **Uniqueness of the OSL solve**: when `oslDenom c m ≠ 0`, every error box that measures each
standard `cᵢ` as `mᵢ` (with `1 - S cᵢ ≠ 0`) is `oslSolve c m`. -/
theorem oslSolve_eq_of_measure {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) {e : OnePortError K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hm : ∀ i, e.measure (c i) = m i) : oslSolve c m = e := by
  obtain ⟨hD, hS', hδ⟩ := osl_cramer (D := e.D) (S := e.S) (δ := e.D * e.S - e.R) fun i => by
    have := e.measure_linear (hS i)
    rw [hm i] at this
    exact this
  simp only [oslSolve]
  ext
  · rw [← hD]
    field_simp
  · rw [← hS']
    field_simp
  · rw [← hD, ← hS', ← hδ]
    field_simp
    ring

/-- **The firmware's `denom` is a Vandermonde determinant.** On data measured through an error
box `e` (with `1 - S cᵢ ≠ 0`),
`oslDenom c m (1 - S c₀)(1 - S c₁)(1 - S c₂) = -R (c₀ - c₁)(c₁ - c₂)(c₂ - c₀)`. -/
theorem oslDenom_mul_prod {e : OnePortError K} {c m : Fin 3 → K} (hS : ∀ i, 1 - e.S * c i ≠ 0)
    (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m * ((1 - e.S * c 0) * (1 - e.S * c 1) * (1 - e.S * c 2)) =
      -e.R * ((c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0)) := by
  have h0 := e.measure_mul (hS 0)
  have h1 := e.measure_mul (hS 1)
  have h2 := e.measure_mul (hS 2)
  rw [← hm] at h0 h1 h2
  simp only [oslDenom]
  linear_combination c 0 * (c 1 - c 2) * (1 - e.S * c 1) * (1 - e.S * c 2) * h0 +
    c 1 * (c 2 - c 0) * (1 - e.S * c 0) * (1 - e.S * c 2) * h1 +
    c 2 * (c 0 - c 1) * (1 - e.S * c 0) * (1 - e.S * c 1) * h2

/-- On data measured through an error box with `R ≠ 0` (and `1 - S cᵢ ≠ 0`), the OSL system is
nonsingular **iff the three defined reflection coefficients are pairwise distinct**. -/
theorem oslDenom_ne_zero_iff {e : OnePortError K} (hR : e.R ≠ 0) {c m : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m ≠ 0 ↔ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  rw [← mul_ne_zero_iff_right (mul_ne_zero (mul_ne_zero (hS 0) (hS 1)) (hS 2)),
    oslDenom_mul_prod hS hm]
  simp [hR, sub_eq_zero, and_assoc]

/-- **Exact OSL recovery**: if three standards with pairwise distinct defined reflection
coefficients `c` are measured through an error box `e` with `R ≠ 0` (and `1 - S cᵢ ≠ 0`), the
OSL solve returns `e`. -/
theorem oslSolve_measure {e : OnePortError K} (hR : e.R ≠ 0) {c : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) :
    oslSolve c (fun i => e.measure (c i)) = e :=
  oslSolve_eq_of_measure ((oslDenom_ne_zero_iff hR hS fun _ => rfl).2 hc) hS fun _ => rfl

/-- On data measured through `e`, a nonsingular OSL solve forces `R ≠ 0`: with `R = 0` every
measurement is `D`. -/
theorem R_ne_zero_of_oslDenom {e : OnePortError K} {x c : Fin 3 → K}
    (hd : oslDenom c (fun i => e.measure (x i)) ≠ 0) : e.R ≠ 0 := by
  intro hR
  apply hd
  simp [oslDenom, OnePortError.measure_eq, hR]

/-- With `R ≠ 0`, distinct loads have distinct measurements. -/
private theorem measure_ne_measure {e : OnePortError K} (hR : e.R ≠ 0) {a b : K}
    (ha : 1 - e.S * a ≠ 0) (hb : 1 - e.S * b ≠ 0) (h : a ≠ b) : e.measure a ≠ e.measure b :=
  fun hm => h <| calc
    a = e.correct (e.measure a) := (OnePortError.correct_measure hR ha).symm
    _ = e.correct (e.measure b) := by rw [hm]
    _ = b := OnePortError.correct_measure hR hb

/-- With `R ≠ 0`, pairwise distinct loads have pairwise distinct measurements. -/
theorem measure_distinct {e : OnePortError K} (hR : e.R ≠ 0) {x : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) :
    e.measure (x 0) ≠ e.measure (x 1) ∧ e.measure (x 1) ≠ e.measure (x 2) ∧
      e.measure (x 2) ≠ e.measure (x 0) :=
  ⟨measure_ne_measure hR (hS 0) (hS 1) hx.1, measure_ne_measure hR (hS 1) (hS 2) hx.2.1,
    measure_ne_measure hR (hS 2) (hS 0) hx.2.2⟩

/-- The **Cramer matrix** of the OSL solve, `!![d, -n_D; n_S, -n_δ]`: in homogeneous coordinates,
the correction `w ↦ (w d - n_D) / (w n_S - n_δ)` of the solved error box. -/
@[expose] def oslMatrix (c m : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![oslDenom c m, -oslNumD c m; oslNumS c m, -oslNumδ c m]

/-- The determinant of the Cramer matrix is the product of the Vandermonde determinants of the
definitions and of the measurements. -/
theorem det_oslMatrix (c m : Fin 3 → K) :
    (oslMatrix c m).det =
      (c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0) * ((m 0 - m 1) * (m 1 - m 2) * (m 2 - m 0)) := by
  simp only [oslMatrix, Matrix.det_fin_two_of, oslDenom, oslNumD, oslNumS, oslNumδ]
  ring

/-- The Cramer matrix is nonsingular when both the definitions and the measurements are pairwise
distinct. -/
private theorem det_oslMatrix_ne_zero {c m : Fin 3 → K} (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) : (oslMatrix c m).det ≠ 0 := by
  rw [det_oslMatrix]
  obtain ⟨h01, h12, h20⟩ := hc
  obtain ⟨g01, g12, g20⟩ := hm
  simp [sub_eq_zero, h01, h12, h20, g01, g12, g20]

/-- The solved reflection tracking is nonzero when both the definitions and the measurements are
pairwise distinct: `R` is the determinant of the Cramer matrix over `oslDenom²`. -/
theorem oslSolve_R_ne_zero {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0)
    (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) :
    (oslSolve c m).R ≠ 0 := by
  have h : (oslSolve c m).R = (oslMatrix c m).det / oslDenom c m ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd)]
    simp only [oslSolve, oslMatrix, Matrix.det_fin_two_of]
    field_simp
    ring
  rw [h]
  exact div_ne_zero (det_oslMatrix_ne_zero hc hm) (pow_ne_zero 2 hd)

/-- The solved source match does not resonate with any defined standard, when both the
definitions and the measurements are pairwise distinct. -/
theorem oslSolve_S_ne {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0)
    (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0)
    (i : Fin 3) : 1 - (oslSolve c m).S * c i ≠ 0 := by
  have h : 1 - (oslSolve c m).S * c i = (oslDenom c m - oslNumS c m * c i) / oslDenom c m := by
    simp only [oslSolve]
    field_simp
  rw [h]
  refine div_ne_zero ?_ hd
  obtain ⟨h01, h12, h20⟩ := hc
  obtain ⟨g01, g12, g20⟩ := hm
  have key : ∀ j : Fin 3, oslDenom c m - oslNumS c m * c j =
      (m (j + 1) - m (j + 2)) * (c j - c (j + 1)) * (c j - c (j + 2)) := by
    intro j
    fin_cases j <;> simp [oslDenom, oslNumS] <;> ring
  rw [key]
  fin_cases i <;>
    simp [sub_eq_zero, h01, h12, h20, h01.symm, h12.symm, h20.symm, g01, g12, g20]

/-- Three values are pairwise distinct iff they are distinct points of the extended line. -/
theorem coe_injective_iff {K : Type*} {c : Fin 3 → K} :
    Function.Injective (fun i => (c i : OnePoint K)) ↔ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨fun h => ⟨fun e => absurd (h (congrArg _ e)) (by decide),
    fun e => absurd (h (congrArg _ e)) (by decide), fun e => absurd (h (congrArg _ e)) (by decide)⟩,
    fun ⟨h01, h12, h20⟩ i j hij => ?_⟩
  have := OnePoint.coe_injective hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all [eq_comm])

/-- The **projective OSL solve**: the Möbius map that the Cramer matrix defines, taking the
measurements `m` to the definitions `c` whenever both are pairwise distinct
(`oslMobius_smul_coe`); the identity otherwise. It is defined even when `oslDenom c m = 0`. -/
def oslMobius [DecidableEq K] (c m : Fin 3 → K) : PGL(2, K) :=
  if h : (oslMatrix c m).det ≠ 0 then
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h)
  else 1

section Mobius

variable [DecidableEq K] {c m : Fin 3 → K}

/-- The Möbius map of the Cramer matrix, at a point and at infinity. -/
private theorem oslMobius_smul (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) (x : OnePoint K) :
    oslMobius c m • x =
      Matrix.GeneralLinearGroup.mkOfDetNeZero _ (det_oslMatrix_ne_zero hc hm) • x := by
  rw [oslMobius, dite_eq_left (det_oslMatrix_ne_zero hc hm), OnePoint.pgl_mk_smul]

/-- **The projective OSL solve is correct**: when the definitions `c` and the measurements `m`
are pairwise distinct, `oslMobius c m` takes each `mᵢ` to `cᵢ`. -/
theorem oslMobius_smul_coe (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) (i : Fin 3) :
    oslMobius c m • (m i : OnePoint K) = (c i : OnePoint K) := by
  have key : oslDenom c m * m i + -oslNumD c m = c i * (oslNumS c m * m i + -oslNumδ c m) := by
    simpa only [sub_eq_add_neg] using oslDenom_mul_sub (c := c) (m := m) i
  have hden : oslNumS c m * m i + -oslNumδ c m ≠ 0 := by
    intro h0
    have h1 : oslDenom c m * m i + -oslNumD c m = 0 := by rw [key, h0, mul_zero]
    apply det_oslMatrix_ne_zero hc hm
    simp only [oslMatrix, Matrix.det_fin_two_of]
    linear_combination oslDenom c m * h0 - oslNumS c m * h1
  rw [oslMobius_smul hc hm, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, oslMatrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, ite_eq_right hden]
  congr 1
  rw [div_eq_iff hden]
  linear_combination key

end Mobius

/-- **`oslDenom` is the identifiability condition.** On data measured through an error box with
`R ≠ 0` (and `1 - S cᵢ ≠ 0`), over a field with an element other than `0` and `1`, the OSL system
is nonsingular iff the definitions have a trivial joint stabilizer among the Möbius maps, i.e.
iff the three standards identify every Möbius instrument. -/
theorem oslDenom_ne_zero_iff_fixingSubgroup [DecidableEq K] (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    {e : OnePortError K} (hR : e.R ≠ 0) {c m : Fin 3 → K} (hS : ∀ i, 1 - e.S * c i ≠ 0)
    (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m ≠ 0 ↔
      fixingSubgroup PGL(2, K) (Set.range fun i => (c i : OnePoint K)) = ⊥ := by
  rw [oslDenom_ne_zero_iff hR hS hm, OnePoint.fixingSubgroup_range_eq_bot_iff hK, coe_injective_iff]

end Cslib.Electrical.Reflectometer
