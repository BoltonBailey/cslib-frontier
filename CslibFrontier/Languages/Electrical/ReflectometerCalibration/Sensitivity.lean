/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.OnePort
public import Mathlib.Analysis.Normed.Field.Basic
import CslibFrontier.Foundations.GroupTheory.Calibration.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Sensitivity of Reflectometer OSL Calibration to Standards' Definitions

Proves the closed-form identity and Möbius invariance for one-port OSL calibration of a
reflectometer (a vector network analyzer is the usual instance) when the standards' true
reflection coefficients `x` are misdefined as `c'` with errors `ε = c' - x`
(`correct_oslSolve_sub`, `correct_oslSolve_eq_smul`, `sub_correct_oslSolve`), together with
closed-form norm bounds over an arbitrary normed field (`norm_oslErr_le`,
`norm_sub_correct_oslSolve_le`).

## Main definitions

* `Cslib.Electrical.Reflectometer.nodeFactor`, `Cslib.Electrical.Reflectometer.lagrangeFactor`:
  nodal and Lagrange interpolation factors on three standards.
* `Cslib.Electrical.Reflectometer.oslErrNum`, `Cslib.Electrical.Reflectometer.oslErrDen`:
  numerator and denominator of the OSL definition-error identity.

## Main results

* `Cslib.Electrical.Reflectometer.correct_oslSolve_sub`,
  `Cslib.Electrical.Reflectometer.sub_correct_oslSolve`: exact forward and a-posteriori
  closed-form OSL error identities, independent of the error box.
* `Cslib.Electrical.Reflectometer.correct_oslSolve_eq_smul`: projective Möbius invariance via
  `Cslib.Calibration.inv_smul_smul_eq_smul`.
* `Cslib.Electrical.Reflectometer.norm_oslErr_le_of_linear`,
  `Cslib.Electrical.Reflectometer.norm_oslErr_le`,
  `Cslib.Electrical.Reflectometer.norm_sub_correct_oslSolve_le`: closed-form norm bounds over a
  normed field.
-/

public section

namespace Cslib.Electrical.Reflectometer

open scoped MatrixGroups OnePoint
open Cslib.ForMathlib.OnePoint (fixingSubgroup_range_eq_bot)

variable {K : Type*} [Field K]

/-! ## Sensitivity of OSL to the standards' definitions -/

/-- The OSL correction in Cramer form: `(w d - n_D) / (w n_S - n_δ)`, when `oslDenom c m ≠ 0`. -/
private theorem correct_oslSolve {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) (w : K) :
    (oslSolve c m).correct w =
      (w * oslDenom c m - oslNumD c m) / (w * oslNumS c m - oslNumδ c m) := by
  rw [OnePortError.correct_eq]
  simp only [oslSolve]
  rw [show oslNumD c m / oslDenom c m * (oslNumS c m / oslDenom c m) - oslNumδ c m / oslDenom c m +
      oslNumS c m / oslDenom c m * (w - oslNumD c m / oslDenom c m) =
      (w * oslNumS c m - oslNumδ c m) / oslDenom c m by
        field_simp
        ring,
    show w - oslNumD c m / oslDenom c m = (w * oslDenom c m - oslNumD c m) / oslDenom c m by
      field_simp,
    div_div_div_cancel_right₀ hd]

/-- The node factor `κᵢ(z) = (z - xᵢ) / ((xᵢ - x (i+1))(xᵢ - x (i+2)))` of three nodes `x`
(indices mod 3). -/
@[expose] def nodeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) : K :=
  (z - x i) / ((x i - x (i + 1)) * (x i - x (i + 2)))

/-- The Lagrange basis `ℓᵢ(z) = (z - x (i+1))(z - x (i+2)) / ((xᵢ - x (i+1))(xᵢ - x (i+2)))` of
three nodes `x` (indices mod 3). -/
@[expose] def lagrangeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) : K :=
  (z - x (i + 1)) * (z - x (i + 2)) / ((x i - x (i + 1)) * (x i - x (i + 2)))

/-- The numerator of the OSL error: `Σᵢ (εᵢ ℓᵢ(z) + ε (i+1) ε (i+2) κᵢ(z))`. -/
@[expose] def oslErrNum (x ε : Fin 3 → K) (z : K) : K :=
  ∑ i, (ε i * lagrangeFactor x z i + ε (i + 1) * ε (i + 2) * nodeFactor x z i)

/-- The denominator of the OSL error: `1 - Σᵢ εᵢ κᵢ(z)`. -/
@[expose] def oslErrDen (x ε : Fin 3 → K) (z : K) : K :=
  1 - ∑ i, ε i * nodeFactor x z i

/-- The Cramer numerators of the solve on the true standards `x` against the definitions
`x + ε`, as `oslErrNum` and `oslErrDen`. -/
private theorem osl_err_identities {x ε : Fin 3 → K} (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)
    (z : K) :
    z * oslNumS (x + ε) x - oslNumδ (x + ε) x =
        (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * oslErrDen x ε z ∧
      z * oslDenom (x + ε) x - oslNumD (x + ε) x =
        (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * (z * oslErrDen x ε z + oslErrNum x ε z) := by
  obtain ⟨h01, h12, h20⟩ := hx
  have a := sub_ne_zero.2 h01
  have b := sub_ne_zero.2 h12
  have c := sub_ne_zero.2 h20
  have a' := sub_ne_zero.2 h01.symm
  have b' := sub_ne_zero.2 h12.symm
  have c' := sub_ne_zero.2 h20.symm
  simp only [oslNumS, oslNumδ, oslDenom, oslNumD, oslErrDen, oslErrNum, nodeFactor,
    lagrangeFactor, Fin.sum_univ_three, Pi.add_apply]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  constructor <;> field_simp <;> ring

/-- The OSL solve on data measured through `e`, against definitions `c'`, in terms of the solve
on the true standards `x`: the Cramer combinations scale by
`R² / ((1 - S x₀)(1 - S x₁)(1 - S x₂)(1 - S z))`. -/
private theorem osl_box_identities {e : OnePortError K} {x c' : Fin 3 → K} {z : K}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) (hz : 1 - e.S * z ≠ 0) :
    (e.measure z * oslDenom c' (fun i => e.measure (x i)) -
        oslNumD c' (fun i => e.measure (x i))) *
        ((1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)) =
      e.R ^ 2 * (z * oslDenom c' x - oslNumD c' x) ∧
    (e.measure z * oslNumS c' (fun i => e.measure (x i)) -
        oslNumδ c' (fun i => e.measure (x i))) *
        ((1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)) =
      e.R ^ 2 * (z * oslNumS c' x - oslNumδ c' x) := by
  have h0 : 1 - x 0 * e.S ≠ 0 := mul_comm (x 0) e.S ▸ hS 0
  have h1 : 1 - x 1 * e.S ≠ 0 := mul_comm (x 1) e.S ▸ hS 1
  have h2 : 1 - x 2 * e.S ≠ 0 := mul_comm (x 2) e.S ▸ hS 2
  have h3 : 1 - z * e.S ≠ 0 := mul_comm z e.S ▸ hz
  have h0' := hS 0
  have h1' := hS 1
  have h2' := hS 2
  simp only [OnePortError.measure_eq, oslDenom, oslNumD, oslNumS, oslNumδ]
  constructor <;> field_simp <;> ring

/-- **The OSL error with wrong standard definitions.** Standards whose true reflection
coefficients are `x` (pairwise distinct) are defined as `c'`, with errors `ε = c' - x`. A load
`z` measured through any error box `e` (with `1 - S xᵢ ≠ 0`, `1 - S z ≠ 0`) and corrected with
the OSL solve is off by exactly `oslErrNum x ε z / oslErrDen x ε z`, when the solve is
nonsingular (which forces `R ≠ 0`) and `oslErrDen ≠ 0`. In particular **the error does not
depend on the error box**: the corrected value is the Möbius map taking each `xᵢ` to `c'ᵢ`,
evaluated at `z`. -/
theorem correct_oslSolve_sub {e : OnePortError K} {x c' : Fin 3 → K}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K}
    (hz : 1 - e.S * z ≠ 0) (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hQ : oslErrDen x (c' - x) z ≠ 0) :
    (oslSolve c' (fun i => e.measure (x i))).correct (e.measure z) - z =
      oslErrNum x (c' - x) z / oslErrDen x (c' - x) z := by
  have hR := R_ne_zero_of_oslDenom hd
  obtain ⟨hn, hm⟩ := osl_box_identities (c' := c') hS hz
  obtain ⟨hQ', hN'⟩ := osl_err_identities (ε := c' - x) hx z
  rw [add_sub_cancel] at hQ' hN'
  have hV : (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hx.1) (sub_ne_zero.2 hx.2.2.symm))
      (sub_ne_zero.2 hx.2.1)
  have hP : (1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hS 0) (hS 1)) (hS 2)) hz
  rw [hQ'] at hm
  rw [hN'] at hn
  set V := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)
  set P := (1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)
  have hRV : e.R ^ 2 * V ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR) hV
  rw [correct_oslSolve hd, eq_div_of_mul_eq hP hn, eq_div_of_mul_eq hP hm]
  field_simp
  ring

/-- **Instrument-independence, as a Möbius map.** Standards whose true reflection coefficients
are `x` are defined as `c'`, both pairwise distinct. A load `z` measured through any error box `e`
and corrected with the OSL solve on the definitions is read as `oslMobius c' x • z`: the Möbius
map taking each true value `xᵢ` to its definition `c'ᵢ`, which **does not depend on `e`**. This
is `Cslib.Calibration.inv_smul_smul_eq_smul` for `PGL(2, K)`, where three distinct definitions
identify. `correct_oslSolve_sub` gives the error in closed form, and holds also for coincident
definitions, where the solved box is singular and no Möbius map is involved. -/
theorem correct_oslSolve_eq_smul [DecidableEq K] {e : OnePortError K} {x c' : Fin 3 → K}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)
    (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0) (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K}
    (hz : 1 - e.S * z ≠ 0) (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0) :
    ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z) : OnePoint K) =
      oslMobius c' x • (z : OnePoint K) := by
  have hR := R_ne_zero_of_oslDenom hd
  have hm := measure_distinct hR hS hx
  set P := oslSolve c' fun i => e.measure (x i)
  have hPR : P.R ≠ 0 := oslSolve_R_ne_zero hd hc' hm
  have hPS : ∀ i, 1 - P.S * c' i ≠ 0 := oslSolve_S_ne hd hc' hm
  rw [← OnePortError.toPGL_inv_smul_coe hPR hPw, ← OnePortError.toPGL_smul_coe hR hz]
  exact Cslib.Calibration.inv_smul_smul_eq_smul
    (fixingSubgroup_range_eq_bot (coe_injective_iff.2 hc'))
    (fun i => oslMobius_smul_coe hc' hx i) (fun i => by
      rw [OnePortError.toPGL_smul_coe hPR (hPS i), OnePortError.toPGL_smul_coe hR (hS i),
        measure_oslSolve hd (hPS i)]) _

/-- **The OSL error in terms of known quantities.** In the setting of `correct_oslSolve_sub`,
let `g` be the corrected value, computed with the solved error box. Then the true load is
`z = g + oslErrNum c' (x - c') g / oslErrDen c' (x - c') g`: the nodes are the *defined*
standards `c'` and the point is the *corrected* value, both known to the user, and only the
definition errors `x - c'` are unknown. The two hypotheses on the solve, `hd` (it is
nonsingular) and `hPw` (the correction of the measured load has a nonzero denominator), are
checkable on the data. -/
theorem sub_correct_oslSolve {e : OnePortError K} {x c' : Fin 3 → K}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0)
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K} (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0) :
    z - (oslSolve c' fun i => e.measure (x i)).correct (e.measure z) =
      oslErrNum c' (x - c') ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) /
        oslErrDen c' (x - c') ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) := by
  have hR := R_ne_zero_of_oslDenom hd
  have hm := measure_distinct hR hS hx
  set P := oslSolve c' fun i => e.measure (x i)
  have hPR : P.R ≠ 0 := oslSolve_R_ne_zero hd hc' hm
  have hPS : ∀ i, 1 - P.S * c' i ≠ 0 := oslSolve_S_ne hd hc' hm
  have hPz : 1 - P.S * P.correct (e.measure z) ≠ 0 :=
    OnePortError.one_sub_S_mul_correct_ne_zero hPR hPw
  have hmP : (fun i => P.measure (c' i)) = fun i => e.measure (x i) :=
    funext fun i => measure_oslSolve hd (hPS i)
  have hdx : oslDenom x (fun i => P.measure (c' i)) ≠ 0 := by
    rw [hmP]
    exact (oslDenom_ne_zero_iff hR hS fun _ => rfl).2 hx
  -- The denominator of the forward identity at the solved box: by the scalings of
  -- `osl_box_identities` it is a nonzero multiple of the solve's denominator at `e`.
  have hQ : oslErrDen c' (x - c') (P.correct (e.measure z)) ≠ 0 := by
    have hw : e.measure z * oslNumS x (fun i => e.measure (x i)) -
        oslNumδ x (fun i => e.measure (x i)) ≠ 0 := by
      intro h0
      have h1 := (osl_box_identities (c' := x) hS hz).2
      have h2 := (osl_err_identities (ε := 0) hx z).1
      rw [add_zero] at h2
      rw [h0, zero_mul, h2] at h1
      simp [oslErrDen, hR, sub_eq_zero, hx.1, hx.2.1, hx.2.2.symm] at h1
    intro h0
    apply hw
    have h1 := (osl_box_identities (e := P) (x := c') (c' := x) (z := P.correct (e.measure z))
      hPS hPz).2
    have h2 := (osl_err_identities (ε := x - c') hc' (P.correct (e.measure z))).1
    rw [add_sub_cancel, h0, mul_zero] at h2
    rw [h2, mul_zero, hmP, OnePortError.measure_correct hPR hPw] at h1
    exact (mul_eq_zero.1 h1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hPS 0) (hPS 1)) (hPS 2)) hPz)
  have key := correct_oslSolve_sub hc' hPS hPz hdx hQ
  rw [hmP, oslSolve_measure hR hS hx, OnePortError.measure_correct hPR hPw,
    OnePortError.correct_measure hR hz] at key
  exact key

/-! ## A closed-form bound -/

section Bound

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **The OSL error from a bound on its linear part.** If `|∑ εᵢ ℓᵢ(z)| ≤ t`, the definition errors
satisfy `|εᵢ| ≤ rᵢ` and `Σ rᵢ |κᵢ(z)| < 1`, then `oslErrDen x ε z ≠ 0` and
`|oslErrNum / oslErrDen| ≤ (t + Σ r (i+1) r (i+2) |κᵢ(z)|) / (1 - Σ rᵢ |κᵢ(z)|)`. -/
theorem norm_oslErr_le_of_linear {x ε : Fin 3 → 𝕜} {z : 𝕜} {r : Fin 3 → ℝ} {t : ℝ}
    (hε : ∀ i, ‖ε i‖ ≤ r i) (h1 : ∑ i, r i * ‖nodeFactor x z i‖ < 1)
    (ht : ‖∑ i, ε i * lagrangeFactor x z i‖ ≤ t) :
    oslErrDen x ε z ≠ 0 ∧ ‖oslErrNum x ε z / oslErrDen x ε z‖ ≤
      (t + ∑ i, r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖) /
        (1 - ∑ i, r i * ‖nodeFactor x z i‖) := by
  have hs : ‖∑ i, ε i * nodeFactor x z i‖ ≤ ∑ i, r i * ‖nodeFactor x z i‖ :=
    norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hε i) le_rfl
  have hQ : 1 - ∑ i, r i * ‖nodeFactor x z i‖ ≤ ‖oslErrDen x ε z‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (∑ i, ε i * nodeFactor x z i)
    rw [norm_one] at this
    rw [oslErrDen]
    linarith
  have hpos : 0 < 1 - ∑ i, r i * ‖nodeFactor x z i‖ := by linarith
  have hN : ‖oslErrNum x ε z‖ ≤ t + ∑ i, r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖ := by
    rw [oslErrNum, Finset.sum_add_distrib]
    exact norm_add_le_of_le ht (norm_sum_le_of_le _ fun i _ =>
      norm_mul_le_of_le (norm_mul_le_of_le (hε _) (hε _)) le_rfl)
  refine ⟨norm_pos_iff.1 (hpos.trans_le hQ), ?_⟩
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hN) hN hpos hQ

/-- **Closed-form bound on the OSL error.** Writing `|a|` for the norm: if the definition errors
satisfy `|εᵢ| ≤ rᵢ` and `Σ rᵢ |κᵢ(z)| < 1`, then `oslErrDen x ε z ≠ 0` and
`|oslErrNum / oslErrDen| ≤ (Σ (rᵢ |ℓᵢ(z)| + r (i+1) r (i+2) |κᵢ(z)|)) / (1 - Σ rᵢ |κᵢ(z)|)`. -/
theorem norm_oslErr_le {x ε : Fin 3 → 𝕜} {z : 𝕜} {r : Fin 3 → ℝ} (hε : ∀ i, ‖ε i‖ ≤ r i)
    (h1 : ∑ i, r i * ‖nodeFactor x z i‖ < 1) :
    oslErrDen x ε z ≠ 0 ∧ ‖oslErrNum x ε z / oslErrDen x ε z‖ ≤
      (∑ i, (r i * ‖lagrangeFactor x z i‖ + r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖)) /
        (1 - ∑ i, r i * ‖nodeFactor x z i‖) := by
  rw [Finset.sum_add_distrib]
  exact norm_oslErr_le_of_linear hε h1
    (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hε i) le_rfl)

/-- **A posteriori bound on the OSL error**: in the setting of `sub_correct_oslSolve`, with the
definition errors bounded in norm by `rᵢ`, the distance from the corrected value `g` to the
true load is at most the bound of `norm_oslErr_le` at nodes `c'` and point `g`, whenever
`Σ rᵢ |κᵢ(g)| < 1`. Everything in the bound is known after calibration. -/
theorem norm_sub_correct_oslSolve_le {e : OnePortError 𝕜} {x c' : Fin 3 → 𝕜}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0)
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : 𝕜} (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0)
    {r : Fin 3 → ℝ} (hε : ∀ i, ‖x i - c' i‖ ≤ r i)
    (h1 : ∑ i, r i * ‖nodeFactor c'
      ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖ < 1) :
    ‖z - (oslSolve c' fun i => e.measure (x i)).correct (e.measure z)‖ ≤
      (∑ i, (r i * ‖lagrangeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖ +
        r (i + 1) * r (i + 2) * ‖nodeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖)) /
        (1 - ∑ i, r i * ‖nodeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖) := by
  obtain ⟨hQ, hb⟩ := norm_oslErr_le (x := c') (ε := x - c') hε h1
  rw [sub_correct_oslSolve hx hc' hS hz hd hPw]
  exact hb

end Bound

end Cslib.Electrical.Reflectometer
