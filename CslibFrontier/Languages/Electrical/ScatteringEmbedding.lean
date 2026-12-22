/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A stable two-port between passive series and shunt elements

A two-port with scattering matrix `S` is **unconditionally stable** at a frequency when every
passive load `|Γ_L| ≤ 1` leaves `|Γ_in| ≤ 1` (`Cslib.Electrical.TwoPort.terminate`) and every
passive source leaves `|Γ_out| ≤ 1` (`terminate` of `S.submatrix Fin.rev Fin.rev`). On a board,
the device sits between other elements: series and shunt parts, a matching network. This file
shows that a strictly stable device, `|Γ_in|, |Γ_out| < 1`, stays strictly stable when embedded
between passive series and shunt elements, whatever their values.

## Composing reflection maps

The cascade of `A` and `B` has the Redheffer star product `A ⋆ B` (`Cslib.Electrical.TwoPort.star`)
as its scattering matrix, and terminating it composes the reflection maps,
`Γ_in (A ⋆ B, Γ) = Γ_in (A, Γ_in (B, Γ))` (`Cslib.Electrical.TwoPort.terminate_star`).
`Cslib.Electrical.TwoPort.terminate_star_maps` turns "`B` maps loads in `p` to reflections in `m`
and `A` maps `m` to `r`" into the same for `A ⋆ B`, including the nonvanishing of the cascade's
loop factor, from the identity `(1 - A₂₂ B₁₁)(1 - (A ⋆ B)₂₂ Γ) = (1 - B₂₂ Γ)(1 - A₂₂ Γ_B)`.
Exchanging the ports reverses a cascade (`Cslib.Electrical.TwoPort.submatrix_rev_star`).

## Disk-preserving networks

`Cslib.Electrical.TwoPort.MapsUnitDisk S` says that `Γ ↦ Γ_in` sends the closed unit disk into
itself and the open unit disk into itself, with a nonzero denominator;
`Cslib.Electrical.TwoPort.DiskPreserving` asks this from both ports. A series impedance `Z` with
`Re (Z / z0) ≥ 0` and a shunt admittance `Y` with `Re (Y z0) ≥ 0` are disk-preserving
(`Cslib.Electrical.TwoPort.diskPreserving_ofABCD_series`,
`Cslib.Electrical.TwoPort.diskPreserving_ofABCD_shunt`): with `ζ = Z / z0`, the series map is
`Γ ↦ (ζ (1 - Γ) + 2 Γ) / (ζ (1 - Γ) + 2)`, and
`|ζ(1-Γ)+2|² - |ζ(1-Γ)+2Γ|² = 4 (1 - |Γ|²) + 4 Re ζ |1 - Γ|²`; the shunt map is the series map
conjugated by `Γ ↦ -Γ`. Cascades of disk-preserving two-ports are disk-preserving
(`Cslib.Electrical.TwoPort.DiskPreserving.star`).

## Main definitions

* `Cslib.Electrical.TwoPort.MapsUnitDisk`, `Cslib.Electrical.TwoPort.DiskPreserving`.

## Main results

* `Cslib.Electrical.TwoPort.terminate_star`, `Cslib.Electrical.TwoPort.terminate_star_maps`,
  `Cslib.Electrical.TwoPort.submatrix_rev_star`: terminating and reversing a cascade.
* `Cslib.Electrical.TwoPort.diskPreserving_ofABCD_series`,
  `Cslib.Electrical.TwoPort.diskPreserving_ofABCD_shunt`,
  `Cslib.Electrical.TwoPort.DiskPreserving.star`: passive series and shunt networks.
* `Cslib.Electrical.TwoPort.norm_terminate_embed_lt_one`: the embedded two-port is stable.

The proofs do not follow a source.
-/

public section

open Complex

namespace Cslib.Electrical

namespace TwoPort

/-- The input reflection of a two-port as a map of the load: it sends the closed unit disk into
itself and the open unit disk into itself, with a nonzero denominator `1 - S₂₂ Γ`. -/
@[expose] def MapsUnitDisk (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → 1 - S 1 1 * Γ ≠ 0 ∧ ‖terminate S Γ‖ ≤ 1 ∧ (‖Γ‖ < 1 → ‖terminate S Γ‖ < 1)

/-- **A disk-preserving two-port**: `MapsUnitDisk` from both ports. A passive series or shunt
element is one (`diskPreserving_ofABCD_series`, `diskPreserving_ofABCD_shunt`), and so is a
cascade of such two-ports (`DiskPreserving.star`). -/
@[expose] def DiskPreserving (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  MapsUnitDisk S ∧ MapsUnitDisk (S.submatrix Fin.rev Fin.rev)

private theorem one_sub_mul_ne_zero {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : 1 - x * y ≠ 0 := by
  intro h0
  have h1 := congrArg norm (show x * y = 1 by linear_combination -h0)
  rw [norm_mul, norm_one] at h1
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- The reflection of the matched load is `S₁₁`. -/
private theorem terminate_zero (S : Matrix (Fin 2) (Fin 2) ℂ) : terminate S 0 = S 0 0 := by
  simp [terminate]

/-- The reflection of the matched load is `S₁₁`, so a `MapsUnitDisk` two-port has `|S₁₁| < 1`. -/
theorem MapsUnitDisk.norm_lt_one {S : Matrix (Fin 2) (Fin 2) ℂ} (h : MapsUnitDisk S) :
    ‖S 0 0‖ < 1 := by
  simpa [terminate_zero] using (h 0 (by simp)).2.2 (by simp)

section Field

variable {K : Type*} [Field K]

/-- **Exchanging the ports of a cascade** reverses it. -/
theorem submatrix_rev_star (A B : Matrix (Fin 2) (Fin 2) K) :
    (TwoPort.star A B).submatrix Fin.rev Fin.rev =
      TwoPort.star (B.submatrix Fin.rev Fin.rev) (A.submatrix Fin.rev Fin.rev) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TwoPort.star] <;> ring

/-- The loop-factor identity `(1 - A₂₂ B₁₁)(1 - (A ⋆ B)₂₂ Γ) = (1 - B₂₂ Γ)(1 - A₂₂ Γ_B)`. -/
private theorem loop_identity (A B : Matrix (Fin 2) (Fin 2) K) {Γ : K}
    (hAB : 1 - A 1 1 * B 0 0 ≠ 0) (hB : 1 - B 1 1 * Γ ≠ 0) :
    (1 - A 1 1 * B 0 0) * (1 - TwoPort.star A B 1 1 * Γ) =
      (1 - B 1 1 * Γ) * (1 - A 1 1 * terminate B Γ) := by
  simp only [TwoPort.star, terminate, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The algebra of `terminate_star`. -/
private theorem alg_star (a00 a01 a10 a11 b00 b01 b10 b11 g : K) (h1 : 1 - a11 * b00 ≠ 0)
    (h2 : 1 - b11 * g ≠ 0) (h3 : 1 - a11 * (b00 + b01 * b10 * g / (1 - b11 * g)) ≠ 0) :
    a00 + a01 * b00 * a10 / (1 - a11 * b00) +
        a01 * b01 / (1 - a11 * b00) * (b10 * a10 / (1 - a11 * b00)) * g /
          (1 - (b11 + b10 * a11 * b01 / (1 - a11 * b00)) * g) =
      a00 + a01 * a10 * (b00 + b01 * b10 * g / (1 - b11 * g)) /
        (1 - a11 * (b00 + b01 * b10 * g / (1 - b11 * g))) := by
  generalize hd1 : 1 - a11 * b00 = d1 at *
  generalize hd2 : 1 - b11 * g = d2 at *
  have e2 : b01 * b10 * g / d2 * d2 = b01 * b10 * g := div_mul_cancel₀ _ h2
  have e1 : b10 * a11 * b01 / d1 * d1 = b10 * a11 * b01 := div_mul_cancel₀ _ h1
  have h5 : 1 - a11 * (b00 + b01 * b10 * g / d2) = (d1 * d2 - a11 * (b01 * b10 * g)) / d2 := by
    rw [eq_div_iff h2]; linear_combination d2 * hd1 - a11 * e2
  have hN : d1 * d2 - a11 * (b01 * b10 * g) ≠ 0 := by
    intro h; apply h3; rw [h5, h, zero_div]
  have h4 : 1 - (b11 + b10 * a11 * b01 / d1) * g = (d1 * d2 - a11 * (b01 * b10 * g)) / d1 := by
    rw [eq_div_iff h1]; linear_combination d1 * hd2 - g * e1
  have h6 : b00 + b01 * b10 * g / d2 = (b00 * d2 + b01 * b10 * g) / d2 := by
    rw [eq_div_iff h2, add_mul, e2]
  rw [h4, h5, h6]
  generalize hN' : d1 * d2 - a11 * (b01 * b10 * g) = N at hN
  have key : b00 * N + b01 * b10 * g = d1 * (b00 * d2 + b01 * b10 * g) := by
    rw [← hN']; linear_combination (b01 * b10 * g) * hd1
  field_simp
  linear_combination (a01 * a10) * key

/-- **Terminating a cascade**: `Γ_in (A ⋆ B, Γ) = Γ_in (A, Γ_in (B, Γ))` when the loop factors
are nonzero. -/
theorem terminate_star (A B : Matrix (Fin 2) (Fin 2) K) {Γ : K} (hAB : 1 - A 1 1 * B 0 0 ≠ 0)
    (hB : 1 - B 1 1 * Γ ≠ 0) (hA : 1 - A 1 1 * terminate B Γ ≠ 0) :
    terminate (TwoPort.star A B) Γ = terminate A (terminate B Γ) := by
  simp only [TwoPort.star, terminate, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at hA ⊢
  exact alg_star _ _ _ _ _ _ _ _ _ hAB hB hA

/-- **Composing reflection maps through a cascade**: if `B` maps the loads satisfying `p` to
reflections satisfying `m`, and `A` maps `m` to `r`, then `A ⋆ B` maps `p` to `r`, with every
denominator nonzero. -/
theorem terminate_star_maps {A B : Matrix (Fin 2) (Fin 2) K} {p m r : K → Prop}
    (hAB : 1 - A 1 1 * B 0 0 ≠ 0)
    (hB : ∀ Γ, p Γ → 1 - B 1 1 * Γ ≠ 0 ∧ m (terminate B Γ))
    (hA : ∀ Γ, m Γ → 1 - A 1 1 * Γ ≠ 0 ∧ r (terminate A Γ)) :
    ∀ Γ, p Γ → 1 - TwoPort.star A B 1 1 * Γ ≠ 0 ∧ r (terminate (TwoPort.star A B) Γ) := by
  intro Γ hΓ
  obtain ⟨hB0, hBm⟩ := hB Γ hΓ
  obtain ⟨hA0, hAr⟩ := hA _ hBm
  have hL := loop_identity A B hAB hB0
  refine ⟨fun h => ?_, by rw [terminate_star A B hAB hB0 hA0]; exact hAr⟩
  rw [h, mul_zero] at hL
  exact mul_ne_zero hB0 hA0 hL.symm

end Field

private theorem MapsUnitDisk.star {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : MapsUnitDisk A)
    (hB : MapsUnitDisk B) (hAB : 1 - A 1 1 * B 0 0 ≠ 0) : MapsUnitDisk (TwoPort.star A B) := by
  have hc := terminate_star_maps (p := fun Γ => ‖Γ‖ ≤ 1) (m := fun Γ => ‖Γ‖ ≤ 1)
    (r := fun Γ => ‖Γ‖ ≤ 1) hAB (fun Γ h => ⟨(hB Γ h).1, (hB Γ h).2.1⟩)
    (fun Γ h => ⟨(hA Γ h).1, (hA Γ h).2.1⟩)
  have ho := terminate_star_maps (p := fun Γ => ‖Γ‖ < 1) (m := fun Γ => ‖Γ‖ < 1)
    (r := fun Γ => ‖Γ‖ < 1) hAB (fun Γ h => ⟨(hB Γ h.le).1, (hB Γ h.le).2.2 h⟩)
    (fun Γ h => ⟨(hA Γ h.le).1, (hA Γ h.le).2.2 h⟩)
  exact fun Γ h => ⟨(hc Γ h).1, (hc Γ h).2, fun h' => (ho Γ h').2⟩

/-- **A cascade of disk-preserving two-ports is disk-preserving.** -/
theorem DiskPreserving.star {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : DiskPreserving A)
    (hB : DiskPreserving B) : DiskPreserving (TwoPort.star A B) := by
  have hA1 : ‖A 1 1‖ < 1 := hA.2.norm_lt_one
  have hB1 : ‖B 1 1‖ < 1 := hB.2.norm_lt_one
  refine ⟨hA.1.star hB.1 (one_sub_mul_ne_zero hA1 hB.1.norm_lt_one.le), ?_⟩
  rw [submatrix_rev_star]
  exact hB.2.star hA.2 (one_sub_mul_ne_zero hB.1.norm_lt_one hA1.le)

/-! ### Series and shunt elements -/

/-- The scattering matrix of a series element of normalized impedance `ζ = Z / z0`. -/
private noncomputable def serS (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ζ / (ζ + 2), 2 / (ζ + 2); 2 / (ζ + 2), ζ / (ζ + 2)]

/-- The scattering matrix of a shunt element of normalized admittance `η = Y z0`. -/
private noncomputable def shS (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-η / (η + 2), 2 / (η + 2); 2 / (η + 2), -η / (η + 2)]

private theorem add_two_ne_zero {ζ : ℂ} (h : 0 ≤ ζ.re) : ζ + 2 ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  linarith

private theorem ofABCD_series {z0 Z : ℂ} (hz0 : z0 ≠ 0) (h : 0 ≤ (Z / z0).re) :
    ofABCD z0 !![1, Z; 0, 1] = serS (Z / z0) := by
  have h2 := add_two_ne_zero h
  have h2' : 1 + Z / z0 + 0 * z0 + 1 ≠ 0 := by
    intro h0; apply h2; linear_combination h0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofABCD, serS] <;> field_simp <;> ring

private theorem ofABCD_shunt {z0 Y : ℂ} (hz0 : z0 ≠ 0) (h : 0 ≤ (Y * z0).re) :
    ofABCD z0 !![1, 0; Y, 1] = shS (Y * z0) := by
  have h2 := add_two_ne_zero h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofABCD, shS] <;> grind

private theorem submatrix_rev_serS (ζ : ℂ) : (serS ζ).submatrix Fin.rev Fin.rev = serS ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [serS]

private theorem submatrix_rev_shS (η : ℂ) : (shS η).submatrix Fin.rev Fin.rev = shS η := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shS]

/-- The power gap of the series map:
`|ζ(1-Γ)+2|² - |ζ(1-Γ)+2Γ|² = 4(1-|Γ|²) + 4 Re ζ |1-Γ|²`. -/
private theorem series_gap (ζ Γ : ℂ) :
    normSq (ζ * (1 - Γ) + 2) - normSq (ζ * (1 - Γ) + 2 * Γ) =
      4 * (1 - normSq Γ) + 4 * ζ.re * normSq (1 - Γ) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im,
    re_ofNat, im_ofNat]
  ring

private theorem series_den_ne_zero {ζ Γ : ℂ} (hζ : 0 ≤ ζ.re) (hΓ : ‖Γ‖ ≤ 1) :
    ζ * (1 - Γ) + 2 ≠ 0 := by
  intro h0
  have hg := series_gap ζ Γ
  have hn : ζ * (1 - Γ) + 2 * Γ = 2 * (Γ - 1) := by linear_combination h0
  rw [h0, hn] at hg
  have h1 : 0 ≤ normSq (1 - Γ) := normSq_nonneg _
  have hΓ2 : normSq Γ ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg Γ]
  have e : normSq (2 * (Γ - 1)) = 4 * normSq (1 - Γ) := by
    rw [normSq_mul, show Γ - 1 = -(1 - Γ) by ring, normSq_neg]
    norm_num [normSq_apply]
  rw [e, normSq_zero] at hg
  have h1' : normSq (1 - Γ) = 0 := by nlinarith [mul_nonneg hζ h1]
  rw [normSq_eq_zero, sub_eq_zero] at h1'
  subst h1'
  simp at h0

private theorem terminate_serS {ζ Γ : ℂ} (hζ : 0 ≤ ζ.re) (hΓ : ‖Γ‖ ≤ 1) :
    1 - serS ζ 1 1 * Γ ≠ 0 ∧ terminate (serS ζ) Γ = (ζ * (1 - Γ) + 2 * Γ) / (ζ * (1 - Γ) + 2) := by
  have h2 := add_two_ne_zero hζ
  have hd := series_den_ne_zero hζ hΓ
  have e : 1 - ζ / (ζ + 2) * Γ = (ζ * (1 - Γ) + 2) / (ζ + 2) := by field_simp; ring
  refine ⟨by simpa [serS, e] using div_ne_zero hd h2, ?_⟩
  simp only [terminate, serS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [e]
  field_simp
  ring

private theorem norm_div_le_one_of_normSq {a b : ℂ} (hb : b ≠ 0) (h : normSq a ≤ normSq b) :
    ‖a / b‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 hb)]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg a, norm_nonneg b]

private theorem norm_div_lt_one_of_normSq {a b : ℂ} (hb : b ≠ 0) (h : normSq a < normSq b) :
    ‖a / b‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 hb)]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- A series element with `Re ζ ≥ 0` maps the closed and the open unit disk into themselves. -/
private theorem mapsUnitDisk_serS {ζ : ℂ} (hζ : 0 ≤ ζ.re) : MapsUnitDisk (serS ζ) := by
  intro Γ hΓ
  obtain ⟨h0, e⟩ := terminate_serS hζ hΓ
  have hd := series_den_ne_zero hζ hΓ
  have hg := series_gap ζ Γ
  have hs : 0 ≤ ζ.re * normSq (1 - Γ) := mul_nonneg hζ (normSq_nonneg _)
  have hΓ2 : normSq Γ ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg Γ]
  refine ⟨h0, ?_, fun hlt => ?_⟩
  · rw [e]; exact norm_div_le_one_of_normSq hd (by nlinarith)
  · have hΓ3 : normSq Γ < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg Γ]
    rw [e]; exact norm_div_lt_one_of_normSq hd (by nlinarith)

/-- The shunt map is the series map conjugated by `Γ ↦ -Γ`. -/
private theorem mapsUnitDisk_shS {η : ℂ} (hη : 0 ≤ η.re) : MapsUnitDisk (shS η) := by
  intro Γ hΓ
  have e1 : 1 - shS η 1 1 * Γ = 1 - serS η 1 1 * (-Γ) := by simp [shS, serS]; ring
  have e2 : terminate (shS η) Γ = -terminate (serS η) (-Γ) := by
    simp [terminate, shS, serS]; ring
  obtain ⟨h0, h1, h2⟩ := mapsUnitDisk_serS hη (-Γ) (by rwa [norm_neg])
  refine ⟨e1 ▸ h0, by rw [e2, norm_neg]; exact h1, fun h => ?_⟩
  rw [e2, norm_neg]; exact h2 (by rwa [norm_neg])

/-- **A passive series element is disk-preserving**: the two-port of a series impedance `Z`
(transmission matrix `[[1, Z], [0, 1]]`) with `Re (Z / z0) ≥ 0`. -/
theorem diskPreserving_ofABCD_series {z0 Z : ℂ} (hz0 : z0 ≠ 0) (h : 0 ≤ (Z / z0).re) :
    DiskPreserving (ofABCD z0 !![1, Z; 0, 1]) := by
  rw [ofABCD_series hz0 h, DiskPreserving, submatrix_rev_serS]
  exact ⟨mapsUnitDisk_serS h, mapsUnitDisk_serS h⟩

/-- **A passive shunt element is disk-preserving**: the two-port of a shunt admittance `Y`
(transmission matrix `[[1, 0], [Y, 1]]`) with `Re (Y z0) ≥ 0`. -/
theorem diskPreserving_ofABCD_shunt {z0 Y : ℂ} (hz0 : z0 ≠ 0) (h : 0 ≤ (Y * z0).re) :
    DiskPreserving (ofABCD z0 !![1, 0; Y, 1]) := by
  rw [ofABCD_shunt hz0 h, DiskPreserving, submatrix_rev_shS]
  exact ⟨mapsUnitDisk_shS h, mapsUnitDisk_shS h⟩

/-! ### The embedded two-port -/

/-- **Embedding a stable two-port between disk-preserving networks keeps it stable**: if every
passive load gives `|Γ_in| < 1` and every passive source gives `|Γ_out| < 1` for `S`, and `A`, `B`
are disk-preserving (for example cascades of passive series and shunt elements), then the cascade
`(A ⋆ S) ⋆ B` has nonzero loop factors, `|Γ_in| < 1` for every passive load and `|Γ_out| < 1` for
every passive source. -/
theorem norm_terminate_embed_lt_one {S A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hSin : ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → ‖terminate S Γ‖ < 1)
    (hSout : ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → ‖terminate (S.submatrix Fin.rev Fin.rev) Γ‖ < 1)
    (hA : DiskPreserving A) (hB : DiskPreserving B) :
    (1 - A 1 1 * S 0 0 ≠ 0 ∧ 1 - TwoPort.star A S 1 1 * B 0 0 ≠ 0) ∧
      ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → ‖terminate (TwoPort.star (TwoPort.star A S) B) Γ‖ < 1 ∧
        ‖terminate ((TwoPort.star (TwoPort.star A S) B).submatrix Fin.rev Fin.rev) Γ‖ < 1 := by
  have hS0 : ‖S 0 0‖ < 1 := by simpa [terminate_zero] using hSin 0 (by simp)
  have hS1 : ‖S 1 1‖ < 1 := by simpa [terminate_zero] using hSout 0 (by simp)
  have hA1 : ‖A 1 1‖ < 1 := hA.2.norm_lt_one
  have hB0 : ‖B 0 0‖ < 1 := hB.1.norm_lt_one
  have hin : ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → 1 - S 1 1 * Γ ≠ 0 ∧ ‖terminate S Γ‖ < 1 := fun Γ h =>
    ⟨one_sub_mul_ne_zero hS1 h, hSin Γ h⟩
  have hout : ∀ Γ : ℂ, ‖Γ‖ ≤ 1 → 1 - (S.submatrix Fin.rev Fin.rev) 1 1 * Γ ≠ 0 ∧
      ‖terminate (S.submatrix Fin.rev Fin.rev) Γ‖ < 1 := fun Γ h =>
    ⟨one_sub_mul_ne_zero hS0 h, hSout Γ h⟩
  have l1 : 1 - A 1 1 * S 0 0 ≠ 0 := one_sub_mul_ne_zero hA1 hS0.le
  -- `A ⋆ S` and its reverse both map passive terminations into the open unit disk
  have hAS := terminate_star_maps (p := fun Γ => ‖Γ‖ ≤ 1) (m := fun Γ => ‖Γ‖ < 1)
    (r := fun Γ => ‖Γ‖ < 1) l1 hin fun Γ h =>
      ⟨(hA.1 Γ h.le).1, (hA.1 Γ h.le).2.2 h⟩
  have hSA := terminate_star_maps (p := fun Γ => ‖Γ‖ ≤ 1) (m := fun Γ => ‖Γ‖ ≤ 1)
    (r := fun Γ => ‖Γ‖ < 1) (A := S.submatrix Fin.rev Fin.rev) (B := A.submatrix Fin.rev Fin.rev)
    (one_sub_mul_ne_zero hS0 hA1.le) (fun Γ h => ⟨(hA.2 Γ h).1, (hA.2 Γ h).2.1⟩) hout
  have h00 := (hSA 0 (by simp)).2
  rw [terminate_zero] at h00
  have h11 : ‖TwoPort.star A S 1 1‖ < 1 := by
    rw [← submatrix_rev_star] at h00
    exact h00
  have l2 : 1 - TwoPort.star A S 1 1 * B 0 0 ≠ 0 := one_sub_mul_ne_zero h11 hB0.le
  refine ⟨⟨l1, l2⟩, fun Γ hΓ => ⟨?_, ?_⟩⟩
  · exact (terminate_star_maps (p := fun Γ => ‖Γ‖ ≤ 1) (m := fun Γ => ‖Γ‖ ≤ 1)
      (r := fun Γ => ‖Γ‖ < 1) l2 (fun Γ h => ⟨(hB.1 Γ h).1, (hB.1 Γ h).2.1⟩) hAS Γ hΓ).2
  · rw [submatrix_rev_star, submatrix_rev_star]
    exact (terminate_star_maps (p := fun Γ => ‖Γ‖ ≤ 1) (m := fun Γ => ‖Γ‖ < 1)
      (r := fun Γ => ‖Γ‖ < 1) (one_sub_mul_ne_zero hB0 h00.le) hSA
      (fun Γ h => ⟨(hB.2 Γ h.le).1, (hB.2 Γ h.le).2.2 h⟩) Γ hΓ).2

/-! ### Example -/

/-- A synthetic unilateral amplifier (`S₁₂ = 0`, any forward gain `s₂₁`) with `|S₁₁|, |S₂₂| ≤ 1/2`,
between a series impedance `Z₁` at its input and a shunt admittance `Y` followed by a series
impedance `Z₂` at its output, all with nonnegative real part in a `50 Ω` reference: every passive
load gives `|Γ_in| < 1` and every passive source gives `|Γ_out| < 1`. -/
private example {s₁₁ s₂₁ s₂₂ Z₁ Y Z₂ : ℂ} (h₁₁ : ‖s₁₁‖ ≤ 1 / 2) (h₂₂ : ‖s₂₂‖ ≤ 1 / 2)
    (h₁ : 0 ≤ Z₁.re) (hY : 0 ≤ Y.re) (h₂ : 0 ≤ Z₂.re) {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) :
    let E := TwoPort.star (TwoPort.star (ofABCD (50 : ℂ) !![1, Z₁; 0, 1]) !![s₁₁, 0; s₂₁, s₂₂])
      (TwoPort.star (ofABCD (50 : ℂ) !![1, 0; Y, 1]) (ofABCD (50 : ℂ) !![1, Z₂; 0, 1]))
    ‖terminate E Γ‖ < 1 ∧ ‖terminate (E.submatrix Fin.rev Fin.rev) Γ‖ < 1 := by
  intro E
  have hz : (50 : ℂ) ≠ 0 := by norm_num
  have hs (Z : ℂ) (h : 0 ≤ Z.re) : DiskPreserving (ofABCD (50 : ℂ) !![1, Z; 0, 1]) :=
    diskPreserving_ofABCD_series hz (by rw [Complex.div_ofNat_re]; positivity)
  have hY' : DiskPreserving (ofABCD (50 : ℂ) !![1, 0; Y, 1]) :=
    diskPreserving_ofABCD_shunt hz (by simpa [Complex.mul_re] using hY)
  refine (norm_terminate_embed_lt_one (fun Γ _ => ?_) (fun Γ _ => ?_)
    (hs Z₁ h₁) (hY'.star (hs Z₂ h₂))).2 Γ hΓ
  · simpa [terminate] using h₁₁.trans_lt (by norm_num)
  · simpa [terminate, Matrix.submatrix] using h₂₂.trans_lt (by norm_num)

end TwoPort

end Cslib.Electrical
