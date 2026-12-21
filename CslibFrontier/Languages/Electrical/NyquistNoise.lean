/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NoiseFloor

/-!
# Nyquist's theorem for a network: the thermal noise at a port is `4 k_B T Re Z`

A linear network of resistors and lossless elements, with the thermal noise of each resistor
modelled as an independent white current source `4 k_B T / R` in parallel with it
(`Cslib.Electrical.NoiseSource.thermal`, the model of `NoiseFloor`), has at a port `p` the
open-circuit noise density `Σ_k (4 k_B T / R_k) |H_k|²`, the port density
`Cslib.Electrical.portPSD` with `H_k` the transimpedance from the source of resistor `k` to the
port. This module proves that this sum is `4 k_B T Re Z_pp`, with `Z = Y⁻¹` the inverse of the
nodal admittance matrix: Nyquist's theorem in its network form, with the temperature common to all
resistors. With temperatures `T_k ∈ [T_lo, T_hi]` the density lies between `4 k_B T_lo Re Z_pp` and
`4 k_B T_hi Re Z_pp`.

## The nodal model

The network has the nodes `n` (ground excluded) and the resistors `m`. At the complex frequency
`s`, its nodal admittance matrix is `Y = A G Aᴴ + i B`: `A` is the `n × m` incidence matrix of the
resistors (column `k` is `e_a - e_b` for a resistor from node `a` to node `b`, or `e_a` for one to
ground), `G = diag (1 / R_k)` their conductances, and `i B` the admittance of the lossless
elements, with `B` Hermitian. For capacitors and inductors at `s = i ω`, `B` is the real symmetric
susceptance matrix (`ω C` and `-1 / (ω L)` stamps); a Hermitian `B` also covers lossless
nonreciprocal elements. A current source `J` across resistor `k` injects the node currents
`A e_k J`, so the node potentials are `Y⁻¹ A e_k J` and the transimpedance to node `p` is
`H_k = (Y⁻¹ A)_{p k}`. These are the modelling hypotheses of the statements, stated as
hypotheses on the matrix `Y` at the frequency considered and on the transfer functions `H`, as
`NoiseFloor` states the port density as a hypothesis on its clients. A port between two nodes
reduces to this form by taking one of them as the ground.

## The identity

The core is algebraic (`Cslib.Electrical.sum_mul_sq_norm_inv_mul_eq_re`): if
`Y = A G Aᴴ + i B` with `G = diag g` real and `B` Hermitian, and `Y` is invertible, then with
`M = Y⁻¹` and `N = M A`,

  `N G Nᴴ = M (Y + Yᴴ) Mᴴ / 2 = (Mᴴ + M) / 2`,

because `Y + Yᴴ = 2 A G Aᴴ`, `M Y = 1` and `Yᴴ Mᴴ = (M Y)ᴴ = 1`. Its diagonal entry `p` is
`Σ_k g_k |N_{p k}|² = Re M_{p p}`. The proof uses neither reciprocity (`Yᵀ = Y`) nor the signs of
the `g_k`; with `Yᵀ = Y`, `N_{p k}` is also the voltage across resistor `k` when a unit current is
driven into node `p`, and the identity says that `Re Z_pp` is the power that current dissipates in
the resistors.

## Main results

* `Cslib.Electrical.sum_mul_sq_norm_inv_mul_eq_re`: `Σ_k g_k |(Y⁻¹ A)_{p k}|² = Re (Y⁻¹)_{p p}`.
* `Cslib.Electrical.portPSD_thermal_mem_Icc`: the port density of thermal sources at temperatures
  in `[T_lo, T_hi]` lies between `4 k_B T_lo Re Z_pp` and `4 k_B T_hi Re Z_pp`.
* `Cslib.Electrical.portPSD_thermal_eq`: **Nyquist's theorem** for a network at one temperature,
  `portPSD = 4 k_B T Re Z_pp`.

## References

* [Nyquist1928]: the thermal noise of conductors, the source of the law `4 k_B T R`. Its title,
  journal, pages and DOI were checked against the Crossref record; its text was not read for this
  module, so no locator inside it is given. The network form proved here is the usual textbook
  statement; no textbook locator was checked, and the proof (the matrix identity above) is
  original.
-/

public section

open Complex Matrix

namespace Cslib.Electrical

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **The algebraic core of Nyquist's theorem for a network.** If `Y = A G Aᴴ + i B` with
`G = diag g` real and `B` Hermitian, and `Y` is invertible, then for every node `p`,
`Σ_k g_k |(Y⁻¹ A)_{p k}|² = Re (Y⁻¹)_{p p}`. -/
theorem sum_mul_sq_norm_inv_mul_eq_re {Y B : Matrix n n ℂ} {A : Matrix n ι ℂ} {g : ι → ℝ}
    (hY : Y = A * diagonal (fun k => (g k : ℂ)) * Aᴴ + I • B) (hB : B.IsHermitian)
    (hdet : IsUnit Y.det) (p : n) :
    ∑ k, g k * ‖(Y⁻¹ * A) p k‖ ^ 2 = (Y⁻¹ p p).re := by
  set D : Matrix ι ι ℂ := diagonal fun k => (g k : ℂ)
  have hD : Dᴴ = D := by
    simp only [D, diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal]
  have hYH : Y + Yᴴ = (2 : ℂ) • (A * D * Aᴴ) := by
    rw [hY, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hD,
      hB.eq, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, ← Matrix.mul_assoc,
      neg_smul, two_smul]
    abel
  have hMY : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hdet
  have h1 : Y⁻¹ * (Y + Yᴴ) * Y⁻¹ᴴ = Y⁻¹ᴴ + Y⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, hMY, Matrix.one_mul, Matrix.mul_assoc Y⁻¹ Yᴴ,
      ← conjTranspose_mul, hMY, conjTranspose_one, Matrix.mul_one]
  have h2 : (2 : ℂ) • ((Y⁻¹ * A) * D * (Y⁻¹ * A)ᴴ) = Y⁻¹ᴴ + Y⁻¹ := by
    rw [← h1, hYH, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hs : ((Y⁻¹ * A) * D * (Y⁻¹ * A)ᴴ) p p = ((∑ k, g k * ‖(Y⁻¹ * A) p k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have he := congrArg Complex.re (congrFun (congrFun h2 p) p)
  rw [Matrix.smul_apply, hs, Matrix.add_apply, conjTranspose_apply] at he
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at he
  linarith

/-! ### Thermal noise at a port -/

/-- **The thermal noise at a port, at temperatures in `[T_lo, T_hi]`.** In a network with nodal
admittance matrix `Y = A diag (1 / R_k) Aᴴ + i B` at the point `s = 2 π i f` (resistors `R_k > 0`
with incidence `A`, lossless elements `i B` with `B` Hermitian), `Y` invertible, and transfer
functions `H_k` equal there to the transimpedances `(Y⁻¹ A)_{p k}` to the node `p`, the port density
of the thermal sources `4 k_B T_k / R_k` with `T_k ∈ [T_lo, T_hi]` lies between
`4 k_B T_lo Re Z_pp` and `4 k_B T_hi Re Z_pp`, with `Z = Y⁻¹`. -/
theorem portPSD_thermal_mem_Icc {m : ℕ} {Y B : Matrix n n ℂ} {A : Matrix n (Fin m) ℂ}
    {R : Fin m → ℚ} (hR : ∀ k, 0 < R k)
    (hY : Y = A * diagonal (fun k => ((((R k : ℝ))⁻¹ : ℝ) : ℂ)) * Aᴴ + I • B) (hB : B.IsHermitian)
    (hdet : IsUnit Y.det) (p : n) {f : ℝ} {H : Fin m → ℂ → ℂ}
    (hH : ∀ k, H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (Y⁻¹ * A) p k) {T : Fin m → ℝ}
    {tLo tHi : ℝ} (hT : ∀ k, T k ∈ Set.Icc tLo tHi) :
    portPSD H (fun k _ => (NoiseSource.thermal (R k)).psd (T k) 0) f ∈
      Set.Icc (4 * boltzmann * tLo * (Y⁻¹ p p).re) (4 * boltzmann * tHi * (Y⁻¹ p p).re) := by
  have hc := sum_mul_sq_norm_inv_mul_eq_re (g := fun k => ((R k : ℝ))⁻¹) hY hB hdet p
  have hk : (0 : ℝ) ≤ 4 * boltzmann := by norm_num [boltzmann]
  simp only [portPSD, NoiseSource.psd, hH]
  rw [← hc, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · have : (0 : ℝ) ≤ ((R k : ℝ))⁻¹ := inv_nonneg.2 (by exact_mod_cast (hR k).le)
    calc 4 * (boltzmann : ℝ) * tLo * (((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2)
        = 4 * boltzmann * tLo * ((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2 := by ring
      _ ≤ 4 * boltzmann * T k * ((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2 := by
        gcongr; exact (hT k).1
      _ = 4 * boltzmann * T k / R k * ‖(Y⁻¹ * A) p k‖ ^ 2 := by ring
  · have : (0 : ℝ) ≤ ((R k : ℝ))⁻¹ := inv_nonneg.2 (by exact_mod_cast (hR k).le)
    calc 4 * (boltzmann : ℝ) * T k / R k * ‖(Y⁻¹ * A) p k‖ ^ 2
        = 4 * boltzmann * T k * ((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2 := by ring
      _ ≤ 4 * boltzmann * tHi * ((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2 := by
        gcongr; exact (hT k).2
      _ = 4 * boltzmann * tHi * (((R k : ℝ))⁻¹ * ‖(Y⁻¹ * A) p k‖ ^ 2) := by ring

/-- **Nyquist's theorem for a network.** Under the hypotheses of `portPSD_thermal_mem_Icc`, with
all resistors at the temperature `T`, the port density of their thermal sources is
`4 k_B T Re Z_pp`. -/
theorem portPSD_thermal_eq {m : ℕ} {Y B : Matrix n n ℂ} {A : Matrix n (Fin m) ℂ}
    {R : Fin m → ℚ} (hR : ∀ k, 0 < R k)
    (hY : Y = A * diagonal (fun k => ((((R k : ℝ))⁻¹ : ℝ) : ℂ)) * Aᴴ + I • B) (hB : B.IsHermitian)
    (hdet : IsUnit Y.det) (p : n) {f : ℝ} {H : Fin m → ℂ → ℂ}
    (hH : ∀ k, H k (((2 * Real.pi * f : ℝ) : ℂ) * I) = (Y⁻¹ * A) p k) (T : ℝ) :
    portPSD H (fun k _ => (NoiseSource.thermal (R k)).psd T 0) f =
      4 * boltzmann * T * (Y⁻¹ p p).re :=
  have h := portPSD_thermal_mem_Icc hR hY hB hdet p hH (T := fun _ => T) fun _ => ⟨le_rfl, le_rfl⟩
  le_antisymm h.2 h.1

/-! ### A synthetic client: two resistors and a capacitor

A resistor `R₁ = 1 kΩ` from the port node `0` to node `1`, and a resistor `R₂ = 10 kΩ` in parallel
with a capacitor `C = 1 nF` from node `1` to ground. At `s = i ω` the nodal admittance matrix is
`[[g₁, -g₁], [-g₁, g₁ + g₂ + s C]]`, so `Z₀₀ = R₁ + R₂ / (1 + s R₂ C)` and
`Re Z₀₀ = R₁ + R₂ / (1 + (ω R₂ C)²)`. The values are assumptions of this example. -/

/-- The resistances `R₁`, `R₂`. -/
private def rcR : Fin 2 → ℚ := ![1000, 10000]

/-- The incidence of the resistors: `R₁` from node `0` to node `1`, `R₂` from node `1` to
ground. -/
private def rcA : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 1]

/-- The nodal admittance matrix at `s`. -/
private noncomputable def rcY (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 1000, -1 / 1000; -1 / 1000, 11 / 10000 + s / 10 ^ 9]

/-- **The per-resistor noise sum of the example is `4 k_B T Re Z₀₀`**, with
`Re Z₀₀ = R₁ + R₂ / (1 + (2 π f R₂ C)²)`. -/
private example (T f : ℝ) :
    portPSD (fun k s => ((rcY s)⁻¹ * rcA) 0 k)
        (fun k _ => (NoiseSource.thermal (rcR k)).psd T 0) f =
      4 * boltzmann * T * (1000 + 10000 / (1 + (2 * Real.pi * f / 10 ^ 5) ^ 2)) := by
  set x : ℝ := 2 * Real.pi * f / 10 ^ 5
  have hs : (((2 * Real.pi * f : ℝ) : ℂ) * I) = ((x * 10 ^ 5 : ℝ) : ℂ) * I := by
    congr 2
    simp only [x]
    ring
  have hB : (!![0, 0; 0, ((x / 10 ^ 4 : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]
  have hY : rcY (((x * 10 ^ 5 : ℝ) : ℂ) * I) =
      rcA * diagonal (fun k => ((((rcR k : ℝ))⁻¹ : ℝ) : ℂ)) * rcAᴴ +
        I • !![0, 0; 0, ((x / 10 ^ 4 : ℝ) : ℂ)] := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    all_goals norm_num [rcY, rcA, rcR]
    ring
  have hdet : (rcY (((x * 10 ^ 5 : ℝ) : ℂ) * I)).det = (((1 : ℝ) : ℂ) + (x : ℂ) * I) / 10 ^ 7 := by
    rw [rcY, Matrix.det_fin_two_of]
    push_cast
    ring
  have h1 : ((1 : ℝ) : ℂ) + (x : ℂ) * I ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have hZ : (rcY (((x * 10 ^ 5 : ℝ) : ℂ) * I))⁻¹ 0 0 =
      ((1000 : ℝ) : ℂ) * ((((11 : ℝ) : ℂ) + (x : ℂ) * I) / (((1 : ℝ) : ℂ) + (x : ℂ) * I)) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two, hdet]
    simp only [rcY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp
    push_cast
    ring
  have hre : ((rcY (((x * 10 ^ 5 : ℝ) : ℂ) * I))⁻¹ 0 0).re = 1000 + 10000 / (1 + x ^ 2) := by
    rw [hZ, Complex.re_ofReal_mul, Complex.div_re, Complex.normSq_add_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
    field_simp
    ring
  have hdet' : IsUnit (rcY (((x * 10 ^ 5 : ℝ) : ℂ) * I)).det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.2 (div_ne_zero h1 (by norm_num))
  rw [portPSD_thermal_eq (fun k => by fin_cases k <;> norm_num [rcR]) hY hB hdet' 0
    (fun k => by rw [hs]) T, hre]

end Cslib.Electrical
