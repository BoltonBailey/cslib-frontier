/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.PolarEnclosure
public import CslibFrontier.Languages.Electrical.ScatteringInterpolation
public import CslibFrontier.Languages.Electrical.Touchstone
import CslibFrontier.Languages.Electrical.Mismatch

/-!
# Unconditional stability of a two-port from enclosed scattering data

A two-port with scattering matrix `S` is **unconditionally stable** at a frequency when every
passive termination of either port leaves a passive reflection at the other: `|Γ_in| ≤ 1` for
every load `|Γ_L| ≤ 1`, where `Γ_in = S₁₁ + S₁₂ S₂₁ Γ_L / (1 - S₂₂ Γ_L)`
(`Cslib.Electrical.TwoPort.terminate`), and `|Γ_out| ≤ 1` for every source `|Γ_S| ≤ 1`, where
`Γ_out` is the same map with the ports exchanged (`terminate (S.submatrix Fin.rev Fin.rev)`).
Edwards and Sinsky [EdwardsSinsky1992] characterize it by one factor at each port,

* `μ = (1 - |S₁₁|²) / (|S₂₂ - Δ conj S₁₁| + |S₁₂ S₂₁|)` (`Cslib.Electrical.TwoPort.mu`),
* `μ′ = (1 - |S₂₂|²) / (|S₁₁ - Δ conj S₂₂| + |S₁₂ S₂₁|)` (`Cslib.Electrical.TwoPort.muPrime`),

with `Δ = det S`. This file proves the direction used to certify stability, from the bound

`|Γ_in| ≤ (|S₁₁ - Δ conj S₂₂| + |S₁₂ S₂₁|) / (1 - |S₂₂|²)` for `|S₂₂| < 1` and `|Γ_L| ≤ 1`

(`Cslib.Electrical.TwoPort.norm_terminate_le`) and its mirror for `Γ_out`
(`Cslib.Electrical.TwoPort.norm_terminate_rev_le`): `μ > 1` gives `|S₁₁| < 1` (otherwise the
numerator of `μ` is at most `0`) and `|Γ_out| < 1` for every passive source, and `μ′ > 1` gives
`|S₂₂| < 1` and `|Γ_in| < 1` for every passive load. The two factors are checked separately;
nothing here uses the equivalence `μ > 1 ⇔ μ′ > 1` of the paper, nor the converse direction.

## Margins

`Cslib.Electrical.TwoPort.StableWithin q S` states `|S₁₁| < 1`, `|S₂₂| < 1` and `μ, μ′ ≥ 1 / q`
without the division, `|S₂₂ - Δ conj S₁₁| + |S₁₂ S₂₁| ≤ q (1 - |S₁₁|²)` and its mirror, so that it
also covers the case where a denominator of `μ` vanishes (there `μ = ∞`, while Lean's `μ` is
`0`). It gives `|Γ_in| ≤ q` and `|Γ_out| ≤ q` for every passive termination, and `μ, μ′ ≥ 1 / q`
when `S₁₂ S₂₁ ≠ 0`.

## Enclosed data

The entries of a measured matrix are known only up to an enclosure: a Touchstone point is exact in
`RI` and enclosed by the disks `Cslib.Electrical.maDisk` and `Cslib.Electrical.dbDisk` in `MA` and
`DB`. Each entry gets a rational box (`Cslib.Electrical.Touchstone.File.boxes`), and the boxes
are propagated through `Δ`, `S₂₂ - Δ conj S₁₁` and `S₁₂ S₂₁` by the box arithmetic of
`Cslib.ComplexBox`; the sum of two moduli is compared with the margin through squares, without
square roots.
`Cslib.Electrical.TwoPort.stabilityCheck q B` decides both inequalities on the boxes and is sound
for every matrix in them (`Cslib.Electrical.TwoPort.stableWithin_of_stabilityCheck`).

A failure is certified by a witness: `Cslib.Electrical.TwoPort.unstableLoad B Γ` checks, for a
Gaussian-rational load `|Γ| ≤ 1`, that `0 < |1 - S₂₂ Γ| < |S₁₁ - Δ Γ|` for every matrix in the
boxes, so that the terminated port reflects more than it receives, `|Γ_in| > 1`
(`Cslib.Electrical.TwoPort.lt_norm_terminate_of_unstableLoad`).

## Between the points

`μ > 1` is not a convex condition on `S`, so the argument of
`Cslib.Electrical.passive_riInterp` does not carry over. Instead, for the linear interpolation of
real and imaginary parts (`Cslib.Electrical.riInterp`), every entry on the segment between two
points lies in the hull of their boxes (`Cslib.ComplexBox.Mem.hull`), and the check on the hulls
gives the margin on the whole segment
(`Cslib.Electrical.TwoPort.stableWithin_riInterp_of_stabilityCheck`). The interpolation class is a
modelling assumption: a resonance narrower than the point spacing is not excluded by any finite
data.

## Main definitions

* `Cslib.Electrical.TwoPort.mu`, `Cslib.Electrical.TwoPort.muPrime`,
  `Cslib.Electrical.TwoPort.StableWithin`.
* `Cslib.Electrical.RatDisk.box`, `Cslib.Electrical.Touchstone.Format.box`,
  `Cslib.Electrical.Touchstone.File.boxes`.
* `Cslib.Electrical.TwoPort.marginOk`, `Cslib.Electrical.TwoPort.stabilityCheck`,
  `Cslib.Electrical.TwoPort.unstableLoad`.

## Main results

* `Cslib.Electrical.TwoPort.norm_terminate_le`, `Cslib.Electrical.TwoPort.norm_terminate_rev_le`:
  the bounds on `Γ_in` and `Γ_out` for passive terminations.
* `Cslib.Electrical.TwoPort.norm_terminate_rev_lt_one_of_one_lt_mu`,
  `Cslib.Electrical.TwoPort.norm_terminate_lt_one_of_one_lt_muPrime`: `μ > 1` and `μ′ > 1`.
* `Cslib.Electrical.TwoPort.StableWithin.norm_terminate_le`,
  `Cslib.Electrical.TwoPort.StableWithin.norm_terminate_rev_le`,
  `Cslib.Electrical.TwoPort.StableWithin.inv_le_mu`.
* `Cslib.Electrical.Touchstone.File.memMatrix_boxes`: the boxes enclose the file's matrices.
* `Cslib.Electrical.TwoPort.stableWithin_of_stabilityCheck`,
  `Cslib.Electrical.TwoPort.stableWithin_riInterp_of_stabilityCheck`,
  `Cslib.Electrical.TwoPort.lt_norm_terminate_of_unstableLoad`.

Clients on constructed `DB` files, one passing at its points and on its segments and one failing
with a witness load, are in the test module `CslibFrontierTests.Touchstone`.

## References

* [EdwardsSinsky1992]: the factors `μ` and `μ′` and the criterion. The bounds on `Γ_in` and
  `Γ_out` are proved here from the Möbius form of `terminate`, not taken from the paper.
-/

public section

open Complex ComplexConjugate Matrix
open Cslib.LinearAlgebra (toComplex toComplex_apply normSq_toComplex)

namespace Cslib.Electrical

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

namespace TwoPort

/-! ### The reflection bounds over `ℂ` -/

/-- `|Γ - conj c| ≤ |1 - c Γ|` on the closed unit disks. -/
private theorem norm_sub_conj_le {c Γ : ℂ} (hc : ‖c‖ ≤ 1) (hΓ : ‖Γ‖ ≤ 1) :
    ‖Γ - conj c‖ ≤ ‖1 - c * Γ‖ := by
  have e := sq_norm_one_sub_mul_sub Γ c
  rw [mul_comm Γ c] at e
  have h0 : 0 ≤ (1 - ‖Γ‖ ^ 2) * (1 - ‖c‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg Γ]) (by nlinarith [norm_nonneg c])
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The Möbius map `Γ ↦ a + b Γ / (1 - c Γ)` sends the closed unit disk into the disk of radius
`(|a - (a c - b) conj c| + |b|) / (1 - |c|²)` about `0`, for `|c| < 1`. -/
private theorem norm_mobius_le {a b c Γ : ℂ} (hc : ‖c‖ < 1) (hΓ : ‖Γ‖ ≤ 1) :
    ‖a + b * Γ / (1 - c * Γ)‖ ≤ (‖a - (a * c - b) * conj c‖ + ‖b‖) / (1 - ‖c‖ ^ 2) := by
  have hd : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hden : (1 : ℂ) - c * Γ ≠ 0 := by
    intro h
    have : ‖c * Γ‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg c, norm_nonneg Γ]
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have hdn : 0 < ‖(1 : ℂ) - c * Γ‖ := norm_pos_iff.2 hden
  set d : ℂ := 1 - c * conj c with hdd
  have hdr : d = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdd, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hd0 : d ≠ 0 := by
    rw [hdr]
    exact_mod_cast hd.ne'
  have hnd : ‖d‖ = 1 - ‖c‖ ^ 2 := by rw [hdr, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have key : a + b * Γ / (1 - c * Γ) =
      (a - (a * c - b) * conj c) / d + b * (Γ - conj c) / ((1 - c * Γ) * d) := by
    rw [div_add_div _ _ hd0 (mul_ne_zero hden hd0),
      eq_div_iff (mul_ne_zero hd0 (mul_ne_zero hden hd0)), add_mul,
      show b * Γ / (1 - c * Γ) * (d * ((1 - c * Γ) * d)) = b * Γ * (d * d) by
        rw [div_mul_eq_mul_div, div_eq_iff hden]
        ring]
    rw [hdd]
    ring
  have e2 : ‖b * (Γ - conj c) / ((1 - c * Γ) * d)‖ ≤ ‖b‖ / (1 - ‖c‖ ^ 2) := by
    rw [norm_div, norm_mul b, norm_mul (1 - c * Γ) d, hnd,
      div_le_div_iff₀ (mul_pos hdn hd) hd]
    have := mul_le_mul_of_nonneg_left (norm_sub_conj_le hc.le hΓ) (norm_nonneg b)
    nlinarith [mul_le_mul_of_nonneg_right this hd.le]
  rw [key, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ e2)
  rw [norm_div, hnd]

/-- **The input-reflection bound.** For `|S₂₂| < 1` and every passive load `|Γ| ≤ 1`,
`|Γ_in| ≤ (|S₁₁ - Δ conj S₂₂| + |S₁₂ S₂₁|) / (1 - |S₂₂|²)`, with `Δ = det S`. -/
theorem norm_terminate_le (S : Matrix (Fin 2) (Fin 2) ℂ) (h : ‖S 1 1‖ < 1) {Γ : ℂ}
    (hΓ : ‖Γ‖ ≤ 1) :
    ‖terminate S Γ‖ ≤
      (‖S 0 0 - S.det * conj (S 1 1)‖ + ‖S 0 1 * S 1 0‖) / (1 - ‖S 1 1‖ ^ 2) := by
  rw [det_fin_two]
  exact norm_mobius_le h hΓ

/-- **The output-reflection bound.** For `|S₁₁| < 1` and every passive source `|Γ| ≤ 1`, the
reflection `Γ_out` of port 2 (the ports exchanged) has
`|Γ_out| ≤ (|S₂₂ - Δ conj S₁₁| + |S₁₂ S₂₁|) / (1 - |S₁₁|²)`. -/
theorem norm_terminate_rev_le (S : Matrix (Fin 2) (Fin 2) ℂ) (h : ‖S 0 0‖ < 1) {Γ : ℂ}
    (hΓ : ‖Γ‖ ≤ 1) :
    ‖terminate (S.submatrix Fin.rev Fin.rev) Γ‖ ≤
      (‖S 1 1 - S.det * conj (S 0 0)‖ + ‖S 0 1 * S 1 0‖) / (1 - ‖S 0 0‖ ^ 2) := by
  have e : S.det = S 1 1 * S 0 0 - S 1 0 * S 0 1 := by rw [det_fin_two]; ring
  rw [e, mul_comm (S 0 1)]
  exact norm_mobius_le (a := S 1 1) (b := S 1 0 * S 0 1) h hΓ

/-! ### The Edwards–Sinsky factors -/

/-- The **Edwards–Sinsky factor** `μ = (1 - |S₁₁|²) / (|S₂₂ - Δ conj S₁₁| + |S₁₂ S₂₁|)`, with
`Δ = det S` [EdwardsSinsky1992]. -/
@[expose] noncomputable def mu (S : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 - ‖S 0 0‖ ^ 2) / (‖S 1 1 - S.det * conj (S 0 0)‖ + ‖S 0 1 * S 1 0‖)

/-- The **Edwards–Sinsky factor** `μ′ = (1 - |S₂₂|²) / (|S₁₁ - Δ conj S₂₂| + |S₁₂ S₂₁|)`, `μ` with
the ports exchanged [EdwardsSinsky1992]. -/
@[expose] noncomputable def muPrime (S : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 - ‖S 1 1‖ ^ 2) / (‖S 0 0 - S.det * conj (S 1 1)‖ + ‖S 0 1 * S 1 0‖)

/-- `1 < (1 - |c|²) / n` with `n ≥ 0` forces `|c| < 1`: otherwise the numerator is at most `0`. -/
private theorem norm_lt_one_of_one_lt_div {c : ℂ} {n : ℝ} (hn : 0 ≤ n)
    (h : 1 < (1 - ‖c‖ ^ 2) / n) : ‖c‖ < 1 := by
  by_contra hc
  have hL : 1 - ‖c‖ ^ 2 ≤ 0 := by nlinarith [not_lt.1 hc]
  linarith [div_nonpos_of_nonpos_of_nonneg hL hn]

/-- From `x / y ≤ L / (n + m)` and `1 < L / (n + m)`: the bound is below `1`. -/
private theorem div_lt_one_of_one_lt {x n m L : ℝ} (hL : 0 < L) (hx : x ≤ (n + m) / L)
    (h : 1 < L / (n + m)) : x < 1 := by
  have hnm : 0 < n + m := by
    by_contra hneg
    rcases (not_lt.1 hneg).lt_or_eq with hlt | heq
    · linarith [div_neg_of_pos_of_neg hL hlt]
    · rw [heq, div_zero] at h
      linarith
  exact hx.trans_lt ((div_lt_one hL).2 (by rwa [lt_div_iff₀ hnm, one_mul] at h))

/-- **`μ > 1` bounds the output reflection**: `μ > 1` gives `|S₁₁| < 1` and `|Γ_out| < 1` for
every passive source. -/
theorem norm_terminate_rev_lt_one_of_one_lt_mu (S : Matrix (Fin 2) (Fin 2) ℂ) (hμ : 1 < mu S)
    {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) :
    ‖S 0 0‖ < 1 ∧ ‖terminate (S.submatrix Fin.rev Fin.rev) Γ‖ < 1 := by
  have h : ‖S 0 0‖ < 1 := norm_lt_one_of_one_lt_div (by positivity) hμ
  exact ⟨h, div_lt_one_of_one_lt (by nlinarith [norm_nonneg (S 0 0)])
    (norm_terminate_rev_le S h hΓ) hμ⟩

/-- **`μ′ > 1` bounds the input reflection**: `μ′ > 1` gives `|S₂₂| < 1` and `|Γ_in| < 1` for
every passive load. -/
theorem norm_terminate_lt_one_of_one_lt_muPrime (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hμ : 1 < muPrime S) {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) : ‖S 1 1‖ < 1 ∧ ‖terminate S Γ‖ < 1 := by
  have h : ‖S 1 1‖ < 1 := norm_lt_one_of_one_lt_div (by positivity) hμ
  exact ⟨h, div_lt_one_of_one_lt (by nlinarith [norm_nonneg (S 1 1)])
    (norm_terminate_le S h hΓ) hμ⟩

/-- **Unconditional stability with margin `q`**: `|S₁₁| < 1`, `|S₂₂| < 1`, and `μ ≥ 1 / q` and
`μ′ ≥ 1 / q` written without the division. -/
structure StableWithin (q : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- `|S₁₁| < 1`. -/
  norm_s11_lt : ‖S 0 0‖ < 1
  /-- `|S₂₂| < 1`. -/
  norm_s22_lt : ‖S 1 1‖ < 1
  /-- `μ ≥ 1 / q`. -/
  mu_le : ‖S 1 1 - S.det * conj (S 0 0)‖ + ‖S 0 1 * S 1 0‖ ≤ q * (1 - ‖S 0 0‖ ^ 2)
  /-- `μ′ ≥ 1 / q`. -/
  muPrime_le : ‖S 0 0 - S.det * conj (S 1 1)‖ + ‖S 0 1 * S 1 0‖ ≤ q * (1 - ‖S 1 1‖ ^ 2)

namespace StableWithin

variable {q : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The input reflection under a passive load** is at most `q`. -/
theorem norm_terminate_le (h : StableWithin q S) {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) :
    ‖terminate S Γ‖ ≤ q := by
  have hd : 0 < 1 - ‖S 1 1‖ ^ 2 := by nlinarith [norm_nonneg (S 1 1), h.norm_s22_lt]
  exact (TwoPort.norm_terminate_le S h.norm_s22_lt hΓ).trans ((div_le_iff₀ hd).2 h.muPrime_le)

/-- **The output reflection under a passive source** is at most `q`. -/
theorem norm_terminate_rev_le (h : StableWithin q S) {Γ : ℂ} (hΓ : ‖Γ‖ ≤ 1) :
    ‖terminate (S.submatrix Fin.rev Fin.rev) Γ‖ ≤ q := by
  have hd : 0 < 1 - ‖S 0 0‖ ^ 2 := by nlinarith [norm_nonneg (S 0 0), h.norm_s11_lt]
  exact (TwoPort.norm_terminate_rev_le S h.norm_s11_lt hΓ).trans ((div_le_iff₀ hd).2 h.mu_le)

/-- **Both factors are at least `1 / q`** when `S₁₂ S₂₁ ≠ 0` (so the denominators, and then
`q`, are positive). -/
theorem inv_le_mu (h : StableWithin q S) (hb : S 0 1 * S 1 0 ≠ 0) :
    q⁻¹ ≤ mu S ∧ q⁻¹ ≤ muPrime S := by
  have hb' : 0 < ‖S 0 1 * S 1 0‖ := norm_pos_iff.2 hb
  have hL : 0 < 1 - ‖S 0 0‖ ^ 2 := by nlinarith [norm_nonneg (S 0 0), h.norm_s11_lt]
  have hq : 0 < q := by
    by_contra hneg
    nlinarith [h.mu_le, norm_nonneg (S 1 1 - S.det * conj (S 0 0)), not_lt.1 hneg]
  constructor
  · rw [mu, le_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) hb'), inv_mul_le_iff₀ hq]
    exact h.mu_le
  · rw [muPrime, le_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) hb'),
      inv_mul_le_iff₀ hq]
    exact h.muPrime_le

end StableWithin

end TwoPort

/-! ### Boxes of enclosed data -/

/-- The box `[Re c - r, Re c + r] + i [Im c - r, Im c + r]` around a disk. -/
@[expose] def RatDisk.box (E : RatDisk) : ComplexBox :=
  ⟨E.center.re - E.radius, E.center.re + E.radius, E.center.im - E.radius,
    E.center.im + E.radius⟩

/-- **The box contains the disk.** -/
theorem RatDisk.Contains.mem_box {E : RatDisk} {z : ℂ} (h : E.Contains z) : E.box.Mem z := by
  have hre : |z.re - E.center.re| ≤ E.radius := by
    simpa [toComplex_apply] using
      (abs_re_le_norm (z - toComplex E.center)).trans (RatDisk.contains_iff.1 h)
  have him : |z.im - E.center.im| ≤ E.radius := by
    simpa [toComplex_apply] using
      (abs_im_le_norm (z - toComplex E.center)).trans (RatDisk.contains_iff.1 h)
  rw [abs_le] at hre him
  simp only [ComplexBox.Mem, RatDisk.box, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

namespace Touchstone

/-- The box of a data pair `(a, b)` at precision `p`: the point `a + b i` for `RI`, and the box
of `maDisk` or `dbDisk` for `MA` and `DB`. -/
@[expose] def Format.box (p : Precision) : Format → ℚ → ℚ → ComplexBox
  | .ri, a, b => ⟨a, a, b, b⟩
  | .ma, a, b => (maDisk p a b).box
  | .db, a, b => (dbDisk p a b).box

/-- **The box contains the exact value** of the pair. -/
theorem Format.mem_box (p : Precision) (f : Format) (a b : ℚ) :
    (f.box p a b).Mem (f.value a b) := by
  cases f with
  | ri => simp [Format.box, Format.value, ComplexBox.Mem]
  | ma => exact (maDisk_contains p a b).mem_box
  | db => exact (dbDisk_contains p a b).mem_box

/-- The boxes of the entries of point `k` of a file, at precision `p`. -/
@[expose] def File.boxes (p : Precision) (F : File) (k : ℕ) :
    Matrix (Fin F.ports) (Fin F.ports) ComplexBox :=
  Matrix.of fun i j =>
    let q := (F.points.getD k ⟨0, []⟩).pair F.ports i j
    F.format.box p q.1 q.2

/-- **The boxes enclose the scattering matrix** of every point. -/
theorem File.memMatrix_boxes (p : Precision) (F : File) (k : ℕ) :
    ComplexBox.MemMatrix (F.boxes p k) (F.sParam k) :=
  fun _ _ => Format.mem_box p _ _ _

end Touchstone

namespace TwoPort

/-! ### The checks on boxes -/

/-- `x + y ≤ m` from `x² ≤ e`, `y² ≤ p` and `2 √(e p) ≤ m² - e - p`, the last decided without
square roots as `0 ≤ m² - e - p` and `4 e p ≤ (m² - e - p)²`. -/
private theorem add_le_of_sq {x y e p m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxe : x ^ 2 ≤ e)
    (hyp : y ^ 2 ≤ p) (hm : 0 ≤ m) (hR : 0 ≤ m ^ 2 - e - p)
    (h4 : 4 * e * p ≤ (m ^ 2 - e - p) ^ 2) : x + y ≤ m := by
  have hxy : x ^ 2 * y ^ 2 ≤ e * p :=
    mul_le_mul hxe hyp (sq_nonneg y) ((sq_nonneg x).trans hxe)
  have h2 : 2 * x * y ≤ m ^ 2 - e - p :=
    (sq_le_sq₀ (by positivity) hR).1 (by nlinarith)
  exact (sq_le_sq₀ (by positivity) hm).1 (by nlinarith)

/-- The margin test of one port: with `m = q (1 - h)`, `0 < 1 - h`, `0 ≤ q`, `0 ≤ m² - e - p`
and `4 e p ≤ (m² - e - p)²`. -/
@[expose] def marginOk (q h e p : ℚ) : Bool :=
  decide (0 < 1 - h) && decide (0 ≤ q) && decide (0 ≤ (q * (1 - h)) ^ 2 - e - p) &&
    decide (4 * e * p ≤ ((q * (1 - h)) ^ 2 - e - p) ^ 2)

/-- **The stability check with margin `q`** on a matrix of boxes: with `D` the box of
`Δ = S₁₁ S₂₂ - S₁₂ S₂₁` and `P` that of `S₁₂ S₂₁`, it decides at each port `i` (the other being
`j`) that `1 - |S_ii|² > 0` and `|S_jj - Δ conj S_ii| + |S₁₂ S₂₁| ≤ q (1 - |S_ii|²)`, from the
upper bounds `normSqHi` on the squared moduli (`Cslib.Electrical.TwoPort.marginOk`), exactly
over `ℚ`. -/
@[expose] def stabilityCheck (q : ℚ) (B : Matrix (Fin 2) (Fin 2) ComplexBox) : Bool :=
  let D := B 0 0 * B 1 1 + -(B 0 1 * B 1 0)
  let p := (B 0 1 * B 1 0).normSqHi
  marginOk q (B 0 0).normSqHi (B 1 1 + -(D * (B 0 0).conj)).normSqHi p &&
    marginOk q (B 1 1).normSqHi (B 0 0 + -(D * (B 1 1).conj)).normSqHi p

/-- One port of `stabilityCheck`: the decided inequalities give the margin for every point of the
boxes. -/
private theorem port_sound {a c d p : ComplexBox} {x y δ b : ℂ} {q : ℚ} (hx : a.Mem x)
    (hy : c.Mem y) (hδ : d.Mem δ) (hb : p.Mem b)
    (h : marginOk q c.normSqHi (a + -(d * c.conj)).normSqHi p.normSqHi = true) :
    ‖y‖ < 1 ∧ ‖x - δ * conj y‖ + ‖b‖ ≤ q * (1 - ‖y‖ ^ 2) := by
  simp only [marginOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, hq⟩, hR⟩, h4⟩ := h
  have hy2 := hy.normSq_mem.2
  have hE := (hx.add (hδ.mul hy.conj).neg).normSq_mem.2
  rw [← sub_eq_add_neg] at hE
  have h1' : (0 : ℝ) < 1 - c.normSqHi := by exact_mod_cast h1
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hR' : (0 : ℝ) ≤ ((q * (1 - c.normSqHi)) ^ 2 - (a + -(d * c.conj)).normSqHi -
      p.normSqHi : ℚ) := by exact_mod_cast hR
  have h4' : ((4 * (a + -(d * c.conj)).normSqHi * p.normSqHi : ℚ) : ℝ) ≤
      (((q * (1 - c.normSqHi)) ^ 2 - (a + -(d * c.conj)).normSqHi - p.normSqHi) ^ 2 : ℚ) := by
    exact_mod_cast h4
  push_cast at hR' h4'
  have hsum := add_le_of_sq (norm_nonneg _) (norm_nonneg _) hE hb.normSq_mem.2
    (mul_nonneg hq' h1'.le) hR' h4'
  refine ⟨by nlinarith [norm_nonneg y], hsum.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hq'

/-- The box of `Δ` contains `det S`. -/
private theorem mem_det {B : Matrix (Fin 2) (Fin 2) ComplexBox} {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : ComplexBox.MemMatrix B S) : (B 0 0 * B 1 1 + -(B 0 1 * B 1 0)).Mem S.det := by
  rw [det_fin_two, sub_eq_add_neg]
  exact ((hS 0 0).mul (hS 1 1)).add ((hS 0 1).mul (hS 1 0)).neg

/-- **Soundness of the stability check**: every matrix in the boxes is unconditionally stable
with margin `q`. -/
theorem stableWithin_of_stabilityCheck {q : ℚ} {B : Matrix (Fin 2) (Fin 2) ComplexBox}
    (h : stabilityCheck q B = true) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : ComplexBox.MemMatrix B S) : StableWithin q S := by
  simp only [stabilityCheck, Bool.and_eq_true] at h
  have hP := (hS 0 1).mul (hS 1 0)
  obtain ⟨a1, a2⟩ := port_sound (hS 1 1) (hS 0 0) (mem_det hS) hP h.1
  obtain ⟨b1, b2⟩ := port_sound (hS 0 0) (hS 1 1) (mem_det hS) hP h.2
  exact ⟨a1, b1, a2, b2⟩

/-- **Between two points**: if the check passes on the hulls of the boxes of two points, every
real/imaginary linear interpolant between them is unconditionally stable with margin `q`. -/
theorem stableWithin_riInterp_of_stabilityCheck {q : ℚ}
    {B₀ B₁ : Matrix (Fin 2) (Fin 2) ComplexBox}
    (h : stabilityCheck q (Matrix.of fun i j => (B₀ i j).hull (B₁ i j)) = true)
    {S₀ S₁ : Matrix (Fin 2) (Fin 2) ℂ} (h₀ : ComplexBox.MemMatrix B₀ S₀)
    (h₁ : ComplexBox.MemMatrix B₁ S₁) {f₀ f₁ f : ℝ} (hf : f₀ < f₁) (hl : f₀ ≤ f) (hu : f ≤ f₁) :
    StableWithin q (riInterp f₀ f₁ S₀ S₁ f) := by
  have hd : 0 < f₁ - f₀ := sub_pos.2 hf
  have hτ0 : 0 ≤ (f - f₀) / (f₁ - f₀) := div_nonneg (by linarith) hd.le
  have hτ1 : (f - f₀) / (f₁ - f₀) ≤ 1 := (div_le_one hd).2 (by linarith)
  refine stableWithin_of_stabilityCheck h fun i j => ?_
  simp only [riInterp, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
  exact (h₀ i j).hull (h₁ i j) hτ0 hτ1

/-- **The witness check** for a Gaussian-rational load `Γ`: `|Γ| ≤ 1`, and on the boxes
`0 < |1 - S₂₂ Γ|² < |S₁₁ - Δ Γ|²`, by `normSqLo` and `normSqHi`. -/
@[expose] def unstableLoad (B : Matrix (Fin 2) (Fin 2) ComplexBox) (Γ : ℚi) : Bool :=
  let g := (RatDisk.mk Γ 0).box
  let D := B 0 0 * B 1 1 + -(B 0 1 * B 1 0)
  decide (QuadraticAlgebra.norm Γ ≤ 1) && decide (0 < (1 + -(B 1 1 * g)).normSqLo) &&
    decide ((1 + -(B 1 1 * g)).normSqHi < (B 0 0 + -(D * g)).normSqLo)

/-- **A witness of instability**: if `unstableLoad B Γ` holds, then for every matrix in the
boxes the passive load `Γ` gives an input reflection of modulus greater than `1`, since
`Γ_in = (S₁₁ - Δ Γ) / (1 - S₂₂ Γ)` and `0 < |1 - S₂₂ Γ| < |S₁₁ - Δ Γ|`. -/
theorem lt_norm_terminate_of_unstableLoad {B : Matrix (Fin 2) (Fin 2) ComplexBox} {Γ : ℚi}
    (h : unstableLoad B Γ = true) {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : ComplexBox.MemMatrix B S) :
    ‖toComplex Γ‖ ≤ 1 ∧ 1 < ‖terminate S (toComplex Γ)‖ := by
  simp only [unstableLoad, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h0⟩, h2⟩ := h
  have hg : (RatDisk.mk Γ 0).box.Mem (toComplex Γ) :=
    RatDisk.Contains.mem_box (RatDisk.contains_iff.2 (by simp))
  have hD := (ComplexBox.mem_one.add ((hS 1 1).mul hg).neg).normSq_mem
  have hN := ((hS 0 0).add ((mem_det hS).mul hg).neg).normSq_mem.1
  rw [← sub_eq_add_neg] at hD hN
  have h0' : (0 : ℝ) < (1 + -(B 1 1 * (RatDisk.mk Γ 0).box)).normSqLo := by exact_mod_cast h0
  have h2' : ((1 + -(B 1 1 * (RatDisk.mk Γ 0).box)).normSqHi : ℝ) <
      ((B 0 0 + -((B 0 0 * B 1 1 + -(B 0 1 * B 1 0)) * (RatDisk.mk Γ 0).box)).normSqLo : ℝ) := by
    exact_mod_cast h2
  have hne : 1 - S 1 1 * toComplex Γ ≠ 0 := fun he => by
    rw [he, norm_zero] at hD; nlinarith [hD.1]
  have hlt : ‖1 - S 1 1 * toComplex Γ‖ < ‖S 0 0 - S.det * toComplex Γ‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [hD.2])
  refine ⟨?_, ?_⟩
  · have h1' : ((QuadraticAlgebra.norm Γ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h1
    have : ‖toComplex Γ‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm, normSq_toComplex]; exact h1'
    nlinarith [norm_nonneg (toComplex Γ)]
  · have e : terminate S (toComplex Γ) =
        (S 0 0 - S.det * toComplex Γ) / (1 - S 1 1 * toComplex Γ) := by
      rw [eq_div_iff hne, terminate, det_fin_two, add_mul, div_mul_cancel₀ _ hne]
      ring
    rw [e, norm_div, one_lt_div (norm_pos_iff.2 hne)]
    exact hlt

end TwoPort

end Cslib.Electrical
