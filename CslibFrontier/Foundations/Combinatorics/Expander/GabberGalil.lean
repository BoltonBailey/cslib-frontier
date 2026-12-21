/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Shear
public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ZModProd

/-!
# The unit-shear Gabber–Galil `8`-regular expander on `ZMod n × ZMod n`

The four affine unit-shear moves `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`,
`(x, y) ↦ (x, y + x)`, and `(x, y) ↦ (x, y + x + 1)` of `ZMod n × ZMod n` and their inverses form
the `8`-regular undirected multigraph `gabberGalil n`. This graph is the undirected symmetrization
of the unit-shear bipartite affine generators of [Gabber and Galil][GabberGalil1981] (building on
[Margulis][Margulis1973]; note that [Hoory, Linial, and Wigderson, Section 8, Construction 8.1,
p. 503][HooryLinialWigderson2006] instead presents the factor-`2` shear variant
`(x + 2 y, y)` and `(x, 2 x + y)` with translations, analyzed via [Jimbo and
Maruoka][JimboMaruoka1987]).

Unlike `Cslib.RotationMap.shearTranslation` (which separates the unit translations from the shears
and proves a one-sided bound `λ₂ ≤ 1 - 1 / 4096`), combining each shear with its translated copy
yields an explicit **two-sided** spectral bound directly on the `8`-regular non-lazy graph,
uniformly for every `n ≥ 1`: every nontrivial eigenvalue has absolute value at most `23 / 24`
(`spectralExpansion_gabberGalil_le`, spectral gap at least `1 / 24`).

The explicit `23 / 24` bound and its five-value continuous torus edge-weight proof below are
original to this module (distinct from the sharper `(5 √2) / 8` bound in Theorem 8.2 and
Section 8.2 of [Hoory, Linial, and Wigderson][HooryLinialWigderson2006]—citing
[Gabber and Galil][GabberGalil1981] and [Jimbo and Maruoka][JimboMaruoka1987]—which applies to the
factor-`2` shear variant, while [Gabber and Galil][GabberGalil1981] analyzed unit-shear bipartite
expanders):

1. For each frequency `ξ`, pairing `(x + y, y)` with `(x + y + 1, y)` multiplies `dftProd f` at the
   dual-sheared frequency `(ξ.1, ξ.2 - ξ.1)` by `1 + stdAddChar ξ.1`, of modulus
   `2 cos (π · torusDist (ξ.1 / n))`, and symmetrically for the other direction and inverses.
2. Applying weighted AM–GM `2 a b ≤ w a² + w⁻¹ b²` with a five-value rational weight
   `edgeWeight ∈ {2/3, 5/6, 1, 6/5, 3/2}` satisfying `edgeWeight u v = (edgeWeight v u)⁻¹` bounds
   every nonzero frequency's total coefficient `torusWeight` by `23 / 3`:
   * on the wrap-around region `2 x + y ≥ 1` (`0 ≤ y ≤ x ≤ 1 / 2`),
     `cos (π x) + cos (π y) ≤ cos (π x) + 1 - 2 cos² (π x) ≤ 9 / 8` and `w ≤ 3 / 2` give
     `6 · (9 / 8) = 27 / 4 < 23 / 3`;
   * on the interior `2 x + y < 1`, the maximum coordinate increases along `x + y`, giving at most
     `2 (5 / 6 + 5 / 6) + 2 (1 + 1) = 22 / 3` when `y = 0`,
     `2 (1 + 2 / 3) + 2 (3 / 2 + 2 / 3) = 23 / 3` when `0 < y < x`, and
     `4 (6 / 5 + 2 / 3) = 112 / 15 < 23 / 3` when `0 < y = x`.
3. Complex Plancherel (`ZMod.sum_conj_mul_dftProd`) gives
   `‖∑ v, conj (f v) · A f v‖ ≤ (23 / 3) ∑ v, ‖f v‖²` for every complex mean-zero `f`
   (`norm_sum_conj_mul_gabberGalil_le`), whence `(gabberGalil n).spectralExpansion ≤ 23 / 24` by
   `spectralExpansion_le_of_abs_expect_mul_walk_le` and a uniform Poincaré inequality with constant
   `3` (`sum_norm_sq_le_gabberGalil`).

## Main definitions

* `Cslib.RotationMap.gabberGalilMove`: the four unit-shear affine generators on `ZMod n × ZMod n`.
* `Cslib.RotationMap.gabberGalil`: the `8`-regular unit-shear Gabber–Galil multigraph on
  `ZMod n × ZMod n`.

## Main results

* `Cslib.RotationMap.norm_sum_conj_mul_gabberGalil_le`: original explicit complex quadratic-form
  bound `‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2`
  for mean-zero `f`.
* `Cslib.RotationMap.spectralExpansion_gabberGalil_le`: original explicit two-sided non-lazy
  spectral expansion bound `(gabberGalil n).spectralExpansion ≤ 23 / 24` for every `n ≥ 1`.
* `Cslib.RotationMap.sum_norm_sq_le_gabberGalil`: uniform Poincaré inequality
  `∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` for mean-zero `f`.

## References

* [G. A. Margulis, *Explicit constructions of concentrators*][Margulis1973]
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981]
* [S. Jimbo, A. Maruoka, *Expanders obtained from affine transformations*][JimboMaruoka1987]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006], Section 8, Construction 8.1 & Theorem 8.2, pp. 503–508
  (factor-`2` shear variant)
-/

public section

namespace Cslib.RotationMap

open Finset ComplexConjugate

/-! ### The unit-shear Gabber–Galil generators and `8`-regular rotation map -/

/-- The four unit-shear affine generators `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`,
`(x, y) ↦ (x, y + x)`, and `(x, y) ↦ (x, y + x + 1)` on `ZMod n × ZMod n`, forming the undirected
symmetrization of the unit-shear bipartite generators of [Gabber and Galil][GabberGalil1981]
(cf. the factor-`2` shear variant in [Hoory, Linial, and Wigderson, Section 8, Construction 8.1,
p. 503][HooryLinialWigderson2006]). -/
@[expose]
def gabberGalilMove (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  ![shearFst 1, (shearFst 1).trans (Equiv.addRight (1, 0)),
    shearSnd 1, (shearSnd 1).trans (Equiv.addRight (0, 1))]

/-- The `8`-regular undirected unit-shear Gabber–Galil multigraph on `ZMod n × ZMod n`, formed by
the four moves of `gabberGalilMove n` and their inverses. -/
@[expose]
def gabberGalil (n : ℕ) : RotationMap (ZMod n × ZMod n) (Fin 4 × Bool) :=
  ofPerms (gabberGalilMove n)

/-! ### Continuous torus distance and the `23 / 3` torus weight bound -/

section Torus

/-- Distance from `t : ℝ` to the nearest integer, taking values in `[0, 1 / 2]`. -/
private noncomputable def torusDist (t : ℝ) : ℝ := |t - round t|

private theorem torusDist_add_int (t : ℝ) (k : ℤ) : torusDist (t + k) = torusDist t := by
  simp only [torusDist, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

private theorem torusDist_neg (t : ℝ) : torusDist (-t) = torusDist t :=
  have hle (s : ℝ) : torusDist (-s) ≤ torusDist s := (round_le (-s) (-round s)).trans_eq <|
    by rw [Int.cast_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm, torusDist]
  le_antisymm (hle t) (by simpa only [neg_neg] using hle (-t))

private theorem torusDist_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : torusDist t = t := by
  rcases ht1.eq_or_lt with rfl | ht1
  · norm_num [torusDist]
  · simp [torusDist, round_eq_zero_iff.mpr ⟨by linarith, ht1⟩, abs_of_nonneg ht0]

private theorem cos_pi_mul_torusDist_nonneg (t : ℝ) : 0 ≤ Real.cos (Real.pi * torusDist t) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨le_trans (by linarith [Real.pi_pos]) (mul_nonneg Real.pi_pos.le (abs_nonneg _)),
     (mul_le_mul_of_nonneg_left (abs_sub_round t) Real.pi_pos.le).trans_eq (mul_one_div _ _)⟩

private theorem torusDist_eq_one_sub {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    torusDist t = 1 - t := by
  rw [← torusDist_neg, ← torusDist_add_int (-t) 1, Int.cast_one, show -t + 1 = 1 - t by ring]
  exact torusDist_eq_self (by linarith) (by linarith)

/-- Reciprocal-symmetric rational edge weight for weighted AM–GM on Fourier shear edges. -/
private noncomputable def edgeWeight (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  let M₁ := max (torusDist x₁) (torusDist y₁)
  let M₂ := max (torusDist x₂) (torusDist y₂)
  let m₁ := min (torusDist x₁) (torusDist y₁)
  let m₂ := min (torusDist x₂) (torusDist y₂)
  if M₁ < M₂ then 2 / 3
  else if M₂ < M₁ then 3 / 2
  else if m₁ = 0 ∧ 0 < m₂ then 5 / 6
  else if 0 < m₁ ∧ m₂ = 0 then 6 / 5
  else 1

private theorem edgeWeight_bounds (x₁ y₁ x₂ y₂ : ℝ) :
    0 < edgeWeight x₁ y₁ x₂ y₂ ∧ edgeWeight x₁ y₁ x₂ y₂ ≤ 3 / 2 := by
  dsimp only [edgeWeight]
  split_ifs <;> norm_num

private theorem edgeWeight_swap_endpoints (x₁ y₁ x₂ y₂ : ℝ) :
    edgeWeight x₂ y₂ x₁ y₁ = (edgeWeight x₁ y₁ x₂ y₂)⁻¹ := by
  dsimp only [edgeWeight]
  split_ifs <;> norm_num <;> first | linarith | simp_all

private theorem edgeWeight_swap_coords (x₁ y₁ x₂ y₂ : ℝ) :
    edgeWeight y₁ x₁ y₂ x₂ = edgeWeight x₁ y₁ x₂ y₂ := by
  simp only [edgeWeight, max_comm (torusDist y₁), max_comm (torusDist y₂),
    min_comm (torusDist y₁), min_comm (torusDist y₂)]

/-- Total weighted AM–GM coefficient at `(x, y) ∈ (ℝ / ℤ)²`. -/
private noncomputable def torusWeight (x y : ℝ) : ℝ :=
  2 * Real.cos (Real.pi * torusDist x) * (edgeWeight x y x (y - x) + edgeWeight x y x (y + x)) +
  2 * Real.cos (Real.pi * torusDist y) * (edgeWeight x y (x - y) y + edgeWeight x y (x + y) y)

private theorem torusWeight_swap (x y : ℝ) : torusWeight y x = torusWeight x y := by
  rw [torusWeight, torusWeight, add_comm]
  simp only [edgeWeight_swap_coords x y]

private theorem torusWeight_reduce (x y : ℝ) :
    torusWeight x y = torusWeight (torusDist x) (torusDist y) := by
  have hstep (a b : ℝ) : torusWeight a b = torusWeight (torusDist a) b := by
    nth_rw 1 [← sub_add_cancel a (round a)]
    rw [show torusWeight (a - round a + round a) b = torusWeight (a - round a) b by
      simp only [torusWeight, edgeWeight, sub_add_eq_sub_sub, sub_eq_add_neg _ ((round a : ℤ) : ℝ),
        ← Int.cast_neg, ← add_assoc, add_sub_right_comm _ ((round a : ℤ) : ℝ),
        add_right_comm _ ((round a : ℤ) : ℝ), torusDist_add_int], torusDist]
    rcases abs_cases (a - round a) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      simp only [h, torusWeight, edgeWeight, torusDist_neg, sub_neg_eq_add, ← sub_eq_add_neg,
        ← neg_add', neg_add_eq_sub, ← neg_sub (a - round a)]
    ring
  rw [hstep, torusWeight_swap, hstep, torusWeight_swap]

/-- **Continuous torus inequality**: `torusWeight x y ≤ 23 / 3` whenever `(x, y) ∉ ℤ²`. -/
private theorem torusWeight_le_twenty_three_thirds {x y : ℝ}
    (hne : torusDist x ≠ 0 ∨ torusDist y ≠ 0) :
    torusWeight x y ≤ 23 / 3 := by
  rw [torusWeight_reduce]
  wlog hyx : torusDist y ≤ torusDist x generalizing x y
  · exact torusWeight_swap _ _ ▸ this hne.symm (le_of_not_ge hyx)
  set a := torusDist x
  set b := torusDist y
  have ha1 : a ≤ 1 / 2 := abs_sub_round x
  have hb0 : 0 ≤ b := abs_nonneg _
  have ha0 : 0 < a := (hb0.trans hyx).lt_of_ne' fun h =>
    hne.elim (· h) (· (le_antisymm (hyx.trans h.le) hb0))
  have hda : torusDist a = a := torusDist_eq_self ha0.le ha1
  have hdb : torusDist b = b := torusDist_eq_self hb0 (hyx.trans ha1)
  rw [torusWeight, hda, hdb]
  rcases le_or_gt 1 (2 * a + b) with hlarge | hsmall
  · have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos] : Real.pi - 2 * (Real.pi * a) ≤ Real.pi * b)
    rw [Real.cos_pi_sub, Real.cos_two_mul] at hcos_le
    nlinarith [sq_nonneg (Real.cos (Real.pi * a) - 1 / 4), cos_pi_mul_torusDist_nonneg x,
      cos_pi_mul_torusDist_nonneg y, (edgeWeight_bounds a b a (b - a)).right,
      (edgeWeight_bounds a b a (b + a)).right, (edgeWeight_bounds a b (a - b) b).right,
      (edgeWeight_bounds a b (a + b) b).right]
  · have hdab : torusDist (a - b) = a - b := torusDist_eq_self (by linarith) (by linarith)
    simp only [edgeWeight, hda, hdb, ← neg_sub a b, torusDist_neg, hdab, add_comm b a,
      max_eq_left hyx, min_eq_right hyx, max_eq_left (by linarith : a - b ≤ a),
      min_eq_right (by linarith : a - b ≤ a), lt_irrefl, ↓reduceIte]
    rcases hb0.eq_or_lt with hb_eq | hb_pos
    · simp [← hb_eq, hda, ha0, ha0.not_gt]
      linarith [Real.cos_le_one (Real.pi * a)]
    · have hadd : a < torusDist (a + b) := (le_or_gt (a + b) (1 / 2)).elim
        (fun h => by linarith [torusDist_eq_self (by linarith) h])
        (fun h => by linarith [torusDist_eq_one_sub h.le (by linarith)])
      rcases hyx.eq_or_lt with hba | hba
      · simp [hba, ha0, ha0.le, hba ▸ hadd, (hba ▸ hadd).le]
        linarith [Real.cos_le_one (Real.pi * a)]
      · have hlt : max (a - b) b < a := max_lt (by linarith) hba
        simp [lt_max_of_lt_right hadd, lt_max_of_lt_left hadd, hlt, hlt.not_gt, hb_pos.ne',
          (sub_pos.mpr hba).ne']
        linarith [Real.cos_le_one (Real.pi * a), Real.cos_le_one (Real.pi * b)]

end Torus

/-! ### Discrete Fourier bound on `ZMod n × ZMod n` and spectral expansion -/

section Spectral

variable {n : ℕ} [NeZero n]

/-- Embedding `a : ZMod n` into `ℝ / ℤ` as `a.val / n`. -/
private noncomputable def toTorus (a : ZMod n) : ℝ := (a.val : ℝ) / n

private theorem toTorus_add (a b : ZMod n) :
    toTorus (a + b) = toTorus a + toTorus b + (-((a.val + b.val) / n : ℕ) : ℤ) := by
  simp only [toTorus, ZMod.val_add, Int.cast_neg, Int.cast_natCast]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
  linarith [show (((a.val + b.val) % n : ℕ) : ℝ) + n * (((a.val + b.val) / n : ℕ) : ℝ) =
    a.val + b.val by exact_mod_cast Nat.mod_add_div (a.val + b.val) n]

private theorem torusDist_toTorus_sub (a b : ZMod n) :
    torusDist (toTorus (a - b)) = torusDist (toTorus a - toTorus b) :=
  (torusDist_add_int _ _).symm.trans <| congrArg torusDist <| by
    linarith [sub_add_cancel a b ▸ toTorus_add (a - b) b]

private theorem torusDist_toTorus_ne_zero {a : ZMod n} (ha : a ≠ 0) :
    torusDist (toTorus a) ≠ 0 := by
  have hlt := ZMod.val_lt a
  have hnz := (ZMod.val_eq_zero a).not.mpr ha
  rw [torusDist, toTorus, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hlt]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem norm_one_add_stdAddChar (a : ZMod n) :
    ‖(1 : ℂ) + ZMod.stdAddChar a‖ = 2 * Real.cos (Real.pi * torusDist (toTorus a)) := by
  set t := toTorus a
  rw [show (1 : ℂ) + ZMod.stdAddChar a =
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (2 * Real.cos (Real.pi * t)) by
    rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast, ZMod.stdAddChar_coe, Complex.ofReal_cos,
      Complex.cos, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      neg_mul, add_neg_cancel, Complex.exp_zero, add_comm]
    congr 2
    push_cast [t, toTorus]
    ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, show Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi by
      ring, Real.cos_add_int_mul_pi, ← Real.cos_abs (Real.pi * _), abs_mul, abs_of_pos Real.pi_pos,
    ← torusDist]
  simp [cos_pi_mul_torusDist_nonneg]

/-- Unnormalized adjacency sum `A f v = ∑ e, f ((gabberGalil n).neighbor v e)`. -/
private def adjSum (f : ZMod n × ZMod n → ℂ) (v : ZMod n × ZMod n) : ℂ :=
  ∑ e, f ((gabberGalil n).neighbor v e)

/-- Action of `ZMod.dftProd` on the unnormalized Gabber–Galil adjacency sum. -/
private theorem dftProd_adjSum_apply (f : ZMod n × ZMod n → ℂ) (ξ : ZMod n × ZMod n) :
    ZMod.dftProd (adjSum f) ξ =
      (1 + ZMod.stdAddChar ξ.fst) * ZMod.dftProd f (ξ.fst, ξ.snd - ξ.fst) +
      (1 + ZMod.stdAddChar (-ξ.fst)) * ZMod.dftProd f (ξ.fst, ξ.snd + ξ.fst) +
      (1 + ZMod.stdAddChar ξ.snd) * ZMod.dftProd f (ξ.fst - ξ.snd, ξ.snd) +
      (1 + ZMod.stdAddChar (-ξ.snd)) * ZMod.dftProd f (ξ.fst + ξ.snd, ξ.snd) := by
  let t (d : ZMod n × ZMod n) : ZMod n × ZMod n → ℂ := f + fun v => f (v + d)
  rw [show adjSum f = (fun v => t (1, 0) (v.fst + 1 * v.snd, v.snd)) + (fun v => t (-1, 0)
      (v.fst + (-1) * v.snd, v.snd)) + (fun v => t (0, 1) (v.fst, v.snd + 1 * v.fst)) +
      (fun v => t (0, -1) (v.fst, v.snd + (-1) * v.fst)) by
    ext ⟨x, y⟩
    simp [adjSum, gabberGalil, t, Fintype.sum_prod_type, Fin.sum_univ_four, gabberGalilMove,
      shearFst_symm, shearSnd_symm, add_assoc, add_comm, add_left_comm]]
  simp only [ZMod.dftProd_add, Pi.add_apply, ZMod.dftProd_comp_shearFst, ZMod.dftProd_comp_shearSnd]
  simp only [t, ZMod.dftProd_add, Pi.add_apply, ZMod.dftProd_comp_add, mul_one, mul_zero,
    add_zero, zero_add, mul_neg, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

/-- Weighted AM–GM along one dual shear `τ` and its inverse `τ.symm`. -/
private theorem sum_shear_add_symm_le (p : ZMod n × ZMod n → ZMod n) (g : ZMod n × ZMod n → ℝ)
    (τ : Equiv.Perm (ZMod n × ZMod n)) (hpτ : ∀ ξ, p (τ ξ) = p ξ) :
    let c := fun ξ => ‖(1 : ℂ) + ZMod.stdAddChar (p ξ)‖
    let w := fun ξ η => edgeWeight (toTorus ξ.fst) (toTorus ξ.snd) (toTorus η.fst) (toTorus η.snd)
    ∑ ξ, c ξ * g ξ * (g (τ ξ) + g (τ.symm ξ)) ≤
      ∑ ξ, c ξ * (w ξ (τ ξ) + w ξ (τ.symm ξ)) * g ξ ^ 2 := by
  intro c w
  have hcτ (ξ) : c (τ ξ) = c ξ := by simp only [c, hpτ]
  have hinv : ∑ ξ, c ξ * g ξ * g (τ.symm ξ) = ∑ ξ, c ξ * g ξ * g (τ ξ) :=
    Fintype.sum_equiv τ.symm _ _ fun ξ => by
      rw [← hcτ (τ.symm ξ), Equiv.apply_symm_apply, mul_assoc, mul_comm (g ξ), ← mul_assoc]
  have hre : ∑ ξ, c ξ * (w ξ (τ ξ))⁻¹ * g (τ ξ) ^ 2 = ∑ ξ, c ξ * w ξ (τ.symm ξ) * g ξ ^ 2 :=
    Fintype.sum_equiv τ _ _ fun ξ =>
      by simp only [Equiv.symm_apply_apply, hcτ, w, ← edgeWeight_swap_endpoints]
  simpa only [mul_add, add_mul, sum_add_distrib, hinv, hre] using
    sum_le_sum (s := univ) fun ξ _ => show c ξ * g ξ * g (τ ξ) + c ξ * g ξ * g (τ ξ) ≤
        c ξ * w ξ (τ ξ) * g ξ ^ 2 + c ξ * (w ξ (τ ξ))⁻¹ * g (τ ξ) ^ 2 by
      have : 0 < w ξ (τ ξ) := (edgeWeight_bounds ..).left
      field_simp [w]
      nlinarith [mul_nonneg (show 0 ≤ c ξ from norm_nonneg _)
        (sq_nonneg (w ξ (τ ξ) * g ξ - g (τ ξ)))]

/-- Explicit complex quadratic-form bound for `gabberGalil n`: for every `n ≥ 1` and every
mean-zero function `f : ZMod n × ZMod n → ℂ`,
`‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2`.
This is an original elementary bound on the unit-shear graph (background: [Gabber and
Galil][GabberGalil1981], [Jimbo and Maruoka][JimboMaruoka1987], [Hoory, Linial, and
Wigderson][HooryLinialWigderson2006]). -/
theorem norm_sum_conj_mul_gabberGalil_le {f : ZMod n × ZMod n → ℂ} (hf : ∑ v, f v = 0) :
    ‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤
      23 / 3 * ∑ v, ‖f v‖ ^ 2 := by
  set g : ZMod n × ZMod n → ℝ := fun ξ => ‖ZMod.dftProd f ξ‖
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)))
  calc (n : ℝ) ^ 2 * ‖∑ v, conj (f v) * adjSum f v‖
      = ‖∑ ξ, conj (ZMod.dftProd f ξ) * ZMod.dftProd (adjSum f) ξ‖ := by
        simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
          congrArg norm (ZMod.sum_conj_mul_dftProd f (adjSum f)).symm
    _ ≤ ∑ ξ, torusWeight (toTorus ξ.fst) (toTorus ξ.snd) * g ξ ^ 2 := by
        refine ((norm_sum_le _ _).trans (sum_le_sum fun ξ _ => ?_)).trans
          (((sum_add_distrib ..).trans_le (add_le_add
            (sum_shear_add_symm_le Prod.fst g (shearSnd (-1)) fun _ => rfl)
            (sum_shear_add_symm_le Prod.snd g (shearFst (-1)) fun _ => rfl))).trans_eq ?_)
        · rw [norm_mul, Complex.norm_conj, dftProd_adjSum_apply]
          refine (mul_le_mul_of_nonneg_left norm_add₄_le (norm_nonneg _)).trans_eq ?_
          simp only [norm_mul, g, shearSnd_apply, shearFst_apply, shearSnd_symm, shearFst_symm,
            neg_neg, one_mul, neg_one_mul, ← sub_eq_add_neg]
          rw [← Complex.norm_conj ((1 : ℂ) + ZMod.stdAddChar (-ξ.fst)),
            ← Complex.norm_conj ((1 : ℂ) + ZMod.stdAddChar (-ξ.snd))]
          simp only [map_add, map_one, AddChar.map_neg_eq_conj, Complex.conj_conj]
          ring
        · refine (sum_add_distrib ..).symm.trans <| sum_congr rfl fun ξ _ => ?_
          simp only [shearSnd_apply, shearFst_apply, shearSnd_symm, shearFst_symm, neg_neg,
            one_mul, neg_one_mul, ← sub_eq_add_neg, norm_one_add_stdAddChar, torusWeight,
            edgeWeight, torusDist_toTorus_sub, toTorus_add, torusDist_add_int]
          ring
    _ ≤ (n : ℝ) ^ 2 * (23 / 3 * ∑ v, ‖f v‖ ^ 2) :=
        (sum_le_sum (g := fun ξ => 23 / 3 * g ξ ^ 2) fun ξ _ => by
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp [g, hf]
          · exact mul_le_mul_of_nonneg_right (torusWeight_le_twenty_three_thirds
              ((not_and_or.mp (Prod.ext_iff.not.mp hξ)).imp torusDist_toTorus_ne_zero
                torusDist_toTorus_ne_zero)) (sq_nonneg _)).trans_eq <|
          by rw [← mul_sum, ZMod.sum_norm_sq_dftProd f, mul_left_comm]

/-- Explicit two-sided spectral expansion bound for `gabberGalil n`: uniformly for every `n ≥ 1`,
the `8`-regular non-lazy unit-shear graph satisfies `(gabberGalil n).spectralExpansion ≤ 23 / 24`
(spectral gap at least `1 / 24`). This is an original elementary bound on the unit-shear
symmetrization of [Gabber and Galil][GabberGalil1981]. -/
theorem spectralExpansion_gabberGalil_le (n : ℕ) [NeZero n] :
    (gabberGalil n).spectralExpansion ≤ 23 / 24 :=
  (gabberGalil n).spectralExpansion_le_of_abs_expect_mul_walk_le (by norm_num) fun f hf => by
    have hcard : (0 : ℝ) < Fintype.card (ZMod n × ZMod n) := Nat.cast_pos.mpr Fintype.card_pos
    have hq := norm_sum_conj_mul_gabberGalil_le (f := fun v => (f v : ℂ)) (by
      exact_mod_cast (div_eq_zero_iff.mp (Fintype.expect_eq_sum_div_card f ▸ hf)).resolve_right
        hcard.ne')
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at hq
    simp only [walk_apply, Fintype.expect_eq_sum_div_card,
      show (Fintype.card (Fin 4 × Bool) : ℝ) = 8 by norm_num, ← mul_div_assoc, ← sum_div,
      abs_div, abs_of_pos hcard, show |(8 : ℝ)| = 8 by norm_num]
    exact div_le_div_of_nonneg_right (by linarith) hcard.le

/-- Uniform Poincaré inequality for `gabberGalil n`: every mean-zero complex function on
`ZMod n × ZMod n` (`n ≥ 1`) satisfies
`∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` (constant `3`, versus `512`
for `sum_norm_sq_le_shearTranslation`). -/
theorem sum_norm_sq_le_gabberGalil (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    ∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2 := by
  have hreal (g : ZMod n × ZMod n → ℝ) (hg : ∑ v, g v = 0) :
      ∑ v, g v ^ 2 ≤ 3 * ∑ k, ∑ v, (g (gabberGalilMove n k v) - g v) ^ 2 := by
    have hwalk := (le_abs_self _).trans (((gabberGalil n).abs_expect_mul_walk_le
      (by rw [Fintype.expect_eq_sum_div_card, hg, zero_div])).trans
      (mul_le_mul_of_nonneg_right (spectralExpansion_gabberGalil_le n)
        (expect_nonneg fun _ _ => sq_nonneg _)))
    have hdir := expect_mul_walk_ofPerms (gabberGalilMove n) g
    simp only [gabberGalil, Fintype.card_fin, Nat.cast_ofNat, Fintype.expect_eq_sum_div_card,
      ← sum_div] at hwalk hdir
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr
      (Fintype.card_pos (α := ZMod n × ZMod n)))).mp <| by
      rw [mul_div_assoc]
      linarith
  simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.sub_re, Complex.sub_im,
    sum_add_distrib, mul_add] using add_le_add
    (hreal (fun v => (f v).re) (by simpa [← Complex.re_sum] using congrArg Complex.re hf))
    (hreal (fun v => (f v).im) (by simpa [← Complex.im_sum] using congrArg Complex.im hf))

/-- Concrete regime check: the bound `23 / 24` is strictly below `1` on the nontrivial `n = 2`
instance. -/
private example : (gabberGalil 2).spectralExpansion < 1 :=
  (spectralExpansion_gabberGalil_le 2).trans_lt (by norm_num)

end Spectral

end Cslib.RotationMap
