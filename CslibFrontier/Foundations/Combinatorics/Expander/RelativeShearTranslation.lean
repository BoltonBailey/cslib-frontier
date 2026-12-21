/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
public import CslibFrontier.Foundations.Algebra.Shear
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The relative Poincaré inequality for shears and translations

The Poincaré inequality for the shear-translation graph on `ZMod n × ZMod n`
(`sum_norm_sq_le_shearTranslation`) has two consequences proved here.

**On the frequencies.** Through the Fourier transform `ZMod.dftProd`, which is a bijection, the
inequality gives one for an arbitrary function `Φ` on the frequencies that vanishes at
`0` (`sum_norm_sq_le_dual_shearTranslation`). The translations become the weights
`‖e (ξ.1) - 1‖ ^ 2` and `‖e (ξ.2) - 1‖ ^ 2`, and the unit shears become the dual shears by `-1`.

**With a spectator.** Let the shears act on `X × (ZMod n × ZMod n)` together with permutations
`π₁`, `π₂` of a finite set `X`, while the translations leave `X` fixed
(`twistedShearTranslationMove`). Then every function `f` is close to its averages over the fibers
`{x} × (ZMod n × ZMod n)`: their squared distance is at most `512` times the total squared change
of `f` along the four moves (`sum_norm_sq_sub_fiber_le_twistedShearTranslation`, and
`expect_sq_sub_expect_fiber_le_twistedShearTranslation` for real functions and averages). Unlike a
spectral gap, this does not ask the moves to mix `X`: it is a *relative* Poincaré inequality, which
in a representation-theoretic language says that vectors almost invariant under shears and
translations are close to vectors invariant under the translations. The proof transforms `f` in
the second coordinate, `F x = dftProd (f (x, ·))`, and applies the inequality on the frequencies to
`Φ ξ = ‖F · ξ‖` (the `ℓ²` norm over `X`) for `ξ ≠ 0`. The spectator permutations only reindex
this norm, and the reverse triangle inequality bounds the changes of `Φ` by those of `F`.

This is the step that turns the uniform gap on `ZMod n × ZMod n` into closeness to the vectors
fixed by the translations of one coordinate pair, as in the projection argument of the OpenAI
preprint on derandomizing logarithmic space for its affine walks
[OpenAI, proof of Lemma 6.1][OpenAI2026LogSpace]. The preprint's text takes it from Shalom's
quantitative relative property (T) of `(SL₂(ℤ) ⋉ ℤ², ℤ²)`; see also [Burger][Burger1991]. An
elementary version with external permutations of a spectator, built on a uniform Fourier gap, is
in OpenAI's Lean development, the file
[`AffineSampling.lean`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Computability/Logspace/AffineSampling.lean)
at revision `7ef5c0cc`: `ExactDerandomization.Analysis.Square.square_gap`, with the external
permutations `u` in `changeF`. The same file lifts it to frames (`slice_frame`, `frame_gap`,
`slice_gap`). The statements and the proof here are independent of that code, which was not
consulted: they are derived from `sum_norm_sq_le_shearTranslation`.

## Main definitions

* `Cslib.RotationMap.twistedShearTranslationMove`: the shears and translations of the second
  coordinate of `X × (ZMod n × ZMod n)`, with the shears also permuting `X`.

## Main results

* `Cslib.RotationMap.sum_norm_sq_le_dual_shearTranslation`: the Poincaré inequality on the
  frequencies.
* `Cslib.RotationMap.sum_norm_sq_sub_fiber_le_twistedShearTranslation`,
  `Cslib.RotationMap.expect_sq_sub_expect_fiber_le_twistedShearTranslation`: the relative
  Poincaré inequality with a spectator.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace]
* [M. Burger, *Kazhdan constants for SL(3, ℤ)*][Burger1991]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.RotationMap

variable {n : ℕ} [NeZero n]

/-- **The Poincaré inequality for shears and translations, on the frequencies**: a function `Φ` on
`ZMod n × ZMod n` vanishing at `0` has squared norm at most `512` times the sum of its squared
changes along the dual unit shears and of its squared norm weighted by the translation weights
`‖e (ξ.1) - 1‖ ^ 2` and `‖e (ξ.2) - 1‖ ^ 2`, where `e = ZMod.stdAddChar`. -/
theorem sum_norm_sq_le_dual_shearTranslation (Φ : ZMod n × ZMod n → ℂ) (h0 : Φ 0 = 0) :
    ∑ ξ, ‖Φ ξ‖ ^ 2 ≤ 512 * (∑ ξ, ‖Φ (shearSnd (-1) ξ) - Φ ξ‖ ^ 2 +
      ∑ ξ, ‖Φ (shearFst (-1) ξ) - Φ ξ‖ ^ 2 +
      ∑ ξ, ‖ZMod.stdAddChar ξ.1 - 1‖ ^ 2 * ‖Φ ξ‖ ^ 2 +
      ∑ ξ, ‖ZMod.stdAddChar ξ.2 - 1‖ ^ 2 * ‖Φ ξ‖ ^ 2) := by
  obtain ⟨f, rfl⟩ := ZMod.dftProd_surjective Φ
  have hP := mul_le_mul_of_nonneg_left
    (sum_norm_sq_le_shearTranslation f (by rwa [ZMod.dftProd_zero] at h0)) (sq_nonneg (n : ℝ))
  simp only [Fin.sum_univ_four, shearTranslationMove, Matrix.cons_val, Equiv.coe_addRight,
    mul_left_comm ((n : ℝ) ^ 2) 512, mul_add, ← ZMod.sum_norm_sq_dftProd,
    ← ZMod.sum_norm_sq_dftProd_shearFst_sub f f 1, ← ZMod.sum_norm_sq_dftProd_shearSnd_sub f f 1,
    ← ZMod.sum_norm_sq_dftProd_translate f (1, 0), ← ZMod.sum_norm_sq_dftProd_translate f (0, 1),
    mul_one, mul_zero, add_zero, zero_add] at hP
  linarith only [hP]

variable {X : Type*}

/-- The shears and translations of the second coordinate of `X × (ZMod n × ZMod n)`, with the
shears also permuting the spectator coordinate: `(x, w) ↦ (π₁ x, shearFst 1 w)`,
`(x, w) ↦ (π₂ x, shearSnd 1 w)`, `(x, w) ↦ (x, w + (1, 0))` and `(x, w) ↦ (x, w + (0, 1))`. -/
@[expose]
def twistedShearTranslationMove (π₁ π₂ : Equiv.Perm X) (n : ℕ) :
    Fin 4 → Equiv.Perm (X × (ZMod n × ZMod n)) :=
  ![π₁.prodCongr (shearFst 1), π₂.prodCongr (shearSnd 1),
    (Equiv.refl X).prodCongr (Equiv.addRight (1, 0)),
    (Equiv.refl X).prodCongr (Equiv.addRight (0, 1))]

variable [Fintype X]

/-- **The relative Poincaré inequality for shears and translations**, uniformly in `n` and with a
spectator: every complex function `f` on `X × (ZMod n × ZMod n)` is within `512` times its total
squared change along the four moves of its averages over the fibers `{x} × (ZMod n × ZMod n)`. -/
theorem sum_norm_sq_sub_fiber_le_twistedShearTranslation (π₁ π₂ : Equiv.Perm X)
    (f : X × (ZMod n × ZMod n) → ℂ) :
    ∑ p, ‖f p - (∑ w, f (p.1, w)) / (n : ℂ) ^ 2‖ ^ 2 ≤
      512 * ∑ k, ∑ p, ‖f (twistedShearTranslationMove π₁ π₂ n k p) - f p‖ ^ 2 := by
  set F : X → ZMod n × ZMod n → ℂ := fun x ↦ ZMod.dftProd fun w ↦ f (x, w)
  set g : X → ℂ := fun x ↦ (∑ w, f (x, w)) / (n : ℂ) ^ 2
  set ψ : ZMod n × ZMod n → ℝ := fun ξ ↦ if ξ = 0 then 0 else √(∑ x, ‖F x ξ‖ ^ 2)
  have hFub {A : X → ZMod n × ZMod n → ℝ} {B : X × (ZMod n × ZMod n) → ℝ}
      (hP : ∀ x, ∑ ξ, A x ξ = (n : ℝ) ^ 2 * ∑ w, B (x, w)) :
      ∑ ξ, ∑ x, A x ξ = (n : ℝ) ^ 2 * ∑ p, B p := by
    rw [sum_comm, Fintype.sum_prod_type B, mul_sum]
    exact sum_congr rfl fun x _ ↦ hP x
  have hL : ∑ ξ, ‖(ψ ξ : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 * ∑ p, ‖f p - g p.fst‖ ^ 2 := by
    rw [← hFub fun x ↦ ZMod.sum_norm_sq_dftProd ((fun w ↦ f (x, w)) - fun _ ↦ g x)]
    refine sum_congr rfl fun ξ _ ↦ ?_
    by_cases hξ : ξ = 0
    · have hn : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
      simp [ψ, hξ, g, Fintype.card_prod, ← sq, mul_div_cancel₀ _ hn]
    · simp only [ψ, hξ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), F, ZMod.dftProd_sub, Pi.sub_apply,
        ZMod.dftProd_const_of_ne_zero _ hξ, sub_zero]
  have hS (π : Equiv.Perm X) (s t : Equiv.Perm (ZMod n × ZMod n)) (hs : s 0 = 0)
      (hP : ∀ x, ∑ ξ, ‖F (π x) (s ξ) - F x ξ‖ ^ 2 =
        (n : ℝ) ^ 2 * ∑ w, ‖f (π x, t w) - f (x, w)‖ ^ 2) :
      ∑ ξ, ‖(ψ (s ξ) : ℂ) - ψ ξ‖ ^ 2 ≤ (n : ℝ) ^ 2 * ∑ p, ‖f (π p.fst, t p.snd) - f p‖ ^ 2 :=
    (sum_le_sum fun ξ _ ↦ by
      by_cases hξ : ξ = 0
      · simpa [hξ, ψ, hs] using sum_nonneg fun _ _ ↦ sq_nonneg _
      · simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ψ, hξ,
          show s ξ ≠ 0 from fun h ↦ hξ (s.injective (h.trans hs.symm)), ↓reduceIte,
          ← Equiv.sum_comp π fun x ↦ ‖F x (s ξ)‖ ^ 2, EuclideanSpace.norm_eq, PiLp.sub_apply,
          Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_norm_sub_norm_le (WithLp.toLp 2 (fun x ↦ F (π x) (s ξ)) : EuclideanSpace ℂ X)
            (WithLp.toLp 2 fun x ↦ F x ξ)) 2).trans_eq (hFub hP)
  have hT (t : ZMod n × ZMod n) :
      ∑ ξ, ‖ZMod.stdAddChar (ξ.fst * t.fst + ξ.snd * t.snd) - 1‖ ^ 2 * ‖(ψ ξ : ℂ)‖ ^ 2 =
        (n : ℝ) ^ 2 * ∑ p, ‖f (p.fst, p.snd + t) - f p‖ ^ 2 :=
    (sum_congr rfl fun ξ _ ↦ by
      by_cases hξ : ξ = 0 <;>
        simp [ψ, hξ, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), mul_sum, F]).trans
      (hFub fun x ↦ ZMod.sum_norm_sq_dftProd_translate (fun w ↦ f (x, w)) t)
  refine le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2)
  rw [← hL, Fin.sum_univ_four, mul_left_comm]
  simp only [twistedShearTranslationMove, Matrix.cons_val, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id_eq, Equiv.coe_addRight]
  linarith only [sum_norm_sq_le_dual_shearTranslation (fun ξ ↦ (ψ ξ : ℂ)) (by simp [ψ]),
    hS π₁ _ (shearFst 1) (by simp) fun x ↦
      ZMod.sum_norm_sq_dftProd_shearFst_sub _ (fun w ↦ f (x, w)) 1,
    hS π₂ _ (shearSnd 1) (by simp) fun x ↦
      ZMod.sum_norm_sq_dftProd_shearSnd_sub _ (fun w ↦ f (x, w)) 1,
    show _ = _ by simpa only [mul_one, mul_zero, add_zero, zero_add] using hT (1, 0),
    show _ = _ by simpa only [mul_one, mul_zero, add_zero, zero_add] using hT (0, 1)]

/-- **The relative Poincaré inequality for shears and translations**, for real functions and
averages: the second moment of `f` about its averages over the fibers `{x} × (ZMod n × ZMod n)` is
at most `512` times the sum of its mean squared changes along the four moves. -/
theorem expect_sq_sub_expect_fiber_le_twistedShearTranslation (π₁ π₂ : Equiv.Perm X)
    (f : X × (ZMod n × ZMod n) → ℝ) :
    𝔼 p, (f p - 𝔼 w, f (p.1, w)) ^ 2 ≤
      512 * ∑ k, 𝔼 p, (f (twistedShearTranslationMove π₁ π₂ n k p) - f p) ^ 2 := by
  have h := sum_norm_sq_sub_fiber_le_twistedShearTranslation π₁ π₂ fun p ↦ (f p : ℂ)
  have hfib (x : X) : (∑ w, (f (x, w) : ℂ)) / (n : ℂ) ^ 2 = ((𝔼 w, f (x, w) : ℝ) : ℂ) := by
    simp [Fintype.expect_eq_sum_div_card, Fintype.card_prod, sq]
  simp only [hfib, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Fintype.expect_eq_sum_div_card, ← sum_div, ← mul_div_assoc] at h ⊢
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end Cslib.RotationMap
