/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import CslibFrontier.Foundations.Algebra.Shear
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The shear-translation expander on `ZMod n × ZMod n`

The four moves `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x, y + x)`, `(x, y) ↦ (x + 1, y)` and
`(x, y) ↦ (x, y + 1)` of `ZMod n × ZMod n` and their inverses form an `8`-regular multigraph
(`shearTranslation n`). It is an expander uniformly in `n`: its second eigenvalue is at most
`1 - 1 / 4096`, and its lazy version has spectral expansion at most `1 - 1 / 8192`, for every
`n ≥ 1`. It is a variant of the graphs of Margulis [Margulis][Margulis1973] and of Gabber and
Galil [Gabber and Galil][GabberGalil1981], whose expansion the chapter on the Margulis construction
[Hoory, Linial and Wigderson, Section 8][HooryLinialWigderson2006] proves by Fourier analysis
on `ZMod n × ZMod n`, following Jimbo and Maruoka [Jimbo and Maruoka][JimboMaruoka1987]. Here
the translations are separate moves rather than combined with the shears.

The proof is elementary Fourier analysis, organised differently from the cited one. Write `F` for
the discrete Fourier transform of a function `f` of sum zero (`ZMod.dftProd`), so `F 0 = 0`. By
Parseval's identity, the squared changes of `f` along the moves are the corresponding quantities
for `F`: a translation multiplies `F ξ` by a root of unity, which is far from `1` unless `ξ` is a
small frequency, and a shear permutes the frequencies by a shear. So if `f` changes little along
the moves, the mass `‖F ξ‖ ^ 2` lies mostly on small frequencies and is almost invariant under the
dual shears. On the small frequencies, whose centered representatives are at most `n / 11` in
absolute value, the dual shears by `±4` act as integer shears, and they play ping-pong: they move
the frequencies `(a, b)` with `|b| < |a|` to two disjoint sets of frequencies with `|a| < |b|`,
and those with `0 < |b|`, `|a| ≤ |b|` to two disjoint sets with `|b| < |a|`. Each class therefore
carries at least twice the mass of the other, up to small errors, so both are nearly empty. This
is a finite, quantitative argument in the spirit of the proof of the relative property (T) of
`SL₂(ℤ) ⋉ ℤ²` [Burger][Burger1991].

The OpenAI preprint on derandomizing logarithmic space [OpenAI2026LogSpace] derives its uniform
mixing bound from Shalom's property (T) results. The elementary route used here, a Fourier
ping-pong on the small frequencies of `ZMod n × ZMod n` instead of property (T), follows the Lean
development accompanying the preprint, the file
[`AffineSampling.lean`](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Computability/Logspace/AffineSampling.lean)
at revision `7ef5c0cc`, namespace `ExactDerandomization.Analysis.Square`, lemmas `ping` and
`squash`. The proof here is an independent formulation: the frequency box, the shears by `±4`,
the disjoint-image mass transfer, the constants and all names differ. The works of Margulis,
Gabber and Galil, Jimbo and Maruoka, Burger and Hoory, Linial and Wigderson are background.

The explicit constants are far from optimal; the point is that they do not depend on `n`.

## Main definitions

* `Cslib.RotationMap.shearTranslationMove`: the four moves of the graph.
* `Cslib.RotationMap.shearTranslation`: the `8`-regular shear-translation multigraph on
  `ZMod n × ZMod n`.
* `Cslib.RotationMap.lazyShearEdgeEquiv`: exact `4`-bit encoding of the `16` edge labels of
  `(shearTranslation n).lazy`.

## Main results

* `Cslib.RotationMap.sum_norm_sq_le_shearTranslation`: the Poincaré inequality
  `∑ v, ‖f v‖ ^ 2 ≤ 512 * ∑ k, ∑ v, ‖f (shearTranslationMove n k v) - f v‖ ^ 2` for every
  complex function of sum zero.
* `Cslib.RotationMap.secondEigenvalue_shearTranslation_le`: `λ₂ ≤ 1 - 1 / 4096`.
* `Cslib.RotationMap.spectralExpansion_lazy_shearTranslation_le`: the lazy graph has spectral
  expansion at most `1 - 1 / 8192`.

## References

* [G. A. Margulis, *Explicit constructions of concentrators*][Margulis1973]
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981]
* [S. Jimbo, A. Maruoka, *Expanders obtained from affine transformations*][JimboMaruoka1987]
* [M. Burger, *Kazhdan constants for SL(3, ℤ)*][Burger1991]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  and its Lean development, the file `AffineSampling.lean` linked above (revision `7ef5c0cc`,
  `ExactDerandomization.Analysis.Square.ping`, `squash`), for the elementary route
-/

@[expose] public section

namespace Cslib

open Finset

namespace RotationMap

/-- The four moves of the shear-translation graph on `ZMod n × ZMod n`: the shears
`(x, y) ↦ (x + y, y)` and `(x, y) ↦ (x, y + x)` and the translations by `(1, 0)` and `(0, 1)`. -/
def shearTranslationMove (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  ![shearFst 1, shearSnd 1, Equiv.addRight (1, 0), Equiv.addRight (0, 1)]

/-- The **shear-translation graph** on `ZMod n × ZMod n`: the `8`-regular multigraph of the two
unit shears and the two unit translations, a variant of the Margulis–Gabber–Galil graphs
[Hoory, Linial and Wigderson, Section 8][HooryLinialWigderson2006]. -/
def shearTranslation (n : ℕ) : RotationMap (ZMod n × ZMod n) (Fin 4 × Bool) :=
  ofPerms (shearTranslationMove n)

/-- Exact `4`-bit bijection onto the `16` edge labels of `(shearTranslation n).lazy`: bit `0`
selects lazy self-loop vs. active edge, bit `1` selects forward vs. inverse permutation, and
bits `(2, 3)` select one of the four generators in `shearTranslationMove`. -/
def lazyShearEdgeEquiv : BitString 4 ≃ (Fin 4 × Bool) ⊕ (Fin 4 × Bool) where
  toFun u :=
    let k : Fin 4 :=
      match u 2, u 3 with
      | false, false => 0
      | false, true => 1
      | true, false => 2
      | true, true => 3
    if u 0 then .inr (k, u 1) else .inl (k, u 1)
  invFun e :=
    let (b₀, k, b₁) :=
      match e with
      | .inl (k, b₁) => (false, k, b₁)
      | .inr (k, b₁) => (true, k, b₁)
    let (b₂, b₃) :=
      match k with
      | ⟨0, _⟩ => (false, false)
      | ⟨1, _⟩ => (false, true)
      | ⟨2, _⟩ => (true, false)
      | ⟨3, _⟩ => (true, true)
    ![b₀, b₁, b₂, b₃]
  left_inv u := by
    funext ⟨i, hi⟩
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [h0, h1, h2, h3]
  right_inv := by
    rintro (⟨⟨k, hk⟩, b₁⟩ | ⟨⟨k, hk⟩, b₁⟩) <;>
      match k, hk, b₁ with
      | 0, _, false | 0, _, true | 1, _, false | 1, _, true
      | 2, _, false | 2, _, true | 3, _, false | 3, _, true => rfl

/-! ### Squared changes along permutations -/

section Energy

variable {α : Type*} [Fintype α]

/-- The squared change of `f` along `σ ^ 2` is at most `4` times that along `σ`. -/
private theorem sum_norm_sub_sq_pow_le (f : α → ℂ) (σ : Equiv.Perm α) :
    ∑ v, ‖f ((σ ^ 2) v) - f v‖ ^ 2 ≤ 4 * ∑ v, ‖f (σ v) - f v‖ ^ 2 := by
  refine (sum_le_sum fun v _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (f (σ v)) _) 2).trans add_sq_le).trans_eq ?_
  simp only [pow_two σ, Equiv.Perm.mul_apply, ← mul_sum, sum_add_distrib,
    Equiv.sum_comp σ fun v ↦ ‖f (σ v) - f v‖ ^ 2]
  ring

/-- The squared changes of `f` along `σ ^ 4` and its inverse together are at most `32` times that
along `σ`. -/
private theorem sum_norm_sub_sq_pow_four_le (f : α → ℂ) (σ : Equiv.Perm α) :
    ∑ v, ‖f ((σ ^ 4) v) - f v‖ ^ 2 + ∑ v, ‖f ((σ ^ 4).symm v) - f v‖ ^ 2 ≤
      32 * ∑ v, ‖f (σ v) - f v‖ ^ 2 := by
  rw [← Equiv.sum_comp (σ ^ 4) fun v ↦ ‖f ((σ ^ 4).symm v) - f v‖ ^ 2]
  simp only [Equiv.symm_apply_apply, norm_sub_rev (f _) (f ((σ ^ 4) _))]
  linarith [pow_mul σ 2 2 ▸ sum_norm_sub_sq_pow_le f (σ ^ 2), sum_norm_sub_sq_pow_le f σ]

omit [Fintype α] in
/-- **Covering**: a set covered by two sets carries at most their masses together. -/
private theorem sum_norm_sq_le_add_of_subset [DecidableEq α] (F : α → ℂ) {s t u : Finset α}
    (h : s ⊆ t ∪ u) : ∑ z ∈ s, ‖F z‖ ^ 2 ≤ ∑ z ∈ t, ‖F z‖ ^ 2 + ∑ z ∈ u, ‖F z‖ ^ 2 :=
  (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _).trans
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (sum_union_inter ..))

/-- **Mass transfer**: moving a set of points by a permutation `g` changes the mass `‖F z‖ ^ 2`
on it by at most `8` times the squared change of `F` along `g` plus `1 / 8` of the total mass. -/
private theorem sum_norm_sq_le_sum_comp (F : α → ℂ) (g : Equiv.Perm α) (E : Finset α) :
    ∑ z ∈ E, ‖F z‖ ^ 2 ≤
      ∑ z ∈ E, ‖F (g z)‖ ^ 2 + 8 * ∑ z, ‖F (g z) - F z‖ ^ 2 + (∑ z, ‖F z‖ ^ 2) / 8 := by
  have hle := sum_le_sum (s := E) fun z _ ↦ show ‖F z‖ ^ 2 ≤
      ‖F (g z)‖ ^ 2 + 8 * ‖F (g z) - F z‖ ^ 2 + ‖F z‖ ^ 2 / 8 by
    nlinarith only [norm_sub_rev (F (g z)) (F z) ▸ norm_sub_norm_le (F z) (F (g z)),
      norm_nonneg (F z), sq_nonneg (‖F (g z)‖ - 7 * ‖F (g z) - F z‖), sq_nonneg ‖F (g z) - F z‖]
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at hle
  linarith [sum_le_univ_sum_of_nonneg (s := E) fun z ↦ sq_nonneg ‖F (g z) - F z‖,
    sum_le_univ_sum_of_nonneg (s := E) fun z ↦ sq_nonneg ‖F z‖]

omit [Fintype α] in
/-- **Two disjoint images**: if `g₁` and `g₂` map `E` into `T` with disjoint images, the mass of
`T` is at least the masses of the two images together. -/
private theorem sum_comp_add_sum_comp_le (F : α → ℂ) (g₁ g₂ : Equiv.Perm α)
    (E T : Finset α) (h₁ : ∀ z ∈ E, g₁ z ∈ T) (h₂ : ∀ z ∈ E, g₂ z ∈ T)
    (hd : ∀ z ∈ E, ∀ w ∈ E, g₁ z ≠ g₂ w) :
    ∑ z ∈ E, ‖F (g₁ z)‖ ^ 2 + ∑ z ∈ E, ‖F (g₂ z)‖ ^ 2 ≤ ∑ z ∈ T, ‖F z‖ ^ 2 := by
  classical
  rw [← sum_image (f := fun z ↦ ‖F z‖ ^ 2) g₁.injective.injOn,
    ← sum_image (f := fun z ↦ ‖F z‖ ^ 2) g₂.injective.injOn,
    ← sum_union (by grind [disjoint_left])]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (image_subset_iff.2 h₁)
    (image_subset_iff.2 h₂)) fun _ _ _ ↦ sq_nonneg _

end Energy

/-! ### Small frequencies -/

section Frequencies

variable {n : ℕ} [NeZero n]

/-- A frequency outside the small box is moved far by one of the unit translations: the
corresponding root of unity is at distance at least `1 / sqrt 8` from `1`. -/
private theorem one_div_eight_le_norm_stdAddChar_sub_one {a : ZMod n}
    (ha : (n : ℤ) < 11 * |a.valMinAbs|) : 1 / 8 ≤ ‖ZMod.stdAddChar a - 1‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set x := Real.pi * a.valMinAbs / n
  have hx : |x| = Real.pi * |(a.valMinAbs : ℝ)| / n := by simp [x, abs_div, abs_mul]
  have hle : |x| ≤ Real.pi / 2 := hx ▸ (div_le_div_iff₀ hn two_pos).2 <| by
    nlinarith [Real.pi_pos, show |(a.valMinAbs : ℝ)| * 2 ≤ n by
      exact_mod_cast (show |a.valMinAbs| * 2 ≤ n by grind [abs_eq_max_neg, a.valMinAbs_mem_Ioc])]
  have hsin := hx ▸ (Real.mul_le_sin (abs_nonneg x) hle).trans_eq
    (Real.abs_sin_eq_sin_abs_of_abs_le_pi (hle.trans (half_le_self Real.pi_pos.le))).symm
  field_simp at hsin
  rw [← ZMod.coe_valMinAbs a, ZMod.stdAddChar_coe,
    show (2 * Real.pi * Complex.I * a.valMinAbs / n : ℂ) = Complex.I * ↑(2 * x) by
      push_cast [x]
      ring, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [norm_mul, Real.norm_eq_abs, abs_two, mul_div_cancel_left₀ x (two_ne_zero (α := ℝ))]
  nlinarith only [show 2 / 11 ≤ |Real.sin x| by
    nlinarith only [show (n : ℝ) < 11 * |(a.valMinAbs : ℝ)| by exact_mod_cast ha, hsin, hn]]

end Frequencies

/-! ### The ping-pong argument on the frequencies -/

section PingPong

variable {n : ℕ} [NeZero n]

/-- The frequencies whose centered representatives are both at most `n / 11` in absolute value. -/
private def IsSmall (ξ : ZMod n × ZMod n) : Prop :=
  11 * |ξ.1.valMinAbs| ≤ n ∧ 11 * |ξ.2.valMinAbs| ≤ n

private instance : DecidablePred (IsSmall (n := n)) := fun _ ↦ instDecidableAnd

/-- **One round of ping-pong**: let the shears `g k` add `k` times the coordinate `v` of a frequency
to its coordinate `u` and fix `v`. If `E` consists of small frequencies with `|u| ≤ |v|` and
`v ≠ 0`, the shears by `4` and `-4` move `E` into two disjoint sets in `T₁ ∪ T₂`, which therefore
carry at least twice the mass of `E`, up to the changes of `F` along the two shears and a quarter of
the total mass. -/
private theorem two_mul_sum_le_pingPong (F : ZMod n × ZMod n → ℂ)
    (u v : ZMod n × ZMod n → ZMod n) (g : ZMod n → Equiv.Perm (ZMod n × ZMod n))
    (hu : ∀ k ξ, u (g k ξ) = u ξ + k * v ξ) (hv : ∀ k ξ, v (g k ξ) = v ξ)
    (E T₁ : Finset (ZMod n × ZMod n))
    (hT : ∀ ξ, IsSmall ξ → |(v ξ).valMinAbs| < |(u ξ).valMinAbs| → ξ ∈ T₁)
    (hE : ∀ ξ ∈ E, (11 * |(u ξ).valMinAbs| ≤ n ∧ 11 * |(v ξ).valMinAbs| ≤ n) ∧
      |(u ξ).valMinAbs| ≤ |(v ξ).valMinAbs| ∧ 0 < |(v ξ).valMinAbs|) :
    2 * ∑ ξ ∈ E, ‖F ξ‖ ^ 2 ≤
      ∑ ξ ∈ T₁, ‖F ξ‖ ^ 2 + ∑ ξ ∈ univ.filter (fun ξ ↦ ¬ IsSmall ξ), ‖F ξ‖ ^ 2 +
        8 * (∑ ξ, ‖F (g 4 ξ) - F ξ‖ ^ 2 + ∑ ξ, ‖F (g (-4) ξ) - F ξ‖ ^ 2) +
        (∑ ξ, ‖F ξ‖ ^ 2) / 4 := by
  have him (k : ℤ) (hk : k = 4 ∨ k = -4) {ξ} (hξ : ξ ∈ E) :
      (u (g k ξ)).valMinAbs = (u ξ).valMinAbs + k * (v ξ).valMinAbs :=
    (ZMod.valMinAbs_spec _ _).2 ⟨by simp [hu, ZMod.coe_valMinAbs], by
      rcases hk with rfl | rfl <;> grind [abs_eq_max_neg, hE ξ hξ, NeZero.pos n]⟩
  have hmem (k : ℤ) (hk : k = 4 ∨ k = -4) {ξ} (hξ : ξ ∈ E) :
      g k ξ ∈ T₁ ∪ univ.filter (fun ξ ↦ ¬ IsSmall ξ) :=
    mem_union.2 <| (em _).imp (fun hs ↦ hT _ hs <| (hv k ξ).symm ▸ (him k hk hξ).symm ▸ by
      rcases hk with rfl | rfl <;> grind [abs_eq_max_neg, hE ξ hξ])
      fun hs ↦ mem_filter.2 ⟨mem_univ _, hs⟩
  have hT_le := (sum_comp_add_sum_comp_le F (g (4 : ℤ)) (g (-4 : ℤ)) E _
    (fun _ ↦ hmem 4 (.inl rfl)) (fun _ ↦ hmem (-4) (.inr rfl)) fun ξ hξ ξ' hξ' h ↦ by
      have hv' : v ξ = v ξ' := by rw [← hv _ ξ, ← hv _ ξ', h]
      have hu' := (him 4 (.inl rfl) hξ).symm.trans (by rw [h, him (-4) (.inr rfl) hξ'])
      grind [abs_eq_max_neg, hE ξ hξ, hE ξ' hξ']).trans (sum_norm_sq_le_add_of_subset F subset_rfl)
  simp only [Int.cast_ofNat, Int.cast_neg] at hT_le
  linarith [sum_norm_sq_le_sum_comp F (g 4) E, sum_norm_sq_le_sum_comp F (g (-4)) E]

/-- **The ping-pong inequality** for a function on the frequencies vanishing at `0`: its mass is
at most `6` times its mass outside the small box plus `16` times its squared changes along the
four dual shears by `±4`. -/
private theorem sum_norm_sq_le_pingPong (F : ZMod n × ZMod n → ℂ) (h0 : F 0 = 0) :
    ∑ ξ, ‖F ξ‖ ^ 2 ≤ 6 * ∑ ξ ∈ univ.filter (fun ξ ↦ ¬ IsSmall ξ), ‖F ξ‖ ^ 2 +
      16 * (∑ ξ, ‖F (shearSnd (4 : ZMod n) ξ) - F ξ‖ ^ 2 +
        ∑ ξ, ‖F (shearSnd (-4 : ZMod n) ξ) - F ξ‖ ^ 2 +
        ∑ ξ, ‖F (shearFst (4 : ZMod n) ξ) - F ξ‖ ^ 2 +
        ∑ ξ, ‖F (shearFst (-4 : ZMod n) ξ) - F ξ‖ ^ 2) := by
  let Out := univ.filter (fun ξ : ZMod n × ZMod n ↦ ¬ IsSmall ξ)
  let X := univ.filter (fun ξ : ZMod n × ZMod n ↦
    IsSmall ξ ∧ |ξ.2.valMinAbs| ≤ |ξ.1.valMinAbs| ∧ 0 < |ξ.1.valMinAbs|)
  let Y := univ.filter (fun ξ : ZMod n × ZMod n ↦
    IsSmall ξ ∧ |ξ.1.valMinAbs| ≤ |ξ.2.valMinAbs| ∧ 0 < |ξ.2.valMinAbs|)
  have s₁ := two_mul_sum_le_pingPong F Prod.snd Prod.fst shearSnd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    X Y (fun _ hs hξ ↦ mem_filter.2 ⟨mem_univ _, hs, hξ.le, (abs_nonneg _).trans_lt hξ⟩)
    fun _ hξ ↦ ⟨(mem_filter.1 hξ).2.1.symm, (mem_filter.1 hξ).2.2⟩
  have s₂ := two_mul_sum_le_pingPong F Prod.fst Prod.snd shearFst (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    Y X (fun _ hs hξ ↦ mem_filter.2 ⟨mem_univ _, hs, hξ.le, (abs_nonneg _).trans_lt hξ⟩)
    fun _ hξ ↦ (mem_filter.1 hξ).2
  have hcov : univ.erase 0 ⊆ Out ∪ X ∪ Y := fun ξ hξ ↦ by
    simp only [Out, X, Y, mem_union, mem_filter, mem_univ, true_and, and_true, mem_erase] at hξ ⊢
    grind [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_eq_zero, abs_pos, abs_nonneg]
  linarith only [s₁, s₂, sum_erase (f := fun ξ ↦ ‖F ξ‖ ^ 2) univ (a := 0) (by simp [h0]),
    sum_norm_sq_le_add_of_subset F hcov, sum_norm_sq_le_add_of_subset F (subset_refl (Out ∪ X))]

end PingPong

/-! ### The Poincaré inequality and the spectral gap -/

section Gap

variable {n : ℕ} [NeZero n]

/-- **The Poincaré inequality for the shear-translation graph**, uniformly in `n`: a complex
function of sum zero on `ZMod n × ZMod n` has squared norm at most `512` times its total squared
change along the four moves. -/
theorem sum_norm_sq_le_shearTranslation (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    ∑ v, ‖f v‖ ^ 2 ≤ 512 * ∑ k, ∑ v, ‖f (shearTranslationMove n k v) - f v‖ ^ 2 := by
  have hpp := sum_norm_sq_le_pingPong (ZMod.dftProd f) (by simp [hf])
  rw [ZMod.sum_norm_sq_dftProd, ZMod.sum_norm_sq_dftProd_shearFst_sub,
    ZMod.sum_norm_sq_dftProd_shearSnd_sub, ← neg_neg (4 : ZMod n),
    ZMod.sum_norm_sq_dftProd_shearFst_sub, ZMod.sum_norm_sq_dftProd_shearSnd_sub, neg_neg] at hpp
  have hOut : ∑ ξ ∈ univ.filter (fun ξ ↦ ¬ IsSmall ξ), ‖ZMod.dftProd f ξ‖ ^ 2 ≤
      256 / 3 * (n ^ 2 * ∑ v, ‖f (v + (1, 0)) - f v‖ ^ 2 +
        n ^ 2 * ∑ v, ‖f (v + (0, 1)) - f v‖ ^ 2) := by
    rw [← ZMod.sum_norm_sq_dftProd_translate, ← ZMod.sum_norm_sq_dftProd_translate,
      ← sum_add_distrib, mul_sum]
    refine (sum_le_sum fun ξ hξ ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rcases not_and_or.1 (mem_filter.1 hξ).2 with h | h <;>
      nlinarith [one_div_eight_le_norm_stdAddChar_sub_one (not_le.1 h)]
  have e₁ := sum_norm_sub_sq_pow_four_le f (shearFst (1 : ZMod n))
  have e₂ := sum_norm_sub_sq_pow_four_le f (shearSnd (1 : ZMod n))
  simp only [shearFst_pow, shearSnd_pow, shearFst_symm, shearSnd_symm, Nat.cast_ofNat,
    mul_one] at e₁ e₂
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) 2
  simp only [Fin.sum_univ_four, shearTranslationMove, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Equiv.coe_addRight]
  nlinarith only [hpp, hOut, e₁, e₂, hn]

/-- **The spectral gap of the shear-translation graph**, uniformly in `n`: its second eigenvalue
is at most `1 - 1 / 4096`. -/
theorem secondEigenvalue_shearTranslation_le (n : ℕ) [NeZero n] :
    (shearTranslation n).secondEigenvalue ≤ 1 - 1 / 4096 := by
  rcases subsingleton_or_nontrivial (ZMod n × ZMod n) with hV | hV
  · norm_num [secondEigenvalue_eq_zero_of_subsingleton]
  refine (secondEigenvalue_ofPerms_le (shearTranslationMove n) (c := 1 / 512)
    fun f hf ↦ ?_).trans_eq (by norm_num)
  have hP := sum_norm_sq_le_shearTranslation (fun v ↦ (f v : ℂ))
    (by exact_mod_cast (Fintype.card_mul_expect f).symm.trans (by rw [hf, mul_zero]))
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hP
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.2 Fintype.card_pos)).2 (by linarith)

/-- **The lazy shear-translation graph is an expander** uniformly in `n`: its spectral expansion is
at most `1 - 1 / 8192`. -/
theorem spectralExpansion_lazy_shearTranslation_le (n : ℕ) [NeZero n] :
    (shearTranslation n).lazy.spectralExpansion ≤ 1 - 1 / 8192 := by
  linarith [(shearTranslation n).spectralExpansion_lazy_le_one_add_secondEigenvalue_div_two,
    secondEigenvalue_shearTranslation_le n]

end Gap

end RotationMap

end Cslib
