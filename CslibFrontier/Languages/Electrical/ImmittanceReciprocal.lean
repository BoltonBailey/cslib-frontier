/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.PortImmittance

/-!
# The rectangle of immittance bounds and the reciprocal of a reactance-dominated rectangle

`ImmittanceBounds` of `CslibFrontier.Languages.Electrical.PortImmittance` bound the real part,
the imaginary part and the modulus of an impedance or an admittance. When all four bounds on the
real and imaginary parts are given they form a rectangle (`ImmittanceBounds.box?`), a
`ComplexBox` of `CslibFrontier.Foundations.Analysis.Complex.RationalBox` that contains every value
satisfying the bounds (`ImmittanceBounds.Holds.mem_of_box?`).

`ImmittanceBounds.inv` bounds `1 / ‖z‖²` separately from `Re z` and `Im z`, which cubes the
relative width of a reactance's range. For a rectangle with `0 ≤ Re z` whose reactance has one
sign and at least the largest resistance in modulus, `Re z⁻¹ = x / (x² + y²)` and
`|Im z⁻¹| = |y| / (x² + y²)` are monotone in `x` and in `|y|`, so the exact ranges are read off
the corners: `ImmittanceBounds.invReactive`, sound by `ImmittanceBounds.Holds.invReactive`. This
covers a capacitor or an inductor away from its self-resonance.

## Main definitions

* `Cslib.Electrical.ImmittanceBounds.box?`, `Cslib.Electrical.ImmittanceBounds.invReactive`.

## Main results

* `Cslib.Electrical.ImmittanceBounds.Holds.mem_of_box?`: a value satisfying bounds lies in their
  rectangle.
* `Cslib.Electrical.ImmittanceBounds.Holds.invReactive`: the reactance-dominated reciprocal.

The proofs do not follow a source.
-/

public section

open Complex

namespace Cslib.Electrical

/-! ### The rectangle of bounds -/

/-- **The rectangle of bounds**, when all four bounds on the real and imaginary parts are given. -/
@[expose] def ImmittanceBounds.box? (E : ImmittanceBounds) : Option ComplexBox :=
  match E.reLo, E.reHi, E.imLo, E.imHi with
  | some a, some b, some c, some d => some ⟨a, b, c, d⟩
  | _, _, _, _ => none

/-- A value that satisfies bounds lies in their rectangle. -/
theorem ImmittanceBounds.Holds.mem_of_box? {E : ImmittanceBounds} {z : ℂ} (h : E.Holds z)
    {b : ComplexBox} (hb : E.box? = some b) : b.Mem z := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  unfold ImmittanceBounds.box? at hb
  rcases ha : E.reLo with _ | a <;> rcases hb' : E.reHi with _ | b' <;>
    rcases hc : E.imLo with _ | c <;> rcases hd : E.imHi with _ | d <;>
    simp only [ha, hb', hc, hd, reduceCtorEq, Option.some.injEq] at hb
  subst hb
  exact ⟨h1 a ha, h2 b' hb', h3 c hc, h4 d hd⟩

/-! ### The reciprocal of a reactance-dominated rectangle -/

/-- `u / (u² + v²)` increases with `u` while `u ≤ v`. -/
private theorem frac_le_frac_left {u u' v : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') (hv : u' ≤ v)
    (hv0 : 0 < v) : u / (u ^ 2 + v ^ 2) ≤ u' / (u' ^ 2 + v ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 (mul_le_mul (huu.trans hv) hv (hu.trans huu) hv0.le))
    (sub_nonneg.2 huu)]

/-- `u / (u² + v²)` decreases with `u` while `v ≤ u`. -/
private theorem frac_le_frac_left' {u u' v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (huu : u ≤ u')
    (hu0 : 0 < u) : u' / (u' ^ 2 + v ^ 2) ≤ u / (u ^ 2 + v ^ 2) := by
  have hu' : 0 < u' := hu0.trans_le huu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 huu)
    (sub_nonneg.2 (mul_le_mul hvu (hvu.trans huu) hv hu0.le))]

/-- `u / (u² + v²)` decreases with `|v|`. -/
private theorem frac_le_frac_right {u v v' : ℝ} (hu : 0 ≤ u) (hvv : v ^ 2 ≤ v' ^ 2)
    (h0 : 0 < u ^ 2 + v ^ 2) : u / (u ^ 2 + v' ^ 2) ≤ u / (u ^ 2 + v ^ 2) :=
  div_le_div_of_nonneg_left hu h0 (by linarith)

/-- The four bounds of `x / (x² + t²)` and `t / (x² + t²)` on a rectangle `x ∈ [a, b]`,
`t ∈ [y₁, y₂]` with `0 ≤ a` and `b ≤ y₁`, `0 < y₁`. -/
private theorem recip_bounds {a b y₁ y₂ x t : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hby : b ≤ y₁) (hy0 : 0 < y₁) (hy1 : y₁ ≤ t) (hty : t ≤ y₂) :
    a / (a ^ 2 + y₂ ^ 2) ≤ x / (x ^ 2 + t ^ 2) ∧ x / (x ^ 2 + t ^ 2) ≤ b / (b ^ 2 + y₁ ^ 2) ∧
      y₂ / (y₂ ^ 2 + b ^ 2) ≤ t / (t ^ 2 + x ^ 2) ∧
        t / (t ^ 2 + x ^ 2) ≤ y₁ / (y₁ ^ 2 + a ^ 2) := by
  have ht0 : 0 < t := hy0.trans_le hy1
  have hx0 : 0 ≤ x := ha.trans hax
  have hsq (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) : p ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hp hpq 2
  refine ⟨(frac_le_frac_left ha hax (hxb.trans (hby.trans (hy1.trans hty)))
      (ht0.trans_le hty)).trans (frac_le_frac_right hx0 (hsq _ _ ht0.le hty) (by positivity)),
    (frac_le_frac_left hx0 hxb (hby.trans hy1) ht0).trans
      (frac_le_frac_right (hx0.trans hxb) (hsq _ _ hy0.le hy1) (by positivity)), ?_, ?_⟩
  · exact (frac_le_frac_left' (hx0.trans hxb) (hby.trans hy1) hty ht0).trans
      (frac_le_frac_right ht0.le (hsq _ _ hx0 hxb) (by positivity))
  · exact (frac_le_frac_right ht0.le (hsq _ _ ha hax) (by positivity)).trans
      (frac_le_frac_left' ha ((hax.trans hxb).trans hby) hy1 hy0)

/-- **The reciprocal of a reactance-dominated rectangle.** If the bounds give a rectangle
`Re z ∈ [a, b]`, `Im z ∈ [c, d]` with `0 ≤ a` whose reactance has one sign and at least the
greatest resistance in modulus (`b ≤ |Im z|`), then `Re z⁻¹ = x / (x² + y²)` and
`|Im z⁻¹| = |y| / (x² + y²)` are monotone in `x` and in `|y|` on it, and their exact ranges are
read off the corners; otherwise there are no bounds. Unlike `ImmittanceBounds.inv`, which bounds
`1 / ‖z‖²` separately from `Re z` and `Im z`, this keeps the width of the reactance's range:
for a capacitor or an inductor far from its self-resonance, the susceptance range is that of the
reactance, not its cube. -/
@[expose] def ImmittanceBounds.invReactive (E : ImmittanceBounds) : ImmittanceBounds :=
  match E.box? with
  | some ⟨a, b, c, d⟩ =>
    if 0 ≤ a ∧ 0 < c ∧ b ≤ c then
      ⟨some (a / (a ^ 2 + d ^ 2)), some (b / (b ^ 2 + c ^ 2)), some (-(c / (c ^ 2 + a ^ 2))),
        some (-(d / (d ^ 2 + b ^ 2))), none, none⟩
    else if 0 ≤ a ∧ d < 0 ∧ b ≤ -d then
      ⟨some (a / (a ^ 2 + c ^ 2)), some (b / (b ^ 2 + d ^ 2)), some (-(c / (c ^ 2 + b ^ 2))),
        some (-(d / (d ^ 2 + a ^ 2))), none, none⟩
    else {}
  | none => {}

/-- **The reactance-dominated reciprocal is sound**: if `z` satisfies `E`, then `z⁻¹` satisfies
`E.invReactive`. -/
theorem ImmittanceBounds.Holds.invReactive {E : ImmittanceBounds} {z : ℂ} (h : E.Holds z) :
    E.invReactive.Holds z⁻¹ := by
  unfold ImmittanceBounds.invReactive
  rcases hb : E.box? with _ | ⟨a, b, c, d⟩
  · simp [ImmittanceBounds.Holds]
  obtain ⟨h1, h2, h3, h4⟩ := h.mem_of_box? hb
  dsimp only at h1 h2 h3 h4
  have hre : z⁻¹.re = z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [inv_re, normSq_apply]; ring_nf
  have him : z⁻¹.im = -(z.im / (z.im ^ 2 + z.re ^ 2)) := by
    rw [inv_im, normSq_apply, neg_div]; ring_nf
  dsimp only
  split_ifs with hp hn
  · obtain ⟨ha, hc, hbc⟩ := hp
    obtain ⟨r1, r2, r3, r4⟩ := recip_bounds (x := z.re) (t := z.im) (by exact_mod_cast ha) h1 h2
      (by exact_mod_cast hbc) (by exact_mod_cast hc) h3 h4
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, nofun, nofun⟩ <;>
      cases he <;> push_cast <;> [rw [hre]; rw [hre]; rw [him]; rw [him]] <;> linarith
  · obtain ⟨ha, hd, hbd⟩ := hn
    have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
    obtain ⟨r1, r2, r3, r4⟩ := recip_bounds (x := z.re) (t := -z.im) (y₁ := -d) (y₂ := -c)
      (by exact_mod_cast ha) h1 h2 (by exact_mod_cast hbd) (by linarith) (by linarith)
      (by linarith)
    simp only [neg_sq, neg_div] at r1 r2 r3 r4
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, nofun, nofun⟩ <;>
      cases he <;> push_cast <;> [rw [hre]; rw [hre]; rw [him]; rw [him]] <;> linarith
  · simp [ImmittanceBounds.Holds]

end Cslib.Electrical
