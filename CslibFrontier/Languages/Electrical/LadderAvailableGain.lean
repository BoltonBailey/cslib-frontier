/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ImmittanceLadder

/-!
# The available gain of a passive ladder driven by a Norton source, and its bounds on boxes

A source of current `I_s` with internal admittance `y` (a Norton source, `Re y > 0`) drives a
ladder of series impedances and shunt admittances (`Cslib.Electrical.LadderRel`), and the output
port feeds a load. The source can deliver at most its **available power** `‖I_s‖² / (4 Re y)`.
The **available gain** of the ladder is the largest power the output port delivers to any load,
as a fraction of the source's available power. It is the gain of a passive stage in Friis's
cascade formula for noise.

## The available gain

Let `T = [[A, B], [C, D]]` be the transmission matrix of the ladder with the source admittance as
its first (shunt) rung (`Cslib.Electrical.ladderABCD`). The source equation
`I_s = y v₀ + i₀` and the ladder give `I_s = C v₁ + D i₁` at the output. With the **drive power**
`N = Re (D conj C)` (`Cslib.Electrical.drivePower`), every solution satisfies

  `|C|² (‖I_s‖² - 4 N Re (v₁ conj i₁)) = ‖conj C · I_s - 2 N i₁‖²`,

so the power `Re (v₁ conj i₁)` delivered at the output is at most `‖I_s‖² / (4 N)`, with equality
for `i₁ = conj C · I_s / (2 N)`. When every rung is passive (`0 ≤ Re` of its value), the power
balance of the ladder (`Cslib.Electrical.LadderRel.re_mul_conj_le`) and `det T = 1` give
`N ≥ Re y`. So the available gain is `G_A = Re y / N`
(`Cslib.Electrical.availableGain`), it lies in `(0, 1]`, every load receives at most `G_A` times
the available power (`Cslib.Electrical.re_mul_conj_le_availableGain`), and some load receives
exactly that (`Cslib.Electrical.exists_re_mul_conj_eq_availableGain`). `G_A` does not depend on
the load.

## Bounds over boxes of element values

When the element values are known only to lie in rectangles of the complex plane (tolerance
boxes, a band of frequencies, a declared source admittance), the interval product of the rungs'
box matrices (`Cslib.ComplexBox.chain`) encloses `T`, and so `N`. Interval arithmetic forgets
that one element enters several entries of `T`, and for a filter with large internal currents
the enclosure is too wide to be useful. The drive power has more structure: as a function of the
value `z` of any one rung, with the others fixed, `N` is a real quadratic in `(Re z, Im z)` whose
quadratic part is `|z|²` times `|p|² Re (Q₁₁ conj Q₁₀)` or `|p|² Re (Q₀₁ conj Q₀₀)`, where `Q` is
the transmission matrix of the rungs after it. Both are nonnegative for a passive `Q` (the power
balance again). So `N` is **convex in each rung's value** (`Cslib.Electrical.drivePower_convex`),
and its largest value over a box of values is attained with each real and imaginary part at an
end of its interval.

A certificate (`Cslib.Electrical.GainSplit`) is a tree. A `vertex` node replaces the interval of
one part of one rung by its two end points; a `bisect` node splits the interval at a rational
point; a `leaf` checks the interval enclosure. `gainGeCheck` checks a lower bound `g ≤ G_A`,
which is the upper bound `g N ≤ Re y` on a convex function, so it may use both kinds of node
(`Cslib.Electrical.gainGeCheck_sound`, `Cslib.Electrical.le_availableGain_of_gainGeCheck`).
`gainLeCheck` checks an upper bound `G_A ≤ g`, which needs a lower bound on `N`, so it uses only
bisection (`Cslib.Electrical.availableGain_le_of_gainLeCheck`). An untrusted search builds the
tree; the kernel only evaluates it.

## Main definitions

* `Cslib.Electrical.ladderABCD`, `Cslib.Electrical.drivePower`,
  `Cslib.Electrical.availableGain`.
* `Cslib.Electrical.GainSplit`, `Cslib.Electrical.gainGeCheck`, `Cslib.Electrical.gainLeCheck`.

## Main results

* `Cslib.Electrical.LadderRel.re_mul_conj_le`: the power balance of a passive ladder.
* `Cslib.Electrical.re_le_drivePower`: `Re y ≤ N`.
* `Cslib.Electrical.re_mul_conj_le_availableGain`,
  `Cslib.Electrical.exists_re_mul_conj_eq_availableGain`: the meaning of `G_A`.
* `Cslib.Electrical.drivePower_convex`: convexity in one rung's value.
* `Cslib.Electrical.le_availableGain_of_gainGeCheck`,
  `Cslib.Electrical.availableGain_le_of_gainLeCheck`: the certified bounds.

The proofs do not follow a source.
-/

public section

open Complex Matrix ComplexConjugate

namespace Cslib.Electrical

/-! ### Rung values -/

namespace Rung

/-- The value of a rung: its impedance or its admittance. -/
@[expose] def val {α : Type*} : Rung α → α
  | series z => z
  | shunt y => y

/-- The rung of the same kind with the value `b`. -/
@[expose] def withVal {α β : Type*} : Rung α → β → Rung β
  | series _, b => series b
  | shunt _, b => shunt b

@[simp] theorem val_withVal {α β : Type*} (r : Rung α) (b : β) : (r.withVal b).val = b := by
  cases r <;> rfl

@[simp] theorem withVal_val {α : Type*} (r : Rung α) : r.withVal r.val = r := by
  cases r <;> rfl

theorem BoxMem.withVal {r : Rung ComplexBox} {x : Rung ℂ} (h : BoxMem r x) {b : ComplexBox}
    {z : ℂ} (hz : b.Mem z) : BoxMem (r.withVal b) (x.withVal z) := by
  cases r <;> cases x <;> simp_all [BoxMem, Rung.withVal]

theorem BoxMem.val {r : Rung ComplexBox} {x : Rung ℂ} (h : BoxMem r x) : r.val.Mem x.val := by
  cases r <;> cases x <;> simp_all [BoxMem, Rung.val]

/-- **The power balance of a passive rung**: the power entering it is at least the power leaving
it. -/
theorem Rel.re_mul_conj_le {r : Rung ℂ} (hr : 0 ≤ r.val.re) {v₀ i₀ v₁ i₁ : ℂ}
    (h : r.Rel v₀ i₀ v₁ i₁) : (v₁ * conj i₁).re ≤ (v₀ * conj i₀).re := by
  cases r with
  | series z =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [val] at hr
    simp only [mul_re, add_re, add_im, mul_im, conj_re, conj_im]
    nlinarith [mul_nonneg hr (sq_nonneg i₀.re), mul_nonneg hr (sq_nonneg i₀.im)]
  | shunt y =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [val] at hr
    simp only [mul_re, add_re, add_im, mul_im, conj_re, conj_im, map_add, map_mul]
    nlinarith [mul_nonneg hr (sq_nonneg v₀.re), mul_nonneg hr (sq_nonneg v₀.im)]

end Rung

/-! ### The transmission matrix of a ladder -/

/-- **The transmission matrix of a ladder**: the product of its rungs' matrices. -/
@[expose] def ladderABCD (rs : List (Rung ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (rs.map Rung.abcd).prod

theorem ladderABCD_cons (r : Rung ℂ) (rs : List (Rung ℂ)) :
    ladderABCD (r :: rs) = r.abcd * ladderABCD rs := by
  simp [ladderABCD]

theorem ladderABCD_append_cons (pre suf : List (Rung ℂ)) (x : Rung ℂ) :
    ladderABCD (pre ++ x :: suf) = ladderABCD pre * x.abcd * ladderABCD suf := by
  simp [ladderABCD, List.prod_append, Matrix.mul_assoc]

private theorem mul_apply_two (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mulVec_apply_two (A : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (k : Fin 2) :
    (A *ᵥ w) k = A k 0 * w 0 + A k 1 * w 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

private theorem series_abcd (z : ℂ) : (Rung.series z).abcd 0 0 = 1 ∧ (Rung.series z).abcd 0 1 = z ∧
    (Rung.series z).abcd 1 0 = 0 ∧ (Rung.series z).abcd 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

private theorem shunt_abcd (y : ℂ) : (Rung.shunt y).abcd 0 0 = 1 ∧ (Rung.shunt y).abcd 0 1 = 0 ∧
    (Rung.shunt y).abcd 1 0 = y ∧ (Rung.shunt y).abcd 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- A ladder's transmission matrix has determinant `1`. -/
theorem det_ladderABCD (rs : List (Rung ℂ)) : (ladderABCD rs).det = 1 := by
  induction rs with
  | nil => simp [ladderABCD]
  | cons r rs ih =>
    rw [ladderABCD_cons, det_mul, ih, mul_one]
    cases r <;> simp [Rung.abcd, det_fin_two]

/-- **Every output pair is reached**: the phasors `T (v₁, i₁)` at the input and `(v₁, i₁)` at
the output are a solution of the ladder. -/
theorem ladderRel_mulVec (rs : List (Rung ℂ)) (v₁ i₁ : ℂ) :
    LadderRel rs ((ladderABCD rs *ᵥ ![v₁, i₁]) 0) ((ladderABCD rs *ᵥ ![v₁, i₁]) 1) v₁ i₁ := by
  induction rs with
  | nil => simp [LadderRel, ladderABCD]
  | cons r rs ih =>
    refine ⟨_, _, ?_, ih⟩
    rw [ladderABCD_cons, ← mulVec_mulVec]
    set w := ladderABCD rs *ᵥ ![v₁, i₁]
    cases r with
    | series z =>
      obtain ⟨h1, h2, h3, h4⟩ := series_abcd z
      simp only [Rung.Rel, mulVec_apply_two, h1, h2, h3, h4]
      exact ⟨by ring, by ring⟩
    | shunt y =>
      obtain ⟨h1, h2, h3, h4⟩ := shunt_abcd y
      simp only [Rung.Rel, mulVec_apply_two, h1, h2, h3, h4]
      exact ⟨by ring, by ring⟩

/-- **The power balance of a passive ladder**: if every rung has a value with `0 ≤ Re`, the
power entering at the input is at least the power leaving at the output. -/
theorem LadderRel.re_mul_conj_le : ∀ {rs : List (Rung ℂ)} {v₀ i₀ v₁ i₁ : ℂ},
    (∀ r ∈ rs, 0 ≤ r.val.re) → LadderRel rs v₀ i₀ v₁ i₁ →
      (v₁ * conj i₁).re ≤ (v₀ * conj i₀).re
  | [], _, _, _, _, _, ⟨rfl, rfl⟩ => le_rfl
  | r :: _, _, _, _, _, hp, ⟨_, _, hr, hL⟩ =>
    (LadderRel.re_mul_conj_le (fun r' h => hp r' (.tail _ h)) hL).trans
      (Rung.Rel.re_mul_conj_le (hp r (.head _)) hr)

/-- A solution of the ladder `a ++ b` restricts to solutions of `a` and of `b` that meet at a
common port. -/
theorem LadderRel.exists_of_append : ∀ {a b : List (Rung ℂ)} {v₀ i₀ v₁ i₁ : ℂ},
    LadderRel (a ++ b) v₀ i₀ v₁ i₁ → ∃ v i, LadderRel a v₀ i₀ v i ∧ LadderRel b v i v₁ i₁
  | [], _, _, _, _, _, h => ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | _ :: _, _, _, _, _, _, ⟨v, i, hr, h⟩ => by
    obtain ⟨vm, im, ha, hb⟩ := LadderRel.exists_of_append h
    exact ⟨vm, im, ⟨v, i, hr, ha⟩, hb⟩

/-- The two entries `Re (B conj A)` and `Re (D conj C)` of a passive ladder are nonnegative:
the output impedances with the input shorted and open have nonnegative real parts. -/
theorem ladderABCD_re_nonneg {rs : List (Rung ℂ)} (hp : ∀ r ∈ rs, 0 ≤ r.val.re) :
    0 ≤ (ladderABCD rs 0 1 * conj (ladderABCD rs 0 0)).re ∧
      0 ≤ (ladderABCD rs 1 1 * conj (ladderABCD rs 1 0)).re := by
  set T := ladderABCD rs
  have h1 := LadderRel.re_mul_conj_le hp (ladderRel_mulVec rs (-T 0 1) (T 0 0))
  have h2 := LadderRel.re_mul_conj_le hp (ladderRel_mulVec rs (T 1 1) (-T 1 0))
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h2
  have e1 : T 0 0 * -T 0 1 + T 0 1 * T 0 0 = 0 := by ring
  have e2 : T 1 0 * T 1 1 + T 1 1 * -T 1 0 = 0 := by ring
  rw [e1, zero_mul] at h1
  rw [e2, map_zero, mul_zero] at h2
  simp only [neg_mul, neg_re, zero_re, map_neg, mul_neg] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### The drive power and the available gain -/

/-- **The drive power** `Re (D conj C)` of a transmission matrix: the power that a current
`-C` entering the output delivers into the ladder when the source current is zero. -/
@[expose] noncomputable def drivePower (T : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (T 1 1 * conj (T 1 0)).re

/-- **The drive power is at least the source conductance**: for a passive ladder behind a
source admittance `y`, `Re y ≤ N`. -/
theorem re_le_drivePower {y : ℂ} {rs : List (Rung ℂ)} (hp : ∀ r ∈ rs, 0 ≤ r.val.re) :
    y.re ≤ drivePower (ladderABCD (.shunt y :: rs)) := by
  have hdet := det_ladderABCD rs
  rw [det_fin_two] at hdet
  set T := ladderABCD rs
  have h := LadderRel.re_mul_conj_le hp
    (ladderRel_mulVec rs (y * T 0 1 + T 1 1) (-(y * T 0 0 + T 1 0)))
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  have e0 : T 0 0 * (y * T 0 1 + T 1 1) + T 0 1 * -(y * T 0 0 + T 1 0) = 1 := by
    linear_combination hdet
  have e1 : T 1 0 * (y * T 0 1 + T 1 1) + T 1 1 * -(y * T 0 0 + T 1 0) = -y := by
    linear_combination (-y) * hdet
  rw [e0, e1, one_mul] at h
  obtain ⟨-, -, s3, s4⟩ := shunt_abcd y
  simp only [drivePower, ladderABCD_cons, mul_apply_two, s3, s4, one_mul]
  simp only [map_neg, mul_neg, neg_re, conj_re] at h
  linarith

/-- The identity behind the available power: for `I = c v + d i` and `N = Re (d conj c)`,
`|c|² (|I|² - 4 N Re (v conj i)) = |conj c · I - 2 N i|²`. -/
private theorem normSq_identity (c d v i : ℂ) :
    normSq (conj c * (c * v + d * i) - ((2 * (d * conj c).re : ℝ) : ℂ) * i) =
      normSq c * (normSq (c * v + d * i) - 4 * (d * conj c).re * (v * conj i).re) := by
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
    ofReal_re, ofReal_im]
  ring

/-- **The available gain** of a ladder `rs` behind a Norton source of admittance `y`:
`Re y / N`, with `N` the drive power of the ladder with `y` as its first rung. -/
@[expose] noncomputable def availableGain (y : ℂ) (rs : List (Rung ℂ)) : ℝ :=
  y.re / drivePower (ladderABCD (.shunt y :: rs))

/-- The available gain of a passive ladder behind a source with `Re y > 0` lies in `(0, 1]`. -/
theorem availableGain_mem_Ioc {y : ℂ} {rs : List (Rung ℂ)} (hy : 0 < y.re)
    (hp : ∀ r ∈ rs, 0 ≤ r.val.re) : availableGain y rs ∈ Set.Ioc 0 1 := by
  have h := re_le_drivePower (y := y) hp
  exact ⟨div_pos hy (hy.trans_le h), (div_le_one (hy.trans_le h)).2 h⟩

/-- The source current at the output: `y v₀ + i₀ = C v₁ + D i₁`. -/
private theorem source_eq {y : ℂ} {rs : List (Rung ℂ)} {v₀ i₀ v₁ i₁ : ℂ}
    (hL : LadderRel rs v₀ i₀ v₁ i₁) :
    y * v₀ + i₀ = ladderABCD (.shunt y :: rs) 1 0 * v₁ + ladderABCD (.shunt y :: rs) 1 1 * i₁ := by
  have h0 := congrFun hL.mulVec 0
  have h1 := congrFun hL.mulVec 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  obtain ⟨-, -, s3, s4⟩ := shunt_abcd y
  simp only [ladderABCD_cons, mul_apply_two, s3, s4, one_mul]
  rw [h0, h1]
  simp only [ladderABCD]
  ring

/-- **No load receives more than the available gain**: every solution of a passive ladder fed by
a Norton source of current `y v₀ + i₀` and admittance `y` (`Re y > 0`) delivers at most
`G_A ‖y v₀ + i₀‖² / (4 Re y)` at the output. -/
theorem re_mul_conj_le_availableGain {y : ℂ} {rs : List (Rung ℂ)} (hy : 0 < y.re)
    (hp : ∀ r ∈ rs, 0 ≤ r.val.re) {v₀ i₀ v₁ i₁ : ℂ} (hL : LadderRel rs v₀ i₀ v₁ i₁) :
    (v₁ * conj i₁).re ≤ availableGain y rs * (‖y * v₀ + i₀‖ ^ 2 / (4 * y.re)) := by
  have hN := hy.trans_le (re_le_drivePower (y := y) hp)
  set T := ladderABCD (.shunt y :: rs)
  have hI := source_eq (y := y) hL
  have hid := normSq_identity (T 1 0) (T 1 1) v₁ i₁
  rw [← hI] at hid
  have hc : T 1 0 ≠ 0 := by
    rintro hc
    simp [drivePower, T, hc] at hN
  have hc0 : 0 < normSq (T 1 0) := normSq_pos.2 hc
  have hle : 4 * drivePower T * (v₁ * conj i₁).re ≤ normSq (y * v₀ + i₀) := by
    have := normSq_nonneg (conj (T 1 0) * (y * v₀ + i₀) - ((2 * drivePower T : ℝ) : ℂ) * i₁)
    rw [drivePower] at this ⊢
    nlinarith
  rw [availableGain, Complex.sq_norm]
  rw [show y.re / drivePower T * (normSq (y * v₀ + i₀) / (4 * y.re)) =
    normSq (y * v₀ + i₀) / (4 * drivePower T) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Some load receives the available gain**: for every source current `I`, a solution of the
passive ladder with `y v₀ + i₀ = I` delivers exactly `G_A ‖I‖² / (4 Re y)` at the output. -/
theorem exists_re_mul_conj_eq_availableGain {y : ℂ} {rs : List (Rung ℂ)} (hy : 0 < y.re)
    (hp : ∀ r ∈ rs, 0 ≤ r.val.re) (I : ℂ) : ∃ v₀ i₀ v₁ i₁ : ℂ, LadderRel rs v₀ i₀ v₁ i₁ ∧
      y * v₀ + i₀ = I ∧ (v₁ * conj i₁).re = availableGain y rs * (‖I‖ ^ 2 / (4 * y.re)) := by
  have hN := hy.trans_le (re_le_drivePower (y := y) hp)
  set T := ladderABCD (.shunt y :: rs)
  have hc : T 1 0 ≠ 0 := by
    rintro hc
    simp [drivePower, hc] at hN
  have hN2 : ((2 * drivePower T : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * drivePower T).ne'
  set i₁ : ℂ := conj (T 1 0) * I / ((2 * drivePower T : ℝ) : ℂ)
  set v₁ : ℂ := (I - T 1 1 * i₁) / T 1 0
  have hI : T 1 0 * v₁ + T 1 1 * i₁ = I := by
    simp only [v₁]
    field_simp
    ring
  have hL := ladderRel_mulVec rs v₁ i₁
  refine ⟨_, _, v₁, i₁, hL, (source_eq hL).trans hI, ?_⟩
  have hid := normSq_identity (T 1 0) (T 1 1) v₁ i₁
  rw [hI] at hid
  have hD : (T 1 1 * conj (T 1 0)).re = drivePower T := rfl
  rw [hD] at hid
  have h0 : conj (T 1 0) * I - ((2 * drivePower T : ℝ) : ℂ) * i₁ = 0 := by
    simp only [i₁]
    rw [mul_div_cancel₀ _ hN2, sub_self]
  rw [h0, map_zero] at hid
  have hc0 : 0 < normSq (T 1 0) := normSq_pos.2 hc
  have hP : 4 * drivePower T * (v₁ * conj i₁).re = normSq I := by nlinarith
  rw [Complex.sq_norm]
  change _ = y.re / drivePower T * _
  field_simp
  linarith

/-! ### Convexity of the drive power in one rung's value -/

/-- A real function `Re ((d₀ + z d₁) conj (c₀ + z c₁))` with `0 ≤ Re (d₁ conj c₁)` is convex
in `z`. -/
private theorem quad_convex (c₀ c₁ d₀ d₁ a b : ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hK : 0 ≤ (d₁ * conj c₁).re) :
    ((d₀ + (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) * d₁) *
        conj (c₀ + (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) * c₁)).re ≤
      (1 - s) * ((d₀ + a * d₁) * conj (c₀ + a * c₁)).re +
        s * ((d₀ + b * d₁) * conj (c₀ + b * c₁)).re := by
  have e : (1 - s) * ((d₀ + a * d₁) * conj (c₀ + a * c₁)).re +
        s * ((d₀ + b * d₁) * conj (c₀ + b * c₁)).re -
      ((d₀ + (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) * d₁) *
        conj (c₀ + (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) * c₁)).re =
      s * (1 - s) * normSq (a - b) * (d₁ * conj c₁).re := by
    simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
      ofReal_re, ofReal_im, map_add, map_mul]
    ring
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (normSq_nonneg (a - b)))
    hK]

/-- **The drive power is convex in the value of one rung**, when the rungs after it are passive:
for `z = (1 - s) a + s b` with `s ∈ [0, 1]`, the drive power at `z` is at most the convex
combination of its values at `a` and `b`. -/
theorem drivePower_convex (pre suf : List (Rung ℂ)) (x : Rung ℂ)
    (hp : ∀ r ∈ suf, 0 ≤ r.val.re) (a b : ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    drivePower (ladderABCD (pre ++ x.withVal (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) :: suf)) ≤
      (1 - s) * drivePower (ladderABCD (pre ++ x.withVal a :: suf)) +
        s * drivePower (ladderABCD (pre ++ x.withVal b :: suf)) := by
  obtain ⟨hB, hD⟩ := ladderABCD_re_nonneg hp
  simp only [ladderABCD_append_cons, drivePower]
  set P := ladderABCD pre
  set Q := ladderABCD suf
  suffices ∃ (p : ℂ) (row : Fin 2), 0 ≤ (Q row 1 * conj (Q row 0)).re ∧
      ∀ (z : ℂ) (col : Fin 2), (P * (x.withVal z).abcd * Q) 1 col =
        (P 1 0 * Q 0 col + P 1 1 * Q 1 col) + z * (p * Q row col) by
    obtain ⟨p, row, hQ, hcol⟩ := this
    simp only [hcol]
    refine quad_convex _ _ _ _ a b hs0 hs1 ?_
    have : (p * Q row 1 * conj (p * Q row 0)).re =
        normSq p * (Q row 1 * conj (Q row 0)).re := by
      simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im, map_mul]
      ring
    rw [this]
    exact mul_nonneg (normSq_nonneg _) hQ
  cases x with
  | series =>
    refine ⟨P 1 0, 1, hD, fun z col => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := series_abcd z
    simp only [Rung.withVal, mul_apply_two, h1, h2, h3, h4]
    ring
  | shunt =>
    refine ⟨P 1 1, 0, hB, fun z col => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := shunt_abcd z
    simp only [Rung.withVal, mul_apply_two, h1, h2, h3, h4]
    ring

/-! ### The checked inequalities -/

/-- The real part of the first rung's value (the source conductance when the first rung is the
source admittance); `0` for the empty ladder. -/
@[expose] def headRe : List (Rung ℂ) → ℝ
  | [] => 0
  | r :: _ => r.val.re

/-- `g N - Re` of the first value is convex in one rung's value, for `g ≥ 0`. -/
private theorem target_convex {g : ℝ} (hg : 0 ≤ g) (pre suf : List (Rung ℂ)) (x : Rung ℂ)
    (hp : ∀ r ∈ suf, 0 ≤ r.val.re) (a b : ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    g * drivePower (ladderABCD (pre ++ x.withVal (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) :: suf)) -
        headRe (pre ++ x.withVal (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) :: suf) ≤
      (1 - s) * (g * drivePower (ladderABCD (pre ++ x.withVal a :: suf)) -
          headRe (pre ++ x.withVal a :: suf)) +
        s * (g * drivePower (ladderABCD (pre ++ x.withVal b :: suf)) -
          headRe (pre ++ x.withVal b :: suf)) := by
  have h := mul_le_mul_of_nonneg_left (drivePower_convex pre suf x hp a b hs0 hs1) hg
  cases pre with
  | nil =>
    simp only [List.nil_append, headRe, Rung.val_withVal, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at h ⊢
    nlinarith
  | cons r pre => simp only [List.cons_append, headRe] at h ⊢; nlinarith

/-- The real (`im = false`) or imaginary (`im = true`) part of `z`. -/
private def partOf (z : ℂ) (im : Bool) : ℝ := if im then z.im else z.re

/-- `z` with its real or imaginary part replaced by `t`. -/
private def setPart (z : ℂ) (im : Bool) (t : ℝ) : ℂ := if im then ⟨z.re, t⟩ else ⟨t, z.im⟩

/-- The lower end of the real or imaginary interval of a box. -/
@[expose] def boxLo (b : ComplexBox) (im : Bool) : ℚ := if im then b.imLo else b.reLo

/-- The upper end of the real or imaginary interval of a box. -/
@[expose] def boxHi (b : ComplexBox) (im : Bool) : ℚ := if im then b.imHi else b.reHi

/-- The box with its real or imaginary interval replaced by `[l, h]`. -/
@[expose] def boxRestrict (b : ComplexBox) (im : Bool) (l h : ℚ) : ComplexBox :=
  if im then ⟨b.reLo, b.reHi, l, h⟩ else ⟨l, h, b.imLo, b.imHi⟩

private theorem mem_boxRestrict {b : ComplexBox} {z : ℂ} (hz : b.Mem z) (im : Bool) {l h : ℚ}
    {t : ℝ} (hl : (l : ℝ) ≤ t) (hh : t ≤ h) : (boxRestrict b im l h).Mem (setPart z im t) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  cases im <;> exact ⟨by simp_all [boxRestrict, setPart], by simp_all [boxRestrict, setPart],
    by simp_all [boxRestrict, setPart], by simp_all [boxRestrict, setPart]⟩

private theorem partOf_mem {b : ComplexBox} {z : ℂ} (hz : b.Mem z) (im : Bool) :
    (boxLo b im : ℝ) ≤ partOf z im ∧ partOf z im ≤ boxHi b im := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  cases im <;> simp_all [boxLo, boxHi, partOf]

private theorem setPart_partOf (z : ℂ) (im : Bool) : setPart z im (partOf z im) = z := by
  cases im <;> simp [setPart, partOf]

/-- A point between the two end points is their convex combination. -/
private theorem setPart_convex (z : ℂ) (im : Bool) {l h t : ℝ} (hl : l ≤ t) (hh : t ≤ h) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ setPart z im t =
      ((1 - s : ℝ) : ℂ) * setPart z im l + (s : ℂ) * setPart z im h := by
  rcases eq_or_lt_of_le (hl.trans hh) with he | hlt
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have : t = l := le_antisymm (he ▸ hh) hl
    subst this; simp
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - l) / (h - l) := ⟨_, rfl⟩
    have hst : t = (1 - s) * l + s * h := by
      rw [hs]; field_simp; ring
    refine ⟨s, hs ▸ div_nonneg (by linarith) (by linarith),
      hs ▸ (div_le_one (by linarith)).2 (by linarith), ?_⟩
    apply Complex.ext <;> cases im <;> simp [setPart, hst] <;> ring

private theorem forall₂_getElem? {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {k : ℕ} {a : α} (ha : l₁[k]? = some a) :
    ∃ b, l₂[k]? = some b ∧ R a b := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have hk' : k < l₂.length := hk.trans_eq h.length_eq
  exact ⟨l₂[k], List.getElem?_eq_some_iff.2 ⟨hk', rfl⟩, by simpa using h.get hk hk'⟩

private theorem forall₂_set {α β : Type*} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ k : ℕ,
      List.Forall₂ R (l₁.set k a) (l₂.set k b)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ hl, 0 => .cons hab hl
  | _, _, .cons h hl, k + 1 => .cons h (forall₂_set hab hl k)

/-- One vertex step: if the inequality holds with rung `k`'s value at `a` and at `b`, it holds at
every convex combination of them. -/
private theorem vertex_step {g : ℝ} (hg : 0 ≤ g) {rs : List (Rung ℂ)} {k : ℕ} {x : Rung ℂ}
    (hx : rs[k]? = some x) (hp : ∀ r ∈ rs, 0 ≤ r.val.re) {a b : ℂ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hz : x.val = ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b)
    (ha : g * drivePower (ladderABCD (rs.set k (x.withVal a))) ≤
      headRe (rs.set k (x.withVal a)))
    (hb : g * drivePower (ladderABCD (rs.set k (x.withVal b))) ≤
      headRe (rs.set k (x.withVal b))) :
    g * drivePower (ladderABCD rs) ≤ headRe rs := by
  obtain ⟨hk, hxk⟩ := List.getElem?_eq_some_iff.1 hx
  have hset : ∀ y, rs.set k y = rs.take k ++ y :: rs.drop (k + 1) := fun y => by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 fun h => absurd hk h]
  have hrs : rs = rs.take k ++ x.withVal x.val :: rs.drop (k + 1) := by
    rw [Rung.withVal_val, ← hset, ← hxk, List.set_getElem_self]
  rw [hset] at ha hb
  rw [hrs, hz]
  have hsuf : ∀ r ∈ rs.drop (k + 1), 0 ≤ r.val.re := fun r h => hp r (List.mem_of_mem_drop h)
  have := target_convex hg (rs.take k) (rs.drop (k + 1)) x hsuf a b hs0 hs1
  nlinarith

/-- **The interval enclosure of the drive power**: `Re (D conj C)` lies in the real interval of
the product of the box of `D` and the conjugate box of `C`. -/
@[expose] def drivePowerBox (p : ℕ) (bs : List (Rung ComplexBox)) : ComplexBox :=
  let T := ComplexBox.chain p (bs.map Rung.boxMatrix)
  T 1 1 * (T 1 0).conj

private theorem drivePower_mem {p : ℕ} {bs : List (Rung ComplexBox)} {rs : List (Rung ℂ)}
    (h : List.Forall₂ Rung.BoxMem bs rs) :
    ((drivePowerBox p bs).reLo : ℝ) ≤ drivePower (ladderABCD rs) ∧
      drivePower (ladderABCD rs) ≤ (drivePowerBox p bs).reHi := by
  have hM : ComplexBox.MemMatrix (ComplexBox.chain p (bs.map Rung.boxMatrix)) (ladderABCD rs) :=
    ComplexBox.memMatrix_chain p (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (h.imp fun _ _ h => h.memMatrix)))
  obtain ⟨d1, d2, -, -⟩ := (hM 1 1).mul (hM 1 0).conj
  exact ⟨d1, d2⟩

/-- **A certificate tree**: `vertex k im` replaces the real (`im = false`) or imaginary
(`im = true`) interval of rung `k` by each of its end points, `bisect k im m` splits it at `m`,
and `leaf` checks the interval enclosure. -/
inductive GainSplit where
  /-- Check the interval enclosure. -/
  | leaf
  /-- Replace an interval by each of its end points. -/
  | vertex (k : ℕ) (im : Bool) (lo hi : GainSplit)
  /-- Split an interval at `m`. -/
  | bisect (k : ℕ) (im : Bool) (m : ℚ) (lo hi : GainSplit)
  deriving Repr

/-- The rungs of boxes with rung `k`'s real or imaginary interval replaced by `[l, h]`. -/
@[expose] def restrictAt (bs : List (Rung ComplexBox)) (k : ℕ) (im : Bool) (l h : ℚ) :
    List (Rung ComplexBox) :=
  match bs[k]? with
  | some r => bs.set k (r.withVal (boxRestrict r.val im l h))
  | none => bs

/-- **The check of `g ≤ G_A`** on the rungs of boxes `bs`, whose first rung is the source:
at each leaf, `0 ≤ g` and `g` times the upper end of the drive-power enclosure is at most the
least source conductance; a `vertex` split of a real interval needs its lower end `≥ 0`. -/
@[expose] def gainGeCheck (p : ℕ) (g : ℚ) : GainSplit → List (Rung ComplexBox) → Bool
  | .leaf, [] => false
  | .leaf, b :: bs => decide (0 ≤ g) && decide (g * (drivePowerBox p (b :: bs)).reHi ≤ b.val.reLo)
  | .vertex k im l h, bs =>
    match bs[k]? with
    | none => false
    | some r => decide (0 ≤ g) && (im || decide (0 ≤ r.val.reLo)) &&
        gainGeCheck p g l (restrictAt bs k im (boxLo r.val im) (boxLo r.val im)) &&
        gainGeCheck p g h (restrictAt bs k im (boxHi r.val im) (boxHi r.val im))
  | .bisect k im m l h, bs =>
    match bs[k]? with
    | none => false
    | some r => gainGeCheck p g l (restrictAt bs k im (boxLo r.val im) m) &&
        gainGeCheck p g h (restrictAt bs k im m (boxHi r.val im))

/-- **The check of `G_A ≤ g`**: at each leaf, `0 ≤ g` and the greatest source conductance is at
most `g` times the lower end of the drive-power enclosure; only `bisect` splits. -/
@[expose] def gainLeCheck (p : ℕ) (g : ℚ) : GainSplit → List (Rung ComplexBox) → Bool
  | .leaf, [] => false
  | .leaf, b :: bs => decide (0 ≤ g) && decide (b.val.reHi ≤ g * (drivePowerBox p (b :: bs)).reLo)
  | .vertex .., _ => false
  | .bisect k im m l h, bs =>
    match bs[k]? with
    | none => false
    | some r => gainLeCheck p g l (restrictAt bs k im (boxLo r.val im) m) &&
        gainLeCheck p g h (restrictAt bs k im m (boxHi r.val im))

/-- The rungs of boxes of the lower (`up = false`) or upper child of a `vertex` node at the
real or imaginary interval of rung `k`. -/
@[expose] def vertexChild (bs : List (Rung ComplexBox)) (k : ℕ) (im up : Bool) :
    List (Rung ComplexBox) :=
  match bs[k]? with
  | some r =>
    let e := if up then boxHi r.val im else boxLo r.val im
    restrictAt bs k im e e
  | none => bs

/-- **Splitting a certificate across declarations**: a `vertex` node is accepted when its own
conditions hold and both children are accepted on `vertexChild`, so the children's checks can be
separate kernel computations. -/
theorem gainGeCheck_vertex {p : ℕ} {g : ℚ} {k : ℕ} {im : Bool} {l h : GainSplit}
    {bs : List (Rung ComplexBox)}
    (hc : (decide (0 ≤ g) && bs[k]?.any fun r => im || decide (0 ≤ r.val.reLo)) = true)
    (hl : gainGeCheck p g l (vertexChild bs k im false) = true)
    (hh : gainGeCheck p g h (vertexChild bs k im true) = true) :
    gainGeCheck p g (.vertex k im l h) bs = true := by
  rcases hr : bs[k]? with _ | r
  · simp [hr] at hc
  simp only [hr, Option.any_some, Bool.and_eq_true] at hc
  simp only [vertexChild, hr, Bool.false_eq_true, ↓reduceIte] at hl hh
  simp only [gainGeCheck, hr, hc.1, hc.2, hl, hh, Bool.and_self]

/-- Membership in the rungs of boxes after a restriction of rung `k`, at the value `y`. -/
private theorem forall₂_restrictAt {bs : List (Rung ComplexBox)} {rs : List (Rung ℂ)}
    (hm : List.Forall₂ Rung.BoxMem bs rs) {k : ℕ} {r : Rung ComplexBox} (hr : bs[k]? = some r)
    {x : Rung ℂ} (hb : Rung.BoxMem r x) {im : Bool} {l h : ℚ} {t : ℝ}
    (hl : (l : ℝ) ≤ t) (hh : t ≤ h) :
    List.Forall₂ Rung.BoxMem (restrictAt bs k im l h)
      (rs.set k (x.withVal (setPart x.val im t))) := by
  simp only [restrictAt, hr]
  exact forall₂_set (hb.withVal (mem_boxRestrict hb.val im hl hh)) hm k

/-- A bisected rung keeps its value. -/
private theorem set_partOf {rs : List (Rung ℂ)} {k : ℕ} {x : Rung ℂ} (hx : rs[k]? = some x)
    (im : Bool) : rs.set k (x.withVal (setPart x.val im (partOf x.val im))) = rs := by
  obtain ⟨hk, hxk⟩ := List.getElem?_eq_some_iff.1 hx
  rw [setPart_partOf, Rung.withVal_val, ← hxk, List.set_getElem_self]

/-- Bisecting rung `k` at `m` places `rs` in either the lower or the upper restricted box list. -/
private theorem forall₂_bisect {bs : List (Rung ComplexBox)} {rs : List (Rung ℂ)}
    (hm : List.Forall₂ Rung.BoxMem bs rs) {k : ℕ} {r : Rung ComplexBox} (hr : bs[k]? = some r)
    (im : Bool) (m : ℚ) :
    List.Forall₂ Rung.BoxMem (restrictAt bs k im (boxLo r.val im) m) rs ∨
      List.Forall₂ Rung.BoxMem (restrictAt bs k im m (boxHi r.val im)) rs := by
  obtain ⟨x, hx, hb⟩ := forall₂_getElem? hm hr
  obtain ⟨hlo, hhi⟩ := partOf_mem hb.val im
  rcases le_total (partOf x.val im) m with hle | hge
  · left
    simpa [set_partOf hx] using forall₂_restrictAt hm hr hb (im := im) hlo hle
  · right
    simpa [set_partOf hx] using forall₂_restrictAt hm hr hb (im := im) hge hhi

/-- **Soundness of `gainGeCheck`**: for passive rungs in the boxes, `g N ≤ Re` of the first
value. -/
theorem gainGeCheck_sound {p : ℕ} {g : ℚ} : ∀ (t : GainSplit) {bs : List (Rung ComplexBox)}
    {rs : List (Rung ℂ)}, gainGeCheck p g t bs = true → List.Forall₂ Rung.BoxMem bs rs →
      (∀ r ∈ rs, 0 ≤ r.val.re) → (g : ℝ) * drivePower (ladderABCD rs) ≤ headRe rs
  | .leaf, [], _, h, _, _ => by simp [gainGeCheck] at h
  | .leaf, b :: bs, rs, h, hm, _ => by
    simp only [gainGeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, rs', hx, -, rfl⟩ := List.forall₂_cons_left_iff.1 hm
    have h1 := (drivePower_mem (p := p) hm).2
    have h2 := hx.val.1
    simp only [headRe]
    have hg : (0 : ℝ) ≤ g := by exact_mod_cast h.1
    have h3 : (g : ℝ) * (drivePowerBox p (b :: bs)).reHi ≤ b.val.reLo := by exact_mod_cast h.2
    nlinarith [mul_le_mul_of_nonneg_left h1 hg]
  | .vertex k im l h, bs, rs, hc, hm, hp => by
    simp only [gainGeCheck] at hc
    rcases hr : bs[k]? with _ | r <;> simp only [hr, Bool.false_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hg, hpos⟩, hcl⟩, hch⟩ := hc
    have hg : (0 : ℝ) ≤ g := by exact_mod_cast hg
    obtain ⟨x, hx, hb⟩ := forall₂_getElem? hm hr
    obtain ⟨hlo, hhi⟩ := partOf_mem hb.val im
    have hpass : ∀ t : ℝ, (boxLo r.val im : ℝ) ≤ t →
        ∀ y ∈ rs.set k (x.withVal (setPart x.val im t)), 0 ≤ y.val.re := fun t ht y hy => by
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact hp y hy
      · rcases im
        · simp only [Bool.false_eq_true, false_or] at hpos
          simp only [Rung.val_withVal, setPart]
          exact (by exact_mod_cast hpos : (0 : ℝ) ≤ r.val.reLo).trans (by simpa [boxLo] using ht)
        · simpa [setPart] using hp x (List.mem_of_getElem? hx)
    obtain ⟨s, hs0, hs1, hs⟩ := setPart_convex x.val im hlo hhi
    rw [setPart_partOf] at hs
    exact vertex_step hg hx hp hs0 hs1 hs
      (gainGeCheck_sound l hcl (forall₂_restrictAt hm hr hb le_rfl le_rfl) (hpass _ le_rfl))
      (gainGeCheck_sound h hch (forall₂_restrictAt hm hr hb le_rfl le_rfl)
        (hpass _ (hlo.trans hhi)))
  | .bisect k im m l h, bs, rs, hc, hm, hp => by
    simp only [gainGeCheck] at hc
    rcases hr : bs[k]? with _ | r <;> simp only [hr, Bool.false_eq_true, Bool.and_eq_true] at hc
    rcases forall₂_bisect hm hr im m with h' | h'
    · exact gainGeCheck_sound l hc.1 h' hp
    · exact gainGeCheck_sound h hc.2 h' hp

/-- **Soundness of `gainLeCheck`**: for rungs in the boxes, `Re` of the first value is at most
`g N`. -/
theorem gainLeCheck_sound {p : ℕ} {g : ℚ} : ∀ (t : GainSplit) {bs : List (Rung ComplexBox)}
    {rs : List (Rung ℂ)}, gainLeCheck p g t bs = true → List.Forall₂ Rung.BoxMem bs rs →
      headRe rs ≤ (g : ℝ) * drivePower (ladderABCD rs)
  | .leaf, [], _, h, _ => by simp [gainLeCheck] at h
  | .leaf, b :: bs, rs, h, hm => by
    simp only [gainLeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, rs', hx, -, rfl⟩ := List.forall₂_cons_left_iff.1 hm
    have h1 := (drivePower_mem (p := p) hm).1
    have h2 := hx.val.2.1
    simp only [headRe]
    have hg : (0 : ℝ) ≤ g := by exact_mod_cast h.1
    have h3 : (b.val.reHi : ℝ) ≤ g * (drivePowerBox p (b :: bs)).reLo := by exact_mod_cast h.2
    nlinarith [mul_le_mul_of_nonneg_left h1 hg]
  | .vertex .., _, _, h, _ => by simp [gainLeCheck] at h
  | .bisect k im m l h, bs, rs, hc, hm => by
    simp only [gainLeCheck] at hc
    rcases hr : bs[k]? with _ | r <;> simp only [hr, Bool.false_eq_true, Bool.and_eq_true] at hc
    rcases forall₂_bisect hm hr im m with h' | h'
    · exact gainLeCheck_sound l hc.1 h'
    · exact gainLeCheck_sound h hc.2 h'

/-- An accepted `gainLeCheck` has `0 ≤ g`: every leaf checks it. -/
private theorem gainLeCheck_nonneg {p : ℕ} {g : ℚ} : ∀ (t : GainSplit)
    {bs : List (Rung ComplexBox)}, gainLeCheck p g t bs = true → 0 ≤ g
  | .leaf, [], h => by simp [gainLeCheck] at h
  | .leaf, _ :: _, h => by
    simp only [gainLeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | .vertex .., _, h => by simp [gainLeCheck] at h
  | .bisect k _ _ l _, bs, h => by
    simp only [gainLeCheck] at h
    rcases hr : bs[k]? with _ | r <;> simp only [hr, Bool.false_eq_true, Bool.and_eq_true] at h
    exact gainLeCheck_nonneg l h.1

/-- **A certified lower bound on the available gain**: if `gainGeCheck` accepts the source box
`yb` followed by the rungs' boxes, then `g ≤ G_A` for every source admittance `y` in `yb` with
`Re y > 0` and every passive ladder in the boxes. -/
theorem le_availableGain_of_gainGeCheck {p : ℕ} {g : ℚ} {t : GainSplit} {yb : ComplexBox}
    {bs : List (Rung ComplexBox)} (h : gainGeCheck p g t (.shunt yb :: bs) = true) {y : ℂ}
    (hy : yb.Mem y) (hy0 : 0 < y.re) {rs : List (Rung ℂ)} (hm : List.Forall₂ Rung.BoxMem bs rs)
    (hp : ∀ r ∈ rs, 0 ≤ r.val.re) : (g : ℝ) ≤ availableGain y rs := by
  have hN := hy0.trans_le (re_le_drivePower (y := y) hp)
  have hy' : Rung.BoxMem (.shunt yb) (.shunt y) := hy
  have hs := gainGeCheck_sound t h (rs := .shunt y :: rs) (.cons hy' hm) fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hy0.le
    · exact hp r hr
  rw [availableGain, le_div_iff₀ hN]
  simpa [headRe, Rung.val] using hs

/-- **A certified upper bound on the available gain**: if `gainLeCheck` accepts, then
`G_A ≤ g` for every source admittance in `yb` with `Re y > 0` and every ladder in the boxes
(passive or not: the check itself gives `N > 0`). -/
theorem availableGain_le_of_gainLeCheck {p : ℕ} {g : ℚ} {t : GainSplit} {yb : ComplexBox}
    {bs : List (Rung ComplexBox)} (h : gainLeCheck p g t (.shunt yb :: bs) = true) {y : ℂ}
    (hy : yb.Mem y) (hy0 : 0 < y.re) {rs : List (Rung ℂ)}
    (hm : List.Forall₂ Rung.BoxMem bs rs) : availableGain y rs ≤ g := by
  have hy' : Rung.BoxMem (.shunt yb) (.shunt y) := hy
  have hs : y.re ≤ g * drivePower (ladderABCD (.shunt y :: rs)) := by
    simpa [headRe, Rung.val] using gainLeCheck_sound t h (rs := .shunt y :: rs) (.cons hy' hm)
  have hg : (0 : ℝ) ≤ g := by exact_mod_cast gainLeCheck_nonneg t h
  have hN := pos_of_mul_pos_right (hy0.trans_le hs) hg
  rw [availableGain, div_le_iff₀ hN]
  exact hs

/-! ### A lossy section bounds the available gain -/

/-- **A lossy segment bounds the available gain**: if the segment `seg` passes at most a
fraction `η` of the power entering it, in every state, then the available gain of the passive
ladder `pre ++ seg ++ post` is at most `η`. -/
theorem availableGain_le_of_segment {y : ℂ} {pre seg post : List (Rung ℂ)} {η : ℝ}
    (hy : 0 < y.re) (hp : ∀ r ∈ pre ++ seg ++ post, 0 ≤ r.val.re)
    (hseg : ∀ {v₀ i₀ v₁ i₁ : ℂ}, LadderRel seg v₀ i₀ v₁ i₁ →
      (v₁ * conj i₁).re ≤ η * (v₀ * conj i₀).re) :
    availableGain y (pre ++ seg ++ post) ≤ η := by
  obtain ⟨v₀, i₀, v₁, i₁, hL, hI, hP⟩ := exists_re_mul_conj_eq_availableGain hy hp 1
  obtain ⟨va, ia, hps, hpost⟩ := hL.exists_of_append
  obtain ⟨vb, ib, hpre, hs⟩ := hps.exists_of_append
  have hpp : ∀ r ∈ pre, 0 ≤ r.val.re := fun r hr => hp r (by simp [hr])
  have h1 := LadderRel.re_mul_conj_le (fun r hr => hp r (by simp [hr])) hpost
  have h1s := LadderRel.re_mul_conj_le (fun r hr => hp r (by simp [hr])) hs
  have h2 := re_mul_conj_le_availableGain hy hpp hpre
  have hG := (availableGain_mem_Ioc hy hpp).2
  have hGfull := (availableGain_mem_Ioc hy hp).1
  rw [hI, norm_one, one_pow] at h2
  rw [norm_one, one_pow] at hP
  have hq : 0 < 1 / (4 * y.re) := by positivity
  have hpos1 : 0 < (v₁ * conj i₁).re := hP ▸ mul_pos hGfull hq
  have hposa : 0 < (va * conj ia).re := hpos1.trans_le h1
  have hposb : 0 < (vb * conj ib).re := hposa.trans_le h1s
  have hη : 0 ≤ η := by nlinarith [hseg hs]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_of_le_one_left hq.le hG)) hη
  exact le_of_mul_le_mul_right (by linarith [hseg hs]) hq

private theorem quad_nonneg {α β γ u v : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (h : β ^ 2 ≤ 4 * α * γ) : 0 ≤ α * u ^ 2 + β * u * v + γ * v ^ 2 := by
  rcases hα.eq_or_lt with rfl | hα
  · have : β = 0 := by nlinarith [sq_nonneg β]
    subst this
    nlinarith [sq_nonneg v]
  · nlinarith [sq_nonneg (2 * α * u + β * v), mul_nonneg (sub_nonneg.2 h) (sq_nonneg v)]

private theorem piPad_eta_nonneg {g₁ r g₂ η : ℝ} (hg₁ : 0 ≤ g₁) (hr : 0 ≤ r) (hg₂ : 0 ≤ g₂)
    (hc : (η * (1 + 2 * (g₁ * r)) - 1) ^ 2 ≤ 4 * (η * (g₁ * r) + g₂ * r) * (η * (1 + g₁ * r))) :
    0 ≤ η := by
  have ha : 0 ≤ g₁ * r := mul_nonneg hg₁ hr
  have hb : 0 ≤ g₂ * r := mul_nonneg hg₂ hr
  have hpos : 0 < 1 + 2 * (g₁ * r) + 2 * (g₂ * r) * (1 + g₁ * r) := by positivity
  have h1 : η ^ 2 + 1 ≤ 2 * η * (1 + 2 * (g₁ * r) + 2 * (g₂ * r) * (1 + g₁ * r)) := by
    nlinarith [hc]
  nlinarith [sq_nonneg η]

/-- **The power efficiency of a resistive π section** (shunt conductance `g₁`, series resistance
`r`, shunt conductance `g₂`): the power leaving it is at most `η` times the power entering it,
in every state, when `(η (1 + 2 g₁ r) - 1)² ≤ 4 (η g₁ r + g₂ r) η (1 + g₁ r)`. This is the
discriminant condition for the power balance `η P_in - P_out`, a real quadratic form in the
output voltage and the current through `r`, to be nonnegative. -/
theorem LadderRel.re_mul_conj_le_of_piPad {g₁ r g₂ η : ℝ} (hg₁ : 0 ≤ g₁) (hr : 0 ≤ r)
    (hg₂ : 0 ≤ g₂)
    (hc : (η * (1 + 2 * (g₁ * r)) - 1) ^ 2 ≤ 4 * (η * (g₁ * r) + g₂ * r) * (η * (1 + g₁ * r)))
    {v₀ i₀ v₁ i₁ : ℂ}
    (h : LadderRel [.shunt (g₁ : ℂ), .series (r : ℂ), .shunt (g₂ : ℂ)] v₀ i₀ v₁ i₁) :
    (v₁ * conj i₁).re ≤ η * (v₀ * conj i₀).re := by
  have hη : 0 ≤ η := piPad_eta_nonneg hg₁ hr hg₂ hc
  obtain ⟨va, ia, ⟨h1, h2⟩, vb, ib, ⟨h3, h4⟩, vc, ic, ⟨h5, h6⟩, h7, h8⟩ := h
  have e0 : v₀ = v₁ + r * (i₁ + g₂ * v₁) := by rw [h1, h4, h5, h6, h7, h8]
  have e1 : i₀ = (i₁ + g₂ * v₁) + g₁ * v₀ := by rw [h2, h3, h6, h7, h8, ← h1]
  rw [e1, e0]
  have hα : 0 ≤ η * g₁ + g₂ := by positivity
  have hγ : 0 ≤ η * r * (1 + g₁ * r) := by positivity
  have hβ : (η * (1 + 2 * g₁ * r) - 1) ^ 2 ≤ 4 * (η * g₁ + g₂) * (η * r * (1 + g₁ * r)) := by
    nlinarith [hc]
  have q1 := quad_nonneg (u := v₁.re) (v := (i₁ + g₂ * v₁).re) hα hγ hβ
  have q2 := quad_nonneg (u := v₁.im) (v := (i₁ + g₂ * v₁).im) hα hγ hβ
  simp only [mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im] at q1 q2 ⊢
  nlinarith [q1, q2]

/-- **A resistive π section bounds the available gain**: a passive ladder containing a π section
of power efficiency `η` has `G_A ≤ η` from every Norton source, whatever its other rungs are
(so at every frequency, for reactive rungs). -/
theorem availableGain_le_of_piPad {y : ℂ} {pre post : List (Rung ℂ)} {g₁ r g₂ η : ℝ}
    (hy : 0 < y.re) (hpre : ∀ x ∈ pre, 0 ≤ x.val.re) (hpost : ∀ x ∈ post, 0 ≤ x.val.re)
    (hg₁ : 0 ≤ g₁) (hr : 0 ≤ r) (hg₂ : 0 ≤ g₂)
    (hc : (η * (1 + 2 * (g₁ * r)) - 1) ^ 2 ≤ 4 * (η * (g₁ * r) + g₂ * r) * (η * (1 + g₁ * r))) :
    availableGain y (pre ++ [.shunt (g₁ : ℂ), .series (r : ℂ), .shunt (g₂ : ℂ)] ++ post) ≤ η := by
  refine availableGain_le_of_segment hy ?_ (LadderRel.re_mul_conj_le_of_piPad hg₁ hr hg₂ hc)
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hx | rfl | rfl | rfl) | hx
  · exact hpre x hx
  · simpa [Rung.val] using hg₁
  · simpa [Rung.val] using hr
  · simpa [Rung.val] using hg₂
  · exact hpost x hx

/-! ### Example: a lossy section behind an uncertain source -/

/-- A synthetic source admittance: conductance `1/60 … 1/40 S`, susceptance `0 … 1 mS`. -/
private def demoSource : ComplexBox := ⟨1 / 60, 1 / 40, 0, 1 / 1000⟩

/-- A synthetic series inductor (`45 … 55 Ω` of reactance, `0 … 2 Ω` of loss), a shunt capacitor
(`18 … 22 mS`, `0 … 0.4 mS` of loss) and a `100 Ω` shunt resistor. -/
private def demoBoxes : List (Rung ComplexBox) :=
  [.series ⟨0, 2, 45, 55⟩, .shunt ⟨0, 4 / 10000, 18 / 1000, 22 / 1000⟩,
    .shunt ⟨1 / 100, 1 / 100, 0, 0⟩]

/-- Eight vertex leaves: the source conductance, then the two susceptances. -/
private def demoLower : GainSplit :=
  .vertex 0 false (.vertex 2 true (.vertex 1 true .leaf .leaf) (.vertex 1 true .leaf .leaf))
    (.vertex 2 true (.vertex 1 true .leaf .leaf) (.vertex 1 true .leaf .leaf))

private theorem demo_mem {z y : ℂ} (hz : ComplexBox.Mem ⟨0, 2, 45, 55⟩ z)
    (hy : ComplexBox.Mem ⟨0, 4 / 10000, 18 / 1000, 22 / 1000⟩ y) :
    List.Forall₂ Rung.BoxMem demoBoxes [.series z, .shunt y, .shunt (1 / 100)] :=
  .cons hz (.cons hy (.cons (show ComplexBox.Mem ⟨1 / 100, 1 / 100, 0, 0⟩ (1 / 100 : ℂ) by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) .nil))

private theorem demo_passive {z y : ℂ} (hz : ComplexBox.Mem ⟨0, 2, 45, 55⟩ z)
    (hy : ComplexBox.Mem ⟨0, 4 / 10000, 18 / 1000, 22 / 1000⟩ y) :
    ∀ r ∈ [Rung.series z, .shunt y, .shunt (1 / 100)], 0 ≤ r.val.re := by
  have h1 : (0 : ℝ) ≤ z.re := by simpa using hz.1
  have h2 : (0 : ℝ) ≤ y.re := by simpa using hy.1
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl | rfl) <;> simp [Rung.val, h1, h2]

/-- For every source and part value in the boxes, the available gain lies in `[0.43, 0.9]`: the
lower end by eight vertex leaves, checked in two halves joined by `gainGeCheck_vertex`; the upper
end by one bisection of the source conductance. -/
private example {ys z y : ℂ} (hs : demoSource.Mem ys) (hz : ComplexBox.Mem ⟨0, 2, 45, 55⟩ z)
    (hy : ComplexBox.Mem ⟨0, 4 / 10000, 18 / 1000, 22 / 1000⟩ y) :
    ((43 / 100 : ℚ) : ℝ) ≤ availableGain ys [.series z, .shunt y, .shunt (1 / 100)] ∧
      availableGain ys [.series z, .shunt y, .shunt (1 / 100)] ≤ ((9 / 10 : ℚ) : ℝ) := by
  have hs0 : 0 < ys.re := lt_of_lt_of_le (by norm_num [demoSource]) hs.1
  have hlo : gainGeCheck 30 (43 / 100) demoLower (.shunt demoSource :: demoBoxes) = true :=
    gainGeCheck_vertex (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact ⟨le_availableGain_of_gainGeCheck hlo hs hs0 (demo_mem hz hy) (demo_passive hz hy),
    availableGain_le_of_gainLeCheck (p := 30) (t := .bisect 0 false (1 / 48) .leaf .leaf)
      (by decide +kernel) hs hs0 (demo_mem hz hy)⟩

/-- A π section of two `100 Ω` shunt resistors around a `100 Ω` series resistor passes at most a
tenth of the power: behind the example's ladder, followed by any passive ladder `post`, the
available gain is at most `0.1` for every source with `Re y > 0`, at every frequency. -/
private example {ys z y : ℂ} {post : List (Rung ℂ)} (hs0 : 0 < ys.re)
    (hz : ComplexBox.Mem ⟨0, 2, 45, 55⟩ z)
    (hy : ComplexBox.Mem ⟨0, 4 / 10000, 18 / 1000, 22 / 1000⟩ y)
    (hpost : ∀ x ∈ post, 0 ≤ x.val.re) :
    availableGain ys ([.series z, .shunt y] ++
      [.shunt ((1 / 100 : ℝ) : ℂ), .series ((100 : ℝ) : ℂ), .shunt ((1 / 100 : ℝ) : ℂ)] ++ post) ≤
      1 / 10 :=
  availableGain_le_of_piPad hs0
    (fun x hx => demo_passive hz hy x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto)) hpost
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Cslib.Electrical
