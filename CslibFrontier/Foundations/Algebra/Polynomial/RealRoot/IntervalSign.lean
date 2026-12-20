/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RatPoly

/-!
# Kernel-checked sign conditions for rational polynomials on intervals

For a rational coefficient list `cs` and a closed rational interval `[a, b]`, or a half-line
`[a, ∞)` (`hi = none`), two Boolean checks decide sign conditions of the real polynomial
`p = (ofCoeffList cs).map (algebraMap ℚ ℝ)` on the whole interval from finitely many rational
evaluations of `p`, `p'` and the Sturm sequence `Cslib.RealRoot.sturmSeqList cs`.

* `Cslib.RealRoot.rootFreeOn cs a hi`: `p` has no root on the interval. It checks `p a ≠ 0`,
  `p b ≠ 0` and that the Sturm sign variations agree at `a` and `b`, so that no root lies in
  `(a, b]`.
* `Cslib.RealRoot.nonnegOn cs a hi`: `0 ≤ p` on the interval. It checks `p a ≥ 0`, `p b ≥ 0`,
  that neither endpoint is a multiple root (`p ≠ 0` or `p' ≠ 0` there), that the Sturm count on
  `(a, b]` is `1` if `p b = 0` and `0` otherwise, so that no root lies in the open interval, and
  that `p` is positive at the midpoint. A root of odd multiplicity strictly inside the interval
  changes the sign, so nothing is lost by excluding interior roots; a root of even multiplicity
  inside the interval (a tangency) is rejected, and so is a multiple root at an endpoint.

The Sturm count is the general form of Sturm's theorem,
`Polynomial.sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero`, which needs no
squarefree hypothesis: it applies because the multiple-root divisor `gcd p p'` does not vanish at
an endpoint where `p` or `p'` does not.

For the half-line, the right endpoint is `b = max (a + 1) B` (or `max a B` for `rootFreeOn`) with
the Cauchy bound `B = Cslib.RealRoot.cauchyBoundNat cs`, beyond which `p` has no root
(`Cslib.RealRoot.abs_lt_cauchyBoundNat_of_isRoot`), and the sign at `b` decides the sign on
`[b, ∞)`.

## Main definitions

* `Cslib.RealRoot.rootFreeOn`, `Cslib.RealRoot.nonnegOn`: the checks.
* `Cslib.RealRoot.posOn`: positivity on the interval, through `rootFreeOn` and the sign at `a`.
* `Cslib.RealRoot.negIcc`: negativity on a closed interval, through `nonnegOn` of the negation.

## Main results

* `Cslib.RealRoot.eval_ne_zero_of_rootFreeOn`, `Cslib.RealRoot.eval_nonneg_of_nonnegOn`: their
  soundness over `ℝ`.
* `Cslib.RealRoot.aeval_ratCast`: values at rational points are the rationals `evalAt`.
* `Cslib.RealRoot.eval_pos_of_nonnegOn`: an accepted `nonnegOn` check also proves positivity
  strictly inside the interval.
* `Cslib.RealRoot.eval_neg_of_negIcc`: soundness of `negIcc`.
* `Cslib.RealRoot.eval_pos_of_posOn`: soundness of `posOn`.
-/

public section

namespace Cslib.RealRoot

open Polynomial Set

/-- The interval `[a, b]`, or `[a, ∞)` when `hi = none`, as a set of reals. -/
@[expose] def bandSet (a : ℚ) (hi : Option ℚ) : Set ℝ :=
  {x | (a : ℝ) ≤ x ∧ ∀ b ∈ hi, x ≤ (b : ℝ)}

/-- The value at `x` of the polynomial with coefficient list `cs`, as a rational. -/
@[expose, reducible] def evalAt (cs : List ℚ) (x : ℚ) : ℚ := evalCoeffList x cs

/-- Whether `x` is not a multiple root of `cs`: the value or the derivative is nonzero there. -/
@[expose] def notMultipleRootAt (cs : List ℚ) (x : ℚ) : Bool :=
  evalAt cs x != 0 || evalAt (CoeffList.deriv cs) x != 0

/-- The check of `rootFreeOn` on a closed interval `[a, b]`. -/
@[expose] def rootFreeIcc (cs : List ℚ) (a b : ℚ) : Bool :=
  let seq := sturmSeqList cs
  decide (a ≤ b) && evalAt cs a != 0 && evalAt cs b != 0 &&
    sturmVariationsList seq a == sturmVariationsList seq b

/-- The check of `nonnegOn` on a closed interval `[a, b]`. -/
@[expose] def nonnegIcc (cs : List ℚ) (a b : ℚ) : Bool :=
  let seq := sturmSeqList cs
  decide (a < b) && decide (0 ≤ evalAt cs a) && decide (0 ≤ evalAt cs b) &&
    notMultipleRootAt cs a && notMultipleRootAt cs b &&
    sturmVariationsList seq a - sturmVariationsList seq b ==
      (if evalAt cs b = 0 then 1 else 0) &&
    decide (0 < evalAt cs ((a + b) / 2))

/-- **No root on an interval.** Whether the polynomial with coefficient list `cs` has no real root
on `[a, b]`, or on `[a, ∞)` when `hi = none`. -/
@[expose] def rootFreeOn (cs : List ℚ) (a : ℚ) : Option ℚ → Bool
  | some b => rootFreeIcc cs a b
  | none => rootFreeIcc cs a (max a (cauchyBoundNat cs))

/-- **Nonnegativity on an interval.** Whether the polynomial with coefficient list `cs` is
nonnegative on `[a, b]`, or on `[a, ∞)` when `hi = none`. -/
@[expose] def nonnegOn (cs : List ℚ) (a : ℚ) : Option ℚ → Bool
  | some b => nonnegIcc cs a b
  | none =>
    let b := max (a + 1) (cauchyBoundNat cs)
    nonnegIcc cs a b && decide (0 < evalAt cs b)

/-- **Positivity on an interval.** Whether the polynomial with coefficient list `cs` is positive
on `[a, b]`, or on `[a, ∞)` when `hi = none`: it has no root there and is positive at `a`. -/
@[expose] def posOn (cs : List ℚ) (a : ℚ) (hi : Option ℚ) : Bool :=
  rootFreeOn cs a hi && decide (0 < evalAt cs a)

/-- **Negativity on a closed interval.** Whether the polynomial with coefficient list `cs` is
negative on `[a, b]`: it is negative at both ends, and `nonnegOn` accepts its negation, which is
then positive inside the interval. -/
@[expose] def negIcc (cs : List ℚ) (a b : ℚ) : Bool :=
  decide (evalAt cs a < 0) && decide (evalAt cs b < 0) && nonnegOn (CoeffList.neg cs) a (some b)

/-! ### Soundness -/

section Soundness

variable {cs : List ℚ}

private noncomputable abbrev realPoly (cs : List ℚ) : ℝ[X] := (ofCoeffList cs).map (algebraMap ℚ ℝ)

private theorem eval_ratCast (cs : List ℚ) (x : ℚ) :
    (realPoly cs).eval (x : ℝ) = (evalAt cs x : ℝ) := by
  simpa only [realPoly, eval_map, eval_ofCoeffList, eq_ratCast] using
    eval₂_hom (p := ofCoeffList cs) (algebraMap ℚ ℝ) x

/-- The value at a rational point of the real polynomial with coefficient list `cs` is the rational
`evalAt cs x`. -/
theorem aeval_ratCast (cs : List ℚ) (x : ℚ) :
    aeval (x : ℝ) (ofCoeffList cs) = (evalAt cs x : ℝ) := by
  simpa only [eval_map_algebraMap] using eval_ratCast cs x

private theorem ne_zero_of_eval_ne_zero {x : ℚ} (h : evalAt cs x ≠ 0) : (realPoly cs) ≠ 0 :=
  fun h0 => h <| by simpa only [h0, eval_zero, Rat.cast_eq_zero] using (eval_ratCast cs x).symm

private theorem gcd_eval_ne_zero {x : ℚ} (h : notMultipleRootAt cs x = true) :
    (open Classical in
      EuclideanDomain.gcd (realPoly cs) (derivative (realPoly cs))).eval (x : ℝ) ≠ 0 := by
  classical
  intro hg
  have hdvd {p : ℝ[X]} :
      EuclideanDomain.gcd (realPoly cs) (derivative (realPoly cs)) ∣ p → p.eval (x : ℝ) = 0 :=
    fun ⟨_, hq⟩ => by rw [hq, eval_mul, hg, zero_mul]
  simp only [notMultipleRootAt, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine h.elim
    (fun h => h (Rat.cast_eq_zero.1 <| eval_ratCast cs x ▸ hdvd (EuclideanDomain.gcd_dvd_left _ _)))
    (fun h => h (Rat.cast_eq_zero.1 <| by
      simpa only [derivative_map, ← CoeffList.ofCoeffList_deriv, eval_ratCast] using
        hdvd (EuclideanDomain.gcd_dvd_right _ _)))

/-- The Sturm count on `(a, b]` with endpoints that are not multiple roots. -/
private theorem card_roots_eq {a b : ℚ} (hab : a ≤ b) (hP : (realPoly cs) ≠ 0)
    (ha : notMultipleRootAt cs a = true) (hb : notMultipleRootAt cs b = true) :
    sturmVariationsList (sturmSeqList cs) a - sturmVariationsList (sturmSeqList cs) b =
      ((realPoly cs).roots.toFinset.filter (fun r => (a : ℝ) < r ∧ r ≤ b)).card := by
  rw [sturmVariationsList_eq_sturmVariations, sturmVariationsList_eq_sturmVariations]
  exact sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero hP (Rat.cast_le.2 hab)
    (gcd_eval_ne_zero ha) (gcd_eval_ne_zero hb)

private theorem mem_filter_roots {a b : ℚ} (hP : (realPoly cs) ≠ 0) {r : ℝ} (har : (a : ℝ) < r)
    (hrb : r ≤ b) (hr : (realPoly cs).eval r = 0) :
    r ∈ (realPoly cs).roots.toFinset.filter (fun r => (a : ℝ) < r ∧ r ≤ b) :=
  Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((mem_roots hP).2 hr), har, hrb⟩

/-- An accepted `rootFreeIcc` check: no root on `[a, b]`. -/
private theorem eval_ne_zero_of_rootFreeIcc {a b : ℚ} (h : rootFreeIcc cs a b = true) {x : ℝ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ b) : (realPoly cs).eval x ≠ 0 := by
  simp only [rootFreeIcc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hab, ha⟩, hb⟩, hV⟩ := h
  intro hx
  rcases hax.eq_or_lt with rfl | hax
  · exact ha (Rat.cast_eq_zero.1 (eval_ratCast cs a ▸ hx))
  · have hP := ne_zero_of_eval_ne_zero ha
    have h0 := (card_roots_eq hab hP (by simp [notMultipleRootAt, ha])
      (by simp [notMultipleRootAt, hb])).symm.trans (by rw [hV, Nat.sub_self])
    exact Finset.notMem_empty x (Finset.card_eq_zero.1 h0 ▸ mem_filter_roots hP hax hxb hx)

/-- A polynomial without roots on an order-connected set that is positive at one point of it is
positive on all of it. -/
private theorem pos_of_no_root {s : Set ℝ} (hs : s.OrdConnected) {m x : ℝ} (hm : m ∈ s)
    (hx : x ∈ s) (hpm : 0 < (realPoly cs).eval m) (hroot : ∀ y ∈ s, (realPoly cs).eval y ≠ 0) :
    0 < (realPoly cs).eval x := by
  by_contra hneg
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (a := x) (b := m)
    (realPoly cs).continuous.continuousOn (mem_uIcc.2 (Or.inl ⟨not_lt.1 hneg, hpm.le⟩))
  exact hroot c (hs.uIcc_subset hx hm hc) hc0

/-- An accepted `nonnegIcc` check: `0 ≤ p` on `[a, b]`, and `0 < p` on `(a, b)`. -/
private theorem eval_pos_of_nonnegIcc {a b : ℚ} (h : nonnegIcc cs a b = true) {x : ℝ}
    (hax : (a : ℝ) < x) (hxb : x < b) : 0 < (realPoly cs).eval x := by
  simp only [nonnegIcc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hab, -⟩, -⟩, ha⟩, hb⟩, hV⟩, hmid⟩ := h
  have hP := ne_zero_of_eval_ne_zero hmid.ne'
  refine pos_of_no_root ordConnected_Ioo (m := (((a + b) / 2 : ℚ) : ℝ))
    ⟨Rat.cast_lt.2 (by linarith), Rat.cast_lt.2 (by linarith)⟩ ⟨hax, hxb⟩
    (eval_ratCast cs _ ▸ Rat.cast_pos.2 hmid) fun y ⟨hay, hyb⟩ hy => ?_
  have hy_mem := mem_filter_roots hP hay hyb.le hy
  have hcard := (card_roots_eq hab.le hP ha hb).symm.trans hV
  split_ifs at hcard with hb0
  · exact hyb.ne (Finset.card_le_one.1 hcard.le y hy_mem b
      (mem_filter_roots hP (Rat.cast_lt.2 hab) le_rfl (by rw [eval_ratCast, hb0, Rat.cast_zero])))
  · exact Finset.notMem_empty y (Finset.card_eq_zero.1 hcard ▸ hy_mem)

private theorem eval_ne_zero_of_cauchy_le {x : ℝ} {q : ℚ} (hq : evalAt cs q ≠ 0)
    (hx : ((cauchyBoundNat cs : ℚ) : ℝ) ≤ x) : (realPoly cs).eval x ≠ 0 := fun h0 =>
  not_lt_of_ge (by simpa only [Rat.cast_natCast] using hx) <| (le_abs_self x).trans_lt <|
    abs_lt_cauchyBoundNat_of_isRoot (fun h => hq (by simp [evalAt, ← eval_ofCoeffList, h])) h0

/-- **Soundness of `rootFreeOn`.** An accepted check proves that the real polynomial has no root
on `[a, b]`, or on `[a, ∞)` when `hi = none`. -/
theorem eval_ne_zero_of_rootFreeOn {a : ℚ} {hi : Option ℚ} (h : rootFreeOn cs a hi = true)
    {x : ℝ} (hx : x ∈ bandSet a hi) : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval x ≠ 0 := by
  cases hi with
  | some b => exact eval_ne_zero_of_rootFreeIcc h hx.1 (hx.2 b rfl)
  | none =>
    rcases le_or_gt x (max a (cauchyBoundNat cs) : ℚ) with hxb | hxb
    · exact eval_ne_zero_of_rootFreeIcc h hx.1 hxb
    · simp only [rootFreeOn, rootFreeIcc, Bool.and_eq_true, bne_iff_ne] at h
      exact eval_ne_zero_of_cauchy_le h.1.1.2 ((Rat.cast_le.2 (le_max_right a _)).trans hxb.le)

/-- **Soundness of `posOn`.** An accepted check proves that the real polynomial is positive on
`[a, b]`, or on `[a, ∞)` when `hi = none`. -/
theorem eval_pos_of_posOn {a : ℚ} {hi : Option ℚ} (h : posOn cs a hi = true) {x : ℝ}
    (hx : x ∈ bandSet a hi) : 0 < aeval x (ofCoeffList cs) := by
  simp only [posOn, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← eval_map_algebraMap]
  exact pos_of_no_root (s := bandSet a hi)
    ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, fun b hb => hz.2.trans (hy.2 b hb)⟩⟩
    ⟨le_rfl, fun b hb => hx.1.trans (hx.2 b hb)⟩ hx
    (eval_ratCast cs a ▸ Rat.cast_pos.2 h.2) fun _ => eval_ne_zero_of_rootFreeOn h.1

/-- **Strict positivity inside the interval.** An accepted `nonnegOn` check proves that the real
polynomial is positive on `(a, b)`, or on `(a, ∞)` when `hi = none`: only the endpoints can be
roots. -/
theorem eval_pos_of_nonnegOn {a : ℚ} {hi : Option ℚ} (h : nonnegOn cs a hi = true) {x : ℝ}
    (hax : (a : ℝ) < x) (hxb : ∀ b ∈ hi, x < (b : ℝ)) :
    0 < ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval x := by
  cases hi with
  | some b => exact eval_pos_of_nonnegIcc h hax (hxb b rfl)
  | none =>
    simp only [nonnegOn, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_or_ge x (max (a + 1) (cauchyBoundNat cs) : ℚ) with hxb | hxb
    · exact eval_pos_of_nonnegIcc h.1 hax hxb
    · exact pos_of_no_root ordConnected_Ici le_rfl hxb (eval_ratCast cs _ ▸ Rat.cast_pos.2 h.2)
        fun _ hy => eval_ne_zero_of_cauchy_le h.2.ne' ((Rat.cast_le.2 (le_max_right _ _)).trans hy)

/-- **Soundness of `negIcc`.** An accepted check proves that the real polynomial is negative on
`[a, b]`. -/
theorem eval_neg_of_negIcc {a b : ℚ} (h : negIcc cs a b = true) {x : ℝ} (hax : (a : ℝ) ≤ x)
    (hxb : x ≤ b) : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval x < 0 := by
  simp only [negIcc, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases hax.eq_or_lt with rfl | hax
  · exact eval_ratCast cs a ▸ Rat.cast_lt_zero.2 h.1.1
  rcases hxb.eq_or_lt with rfl | hxb
  · exact eval_ratCast cs b ▸ Rat.cast_lt_zero.2 h.1.2
  simpa only [realPoly, CoeffList.ofCoeffList_neg, Polynomial.map_neg, eval_neg, neg_pos] using
    eval_pos_of_nonnegIcc h.2 hax hxb

/-- **Soundness of `nonnegOn`.** An accepted check proves that the real polynomial is nonnegative
on `[a, b]`, or on `[a, ∞)` when `hi = none`. -/
theorem eval_nonneg_of_nonnegOn {a : ℚ} {hi : Option ℚ} (h : nonnegOn cs a hi = true) {x : ℝ}
    (hx : x ∈ bandSet a hi) : 0 ≤ ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · cases hi <;> simp only [nonnegOn, nonnegIcc, Bool.and_eq_true, decide_eq_true_eq] at h
    · exact eval_ratCast cs a ▸ Rat.cast_nonneg.2 h.1.1.1.1.1.1.2
    · exact eval_ratCast cs a ▸ Rat.cast_nonneg.2 h.1.1.1.1.1.2
  · cases hi with
    | none => exact (eval_pos_of_nonnegOn h hax (by simp)).le
    | some b =>
      rcases (hx.2 b rfl).eq_or_lt with rfl | hxb
      · simp only [nonnegOn, nonnegIcc, Bool.and_eq_true, decide_eq_true_eq] at h
        exact eval_ratCast cs b ▸ Rat.cast_nonneg.2 h.1.1.1.1.2
      · exact (eval_pos_of_nonnegIcc h hax hxb).le

end Soundness

end Cslib.RealRoot
