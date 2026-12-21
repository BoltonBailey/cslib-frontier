/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Polynomial/Sturm/Sequence.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.SignVariations
public import Mathlib.FieldTheory.Separable
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sturm's theorem for real polynomials

This file proves Sturm's theorem over `ℝ[X]` on top of Mathlib's `Polynomial.sturmSeq` and
`List.signVariations` (see [BasuPollackRoy2006]).

For any nonzero real polynomial `p` with `g = EuclideanDomain.gcd p (derivative p)`, dividing out
`g` yields the coprime pair `(p / g, derivative p / g)`, whose Sturm sign-variation count
`Polynomial.sturmReducedVariations p x` agrees with `Polynomial.sturmVariations p x` at every point
where `g.eval x ≠ 0` (while `sturmVariations p x = 0` at roots of `g`). Across any point `x`,
`sturmReducedVariations p` is locally constant away from roots of `p`, constant on a right
neighborhood `(x, x + δ)`, and increases by `1` on a left neighborhood `(x - δ, x)` precisely when
`x` is a root of `p` (of any multiplicity). Consequently,
`sturmReducedVariations p x + #{r ∈ p.roots.toFinset | r ≤ x}` is locally constant on `ℝ`, hence
constant, yielding Sturm's root-counting identity on `(a, b]` both for general nonzero polynomials
(away from multiple-root endpoints) and unconditionally for separable (squarefree) polynomials.

## Main definitions

* `Polynomial.sturmVariations`: sign variations of `sturmSeq p (derivative p)` evaluated at `x`.
* `Polynomial.sturmReducedVariations`: sign variations of
  `sturmSeq (p / gcd p p') (p' / gcd p p')` evaluated at `x`.

## Main results

* `Cslib.ForMathlib.Polynomial.sturmSeq_map`: `Polynomial.sturmSeq` commutes with `Polynomial.map`
  along any ring homomorphism between fields.
* `Polynomial.sturmVariations_eq_sturmReducedVariations`,
  `Polynomial.sturmVariations_eq_zero_of_gcd_eval_eq_zero`: relation between `sturmVariations` and
  `sturmReducedVariations` on general nonzero polynomials.
* `Polynomial.sturmReducedVariations_sub_eq_card_roots_Ioc`,
  `Polynomial.sturmReducedVariations_antitone`,
  `Polynomial.sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero`: general Sturm's theorem
  counting distinct real roots in `(a, b]` without multiplicity.
* `Polynomial.sturmVariations_sub_eq_card_roots_Ioc`,
  `Polynomial.sturmVariations_sub_eq_card_roots_Ioc_of_squarefree`,
  `Polynomial.sturmVariations_sub_eq_card_roots_Ioo`,
  `Polynomial.sturmVariations_sub_eq_card_roots_Icc`,
  `Polynomial.sturmVariations_antitone`: unconditional specializations for separable (squarefree)
  polynomials.

## References

* [S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BasuPollackRoy2006],
  Theorem 2.50, p. 52 (counts distinct roots in an open interval over a real closed field; the
  reduced-variation theorem here uses finite real endpoints and counts roots in `(a, b]` over `ℝ`
  via local constancy of `sturmReducedVariations p x + #{r ≤ x}` on top of Mathlib's
  `Polynomial.sturmSeq`).
-/

public section

open Filter Set SignType
open scoped Topology

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

/-- `Polynomial.sturmSeq` commutes with `Polynomial.map` along any ring homomorphism between
fields. -/
theorem sturmSeq_map {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    (f : K →+* L) (p q : K[X]) :
    Polynomial.sturmSeq (p.map f) (q.map f) = (Polynomial.sturmSeq p q).map (Polynomial.map f) := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp only [Polynomial.map_zero, Polynomial.sturmSeq_zero_left, List.map_nil]
  | case2 p q hp ih =>
    rw [Polynomial.sturmSeq_cons hp,
      Polynomial.sturmSeq_cons ((Polynomial.map_ne_zero_iff f.injective).mpr hp),
      List.map_cons, ← ih, ← Polynomial.map_neg, ← Polynomial.map_mod]

end Cslib.ForMathlib.Polynomial

namespace Polynomial

/-- The number of sign variations of the canonical Sturm sequence `sturmSeq p (derivative p)`
evaluated at `x : ℝ`. -/
@[expose] noncomputable def sturmVariations (p : ℝ[X]) (x : ℝ) : ℕ :=
  open Classical in
  ((sturmSeq p (derivative p)).map (eval x)).signVariations

/-- Sign variations of the reduced coprime Sturm sequence
`sturmSeq (p / gcd p (derivative p)) (derivative p / gcd p (derivative p))` at `x : ℝ`. -/
@[expose] noncomputable def sturmReducedVariations (p : ℝ[X]) (x : ℝ) : ℕ :=
  open Classical in
  let g := EuclideanDomain.gcd p (derivative p)
  ((sturmSeq (p / g) (derivative p / g)).map (eval x)).signVariations

private theorem signVariations_map_mul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (xs : List ℝ) :
    (xs.map (c * ·)).signVariations = xs.signVariations :=
  (lt_or_gt_of_ne hc).elim
    (fun h => List.signVariations_map_of_sign_eq_neg
      (fun _ => by rw [sign_mul, sign_neg h, neg_one_mul]) xs)
    (fun h => List.signVariations_map (fun _ => by rw [sign_mul, sign_pos h, one_mul]) xs)

private theorem signVariations_eq_zero_of_forall_zero :
    ∀ {xs : List ℝ}, (∀ x ∈ xs, x = 0) → xs.signVariations = 0
  | [], _ => rfl
  | x :: _, h => h x List.mem_cons_self ▸ (List.signVariations_zero_cons _).trans
      (signVariations_eq_zero_of_forall_zero fun _ hy => h _ (List.mem_cons_of_mem _ hy))

private theorem gcd_deriv_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    open Classical in EuclideanDomain.gcd p (derivative p) ≠ 0 :=
  open Classical in fun h0 => hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1

private theorem mul_div_gcd_deriv {p : ℝ[X]} (hp : p ≠ 0) :
    open Classical in
    let g := EuclideanDomain.gcd p (derivative p)
    g * (p / g) = p ∧ g * (derivative p / g) = derivative p ∧
      IsCoprime (p / g) (derivative p / g) := by
  classical
  have hg0 := gcd_deriv_ne_zero hp
  have hp_eq := EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left p (derivative p))
  have hdp_eq :=
    EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right p (derivative p))
  exact ⟨hp_eq, hdp_eq, EuclideanDomain.gcdA p (derivative p),
    EuclideanDomain.gcdB p (derivative p), mul_left_cancel₀ hg0 <| by
      linear_combination -EuclideanDomain.gcd_eq_gcd_ab p (derivative p) +
        EuclideanDomain.gcdA p (derivative p) * hp_eq +
        EuclideanDomain.gcdB p (derivative p) * hdp_eq⟩

private theorem sturmSeq_eq_map_gcd_deriv {p : ℝ[X]} (hp : p ≠ 0) :
    open Classical in
    let g := EuclideanDomain.gcd p (derivative p)
    sturmSeq p (derivative p) = (sturmSeq (p / g) (derivative p / g)).map (g * ·) := by
  classical
  dsimp only
  rw [← sturmSeq_mul_left (gcd_deriv_ne_zero hp),
    (mul_div_gcd_deriv hp).1, (mul_div_gcd_deriv hp).2.1]

/-- At any point `x` where `gcd p (derivative p)` vanishes, `sturmVariations p x = 0`. -/
theorem sturmVariations_eq_zero_of_gcd_eval_eq_zero {p : ℝ[X]} {x : ℝ}
    (hgx : (open Classical in EuclideanDomain.gcd p (derivative p)).eval x = 0) :
    sturmVariations p x = 0 := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [sturmVariations]
  · rw [sturmVariations, sturmSeq_eq_map_gcd_deriv hp, List.map_map]
    exact signVariations_eq_zero_of_forall_zero fun _ hv =>
      let ⟨_, _, hq⟩ := List.mem_map.mp hv
      hq ▸ by simp [hgx]

/-- Wherever `gcd p (derivative p)` does not vanish at `x`, `sturmVariations p x` equals
`sturmReducedVariations p x`. -/
theorem sturmVariations_eq_sturmReducedVariations {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ}
    (hgx : (open Classical in EuclideanDomain.gcd p (derivative p)).eval x ≠ 0) :
    sturmVariations p x = sturmReducedVariations p x := by
  classical
  rw [sturmVariations, sturmReducedVariations, sturmSeq_eq_map_gcd_deriv hp, List.map_map]
  exact (congrArg List.signVariations <| (List.map_congr_left fun _ _ => eval_mul).trans
    (List.map_map).symm).trans (signVariations_map_mul_of_ne_zero hgx _)

private theorem isCoprime_eval_ne_zero {p q : ℝ[X]} (h : IsCoprime p q) {x : ℝ}
    (hp : p.eval x = 0) : q.eval x ≠ 0 := fun hq =>
  let ⟨_, _, hab⟩ := h
  by simpa only [eval_add, eval_mul, hp, hq, mul_zero, add_zero, eval_one, zero_ne_one] using
    congrArg (eval x) hab

/-- For separable `p`, `sturmVariations p x = sturmReducedVariations p x` everywhere. -/
theorem sturmVariations_eq_sturmReducedVariations_of_separable {p : ℝ[X]} (hp : p.Separable)
    (x : ℝ) : sturmVariations p x = sturmReducedVariations p x := by
  classical
  exact sturmVariations_eq_sturmReducedVariations hp.ne_zero fun hgx =>
    isCoprime_eval_ne_zero hp
      (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hgx).trans (EuclideanDomain.gcd_dvd_left _ _)))
      (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hgx).trans (EuclideanDomain.gcd_dvd_right _ _)))

/-- Any `IsCoprime p q` is preserved under the signed remainder step `(p, q) ↦ (q, -p % q)`. -/
private theorem isCoprime_neg_mod {K : Type*} [Field K] {p q : K[X]} (h : IsCoprime p q) :
    IsCoprime q (-p % q) :=
  let ⟨a, b, hab⟩ := h
  ⟨b - a * (-p / q), -a, by linear_combination hab - a * EuclideanDomain.div_add_mod (-p) q⟩

/-- Predicate capturing the local Sturm-chain invariants at `x : ℝ` for a list of polynomials:
no element is identically zero, the list is nonempty and its last entry is nonzero at `x`,
no two adjacent entries vanish simultaneously at `x`, and at any interior zero the neighboring
entries have opposite nonzero signs. -/
private inductive IsSturmChainAt (x : ℝ) : List ℝ[X] → Prop
  | singleton {f : ℝ[X]} (hf0 : f ≠ 0) (hfx : f.eval x ≠ 0) : IsSturmChainAt x [f]
  | cons {f g : ℝ[X]} {t : List ℝ[X]} (hf0 : f ≠ 0)
      (hpair : ¬(f.eval x = 0 ∧ g.eval x = 0))
      (htriple : ∀ h t', t = h :: t' → g.eval x = 0 → sign (f.eval x) = -sign (h.eval x))
      (htail : IsSturmChainAt x (g :: t)) :
      IsSturmChainAt x (f :: g :: t)

private theorem isSturmChainAt_sturmSeq {p q : ℝ[X]} (hp : p ≠ 0) (hcop : IsCoprime p q)
    (x : ℝ) :
    open Classical in IsSturmChainAt x (sturmSeq p q) := by
  classical
  induction p, q using sturmSeq.induct with
  | case1 q => exact absurd rfl hp
  | case2 p q hp0 ih =>
    rw [sturmSeq_cons hp0]
    rcases eq_or_ne q 0 with rfl | hq0
    · obtain ⟨c, hc, hpc⟩ := isUnit_iff.mp (isCoprime_zero_right.mp hcop)
      exact sturmSeq_zero_left (-p % 0) ▸
        IsSturmChainAt.singleton hp0 (by simpa only [← hpc, eval_C] using hc.ne_zero)
    · rw [sturmSeq_cons hq0]
      refine IsSturmChainAt.cons hp0 (fun ⟨hpx, hqx⟩ => isCoprime_eval_ne_zero hcop hpx hqx)
        (fun h _ ht' hqx => ?_) (sturmSeq_cons hq0 ▸ ih hq0 (isCoprime_neg_mod hcop))
      have hr_ne : -p % q ≠ 0 := fun h0 => by simp [h0] at ht'
      rw [sturmSeq_cons hr_ne] at ht'
      rw [← (List.cons.inj ht').1, eval_mod_eq_self_of_root hqx, eval_neg, Left.sign_neg, neg_neg]

private theorem signVariations_cons_mid_of_opp {a b c : ℝ} {t : List ℝ} (hc : c ≠ 0)
    (h : sign a = -sign c) :
    (a :: b :: c :: t).signVariations = 1 + (c :: t).signVariations := by
  have hsc : sign c ≠ 0 := sign_ne_zero.mpr hc
  have ha : a ≠ 0 := sign_ne_zero.mp (by cases h' : sign c <;> simp_all)
  rcases eq_or_ne b 0 with rfl | hb
  · rw [List.signVariations_cons_zero_cons, List.signVariations_cons_cons_of_ne_zero _ ha hc,
      ite_eq_right (by cases h' : sign c <;> simp_all), add_comm]
  · rw [List.signVariations_cons_cons_of_ne_zero _ ha hb,
      List.signVariations_cons_cons_of_ne_zero _ hb hc]
    have hsb : sign b ≠ 0 := sign_ne_zero.mpr hb
    have : (if sign a = sign b then 0 else 1) + (if sign b = sign c then 0 else 1) = 1 := by
      cases h1 : sign b <;> cases h2 : sign c <;> simp_all
    omega

/-- If `L` is a Sturm chain at `x` whose head does not vanish at `x`, and `y` preserves the sign
of every entry of `L` that does not vanish at `x`, then `L` has the same number of sign variations
at `y` and at `x`. -/
private theorem signVariations_eval_eq_of_isSturmChainAt {x y : ℝ} :
    ∀ {L : List ℝ[X]}, IsSturmChainAt x L →
      (match L with | [] => True | f :: _ => f.eval x ≠ 0) →
      (∀ f ∈ L, f.eval x ≠ 0 → sign (f.eval y) = sign (f.eval x)) →
      (L.map (eval y)).signVariations = (L.map (eval x)).signVariations
  | [], h, _, _ => by cases h
  | [_], _, _, _ => (List.signVariations_singleton _).trans (List.signVariations_singleton _).symm
  | f :: g :: t, .cons _ _ htriple htail, hfx, hsign => by
    have hne {q} (hq : q ∈ f :: g :: t) (hqx : q.eval x ≠ 0) : q.eval y ≠ 0 :=
      sign_ne_zero.mp (hsign q hq hqx ▸ sign_ne_zero.mpr hqx)
    by_cases hgx : g.eval x = 0
    · cases htail with
      | singleton _ hgx' => exact absurd hgx hgx'
      | @cons _ h t' _ hpair' _ hhtail =>
        have hhx : h.eval x ≠ 0 := fun hh => hpair' ⟨hgx, hh⟩
        simp only [List.map_cons]
        rw [signVariations_cons_mid_of_opp (hne (by simp) hhx)
            (by rw [hsign f List.mem_cons_self hfx, htriple h t' rfl hgx, ← hsign h (by simp) hhx]),
          signVariations_cons_mid_of_opp hhx (htriple h t' rfl hgx)]
        exact congrArg (1 + ·) (signVariations_eval_eq_of_isSturmChainAt hhtail hhx
          fun q hq => hsign q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
    · simp only [List.map_cons]
      rw [List.signVariations_cons_cons_of_ne_zero _
          (hne List.mem_cons_self hfx) (hne (by simp) hgx),
        List.signVariations_cons_cons_of_ne_zero _ hfx hgx,
        hsign f List.mem_cons_self hfx, hsign g (by simp) hgx]
      exact congrArg (· + _) (signVariations_eval_eq_of_isSturmChainAt htail hgx
        fun q hq => hsign q (List.mem_cons_of_mem f hq))

/-- Near any point `x`, every polynomial in `L` that does not vanish at `x` preserves its sign. -/
private theorem eventually_sign_eq_of_mem {x : ℝ} (L : List ℝ[X]) :
    ∀ᶠ y in 𝓝 x, ∀ f ∈ L, f.eval x ≠ 0 → sign (f.eval y) = sign (f.eval x) :=
  ((Filter.eventually_all_finset L.toFinset).mpr fun f _ =>
    (eq_or_ne (f.eval x) 0).elim
      (fun hfx => Eventually.of_forall fun _ h => absurd hfx h) fun hfx =>
      (tendsto_pure.mp (nhds_discrete SignType ▸
        (continuousAt_sign_of_ne_zero hfx).tendsto.comp (f.continuous.tendsto x))).mono
        fun _ hy _ => hy).mono fun _ hy f hf => hy f (List.mem_toFinset.mpr hf)

/-- Near `x`, every point in a finite set `s` other than `x` stays on the same side of `y` as
of `x` and distinct from `y`. -/
private theorem eventually_finset_order_eq (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ r ∈ s, r ≠ x → (r ≤ y ↔ r ≤ x) ∧ y ≠ r :=
  (Filter.eventually_all_finset s).mpr fun r _ =>
    (eq_or_ne r x).elim
      (fun h => Eventually.of_forall fun _ h' => absurd h h')
      fun h => (lt_or_gt_of_ne h).elim
        (fun hlt => (lt_mem_nhds hlt).mono fun _ hy _ => ⟨iff_of_true hy.le hlt.le, hy.ne'⟩)
        fun hgt => (gt_mem_nhds hgt).mono fun _ hy _ =>
          ⟨iff_of_false (not_le_of_gt hy) (not_le_of_gt hgt), hy.ne⟩

/-- Near any point `x` where `A` does not vanish, the sign variations of `sturmSeq A B` for
coprime `(A, B)` are locally constant. -/
private theorem eventually_signVariations_sturmSeq_eq {A B : ℝ[X]} (hA0 : A ≠ 0)
    (hcop : IsCoprime A B) {x : ℝ} (hAx : A.eval x ≠ 0) :
    open Classical in
    ∀ᶠ y in 𝓝 x, ((sturmSeq A B).map (eval y)).signVariations =
      ((sturmSeq A B).map (eval x)).signVariations := by
  classical
  exact (eventually_sign_eq_of_mem (sturmSeq A B)).mono fun _ =>
    signVariations_eval_eq_of_isSturmChainAt (isSturmChainAt_sturmSeq hA0 hcop x)
      (sturmSeq_cons hA0 ▸ hAx)

private theorem div_gcd_deriv_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    open Classical in p / EuclideanDomain.gcd p (derivative p) ≠ 0 := by
  classical
  exact fun h0 => hp (by rw [← (mul_div_gcd_deriv hp).1, h0, mul_zero])

private theorem exists_rootMultiplicity_factorization {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ}
    (hpx : p.eval x = 0) :
    ∃ (m : ℕ) (h : ℝ[X]), 0 < m ∧ h.eval x ≠ 0 ∧ p = (X - C x) ^ m * h ∧
      derivative p = (X - C x) ^ (m - 1) * (C (m : ℝ) * h + (X - C x) * derivative h) := by
  have hm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hpx
  obtain ⟨h, hp_fac, hh_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  refine ⟨p.rootMultiplicity x, h, hm, mt dvd_iff_isRoot.mpr hh_ndvd, hp_fac, ?_⟩
  have hm_eq : (X - C x) ^ p.rootMultiplicity x =
      (X - C x) ^ (p.rootMultiplicity x - 1) * (X - C x) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  conv_lhs => rw [hp_fac, derivative_mul, derivative_X_sub_C_pow, hm_eq]
  ring

private theorem isRoot_div_gcd_deriv_iff {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    open Classical in (p / EuclideanDomain.gcd p (derivative p)).IsRoot x ↔ p.IsRoot x := by
  classical
  obtain ⟨hp_eq, _, _⟩ := mul_div_gcd_deriv hp
  refine ⟨fun hA => by rw [IsRoot.def, ← hp_eq, eval_mul, hA.eq_zero, mul_zero],
    fun hpx => by_contra fun hAx => ?_⟩
  obtain ⟨m, h, hm, hhx, hp_fac, hderiv_fac⟩ := exists_rootMultiplicity_factorization hp hpx
  obtain ⟨w, hw⟩ := (((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (mt dvd_iff_isRoot.mp hAx)).pow_left.dvd_of_dvd_mul_left
      ⟨h, (mul_comm _ _).trans (hp_eq.trans hp_fac)⟩).trans
    (EuclideanDomain.gcd_dvd_right p (derivative p))
  rw [hw, show (X - C x) ^ m * w = (X - C x) ^ (m - 1) * ((X - C x) * w) by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]] at hderiv_fac
  simpa [hhx, hm.ne'] using congrArg (eval x)
    (mul_left_cancel₀ (pow_ne_zero (m - 1) (X_sub_C_ne_zero x)) hderiv_fac)

private theorem eventually_sturmReducedVariations_of_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0)
    {x : ℝ} (hpx : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sturmReducedVariations p y = sturmReducedVariations p x :=
  open Classical in eventually_signVariations_sturmSeq_eq (div_gcd_deriv_ne_zero hp)
    (mul_div_gcd_deriv hp).2.2 fun h0 => hpx ((isRoot_div_gcd_deriv_iff hp x).mp h0)

private theorem eventually_sturmReducedVariations_of_eval_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    {x : ℝ} (hpx : p.eval x = 0) :
    ∀ᶠ y in 𝓝 x, sturmReducedVariations p y =
      sturmReducedVariations p x + if y < x then 1 else 0 := by
  classical
  set g := EuclideanDomain.gcd p (derivative p)
  set A := p / g
  set B := derivative p / g
  obtain ⟨hp_eq, hdp_eq, hcop⟩ := mul_div_gcd_deriv hp
  have hA0 : A ≠ 0 := div_gcd_deriv_ne_zero hp
  have hAx : A.eval x = 0 := (isRoot_div_gcd_deriv_iff hp x).mpr hpx
  have hdne : B.eval x ≠ 0 := isCoprime_eval_ne_zero hcop hAx
  have hB0 : B ≠ 0 := fun h => hdne (h ▸ eval_zero)
  obtain ⟨m, h, hm, hhx, hp_fac, hderiv_fac⟩ := exists_rootMultiplicity_factorization hp hpx
  set Q := C (m : ℝ) * h + (X - C x) * derivative h
  have hprod_nhds : ∀ᶠ y in 𝓝 x, 0 < h.eval y * Q.eval y :=
    ((h.continuous.mul Q.continuous).tendsto x).eventually <| lt_mem_nhds <| by
      simp only [Pi.mul_apply, Q, eval_add, eval_mul, eval_C, eval_sub, eval_X,
        sub_self, zero_mul, add_zero]
      exact mul_left_comm (h.eval x) (m : ℝ) _ ▸
        mul_pos (Nat.cast_pos.mpr hm) (mul_self_pos.mpr hhx)
  have hid : g ^ 2 * (A * B) = (X - C x) * ((X - C x) ^ (m - 1)) ^ 2 * (h * Q) := by
    rw [show g ^ 2 * (A * B) = (g * A) * (g * B) by ring, hp_eq, hdp_eq, hderiv_fac, hp_fac,
      show (X - C x) ^ m = (X - C x) * (X - C x) ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hm]]
    ring
  have htail_eq : ∀ᶠ y in 𝓝 x,
      ((sturmSeq B (-A % B)).map (eval y)).signVariations = sturmReducedVariations p x :=
    (eventually_signVariations_sturmSeq_eq hB0 (isCoprime_neg_mod hcop) hdne).mono fun _ hy =>
      hy.trans (by simp [sturmReducedVariations, A, B, g, sturmSeq_cons hA0, hAx])
  have hg_no_root : ∀ᶠ y in 𝓝 x, y ≠ x → g.eval y ≠ 0 :=
    (eventually_finset_order_eq g.roots.toFinset x).mono fun y hy hyx hgy =>
      (hy y (Multiset.mem_toFinset.mpr ((mem_roots (gcd_deriv_ne_zero hp)).mpr hgy)) hyx).2 rfl
  filter_upwards [htail_eq, hprod_nhds,
    (eventually_sign_eq_of_mem [B]).mono fun _ hy => hy B List.mem_cons_self hdne, hg_no_root] with
    y htail_y hpy hB_y hgy
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hs := congrArg (fun f => sign (f.eval y)) hid
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sign_mul,
      sign_pos (sq_pos_of_ne_zero (hgy hyx)),
      sign_pos (sq_pos_of_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hyx))),
      sign_pos hpy, one_mul, mul_one, hB_y] at hs
    have hbx : sign (B.eval x) ≠ 0 := sign_ne_zero.mpr hdne
    have hA_eq : sign (A.eval y) = sign (y - x) * sign (B.eval x) := by
      cases h1 : sign (A.eval y) <;> cases h2 : sign (B.eval x) <;>
        cases h3 : sign (y - x) <;> simp_all
    change ((sturmSeq A B).map (eval y)).signVariations = _
    rw [sturmSeq_cons hB0, List.map_cons] at htail_y
    rw [sturmSeq_cons hA0, sturmSeq_cons hB0, List.map_cons, List.map_cons,
      List.signVariations_cons_cons_of_ne_zero _
        (sign_ne_zero.mp (hA_eq ▸ mul_ne_zero (sign_ne_zero.mpr (sub_ne_zero.mpr hyx)) hbx))
        (sign_ne_zero.mp (hB_y ▸ hbx)), htail_y, hA_eq, hB_y]
    congr 1
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · cases h : sign (B.eval x) <;> simp [h, sign_neg (sub_neg.mpr hlt), hlt] at hbx ⊢
    · simp [sign_pos (sub_pos.mpr hgt), hgt.not_gt]

/-- The augmented function `sturmReducedVariations p x + #{r ∈ p.roots.toFinset | r ≤ x}` is locally
constant on `ℝ` for every nonzero `p : ℝ[X]`. -/
private theorem isLocallyConstant_sturmReducedVariations_add_card {p : ℝ[X]} (hp : p ≠ 0) :
    IsLocallyConstant (fun x : ℝ =>
      sturmReducedVariations p x + (p.roots.toFinset.filter (· ≤ x)).card) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hno_other : ∀ᶠ y in 𝓝 x, ∀ r ∈ p.roots.toFinset, r ≠ x → (r ≤ y ↔ r ≤ x) :=
    (eventually_finset_order_eq p.roots.toFinset x).mono fun _ hy r hr hrx => (hy r hr hrx).1
  by_cases hpx : p.eval x = 0
  · have hxmem : x ∈ p.roots.toFinset.filter (· ≤ x) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hpx), le_rfl⟩
    filter_upwards [eventually_sturmReducedVariations_of_eval_eq_zero hp hpx, hno_other]
      with y hvy hy
    rcases lt_or_ge y x with hyx | hxy
    · rw [hvy, ite_eq_left hyx,
        show p.roots.toFinset.filter (· ≤ y) = (p.roots.toFinset.filter (· ≤ x)).erase x from
          Finset.ext fun r => by
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hr, hry⟩ => ⟨(hry.trans_lt hyx).ne, hr, hry.trans hyx.le⟩,
              fun ⟨hrx, hr, hrx'⟩ => ⟨hr, (hy r hr hrx).mpr hrx'⟩⟩]
      linarith [Finset.card_erase_add_one hxmem]
    · rw [hvy, ite_eq_right hxy.not_gt, add_zero, Finset.filter_congr fun r hr =>
        (eq_or_ne r x).elim (fun h => h.symm ▸ iff_of_true hxy le_rfl) (hy r hr)]
  · filter_upwards [eventually_sturmReducedVariations_of_eval_ne_zero hp hpx, hno_other]
      with y hvy hy
    rw [hvy, Finset.filter_congr fun r hr => hy r hr fun h =>
      hpx (h ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))]

/-- **General Sturm's theorem** via reduced coprime Sturm variations: for any nonzero `p : ℝ[X]`
and `a ≤ b`, `sturmReducedVariations p a - sturmReducedVariations p b` equals the number of
distinct real roots of `p` in `(a, b]` (counted without multiplicity). -/
theorem sturmReducedVariations_sub_eq_card_roots_Ioc {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ}
    (hab : a ≤ b) :
    sturmReducedVariations p a - sturmReducedVariations p b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card := by
  have hconst :=
    (isLocallyConstant_sturmReducedVariations_add_card hp).apply_eq_of_preconnectedSpace a b
  rw [Finset.card_filter_eq_add p.roots.toFinset (p := (· ≤ a)) (q := fun r => a < r ∧ r ≤ b)
      (fun r _ => ⟨fun hrb => (le_or_gt r a).imp id (⟨·, hrb⟩),
        fun h => h.elim (·.trans hab) And.right⟩)
      (fun _ _ hra h => hra.not_gt h.1)] at hconst
  omega

/-- `sturmReducedVariations p` is antitone on `ℝ` for every nonzero `p : ℝ[X]`. -/
theorem sturmReducedVariations_antitone {p : ℝ[X]} (hp : p ≠ 0) :
    Antitone (sturmReducedVariations p) := fun a b hab => by
  have := (isLocallyConstant_sturmReducedVariations_add_card hp).apply_eq_of_preconnectedSpace a b
  have : (p.roots.toFinset.filter (· ≤ a)).card ≤ (p.roots.toFinset.filter (· ≤ b)).card :=
    Finset.card_le_card (Finset.monotone_filter_right p.roots.toFinset fun _ _ h => h.trans hab)
  omega

/-- **General Sturm's theorem** on `(a, b]` for any nonzero `p : ℝ[X]` whose multiple-root divisor
`gcd p (derivative p)` does not vanish at `a` or `b` (after [BasuPollackRoy2006], Theorem 2.50,
p. 52, adapted to finite real endpoints on `(a, b]`). -/
theorem sturmVariations_sub_eq_card_roots_Ioc_of_gcd_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0)
    {a b : ℝ} (hab : a ≤ b)
    (ha : (open Classical in EuclideanDomain.gcd p (derivative p)).eval a ≠ 0)
    (hb : (open Classical in EuclideanDomain.gcd p (derivative p)).eval b ≠ 0) :
    sturmVariations p a - sturmVariations p b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card :=
  sturmVariations_eq_sturmReducedVariations hp ha ▸
    sturmVariations_eq_sturmReducedVariations hp hb ▸
      sturmReducedVariations_sub_eq_card_roots_Ioc hp hab

/-- **Sturm's theorem** on half-open intervals `(a, b]` for separable `p : ℝ[X]`
(after [BasuPollackRoy2006], Theorem 2.50, p. 52, adapted to finite real endpoints on `(a, b]`):
the drop `sturmVariations p a - sturmVariations p b` equals the number of distinct real roots of
`p` in `(a, b]`, with no nonvanishing assumption on the endpoints. -/
theorem sturmVariations_sub_eq_card_roots_Ioc {p : ℝ[X]} (hp : p.Separable) {a b : ℝ}
    (hab : a ≤ b) :
    sturmVariations p a - sturmVariations p b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card :=
  sturmVariations_eq_sturmReducedVariations_of_separable hp a ▸
    sturmVariations_eq_sturmReducedVariations_of_separable hp b ▸
      sturmReducedVariations_sub_eq_card_roots_Ioc hp.ne_zero hab

/-- `sturmVariations p` is antitone on `ℝ` for separable `p : ℝ[X]`. -/
theorem sturmVariations_antitone {p : ℝ[X]} (hp : p.Separable) :
    Antitone (sturmVariations p) := fun a b hab =>
  sturmVariations_eq_sturmReducedVariations_of_separable hp a ▸
    sturmVariations_eq_sturmReducedVariations_of_separable hp b ▸
      sturmReducedVariations_antitone hp.ne_zero hab

/-- Squarefree version of Sturm's theorem on `(a, b]` over `ℝ[X]`. -/
theorem sturmVariations_sub_eq_card_roots_Ioc_of_squarefree {p : ℝ[X]} (hp : Squarefree p)
    {a b : ℝ} (hab : a ≤ b) :
    sturmVariations p a - sturmVariations p b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)).card :=
  sturmVariations_sub_eq_card_roots_Ioc (PerfectField.separable_iff_squarefree.mpr hp) hab

/-- Open-interval form of Sturm's theorem when `b` is not a root. -/
theorem sturmVariations_sub_eq_card_roots_Ioo {p : ℝ[X]} (hp : p.Separable) {a b : ℝ}
    (hab : a ≤ b) (hb : p.eval b ≠ 0) :
    sturmVariations p a - sturmVariations p b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card :=
  (sturmVariations_sub_eq_card_roots_Ioc hp hab).trans <| congrArg Finset.card <|
    Finset.filter_congr fun _ hr => and_congr_right fun _ =>
      ⟨fun h => h.lt_of_ne fun h' => hb (h' ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)),
        le_of_lt⟩

/-- Closed-interval form of Sturm's theorem when the left endpoint is not a root. -/
theorem sturmVariations_sub_eq_card_roots_Icc {p : ℝ[X]} (hp : p.Separable) {a b : ℝ}
    (hab : a ≤ b) (ha : p.eval a ≠ 0) :
    sturmVariations p a - sturmVariations p b =
      (p.roots.toFinset.filter (fun r => a ≤ r ∧ r ≤ b)).card :=
  (sturmVariations_sub_eq_card_roots_Ioc hp hab).trans <| congrArg Finset.card <|
    Finset.filter_congr fun _ hr => and_congr_left fun _ =>
      ⟨le_of_lt, fun h => h.lt_of_ne fun h' =>
        ha (h' ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))⟩

end Polynomial
