/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.PolynomialBranch
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.Cartier
import Mathlib.FieldTheory.Finite.Basic

/-!
# Clearing a local unit denominator in a residue witness

In the nonvanishing argument of [OpenAI2026HamiltonianPermanent, Section 18] a rational
coefficient is replaced by a Laurent polynomial to sufficient order at the branch. For a
denominator normalized to have constant coefficient one, the truncated geometric series
produces an ordinary mixed polynomial. The required precision takes the pole of the
differential into account.

## Main results

* `BranchEvaluation.exists_polynomial_fraction` writes a branch function as a quotient of
  polynomials with natural exponents.
* `BranchEvaluation.exists_polynomial_tracedResidue_one` constructs an ordinary polynomial
  witness from a uniformizer and residue lifts when the parameter has nonzero order.
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra HahnSeries Cslib.ForMathlib.LaurentSeries
open scoped LaurentSeries

variable {k κ ι : Type*} [Field k] [Field κ]

private theorem ordinary_add {P Q : AddMonoidAlgebra k (Option ι → ℤ)}
    (hp : Ordinary P) (hq : Ordinary Q) : Ordinary (P + Q) := by
  classical
  intro m hm i
  exact (Finset.mem_union.mp (Finsupp.support_add hm)).elim (fun h => hp m h i) (fun h => hq m h i)

variable [Fintype ι]

/-- Finite division to any prescribed valuation precision after multiplication by the
differential. The denominator is `1 - e.evaluate Q`, with `Q` of positive local order. -/
private theorem BranchEvaluation.exists_polynomial_approximation
    (e : BranchEvaluation k κ⸨X⸩ ι) (F Q : AddMonoidAlgebra k (Option ι → ℤ))
    (hf : Ordinary F) (hq : Ordinary Q) (Z η : κ⸨X⸩)
    (hF : e.evaluate F = (1 - e.evaluate Q) * Z)
    (hQ : (1 : WithTop ℤ) ≤ (e.evaluate Q).orderTop) (b : ℤ) :
    ∃ P : AddMonoidAlgebra k (Option ι → ℤ), Ordinary P ∧
      (b : WithTop ℤ) ≤ ((Z - e.evaluate P) * η).orderTop := by
  have approx (n : ℕ) : ∃ P : AddMonoidAlgebra k (Option ι → ℤ), Ordinary P ∧
      Z - e.evaluate P = e.evaluate Q ^ n * Z := by
    induction n with
    | zero => exact ⟨0, by simp [Ordinary], by simp⟩
    | succ n ih =>
      obtain ⟨P, hp, hP⟩ := ih
      refine ⟨F + Q * P, ordinary_add hf (hq.mul hp), ?_⟩
      rw [map_add, e.evaluate_mul Q P hq hp, hF, pow_succ]
      linear_combination e.evaluate Q * hP
  let n := (b - (Z * η).order).toNat
  obtain ⟨P, hp, hP⟩ := approx n
  refine ⟨P, hp, ?_⟩
  rw [hP, mul_assoc, orderTop_mul]
  have hpow : (n : WithTop ℤ) ≤ (e.evaluate Q ^ n).orderTop := calc
    _ = n • (1 : WithTop ℤ) := by simp
    _ ≤ n • (e.evaluate Q).orderTop := nsmul_le_nsmul_right hQ n
    _ ≤ _ := orderTop_nsmul_le_orderTop_pow
  rcases eq_or_ne (Z * η) 0 with h | h
  · simp [h]
  · rw [← order_eq_orderTop_of_ne_zero h]
    refine le_trans ?_ (add_le_add_left hpow _)
    exact_mod_cast (by dsimp [n]; omega : b ≤ (n : ℤ) + (Z * η).order)

private theorem order_unit_zpow (t : κ⸨X⸩ˣ) (z : ℤ) :
    ((t ^ z : κ⸨X⸩ˣ) : κ⸨X⸩).order = z * (t : κ⸨X⸩).order := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    have h := order_mul (Units.ne_zero (t ^ (Int.negSucc n))) (Units.ne_zero (t ^ (n + 1)))
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_add] at h
    rw [show Int.negSucc n + (↑(n + 1) : ℤ) = 0 by omega, zpow_zero, Units.val_one, order_one,
      zpow_natCast, Units.val_pow_eq_pow_val, order_pow, nsmul_eq_mul] at h
    rw [show Int.negSucc n = -(↑(n + 1) : ℤ) by omega] at h ⊢
    rw [neg_mul]
    linarith

/-- Multiplying a nonzero denominator by an ordinary mixed polynomial normalizes it
to residue one. A power of the branch parameter cancels the valuation, and a further
power kills the leading unit of the finite residue field. -/
private theorem BranchEvaluation.exists_denominator_multiplier [Finite κ]
    (e : BranchEvaluation k κ⸨X⸩ ι) (ht : (e.parameter : κ⸨X⸩).order ≠ 0)
    (D : AddMonoidAlgebra k (Option ι → ℤ)) (hd : Ordinary D) (hD : e.evaluate D ≠ 0) :
    ∃ V : AddMonoidAlgebra k (Option ι → ℤ), Ordinary V ∧
      (1 : WithTop ℤ) ≤ (1 - e.evaluate (D * V)).orderTop := by
  classical
  let _ := Fintype.ofFinite κ
  let v := (e.parameter : κ⸨X⸩).order
  let n := v.natAbs
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ht)
  let z := -(e.evaluate D).order * v.sign
  let m : Option ι → ℤ := Option.elim' z (fun _ => 0)
  let T : AddMonoidAlgebra k (Option ι → ℤ) := single m 1
  have hT : Ordinary T := ordinary_single _ (by simp [m])
  have htval : e.evaluate T = ((e.parameter ^ z : κ⸨X⸩ˣ) : κ⸨X⸩) := by
    simp [T, BranchEvaluation.monomial, m]
  let V := D ^ (n - 1) * T
  have hv : Ordinary V := (hd.pow _).mul hT
  let U := D * V
  have hu : Ordinary U := hd.mul hv
  have hval : e.evaluate U = e.evaluate D ^ n * e.evaluate T := by
    rw [show U = D ^ n * T by dsimp [U,V]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn1]]
    exact (e.evaluate_mul _ _ (hd.pow n) hT).trans (by rw [e.evaluate_pow _ hd])
  have hu0 : e.evaluate U ≠ 0 := by
    rw [hval, htval]
    exact mul_ne_zero (pow_ne_zero _ hD) (Units.ne_zero _)
  have ho : (e.evaluate U).order = 0 := by
    rw [hval, htval, order_mul (pow_ne_zero _ hD) (Units.ne_zero _), order_pow, order_unit_zpow,
      nsmul_eq_mul, show z = -(e.evaluate D).order * v.sign from rfl, mul_assoc, Int.sign_mul_self]
    change (n : ℤ) * _ + _ * (n : ℤ) = 0
    ring
  let l := Fintype.card κ - 1
  have hl : 1 ≤ l := by have := Fintype.one_lt_card (α := κ); dsimp [l]; omega
  refine ⟨V * U ^ (l - 1), hv.mul (hu.pow _), ?_⟩
  rw [← mul_assoc, show D * V = U from rfl, ← pow_succ', Nat.sub_add_cancel hl, e.evaluate_pow _ hu]
  have hlc (i : ℕ) : (e.evaluate U ^ i).leadingCoeff = (e.evaluate U).leadingCoeff ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]
  have hpos := (orderTop_self_sub_one_pos_iff (e.evaluate U ^ l)).mpr
    ⟨by rw [← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hu0), order_pow, ho]; simp,
      (hlc l).trans (FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_ne_zero.mpr hu0))⟩
  rw [← neg_sub (e.evaluate U ^ l) 1, orderTop_neg]
  generalize (e.evaluate U ^ l - 1).orderTop = v at hpos ⊢
  by_cases hv : v = ⊤
  · simp [hv]
  · lift v to ℤ using hv
    exact_mod_cast (by have := WithTop.coe_pos.mp hpos; omega : 1 ≤ v)

/-- Any ratio of ordinary evaluated polynomials can be approximated at the branch to
arbitrary order, even after multiplication by a fixed differential with a pole. -/
private theorem BranchEvaluation.exists_fraction_approximation [Finite κ]
    (e : BranchEvaluation k κ⸨X⸩ ι) (ht : (e.parameter : κ⸨X⸩).order ≠ 0)
    (F D : AddMonoidAlgebra k (Option ι → ℤ)) (hf : Ordinary F) (hd : Ordinary D)
    (hD : e.evaluate D ≠ 0) (Z η : κ⸨X⸩) (hF : e.evaluate F = e.evaluate D * Z) (b : ℤ) :
    ∃ P : AddMonoidAlgebra k (Option ι → ℤ), Ordinary P ∧
      (b : WithTop ℤ) ≤ ((Z - e.evaluate P) * η).orderTop := by
  obtain ⟨V, hv, hpos⟩ := e.exists_denominator_multiplier ht D hd hD
  let Q := 1 - D * V
  have hq : Ordinary Q := by
    rw [show Q = 1 + -(D * V) by simp [Q, sub_eq_add_neg]]
    apply ordinary_add ordinary_one
    simpa only [Ordinary, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] using hd.mul hv
  have hQ : e.evaluate Q = 1 - e.evaluate (D * V) := by simp [Q, e.evaluate_one]
  apply e.exists_polynomial_approximation (F * V) Q (hf.mul hv) hq Z η _ (hQ ▸ hpos) b
  rw [hQ, sub_sub_cancel, e.evaluate_mul F V hf hv, hF, e.evaluate_mul D V hd hv]
  ring

/-- The field generated by polynomial coordinate values and the invertible branch parameter. -/
@[expose] noncomputable def BranchEvaluation.functionField (e : BranchEvaluation k κ⸨X⸩ ι) :
    Subfield κ⸨X⸩ :=
  Subfield.closure {x | ∃ P, Ordinary P ∧ e.evaluate P = x}

namespace BranchEvaluation

open MvPolynomial

variable (e : BranchEvaluation k κ⸨X⸩ ι)

/-- Every function of the branch is a quotient of ordinary polynomials in
its coordinates. Inverting the time variable introduces no further generators. -/
theorem exists_polynomial_fraction {z : κ⸨X⸩} (hz : z ∈ e.functionField) :
    ∃ P Q : MvPolynomial (Option ι) k,
      eval₂Hom e.constants e.values Q ≠ 0 ∧
        eval₂Hom e.constants e.values P / eval₂Hom e.constants e.values Q = z := by
  classical
  by_cases hnz : z = 0
  · exact ⟨0, 1, by simp, by simp [hnz]⟩
  let ev := eval₂Hom e.constants e.values
  let L := Subfield.closure (ev.range : Set κ⸨X⸩)
  have hmem (P : MvPolynomial (Option ι) k) : ev P ∈ L := Subfield.subset_closure ⟨P, rfl⟩
  have hC (b : k) : e.constants b ∈ L := by simpa [ev] using hmem (C b)
  have ht : (e.parameter : κ⸨X⸩) ∈ L := by simpa [ev, values] using hmem (X none)
  have hx (i : ι) : e.coordinates i ∈ L := by simpa [ev, values] using hmem (X (some i))
  have hle : e.functionField ≤ L := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨F, _, rfl⟩
    rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum, map_sum]
    apply L.sum_mem
    intro m _
    rw [evaluate_single, monomial, Units.val_zpow_eq_zpow_val]
    exact L.mul_mem (hC _) (L.mul_mem (L.zpow_mem ht _) (L.prod_mem fun i _ => L.pow_mem (hx i) _))
  have h := Subfield.mem_closure_iff.mp (hle hz)
  rw [Subring.closure_eq] at h
  obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, he⟩ := h
  refine ⟨P, Q, ?_, he⟩
  change ev Q ≠ 0
  intro hQ
  change ev P / ev Q = z at he
  exact hnz (by simpa [hQ] using he.symm)

end BranchEvaluation

/-- Nonvanishing step of [OpenAI2026HamiltonianPermanent, Section 18]. If the coordinate
field contains a uniformizer and lifts of the nonzero residue classes, every nonzero
differential has a polynomial test with traced residue one. -/
theorem BranchEvaluation.exists_polynomial_tracedResidue_one {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) κ] [Finite κ] (e : BranchEvaluation k κ⸨X⸩ ι)
    (ht : (e.parameter : κ⸨X⸩).order ≠ 0)
    (hs : ∃ s ∈ e.functionField, s.order = 1)
    (hlift : ∀ a : κ, a ≠ 0 → ∃ w ∈ e.functionField, w.order = 0 ∧ w.leadingCoeff = a)
    {η : κ⸨X⸩} (hη : η ≠ 0) :
    ∃ P, Ordinary P ∧ tracedResidue p (e.evaluate P * η) = 1 := by
  obtain ⟨s, hsL, hs⟩ := hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  let u := Units.mk0 s hs0
  let z := -1 - η.order
  let T : κ⸨X⸩ := ↑(u ^ z)
  have hT : T ≠ 0 := Units.ne_zero _
  have hTL : T ∈ e.functionField := by
    dsimp only [T]
    rw [Units.val_zpow_eq_zpow_val]
    exact e.functionField.zpow_mem hsL _
  have horder : (T * η).order = -1 := by
    rw [order_mul hT hη, show T.order = z * s.order from order_unit_zpow u z, hs, mul_one]
    dsimp [z]
    omega
  have hlead := leadingCoeff_ne_zero.mpr (mul_ne_zero hT hη)
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) κ 1
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨w, hwL, hw, hwa⟩ := hlift _ (div_ne_zero ha0 hlead)
  have hw0 : w ≠ 0 := leadingCoeff_ne_zero.mp (hwa ▸ div_ne_zero ha0 hlead)
  have hres : tracedResidue p (w * T * η) = 1 := by
    have ho : (w * (T * η)).order = -1 := by
      rw [order_mul hw0 (mul_ne_zero hT hη), hw, horder, zero_add]
    rw [mul_assoc, tracedResidue_apply, ← ho, ← leadingCoeff_eq,
      HahnSeries.leadingCoeff_mul, hwa, div_mul_cancel₀ _ hlead, ha]
  obtain ⟨F, D, hD, hFD⟩ := e.exists_polynomial_fraction (e.functionField.mul_mem hwL hTL)
  rw [← e.evaluate_polynomialAmbient, ← e.evaluate_polynomialAmbient] at hFD
  rw [← e.evaluate_polynomialAmbient] at hD
  obtain ⟨P, hp, hb⟩ := e.exists_fraction_approximation ht _ _
    (ordinary_polynomialAmbient F) (ordinary_polynomialAmbient D) hD _ η
    (((div_eq_iff hD).mp hFD).trans (mul_comm ..)) 0
  rw [sub_mul] at hb
  exact ⟨P, hp, (tracedResidue_eq_of_orderTop_sub_nonneg p hb).symm.trans hres⟩

end Cslib.CartierRow
