/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate (Lucas prime-power polynomial and Smolensky martingale)

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-power Lucas `MOD_{p^r}` polynomials and coordinatewise Smolensky martingale

This module provides two self-contained finite algebraic tools over `ZMod p` for a prime `p`:

1. **Exact degree-`(p^r - 1)` Lucas polynomial for `MOD_{p^r}`:**
   `lucasModPrPoly p r t := ∏_{j < r} (1 - e_{p^j}(y)^{p - 1})` has total degree at most `p^r - 1`
   (`lucasModPrPoly_totalDegree_le`) and evaluates identically on `BitString t` to the negated
   canonical modular gate `bitVal (ZMod p) (!modGate (p ^ r) t y)` (`lucasModPrPoly_eval`), reusing
   the base-`p` Lucas digit characterization from `PrimePowerDvd.lean`.
2. **Coordinatewise `{0, 1/p, 1}` Smolensky conditional-expectation martingale:**
   For any finite set `A₀` of active inputs (`∃ v, u x v ≠ 0`), the coordinatewise potential
   `smolenskyPot` satisfies exact martingale conservation (`smolenskyPot_martingale_step`),
   yielding deterministic greedy wire selection (`smolensky_greedy_wire`), single-round false-zero
   shrinkage `|falseZeroSet| ≤ |A| / p` (`smolensky_round_shrinkage`), and multi-round
   `smolenskyOrApprox` shrinkage with error at most `(1 / p)^ℓ * |A₀|` and zero false positives on
   the zero input (`smolensky_multi_round_shrinkage`).

## Main definitions

* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.elemSymmPoly`: degree-`u` elementary symmetric
  polynomial over `Fin t`.
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.lucasModPrPoly`: degree-`(p^r - 1)` Lucas
  polynomial computing `!modGate (p ^ r) t` over `ZMod p`.
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolenskyTerm`, `smolenskyPot`, `falseZeroSet`,
  `smolenskyOrApprox`: coordinatewise Smolensky conditional-expectation potential and multi-round
  OR-gate polynomial approximator.

## Main results

* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.lucasModPrPoly_totalDegree_le`
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.lucasModPrPoly_eval`
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolenskyPot_initial`
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolenskyPot_martingale_step`
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolensky_round_shrinkage`
* `Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolensky_multi_round_shrinkage`

## References

* [É. Lucas, *Théorie des fonctions numériques simplement périodiques*][Lucas1878]
* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*,
  STOC 1987, 77–82.
-/

open scoped BigOperators
open Cslib Cslib.BitString Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean.LucasSmolenskyMartingale

/-! ## 1. Exact Degree-`(p^r - 1)` Lucas Polynomial for `MOD_{p^r}` -/

/-- Degree-`u` elementary symmetric polynomial `e_u` in `t` variables over `R`. -/
@[expose] public noncomputable def elemSymmPoly (t u : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin t) R :=
  ∑ S ∈ (Finset.univ : Finset (Fin t)).powersetCard u, ∏ i ∈ S, MvPolynomial.X i

/-- Lucas polynomial `∏_{j < r} (1 - e_{p^j}(y)^{p - 1})` computing `!modGate (p^r) t` over
`ZMod p`. -/
@[expose] public noncomputable def lucasModPrPoly (p r t : ℕ) : MvPolynomial (Fin t) (ZMod p) :=
  ∏ j ∈ Finset.range r, (1 - (elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1))

private lemma totalDegree_elemSymmPoly_le (t u : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    (elemSymmPoly t u R).totalDegree ≤ u := by
  unfold elemSymmPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro S hS
  have hcard : S.card = u := (Finset.mem_powersetCard.mp hS).2
  calc (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin t) R)).totalDegree
      ≤ ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin t) R).totalDegree :=
        MvPolynomial.totalDegree_finsetProd S _
    _ = ∑ _i ∈ S, 1 := by simp [MvPolynomial.totalDegree_X]
    _ = u := by simp [hcard]

private lemma geom_telescoping_sum_nat {p : ℕ} (hp : 1 ≤ p) :
    ∀ r : ℕ, ∑ j ∈ Finset.range r, (p - 1) * p ^ j = p ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_telescoping_sum_nat hp r, Nat.sub_mul, one_mul, pow_succ']
    set X := p ^ r
    set Y := p * X
    have hX : 1 ≤ X := Nat.one_le_pow r p hp
    have hXY : X ≤ Y := Nat.le_mul_of_pos_left X (by omega)
    omega

/-- The total degree of `lucasModPrPoly p r t` is at most `p ^ r - 1`. -/
public theorem lucasModPrPoly_totalDegree_le {p : ℕ} [Fact p.Prime] (r t : ℕ) :
    (lucasModPrPoly p r t).totalDegree ≤ p ^ r - 1 := by
  have hp1 : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  unfold lucasModPrPoly
  calc (∏ j ∈ Finset.range r, (1 - (elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1))).totalDegree
      ≤ ∑ j ∈ Finset.range r,
          (1 - (elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j ∈ Finset.range r, (p - 1) * p ^ j := by
        apply Finset.sum_le_sum
        intro j _
        have hpow : ((elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1)).totalDegree ≤
            (p - 1) * p ^ j := by
          calc ((elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1)).totalDegree
              ≤ (p - 1) * (elemSymmPoly t (p ^ j) (ZMod p)).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ (p - 1) * p ^ j :=
                Nat.mul_le_mul_left (p - 1) (totalDegree_elemSymmPoly_le t (p ^ j) (ZMod p))
        have hneg : (-((elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1))).totalDegree ≤
            (p - 1) * p ^ j := by
          rw [← neg_one_smul (ZMod p)]
          exact (MvPolynomial.totalDegree_smul_le (-1 : ZMod p) _).trans hpow
        calc (1 - (elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1)).totalDegree
            = (1 + -((elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1))).totalDegree := by
              rw [sub_eq_add_neg]
          _ ≤ max (1 : MvPolynomial (Fin t) (ZMod p)).totalDegree
                (-((elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1))).totalDegree :=
              MvPolynomial.totalDegree_add _ _
          _ ≤ (p - 1) * p ^ j := by
              rw [MvPolynomial.totalDegree_one]
              exact max_le (Nat.zero_le _) hneg
    _ = p ^ r - 1 := geom_telescoping_sum_nat hp1 r

private lemma eval_elemSymmPoly (t u : ℕ) (R : Type*) [CommRing R] (y : BitString t) :
    MvPolynomial.eval (fun v => bitVal R (y v)) (elemSymmPoly t u R) =
      (((Finset.univ.filter fun i : Fin t => y i = true).card.choose u : ℕ) : R) := by
  unfold elemSymmPoly
  rw [map_sum]
  set onSet : Finset (Fin t) := Finset.univ.filter fun i => y i = true
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin t)).powersetCard u,
      MvPolynomial.eval (fun v => bitVal R (y v))
        (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin t) R)) =
        if S ⊆ onSet then (1 : R) else 0 := by
    intro S _
    rw [map_prod]
    by_cases hsub : S ⊆ onSet
    · rw [ite_eq_left hsub]
      apply Finset.prod_eq_one
      intro i hi
      have hyi : y i = true := (Finset.mem_filter.mp (hsub hi)).2
      simp [MvPolynomial.eval_X, bitVal, hyi]
    · rw [ite_eq_right hsub]
      have hex : ∃ i ∈ S, y i = false := by
        by_contra hall
        apply hsub
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        cases hy : y i
        · exact False.elim (hall ⟨i, hi, hy⟩)
        · rfl
      rcases hex with ⟨i₀, hi₀, hy₀⟩
      refine Finset.prod_eq_zero hi₀ ?_
      simp [MvPolynomial.eval_X, bitVal, hy₀]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin t)).powersetCard u).filter (fun S => S ⊆ onSet) =
      onSet.powersetCard u := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_one]

/-- Exact Boolean identity: `lucasModPrPoly p r t` evaluates on `y : BitString t` to
`bitVal (ZMod p) (!modGate (p ^ r) t y)` (i.e., `1` when the Hamming weight of `y` is divisible
by `p ^ r`, and `0` otherwise). -/
public theorem lucasModPrPoly_eval {p : ℕ} [Fact p.Prime] (r t : ℕ) (y : BitString t) :
    MvPolynomial.eval (fun v => bitVal (ZMod p) (y v)) (lucasModPrPoly p r t) =
      bitVal (ZMod p) (!modGate (p ^ r) t y) := by
  have hp : p.Prime := Fact.out
  set N := (Finset.univ.filter fun i : Fin t => y i = true).card
  unfold lucasModPrPoly
  rw [map_prod]
  have hfactor : ∀ j ∈ Finset.range r,
      MvPolynomial.eval (fun v => bitVal (ZMod p) (y v))
        (1 - (elemSymmPoly t (p ^ j) (ZMod p)) ^ (p - 1)) =
        if p ∣ N.choose (p ^ j) then (1 : ZMod p) else 0 := by
    intro j _
    rw [map_sub, map_one, map_pow, eval_elemSymmPoly, ZMod.pow_card_sub_one]
    have hzero_iff : ((N.choose (p ^ j) : ℕ) : ZMod p) = 0 ↔ p ∣ N.choose (p ^ j) :=
      ZMod.natCast_eq_zero_iff _ _
    by_cases hdvd : p ∣ N.choose (p ^ j)
    · have hz : ((N.choose (p ^ j) : ℕ) : ZMod p) = 0 := hzero_iff.mpr hdvd
      change (1 - if ((N.choose (p ^ j) : ℕ) : ZMod p) ≠ 0 then (1 : ZMod p) else 0) =
        if p ∣ N.choose (p ^ j) then 1 else 0
      rw [hz, ite_eq_right (not_not.mpr rfl), sub_zero, ite_eq_left hdvd]
    · have hnz : ((N.choose (p ^ j) : ℕ) : ZMod p) ≠ 0 := fun h => hdvd (hzero_iff.mp h)
      change (1 - if ((N.choose (p ^ j) : ℕ) : ZMod p) ≠ 0 then (1 : ZMod p) else 0) =
        if p ∣ N.choose (p ^ j) then 1 else 0
      rw [ite_eq_left hnz, sub_self, ite_eq_right hdvd]
  rw [Finset.prod_congr rfl hfactor]
  have hmod_def : modGate (p ^ r) t y = decide (N % p ^ r ≠ 0) := rfl
  rw [hmod_def]
  by_cases hdvd : p ^ r ∣ N
  · have hmod : N % p ^ r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hall : ∀ j < r, p ∣ N.choose (p ^ j) :=
      (Cslib.ForMathlib.Nat.pow_dvd_iff_forall_dvd_choose hp r N).mp hdvd
    rw [hmod, show decide (0 ≠ 0) = false by decide, Bool.not_false, bitVal_true]
    exact Finset.prod_eq_one fun j hj => by rw [ite_eq_left (hall j (Finset.mem_range.mp hj))]
  · have hmod : N % p ^ r ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hnot_all : ¬ ∀ j < r, p ∣ N.choose (p ^ j) :=
      fun hall => hdvd ((Cslib.ForMathlib.Nat.pow_dvd_iff_forall_dvd_choose hp r N).mpr hall)
    have hex : ∃ j ∈ Finset.range r, ¬ p ∣ N.choose (p ^ j) := by
      by_contra hno
      exact hnot_all fun j hj =>
        Decidable.byContradiction fun hnd => hno ⟨j, Finset.mem_range.mpr hj, hnd⟩
    rcases hex with ⟨j₀, hj₀, hnd₀⟩
    rw [decide_eq_true_eq.mpr hmod, Bool.not_true, bitVal_false]
    exact Finset.prod_eq_zero hj₀ (by rw [ite_eq_right hnd₀])

/-! ## 2. Coordinatewise `{0, 1/p, 1}` Smolensky Martingale -/

/-- Coordinatewise `{0, 1/p, 1}` Smolensky conditional-expectation term. -/
@[expose] public def smolenskyTerm {α : Type*} (p : ℕ) {t : ℕ} (u : α → Fin t → ZMod p)
    (x : α) (j : ℕ) (coeffs : Fin t → ZMod p) : ℚ :=
  if ∃ v : Fin t, j ≤ v.val ∧ u x v ≠ 0 then (1 : ℚ) / (p : ℚ)
  else if (∑ v ∈ Finset.univ.filter (fun v : Fin t => v.val < j), coeffs v * u x v) = 0 then 1
  else 0

/-- Summed Smolensky conditional-expectation potential over active inputs `A`. -/
@[expose] public def smolenskyPot {α : Type*} (p : ℕ) {t : ℕ} (u : α → Fin t → ZMod p)
    (A : Finset α) (j : ℕ) (coeffs : Fin t → ZMod p) : ℚ :=
  ∑ x ∈ A, smolenskyTerm p u x j coeffs

/-- Subset of `A` on which the linear form `∑ coeffs_v u(x)_v` falsely vanishes. -/
@[expose] public def falseZeroSet {α : Type*} (p : ℕ) {t : ℕ} (u : α → Fin t → ZMod p)
    (A : Finset α) (coeffs : Fin t → ZMod p) : Finset α :=
  A.filter fun x => (∑ v : Fin t, coeffs v * u x v) = 0

/-- Multi-round Smolensky OR-gate approximating polynomial over `ZMod p`. -/
@[expose] public def smolenskyOrApprox {p ℓ t : ℕ} (forms : Fin ℓ → Fin t → ZMod p)
    (y : Fin t → ZMod p) : ZMod p :=
  1 - ∏ τ : Fin ℓ, (1 - (∑ v : Fin t, forms τ v * y v) ^ (p - 1))

/-- At wire `j = 0`, every active point `x ∈ A` (`∃ v, u x v ≠ 0`) contributes `1 / p`, so
`smolenskyPot p u A 0 coeffs = A.card / p`. -/
public theorem smolenskyPot_initial {α : Type*} (p : ℕ) {t : ℕ} (u : α → Fin t → ZMod p)
    (A : Finset α) (coeffs : Fin t → ZMod p)
    (hact : ∀ x ∈ A, ∃ v : Fin t, u x v ≠ 0) :
    smolenskyPot p u A 0 coeffs = (A.card : ℚ) / (p : ℚ) := by
  unfold smolenskyPot
  have hterm : ∀ x ∈ A, smolenskyTerm p u x 0 coeffs = (1 : ℚ) / (p : ℚ) := by
    intro x hx
    rcases hact x hx with ⟨v, hv⟩
    unfold smolenskyTerm
    rw [ite_eq_left ⟨v, Nat.zero_le v.val, hv⟩]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Exact coordinatewise one-step martingale conservation for `smolenskyTerm` over `ZMod p`. -/
public theorem smolenskyTerm_martingale_step {α : Type*} (p : ℕ) [Fact p.Prime] {t : ℕ}
    (u : α → Fin t → ZMod p) (x : α) (j : Fin t) (coeffs : Fin t → ZMod p) :
    ((1 : ℚ) / (p : ℚ)) *
      ∑ a : ZMod p, smolenskyTerm p u x (j.val + 1) (Function.update coeffs j a) =
      smolenskyTerm p u x j.val coeffs := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp_pos)
  by_cases htail : ∃ v : Fin t, j.val + 1 ≤ v.val ∧ u x v ≠ 0
  · have htail0 : ∃ v : Fin t, j.val ≤ v.val ∧ u x v ≠ 0 := by
      rcases htail with ⟨v, hv1, hv2⟩
      exact ⟨v, Nat.le_of_succ_le hv1, hv2⟩
    have hconst : ∀ a : ZMod p,
        smolenskyTerm p u x (j.val + 1) (Function.update coeffs j a) = (1 : ℚ) / (p : ℚ) := by
      intro a; unfold smolenskyTerm; rw [ite_eq_left htail]
    have hrhs : smolenskyTerm p u x j.val coeffs = (1 : ℚ) / (p : ℚ) := by
      unfold smolenskyTerm; rw [ite_eq_left htail0]
    simp_rw [hconst]
    rw [hrhs, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hp_ne, one_mul]
  · set prefSet : Finset (Fin t) := Finset.univ.filter fun v : Fin t => v.val < j.val
    have hj_not_pref : j ∉ prefSet := by simp [prefSet]
    have hfilt_succ :
        Finset.univ.filter (fun v : Fin t => v.val < j.val + 1) = insert j prefSet := by
      ext v
      simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hv
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt
      · rintro (hvj | hlt)
        · rw [hvj]; exact Nat.lt_succ_self j.val
        · exact Nat.lt_succ_of_lt hlt
    set prevSum : ZMod p := ∑ v ∈ prefSet, coeffs v * u x v
    have hsum_upd : ∀ a : ZMod p,
        (∑ v ∈ Finset.univ.filter (fun v : Fin t => v.val < j.val + 1),
          (Function.update coeffs j a) v * u x v) = prevSum + a * u x j := by
      intro a
      rw [hfilt_succ, Finset.sum_insert hj_not_pref, Function.update_self]
      have hrest : ∑ v ∈ prefSet, (Function.update coeffs j a) v * u x v = prevSum := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvj : v ≠ j := by rintro rfl; exact hj_not_pref hv
        rw [Function.update_of_ne hvj]
      rw [hrest, add_comm]
    by_cases huxj : u x j ≠ 0
    · have htail0 : ∃ v : Fin t, j.val ≤ v.val ∧ u x v ≠ 0 := ⟨j, le_rfl, huxj⟩
      have hrhs : smolenskyTerm p u x j.val coeffs = (1 : ℚ) / (p : ℚ) := by
        unfold smolenskyTerm; rw [ite_eq_left htail0]
      let target : ZMod p := -prevSum * (u x j)⁻¹
      have hterm_a : ∀ a : ZMod p,
          smolenskyTerm p u x (j.val + 1) (Function.update coeffs j a) =
            if a = target then 1 else 0 := by
        intro a
        unfold smolenskyTerm
        rw [ite_eq_right htail, hsum_upd a]
        have heq_iff : prevSum + a * u x j = 0 ↔ a = target := by
          constructor
          · intro h0
            have h1 : a * u x j = -prevSum := eq_neg_of_add_eq_zero_right h0
            calc a = (a * u x j) * (u x j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ huxj, mul_one]
              _ = target := by rw [h1]
          · rintro rfl
            simp only [target]
            rw [mul_assoc, inv_mul_cancel₀ huxj, mul_one, add_neg_cancel]
        by_cases ha : a = target
        · rw [ite_eq_left (heq_iff.mpr ha), ite_eq_left ha]
        · rw [ite_eq_right (fun h => ha (heq_iff.mp h)), ite_eq_right ha]
      simp_rw [hterm_a]
      rw [Finset.sum_ite_eq' Finset.univ target, ite_eq_left (Finset.mem_univ target),
        mul_one, hrhs]
    · have huxj0 : u x j = 0 := Decidable.byContradiction fun h => huxj h
      have hnot_tail0 : ¬ ∃ v : Fin t, j.val ≤ v.val ∧ u x v ≠ 0 := by
        rintro ⟨v, hvle, hvnz⟩
        rcases Nat.eq_or_lt_of_le hvle with heq | hlt
        · have hvj : v = j := Fin.ext heq.symm
          rw [hvj] at hvnz
          exact hvnz huxj0
        · exact htail ⟨v, hlt, hvnz⟩
      have hrhs : smolenskyTerm p u x j.val coeffs = if prevSum = 0 then 1 else 0 := by
        unfold smolenskyTerm
        rw [ite_eq_right hnot_tail0]
      have hconst : ∀ a : ZMod p,
          smolenskyTerm p u x (j.val + 1) (Function.update coeffs j a) =
            smolenskyTerm p u x j.val coeffs := by
        intro a
        unfold smolenskyTerm
        rw [ite_eq_right htail, hsum_upd a, huxj0, mul_zero, add_zero]
        exact hrhs.symm
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel hp_ne, one_mul]

/-- Exact coordinatewise martingale conservation for `smolenskyPot`. -/
public theorem smolenskyPot_martingale_step {α : Type*} (p : ℕ) [Fact p.Prime] {t : ℕ}
    (u : α → Fin t → ZMod p) (A : Finset α) (j : Fin t) (coeffs : Fin t → ZMod p) :
    ((1 : ℚ) / (p : ℚ)) *
      ∑ a : ZMod p, smolenskyPot p u A (j.val + 1) (Function.update coeffs j a) =
      smolenskyPot p u A j.val coeffs := by
  unfold smolenskyPot
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact smolenskyTerm_martingale_step p u x j coeffs

/-- Greedy wire selection for `smolenskyPot`: at each wire `j`, some coefficient `a : ZMod p`
does not increase the potential. -/
public theorem smolensky_greedy_wire {α : Type*} (p : ℕ) [Fact p.Prime] {t : ℕ}
    (u : α → Fin t → ZMod p) (A : Finset α) (j : Fin t) (coeffs : Fin t → ZMod p) :
    ∃ a : ZMod p, smolenskyPot p u A (j.val + 1) (Function.update coeffs j a) ≤
      smolenskyPot p u A j.val coeffs := by
  by_contra hnone
  have hall : ∀ a ∈ (Finset.univ : Finset (ZMod p)),
      smolenskyPot p u A j.val coeffs <
        smolenskyPot p u A (j.val + 1) (Function.update coeffs j a) := by
    intro a _; exact lt_of_not_ge fun hle => hnone ⟨a, hle⟩
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne hall
  rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul] at hlt
  have hcons := smolenskyPot_martingale_step p u A j coeffs
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum_eq : ∑ a : ZMod p, smolenskyPot p u A (j.val + 1) (Function.update coeffs j a) =
      (p : ℚ) * smolenskyPot p u A j.val coeffs := by
    calc ∑ a : ZMod p, smolenskyPot p u A (j.val + 1) (Function.update coeffs j a)
        = (p : ℚ) * (((1 : ℚ) / (p : ℚ)) *
            ∑ a : ZMod p, smolenskyPot p u A (j.val + 1) (Function.update coeffs j a)) := by
          field_simp [ne_of_gt hp_pos]
      _ = (p : ℚ) * smolenskyPot p u A j.val coeffs := by rw [hcons]
  linarith

private lemma smolenskyPot_terminal_eq_falseZeroSet {α : Type*} (p : ℕ) {t : ℕ}
    (u : α → Fin t → ZMod p) (A : Finset α) (coeffs : Fin t → ZMod p) :
    smolenskyPot p u A t coeffs = ((falseZeroSet p u A coeffs).card : ℚ) := by
  unfold smolenskyPot falseZeroSet
  have hterm : ∀ x ∈ A, smolenskyTerm p u x t coeffs =
      if (∑ v : Fin t, coeffs v * u x v) = 0 then (1 : ℚ) else 0 := by
    intro x _
    unfold smolenskyTerm
    have hnot : ¬ ∃ v : Fin t, t ≤ v.val ∧ u x v ≠ 0 := by
      rintro ⟨v, hv, _⟩; exact Nat.not_le_of_gt v.isLt hv
    have hfilt : Finset.univ.filter (fun v : Fin t => v.val < t) = Finset.univ := by
      ext v; simp
    rw [ite_eq_right hnot, hfilt]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Single-round Smolensky shrinkage: iterating greedy wire selection across `j = 0..t-1` yields
`coeffs : Fin t → ZMod p` with `|(falseZeroSet p u A coeffs)| ≤ |A| / p`. -/
public theorem smolensky_round_shrinkage {α : Type*} (p : ℕ) [Fact p.Prime] {t : ℕ}
    (u : α → Fin t → ZMod p) (A : Finset α)
    (hact : ∀ x ∈ A, ∃ v : Fin t, u x v ≠ 0) :
    ∃ coeffs : Fin t → ZMod p,
      ((falseZeroSet p u A coeffs).card : ℚ) ≤ (A.card : ℚ) / (p : ℚ) := by
  have hwalk : ∀ j : ℕ, j ≤ t → ∃ coeffs : Fin t → ZMod p,
      smolenskyPot p u A j coeffs ≤ (A.card : ℚ) / (p : ℚ) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨fun _ => 0, le_of_eq (smolenskyPot_initial p u A (fun _ => 0) hact)⟩
    | succ j ih =>
      obtain ⟨cPrev, hcPrev⟩ := ih (Nat.le_of_succ_le hj)
      let jFin : Fin t := ⟨j, hj⟩
      obtain ⟨a, ha⟩ := smolensky_greedy_wire p u A jFin cPrev
      exact ⟨Function.update cPrev jFin a, le_trans ha hcPrev⟩
  obtain ⟨coeffs, hcoeffs⟩ := hwalk t le_rfl
  rw [smolenskyPot_terminal_eq_falseZeroSet] at hcoeffs
  exact ⟨coeffs, hcoeffs⟩

/-- Multi-round Smolensky `OR` approximation with zero false positives on `y = 0` and sharp
`(1 / p) ^ ℓ * |A₀|` false-zero shrinkage over `ZMod p`. -/
public theorem smolensky_multi_round_shrinkage {α : Type*}
    (p : ℕ) [Fact p.Prime] {t : ℕ}
    (u : α → Fin t → ZMod p) (A₀ : Finset α)
    (hact : ∀ x ∈ A₀, ∃ v : Fin t, u x v ≠ 0) (ℓ : ℕ) :
    ∃ forms : Fin ℓ → Fin t → ZMod p,
      smolenskyOrApprox forms (fun _ => 0) = 0 ∧
      ((A₀.filter (fun x => smolenskyOrApprox forms (u x) ≠ 1)).card : ℚ) ≤
        ((1 : ℚ) / (p : ℚ)) ^ ℓ * (A₀.card : ℚ) := by
  induction ℓ with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · simp [smolenskyOrApprox]
    · simp only [pow_zero, one_mul]
      exact_mod_cast Finset.card_filter_le A₀ _
  | succ ℓ ih =>
    obtain ⟨formsPrev, _, hcardPrev⟩ := ih
    set A_prev := A₀.filter fun x => smolenskyOrApprox formsPrev (u x) ≠ 1
    have hact_prev : ∀ x ∈ A_prev, ∃ v : Fin t, u x v ≠ 0 :=
      fun x hx => hact x (Finset.mem_filter.mp hx).1
    obtain ⟨cNext, hcNext⟩ := smolensky_round_shrinkage p u A_prev hact_prev
    let formsNext : Fin (ℓ + 1) → Fin t → ZMod p := Fin.snoc formsPrev cNext
    refine ⟨formsNext, ?_, ?_⟩
    · unfold smolenskyOrApprox
      have h1 : ∀ τ : Fin (ℓ + 1),
          (1 - (∑ v : Fin t, formsNext τ v * (0 : ZMod p)) ^ (p - 1)) = (1 : ZMod p) := by
        intro τ
        have hp_sub_pos : p - 1 ≠ 0 := by
          have := (Fact.out : p.Prime).two_le; omega
        simp [zero_pow hp_sub_pos]
      simp_rw [h1]
      simp
    · have hsub : A₀.filter (fun x => smolenskyOrApprox formsNext (u x) ≠ 1) ⊆
          falseZeroSet p u A_prev cNext := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxA₀, hneq1⟩
        have hprod_ne0 : (∏ τ : Fin (ℓ + 1),
            (1 - (∑ v : Fin t, formsNext τ v * u x v) ^ (p - 1))) ≠ 0 := by
          intro hp0
          apply hneq1
          unfold smolenskyOrApprox
          rw [hp0, sub_zero]
        rw [Fin.prod_univ_castSucc] at hprod_ne0
        have hprev_ne0 : (∏ i : Fin ℓ,
            (1 - (∑ v : Fin t, formsPrev i v * u x v) ^ (p - 1))) ≠ 0 := by
          intro h0
          apply hprod_ne0
          simp [formsNext, Fin.snoc_castSucc, h0]
        have hlast_ne0 : (1 - (∑ v : Fin t, cNext v * u x v) ^ (p - 1)) ≠ 0 := by
          intro h0
          apply hprod_ne0
          simp [formsNext, Fin.snoc_last, h0]
        have hx_prev : x ∈ A_prev := by
          refine Finset.mem_filter.mpr ⟨hxA₀, ?_⟩
          intro heq1
          unfold smolenskyOrApprox at heq1
          exact hprev_ne0 (sub_eq_zero.mp (by linear_combination -heq1))
        refine Finset.mem_filter.mpr ⟨hx_prev, ?_⟩
        by_contra hsum_ne0
        exact hlast_ne0 (by rw [ZMod.pow_card_sub_one_eq_one hsum_ne0, sub_self])
      have hcard_le : ((A₀.filter (fun x => smolenskyOrApprox formsNext (u x) ≠ 1)).card : ℚ) ≤
          ((falseZeroSet p u A_prev cNext).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hfac_nn : (0 : ℚ) ≤ (1 : ℚ) / (p : ℚ) := by positivity
      calc ((A₀.filter (fun x => smolenskyOrApprox formsNext (u x) ≠ 1)).card : ℚ)
          ≤ ((falseZeroSet p u A_prev cNext).card : ℚ) := hcard_le
        _ ≤ (A_prev.card : ℚ) / (p : ℚ) := hcNext
        _ = ((1 : ℚ) / (p : ℚ)) * (A_prev.card : ℚ) := by ring
        _ ≤ ((1 : ℚ) / (p : ℚ)) * (((1 : ℚ) / (p : ℚ)) ^ ℓ * (A₀.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hcardPrev hfac_nn
        _ = ((1 : ℚ) / (p : ℚ)) ^ (ℓ + 1) * (A₀.card : ℚ) := by rw [pow_succ']; ring

end Cslib.Circuits.Boolean.LucasSmolenskyMartingale
