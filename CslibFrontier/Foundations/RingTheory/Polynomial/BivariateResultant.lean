/-
Copyright (c) 2026 Mayank Rathee, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, bivariate resultants)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree
import CslibFrontier.Foundations.RingTheory.Polynomial.FractionRingCoprime
import CslibFrontier.Tactic.NatDegree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Bivariate resultant bounds for slice divisibility

For relatively prime bivariate polynomials, enough univariate specialization identities
constrain the degrees of the denominator. The degree argument uses a padded Sylvester
resultant and its vanishing multiplicities. Cancelling a common factor and counting its
zero slices then gives global divisibility and a degree-bounded quotient that agrees with
the supplied quotients wherever the denominator's specialization is nonzero. This follows
[BenSassonCarmonIshaiKoppartySaraf2020], Lemma 4.4 (§4.2) and Appendix D of the JACM version.
-/

public section

open Finset Polynomial Polynomial.Bivariate
open Cslib.ForMathlib.Matrix (natDegree_det_le_sum)
open Cslib.ForMathlib.Polynomial (isCoprime_map_fractionRing_of_isRelPrime)
open scoped Polynomial.Bivariate

namespace Cslib.ForMathlib.Polynomial.Bivariate

variable {F : Type*} [Field F]

private lemma resultant_ne_zero_of_isRelPrime {f g : F[X][Y]} {M : ℕ}
    (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M) :
    Polynomial.resultant f g M g.natDegree ≠ 0 := by
  let i : F[X] →+* FractionRing F[X] := algebraMap F[X] _
  have hinj : Function.Injective i := IsFractionRing.injective F[X] _
  have hbase : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 := fun h0 => by
    have h1 := congrArg i h0
    rw [map_zero, ← Polynomial.resultant_map_map,
      ← natDegree_map_eq_of_injective hinj f, ← natDegree_map_eq_of_injective hinj g] at h1
    exact Polynomial.resultant_ne_zero _ _
      (isCoprime_map_fractionRing_of_isRelPrime hfg) h1
  rw [← Nat.add_sub_of_le hfM, Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ (leadingCoeff_ne_zero.2 hg0))) hbase

/-- A zero specialization at `w` makes every coefficient divisible by `X - C w`. -/
theorem C_X_sub_C_dvd_of_map_evalRingHom_eq_zero {H : F[X][Y]} {w : F}
    (hH : H.map (evalRingHom w) = 0) : C (X - C w) ∣ H := by
  rw [C_dvd_iff_dvd_coeff]
  intro t
  rw [dvd_iff_isRoot, IsRoot.def]
  simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (fun p : F[X] => p.coeff t) hH

private lemma X_sub_C_pow_dvd_resultant_of_map_eq_mul {f g : F[X][Y]} {M : ℕ} {w : F} {p : F[X]}
    (hpM : p.natDegree + g.natDegree ≤ M)
    (hmap : f.map (evalRingHom w) = g.map (evalRingHom w) * p) :
    (X - C w) ^ g.natDegree ∣ Polynomial.resultant f g M g.natDegree := by
  let pC : F[X][Y] := p.map C
  have hneg_deg : (-pC).natDegree + g.natDegree ≤ M := by
    rw [natDegree_neg]; exact (Nat.add_le_add_right natDegree_map_le _).trans hpM
  let H : F[X][Y] := f + g * (-pC)
  have hH_map : H.map (evalRingHom w) = 0 := by
    have hcomp : (evalRingHom w).comp C = RingHom.id F := by
      ext x; simp only [RingHom.comp_apply, coe_evalRingHom, eval_C, RingHom.id_apply]
    have hpC_map : pC.map (evalRingHom w) = p := by
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, hpC_map, hmap,
      mul_neg, add_neg_cancel]
  obtain ⟨H', hH'⟩ := C_X_sub_C_dvd_of_map_evalRingHom_eq_zero hH_map
  refine ⟨Polynomial.resultant H' g M g.natDegree, ?_⟩
  calc Polynomial.resultant f g M g.natDegree
      = Polynomial.resultant H g M g.natDegree :=
        (Polynomial.resultant_add_mul_left f g (-pC) M g.natDegree hneg_deg le_rfl).symm
    _ = Polynomial.resultant (C (X - C w) * H') g M g.natDegree := by rw [hH']
    _ = (X - C w) ^ g.natDegree * Polynomial.resultant H' g M g.natDegree :=
        Polynomial.resultant_C_mul_left H' g M g.natDegree (X - C w)

private lemma natDegree_resultant_le {f g : F[X][Y]} {M n a_T b_T : ℕ}
    (hf : ∀ t, (f.coeff t).natDegree ≤ a_T) (hg : ∀ t, (g.coeff t).natDegree ≤ b_T) :
    (Polynomial.resultant f g M n).natDegree ≤ M * b_T + n * a_T := by
  classical
  let d : Fin (M + n) → ℕ := Fin.addCases (fun _ => b_T) (fun _ => a_T)
  refine (natDegree_det_le_sum (f.sylvester g M n) d fun i j => ?_).trans_eq ?_
  · induction j using Fin.addCases with
    | left j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> [exact hg _; exact Nat.zero_le _]
    | right j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> [exact hf _; exact Nat.zero_le _]
  · simp [d, Fin.sum_univ_add]

/-- A bound on the number of specializations where the relatively prime denominator
divides the numerator with a bounded-degree quotient. The padded resultant counts
each such point with multiplicity at least the outer degree of the denominator. -/
theorem card_mul_natDegree_le_of_isRelPrime_resultant {f g : F[X][Y]} {M a_T b_T : ℕ}
    {W : Finset F} (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M)
    (hfT : ∀ t, (f.coeff t).natDegree ≤ a_T) (hgT : ∀ t, (g.coeff t).natDegree ≤ b_T)
    (hW : ∀ w ∈ W, ∃ p : F[X], p.natDegree + g.natDegree ≤ M ∧
      f.map (evalRingHom w) = g.map (evalRingHom w) * p) :
    g.natDegree * W.card ≤ g.natDegree * a_T + M * b_T := by
  let R : F[X] := Polynomial.resultant f g M g.natDegree
  have hprod_dvd : (∏ w ∈ W, (X - C w) ^ g.natDegree) ∣ R :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit).pow)
      fun w hw => let ⟨_, hpM, hmap⟩ := hW w hw; X_sub_C_pow_dvd_resultant_of_map_eq_mul hpM hmap
  have hprod_deg : (∏ w ∈ W, (X - C w) ^ g.natDegree).natDegree = g.natDegree * W.card := by
    rw [natDegree_prod_of_monic _ _ fun w _ => (monic_X_sub_C w).pow _]
    simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, one_mul,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hle1 : g.natDegree * W.card ≤ R.natDegree :=
    hprod_deg ▸ natDegree_le_of_dvd hprod_dvd (resultant_ne_zero_of_isRelPrime hfg hg0 hfM)
  have hle2 : R.natDegree ≤ M * b_T + g.natDegree * a_T := natDegree_resultant_le hfT hgT
  omega

/-- The relatively prime case of bivariate slice divisibility. If the slice quotients
fit within the numerator's degree budgets in both directions, and the sum of the
two numerator degree bounds relative to the grid sizes is less than one, the
nonzero denominator is a unit. The size condition is written without division. -/
theorem isUnit_of_isRelPrime_of_slice_mul {f g : F[X][Y]} {a b : ℕ} (A B : Finset F)
    (hfg : IsRelPrime f g) (hg : g ≠ 0) (hfX : (swap f).natDegree ≤ a) (hfY : f.natDegree ≤ b)
    (hsize : a * B.card + b * A.card < A.card * B.card)
    (hX : ∀ x ∈ A, ∃ p : F[X], p.natDegree + g.natDegree ≤ b ∧
      f.map (evalRingHom x) = g.map (evalRingHom x) * p)
    (hY : ∀ y ∈ B, ∃ p : F[X], p.natDegree + (swap g).natDegree ≤ a ∧
      f.eval (C y) = g.eval (C y) * p) : IsUnit g := by
  let dX := (swap g).natDegree
  let dY := g.natDegree
  let D := dY * a + dX * b
  have hfg' : IsRelPrime (swap f) (swap g) :=
    IsRelPrime.of_map swap (by simpa only [swap_swap_apply] using hfg)
  have hg' : swap g ≠ 0 := (map_ne_zero_iff swap swap.injective).2 hg
  have hA : dY * A.card ≤ D := by
    simpa only [D, Nat.mul_comm dX b] using
      card_mul_natDegree_le_of_isRelPrime_resultant hfg hg hfY
        ((natDegree_swap_le_iff f a).1 hfX) ((natDegree_swap_le_iff g dX).1 le_rfl) hX
  have hB : dX * B.card ≤ D := by
    have hcoeff (p : F[X][Y]) (j : ℕ) : ((swap p).coeff j).natDegree ≤ p.natDegree := by
      simpa only [swap_swap_apply] using natDegree_coeff_le_natDegree_swap (swap p) j
    have h := card_mul_natDegree_le_of_isRelPrime_resultant hfg' hg' hfX
      (fun j => (hcoeff f j).trans hfY) (hcoeff g)
      (fun y hy => by simpa only [← eval_C_eq_map_swap] using hY y hy)
    exact h.trans_eq (by
      dsimp only [D, dX, dY]
      ring)
  have hD : D = 0 := by
    by_contra hne
    have hle : D * (A.card * B.card) ≤ D * (a * B.card + b * A.card) := calc
      _ = (dY * A.card) * (a * B.card) + (dX * B.card) * (b * A.card) := by
        dsimp only [D]
        ring
      _ ≤ D * (a * B.card) + D * (b * A.card) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
      _ = _ := (Nat.mul_add ..).symm
    exact (Nat.mul_lt_mul_of_pos_left hsize (Nat.pos_of_ne_zero hne)).not_ge hle
  have hcards := Nat.ne_of_gt ((Nat.zero_le _).trans_lt hsize)
  have hApos : 0 < A.card := Nat.pos_of_ne_zero (fun h => hcards (by rw [h, zero_mul]))
  have hBpos : 0 < B.card := Nat.pos_of_ne_zero (fun h => hcards (by rw [h, mul_zero]))
  have hOuter : g.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right ?_ hApos)
    simpa only [hD, zero_mul] using hA
  have hInner : (swap g).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right ?_ hBpos)
    simpa only [hD, zero_mul] using hB
  obtain ⟨p, hp⟩ := natDegree_eq_zero.1 hOuter
  have hpdeg : p.natDegree = 0 := by
    have h := natDegree_coeff_le_natDegree_swap g 0
    rw [hInner, ← hp, coeff_C_zero] at h
    exact Nat.eq_zero_of_le_zero h
  obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hpdeg
  have hcg : CC c = g := (congrArg C hc).trans hp
  have hc0 : c ≠ 0 := fun h => hg (by rw [← hp, ← hc, h, C_0, C_0])
  exact hcg ▸ isUnit_C.2 (isUnit_C.2 (isUnit_iff_ne_zero.2 hc0))

/-- A nonzero bivariate polynomial vanishes identically on at most its inner degree many
coefficient-wise specializations. A nonzero coefficient bounds the exceptional points. -/
theorem card_sub_natDegree_swap_le_filter_map_ne_zero [DecidableEq F]
    (A : Finset F) {p : F[X][Y]} (hp : p ≠ 0) :
    A.card - (swap p).natDegree ≤ (A.filter fun x => p.map (evalRingHom x) ≠ 0).card := by
  have hcoeff : p.coeff p.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hp
  have hzero : (A.filter fun x => p.map (evalRingHom x) = 0).card ≤ (swap p).natDegree :=
    (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hcoeff fun x hx => by
      simpa only [coeff_map, coe_evalRingHom, coeff_zero] using
        congrArg (fun q : F[X] => q.coeff p.natDegree) (mem_filter.1 hx).2).trans
      (natDegree_coeff_le_natDegree_swap p _)
  have hcount := card_filter_add_card_filter_not (s := A) (fun x => p.map (evalRingHom x) = 0)
  change _ + (A.filter fun x => p.map (evalRingHom x) ≠ 0).card = A.card at hcount
  omega

private theorem degree_budgets_lt_grid_sides {a b n m : ℕ}
    (hsize : a * m + b * n < n * m) : a < n ∧ b < m := by
  constructor <;> by_contra! h
  · have := Nat.mul_le_mul_right m h
    omega
  · have := Nat.mul_le_mul_right n h
    rw [Nat.mul_comm m n] at this
    omega

private theorem grid_budget_after_cancellation {a b n m x y n' m' : ℕ}
    (hsize : a * m + b * n < n * m) (hx : x ≤ a) (hy : y ≤ b)
    (hn' : n - x ≤ n') (hm' : m - y ≤ m') :
    (a - x) * m' + (b - y) * n' < n' * m' := by
  obtain ⟨ha, hb⟩ := degree_budgets_lt_grid_sides hsize
  have hxn : x ≤ n := hx.trans ha.le
  have hym : y ≤ m := hy.trans hb.le
  zify [hx, hy, hxn, hym] at hsize ha hb hn' hm' ⊢
  have hxZ : (x : ℤ) ≤ a := by exact_mod_cast hx
  have hnGain : 0 ≤ (n' : ℤ) - (n - x) := by omega
  have hmGain : 0 ≤ (m' : ℤ) - (m - y) := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hxZ) (Int.natCast_nonneg y),
    mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg x),
    mul_nonneg (sub_nonneg.mpr ha.le) hmGain, mul_nonneg (sub_nonneg.mpr hb.le) hnGain,
    mul_nonneg hnGain hmGain]

/-- Bivariate divisibility from bounded-degree slice quotients in both directions.
The numerator's two degree budgets, divided by their respective grid sizes, must sum to
less than one. This is the divisibility conclusion of
[BenSassonCarmonIshaiKoppartySaraf2020], Lemma 4.4. -/
theorem dvd_of_slice_mul {f g : F[X][Y]} {a b : ℕ} (A B : Finset F) (hg : g ≠ 0)
    (hfX : (swap f).natDegree ≤ a) (hfY : f.natDegree ≤ b)
    (hsize : a * B.card + b * A.card < A.card * B.card)
    (hX : ∀ x ∈ A, ∃ p : F[X], p.natDegree + g.natDegree ≤ b ∧
      f.map (evalRingHom x) = g.map (evalRingHom x) * p)
    (hY : ∀ y ∈ B, ∃ p : F[X], p.natDegree + (swap g).natDegree ≤ a ∧
      f.eval (C y) = g.eval (C y) * p) : g ∣ f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · exact dvd_zero _
  let d := gcd f g
  obtain ⟨f', hf'⟩ : d ∣ f := gcd_dvd_left f g
  obtain ⟨g', hg'⟩ : d ∣ g := gcd_dvd_right f g
  have hd : d ≠ 0 := fun h => hg (by rw [hg', h, zero_mul])
  have hf'0 : f' ≠ 0 := fun h => hf (by rw [hf', h, mul_zero])
  have hg'0 : g' ≠ 0 := fun h => hg (by rw [hg', h, mul_zero])
  have hrel : IsRelPrime f' g' := by
    apply gcd_isUnit_iff_isRelPrime.mp
    have hdvd : d * gcd f' g' ∣ gcd f g := by
      rw [hf', hg']
      exact (gcd_mul_left' d f' g').dvd'
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hd).mp (by
      simpa only [mul_one] using hdvd))
  have hfdX := natDegree_swap_mul hd hf'0
  have hfdY := natDegree_mul hd hf'0
  have hgdX := natDegree_swap_mul hd hg'0
  have hgdY := natDegree_mul hd hg'0
  rw [← hf'] at hfdX hfdY
  rw [← hg'] at hgdX hgdY
  let A' := A.filter fun x => d.map (evalRingHom x) ≠ 0
  let B' := B.filter fun y => d.eval (C y) ≠ 0
  have hA' : A.card - (swap d).natDegree ≤ A'.card :=
    card_sub_natDegree_swap_le_filter_map_ne_zero A hd
  have hB' : B.card - d.natDegree ≤ B'.card := by
    simpa only [swap_swap_apply, ← eval_C_eq_map_swap] using
      card_sub_natDegree_swap_le_filter_map_ne_zero B ((map_ne_zero_iff swap swap.injective).2 hd)
  have hsize' := grid_budget_after_cancellation hsize
    (show (swap d).natDegree ≤ a by omega) (show d.natDegree ≤ b by omega) hA' hB'
  have hunit := isUnit_of_isRelPrime_of_slice_mul A' B' hrel hg'0 (by omega) (by omega) hsize'
    (fun x hx => by
      obtain ⟨hxA, hdx⟩ := mem_filter.1 hx
      obtain ⟨p, hp, heq⟩ := hX x hxA
      rw [hf', hg', Polynomial.map_mul, Polynomial.map_mul, mul_assoc] at heq
      exact ⟨p, by omega, mul_left_cancel₀ hdx heq⟩)
    (fun y hy => by
      obtain ⟨hyB, hdy⟩ := mem_filter.1 hy
      obtain ⟨p, hp, heq⟩ := hY y hyB
      rw [hf', hg', eval_mul, eval_mul, mul_assoc] at heq
      exact ⟨p, by omega, mul_left_cancel₀ hdy heq⟩)
  rw [hg', hf']
  exact mul_dvd_mul_left d hunit.dvd

/-- If sufficiently many specializations of `f` in the inner variable are multiples of the
corresponding specializations of `g` by quotients of degree at most `m`, then the outer degree of
`f` is at most `m + g.natDegree`. -/
theorem natDegree_le_of_map_eval_eq_mul {f g : F[X][Y]} {m : ℕ} {W : Finset F}
    (hW_deg : (swap f).natDegree < W.card)
    (hmap : ∀ w ∈ W, ∃ p : F[X], p.natDegree ≤ m ∧
      f.map (evalRingHom w) = g.map (evalRingHom w) * p) :
    f.natDegree ≤ m + g.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun t ht =>
    eq_zero_of_degree_lt_of_eval_finset_eq_zero W (by
      have := natDegree_coeff_le_natDegree_swap f t
      nat_degree) fun w hw => by
      obtain ⟨p, hp, hfw⟩ := hmap w hw
      have hc : (f.coeff t).eval w = (g.map (evalRingHom w) * p).coeff t := by
        simpa only [coeff_map, coe_evalRingHom] using congrArg (fun q : F[X] => q.coeff t) hfw
      exact hc ▸ coeff_eq_zero_of_natDegree_lt (by nat_degree)

/-- A bivariate quotient with the slice degree bounds and agreement on every specialization
where the denominator is nonzero. The numerator's two degree budgets divided by the respective
grid sizes must sum to less than one. Together with
`card_sub_natDegree_swap_le_filter_map_ne_zero` in both directions, this gives the quotient and
agreement bounds of [BenSassonCarmonIshaiKoppartySaraf2020], Lemma 4.4. -/
theorem exists_quotient_of_slice_mul {f g : F[X][Y]} {a b rX rY : ℕ}
    (A B : Finset F) (hg : g ≠ 0) (hfX : (swap f).natDegree ≤ a) (hfY : f.natDegree ≤ b)
    (hsize : a * B.card + b * A.card < A.card * B.card)
    (hgX : rX + (swap g).natDegree ≤ a) (hgY : rY + g.natDegree ≤ b)
    {rows cols : F → F[X]}
    (hX : ∀ x ∈ A, (cols x).natDegree ≤ rY ∧
      f.map (evalRingHom x) = g.map (evalRingHom x) * cols x)
    (hY : ∀ y ∈ B, (rows y).natDegree ≤ rX ∧
      f.eval (C y) = g.eval (C y) * rows y) :
    ∃ q : F[X][Y], f = g * q ∧ (swap q).natDegree ≤ rX ∧ q.natDegree ≤ rY ∧
      (∀ x ∈ A, g.map (evalRingHom x) ≠ 0 → q.map (evalRingHom x) = cols x) ∧
      (∀ y ∈ B, g.eval (C y) ≠ 0 → q.eval (C y) = rows y) := by
  obtain ⟨ha, hb⟩ := degree_budgets_lt_grid_sides hsize
  have hdegX : (swap f).natDegree ≤ rX + (swap g).natDegree :=
    natDegree_le_of_map_eval_eq_mul (W := B) (by simpa only [swap_swap_apply] using hfY.trans_lt hb)
      fun y hy => ⟨rows y, (hY y hy).1, by simpa only [← eval_C_eq_map_swap] using (hY y hy).2⟩
  have hdegY : f.natDegree ≤ rY + g.natDegree :=
    natDegree_le_of_map_eval_eq_mul (hfX.trans_lt ha) fun x hx => ⟨cols x, hX x hx⟩
  obtain ⟨q, hq⟩ := dvd_of_slice_mul A B hg hfX hfY hsize
    (fun x hx => ⟨cols x, (Nat.add_le_add_right (hX x hx).1 _).trans hgY, (hX x hx).2⟩)
    (fun y hy => ⟨rows y, (Nat.add_le_add_right (hY y hy).1 _).trans hgX, (hY y hy).2⟩)
  have hqdeg : (swap q).natDegree ≤ rX ∧ q.natDegree ≤ rY := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    rw [hq, natDegree_swap_mul hg hq0] at hdegX
    rw [hq, natDegree_mul hg hq0] at hdegY
    omega
  refine ⟨q, hq, hqdeg.1, hqdeg.2, ?_, ?_⟩
  · intro x hx hgx
    have he := (hX x hx).2
    rw [hq, Polynomial.map_mul] at he
    exact mul_left_cancel₀ hgx he
  · intro y hy hgy
    have he := (hY y hy).2
    rw [hq, eval_mul] at he
    exact mul_left_cancel₀ hgy he

end Cslib.ForMathlib.Polynomial.Bivariate
