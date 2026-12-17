/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Positivity.Finset

/-!
# All-Alphabet Nonlinear Lloyd's Theorem

This module proves Lloyd's theorem (`lloyd_theorem`) in full generality over arbitrary finite
alphabets `α` of cardinality `q ≥ 2` (prime power or composite) and for unrestricted
(not necessarily linear) `e`-perfect codes `C` of length `n ≥ e ≥ 1`.

Using purely rational orthogonal character kernels `charKer z T f ∈ ℚ` without roots of unity or
`Real`, it proves that Lloyd's polynomial `lloydPoly q n e` splits completely over `e` distinct
integer roots `1 ≤ x₀ < ⋯ < x_{e-1} ≤ n`.

## Main results

* `Cslib.Code.TietavainenGolay.lloydPoly_eq_krawtchouk_comp`: shifted Krawtchouk identity
  `lloydPoly q (m + 1) e = (krawtchoukPoly ℚ q m e).comp (X - 1)`.
* `Cslib.Code.TietavainenGolay.lloydPoly_eval_zero`,
  `Cslib.Code.TietavainenGolay.lloydPoly_eval_one`: boundary evaluations of `lloydPoly`.
* `Cslib.Code.TietavainenGolay.lloyd_theorem`: all-alphabet (`∀ q ≥ 2`) nonlinear Lloyd's
  theorem.

## Implementation notes

* The rational kernel `charKer z T f = ∏ i ∈ T, (if f i = z i then q - 1 else -1)` avoids
  complex roots of unity and works uniformly over any finite alphabet `α`.
* The proof of `lloyd_theorem` is factored into three conceptual stages: spherical ball summation
  (`sum_charKer_ball`), perfection annihilation of active Krawtchouk degrees
  (`lloydPoly_annihilates_charKer_sum`), and Krawtchouk-inversion lower bound `e ≤ S.card`
  (`card_active_krawtchouk_degrees_ge`).
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Rational Polynomial and Lloyd Polynomial Identities -/

section LloydPolyBasics

/-- Lloyd's polynomial is a shifted Krawtchouk polynomial:
`Ψ_e(X; m + 1, q) = K_e(X - 1; m, q)`. -/
lemma lloydPoly_eq_krawtchouk_comp (q m e : ℕ) :
    lloydPoly q (m + 1) e =
      (Polynomial.krawtchoukPoly ℚ (q : ℚ) m e).comp (Polynomial.X - 1) := by
  induction e with
  | zero => simp [lloydPoly]
  | succ e ih =>
    unfold lloydPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, Polynomial.krawtchoukPoly_succ_sub]
    ring

private lemma lloydPoly_natDegree {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).natDegree = e := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.natDegree_comp,
    Polynomial.natDegree_krawtchoukPoly hq0 m e]
  have h1 : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by
    change (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree = 1
    exact Polynomial.natDegree_X_sub_C 1
  rw [h1, mul_one]

private lemma lloydPoly_leadingCoeff {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).leadingCoeff = (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.leadingCoeff_comp]
  · have hmon : (Polynomial.X - 1 : Polynomial ℚ).leadingCoeff = 1 :=
      Polynomial.monic_X_sub_C 1
    rw [hmon, one_pow, mul_one, Polynomial.leadingCoeff_krawtchoukPoly hq0 m e,
      div_eq_mul_inv]
  · change (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree ≠ 0
    rw [Polynomial.natDegree_X_sub_C]
    norm_num

/-- Evaluation of `lloydPoly q n e` at `0` equals the Hamming sphere-packing volume. -/
lemma lloydPoly_eval_zero (q n e : ℕ) :
    (lloydPoly q n e).eval 0 = ∑ j ∈ range (e + 1), (n.choose j : ℚ) * ((q : ℚ) - 1) ^ j := by
  unfold lloydPoly
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => Polynomial.eval_krawtchoukPoly_zero (q : ℚ) n j

/-- Evaluation of `lloydPoly q (m + 1) e` at `1` equals `C(m, e) * (q - 1)^e`. -/
lemma lloydPoly_eval_one (q m e : ℕ) :
    (lloydPoly q (m + 1) e).eval 1 = (m.choose e : ℚ) * ((q : ℚ) - 1) ^ e := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, Polynomial.eval_krawtchoukPoly_zero]

private lemma poly_prod_X_sub_C_dvd {S : Finset ℚ} {P : Polynomial ℚ}
    (hroots : ∀ r ∈ S, P.eval r = 0) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ r ∈ S, P.eval r = 0 := fun r hr => hroots r (Finset.mem_insert_of_mem hr)
    obtain ⟨Q, hQ⟩ := ih hS
    have ha0 : P.eval a = 0 := hroots a (Finset.mem_insert_self a S)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ r ∈ S, (Polynomial.X - Polynomial.C r).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro har
      exact ha (har ▸ hr)
    have hQa : Q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    rw [Finset.prod_insert ha]
    refine ⟨R, ?_⟩
    rw [hQ, hR]
    ring

private lemma poly_eq_C_leadingCoeff_mul_prod {S : Finset ℚ} {P : Polynomial ℚ}
    (hP : P ≠ 0) (hroots : ∀ r ∈ S, P.eval r = 0) (hcard : S.card = P.natDegree) :
    P = Polynomial.C P.leadingCoeff * ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
  obtain ⟨Q, hQ⟩ := poly_prod_X_sub_C_dvd hroots
  have hmon : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hP hQ
  have hdeg : P.natDegree = S.card + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQne,
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hQdeg : Q.natDegree = 0 := by omega
  have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have hlc : P.leadingCoeff = Q.coeff 0 := by
    conv_lhs => rw [hQ, hQc]
    rw [Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C]
  conv_lhs => rw [hQ, hQc, ← hlc, mul_comm]

end LloydPolyBasics

/-! ### Rational Character Kernel, Spherical Eigenfunctions, and Gram Identity -/

section CharacterKernel

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

private def charKer (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℚ :=
  ∏ i : T, if f i = z i.val then (Fintype.card α : ℚ) - 1 else -1

private lemma sum_charKer_single (a : α) :
    ∑ b : α, (if a = b then (Fintype.card α : ℚ) - 1 else -1) = 0 := by
  have hsplit : (univ : Finset α) = insert a (univ.erase a) :=
    (Finset.insert_erase (mem_univ a)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase a univ)]
  simp only [ite_true]
  have hrest : ∑ b ∈ univ.erase a, (if a = b then (Fintype.card α : ℚ) - 1 else -1) =
      -((Fintype.card α : ℚ) - 1) := by
    have hneg : ∀ b ∈ univ.erase a,
        (if a = b then (Fintype.card α : ℚ) - 1 else -1) = (-1 : ℚ) := by
      intro b hb
      have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).left
      simp [hne]
    rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (mem_univ a), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  rw [hrest, add_neg_cancel]

private lemma sum_charKer_erase (a c : α) :
    ∑ b ∈ univ.erase c, (if a = b then (Fintype.card α : ℚ) - 1 else -1) =
      -(if a = c then (Fintype.card α : ℚ) - 1 else -1) := by
  have h0 := sum_charKer_single a
  have hsplit : (univ : Finset α) = insert c (univ.erase c) :=
    (Finset.insert_erase (mem_univ c)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase c univ)] at h0
  linarith

private def charKerFactor (T : Finset (Fin n)) (f : T → α) (i : Fin n) (a : α) : ℚ :=
  if hi : i ∈ T then (if f ⟨i, hi⟩ = a then (Fintype.card α : ℚ) - 1 else -1) else 1

private lemma charKer_eq_prod_univ (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) :
    charKer z T f = ∏ i : Fin n, charKerFactor T f i (z i) := by
  unfold charKer charKerFactor
  symm
  rw [← Finset.prod_subset (subset_univ T)]
  · rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun i _ => by simp [i.property]
  · intro i _ hiT
    simp [hiT]

private lemma sum_charKer_univ {T : Finset (Fin n)} (hT : 1 ≤ T.card) (f : T → α) :
    ∑ z : Fin n → α, charKer z T f = 0 := by
  simp_rw [charKer_eq_prod_univ]
  rw [← Fintype.prod_sum]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT
  refine Finset.prod_eq_zero (mem_univ i₀) ?_
  simp only [charKerFactor, hi₀, dite_true]
  exact sum_charKer_single (f ⟨i₀, hi₀⟩)

private lemma sum_charKer_sphere (c : Fin n → α) (T : Finset (Fin n)) (f : T → α) (j : ℕ) :
    ∑ z ∈ univ.filter (fun z : Fin n → α => codeWordDist z c = j), charKer z T f =
      (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n j).eval (T.card : ℚ) *
        charKer c T f := by
  rw [sphere_eq_biUnion_fibers c j, Finset.sum_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  -- Evaluate the sum on each exact coordinate-difference fiber `Δ` of cardinality `j`.
  have hfiber : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j,
      ∑ z ∈ (univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ),
        charKer z T f =
      (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) *
        charKer c T f := by
    intro Δ hΔ
    have hΔj : Δ.card = j := (Finset.mem_powersetCard.mp hΔ).right
    let F : Finset (Fin n → α) :=
      univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ
    have hsum_eq : ∑ z ∈ F, charKer z T f =
        ∑ g : (∀ i : Δ, {a : α // a ≠ c i.val}),
          (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
            ∏ i : Δ, charKerFactor T f i.val (g i).val := by
      rw [← Finset.sum_coe_sort F]
      refine Fintype.sum_equiv (sphereFiberEquiv c Δ) _ _ fun z => ?_
      rw [charKer_eq_prod_univ]
      have hsplit_u : (univ : Finset (Fin n)) = (univ \ Δ) ∪ Δ := by
        ext i
        simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]
        tauto
      conv_lhs => rw [hsplit_u, Finset.prod_union Finset.sdiff_disjoint]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiΔ : i ∉ Δ := (Finset.mem_sdiff.mp hi).right
        have hzc : z.val i = c i := by
          by_contra hne
          have hmem : i ∈ univ.filter fun k => z.val k ≠ c k :=
            Finset.mem_filter.mpr ⟨mem_univ i, hne⟩
          rw [(Finset.mem_filter.mp z.property).right] at hmem
          exact hiΔ hmem
        rw [hzc]
      · rw [← Finset.prod_coe_sort Δ]
        refine Finset.prod_congr rfl fun i _ => rfl
    change ∑ z ∈ F, charKer z T f = _
    rw [hsum_eq, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (i : Δ) (a : {a : α // a ≠ c i.val}) =>
        charKerFactor T f i.val a.val)]
    have hinner : ∀ i : Δ,
        (∑ a : {a : α // a ≠ c i.val}, charKerFactor T f i.val a.val) =
          (if i.val ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            charKerFactor T f i.val (c i.val) := by
      intro i
      have hsum_er : ∑ a : {a : α // a ≠ c i.val}, charKerFactor T f i.val a.val =
          ∑ b ∈ univ.erase (c i.val), charKerFactor T f i.val b := by
        rw [← Finset.sum_coe_sort (univ.erase (c i.val))]
        refine Fintype.sum_equiv
          { toFun := fun a => ⟨a.val, Finset.mem_erase.mpr ⟨a.property, mem_univ _⟩⟩
            invFun := fun b => ⟨b.val, (Finset.mem_erase.mp b.property).left⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun _ => rfl
      rw [hsum_er]
      by_cases hiT : i.val ∈ T
      · simp only [charKerFactor, hiT, dite_true, ite_true]
        rw [sum_charKer_erase, neg_one_mul]
      · simp only [charKerFactor, hiT, dite_false, ite_false, mul_one]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (mem_univ (c i.val)), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨c i.val⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib,
      Finset.prod_coe_sort Δ (fun i => if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1),
      Finset.prod_coe_sort Δ (fun i => charKerFactor T f i (c i))]
    have hfac1 : (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
        (∏ i ∈ Δ, charKerFactor T f i (c i)) = charKer c T f := by
      rw [← Finset.prod_union Finset.sdiff_disjoint]
      have hu : (univ \ Δ) ∪ Δ = univ := by
        ext i
        simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]
        tauto
      rw [hu, charKer_eq_prod_univ]
    have hfac2 : ∏ i ∈ Δ, (if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) =
        (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Δ.filter fun i => i ∈ T) = T ∩ Δ := by
        ext i
        simp only [mem_filter, mem_inter]
        tauto
      have h2 : (Δ.filter fun i => i ∉ T).card = j - (T ∩ Δ).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := Δ) (p := fun i => i ∈ T)
        rw [h1, hΔj] at hs
        omega
      rw [h1, h2]
    calc (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
          ((∏ i ∈ Δ, if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            ∏ i ∈ Δ, charKerFactor T f i (c i))
        = (∏ i ∈ Δ, if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            ((∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
              ∏ i ∈ Δ, charKerFactor T f i (c i)) := by ring
      _ = (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) *
            charKer c T f := by rw [hfac1, hfac2]
  rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul]
  congr 1
  simpa only [Fintype.card_fin] using
    Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly (Fintype.card α : ℚ) T j

/-- Summing `charKer z T f` over the closed Hamming ball of radius `e` around `c` multiplies
`charKer c T f` by the Lloyd eigenvalue `(lloydPoly |α| n e).eval T.card`. -/
private lemma sum_charKer_ball (c : Fin n → α) (T : Finset (Fin n)) (f : T → α) (e : ℕ) :
    ∑ z ∈ univ.filter (fun z => codeWordDist z c ≤ e), charKer z T f =
      (lloydPoly (Fintype.card α) n e).eval (T.card : ℚ) * charKer c T f := by
  have hpart : (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) =
      (range (e + 1)).biUnion fun j =>
        univ.filter fun z : Fin n → α => codeWordDist z c = j := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun hz => ⟨codeWordDist z c, Nat.lt_succ_of_le hz, rfl⟩,
      fun ⟨_, hj, rfl⟩ => Nat.le_of_lt_succ hj⟩
  rw [hpart, Finset.sum_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  simp_rw [sum_charKer_sphere, ← Finset.sum_mul]
  unfold lloydPoly
  rw [Polynomial.eval_finsetSum]

private lemma sum_charKer_gram_single (a b : α) :
    ∑ x : α, (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
        (if x = b then (Fintype.card α : ℚ) - 1 else -1) =
      (Fintype.card α : ℚ) * (if a = b then (Fintype.card α : ℚ) - 1 else -1) := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have hsplit : (univ : Finset α) = insert a (univ.erase a) :=
      (Finset.insert_erase (mem_univ a)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase a univ)]
    simp only [ite_true]
    have hrest : ∑ x ∈ univ.erase a,
        (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) =
        (Fintype.card α : ℚ) - 1 := by
      have h1 : ∀ x ∈ univ.erase a,
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
            (if x = a then (Fintype.card α : ℚ) - 1 else -1) = 1 := by
        intro x hx
        simp [(Finset.mem_erase.mp hx).left]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Nat.cast_sub hpos, Nat.cast_one]
    rw [hrest]
    ring
  · simp only [hab, ite_false]
    have hge2 : 2 ≤ Fintype.card α := by
      have hpair : ({a, b} : Finset α).card ≤ (univ : Finset α).card :=
        Finset.card_le_univ _
      rw [Finset.card_pair hab, Finset.card_univ] at hpair
      exact hpair
    have hsplit1 : (univ : Finset α) = insert a (univ.erase a) :=
      (Finset.insert_erase (mem_univ a)).symm
    have hb_er : b ∈ univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
    have hsplit2 : univ.erase a = insert b ((univ.erase a).erase b) :=
      (Finset.insert_erase hb_er).symm
    rw [hsplit1, Finset.sum_insert (Finset.notMem_erase a univ),
      hsplit2, Finset.sum_insert (Finset.notMem_erase b _)]
    simp only [ite_true, hab, ite_false, Ne.symm hab]
    have hrest : ∑ x ∈ (univ.erase a).erase b,
        (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
          (if x = b then (Fintype.card α : ℚ) - 1 else -1) =
        (Fintype.card α : ℚ) - 2 := by
      have h1 : ∀ x ∈ (univ.erase a).erase b,
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
            (if x = b then (Fintype.card α : ℚ) - 1 else -1) = 1 := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).left
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).right).left
        simp [hxa, hxb]
      have hcard : ((univ.erase a).erase b).card = Fintype.card α - 2 := by finset_card
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        hcard, Nat.cast_sub hge2]
      norm_num
    rw [hrest]
    ring

private lemma sum_charKer_gram (z c : Fin n → α) (k : ℕ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, charKer z T f * charKer c T f =
      (Fintype.card α : ℚ) ^ k *
        (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n k).eval
          (codeWordDist z c : ℚ) := by
  let D : Finset (Fin n) := univ.filter fun i => z i ≠ c i
  have hinner : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ f : T → α, charKer z T f * charKer c T f =
        (Fintype.card α : ℚ) ^ k *
          (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
    intro T hT
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).right
    have hprod : ∀ f : T → α, charKer z T f * charKer c T f =
        ∏ i : T, (if f i = z i.val then (Fintype.card α : ℚ) - 1 else -1) *
          (if f i = c i.val then (Fintype.card α : ℚ) - 1 else -1) := fun f => by
      unfold charKer
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : T) (x : α) =>
      (if x = z i.val then (Fintype.card α : ℚ) - 1 else -1) *
        (if x = c i.val then (Fintype.card α : ℚ) - 1 else -1))]
    simp_rw [sum_charKer_gram_single]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTk,
      Finset.prod_coe_sort T (fun i => if z i = c i then (Fintype.card α : ℚ) - 1 else -1)]
    have hfac : ∏ i ∈ T, (if z i = c i then (Fintype.card α : ℚ) - 1 else -1) =
        (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
      have hne : (T.filter fun i => ¬ z i = c i) = D ∩ T := by
        ext i
        simp only [D, mem_filter, mem_inter, mem_univ, true_and]
        tauto
      have heq : (T.filter fun i => z i = c i).card = k - (D ∩ T).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := T) (p := fun i => z i = c i)
        rw [hne, hTk] at hs
        omega
      rw [hne, heq]
    rw [hfac]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hpull : ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      (Fintype.card α : ℚ) ^ k * (-1 : ℚ) ^ (D ∩ T).card *
        ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) =
      (Fintype.card α : ℚ) ^ k * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hpull]
  congr 1
  change _ = (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n k).eval (D.card : ℚ)
  simpa only [Fintype.card_fin] using
    Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly (Fintype.card α : ℚ) D k

/-! ### Lloyd's Theorem -/

/-- For an `e`-perfect code `C`, any nonzero character sum at weight `k ≥ 1` forces `k` to be a
root of `lloydPoly |α| n e`. -/
private lemma lloydPoly_annihilates_charKer_sum {e : ℕ} {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) {k : ℕ} (hk : 1 ≤ k) (T : Finset (Fin n)) (hTk : T.card = k)
    (f : T → α) :
    (lloydPoly (Fintype.card α) n e).eval (k : ℚ) * (∑ c ∈ C, charKer c T f) = 0 := by
  have huniv : (univ : Finset (Fin n → α)) =
      C.biUnion fun c => univ.filter fun z => codeWordDist z c ≤ e := by
    ext z
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    obtain ⟨c, ⟨hcC, hdz⟩, _⟩ := hC z
    exact ⟨c, hcC, hdz⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z => codeWordDist z c ≤ e) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨c, _, huniq⟩ := hC z
    exact hne ((huniq c₁ ⟨hc₁, (Finset.mem_filter.mp hz₁).right⟩).trans
      (huniq c₂ ⟨hc₂, (Finset.mem_filter.mp hz₂).right⟩).symm)
  calc
    (lloydPoly (Fintype.card α) n e).eval (k : ℚ) * (∑ c ∈ C, charKer c T f)
        = ∑ c ∈ C, (lloydPoly (Fintype.card α) n e).eval (T.card : ℚ) * charKer c T f := by
          rw [hTk, Finset.mul_sum]
    _ = ∑ c ∈ C, ∑ z ∈ univ.filter (fun z => codeWordDist z c ≤ e), charKer z T f :=
          Finset.sum_congr rfl fun c _ => (sum_charKer_ball c T f e).symm
    _ = ∑ z ∈ C.biUnion (fun c => univ.filter fun z => codeWordDist z c ≤ e),
          charKer z T f := (Finset.sum_biUnion hdisj).symm
    _ = ∑ z : Fin n → α, charKer z T f := by rw [← huniv]
    _ = 0 := sum_charKer_univ (hTk ▸ hk) f

/-- Active nonzero Krawtchouk degrees `k ∈ {1, …, m + 1}` whose dual character sum does not
vanish on `C`. -/
private def activeKrawtchoukDegrees {m : ℕ} (C : Finset (Fin (m + 1) → α)) : Finset ℕ :=
  (Icc 1 (m + 1)).filter fun k =>
    ∃ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
      ∃ f : T → α, ∑ c ∈ C, charKer c T f ≠ 0

/-- Krawtchouk-inversion lower bound: an `e`-perfect code of length `m + 1 ≥ e` has at least `e`
active nonzero dual degrees `k ∈ {1, …, m + 1}` with nonvanishing character sums. -/
private lemma card_active_krawtchouk_degrees_ge {m e : ℕ}
    (hq : 2 ≤ Fintype.card α) (hen : e ≤ m + 1)
    {C : Finset (Fin (m + 1) → α)} (hC : IsPerfectCode e C) :
    e ≤ (activeKrawtchoukDegrees C).card := by
  classical
  set q := Fintype.card α
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : Finset ℕ := activeKrawtchoukDegrees C
  by_contra hlt
  push Not at hlt
  -- Construct a word `z` at exact distance `e` from some codeword `c₀ ∈ C`.
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < q)
  obtain ⟨c₀, ⟨hc₀C, _⟩, _⟩ := hC (fun _ => a₀)
  have hex_diff : ∀ i : Fin (m + 1), ∃ b : α, b ≠ c₀ i := by
    intro i
    have hcard_er : (univ.erase (c₀ i)).card = q - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (univ.erase (c₀ i)).card)
    exact ⟨b, (Finset.mem_erase.mp hb).left⟩
  choose diff hdiff using hex_diff
  let z : Fin (m + 1) → α := fun i => if i.val < e then diff i else c₀ i
  have hdzc0 : codeWordDist z c₀ = e := by
    unfold codeWordDist
    have hfilt : (univ.filter fun i : Fin (m + 1) => z i ≠ c₀ i) =
        univ.filter fun i : Fin (m + 1) => i.val < e := by
      ext i
      simp only [mem_filter, mem_univ, true_and, z]
      by_cases hi : i.val < e
      · simp [hi, hdiff i]
      · simp [hi]
    rw [hfilt]
    have hbij : (univ.filter fun i : Fin (m + 1) => i.val < e).card = (range e).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hke : k < e := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hke⟩, rfl⟩
    rw [hbij, Finset.card_range]
  -- By perfection, no codeword lies at distance `≤ S.card < e` from `z`.
  have hN_zero : ∀ j ≤ S.card, (C.filter fun c => codeWordDist z c = j).card = 0 := by
    intro j hj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hcC hdzc
    have hle : codeWordDist z c ≤ e := by omega
    obtain ⟨_, _, huniq⟩ := hC z
    have hcc0 : c = c₀ := (huniq c ⟨hcC, hle⟩).trans (huniq c₀ ⟨hc₀C, hdzc0.le⟩).symm
    rw [hcc0, hdzc0] at hdzc
    omega
  -- Expand the annihilator `g(X) = ∏_{k ∈ S} (X - k)` in the Krawtchouk basis of degree `≤ S.card`.
  let g : Polynomial ℚ := ∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℚ))
  have hg_deg : g.natDegree ≤ S.card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  obtain ⟨lam, hlam⟩ :=
    Polynomial.exists_coeffs_eq_sum_krawtchoukPoly hq_ne (m + 1) S.card g hg_deg
  let A : ℕ → ℚ := fun k =>
    (q : ℚ)⁻¹ ^ k * ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
      ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f
  have hA_eq : ∀ k : ℕ,
      A k = ∑ c ∈ C,
        (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) k).eval (codeWordDist z c : ℚ) := by
    intro k
    simp only [A]
    have hswap : ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
        ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f =
        ∑ c ∈ C, ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
          ∑ f : T → α, charKer z T f * charKer c T f := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_comm
    rw [hswap]
    simp_rw [sum_charKer_gram, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_ne, one_pow, one_mul]
  have hA_zero : ∀ k ∈ Icc 1 (m + 1), k ∉ S → A k = 0 := by
    intro k hkIcc hkS
    simp only [A]
    suffices h0 : ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
        ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun f _ => ?_
    have hsum0 : ∑ c ∈ C, charKer c T f = 0 := by
      by_contra hne
      exact hkS (Finset.mem_filter.mpr ⟨hkIcc, T, hT, f, hne⟩)
    rw [hsum0, mul_zero]
  have hA0 : A 0 = (C.card : ℚ) := by
    rw [hA_eq 0]
    simp [Polynomial.krawtchoukPoly_zero]
  -- Krawtchouk orthogonality makes `∑_k g(k) A_k = 0`, contradicting `g(0) * |C| ≠ 0`.
  have hinv : ∀ j ≤ S.card,
      ∑ k ∈ range (m + 2),
        (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) j).eval (k : ℚ) * A k = 0 := by
    intro j hj
    simp_rw [hA_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c hcC => ?_
    rw [Polynomial.krawtchoukPoly_orth (q : ℚ) j (codeWordDist_le_length z c)]
    have hne : j ≠ codeWordDist z c := by
      intro heq
      have hmem : c ∈ C.filter fun c => codeWordDist z c = j :=
        Finset.mem_filter.mpr ⟨hcC, heq.symm⟩
      have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
      have h0 := hN_zero j hj
      omega
    simp [hne]
  have htot0 : ∑ k ∈ range (m + 2), g.eval (k : ℚ) * A k = 0 := by
    have hg_eval : ∀ k : ℕ, g.eval (k : ℚ) =
        ∑ j ∈ range (S.card + 1),
          lam j * (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) j).eval (k : ℚ) := by
      intro k
      conv_lhs => rw [hlam]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => by simp
    simp_rw [hg_eval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ S.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hfactor :
        ∑ k ∈ range (m + 2),
            lam j * (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) j).eval (k : ℚ) * A k =
          lam j * ∑ k ∈ range (m + 2),
            (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) j).eval (k : ℚ) * A k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, hinv j hj_le, mul_zero]
  have htot_eq : ∑ k ∈ range (m + 2), g.eval (k : ℚ) * A k = g.eval 0 * (C.card : ℚ) := by
    rw [Finset.sum_eq_single 0]
    · rw [Nat.cast_zero, hA0]
    · intro k hk hne
      have hkIcc : k ∈ Icc 1 (m + 1) := by
        rw [Finset.mem_Icc]
        have hlt_m := Finset.mem_range.mp hk
        omega
      by_cases hkS : k ∈ S
      · have hgk0 : g.eval (k : ℚ) = 0 := by
          unfold g
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hkS (by simp)
        rw [hgk0, zero_mul]
      · rw [hA_zero k hkIcc hkS, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  rw [htot_eq] at htot0
  have hCpos : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨c₀, hc₀C⟩)
  have hg0_ne : g.eval 0 ≠ 0 := by
    unfold g
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k hkS
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).left).left
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hg0_ne hCpos htot0

/-- General `q`-ary nonlinear Lloyd's theorem (Lloyd 1957; Lenstra 1972): for every finite
alphabet `α` of size `q ≥ 2`, every `1 ≤ e ≤ n`, and every `e`-perfect code `C`, Lloyd's polynomial
`lloydPoly q n e` has `e` distinct integer roots in `{1, …, n}` and splits completely over them. -/
theorem lloyd_theorem {e : ℕ}
    (hq : 2 ≤ Fintype.card α) (he1 : 1 ≤ e) (hen : e ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ x : Fin e → ℕ,
      StrictMono x ∧
      (∀ i : Fin e, 1 ≤ x i ∧ x i ≤ n) ∧
      (∀ i : Fin e, (lloydPoly (Fintype.card α) n e).eval (x i : ℚ) = 0) ∧
      Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (Fintype.card α) n e =
        Polynomial.C ((Fintype.card α : ℚ) ^ e) *
          ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)) := by
  classical
  set q := Fintype.card α
  have hq1 : 1 ≤ q := by omega
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set S : Finset ℕ := activeKrawtchoukDegrees C
  have hS_roots : ∀ k ∈ S, (lloydPoly q (m + 1) e).eval (k : ℚ) = 0 := by
    intro k hkS
    rcases Finset.mem_filter.mp hkS with ⟨hkIcc, T, hT, f, hne⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).left
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).right
    exact (mul_eq_zero.mp (lloydPoly_annihilates_charKer_sum hC hk1 T hTk f)).resolve_right hne
  have hS_ge_e : e ≤ S.card := card_active_krawtchouk_degrees_ge hq hen hC
  have hPne : lloydPoly q (m + 1) e ≠ 0 := by
    intro h0
    have hlc := lloydPoly_leadingCoeff hq1 m e
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    have hne : (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (neg_ne_zero.mpr hq_ne)) (inv_ne_zero (by positivity))
    exact hne hlc.symm
  let SQ : Finset ℚ := S.image (Nat.cast : ℕ → ℚ)
  have hSQ_card : SQ.card = S.card := Finset.card_image_of_injective S Nat.cast_injective
  have hSQ_roots : ∀ r ∈ SQ, (lloydPoly q (m + 1) e).eval r = 0 := by
    intro r hr
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hr
    exact hS_roots k hkS
  have hS_le_e : S.card ≤ e := by
    obtain ⟨Q, hQ⟩ := poly_prod_X_sub_C_dvd hSQ_roots
    have hmon : (∏ r ∈ SQ, (Polynomial.X - Polynomial.C r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
    have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
    have hdeg := lloydPoly_natDegree hq1 m e
    rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQne,
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hSQ_card] at hdeg
    omega
  have hS_eq : S.card = e := le_antisymm hS_le_e hS_ge_e
  let emb : Fin e ↪o ℕ := S.orderEmbOfFin hS_eq
  refine ⟨emb, emb.strictMono, ?_, ?_, ?_⟩
  · intro i
    have hmem : emb i ∈ S := Finset.orderEmbOfFin_mem S hS_eq i
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).left
  · intro i
    exact hS_roots (emb i) (Finset.orderEmbOfFin_mem S hS_eq i)
  · have hsplit := poly_eq_C_leadingCoeff_mul_prod hPne hSQ_roots
      (by rw [hSQ_card, hS_eq, lloydPoly_natDegree hq1 m e])
    have hprod_eq : ∏ r ∈ SQ, (Polynomial.X - Polynomial.C r) =
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (emb i : ℚ)) := by
      simp only [SQ]
      rw [Finset.prod_image (fun a _ b _ h => Nat.cast_injective h)]
      symm
      refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.orderEmbOfFin_mem S hS_eq i
      · intro i₁ _ i₂ _ h
        exact emb.injective h
      · intro k hkS
        have hrange := Finset.range_orderEmbOfFin S hS_eq
        have hk_mem : k ∈ Set.range emb := by
          rw [hrange]
          exact hkS
        obtain ⟨i, rfl⟩ := hk_mem
        exact ⟨i, mem_univ i, rfl⟩
      · intro i _
        rfl
    rw [hsplit, hprod_eq, lloydPoly_leadingCoeff hq1 m e, ← mul_assoc, ← map_mul]
    congr 1
    congr 1
    have hfac : (e.factorial : ℚ) ≠ 0 := by positivity
    calc
      (-1 : ℚ) ^ e * (e.factorial : ℚ) * ((-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹)
          = ((-1 : ℚ) * -(q : ℚ)) ^ e * ((e.factorial : ℚ) * (e.factorial : ℚ)⁻¹) := by
            rw [mul_pow]
            ring
      _ = (q : ℚ) ^ e := by rw [mul_inv_cancel₀ hfac, mul_one, neg_mul_neg, one_mul]

end CharacterKernel

end Cslib.Code.TietavainenGolay
