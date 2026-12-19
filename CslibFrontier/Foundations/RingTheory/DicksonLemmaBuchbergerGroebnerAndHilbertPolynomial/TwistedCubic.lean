/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.MacaulayHilbert

import Mathlib.Tactic.FinCases

/-!
# Hilbert Function of the Projective Twisted Cubic

Pure-algebraic (`assert_not_exists Real`, `assert_not_exists Complex`) computation of the exact
Hilbert function `3 * d + 1` of the projective twisted cubic ideal
`⟨X Z - Y², Y W - Z², X W - Y Z⟩ ⊆ K[X, Y, Z, W]` over every field `K`, via a `grevlex 4`
Gröbner basis verified by Buchberger's `S`-polynomial criterion.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.finrank_homogQuotPiece_twistedCubic`: exact graded quotient
  dimension `3 * d + 1` over every field `K`.

## References

* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 9 §3).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped BigOperators MonomialOrder

universe u

section TwistedCubicHelpers

variable {n : ℕ} {K : Type u} [Field K]

private lemma hasZeroRem_sPoly_symm (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {f g : MvPolynomial (Fin n) K}
    (h : HasZeroRem ord G (ord.sPolynomial f g)) : HasZeroRem ord G (ord.sPolynomial g f) := by
  rw [ord.sPolynomial_antisymm]
  obtain ⟨q, hq_eq, hq_le⟩ := h
  refine ⟨fun p => -q p, by simp only [hq_eq, neg_mul, Finset.sum_neg_distrib], fun p hp hne => ?_⟩
  rw [neg_mul] at hne ⊢
  rw [ord.degree_neg, ord.degree_neg]
  exact hq_le p hp (neg_ne_zero.mp hne)

private lemma hasZeroRem_pair (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {g₁ g₂ c₁ c₂ f : MvPolynomial (Fin n) K}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (hne : g₁ ≠ g₂) (hfeq : f = c₁ * g₁ + c₂ * g₂)
    (h1 : c₁ * g₁ ≠ 0 → ord.degree (c₁ * g₁) ≼[ord] ord.degree f)
    (h2 : c₂ * g₂ ≠ 0 → ord.degree (c₂ * g₂) ≼[ord] ord.degree f) :
    HasZeroRem ord G f := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  refine ⟨fun g => if g = g₁ then c₁ else if g = g₂ then c₂ else 0, ?_, fun g _ hgnz => ?_⟩
  · rw [← Finset.sum_subset (Finset.insert_subset hg₁ (Finset.singleton_subset_iff.mpr hg₂)),
      Finset.sum_pair hne]
    · simp only [↓reduceIte, hne.symm, hfeq]
    · intro x _ hxnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      simp only [hxnot.left, hxnot.right, ↓reduceIte, zero_mul]
  · dsimp only at hgnz ⊢
    split_ifs at hgnz ⊢ with h1' h2'
    · exact h1'.symm ▸ h1 (h1' ▸ hgnz)
    · exact h2'.symm ▸ h2 (h2' ▸ hgnz)
    · exact False.elim (hgnz (zero_mul g))

private lemma degree_monomial_sub_monomial (ord : MonomialOrder (Fin n)) {α β : Fin n →₀ ℕ}
    (hlt : α ≺[ord] β) :
    MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1 ≠ 0 ∧
      ord.degree (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = β ∧
      ord.leadingCoeff (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = -1 := by
  classical
  have hlt' : ord.degree (MvPolynomial.monomial α (1 : K)) ≺[ord]
      ord.degree (-MvPolynomial.monomial β (1 : K)) := by
    rw [ord.degree_neg, ord.degree_monomial, ord.degree_monomial, ite_eq_right one_ne_zero,
      ite_eq_right one_ne_zero]
    exact hlt
  have hsub : MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1 =
      -MvPolynomial.monomial β 1 + MvPolynomial.monomial α 1 := by ring
  have hlc :
      ord.leadingCoeff (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = -1 := by
    rw [hsub, ord.leadingCoeff_add_of_lt hlt', ord.leadingCoeff_neg, ord.leadingCoeff_monomial]
  refine ⟨ord.leadingCoeff_ne_zero_iff.mp (hlc ▸ neg_ne_zero.mpr one_ne_zero), ?_, hlc⟩
  rw [hsub, ord.degree_add_of_lt hlt', ord.degree_neg, ord.degree_monomial,
    ite_eq_right one_ne_zero]

private lemma sPolynomial_of_lc_neg_one (ord : MonomialOrder (Fin n))
    {g₁ g₂ : MvPolynomial (Fin n) K} {m₁ m₂ d₁ d₂ : Fin n →₀ ℕ}
    (hm₁ : ord.degree g₁ = m₁) (hc₁ : ord.leadingCoeff g₁ = -1)
    (hm₂ : ord.degree g₂ = m₂) (hc₂ : ord.leadingCoeff g₂ = -1)
    (hd₁ : m₂ - m₁ = d₁) (hd₂ : m₁ - m₂ = d₂) :
    ord.sPolynomial g₁ g₂ =
      -(MvPolynomial.monomial d₁ (1 : K) * g₁) + MvPolynomial.monomial d₂ (1 : K) * g₂ := by
  unfold MonomialOrder.sPolynomial
  rw [hm₁, hc₁, hm₂, hc₂, hd₁, hd₂]
  have hneg : ∀ d : Fin n →₀ ℕ,
      MvPolynomial.monomial d (-1 : K) = -MvPolynomial.monomial d (1 : K) := fun d => by
    rw [← neg_one_smul K (MvPolynomial.monomial d (1 : K)), MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [hneg d₁, hneg d₂, neg_mul, neg_mul, sub_neg_eq_add]

private lemma hasZeroRem_sPoly_of_lc_neg_one_single (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {g₁ g₂ g₀ c : MvPolynomial (Fin n) K}
    {m₁ m₂ d₁ d₂ : Fin n →₀ ℕ} (hg₀ : g₀ ∈ G)
    (hm₁ : ord.degree g₁ = m₁) (hc₁ : ord.leadingCoeff g₁ = -1)
    (hm₂ : ord.degree g₂ = m₂) (hc₂ : ord.leadingCoeff g₂ = -1)
    (hd₁ : m₂ - m₁ = d₁) (hd₂ : m₁ - m₂ = d₂)
    (heq : -(MvPolynomial.monomial d₁ (1 : K) * g₁) + MvPolynomial.monomial d₂ (1 : K) * g₂ =
      c * g₀) :
    HasZeroRem ord G (ord.sPolynomial g₁ g₂) := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  rw [sPolynomial_of_lc_neg_one ord hm₁ hc₁ hm₂ hc₂ hd₁ hd₂, heq]
  refine ⟨fun g => if g = g₀ then c else 0, ?_, fun g _ hne => ?_⟩
  · rw [Finset.sum_eq_single g₀ (fun _ _ h => by simp only [h, ↓reduceIte, zero_mul])
      (fun h => False.elim (h hg₀))]
    simp only [↓reduceIte]
  · by_cases hgg : g = g₀
    · subst hgg
      simp only [↓reduceIte, le_rfl]
    · simp only [hgg, ↓reduceIte, zero_mul, ne_eq, not_true_eq_false] at hne

private noncomputable def mk4 (x y z w : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin 4 =>
    if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w

private lemma mk4_0 (x y z w : ℕ) : mk4 x y z w 0 = x := rfl
private lemma mk4_1 (x y z w : ℕ) : mk4 x y z w 1 = y := rfl
private lemma mk4_2 (x y z w : ℕ) : mk4 x y z w 2 = z := rfl
private lemma mk4_3 (x y z w : ℕ) : mk4 x y z w 3 = w := rfl

private lemma mk4_degree (x y z w : ℕ) : (mk4 x y z w).degree = x + y + z + w :=
  (Finsupp.degree_eq_sum _).trans (Fin.sum_univ_four _)

private lemma mk4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    mk4 a₁ b₁ c₁ d₁ + mk4 a₂ b₂ c₂ d₂ = mk4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i
  fin_cases i <;> rfl

private lemma mk4_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    mk4 a₁ b₁ c₁ d₁ - mk4 a₂ b₂ c₂ d₂ = mk4 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i
  fin_cases i <;> rfl

private lemma eq_mk4_iff (α : Fin 4 →₀ ℕ) (x y z w : ℕ) :
    mk4 x y z w = α ↔ x = α 0 ∧ y = α 1 ∧ z = α 2 ∧ w = α 3 :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h0, h1, h2, h3⟩ => by
    ext i
    fin_cases i <;> assumption⟩

private lemma mk4_le_iff (α : Fin 4 →₀ ℕ) (x y z w : ℕ) :
    mk4 x y z w ≤ α ↔ x ≤ α 0 ∧ y ≤ α 1 ∧ z ≤ α 2 ∧ w ≤ α 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by
    fin_cases i <;> assumption⟩

private lemma mk4_grevlex_lt (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : ℕ)
    (hdeg : x₁ + y₁ + z₁ + w₁ = x₂ + y₂ + z₂ + w₂) (i : Fin 4)
    (hafter : ∀ j : Fin 4, i < j → mk4 x₁ y₁ z₁ w₁ j = mk4 x₂ y₂ z₂ w₂ j)
    (hi : mk4 x₂ y₂ z₂ w₂ i < mk4 x₁ y₁ z₁ w₁ i) :
    mk4 x₁ y₁ z₁ w₁ ≺[grevlex 4] mk4 x₂ y₂ z₂ w₂ :=
  grevlex_lt_iff.mpr (Or.inr ⟨by simp only [mk4_degree, hdeg], i, hafter, hi⟩)

private lemma X_eq_mk4_aux {i : Fin 4} {x y z w : ℕ}
    (h : ∀ t : Fin 4, (if i = t then 1 else 0) = mk4 x y z w t) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (mk4 x y z w) 1 := by
  change MvPolynomial.monomial (Finsupp.single i 1) (1 : K) = _
  refine congrArg (fun d => MvPolynomial.monomial d (1 : K)) (Finsupp.ext fun t => ?_)
  simpa only [Finsupp.single_apply, eq_comm (a := t)] using h t

private lemma X0_mk4 :
    (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (mk4 1 0 0 0) 1 :=
  X_eq_mk4_aux fun t => by fin_cases t <;> decide
private lemma X1_mk4 :
    (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (mk4 0 1 0 0) 1 :=
  X_eq_mk4_aux fun t => by fin_cases t <;> decide
private lemma X2_mk4 :
    (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (mk4 0 0 1 0) 1 :=
  X_eq_mk4_aux fun t => by fin_cases t <;> decide
private lemma X3_mk4 :
    (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) = MvPolynomial.monomial (mk4 0 0 0 1) 1 :=
  X_eq_mk4_aux fun t => by fin_cases t <;> decide

private lemma monomial_mk4_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    MvPolynomial.monomial (mk4 a₁ b₁ c₁ d₁) (1 : K) * MvPolynomial.monomial (mk4 a₂ b₂ c₂ d₂) 1 =
      MvPolynomial.monomial (mk4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂)) 1 := by
  rw [MvPolynomial.monomial_mul_monomial, one_mul, mk4_add]

private noncomputable abbrev tcG1 (K : Type u) [Field K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
private noncomputable abbrev tcG2 (K : Type u) [Field K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2
private noncomputable abbrev tcG3 (K : Type u) [Field K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

private lemma twistedCubic_gens_spec (K : Type u) [Field K] :
    (tcG1 K ≠ 0 ∧ (grevlex 4).degree (tcG1 K) = mk4 0 2 0 0 ∧
      (grevlex 4).leadingCoeff (tcG1 K) = -1) ∧
    (tcG2 K ≠ 0 ∧ (grevlex 4).degree (tcG2 K) = mk4 0 0 2 0 ∧
      (grevlex 4).leadingCoeff (tcG2 K) = -1) ∧
    (tcG3 K ≠ 0 ∧ (grevlex 4).degree (tcG3 K) = mk4 0 1 1 0 ∧
      (grevlex 4).leadingCoeff (tcG3 K) = -1) := by
  simp only [tcG1, tcG2, tcG3, sq, X0_mk4, X1_mk4, X2_mk4, X3_mk4, monomial_mk4_mul]
  exact ⟨degree_monomial_sub_monomial (grevlex 4) (K := K) (mk4_grevlex_lt 1 0 1 0 0 2 0 0 rfl 2
      (fun j hj => by fin_cases j <;> simp_all [mk4_3]) (by decide)),
    degree_monomial_sub_monomial (grevlex 4) (K := K) (mk4_grevlex_lt 0 1 0 1 0 0 2 0 rfl 3
      (fun j hj => by fin_cases j <;> simp_all) (by decide)),
    degree_monomial_sub_monomial (grevlex 4) (K := K) (mk4_grevlex_lt 1 0 0 1 0 1 1 0 rfl 3
      (fun j hj => by fin_cases j <;> simp_all) (by decide))⟩

private lemma twistedCubic_sPoly_12 (K : Type u) [Field K]
    [DecidableEq (MvPolynomial (Fin 4) K)] :
    HasZeroRem (grevlex 4) ({tcG1 K, tcG2 K, tcG3 K} : Finset (MvPolynomial (Fin 4) K))
      ((grevlex 4).sPolynomial (tcG1 K) (tcG2 K)) := by
  let ord := grevlex 4
  obtain ⟨hsp1, hsp2, _⟩ := twistedCubic_gens_spec K
  have hs12_eq : ord.sPolynomial (tcG1 K) (tcG2 K) =
      -(MvPolynomial.X 1 * MvPolynomial.X 3) * tcG1 K +
        (MvPolynomial.X 0 * MvPolynomial.X 2) * tcG2 K := by
    rw [sPolynomial_of_lc_neg_one ord hsp1.right.left hsp1.right.right
      hsp2.right.left hsp2.right.right (mk4_sub _ _ _ _ _ _ _ _) (mk4_sub _ _ _ _ _ _ _ _),
      show MvPolynomial.monomial (mk4 0 0 2 0) (1 : K) = MvPolynomial.X 2 ^ 2 by
        simp only [sq, X2_mk4, monomial_mk4_mul],
      show MvPolynomial.monomial (mk4 0 2 0 0) (1 : K) = MvPolynomial.X 1 ^ 2 by
        simp only [sq, X1_mk4, monomial_mk4_mul]]
    ring
  have hlt_c : mk4 0 3 0 1 ≺[ord] mk4 1 0 3 0 :=
    mk4_grevlex_lt 0 3 0 1 1 0 3 0 rfl 3 (fun j hj => by fin_cases j <;> simp_all) (by decide)
  have hdeg_s12 : ord.degree (ord.sPolynomial (tcG1 K) (tcG2 K)) = mk4 1 0 3 0 := by
    have hmv : ord.sPolynomial (tcG1 K) (tcG2 K) =
        MvPolynomial.monomial (mk4 0 3 0 1) 1 - MvPolynomial.monomial (mk4 1 0 3 0) 1 := by
      rw [hs12_eq, show -(MvPolynomial.X 1 * MvPolynomial.X 3) * tcG1 K +
          (MvPolynomial.X 0 * MvPolynomial.X 2) * tcG2 K =
          MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 * MvPolynomial.X 3) -
            (MvPolynomial.X 0 * MvPolynomial.X 2) * MvPolynomial.X 2 ^ 2 by ring]
      simp only [sq, X0_mk4, X1_mk4, X2_mk4, X3_mk4, monomial_mk4_mul]
    exact hmv ▸ (degree_monomial_sub_monomial ord (K := K) hlt_c).right.left
  have h12_ne : tcG1 K ≠ tcG2 K := fun heq => by
    have h1 := congrArg (fun p => ord.degree p 1) heq
    rw [hsp1.right.left, hsp2.right.left] at h1
    exact absurd h1 (by decide)
  refine hasZeroRem_pair ord (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h12_ne hs12_eq
    (fun hne => by
      classical
      rw [ord.degree_mul (left_ne_zero_of_mul hne) hsp1.left, ord.degree_neg,
        X1_mk4, X3_mk4, monomial_mk4_mul, ord.degree_monomial,
        ite_eq_right one_ne_zero, hsp1.right.left, mk4_add, hdeg_s12]
      exact le_of_lt hlt_c)
    (fun hne => by
      classical
      rw [ord.degree_mul (left_ne_zero_of_mul hne) hsp2.left,
        X0_mk4, X2_mk4, monomial_mk4_mul, ord.degree_monomial,
        ite_eq_right one_ne_zero, hsp2.right.left, mk4_add, hdeg_s12])

private lemma twistedCubic_isGroebnerBasis (K : Type u) [Field K]
    [DecidableEq (MvPolynomial (Fin 4) K)] :
    IsGroebnerBasis (grevlex 4)
      (Ideal.span ({tcG1 K, tcG2 K, tcG3 K} : Set (MvPolynomial (Fin 4) K)))
      ({tcG1 K, tcG2 K, tcG3 K} : Finset (MvPolynomial (Fin 4) K)) := by
  let ord := grevlex 4
  let G : Finset (MvPolynomial (Fin 4) K) := {tcG1 K, tcG2 K, tcG3 K}
  obtain ⟨hsp1, hsp2, hsp3⟩ := twistedCubic_gens_spec K
  have hs12 : HasZeroRem ord G (ord.sPolynomial (tcG1 K) (tcG2 K)) := twistedCubic_sPoly_12 K
  have hs13 : HasZeroRem ord G (ord.sPolynomial (tcG1 K) (tcG3 K)) :=
    hasZeroRem_sPoly_of_lc_neg_one_single ord (c := MvPolynomial.X 0)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      hsp1.right.left hsp1.right.right hsp3.right.left hsp3.right.right
      (mk4_sub _ _ _ _ _ _ _ _) (mk4_sub _ _ _ _ _ _ _ _) (by
        rw [← X2_mk4, ← X1_mk4]
        ring)
  have hs23 : HasZeroRem ord G (ord.sPolynomial (tcG2 K) (tcG3 K)) :=
    hasZeroRem_sPoly_of_lc_neg_one_single ord (c := MvPolynomial.X 3) (Finset.mem_insert_self _ _)
      hsp2.right.left hsp2.right.right hsp3.right.left hsp3.right.right
      (mk4_sub _ _ _ _ _ _ _ _) (mk4_sub _ _ _ _ _ _ _ _) (by
        rw [← X1_mk4, ← X2_mk4]
        ring)
  have hGspan : Ideal.span (G : Set (MvPolynomial (Fin 4) K)) =
      Ideal.span ({tcG1 K, tcG2 K, tcG3 K} : Set (MvPolynomial (Fin 4) K)) := by
    simp only [G, Finset.coe_insert, Finset.coe_singleton]
  rw [← hGspan]
  refine (buchberger_sPoly_criterion_iff ord fun g hg => ?_).mpr fun p₁ hp₁ p₂ hp₂ => ?_
  · rcases (by simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hg :
      g = tcG1 K ∨ g = tcG2 K ∨ g = tcG3 K) with rfl | rfl | rfl
    · exact hsp1.left
    · exact hsp2.left
    · exact hsp3.left
  · have hzero : ∀ p, HasZeroRem ord G (ord.sPolynomial p p) := fun p =>
      ⟨fun _ => 0, by simp only [ord.sPolynomial_self, zero_mul, Finset.sum_const_zero],
        fun _ _ h => absurd (zero_mul _) h⟩
    rcases (by simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hp₁ :
        p₁ = tcG1 K ∨ p₁ = tcG2 K ∨ p₁ = tcG3 K) with rfl | rfl | rfl <;>
      rcases (by simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hp₂ :
        p₂ = tcG1 K ∨ p₂ = tcG2 K ∨ p₂ = tcG3 K) with rfl | rfl | rfl
    · exact hzero _
    · exact hs12
    · exact hs13
    · exact hasZeroRem_sPoly_symm ord hs12
    · exact hzero _
    · exact hs23
    · exact hasZeroRem_sPoly_symm ord hs13
    · exact hasZeroRem_sPoly_symm ord hs23
    · exact hzero _

private lemma twistedCubic_stdMonoms_ncard (d : ℕ) :
    Set.ncard {α : Fin 4 →₀ ℕ | α.degree = d ∧ α 1 + α 2 ≤ 1} = 3 * d + 1 := by
  let f : Fin (d + 1) ⊕ Fin d ⊕ Fin d → Fin 4 →₀ ℕ
    | Sum.inl k => mk4 k.val 0 0 (d - k.val)
    | Sum.inr (Sum.inl k) => mk4 k.val 1 0 (d - 1 - k.val)
    | Sum.inr (Sum.inr k) => mk4 k.val 0 1 (d - 1 - k.val)
  have hfinj : Function.Injective f := by
    rintro (k₁ | (k₁ | k₁)) (k₂ | (k₂ | k₂)) h <;>
      simp only [f, eq_mk4_iff, mk4_0, mk4_1, mk4_2, mk4_3] at h <;>
      try omega
    · exact congrArg Sum.inl (Fin.ext h.left)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h.left)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h.left)
  have hS_eq : {α : Fin 4 →₀ ℕ | α.degree = d ∧ α 1 + α 2 ≤ 1} = Set.range f := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hdeg, h12⟩
      have hsum4 : α 0 + α 1 + α 2 + α 3 = d :=
        (Fin.sum_univ_four α).symm.trans ((Finsupp.degree_eq_sum α).symm.trans hdeg)
      by_cases h1 : α 1 = 0
      · by_cases h2 : α 2 = 0
        · exact ⟨Sum.inl ⟨α 0, by omega⟩, (eq_mk4_iff α (α 0) 0 0 (d - α 0)).mpr
            ⟨rfl, h1.symm, h2.symm, by omega⟩⟩
        · exact ⟨Sum.inr (Sum.inr ⟨α 0, by omega⟩), (eq_mk4_iff α (α 0) 0 1 (d - 1 - α 0)).mpr
            ⟨rfl, h1.symm, by omega, by omega⟩⟩
      · exact ⟨Sum.inr (Sum.inl ⟨α 0, by omega⟩), (eq_mk4_iff α (α 0) 1 0 (d - 1 - α 0)).mpr
          ⟨rfl, by omega, by omega, by omega⟩⟩
    · rintro ⟨k | (k | k), rfl⟩ <;>
        (have hk := k.isLt
         refine ⟨?_, ?_⟩
         · simp only [f, mk4_degree]
           omega
         · simp only [f, mk4_1, mk4_2]
           omega)
  rw [hS_eq, ← Set.image_univ, Set.ncard_image_of_injective Set.univ hfinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

end TwistedCubicHelpers

section TwistedCubicHilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Exact Hilbert function and polynomial of the projective twisted cubic ideal
`⟨X Z - Y², Y W - Z², X W - Y Z⟩` in `MvPolynomial (Fin 4) K`: for every field `K` and every
degree `d : ℕ`, `Module.finrank K (homogQuotPiece I d) = 3 * d + 1`. -/
theorem finrank_homogQuotPiece_twistedCubic (K : Type u) [Field K] (d : ℕ) :
    let X : MvPolynomial (Fin 4) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 4) K := MvPolynomial.X 1
    let Z : MvPolynomial (Fin 4) K := MvPolynomial.X 2
    let W : MvPolynomial (Fin 4) K := MvPolynomial.X 3
    let I : Ideal (MvPolynomial (Fin 4) K) :=
      Ideal.span ({X * Z - Y ^ 2, Y * W - Z ^ 2, X * W - Y * Z} : Set (MvPolynomial (Fin 4) K))
    Module.finrank K (homogQuotPiece I d) = 3 * d + 1 := by
  intro X Y Z W I
  let : DecidableEq (MvPolynomial (Fin 4) K) := Classical.decEq _
  obtain ⟨hsp1, hsp2, hsp3⟩ := twistedCubic_gens_spec K
  have hhomI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 4) K) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro g (rfl | rfl | rfl) <;>
      refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
    · exact ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 2)).sub
        ((MvPolynomial.isHomogeneous_X K 1).pow 2)
    · exact ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 3)).sub
        ((MvPolynomial.isHomogeneous_X K 2).pow 2)
    · exact ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 3)).sub
        ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 2))
  rw [(hilbert_homogeneous_ideal_polynomial I hhomI).left (grevlex 4) d]
  have hstd_iff : ∀ α : Fin 4 →₀ ℕ, α ∉ leadMonoideal (grevlex 4) I ↔ α 1 + α 2 ≤ 1 := fun α => by
    change α ∈ stdMonoms (grevlex 4) I ↔ _
    rw [stdMonoms_eq_of_isGroebnerBasis (grevlex 4) (twistedCubic_isGroebnerBasis K)]
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, hsp1.right.left, hsp2.right.left, hsp3.right.left, mk4_le_iff]
    omega
  simpa only [hilbertMonoFunc, hstd_iff] using twistedCubic_stdMonoms_ncard d

end TwistedCubicHilbert

end Cslib.RingTheory.BuchbergerGroebner
