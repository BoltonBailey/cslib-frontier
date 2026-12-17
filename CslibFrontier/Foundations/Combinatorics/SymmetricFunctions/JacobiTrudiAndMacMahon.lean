/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.LindstromGesselViennot
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Jacobi–Trudi Identities, Cauchy Bialternant, Weyl Dimension, and MacMahon Box Formula

Develops characteristic-free, strictly zero-`Real` and zero-`Complex` lattice-path applications
of `CslibFrontier.Foundations.Combinatorics.LindstromGesselViennot` directly on the unified
`YoungTableaux.Basic` (`YoungDiagram`, `FinSSYT`, `boundedSSYTFinset`, `schurPoly`) stack:

1. **Symmetric-function convolution (`sum_alt_esymm_mul_hsymm`):**
   `∑_{r = 0}^m (-1)^r e_r h_{m - r} = 0` on Mathlib's `MvPolynomial.esymm` and
   `MvPolynomial.hsymm`.
2. **First & Second Jacobi–Trudi, Cauchy bialternant, and Weyl `GL_n` dimension:**
   `schurPoly_eq_det_hsymm`, `schurPoly_eq_det_esymm`, `schurPoly_singleRow_and_singleCol`,
   `det_alternant_eq_schurPoly_mul_det_vandermonde`, and `card_boundedSSYTFinset_mul_prod_diff`
   directly on `YoungDiagram` and the single canonical `YoungTableaux.schurPoly`.
3. **Enumerative & total-nonnegativity corollaries:**
   `det_choose_nonneg`, `det_catalan_hankel`, `det_catalan_shifted_hankel` on Mathlib `catalan`,
   `planePartitions`, and `card_planePartitions_macmahon`.

## References

* C. G. J. Jacobi (1841), N. Trudi (1864), A.-L. Cauchy (1815), H. Weyl, and P. A. MacMahon,
  *Combinatory Analysis* (1915–1916); see [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2,
  Ch. 7][Stanley1999].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators
open YoungTableaux

universe u

/-! ### 1. Symmetric polynomials `h_d` and `e_d` over every `CommRing` -/

/-- Internal exponent-sum presentation of `MvPolynomial.hsymm (Fin n) R d`. -/
private noncomputable def completeHomogSym (R : Type u) [CommRing R] (n d : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ exp ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      (fun f => ∑ i : Fin n, f i = d),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm exp) 1

section SymPolyBasics

private theorem multiset_map_X_prod_eq_monomial (R : Type u) [CommRing R] {n : ℕ}
    (m : Multiset (Fin n)) :
    (m.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).prod =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => m.count i) (1 : R) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero]
    have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => (0 : ℕ)) = 0 := by ext; simp
    rw [h0, MvPolynomial.monomial_zero', map_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    have hX : (MvPolynomial.X a : MvPolynomial (Fin n) R) =
        MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : R)) ?_
    ext i
    change Finsupp.single a 1 i + s.count i = (a ::ₘ s).count i
    rw [Multiset.count_cons]
    by_cases hia : i = a
    · subst hia; simp [Nat.add_comm]
    · simp [hia]

private theorem completeHomogSym_eq_hsymm (R : Type u) [CommRing R] (n d : ℕ) :
    completeHomogSym R n d = MvPolynomial.hsymm (Fin n) R d := by
  rw [completeHomogSym, MvPolynomial.hsymm]
  symm
  refine Finset.sum_bij (fun (s : Sym (Fin n) d) _ => fun i : Fin n => s.val.count i)
    ?_ ?_ ?_ ?_
  · intro s _
    have hsum : ∑ i : Fin n, s.val.count i = d := by
      have hcard := Multiset.toFinset_sum_count_eq s.val
      have hsub : ∑ i ∈ s.val.toFinset, s.val.count i = ∑ i : Fin n, s.val.count i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)
      rw [← hsub, hcard, s.prop]
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
    have hle : s.val.count i ≤ ∑ j : Fin n, s.val.count j :=
      Finset.single_le_sum (f := fun j : Fin n => s.val.count j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · intro s₁ _ s₂ _ heq
    exact Subtype.ext (Multiset.ext.mpr fun i => congrFun heq i)
  · intro f hf
    have hsum : ∑ i : Fin n, f i = d := (Finset.mem_filter.mp hf).right
    let m : Multiset (Fin n) := Finset.univ.sum fun i : Fin n => Multiset.replicate (f i) i
    have hm_count : ∀ i : Fin n, m.count i = f i := fun i => by
      dsimp only [m]
      rw [Multiset.count_sum']
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Multiset.count_replicate, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hm_card : m.card = d := by
      dsimp only [m]
      rw [Multiset.card_sum]
      simpa only [Multiset.card_replicate] using hsum
    exact ⟨⟨m, hm_card⟩, Finset.mem_univ _, funext hm_count⟩
  · intro s _
    exact multiset_map_X_prod_eq_monomial R s.val

private theorem coeff_completeHomogSym (R : Type u) [CommRing R] (n d : ℕ) (μ : Fin n →₀ ℕ) :
    (completeHomogSym R n d).coeff μ = if ∑ i : Fin n, μ i = d then 1 else 0 := by
  rw [completeHomogSym, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hsum : ∑ i : Fin n, μ i = d
  · simp only [hsum, ↓reduceIte]
    have hmem : (μ : Fin n → ℕ) ∈
        (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
          (fun f => ∑ i : Fin n, f i = d) := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
      have hle : μ i ≤ ∑ j : Fin n, μ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    rw [Finset.sum_eq_single (fun i => μ i)]
    · simp
    · intro f _ hne
      have : Finsupp.equivFunOnFinite.symm f ≠ μ := fun h => hne (by
        funext i; exact congrArg (fun g : Fin n →₀ ℕ => g i) h)
      simp [Ne.symm this]
    · intro h; exact absurd hmem h
  · simp only [hsum, ↓reduceIte]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hfsum : ∑ i : Fin n, f i = d := (Finset.mem_filter.mp hf).right
    have hne : Finsupp.equivFunOnFinite.symm f ≠ μ := fun h => hsum (by
      rw [← h]; exact hfsum)
    simp [Ne.symm hne]

private theorem coeff_sum_powersetCard_mul_completeHomogSym (R : Type u) [CommRing R] {n : ℕ}
    (U : Finset (Fin n)) (r k : ℕ) (μ : Fin n →₀ ℕ) :
    ((∑ S ∈ U.powersetCard r, ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) *
        completeHomogSym R n k).coeff μ =
      if ∑ i : Fin n, μ i = r + k then
        (((U.filter fun i : Fin n => 0 < μ i).powersetCard r).card : R)
      else 0 := by
  let ind (S : Finset (Fin n)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0
  have hind_apply : ∀ (S : Finset (Fin n)) (i : Fin n), ind S i = if i ∈ S then 1 else 0 :=
    fun _ _ => rfl
  have heq : (∑ S ∈ U.powersetCard r, ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      ∑ S ∈ U.powersetCard r, MvPolynomial.monomial (ind S) (1 : R) :=
    Finset.sum_congr rfl fun S _ => MvPolynomial.prod_X_eq_monomial_indicator S
  rw [heq, Finset.sum_mul, MvPolynomial.coeff_sum]
  let S_pos : Finset (Fin n) := U.filter fun i => 0 < μ i
  have hterm : ∀ S ∈ U.powersetCard r,
      (MvPolynomial.monomial (ind S) (1 : R) * completeHomogSym R n k).coeff μ =
        if ∑ i : Fin n, μ i = r + k ∧ S ⊆ S_pos then 1 else 0 := by
    intro S hS
    have hSubU : S ⊆ U := (Finset.mem_powersetCard.mp hS).left
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).right
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : ind S ≤ μ
    · simp only [hle, ↓reduceIte, one_mul, coeff_completeHomogSym]
      have hsub : S ⊆ S_pos := fun i hi => by
        have h1 : ind S i ≤ μ i := hle i
        simp only [hind_apply, hi, ↓reduceIte] at h1
        exact Finset.mem_filter.mpr ⟨hSubU hi, by omega⟩
      have hsum_sub : (∑ i : Fin n, (μ - ind S) i) + r = ∑ i : Fin n, μ i := by
        have hpt : ∀ i : Fin n, (μ - ind S) i + ind S i = μ i := fun i => by
          change μ i - ind S i + ind S i = μ i
          exact Nat.sub_add_cancel (hle i)
        calc (∑ i : Fin n, (μ - ind S) i) + r
            = (∑ i : Fin n, (μ - ind S) i) + ∑ i : Fin n, ind S i := by
                congr 1; simp [ind, hScard]
          _ = ∑ i : Fin n, ((μ - ind S) i + ind S i) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin n, μ i := Finset.sum_congr rfl fun i _ => hpt i
      by_cases hsum : ∑ i : Fin n, μ i = r + k
      · have hk : (∑ i : Fin n, (μ - ind S) i) = k := by omega
        simp only [hk, hsum, hsub, and_self, ↓reduceIte]
      · have hne : (∑ i : Fin n, (μ - ind S) i) ≠ k := by omega
        simp only [hne, hsum, false_and, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hnsub : ¬ (S ⊆ S_pos) := by
        intro hsub; apply hle; intro i; rw [hind_apply]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          have hpos := (Finset.mem_filter.mp (hsub hi)).right
          omega
        · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
      simp only [hnsub, and_false, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : ∑ i : Fin n, μ i = r + k
  · simp only [hsum, true_and, ↓reduceIte, Finset.sum_boole]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.right, h.left.right⟩,
      fun h => ⟨⟨h.left.trans (Finset.filter_subset _ _), h.right⟩, h.left⟩⟩
  · simp [hsum]

private theorem sum_range_neg_one_pow_mul_choose (R : Type u) [CommRing R] {s N : ℕ} (hs : s < N) :
    ∑ r ∈ Finset.range N, (-1 : R) ^ r * (s.choose r : R) = if s = 0 then 1 else 0 := by
  have htrunc : ∑ r ∈ Finset.range N, (-1 : R) ^ r * (s.choose r : R) =
      ∑ r ∈ Finset.range (s + 1), (-1 : R) ^ r * (s.choose r : R) := by
    refine (Finset.sum_subset (Finset.range_mono hs) ?_).symm
    intro r _ hnot
    have hgt : s < r := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [htrunc]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · simp only [hs0, ↓reduceIte]
    have hbin := add_pow (-1 : R) 1 s
    simp only [one_pow, mul_one, neg_add_cancel, zero_pow hs0] at hbin
    simpa only [mul_comm] using hbin.symm

/-- Fundamental alternating convolution `∑_{r = 0}^m (-1)^r e_r h_{m - r} = 0` for `1 ≤ m`. -/
theorem sum_alt_esymm_mul_hsymm (R : Type u) [CommRing R] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        MvPolynomial.hsymm (Fin n) R (m - r) = 0 := by
  simp_rw [← completeHomogSym_eq_hsymm]
  ext μ
  rw [MvPolynomial.coeff_sum]
  change (∑ r ∈ Finset.range (m + 1),
      ((-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        completeHomogSym R n (m - r)).coeff μ) = 0
  have hterm : ∀ r ∈ Finset.range (m + 1),
      ((-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        completeHomogSym R n (m - r)).coeff μ =
      if ∑ i : Fin n, μ i = m then
        (-1 : R) ^ r *
          (((Finset.univ.filter fun i : Fin n => 0 < μ i).card.choose r : ℕ) : R)
      else 0 := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmul : (-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        completeHomogSym R n (m - r) =
        MvPolynomial.C ((-1 : R) ^ r) *
          ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
            completeHomogSym R n (m - r)) := by
      rw [map_pow, map_neg, map_one, mul_assoc, MvPolynomial.esymm]
    rw [hmul, MvPolynomial.coeff_C_mul, coeff_sum_powersetCard_mul_completeHomogSym,
      Nat.add_sub_cancel' hrm, Finset.card_powersetCard]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : ∑ i : Fin n, μ i = m
  · simp only [hsum, ↓reduceIte]
    set s := (Finset.univ.filter fun i : Fin n => 0 < μ i).card
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hsz : s = 0 := by omega
      have hall0 : ∀ i : Fin n, μ i = 0 := fun i => by
        by_contra hne
        have : i ∈ Finset.univ.filter fun j : Fin n => 0 < μ j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        have hpos : 0 < s := Finset.card_pos.mpr ⟨i, this⟩
        omega
      have : ∑ i : Fin n, μ i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      omega
    have hs_le : s ≤ m := by
      calc s = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), 1 := by simp [s]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < μ i), μ i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right
        _ ≤ ∑ i : Fin n, μ i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = m := hsum
    rw [sum_range_neg_one_pow_mul_choose R (Nat.lt_succ_of_le hs_le), ite_eq_right (by omega)]
  · simp [hsum]

end SymPolyBasics

private theorem mem_iff_val_lt_card_of_downward {N : ℕ} {S : Finset (Fin N)}
    (hdown : ∀ a b : Fin N, a ≤ b → b ∈ S → a ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun r : Fin N => r.val < i.val + 1) ⊆ S := fun r hr =>
      hdown r i (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).right) hi
    have hle := (Fin.card_filter_val_lt_of_le i.isLt) ▸ Finset.card_le_card hsub
    omega
  · intro hilt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun r : Fin N => r.val < i.val := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hnot (hdown i r (Nat.le_of_not_lt hge) hr)
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_filter_val_lt_of_le i.isLt.le)
    omega

private theorem nonIntersecting_disjoint_of_lt {N k : ℕ} {a b : Fin k → Fin N}
    {P : Fin k → List (Fin N)} (hP : P ∈ nonIntersectingPathTuples N a b)
    {i j : Fin k} (hij : i < j) {p q : List (Fin N)} (hp : P j = p) (hq : P i = q) :
    ∀ v : Fin N, v ∈ p → v ∉ q := fun v hv hq' =>
  (Finset.mem_filter.mp hP).right j i hij.ne' v (hp.symm ▸ hv) (hq.symm ▸ hq')

private theorem nonIntersecting_of_lt {V : Type*} {ℓ : ℕ} {P : Fin ℓ → List V}
    (hlt : ∀ i₁ i₂ : Fin ℓ, i₁ < i₂ → ∀ v : V, v ∈ P i₁ → v ∉ P i₂) :
    ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → ∀ v : V, v ∈ P i₁ → v ∉ P i₂ := by
  intro i₁ i₂ hne v hv1 hv2
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i₁ i₂ h v hv1 hv2
  · exact hlt i₂ i₁ h v hv2 hv1


private theorem rel_of_adj_fin {N : ℕ} {R : Fin N → Fin N → Prop}
    (htrans : ∀ {a b c}, a < b → b < c → R a b → R b c → R a c)
    (hadj : ∀ (i : Fin N) (hi : i.val + 1 < N), R i ⟨i.val + 1, hi⟩)
    {a b : Fin N} (hab : a < b) : R a b := by
  have hgen : ∀ (d : ℕ) (x y : Fin N), y.val = x.val + d + 1 → R x y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have hx1 : x.val + 1 < N := by have := y.isLt; omega
      have hy : y = ⟨x.val + 1, hx1⟩ := Fin.ext hxy
      subst hy
      exact hadj x hx1
    | succ d ih =>
      intro x y hxy
      have hm : x.val + d + 1 < N := by have := y.isLt; omega
      let mid : Fin N := ⟨x.val + d + 1, hm⟩
      have hm1 : mid.val + 1 < N := by have := y.isLt; dsimp [mid]; omega
      have hy : y = ⟨mid.val + 1, hm1⟩ := Fin.ext (by dsimp [mid]; omega)
      have h1 : R x mid := ih x mid rfl
      have h2 : R mid y := hy ▸ hadj mid hm1
      exact htrans (by change x.val < x.val + d + 1; omega)
        (by change x.val + d + 1 < y.val; omega) h1 h2
  exact hgen (b.val - a.val - 1) a b (by have : a.val < b.val := hab; omega)


/-! ### 2. First & Second Jacobi–Trudi, Cauchy bialternant, & Weyl `GL_n` dimension formula -/

section GridAndJacobiTrudi

private def gridIdx (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) : Fin (W * (H + 1)) :=
  ⟨x.val + W * y.val, by
    have hx := x.isLt
    have hy := y.isLt
    have hmul : W * y.val + W ≤ W * (H + 1) := by
      calc W * y.val + W = W * (y.val + 1) := by ring
        _ ≤ W * (H + 1) := Nat.mul_le_mul_left W hy
    omega⟩

private theorem gridIdx_div (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) :
    (gridIdx W H x y).val / W = y.val := by
  have hW : 0 < W := Nat.pos_of_ne_zero (fun h0 => by have := x.isLt; omega)
  simp only [gridIdx, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt x.isLt, zero_add]

private theorem gridIdx_mod (W H : ℕ) (x : Fin W) (y : Fin (H + 1)) :
    (gridIdx W H x y).val % W = x.val := by
  simp only [gridIdx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private theorem gridIdx_of_div_mod {W H : ℕ} (hW : 0 < W) (v : Fin (W * (H + 1))) :
    gridIdx W H ⟨v.val % W, Nat.mod_lt _ hW⟩
      ⟨v.val / W, Nat.div_lt_of_lt_mul v.isLt⟩ = v := by
  apply Fin.ext
  change v.val % W + W * (v.val / W) = v.val
  rw [add_comm]
  exact Nat.div_add_mod v.val W

private theorem fin_lt_of_div_mod {W N : ℕ} (hW : 0 < W) {u v : Fin N}
    (h : u.val / W < v.val / W ∨ (u.val / W = v.val / W ∧ u.val % W < v.val % W)) : u < v := by
  have hu := Nat.div_add_mod u.val W
  have hv := Nat.div_add_mod v.val W
  have hum : u.val % W < W := Nat.mod_lt _ hW
  change u.val < v.val
  rcases h with hlt | ⟨heq, hlt⟩
  · have hmul : W * (u.val / W + 1) ≤ W * (v.val / W) := Nat.mul_le_mul_left W hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · rw [heq] at hu
    omega


private def jtSrc (W n k : ℕ) (hk : k ≤ W) : Fin k → Fin (W * (n + 1)) := fun i =>
  gridIdx W n ⟨k - 1 - i.val, by have := i.isLt; omega⟩ ⟨0, Nat.succ_pos n⟩

private def jtSnk (W n k : ℕ) (part : Fin k → ℕ) (hbound : ∀ j, part j + (k - 1 - j.val) < W) :
    Fin k → Fin (W * (n + 1)) := fun j =>
  gridIdx W n ⟨part j + (k - 1 - j.val), hbound j⟩ ⟨n, Nat.lt_succ_self n⟩

private theorem fin_eq_of_val_lt_iff {n : ℕ} {a b : Fin n}
    (h : ∀ y : ℕ, a.val < y ↔ b.val < y) : a = b :=
  Fin.ext (le_antisymm (not_lt.mp fun hlt => lt_irrefl _ ((h a.val).mpr hlt))
    (not_lt.mp fun hlt => lt_irrefl _ ((h b.val).mp hlt)))

private theorem det_jt_eq_sum_nonIntersecting_isChain {R : Type u} [CommRing R] {W n k : ℕ}
    (w : Fin (W * (n + 1)) → Fin (W * (n + 1)) → R)
    (step : Fin (W * (n + 1)) → Fin (W * (n + 1)) → Prop) [DecidableRel step]
    (hzero : ∀ u v, ¬ step u v → w u v = 0)
    (f : ℕ → R) (part : Fin k → ℕ) (hk : k ≤ W)
    (hbound : ∀ j : Fin k, part j + (k - 1 - j.val) < W)
    (hsum : ∀ x₀ x₁ : Fin W,
      dagPathWeightSum w (gridIdx W n x₀ ⟨0, Nat.succ_pos n⟩)
        (gridIdx W n x₁ ⟨n, Nat.lt_succ_self n⟩) =
        if x₀.val ≤ x₁.val then f (x₁.val - x₀.val) else 0)
    (hno_inv : ∀ (σ : Equiv.Perm (Fin k)) (i j : Fin k), i < j → σ j < σ i →
      ∀ P ∈ nonIntersectingPathTuples (W * (n + 1)) (jtSrc W n k hk) (jtSnk W n k part hbound ∘ σ),
        (∀ r : Fin k, (P r).IsChain step) → False) :
    Matrix.det (Matrix.of fun i j : Fin k =>
        if i.val ≤ part i + j.val then f (part i + j.val - i.val) else 0) =
      ∑ P ∈ (nonIntersectingPathTuples (W * (n + 1)) (jtSrc W n k hk)
          (jtSnk W n k part hbound)).filter (fun P => ∀ r : Fin k, (P r).IsChain step),
        ∏ r : Fin k, dagPathWeight w (P r) := by
  have hmat : Matrix.of (fun i j : Fin k =>
        dagPathWeightSum w (jtSrc W n k hk i) (jtSnk W n k part hbound j)) =
      (Matrix.of fun i j : Fin k =>
        if i.val ≤ part i + j.val then f (part i + j.val - i.val) else 0).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, jtSrc, jtSnk]
    rw [hsum]
    have hi := i.isLt
    have hj := j.isLt
    have hiff : k - 1 - i.val ≤ part j + (k - 1 - j.val) ↔ j.val ≤ part j + i.val := by omega
    by_cases hcond : j.val ≤ part j + i.val
    · have hcond' : k - 1 - i.val ≤ part j + (k - 1 - j.val) := hiff.mpr hcond
      simp only [hcond, hcond', ↓reduceIte]
      congr 1; omega
    · have hcond' : ¬ (k - 1 - i.val ≤ part j + (k - 1 - j.val)) := fun h => hcond (hiff.mp h)
      simp only [hcond, hcond', ↓reduceIte]
  rw [← Matrix.det_transpose, ← hmat]
  exact det_dagPathWeightSum_eq_sum_nonIntersecting_isChain w step hzero
    (jtSrc W n k hk) (jtSnk W n k part hbound) hno_inv

/-! #### 2A. First Jacobi–Trudi (`schurPoly_eq_det_completeHomogSym`) -/

private def jt1Step (W n : ℕ) (u v : Fin (W * (n + 1))) : Prop :=
  (u.val / W = v.val / W ∧ u.val / W < n ∧ v.val % W = u.val % W + 1) ∨
  (u.val % W = v.val % W ∧ v.val / W = u.val / W + 1)

private instance (W n : ℕ) : DecidableRel (jt1Step W n) := fun u v => by
  unfold jt1Step; infer_instance

private noncomputable def jt1Weight (R : Type u) [CommRing R] (W n : ℕ)
    (u v : Fin (W * (n + 1))) : MvPolynomial (Fin n) R :=
  if h : u.val / W = v.val / W ∧ u.val / W < n ∧ v.val % W = u.val % W + 1 then
    MvPolynomial.X ⟨u.val / W, h.right.left⟩
  else if u.val % W = v.val % W ∧ v.val / W = u.val / W + 1 then
    1
  else 0

private theorem jt1Weight_eq_zero_of_not_step (R : Type u) [CommRing R] (W n : ℕ)
    (u v : Fin (W * (n + 1))) (h : ¬ jt1Step W n u v) : jt1Weight R W n u v = 0 := by
  unfold jt1Weight
  split_ifs with h1 h2
  · exact absurd (Or.inl h1) h
  · exact absurd (Or.inr h2) h
  · rfl

private theorem jt1Step_lt {W n : ℕ} (hW : 0 < W) {u v : Fin (W * (n + 1))}
    (h : jt1Step W n u v) : u < v :=
  fin_lt_of_div_mod hW
    (h.elim (fun ⟨hy, _, hx⟩ => Or.inr ⟨hy, by omega⟩) (fun ⟨_, hy⟩ => Or.inl (by omega)))

-- Prefix sum `x₀ + ∑_{j < y} exp j` for an exponent vector `exp : Fin n → ℕ`.
private def jt1EntryX {n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ) (y : ℕ) : ℕ :=
  x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y), exp j

private theorem jt1EntryX_zero {n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ) :
    jt1EntryX x₀ exp 0 = x₀ := by
  simp [jt1EntryX]

private theorem jt1EntryX_succ {n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ) {y : ℕ} (hy : y < n) :
    jt1EntryX x₀ exp (y + 1) = jt1EntryX x₀ exp y + exp ⟨y, hy⟩ := by
  unfold jt1EntryX
  have hset : (Finset.univ.filter fun j : Fin n => j.val < y + 1) =
      insert ⟨y, hy⟩ (Finset.univ.filter fun j : Fin n => j.val < y) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨y, hy⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < y) := by simp
  rw [hset, Finset.sum_insert hnot]
  omega

private theorem jt1EntryX_end {n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ) :
    jt1EntryX x₀ exp n = x₀ + ∑ j : Fin n, exp j := by
  unfold jt1EntryX
  congr 2
  ext j
  simp

private theorem jt1EntryX_le {n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ) (y : ℕ) :
    jt1EntryX x₀ exp y ≤ x₀ + ∑ j : Fin n, exp j := by
  unfold jt1EntryX
  exact Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) x₀

-- Build a horizontal run at level `y` from `xStart` of length `len + 1`.
private def jt1HorizRun (W n : ℕ) (xStart len y : ℕ)
    (hx : xStart + len < W) (hy : y ≤ n) : List (Fin (W * (n + 1))) :=
  (List.finRange (len + 1)).map fun t =>
    gridIdx W n ⟨xStart + t.val, by have := t.isLt; omega⟩ ⟨y, by omega⟩

private theorem jt1HorizRun_head (W n xStart len y : ℕ)
    (hx : xStart + len < W) (hy : y ≤ n) :
    (jt1HorizRun W n xStart len y hx hy).head? =
      some (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩) := by
  simp [jt1HorizRun, List.finRange_succ]

private theorem jt1HorizRun_getLast (W n xStart len y : ℕ)
    (hx : xStart + len < W) (hy : y ≤ n) :
    (jt1HorizRun W n xStart len y hx hy).getLast? =
      some (gridIdx W n ⟨xStart + len, hx⟩ ⟨y, by omega⟩) := by
  rw [jt1HorizRun, List.getLast?_map]
  have hlast : (List.finRange (len + 1)).getLast? = some ⟨len, by omega⟩ := by
    rw [List.getLast?_eq_getElem?]
    simp
  rw [hlast]
  rfl

private theorem jt1HorizRun_succ (W n xStart k y : ℕ)
    (hx : xStart + (k + 1) < W) (hy : y ≤ n) :
    jt1HorizRun W n xStart (k + 1) y hx hy =
      gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩ ::
        jt1HorizRun W n (xStart + 1) k y (by omega) hy := by
  unfold jt1HorizRun
  rw [List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  apply Fin.ext
  simp only [Function.comp_apply, gridIdx, Fin.val_succ]
  omega

private theorem jt1HorizRun_congr {W n x₁ x₂ l₁ l₂ y₁ y₂ : ℕ}
    {hx₁ : x₁ + l₁ < W} {hy₁ : y₁ ≤ n} {hx₂ : x₂ + l₂ < W} {hy₂ : y₂ ≤ n}
    (hx : x₁ = x₂) (hl : l₁ = l₂) (hy : y₁ = y₂) :
    jt1HorizRun W n x₁ l₁ y₁ hx₁ hy₁ = jt1HorizRun W n x₂ l₂ y₂ hx₂ hy₂ := by
  subst hx hl hy; rfl

private theorem jt1HorizRun_isChain_and_weight (R : Type u) [CommRing R] (W n xStart len y : ℕ)
    (hx : xStart + len < W) (hy : y < n) :
    (jt1HorizRun W n xStart len y hx hy.le).IsChain (jt1Step W n) ∧
      dagPathWeight (jt1Weight R W n) (jt1HorizRun W n xStart len y hx hy.le) =
        (MvPolynomial.X ⟨y, hy⟩ : MvPolynomial (Fin n) R) ^ len := by
  induction len generalizing xStart with
  | zero =>
    have hrun : jt1HorizRun W n xStart 0 y hx hy.le =
        [gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩] := by
      simp [jt1HorizRun, List.finRange_succ]
    rw [hrun]
    exact ⟨List.IsChain.singleton _, by simp [dagPathWeight]⟩
  | succ k ih =>
    have hrun := jt1HorizRun_succ W n xStart k y hx hy.le
    have hih := ih (xStart + 1) (by omega)
    have hhead := jt1HorizRun_head W n (xStart + 1) k y (by omega) hy.le
    rw [hrun]
    cases htail : jt1HorizRun W n (xStart + 1) k y (by omega) hy.le with
    | nil => rw [htail] at hhead; simp at hhead
    | cons v rest =>
      rw [htail] at hhead hih
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hstep : jt1Step W n (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩)
          (gridIdx W n ⟨xStart + 1, by omega⟩ ⟨y, by omega⟩) := by
        left
        rw [gridIdx_div, gridIdx_div, gridIdx_mod, gridIdx_mod]
        exact ⟨rfl, hy, rfl⟩
      have hwt : jt1Weight R W n (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩)
          (gridIdx W n ⟨xStart + 1, by omega⟩ ⟨y, by omega⟩) = MvPolynomial.X ⟨y, hy⟩ := by
        unfold jt1Weight
        have hcond : (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩).val / W =
            (gridIdx W n ⟨xStart + 1, by omega⟩ ⟨y, by omega⟩).val / W ∧
            (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩).val / W < n ∧
            (gridIdx W n ⟨xStart + 1, by omega⟩ ⟨y, by omega⟩).val % W =
              (gridIdx W n ⟨xStart, by omega⟩ ⟨y, by omega⟩).val % W + 1 := by
          rw [gridIdx_div, gridIdx_div, gridIdx_mod, gridIdx_mod]
          exact ⟨rfl, hy, rfl⟩
        rw [dite_eq_left hcond]
        congr 1
        apply Fin.ext
        exact gridIdx_div W n ⟨xStart, by omega⟩ ⟨y, by omega⟩
      refine ⟨List.isChain_cons_cons.mpr ⟨hstep, hih.left⟩, ?_⟩
      rw [dagPathWeight, hwt, hih.right, pow_succ']

-- Build the full JT1 path from `(x₀, 0)` to `(x₀ + ∑ exp, n)` for `exp : Fin n → ℕ`.
private def jt1PathFrom {W n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ)
    (hbound : x₀ + ∑ j : Fin n, exp j < W) :
    ∀ y : ℕ, y ≤ n → List (Fin (W * (n + 1)))
  | 0, _ => [gridIdx W n ⟨x₀ + ∑ j : Fin n, exp j, hbound⟩ ⟨n, by omega⟩]
  | r + 1, hr =>
    let y := n - (r + 1)
    have hy : y < n := by omega
    have hx : jt1EntryX x₀ exp y + exp ⟨y, hy⟩ < W := by
      have h1 := jt1EntryX_succ x₀ exp hy
      have h2 := jt1EntryX_le x₀ exp (y + 1)
      omega
    jt1HorizRun W n (jt1EntryX x₀ exp y) (exp ⟨y, hy⟩) y hx hy.le ++
      jt1PathFrom x₀ exp hbound r (by omega)

private theorem jt1PathFrom_spec (R : Type u) [CommRing R] {W n : ℕ} (x₀ : ℕ) (exp : Fin n → ℕ)
    (hbound : x₀ + ∑ j : Fin n, exp j < W) :
    ∀ (r : ℕ) (hr : r ≤ n),
      let p := jt1PathFrom x₀ exp hbound r hr
      p.IsChain (jt1Step W n) ∧
      p.head? = some (gridIdx W n ⟨jt1EntryX x₀ exp (n - r), by
        have := jt1EntryX_le x₀ exp (n - r); omega⟩ ⟨n - r, by omega⟩) ∧
      p.getLast? = some (gridIdx W n ⟨x₀ + ∑ j : Fin n, exp j, hbound⟩ ⟨n, by omega⟩) ∧
      (∀ v : Fin (W * (n + 1)), v ∈ p ↔
        n - r ≤ v.val / W ∧
        (if v.val / W < n then
          jt1EntryX x₀ exp (v.val / W) ≤ v.val % W ∧
            v.val % W ≤ jt1EntryX x₀ exp (v.val / W + 1)
        else v.val % W = x₀ + ∑ j : Fin n, exp j)) ∧
      dagPathWeight (jt1Weight R W n) p =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => n - r ≤ j.val),
          (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ exp j := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hW : 0 < W := by omega
    simp only [jt1PathFrom, Nat.sub_zero]
    refine ⟨List.IsChain.singleton _, ?_, rfl, ?_, ?_⟩
    · simp only [List.head?_cons, Option.some.injEq]
      congr 1; apply Fin.ext; exact (jt1EntryX_end x₀ exp).symm
    · intro v
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        rw [gridIdx_div, gridIdx_mod]
        simp
      · rintro ⟨hge, hcond⟩
        have hle : v.val / W ≤ n := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul v.isLt)
        have hyn : v.val / W = n := by omega
        simp only [hyn, lt_irrefl, ↓reduceIte] at hcond
        have hv := gridIdx_of_div_mod hW v
        rw [← hv]
        congr 1 <;> apply Fin.ext
        · exact hcond
        · exact hyn
    · have hempty : Finset.univ.filter (fun j : Fin n => n ≤ j.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; exact not_le.mpr j.isLt
      rw [hempty, Finset.prod_empty, dagPathWeight]
  | succ r ih =>
    intro hr
    have hW : 0 < W := by omega
    have hy : n - (r + 1) < n := by omega
    have hih := ih (by omega)
    set y := n - (r + 1)
    have hy1 : y + 1 = n - r := by omega
    have hx : jt1EntryX x₀ exp y + exp ⟨y, hy⟩ < W := by
      have h1 := jt1EntryX_succ x₀ exp hy
      have h2 := jt1EntryX_le x₀ exp (y + 1)
      omega
    let run := jt1HorizRun W n (jt1EntryX x₀ exp y) (exp ⟨y, hy⟩) y hx hy.le
    let tail := jt1PathFrom x₀ exp hbound r (by omega)
    have hrun_cw := jt1HorizRun_isChain_and_weight R W n (jt1EntryX x₀ exp y) (exp ⟨y, hy⟩) y hx hy
    have hrun_head : run.head? = some (gridIdx W n ⟨jt1EntryX x₀ exp y, by omega⟩ ⟨y, by omega⟩) :=
      jt1HorizRun_head W n (jt1EntryX x₀ exp y) (exp ⟨y, hy⟩) y hx hy.le
    have hrun_last : run.getLast? =
        some (gridIdx W n ⟨jt1EntryX x₀ exp y + exp ⟨y, hy⟩, hx⟩ ⟨y, by omega⟩) :=
      jt1HorizRun_getLast W n (jt1EntryX x₀ exp y) (exp ⟨y, hy⟩) y hx hy.le
    have htail_head : tail.head? =
        some (gridIdx W n ⟨jt1EntryX x₀ exp (n - r), by
          have := jt1EntryX_le x₀ exp (n - r); omega⟩ ⟨n - r, by omega⟩) := hih.right.left
    have htail_ne : tail ≠ [] := by intro h; rw [h] at htail_head; simp at htail_head
    have hrun_ne : run ≠ [] := by intro h; rw [h] at hrun_head; simp at hrun_head
    have hbridge_step : jt1Step W n
        (gridIdx W n ⟨jt1EntryX x₀ exp y + exp ⟨y, hy⟩, hx⟩ ⟨y, by omega⟩)
        (gridIdx W n ⟨jt1EntryX x₀ exp (n - r), by have := jt1EntryX_le x₀ exp (n - r); omega⟩
          ⟨n - r, by omega⟩) := by
      right
      rw [gridIdx_mod, gridIdx_mod, gridIdx_div, gridIdx_div]
      exact ⟨(jt1EntryX_succ x₀ exp hy).symm.trans (by rw [hy1]), hy1.symm⟩
    have hbridge_wt : jt1Weight R W n
        (gridIdx W n ⟨jt1EntryX x₀ exp y + exp ⟨y, hy⟩, hx⟩ ⟨y, by omega⟩)
        (gridIdx W n ⟨jt1EntryX x₀ exp (n - r), by have := jt1EntryX_le x₀ exp (n - r); omega⟩
          ⟨n - r, by omega⟩) = 1 := by
      simp only [jt1Weight, gridIdx_div, gridIdx_mod]
      have hne_y : ¬ (y = n - r ∧ y < n ∧ jt1EntryX x₀ exp (n - r) =
          jt1EntryX x₀ exp y + exp ⟨y, hy⟩ + 1) := by omega
      have hnorth : jt1EntryX x₀ exp y + exp ⟨y, hy⟩ = jt1EntryX x₀ exp (n - r) ∧
          n - r = y + 1 := ⟨(jt1EntryX_succ x₀ exp hy).symm.trans (by rw [hy1]), hy1.symm⟩
      simp [hnorth]
    have hchain_app : ∀ (l₁ l₂ : List (Fin (W * (n + 1)))) (a b : Fin (W * (n + 1))),
        l₁.IsChain (jt1Step W n) → l₂.IsChain (jt1Step W n) →
        l₁.getLast? = some a → l₂.head? = some b → jt1Step W n a b →
        (l₁ ++ l₂).IsChain (jt1Step W n) ∧
        dagPathWeight (jt1Weight R W n) (l₁ ++ l₂) =
          dagPathWeight (jt1Weight R W n) l₁ * jt1Weight R W n a b *
            dagPathWeight (jt1Weight R W n) l₂ := by
      intro l₁ l₂ a b hc1 hc2 hl1 hh2 hst
      induction l₁ with
      | nil => simp at hl1
      | cons x xs ih₁ =>
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl1
          subst hl1
          cases l₂ with
          | nil => simp at hh2
          | cons y' ys =>
            simp only [List.head?_cons, Option.some.injEq] at hh2
            subst hh2
            exact ⟨List.isChain_cons_cons.mpr ⟨hst, hc2⟩, by simp [dagPathWeight]⟩
        | cons x' xs' =>
          have hcons := List.isChain_cons_cons.mp hc1
          have hres := ih₁ hcons.right (by simpa using hl1)
          simp only [List.cons_append] at hres ⊢
          refine ⟨List.isChain_cons_cons.mpr ⟨hcons.left, hres.left⟩, ?_⟩
          simp only [dagPathWeight]
          rw [hres.right]
          ring
    have hcw := hchain_app run tail _ _ hrun_cw.left hih.left hrun_last htail_head hbridge_step
    have hpf_eq : jt1PathFrom x₀ exp hbound (r + 1) hr = run ++ tail := rfl
    rw [hpf_eq]
    refine ⟨hcw.left, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hrun_ne]; exact hrun_head
    · rw [List.getLast?_append_of_ne_nil _ htail_ne]; exact hih.right.right.left
    · intro v
      rw [List.mem_append, hih.right.right.right.left v]
      have hmem_run : v ∈ run ↔ v.val / W = y ∧
          jt1EntryX x₀ exp y ≤ v.val % W ∧ v.val % W ≤ jt1EntryX x₀ exp (y + 1) := by
        simp only [run, jt1HorizRun, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨t, rfl⟩
          rw [gridIdx_div, gridIdx_mod, jt1EntryX_succ x₀ exp hy]
          have ht := t.isLt
          dsimp only
          exact ⟨rfl, by omega, by omega⟩
        · rintro ⟨hvy, hlo, hhi⟩
          rw [jt1EntryX_succ x₀ exp hy] at hhi
          refine ⟨⟨v.val % W - jt1EntryX x₀ exp y, by omega⟩, ?_⟩
          apply Fin.ext
          change jt1EntryX x₀ exp y + (v.val % W - jt1EntryX x₀ exp y) + W * y = v.val
          have hdm := Nat.div_add_mod v.val W
          rw [hvy] at hdm
          omega
      rw [hmem_run]
      constructor
      · rintro (⟨hvy, hlo, hhi⟩ | ⟨hge, hrest⟩)
        · refine ⟨by omega, ?_⟩
          simp only [hvy, hy, ↓reduceIte]
          exact ⟨hlo, hhi⟩
        · exact ⟨by omega, hrest⟩
      · rintro ⟨hge, hrest⟩
        by_cases hvy : v.val / W = y
        · left
          simp only [hvy, hy, ↓reduceIte] at hrest
          exact ⟨hvy, hrest.left, hrest.right⟩
        · right
          exact ⟨by omega, hrest⟩
    · rw [hcw.right, hrun_cw.right, hbridge_wt, mul_one, hih.right.right.right.right]
      have hset : (Finset.univ.filter fun j : Fin n => y ≤ j.val) =
          insert ⟨y, hy⟩ (Finset.univ.filter fun j : Fin n => n - r ≤ j.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨y, hy⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => n - r ≤ j.val) := by
        simp [y]; omega
      rw [hset, Finset.prod_insert hnot]

private theorem jt1PathFrom_congr {W n : ℕ} {x₀₁ x₀₂ : ℕ} {exp₁ exp₂ : Fin n → ℕ}
    {hb₁ : x₀₁ + ∑ j : Fin n, exp₁ j < W} {hb₂ : x₀₂ + ∑ j : Fin n, exp₂ j < W}
    (r : ℕ) (hr : r ≤ n) (heq : ∀ j : Fin n, n - r ≤ j.val → exp₁ j = exp₂ j)
    (hEntry : jt1EntryX x₀₁ exp₁ (n - r) = jt1EntryX x₀₂ exp₂ (n - r)) :
    jt1PathFrom x₀₁ exp₁ hb₁ r hr = jt1PathFrom x₀₂ exp₂ hb₂ r hr := by
  induction r with
  | zero =>
    simp only [jt1PathFrom]
    congr 1; congr 1; apply Fin.ext
    dsimp
    have h1 := jt1EntryX_end x₀₁ exp₁
    have h2 := jt1EntryX_end x₀₂ exp₂
    rw [Nat.sub_zero] at hEntry
    omega
  | succ r ih =>
    have hy : n - (r + 1) < n := by omega
    have hny : n - (r + 1) + 1 = n - r := by omega
    have hexp_y : exp₁ ⟨n - (r + 1), hy⟩ = exp₂ ⟨n - (r + 1), hy⟩ := heq _ le_rfl
    have hEntry_next : jt1EntryX x₀₁ exp₁ (n - r) = jt1EntryX x₀₂ exp₂ (n - r) := by
      rw [← hny, jt1EntryX_succ x₀₁ exp₁ hy, jt1EntryX_succ x₀₂ exp₂ hy, hEntry, hexp_y]
    simp only [jt1PathFrom]
    congr 1
    · exact jt1HorizRun_congr hEntry hexp_y rfl
    · exact ih (by omega) (fun j hj => heq j (by omega)) hEntry_next

private theorem jt1_chain_path_eq {W n : ℕ} (hW : 0 < W) {x₀ x₁ : Fin W}
    {p : List (Fin (W * (n + 1)))}
    (hp : p ∈ dagPaths (W * (n + 1)) (gridIdx W n x₀ ⟨0, Nat.succ_pos n⟩)
      (gridIdx W n x₁ ⟨n, Nat.lt_succ_self n⟩))
    (hch : p.IsChain (jt1Step W n)) :
    ∃ (exp : Fin n → ℕ) (hsum : x₀.val + ∑ j : Fin n, exp j = x₁.val),
      p = jt1PathFrom x₀.val exp (hsum.symm ▸ x₁.isLt) n le_rfl := by
  have hcast_eq : ∀ (r₁ r₂ : ℕ) (h1 : r₁ ≤ n) (h2 : r₂ ≤ n) (he : r₁ = r₂)
      (x₀' : ℕ) (e : Fin n → ℕ) (hb : x₀' + ∑ j, e j < W),
      jt1PathFrom x₀' e hb r₁ h1 = jt1PathFrom x₀' e hb r₂ h2 := by
    intro r₁ r₂ h1 h2 he; subst he; intros; rfl
  have hgen : ∀ (q : List (Fin (W * (n + 1)))) (a : Fin W) (y : ℕ) (hy : y ≤ n),
      q.IsChain (jt1Step W n) →
      q.head? = some (gridIdx W n a ⟨y, by omega⟩) →
      q.getLast? = some (gridIdx W n x₁ ⟨n, Nat.lt_succ_self n⟩) →
      ∃ (exp : Fin n → ℕ) (hsum : a.val + ∑ j : Fin n, exp j = x₁.val),
        (∀ j : Fin n, j.val < y → exp j = 0) ∧
        q = jt1PathFrom a.val exp (hsum.symm ▸ x₁.isLt) (n - y) (by omega) := by
    intro q
    induction q with
    | nil => intro _ _ _ _ hh _; simp at hh
    | cons u rest ih =>
      intro a y hy hch_q hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        have hyn : y = n := by
          have := congrArg (fun v : Fin (W * (n + 1)) => v.val / W) hl
          rw [gridIdx_div, gridIdx_div] at this
          exact this
        have hax : a.val = x₁.val := by
          have := congrArg (fun v : Fin (W * (n + 1)) => v.val % W) hl
          rw [gridIdx_mod, gridIdx_mod] at this
          exact this
        subst hyn
        refine ⟨fun _ => 0, by simp [hax], fun _ _ => rfl, ?_⟩
        simp only [Nat.sub_self, jt1PathFrom]
        congr 1; congr 1; apply Fin.ext; simp [hax]
      | cons v rest' =>
        have hcons := List.isChain_cons_cons.mp hch_q
        have hstep := hcons.left
        have hvy_lt : v.val / W ≤ n := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul v.isLt)
        rcases hstep with ⟨hvy_eq, hy_lt, hvx_eq⟩ | ⟨hvx_eq, hvy_eq⟩
        · rw [gridIdx_div] at hvy_eq hy_lt
          rw [gridIdx_mod] at hvx_eq
          dsimp only at hvy_eq hy_lt hvx_eq
          have ha1 : a.val + 1 < W := hvx_eq ▸ Nat.mod_lt _ hW
          have hv_is : v = gridIdx W n ⟨a.val + 1, ha1⟩ ⟨y, by omega⟩ := by
            apply Fin.ext
            change v.val = a.val + 1 + W * y
            have hdm := Nat.div_add_mod v.val W
            rw [← hvy_eq, hvx_eq] at hdm
            omega
          obtain ⟨exp', hsum', hexp'0, hq'⟩ := ih ⟨a.val + 1, ha1⟩ y hy hcons.right
            (by simp [hv_is]) (by simpa using hl)
          dsimp only at hsum'
          let exp : Fin n → ℕ := Function.update exp' ⟨y, hy_lt⟩ (exp' ⟨y, hy_lt⟩ + 1)
          have hexp0 : ∀ j : Fin n, j.val < y → exp j = 0 := fun j hj => by
            have hne : j ≠ ⟨y, hy_lt⟩ := fun h => by subst h; dsimp at hj; omega
            simp only [exp, Function.update_of_ne hne]
            exact hexp'0 j hj
          have hsum_exp : ∑ j : Fin n, exp j = (∑ j : Fin n, exp' j) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨y, hy_lt⟩),
              ← Finset.add_sum_erase _ exp' (Finset.mem_univ ⟨y, hy_lt⟩)]
            have hrest_eq : ∑ j ∈ Finset.univ.erase ⟨y, hy_lt⟩, exp j =
                ∑ j ∈ Finset.univ.erase ⟨y, hy_lt⟩, exp' j :=
              Finset.sum_congr rfl fun j hj =>
                Function.update_of_ne (Finset.mem_erase.mp hj).left _ _
            rw [hrest_eq]
            simp only [exp, Function.update_self]
            omega
          have hsum : a.val + ∑ j : Fin n, exp j = x₁.val := by omega
          refine ⟨exp, hsum, hexp0, ?_⟩
          have hr_eq : n - y = (n - (y + 1)) + 1 := by omega
          have hsub_eq : n - ((n - (y + 1)) + 1) = y := by omega
          have hEntry_a : jt1EntryX a.val exp y = a.val := by
            unfold jt1EntryX
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y), exp j = 0 :=
              Finset.sum_eq_zero fun j hj => hexp0 j (Finset.mem_filter.mp hj).right
            omega
          have hEntry_a1 : jt1EntryX (a.val + 1) exp' y = a.val + 1 := by
            unfold jt1EntryX
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y), exp' j = 0 :=
              Finset.sum_eq_zero fun j hj => hexp'0 j (Finset.mem_filter.mp hj).right
            omega
          have htail_eq : jt1PathFrom (a.val + 1) exp' (hsum'.symm ▸ x₁.isLt) (n - (y + 1))
              (by omega) = jt1PathFrom a.val exp (hsum.symm ▸ x₁.isLt) (n - (y + 1))
              (by omega) := by
            apply jt1PathFrom_congr (n - (y + 1)) (by omega)
            · intro j hj
              have hne : j ≠ ⟨y, hy_lt⟩ := fun h => by subst h; dsimp at hj; omega
              simp [exp, Function.update_of_ne hne]
            · have hy1_eq : n - (n - (y + 1)) = y + 1 := by omega
              rw [hy1_eq, jt1EntryX_succ (a.val + 1) exp' hy_lt,
                jt1EntryX_succ a.val exp hy_lt, hEntry_a, hEntry_a1]
              simp only [exp, Function.update_self]
              omega
          rw [hcast_eq (n - y) (n - (y + 1) + 1) (by omega) (by omega) hr_eq]
          rw [hcast_eq (n - y) (n - (y + 1) + 1) (by omega) (by omega) hr_eq] at hq'
          simp only [jt1PathFrom] at hq' ⊢
          rw [hq', htail_eq, ← List.cons_append]
          congr 1
          have hfin_y : (⟨n - (n - (y + 1) + 1), by omega⟩ : Fin n) = ⟨y, hy_lt⟩ := Fin.ext hsub_eq
          have hlen_a : exp ⟨n - (n - (y + 1) + 1), by omega⟩ = exp' ⟨y, hy_lt⟩ + 1 := by
            rw [hfin_y]; simp [exp]
          have hEntry_eq1 : jt1EntryX a.val exp (n - (n - (y + 1) + 1)) = a.val := by
            rw [hsub_eq, hEntry_a]
          have hEntry_eq2 : jt1EntryX (a.val + 1) exp' (n - (n - (y + 1) + 1)) = a.val + 1 := by
            rw [hsub_eq, hEntry_a1]
          have hx_y : a.val + (exp' ⟨y, hy_lt⟩ + 1) < W := by
            have h1 := jt1EntryX_le (a.val + 1) exp' (y + 1)
            have h2 := jt1EntryX_succ (a.val + 1) exp' hy_lt
            have hx1W := x₁.isLt
            omega
          rw [jt1HorizRun_congr hEntry_eq1 hlen_a hsub_eq (hx₂ := hx_y) (hy₂ := hy),
            jt1HorizRun_congr hEntry_eq2 (congrArg exp' hfin_y) hsub_eq
              (hx₂ := by omega) (hy₂ := hy)]
          exact (jt1HorizRun_succ W n a.val (exp' ⟨y, hy_lt⟩) y hx_y hy).symm
        · rw [gridIdx_mod] at hvx_eq
          rw [gridIdx_div] at hvy_eq
          dsimp only at hvx_eq hvy_eq
          have hy1 : y + 1 ≤ n := by omega
          have hv_is : v = gridIdx W n a ⟨y + 1, by omega⟩ := by
            apply Fin.ext
            change v.val = a.val + W * (y + 1)
            have hdm := Nat.div_add_mod v.val W
            rw [hvy_eq, ← hvx_eq] at hdm
            omega
          obtain ⟨exp, hsum, hexp0, hq'⟩ := ih a (y + 1) hy1 hcons.right
            (by simp [hv_is]) (by simpa using hl)
          refine ⟨exp, hsum, fun j hj => hexp0 j (by omega), ?_⟩
          have hr_eq : n - y = (n - (y + 1)) + 1 := by omega
          have hsub_eq : n - ((n - (y + 1)) + 1) = y := by omega
          rw [hcast_eq (n - y) (n - (y + 1) + 1) (by omega) (by omega) hr_eq]
          simp only [jt1PathFrom]
          rw [hq']
          have hexp_y : exp ⟨n - (n - (y + 1) + 1), by omega⟩ = 0 := hexp0 _ (by dsimp; omega)
          have hEntry_y : jt1EntryX a.val exp (n - (n - (y + 1) + 1)) = a.val := by
            unfold jt1EntryX
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - (n - (y + 1) + 1)),
                exp j = 0 := Finset.sum_eq_zero fun j hj =>
              hexp0 j (by have := (Finset.mem_filter.mp hj).right; omega)
            omega
          rw [jt1HorizRun_congr hEntry_y hexp_y hsub_eq (hx₂ := by simp [a.isLt]) (hy₂ := hy)]
          simp [jt1HorizRun, List.finRange_succ]
  have hinfo := mem_dagPaths_iff.mp hp
  obtain ⟨exp, hsum, _, hq⟩ := hgen p x₀ 0 (Nat.zero_le n) hch hinfo.right.left hinfo.right.right
  exact ⟨exp, hsum, hq.trans (hcast_eq (n - 0) n (by omega) le_rfl (Nat.sub_zero n) _ _ _)⟩

private theorem jt1PathFrom_injective_exp {W n : ℕ} {x₀ : ℕ} {exp₁ exp₂ : Fin n → ℕ}
    {hb₁ : x₀ + ∑ j : Fin n, exp₁ j < W} {hb₂ : x₀ + ∑ j : Fin n, exp₂ j < W}
    (heq : jt1PathFrom x₀ exp₁ hb₁ n le_rfl = jt1PathFrom x₀ exp₂ hb₂ n le_rfl) :
    exp₁ = exp₂ := by
  have hmax : ∀ (e : Fin n → ℕ) (hb : x₀ + ∑ i, e i < W) {y : ℕ} (hy : y < n) (k : ℕ) (hk : k < W),
      gridIdx W n ⟨k, hk⟩ ⟨y, by omega⟩ ∈ jt1PathFrom x₀ e hb n le_rfl ↔
        jt1EntryX x₀ e y ≤ k ∧ k ≤ jt1EntryX x₀ e (y + 1) := by
    intro e hb y hy k hk
    rw [(jt1PathFrom_spec ℤ x₀ e hb n le_rfl).right.right.right.left]
    simp only [gridIdx_div, gridIdx_mod, Nat.sub_self, Nat.zero_le, true_and, hy, ↓reduceIte]
  have hle_succ : ∀ (e₁ e₂ : Fin n → ℕ) (h₁ : x₀ + ∑ i, e₁ i < W) (h₂ : x₀ + ∑ i, e₂ i < W),
      jt1PathFrom x₀ e₁ h₁ n le_rfl = jt1PathFrom x₀ e₂ h₂ n le_rfl →
      ∀ {y : ℕ}, y < n → jt1EntryX x₀ e₁ (y + 1) ≤ jt1EntryX x₀ e₂ (y + 1) := by
    intro e₁ e₂ h₁ h₂ he y hy
    have hltW : jt1EntryX x₀ e₁ (y + 1) < W := by have := jt1EntryX_le x₀ e₁ (y + 1); omega
    have hm : gridIdx W n ⟨jt1EntryX x₀ e₁ (y + 1), hltW⟩ ⟨y, by omega⟩ ∈
        jt1PathFrom x₀ e₁ h₁ n le_rfl :=
      (hmax e₁ h₁ hy _ hltW).mpr ⟨by rw [jt1EntryX_succ x₀ e₁ hy]; omega, le_rfl⟩
    rw [he] at hm
    exact ((hmax e₂ h₂ hy _ hltW).mp hm).right
  have hentry : ∀ y : ℕ, y ≤ n → jt1EntryX x₀ exp₁ y = jt1EntryX x₀ exp₂ y := by
    intro y hy
    cases y with
    | zero => simp [jt1EntryX_zero]
    | succ y =>
      exact le_antisymm (hle_succ exp₁ exp₂ hb₁ hb₂ heq (by omega))
        (hle_succ exp₂ exp₁ hb₂ hb₁ heq.symm (by omega))
  funext j
  have h1' := hentry j.val j.isLt.le
  have h2' := hentry (j.val + 1) j.isLt
  rw [jt1EntryX_succ x₀ exp₁ j.isLt, jt1EntryX_succ x₀ exp₂ j.isLt] at h2'
  have heq_j : exp₁ ⟨j.val, j.isLt⟩ = exp₂ ⟨j.val, j.isLt⟩ := by omega
  exact heq_j

private theorem dagPathWeightSum_jt1 (R : Type u) [CommRing R] {W n : ℕ} (hW : 0 < W)
    (x₀ x₁ : Fin W) :
    dagPathWeightSum (jt1Weight R W n)
      (gridIdx W n x₀ ⟨0, Nat.succ_pos n⟩)
      (gridIdx W n x₁ ⟨n, Nat.lt_succ_self n⟩) =
      if x₀.val ≤ x₁.val then completeHomogSym R n (x₁.val - x₀.val) else 0 := by
  rw [dagPathWeightSum_eq_sum_isChain (jt1Step W n) (jt1Weight_eq_zero_of_not_step R W n)]
  by_cases hle : x₀.val ≤ x₁.val
  · simp only [hle, ↓reduceIte, completeHomogSym]
    set d := x₁.val - x₀.val
    let ExpSet : Finset (Fin n → ℕ) :=
      (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
        (fun f => ∑ i : Fin n, f i = d)
    refine (Finset.sum_bij
      (fun exp hexp =>
        jt1PathFrom x₀.val exp
          (by
            have hsum : ∑ i : Fin n, exp i = d := (Finset.mem_filter.mp hexp).right
            have := x₁.isLt; omega) n le_rfl)
      ?_ ?_ ?_ ?_).symm
    · intro exp hexp
      have hsum : ∑ i : Fin n, exp i = d := (Finset.mem_filter.mp hexp).right
      have hb : x₀.val + ∑ i : Fin n, exp i < W := by have := x₁.isLt; omega
      have hsp := jt1PathFrom_spec R x₀.val exp hb n le_rfl
      refine Finset.mem_filter.mpr ⟨mem_dagPaths_iff.mpr ⟨?_, ?_, ?_⟩, hsp.left⟩
      · exact List.IsChain.pairwise (hsp.left.imp fun _ _ h => jt1Step_lt hW h)
      · rw [hsp.right.left]
        congr 2 <;> apply Fin.ext
        · simp [jt1EntryX_zero]
        · simp
      · rw [hsp.right.right.left]
        congr 2; apply Fin.ext; dsimp; omega
    · intro exp₁ _ exp₂ _ heq
      exact jt1PathFrom_injective_exp heq
    · intro p hp
      obtain ⟨exp, hsum, rfl⟩ := jt1_chain_path_eq hW (Finset.mem_filter.mp hp).left
        (Finset.mem_filter.mp hp).right
      have hsum_d : ∑ j : Fin n, exp j = d := by omega
      have hexp_mem : exp ∈ ExpSet := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
          hsum_d⟩
        have hle_j : exp j ≤ ∑ i : Fin n, exp i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact ⟨exp, hexp_mem, rfl⟩
    · intro exp hexp
      have hsum : ∑ i : Fin n, exp i = d := (Finset.mem_filter.mp hexp).right
      have hb : x₀.val + ∑ i : Fin n, exp i < W := by have := x₁.isLt; omega
      have hwt := (jt1PathFrom_spec R x₀.val exp hb n le_rfl).right.right.right.right
      rw [hwt]
      have hall : Finset.univ.filter (fun j : Fin n => n - n ≤ j.val) = Finset.univ := by
        ext j; simp
      rw [hall]
      exact MvPolynomial.monomial_equivFunOnFinite_eq_prod exp
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨exp, hsum, _⟩ := jt1_chain_path_eq hW (Finset.mem_filter.mp hp).left
      (Finset.mem_filter.mp hp).right
    omega

private theorem jt1_disjoint_level_bound {W n : ℕ} {x_p x_q : ℕ}
    {exp_p exp_q : Fin n → ℕ}
    {hbp : x_p + ∑ j, exp_p j < W} {hbq : x_q + ∑ j, exp_q j < W}
    (hstart : x_p < x_q)
    (hdisj : ∀ v : Fin (W * (n + 1)),
      v ∈ jt1PathFrom x_p exp_p hbp n le_rfl →
      v ∉ jt1PathFrom x_q exp_q hbq n le_rfl) :
    (∀ y : ℕ, y < n → jt1EntryX x_p exp_p (y + 1) < jt1EntryX x_q exp_q y) ∧
    x_p + ∑ j, exp_p j < x_q + ∑ j, exp_q j := by
  have hmem_p := (jt1PathFrom_spec ℤ x_p exp_p hbp n le_rfl).right.right.right.left
  have hmem_q := (jt1PathFrom_spec ℤ x_q exp_q hbq n le_rfl).right.right.right.left
  have hstep : ∀ {y : ℕ}, y < n → jt1EntryX x_p exp_p y < jt1EntryX x_q exp_q y →
      jt1EntryX x_p exp_p (y + 1) < jt1EntryX x_q exp_q y := by
    intro y hy hlt
    by_contra hge
    have hltW : jt1EntryX x_q exp_q y < W := by have := jt1EntryX_le x_q exp_q y; omega
    let v := gridIdx W n ⟨jt1EntryX x_q exp_q y, hltW⟩ ⟨y, by omega⟩
    have hvp : v ∈ jt1PathFrom x_p exp_p hbp n le_rfl := by
      rw [hmem_p]
      simp only [v, gridIdx_div, gridIdx_mod, Nat.sub_self, Nat.zero_le, true_and, hy, ↓reduceIte]
      omega
    have hvq : v ∈ jt1PathFrom x_q exp_q hbq n le_rfl := by
      rw [hmem_q]
      simp only [v, gridIdx_div, gridIdx_mod, Nat.sub_self, Nat.zero_le, true_and, hy, ↓reduceIte]
      have := jt1EntryX_succ x_q exp_q hy
      exact ⟨le_rfl, by omega⟩
    exact hdisj v hvp hvq
  have hlevel : ∀ y : ℕ, y ≤ n → jt1EntryX x_p exp_p y < jt1EntryX x_q exp_q y := by
    intro y
    induction y with
    | zero => intro _; simpa [jt1EntryX_zero] using hstart
    | succ y ih =>
      intro hy1
      have hy : y < n := by omega
      have hmono_q : jt1EntryX x_q exp_q y ≤ jt1EntryX x_q exp_q (y + 1) := by
        rw [jt1EntryX_succ x_q exp_q hy]; omega
      exact lt_of_lt_of_le (hstep hy (ih (by omega))) hmono_q
  refine ⟨fun y hy => hstep hy (hlevel y hy.le), ?_⟩
  have hn := hlevel n le_rfl
  rwa [jt1EntryX_end, jt1EntryX_end] at hn

-- Bijection between `Monotone (r : Fin d → Fin n)` and `{exp : Fin n → ℕ | ∑ y, exp y = d}`.
private def rowCount {d n : ℕ} (r : Fin d → Fin n) : Fin n → ℕ :=
  fun y => (Finset.univ.filter fun c : Fin d => r c = y).card

private theorem sum_rowCount {d n : ℕ} (r : Fin d → Fin n) : ∑ y : Fin n, rowCount r y = d := by
  unfold rowCount
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun y : Fin n =>
        Finset.univ.filter fun c : Fin d => r c = y) = Finset.univ := by
      ext c; simp
    rw [huniv, Finset.card_fin]
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)

private theorem sum_filter_lt_rowCount {d n : ℕ} (r : Fin d → Fin n) (y : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y), rowCount r j =
      (Finset.univ.filter fun c : Fin d => (r c).val < y).card := by
  unfold rowCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hrc⟩ => hrc ▸ hj, fun hc => ⟨r c, hc, rfl⟩⟩
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)

private theorem monotone_row_lt_iff_val_lt_card {d n : ℕ} {r : Fin d → Fin n}
    (hr : Monotone r) (c : Fin d) (y : ℕ) :
    (r c).val < y ↔ c.val < (Finset.univ.filter fun c' : Fin d => (r c').val < y).card := by
  let S : Finset (Fin d) := Finset.univ.filter fun c' => (r c').val < y
  have hdown : ∀ a b : Fin d, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_lt (hr hab) (Finset.mem_filter.mp hb).right⟩
  simpa [S] using mem_iff_val_lt_card_of_downward hdown c

private theorem exists_monotone_of_sum_eq {d n : ℕ} (exp : Fin n → ℕ)
    (hsum : ∑ y : Fin n, exp y = d) :
    ∃ r : Fin d → Fin n, Monotone r ∧ rowCount r = exp := by
  let pref (y : Fin n) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ y.val), exp j
  have hne : ∀ c : Fin d, (Finset.univ.filter fun y : Fin n => c.val < pref y).Nonempty := by
    intro c
    have hn_pos : 0 < n := by
      by_contra h0
      have hnz : n = 0 := by omega
      subst hnz
      have hd0 : d = 0 := by simpa using hsum.symm
      have := c.isLt; omega
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hall : (Finset.univ.filter fun j : Fin n => j.val ≤ n - 1) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := j.isLt; omega
    simp only [pref, hall, hsum]
    exact c.isLt
  let r : Fin d → Fin n := fun c =>
    (Finset.univ.filter fun y : Fin n => c.val < pref y).min' (hne c)
  have hr_le : ∀ (c : Fin d) (y : Fin n), r c ≤ y ↔ c.val < pref y := by
    intro c y
    constructor
    · intro hle
      have hrc : c.val < pref (r c) := (Finset.mem_filter.mp (Finset.min'_mem _ (hne c))).right
      have hmono : pref (r c) ≤ pref y := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans (Finset.mem_filter.mp hj).right hle⟩)
        (fun _ _ _ => Nat.zero_le _)
      exact lt_of_lt_of_le hrc hmono
    · intro hlt
      exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hrmono : Monotone r := fun c₁ c₂ hc =>
    (hr_le c₁ (r c₂)).mpr (lt_of_le_of_lt hc ((hr_le c₂ (r c₂)).mp le_rfl))
  have hrcount : rowCount r = exp := by
    have hlt_eq : ∀ y : ℕ, y ≤ n →
        (Finset.univ.filter fun c : Fin d => (r c).val < y).card =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y), exp j := by
      intro y hy
      cases y with
      | zero => simp
      | succ y' =>
        have hy' : y' < n := by omega
        have hpref : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < y' + 1), exp j =
            pref ⟨y', hy'⟩ := by
          dsimp only [pref]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff
        rw [hpref]
        have hset : (Finset.univ.filter fun c : Fin d => (r c).val < y' + 1) =
            Finset.univ.filter fun c : Fin d => c.val < pref ⟨y', hy'⟩ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (show (r c).val < y' + 1 ↔ r c ≤ ⟨y', hy'⟩ by
            change (r c).val < y' + 1 ↔ (r c).val ≤ y'; omega).trans (hr_le c ⟨y', hy'⟩)
        rw [hset]
        have hle_d : pref ⟨y', hy'⟩ ≤ d := by
          rw [← hsum]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        exact Fin.card_filter_val_lt_of_le hle_d
    funext y
    have h1 := hlt_eq y.val y.isLt.le
    have h2 := hlt_eq (y.val + 1) y.isLt
    rw [← sum_filter_lt_rowCount] at h1 h2
    have hstep1 := jt1EntryX_succ 0 (rowCount r) y.isLt
    have hstep2 := jt1EntryX_succ 0 exp y.isLt
    unfold jt1EntryX at hstep1 hstep2
    have heq_y : rowCount r ⟨y.val, y.isLt⟩ = exp ⟨y.val, y.isLt⟩ := by omega
    exact heq_y
  exact ⟨r, hrmono, hrcount⟩


private theorem schurPoly_eq_det_completeHomogSym (R : Type u) [CommRing R] (n : ℕ) {ℓ : ℕ}
    (lam : YoungDiagram) (hℓ : lam.colLen 0 ≤ ℓ) :
    schurPoly R n lam =
      Matrix.det (Matrix.of fun i j : Fin ℓ =>
        if i.val ≤ lam.rowLen i.val + j.val then
          completeHomogSym R n (lam.rowLen i.val + j.val - i.val)
        else 0) := by
  let lamFun : Fin ℓ → ℕ := fun i => lam.rowLen i.val
  have hlam : Antitone lamFun := fun _ _ h => lam.rowLen_anti _ _ h
  let M : ℕ := Finset.univ.sup lamFun
  let W : ℕ := M + ℓ + 1
  have hW : 0 < W := by omega
  have hlam_le : ∀ i : Fin ℓ, lamFun i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  have hbound : ∀ i : Fin ℓ, ℓ - 1 - i.val + lamFun i < W := fun i => by
    have := i.isLt
    have := hlam_le i
    omega
  have hbox_row : ∀ cell : YoungBox lam, cell.val.fst < ℓ := fun cell =>
    lt_of_lt_of_le (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp cell.prop)
      (lam.colLen_anti 0 cell.val.snd (Nat.zero_le _))) hℓ
  rw [det_jt_eq_sum_nonIntersecting_isChain (jt1Weight R W n) (jt1Step W n)
      (jt1Weight_eq_zero_of_not_step R W n) (completeHomogSym R n) lamFun (by omega)
      (fun j => Nat.add_comm (ℓ - 1 - j.val) (lamFun j) ▸ hbound j)
      (fun x₀ x₁ => dagPathWeightSum_jt1 R hW x₀ x₁) (by
        intro σ i j hij hσji P hP hall
        have hpi := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) i
        have hpj := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) j
        obtain ⟨exp_i, hsum_i, hPi_eq⟩ := jt1_chain_path_eq hW hpi (hall i)
        obtain ⟨exp_j, hsum_j, hPj_eq⟩ := jt1_chain_path_eq hW hpj (hall j)
        have hstart : ℓ - 1 - j.val < ℓ - 1 - i.val :=
          Nat.sub_lt_sub_left (lt_of_lt_of_le hij (Nat.le_sub_one_of_lt j.isLt)) hij
        have hend := (jt1_disjoint_level_bound hstart
          (nonIntersecting_disjoint_of_lt hP hij hPj_eq hPi_eq)).right
        have hlam_mono : lamFun (σ i) ≤ lamFun (σ j) := hlam hσji.le
        have hσ_sub : ℓ - 1 - (σ i).val < ℓ - 1 - (σ j).val :=
          Nat.sub_lt_sub_left (lt_of_lt_of_le hσji (Nat.le_sub_one_of_lt (σ i).isLt)) hσji
        change ℓ - 1 - j.val + ∑ t, exp_j t = lamFun (σ j) + (ℓ - 1 - (σ j).val) at hsum_j
        change ℓ - 1 - i.val + ∑ t, exp_i t = lamFun (σ i) + (ℓ - 1 - (σ i).val) at hsum_i
        omega)]
  rw [schurPoly_eq_sum_monomial]
  let rowEntry (T : FinSSYT lam n) (i : Fin ℓ) (c : Fin (lamFun i)) : Fin n :=
    T.val ⟨(i.val, c.val), YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt⟩
  let pathOfSSYT (T : FinSSYT lam n) : Fin ℓ → List (Fin (W * (n + 1))) := fun i =>
    jt1PathFrom (ℓ - 1 - i.val) (rowCount (rowEntry T i))
      ((sum_rowCount (rowEntry T i)).symm ▸ hbound i) n le_rfl
  refine Finset.sum_bij (fun T _ => pathOfSSYT T) ?_ ?_ ?_ ?_
  · intro T _
    have hT := (mem_finSSYTFinset_iff T.val).mp T.prop
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      nonIntersecting_of_lt fun i₁ i₂ hlt v hv1 hv2 => ?_⟩,
      fun i => (jt1PathFrom_spec R _ _ _ n le_rfl).left⟩
    · have hsp := jt1PathFrom_spec R (W := W) (ℓ - 1 - i.val)
        (rowCount (rowEntry T i)) ((sum_rowCount _).symm ▸ hbound i) n le_rfl
      refine mem_dagPaths_iff.mpr
        ⟨List.IsChain.pairwise (hsp.left.imp fun _ _ h => jt1Step_lt hW h), ?_, ?_⟩
      · rw [hsp.right.left]
        congr 2 <;> apply Fin.ext
        · simp [jt1EntryX_zero]
        · simp
      · rw [hsp.right.right.left]
        congr 2
        refine Fin.ext ?_
        dsimp [jtSnk]
        rw [sum_rowCount, Nat.add_comm]
    · have hm1 := (jt1PathFrom_spec R _ _ _ n le_rfl).right.right.right.left v |>.mp hv1
      have hm2 := (jt1PathFrom_spec R _ _ _ n le_rfl).right.right.right.left v |>.mp hv2
      have hstart : ℓ - 1 - i₂.val < ℓ - 1 - i₁.val :=
        Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt i₂.isLt)) hlt
      by_cases hvy : v.val / W < n
      · simp only [hvy, ↓reduceIte] at hm1 hm2
        have hstep : jt1EntryX (ℓ - 1 - i₂.val) (rowCount (rowEntry T i₂)) (v.val / W + 1) <
            jt1EntryX (ℓ - 1 - i₁.val) (rowCount (rowEntry T i₁)) (v.val / W) := by
          unfold jt1EntryX
          rw [sum_filter_lt_rowCount, sum_filter_lt_rowCount]
          have hcard_le : (Finset.univ.filter fun c : Fin (lamFun i₂) =>
                (rowEntry T i₂ c).val < v.val / W + 1).card ≤
              (Finset.univ.filter fun c : Fin (lamFun i₁) =>
                (rowEntry T i₁ c).val < v.val / W).card :=
            Finset.card_le_card_of_injOn
              (fun c : Fin (lamFun i₂) =>
                (⟨c.val, c.isLt.trans_le (hlam hlt.le)⟩ : Fin (lamFun i₁)))
              (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hc2 : (rowEntry T i₂ c).val < v.val / W + 1 :=
                  (Finset.mem_filter.mp hc).right
                have hcol_lt : (rowEntry T i₁ ⟨c.val, c.isLt.trans_le (hlam hlt.le)⟩).val <
                    (rowEntry T i₂ c).val :=
                  hT.right ⟨(i₁.val, c.val), YoungDiagram.mem_iff_lt_rowLen.mpr
                    (c.isLt.trans_le (hlam hlt.le))⟩
                    ⟨(i₂.val, c.val), YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt⟩ hlt rfl
                dsimp only
                omega⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          omega
        omega
      · simp only [hvy, ↓reduceIte] at hm1 hm2
        rw [sum_rowCount] at hm1 hm2
        have hlam_le' : lamFun i₂ ≤ lamFun i₁ := hlam hlt.le
        omega
  · intro T₁ _ T₂ _ heq
    have hrow₁ : ∀ i : Fin ℓ, Monotone (rowEntry T₁ i) := fun i c₁ c₂ hc =>
      ((mem_finSSYTFinset_iff T₁.val).mp T₁.prop).left _ _ rfl hc
    have hrow₂ : ∀ i : Fin ℓ, Monotone (rowEntry T₂ i) := fun i c₁ c₂ hc =>
      ((mem_finSSYTFinset_iff T₂.val).mp T₂.prop).left _ _ rfl hc
    apply Subtype.ext
    funext cell
    let i : Fin ℓ := ⟨cell.val.fst, hbox_row cell⟩
    let c : Fin (lamFun i) := ⟨cell.val.snd, YoungDiagram.mem_iff_lt_rowLen.mp cell.prop⟩
    have hrc_eq := jt1PathFrom_injective_exp (congrFun heq i)
    exact fin_eq_of_val_lt_iff fun y => by
      have h1 := monotone_row_lt_iff_val_lt_card (hrow₁ i) c y
      have h2 := monotone_row_lt_iff_val_lt_card (hrow₂ i) c y
      rw [← sum_filter_lt_rowCount, hrc_eq, sum_filter_lt_rowCount] at h1
      exact h1.trans h2.symm
  · intro P hP
    obtain ⟨hPni, hPch⟩ := Finset.mem_filter.mp hP
    have hPpi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hPni).left
    have hex_row : ∀ i : Fin ℓ, ∃ (r : Fin (lamFun i) → Fin n),
        Monotone r ∧ P i = jt1PathFrom (ℓ - 1 - i.val) (rowCount r)
          ((sum_rowCount r).symm ▸ hbound i) n le_rfl := by
      intro i
      obtain ⟨exp, hsum, hPi_eq⟩ := jt1_chain_path_eq hW (hPpi i) (hPch i)
      have hsum_lam : ∑ j : Fin n, exp j = lamFun i := by
        change ℓ - 1 - i.val + ∑ j : Fin n, exp j = lamFun i + (ℓ - 1 - i.val) at hsum
        omega
      obtain ⟨r, hrmono, rfl⟩ := exists_monotone_of_sum_eq exp hsum_lam
      exact ⟨r, hrmono, hPi_eq⟩
    choose r hrmono hPeq using hex_row
    let Tfn : YoungBox lam → Fin n := fun cell =>
      r ⟨cell.val.fst, hbox_row cell⟩
        ⟨cell.val.snd, YoungDiagram.mem_iff_lt_rowLen.mp cell.prop⟩
    have hTmem : Tfn ∈ finSSYTFinset lam n := by
      rw [mem_finSSYTFinset_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hr hc
        dsimp only at hr hc ⊢
        subst hr
        exact hrmono _ hc
      · have hadj : ∀ (i : Fin ℓ) (hi : i.val + 1 < ℓ) (c : Fin (lamFun ⟨i.val + 1, hi⟩)),
            r i ⟨c.val, c.isLt.trans_le
              (hlam (show i ≤ ⟨i.val + 1, hi⟩ from Nat.le_succ i.val))⟩ <
              r ⟨i.val + 1, hi⟩ c := by
          intro i hi c
          let i' : Fin ℓ := ⟨i.val + 1, hi⟩
          have hii' : i < i' := Nat.lt_succ_self i.val
          have hstart : ℓ - 1 - i'.val < ℓ - 1 - i.val :=
            Nat.sub_lt_sub_left (lt_of_lt_of_le hii' (Nat.le_sub_one_of_lt i'.isLt)) hii'
          have hlev := (jt1_disjoint_level_bound hstart
            (nonIntersecting_disjoint_of_lt hPni hii' (hPeq i') (hPeq i))).left
            (r i' c).val (r i' c).isLt
          unfold jt1EntryX at hlev
          rw [sum_filter_lt_rowCount, sum_filter_lt_rowCount] at hlev
          have hc_lt_i' := (monotone_row_lt_iff_val_lt_card (hrmono i') c ((r i' c).val + 1)).mp
            (Nat.lt_succ_self _)
          refine (monotone_row_lt_iff_val_lt_card (hrmono i)
            ⟨c.val, c.isLt.trans_le (hlam hii'.le)⟩ (r i' c).val).mpr ?_
          dsimp only [i'] at hlev hc_lt_i' ⊢
          omega
        intro a b hr hc
        have hlt_i : (⟨a.val.fst, hbox_row a⟩ : Fin ℓ) < ⟨b.val.fst, hbox_row b⟩ := hr
        have hstep := rel_of_adj_fin
          (R := fun x y => ∀ (hx : b.val.snd < lamFun x) (hy : b.val.snd < lamFun y),
            r x ⟨b.val.snd, hx⟩ < r y ⟨b.val.snd, hy⟩)
          (fun _ hyz h1 h2 hx hz => (h1 hx (hz.trans_le (hlam hyz.le))).trans (h2 _ hz))
          (fun i hi _ hy => hadj i hi ⟨b.val.snd, hy⟩) hlt_i
          ((YoungDiagram.mem_iff_lt_rowLen.mp b.prop).trans_le (hlam hlt_i.le))
          (YoungDiagram.mem_iff_lt_rowLen.mp b.prop)
        simpa only [Tfn, hc] using hstep
    exact ⟨⟨Tfn, hTmem⟩, Finset.mem_univ _, funext fun i => (hPeq i).symm⟩
  · intro T _
    have hprod_row : ∀ i : Fin ℓ,
        dagPathWeight (jt1Weight R W n) (pathOfSSYT T i) =
          ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^
            rowCount (rowEntry T i) j := fun i => by
      dsimp only [pathOfSSYT]
      rw [(jt1PathFrom_spec R _ _ _ n le_rfl).right.right.right.right,
        Finset.filter_true_of_mem fun _ _ => Nat.sub_self n ▸ Nat.zero_le _]
    simp_rw [hprod_row]
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum]
    have hsum_wt : ∀ j : Fin n,
        ∑ i : Fin ℓ, rowCount (rowEntry T i) j = finSSYTCount T.val j := fun j => by
      change ∑ i : Fin ℓ, (Finset.univ.filter fun c : Fin (lamFun i) => rowEntry T i c = j).card =
        (Finset.univ.filter fun cell : YoungBox lam => T.val cell = j).card
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ => (⟨(p.fst.val, p.snd.val), YoungDiagram.mem_iff_lt_rowLen.mpr p.snd.isLt⟩ :
          YoungBox lam))
        (fun p hp => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).right).right⟩)
        (fun ⟨i₁, c₁⟩ _ ⟨i₂, c₂⟩ _ h => by
          obtain rfl : i₁ = i₂ := Fin.ext (congrArg (fun x : YoungBox lam => x.val.fst) h)
          exact Sigma.ext rfl (heq_of_eq
            (Fin.ext (congrArg (fun x : YoungBox lam => x.val.snd) h))))
        (fun cell hcell => ⟨⟨⟨cell.val.fst, hbox_row cell⟩,
          ⟨cell.val.snd, YoungDiagram.mem_iff_lt_rowLen.mp cell.prop⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcell).right⟩⟩,
          Subtype.ext rfl⟩)
    simp_rw [hsum_wt]
    exact MvPolynomial.monomial_equivFunOnFinite_eq_prod (finSSYTCount T.val)

/-- **First Jacobi–Trudi Identity** over every `[CommRing R]`, stated on `YoungDiagram` and
Mathlib's `MvPolynomial.hsymm`. -/
theorem schurPoly_eq_det_hsymm (R : Type u) [CommRing R] (n ℓ : ℕ)
    (lam : YoungDiagram) (hℓ : lam.colLen 0 ≤ ℓ) :
    schurPoly R n lam =
      Matrix.det (Matrix.of fun i j : Fin ℓ =>
        if i.val ≤ lam.rowLen i.val + j.val then
          MvPolynomial.hsymm (Fin n) R (lam.rowLen i.val + j.val - i.val)
        else 0) := by
  simpa only [completeHomogSym_eq_hsymm] using schurPoly_eq_det_completeHomogSym R n lam hℓ

/-! #### 2B. Second Jacobi–Trudi (`schurPoly_eq_det_esymm`) & Diagonal Grid -/

private def diagStep (W H : ℕ) (u v : Fin (W * (H + 1))) : Prop :=
  v.val / W = u.val / W + 1 ∧ (v.val % W = u.val % W ∨ v.val % W = u.val % W + 1)

private instance (W H : ℕ) : DecidableRel (diagStep W H) := fun u v => by
  unfold diagStep; infer_instance

private def diagWeight {A : Type u} [CommRing A] (W H : ℕ) (stepWt : Fin H → A)
    (u v : Fin (W * (H + 1))) : A :=
  if v.val / W = u.val / W + 1 then
    if v.val % W = u.val % W then 1
    else if v.val % W = u.val % W + 1 then
      if hu : u.val / W < H then stepWt ⟨u.val / W, hu⟩ else 0
    else 0
  else 0

private theorem diagWeight_eq_zero_of_not_step {A : Type u} [CommRing A] (W H : ℕ)
    (stepWt : Fin H → A) (u v : Fin (W * (H + 1))) (h : ¬ diagStep W H u v) :
    diagWeight W H stepWt u v = 0 := by
  unfold diagWeight
  split_ifs with h1 h2 h3
  · exact absurd ⟨h1, Or.inl h2⟩ h
  · exact absurd ⟨h1, Or.inr h3⟩ h
  · rfl
  · rfl
  · rfl

private theorem diagStep_lt {W H : ℕ} (hW : 0 < W) {u v : Fin (W * (H + 1))}
    (h : diagStep W H u v) : u < v :=
  fin_lt_of_div_mod hW (Or.inl (by have := h.left; omega))

private def diagPathOfSet {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) (y₀ y₁ : ℕ) (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) :
    List (Fin (W * (H + 1))) :=
  (List.finRange (y₁ - y₀ + 1)).map fun t =>
    let y := y₀ + t.val
    let x := x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card
    gridIdx W H ⟨x, by
      have hle : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card ≤ S.card :=
        Finset.card_filter_le _ _
      omega⟩ ⟨y, by have := t.isLt; omega⟩

private theorem card_filter_diag_cons {H : ℕ} (S : Finset (Fin H)) {y₀ upper : ℕ}
    (hy₀H : y₀ < H) (hup : y₀ < upper) :
    (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper).card =
      (if (⟨y₀, hy₀H⟩ : Fin H) ∈ S then 1 else 0) +
        ((S.erase ⟨y₀, hy₀H⟩).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper).card := by
  let j₀ : Fin H := ⟨y₀, hy₀H⟩
  by_cases hj : j₀ ∈ S
  · have heqS : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper) =
        insert j₀ ((S.erase j₀).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hjS, h1, h2⟩
        by_cases hje : j = j₀
        · exact Or.inl hje
        · have hvn : j.val ≠ y₀ := fun h => hje (Fin.ext h)
          exact Or.inr ⟨⟨hje, hjS⟩, by omega, h2⟩
      · rintro (rfl | ⟨⟨_, hjS⟩, h1, h2⟩)
        · exact ⟨hj, le_rfl, hup⟩
        · exact ⟨hjS, by omega, h2⟩
    have hnot : j₀ ∉ (S.erase j₀).filter (fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper) := by
      simp
    rw [heqS, Finset.card_insert_of_notMem hnot]
    dsimp only [j₀] at hj ⊢
    simp only [hj, ↓reduceIte]; omega
  · have heqS : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < upper) =
        (S.erase j₀).filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < upper := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hjS, h1, h2⟩
        have hne : j ≠ j₀ := fun h => hj (h ▸ hjS)
        have hval_ne : j.val ≠ y₀ := fun h => hne (Fin.ext h)
        exact ⟨⟨hne, hjS⟩, by omega, h2⟩
      · rintro ⟨⟨_, hjS⟩, h1, h2⟩; exact ⟨hjS, by omega, h2⟩
    rw [heqS]
    dsimp only [j₀] at hj ⊢
    simp only [hj, ↓reduceIte, zero_add]

private theorem diagPathOfSet_cons {W H : ℕ} (x₀ : ℕ) (S : Finset (Fin H))
    (hbound : x₀ + S.card < W) {y₀ y₁ : ℕ} (hy : y₀ < y₁) (hy₁ : y₁ ≤ H)
    {x₀' : ℕ} {S' : Finset (Fin H)} (hbound' : x₀' + S'.card < W)
    (hx₀' : x₀' = x₀ + if (⟨y₀, lt_of_lt_of_le hy hy₁⟩ : Fin H) ∈ S then 1 else 0)
    (hS' : S' = S.erase ⟨y₀, lt_of_lt_of_le hy hy₁⟩) :
    diagPathOfSet x₀ S hbound y₀ y₁ hy.le hy₁ =
      gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩ ::
        diagPathOfSet x₀' S' hbound' (y₀ + 1) y₁ hy hy₁ := by
  unfold diagPathOfSet
  have hlen : y₁ - y₀ + 1 = (y₁ - (y₀ + 1) + 1) + 1 := by omega
  have hcast : List.finRange (y₁ - y₀ + 1) =
      (List.finRange ((y₁ - (y₀ + 1) + 1) + 1)).map (Fin.cast hlen.symm) := by
    apply List.ext_getElem <;> simp [hlen]
  rw [hcast, List.map_map, List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  · apply Fin.ext
    change x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀ + 0).card + W * (y₀ + 0) =
      x₀ + W * y₀
    have hemp : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀ + 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; omega
    rw [hemp]; simp
  · refine List.map_congr_left fun t _ => ?_
    apply Fin.ext
    change x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀ + (t.val + 1)).card +
        W * (y₀ + (t.val + 1)) =
      x₀' + (S'.filter fun j : Fin H => y₀ + 1 ≤ j.val ∧ j.val < y₀ + 1 + t.val).card +
        W * (y₀ + 1 + t.val)
    have hcs := card_filter_diag_cons S (lt_of_lt_of_le hy hy₁)
      (show y₀ < y₀ + (t.val + 1) by omega)
    have hadd_eq : y₀ + (t.val + 1) = y₀ + 1 + t.val := by omega
    rw [hcs, hadd_eq, hx₀', hS']
    ring

private theorem diagPathOfSet_spec {A : Type u} [CommRing A] {W H : ℕ}
    (stepWt : Fin H → A) (x₀ : ℕ) (S : Finset (Fin H)) (hbound : x₀ + S.card < W)
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H)
    (hS_sub : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁) :
    let p := diagPathOfSet x₀ S hbound y₀ y₁ hy hy₁
    p.IsChain (diagStep W H) ∧
    p.head? = some (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩) ∧
    p.getLast? = some (gridIdx W H ⟨x₀ + S.card, hbound⟩ ⟨y₁, by omega⟩) ∧
    (∀ v : Fin (W * (H + 1)), v ∈ p ↔
      y₀ ≤ v.val / W ∧ v.val / W ≤ y₁ ∧
      v.val % W = x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < v.val / W).card) ∧
    dagPathWeight (diagWeight W H stepWt) p = ∏ j ∈ S, stepWt j := by
  have hmain : ∀ (d : ℕ) (y₀ : ℕ) (hd : y₀ + d ≤ H) (x₀ : ℕ) (S : Finset (Fin H))
      (hbound : x₀ + S.card < W) (hS : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₀ + d),
      let p := diagPathOfSet x₀ S hbound y₀ (y₀ + d) (Nat.le_add_right y₀ d) hd
      p.IsChain (diagStep W H) ∧
      p.head? = some (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩) ∧
      p.getLast? = some (gridIdx W H ⟨x₀ + S.card, hbound⟩ ⟨y₀ + d, by omega⟩) ∧
      (∀ v : Fin (W * (H + 1)), v ∈ p ↔
        y₀ ≤ v.val / W ∧ v.val / W ≤ y₀ + d ∧
        v.val % W = x₀ + (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < v.val / W).card) ∧
      dagPathWeight (diagWeight W H stepWt) p = ∏ j ∈ S, stepWt j := by
    intro d
    induction d with
    | zero =>
      intro y₀ hd x₀ S hbound hS
      have hSempty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj; have := hS j hj; omega
      subst hSempty
      have hp : diagPathOfSet x₀ (∅ : Finset (Fin H)) hbound y₀ (y₀ + 0)
          (Nat.le_add_right y₀ 0) hd = [gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩] := by
        simp [diagPathOfSet, List.finRange_succ]
      dsimp only
      rw [hp]
      refine ⟨List.IsChain.singleton _, rfl, ?_, ?_, by simp [dagPathWeight]⟩
      · simp
      · intro v
        simp only [List.mem_singleton, Finset.filter_empty, Finset.card_empty, add_zero]
        constructor
        · rintro rfl; rw [gridIdx_div, gridIdx_mod]; exact ⟨le_rfl, le_rfl, rfl⟩
        · rintro ⟨h1, h2, hx⟩
          apply Fin.ext
          change v.val = x₀ + W * y₀
          have hdm := Nat.div_add_mod v.val W
          have hvy : v.val / W = y₀ := by omega
          rw [hvy, hx] at hdm; omega
    | succ d ih =>
      intro y₀ hd x₀ S hbound hS
      have hy₀H : y₀ < H := by omega
      let j₀ : Fin H := ⟨y₀, hy₀H⟩
      let S' : Finset (Fin H) := S.erase j₀
      let x₀' : ℕ := x₀ + if j₀ ∈ S then 1 else 0
      have hS'_card : x₀' + S'.card = x₀ + S.card := by
        dsimp only [x₀', S']
        by_cases hj : j₀ ∈ S
        · simp only [hj, ↓reduceIte, Finset.card_erase_of_mem hj]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j₀, hj⟩
          omega
        · simp only [hj, ↓reduceIte, Finset.erase_eq_of_notMem hj]; omega
      have hbound' : x₀' + S'.card < W := hS'_card.symm ▸ hbound
      have hS' : ∀ j ∈ S', y₀ + 1 ≤ j.val ∧ j.val < y₀ + 1 + d := by
        intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).left
        have hmem := hS j (Finset.mem_erase.mp hj).right
        have hval_ne : j.val ≠ y₀ := fun h => hne (Fin.ext h)
        omega
      have hih := ih (y₀ + 1) (by omega) x₀' S' hbound' hS'
      have hy1_eq : y₀ + (d + 1) = y₀ + 1 + d := by omega
      have hcons_eq : diagPathOfSet x₀ S hbound y₀ (y₀ + (d + 1)) (Nat.le_add_right _ _) hd =
          gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩ ::
            diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + 1 + d) (Nat.le_add_right _ _)
              (by omega) := by
        have h1 := diagPathOfSet_cons x₀ S hbound (show y₀ < y₀ + (d + 1) by omega) hd
          hbound' (x₀' := x₀') (S' := S') rfl rfl
        have h2 : diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + (d + 1)) (by omega) hd =
            diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + 1 + d) (Nat.le_add_right _ _)
              (by omega) := by
          have hcast : ∀ (b₁ b₂ : ℕ) (h1 : y₀ + 1 ≤ b₁) (h2 : b₁ ≤ H) (h3 : y₀ + 1 ≤ b₂)
              (h4 : b₂ ≤ H), b₁ = b₂ →
              diagPathOfSet x₀' S' hbound' (y₀ + 1) b₁ h1 h2 =
                diagPathOfSet x₀' S' hbound' (y₀ + 1) b₂ h3 h4 := by
            intro b₁ b₂ _ _ _ _ hb; subst hb; rfl
          exact hcast _ _ _ _ _ _ hy1_eq
        exact h1.trans (congrArg _ h2)
      dsimp only
      rw [hcons_eq]
      set tail := diagPathOfSet x₀' S' hbound' (y₀ + 1) (y₀ + 1 + d) (Nat.le_add_right _ _)
        (by omega)
      have htail_head := hih.right.left
      cases htc : tail with
      | nil => rw [htc] at htail_head; simp at htail_head
      | cons v rest =>
        rw [htc] at htail_head hih
        simp only [List.head?_cons, Option.some.injEq] at htail_head
        subst htail_head
        have hstep : diagStep W H (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩)
            (gridIdx W H ⟨x₀', by omega⟩ ⟨y₀ + 1, by omega⟩) := by
          refine ⟨by rw [gridIdx_div, gridIdx_div], ?_⟩
          rw [gridIdx_mod, gridIdx_mod]
          dsimp only [x₀']
          by_cases hj : j₀ ∈ S
          · right; simp [hj]
          · left; simp [hj]
        have hwt_step : diagWeight W H stepWt (gridIdx W H ⟨x₀, by omega⟩ ⟨y₀, by omega⟩)
            (gridIdx W H ⟨x₀', by omega⟩ ⟨y₀ + 1, by omega⟩) =
            if j₀ ∈ S then stepWt j₀ else 1 := by
          unfold diagWeight
          rw [gridIdx_div, gridIdx_div, gridIdx_mod, gridIdx_mod]
          dsimp only [x₀']
          by_cases hj : j₀ ∈ S
          · simp only [hj, ↓reduceIte, hy₀H, ↓reduceDIte]
            have hne : ¬ (x₀ + 1 = x₀) := by omega
            simp only [hne, ↓reduceIte]; rfl
          · simp [hj]
        refine ⟨List.isChain_cons_cons.mpr ⟨hstep, hih.left⟩, rfl, ?_, ?_, ?_⟩
        · rw [List.getLast?_cons_cons, hih.right.right.left]
          congr 2 <;> apply Fin.ext
          · exact hS'_card
          · dsimp; omega
        · intro u
          rw [List.mem_cons, hih.right.right.right.left u]
          constructor
          · rintro (rfl | ⟨h1, h2, hux⟩)
            · rw [gridIdx_div, gridIdx_mod]
              have hemp : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro j _; omega
              rw [hemp]
              dsimp only
              exact ⟨le_rfl, by omega, by simp⟩
            · refine ⟨by omega, by omega, ?_⟩
              rw [hux, card_filter_diag_cons S hy₀H (by omega)]
              dsimp only [x₀', S', j₀]; omega
          · rintro ⟨h1, h2, hux⟩
            by_cases huy : u.val / W = y₀
            · left
              have hemp : (S.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₀) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro j _; omega
              rw [huy, hemp, Finset.card_empty, add_zero] at hux
              apply Fin.ext
              change u.val = x₀ + W * y₀
              have hdm := Nat.div_add_mod u.val W
              rw [huy, hux] at hdm; omega
            · right
              refine ⟨by omega, by omega, ?_⟩
              rw [hux, card_filter_diag_cons S hy₀H (by omega)]
              dsimp only [x₀', S', j₀]; omega
        · rw [dagPathWeight, hwt_step, hih.right.right.right.right]
          by_cases hj : j₀ ∈ S
          · simp only [hj, ↓reduceIte, S']
            exact Finset.mul_prod_erase S stepWt hj
          · simp only [hj, ↓reduceIte, one_mul, S', Finset.erase_eq_of_notMem hj]
  obtain ⟨d, rfl⟩ : ∃ d, y₁ = y₀ + d := ⟨y₁ - y₀, (Nat.add_sub_cancel' hy).symm⟩
  exact hmain d y₀ hy₁ x₀ S hbound hS_sub

private theorem diag_chain_path_eq {W H : ℕ} (hW : 0 < W) {x₀ x₁ : Fin W}
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) {p : List (Fin (W * (H + 1)))}
    (hp : p ∈ dagPaths (W * (H + 1)) (gridIdx W H x₀ ⟨y₀, by omega⟩)
      (gridIdx W H x₁ ⟨y₁, by omega⟩))
    (hch : p.IsChain (diagStep W H)) :
    ∃ (S : Finset (Fin H)) (hsum : x₀.val + S.card = x₁.val),
      (∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁) ∧
      p = diagPathOfSet x₀.val S (hsum.symm ▸ x₁.isLt) y₀ y₁ hy hy₁ := by
  have hgen : ∀ (q : List (Fin (W * (H + 1)))) (a : Fin W) (y : ℕ) (hy_le : y ≤ y₁),
      q.IsChain (diagStep W H) →
      q.head? = some (gridIdx W H a ⟨y, by omega⟩) →
      q.getLast? = some (gridIdx W H x₁ ⟨y₁, by omega⟩) →
      ∃ (S : Finset (Fin H)) (hsum : a.val + S.card = x₁.val),
        (∀ j ∈ S, y ≤ j.val ∧ j.val < y₁) ∧
        q = diagPathOfSet a.val S (hsum.symm ▸ x₁.isLt) y y₁ hy_le (by omega) := by
    intro q
    induction q with
    | nil => intro _ _ _ _ hh _; simp at hh
    | cons u rest ih =>
      intro a y hy_le hch_q hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        have hyy : y = y₁ := by
          have := congrArg (fun v : Fin (W * (H + 1)) => v.val / W) hl
          rw [gridIdx_div, gridIdx_div] at this; exact this
        have hax : a.val = x₁.val := by
          have := congrArg (fun v : Fin (W * (H + 1)) => v.val % W) hl
          rw [gridIdx_mod, gridIdx_mod] at this; exact this
        subst hyy
        refine ⟨∅, by simp [hax], fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
        apply List.ext_getElem
        · simp [diagPathOfSet]
        · intro k hk1 hk2
          have hk0 : k = 0 := by simp only [List.length_singleton] at hk1; omega
          subst hk0
          simp only [diagPathOfSet, List.getElem_cons_zero, List.getElem_map,
            List.getElem_finRange]
          apply Fin.ext; simp [gridIdx]
      | cons v rest' =>
        have hcons := List.isChain_cons_cons.mp hch_q
        have hstep := hcons.left
        rcases hstep with ⟨hvy_eq, hvx_eq⟩
        rw [gridIdx_div] at hvy_eq
        rw [gridIdx_mod] at hvx_eq
        dsimp only at hvy_eq hvx_eq
        have hv_y_le : y + 1 ≤ y₁ := by
          have hmono_y : ∀ (l : List (Fin (W * (H + 1)))) (b c : Fin (W * (H + 1))),
              l.IsChain (diagStep W H) → l.head? = some b → l.getLast? = some c →
              b.val / W ≤ c.val / W := by
            intro l
            induction l with
            | nil => intro _ _ _ h _; simp at h
            | cons x xs ihl =>
              intro b c hcl hhb hlc
              simp only [List.head?_cons, Option.some.injEq] at hhb; subst hhb
              cases xs with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlc
                subst hlc; exact le_rfl
              | cons x' xs' =>
                have hc' := List.isChain_cons_cons.mp hcl
                have h1 := ihl x' c hc'.right rfl (by simpa using hlc)
                have h2 := hc'.left.left
                omega
          have h1 := hmono_y (v :: rest') v (gridIdx W H x₁ ⟨y₁, by omega⟩) hcons.right rfl
            (by simpa using hl)
          rw [gridIdx_div] at h1
          dsimp only at h1
          omega
        have hyH : y < H := by omega
        let j₀ : Fin H := ⟨y, hyH⟩
        rcases hvx_eq with hsame | hinc
        · have hv_is : v = gridIdx W H a ⟨y + 1, by omega⟩ := by
            apply Fin.ext
            change v.val = a.val + W * (y + 1)
            have hdm := Nat.div_add_mod v.val W
            rw [hvy_eq, hsame] at hdm; omega
          obtain ⟨S, hsum, hSsub, hq'⟩ := ih a (y + 1) hv_y_le hcons.right (by simp [hv_is])
            (by simpa using hl)
          have hj₀_not : j₀ ∉ S := fun h => by have := hSsub j₀ h; dsimp [j₀] at this; omega
          refine ⟨S, hsum, fun j hj => by have := hSsub j hj; omega, ?_⟩
          rw [hq']
          exact (diagPathOfSet_cons a.val S (hsum.symm ▸ x₁.isLt) (by omega) hy₁
            (hsum.symm ▸ x₁.isLt) (by simp [j₀, hj₀_not])
            (Finset.erase_eq_of_notMem hj₀_not).symm).symm
        · have ha1 : a.val + 1 < W := hinc ▸ Nat.mod_lt _ hW
          have hv_is : v = gridIdx W H ⟨a.val + 1, ha1⟩ ⟨y + 1, by omega⟩ := by
            apply Fin.ext
            change v.val = a.val + 1 + W * (y + 1)
            have hdm := Nat.div_add_mod v.val W
            rw [hvy_eq, hinc] at hdm; omega
          obtain ⟨S', hsum', hS'sub, hq'⟩ := ih ⟨a.val + 1, ha1⟩ (y + 1) hv_y_le hcons.right
            (by simp [hv_is]) (by simpa using hl)
          dsimp only at hsum'
          have hj₀_not : j₀ ∉ S' := fun h => by have := hS'sub j₀ h; dsimp [j₀] at this; omega
          let S : Finset (Fin H) := insert j₀ S'
          have hsum : a.val + S.card = x₁.val := by
            rw [Finset.card_insert_of_notMem hj₀_not]; omega
          refine ⟨S, hsum, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · dsimp [j₀]; omega
            · have := hS'sub j hj'; omega
          · rw [hq']
            exact (diagPathOfSet_cons a.val S (hsum.symm ▸ x₁.isLt) (by omega) hy₁
              (hsum'.symm ▸ x₁.isLt) (by simp [S, j₀])
              (Finset.erase_insert hj₀_not).symm).symm
  have hinfo := mem_dagPaths_iff.mp hp
  exact hgen p x₀ y₀ hy hch hinfo.right.left hinfo.right.right

private theorem diagPathOfSet_injective_set {W H : ℕ} {x₀ : ℕ}
    {S₁ S₂ : Finset (Fin H)} {hb₁ : x₀ + S₁.card < W} {hb₂ : x₀ + S₂.card < W}
    {y₀ y₁ : ℕ} (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H)
    (hS₁ : ∀ j ∈ S₁, y₀ ≤ j.val ∧ j.val < y₁)
    (hS₂ : ∀ j ∈ S₂, y₀ ≤ j.val ∧ j.val < y₁)
    (heq : diagPathOfSet x₀ S₁ hb₁ y₀ y₁ hy hy₁ = diagPathOfSet x₀ S₂ hb₂ y₀ y₁ hy hy₁) :
    S₁ = S₂ := by
  have hm1 :=
    (diagPathOfSet_spec (fun _ : Fin H => (1 : ℤ)) x₀ S₁ hb₁ hy hy₁ hS₁).right.right.right.left
  have hm2 :=
    (diagPathOfSet_spec (fun _ : Fin H => (1 : ℤ)) x₀ S₂ hb₂ hy hy₁ hS₂).right.right.right.left
  have hpref : ∀ y : ℕ, y₀ ≤ y → y ≤ y₁ →
      (S₁.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card =
      (S₂.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card := by
    intro y hy_lo hy_hi
    let k := x₀ + (S₁.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y).card
    have hkW : k < W := by
      have := Finset.card_filter_le S₁ (fun j : Fin H => y₀ ≤ j.val ∧ j.val < y); omega
    let v := gridIdx W H ⟨k, hkW⟩ ⟨y, by omega⟩
    have hv1 : v ∈ diagPathOfSet x₀ S₁ hb₁ y₀ y₁ hy hy₁ := by
      rw [hm1, gridIdx_div, gridIdx_mod]; exact ⟨hy_lo, hy_hi, rfl⟩
    rw [heq, hm2, gridIdx_div, gridIdx_mod] at hv1
    have hkeq := hv1.right.right
    dsimp only [k] at hkeq
    omega
  ext j
  by_cases hj : y₀ ≤ j.val ∧ j.val < y₁
  · have h1 := hpref j.val hj.left hj.right.le
    have h2 := hpref (j.val + 1) (by omega) hj.right
    have hstep_c : ∀ (S : Finset (Fin H)),
        (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val + 1).card =
          (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val).card +
            if j ∈ S then 1 else 0 := by
      intro S
      by_cases hjs : j ∈ S
      · have hset : (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val + 1) =
            insert j (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hkS, ha, hb⟩
            by_cases hkj : k.val = j.val
            · exact Or.inl hkj
            · exact Or.inr ⟨hkS, ha, by omega⟩
          · rintro (hkj | ⟨hkS, ha, hb⟩)
            · have : k = j := Fin.ext hkj; subst this; exact ⟨hjs, hj.left, by omega⟩
            · exact ⟨hkS, ha, by omega⟩
        have hnot : j ∉ S.filter (fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val) := by simp
        rw [hset, Finset.card_insert_of_notMem hnot]
        simp only [hjs, ↓reduceIte]
      · have hset : (S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val + 1) =
            S.filter fun k : Fin H => y₀ ≤ k.val ∧ k.val < j.val := by
          ext k; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hkS, ha, hb⟩
            have hne : k ≠ j := fun h => hjs (h ▸ hkS)
            have hval : k.val ≠ j.val := fun h => hne (Fin.ext h)
            exact ⟨hkS, ha, by omega⟩
          · rintro ⟨hkS, ha, hb⟩; exact ⟨hkS, ha, by omega⟩
        rw [hset]; simp only [hjs, ↓reduceIte, add_zero]
    rw [hstep_c S₁, hstep_c S₂, h1] at h2
    by_cases h1m : j ∈ S₁ <;> by_cases h2m : j ∈ S₂
    · exact iff_of_true h1m h2m
    · simp only [h1m, h2m, ↓reduceIte] at h2; omega
    · simp only [h1m, h2m, ↓reduceIte] at h2; omega
    · exact iff_of_false h1m h2m
  · exact ⟨fun h => absurd (hS₁ j h) hj, fun h => absurd (hS₂ j h) hj⟩

private theorem dagPathWeightSum_diag {A : Type u} [CommRing A] {W H : ℕ} (hW : 0 < W)
    (stepWt : Fin H → A) (x₀ x₁ : Fin W) (y₀ y₁ : ℕ) (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ H) :
    dagPathWeightSum (diagWeight W H stepWt)
      (gridIdx W H x₀ ⟨y₀, by omega⟩) (gridIdx W H x₁ ⟨y₁, by omega⟩) =
      if x₀.val ≤ x₁.val then
        ∑ S ∈ (Finset.univ.filter fun j : Fin H => y₀ ≤ j.val ∧ j.val < y₁).powersetCard
            (x₁.val - x₀.val), ∏ j ∈ S, stepWt j
      else 0 := by
  rw [dagPathWeightSum_eq_sum_isChain (diagStep W H) (diagWeight_eq_zero_of_not_step W H stepWt)]
  by_cases hle : x₀.val ≤ x₁.val
  · simp only [hle, ↓reduceIte]
    refine (Finset.sum_bij
      (fun S hS => diagPathOfSet x₀.val S
        (by
          have hcard := (Finset.mem_powersetCard.mp hS).right
          have := x₁.isLt; omega) y₀ y₁ hy hy₁)
      ?_ ?_ ?_ ?_).symm
    · intro S hS
      have hsub := (Finset.mem_powersetCard.mp hS).left
      have hcard := (Finset.mem_powersetCard.mp hS).right
      have hSsub : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁ := fun j hj =>
        (Finset.mem_filter.mp (hsub hj)).right
      have hb : x₀.val + S.card < W := by have := x₁.isLt; omega
      have hsp := diagPathOfSet_spec stepWt x₀.val S hb hy hy₁ hSsub
      refine Finset.mem_filter.mpr ⟨mem_dagPaths_iff.mpr
        ⟨List.IsChain.pairwise (hsp.left.imp fun _ _ h => diagStep_lt hW h),
          hsp.right.left, ?_⟩, hsp.left⟩
      rw [hsp.right.right.left]
      congr 2; apply Fin.ext; dsimp; omega
    · intro S₁ hS₁ S₂ hS₂ heq
      exact diagPathOfSet_injective_set hy hy₁
        (fun j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₁).left hj)).right)
        (fun j hj => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS₂).left hj)).right)
        heq
    · intro p hp
      obtain ⟨S, hsum, hSsub, rfl⟩ := diag_chain_path_eq hW hy hy₁
        (Finset.mem_filter.mp hp).left (Finset.mem_filter.mp hp).right
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSsub j hj⟩, by omega⟩, rfl⟩
    · intro S hS
      have hsub := (Finset.mem_powersetCard.mp hS).left
      have hcard := (Finset.mem_powersetCard.mp hS).right
      have hb : x₀.val + S.card < W := by have := x₁.isLt; omega
      have hSsub : ∀ j ∈ S, y₀ ≤ j.val ∧ j.val < y₁ := fun j hj =>
        (Finset.mem_filter.mp (hsub hj)).right
      exact (diagPathOfSet_spec stepWt x₀.val S hb hy hy₁ hSsub).right.right.right.right.symm
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨S, hsum, _, _⟩ := diag_chain_path_eq hW hy hy₁
      (Finset.mem_filter.mp hp).left (Finset.mem_filter.mp hp).right
    omega

private theorem diag_disjoint_level_bound {W H : ℕ}
    {x_p x_q : ℕ} {S_p S_q : Finset (Fin H)}
    {hbp : x_p + S_p.card < W} {hbq : x_q + S_q.card < W}
    {y₁p y₁q : ℕ} (hyp : y₁p ≤ H) (hyq : y₁q ≤ H)
    (hSp : ∀ j ∈ S_p, j.val < y₁p) (hSq : ∀ j ∈ S_q, j.val < y₁q)
    (hstart : x_p < x_q)
    (hdisj : ∀ v : Fin (W * (H + 1)),
      v ∈ diagPathOfSet x_p S_p hbp 0 y₁p (Nat.zero_le _) hyp →
      v ∉ diagPathOfSet x_q S_q hbq 0 y₁q (Nat.zero_le _) hyq) :
    ∀ y : ℕ, y ≤ min y₁p y₁q →
      x_p + (S_p.filter fun j : Fin H => j.val < y).card <
      x_q + (S_q.filter fun j : Fin H => j.val < y).card := by
  have hm_p := (diagPathOfSet_spec (fun _ : Fin H => (1 : ℤ)) x_p S_p hbp (Nat.zero_le _) hyp
    (fun j hj => ⟨Nat.zero_le _, hSp j hj⟩)).right.right.right.left
  have hm_q := (diagPathOfSet_spec (fun _ : Fin H => (1 : ℤ)) x_q S_q hbq (Nat.zero_le _) hyq
    (fun j hj => ⟨Nat.zero_le _, hSq j hj⟩)).right.right.right.left
  have hstep_le : ∀ (S : Finset (Fin H)) (y : ℕ),
      (S.filter fun j : Fin H => j.val < y + 1).card ≤
        (S.filter fun j : Fin H => j.val < y).card + 1 := by
    intro S y
    by_cases hyH : y < H
    · have hsub : (S.filter fun j : Fin H => j.val < y + 1) ⊆
          insert ⟨y, hyH⟩ (S.filter fun j : Fin H => j.val < y) := by
        intro j hj
        have h := Finset.mem_filter.mp hj
        by_cases hjy : j.val = y
        · exact Finset.mem_insert_self _ _ |> fun hm => (Fin.ext hjy : j = ⟨y, hyH⟩) ▸ hm
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.left, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have heq : (S.filter fun j : Fin H => j.val < y + 1) =
          S.filter fun j : Fin H => j.val < y := by
        ext j
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by have := j.isLt; omega⟩
      rw [heq]; omega
  have hmono_c : ∀ (S : Finset (Fin H)) (y : ℕ),
      (S.filter fun j : Fin H => j.val < y).card ≤
        (S.filter fun j : Fin H => j.val < y + 1).card := fun S y =>
    Finset.card_le_card fun j hj => by
      have h := (Finset.mem_filter.mp hj).right
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).left, by omega⟩
  intro y
  induction y with
  | zero => intro _; simpa using hstart
  | succ y ih =>
    intro hy_min
    have hprev := ih (by omega)
    have hp_step := hstep_le S_p y
    have hq_mono := hmono_c S_q y
    have hle : x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card ≤
        x_q + (S_q.filter fun j : Fin H => j.val < y + 1).card := by omega
    by_contra hnot
    have heq : x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card =
        x_q + (S_q.filter fun j : Fin H => j.val < y + 1).card := by omega
    have hltW : x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card < W := by
      have := Finset.card_filter_le S_p (fun j : Fin H => j.val < y + 1); omega
    let v := gridIdx W H ⟨x_p + (S_p.filter fun j : Fin H => j.val < y + 1).card, hltW⟩
      ⟨y + 1, by omega⟩
    have hvp : v ∈ diagPathOfSet x_p S_p hbp 0 y₁p (Nat.zero_le _) hyp := by
      rw [hm_p, gridIdx_div, gridIdx_mod]
      dsimp only
      refine ⟨Nat.zero_le _, by omega, ?_⟩
      congr 1
    have hvq : v ∈ diagPathOfSet x_q S_q hbq 0 y₁q (Nat.zero_le _) hyq := by
      rw [hm_q, gridIdx_div, gridIdx_mod]
      dsimp only
      refine ⟨Nat.zero_le _, by omega, ?_⟩
      rw [heq]
      congr 1
    exact hdisj v hvp hvq

/-- **Second (Nägelsbach–Kostka / Dual) Jacobi–Trudi Identity** over every `[CommRing R]`, stated on
`YoungDiagram` and Mathlib's `MvPolynomial.esymm`. -/
theorem schurPoly_eq_det_esymm (R : Type u) [CommRing R] (n m : ℕ)
    (lam : YoungDiagram) (hm : lam.rowLen 0 ≤ m) :
    schurPoly R n lam =
      Matrix.det (Matrix.of fun i j : Fin m =>
        if i.val ≤ lam.colLen i.val + j.val then
          MvPolynomial.esymm (Fin n) R (lam.colLen i.val + j.val - i.val)
        else 0) := by
  let lam' : Fin m → ℕ := fun j => lam.colLen j.val
  have hlam'_ant : Antitone lam' := fun _ _ h => lam.colLen_anti _ _ h
  let ℓ : ℕ := lam.colLen 0
  have hlam'_le : ∀ j : Fin m, lam' j ≤ ℓ := fun j => lam.colLen_anti 0 j.val (Nat.zero_le _)
  let W : ℕ := ℓ + m + 1
  have hW : 0 < W := by omega
  have hbound : ∀ j : Fin m, m - 1 - j.val + lam' j < W := fun j => by
    have := j.isLt
    have := hlam'_le j
    omega
  have hbox_col : ∀ cell : YoungBox lam, cell.val.snd < m := fun cell =>
    lt_of_lt_of_le (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp cell.prop)
      (lam.rowLen_anti 0 cell.val.fst (Nat.zero_le _))) hm
  let stepWt : Fin n → MvPolynomial (Fin n) R := MvPolynomial.X
  rw [det_jt_eq_sum_nonIntersecting_isChain (diagWeight W n stepWt) (diagStep W n)
      (diagWeight_eq_zero_of_not_step W n stepWt) (MvPolynomial.esymm (Fin n) R) lam' (by omega)
      (fun j => by
        have := j.isLt
        have := hlam'_le j
        omega)
      (fun x₀ x₁ => by
        rw [dagPathWeightSum_diag hW stepWt x₀ x₁ 0 n (Nat.zero_le n) le_rfl,
          Finset.filter_true_of_mem fun k _ => ⟨Nat.zero_le _, k.isLt⟩]
        rfl) (by
        intro σ i j hij hσji P hP hall
        have hpi := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) i
        have hpj := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) j
        obtain ⟨Si, hsum_i, _, hPi_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le n) le_rfl hpi (hall i)
        obtain ⟨Sj, hsum_j, _, hPj_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le n) le_rfl hpj (hall j)
        have hstart : m - 1 - j.val < m - 1 - i.val :=
          Nat.sub_lt_sub_left (lt_of_lt_of_le hij (Nat.le_sub_one_of_lt j.isLt)) hij
        have hend := diag_disjoint_level_bound le_rfl le_rfl (fun k _ => k.isLt)
          (fun k _ => k.isLt) hstart (nonIntersecting_disjoint_of_lt hP hij hPj_eq hPi_eq)
          n (by simp)
        rw [Finset.filter_true_of_mem fun k _ => k.isLt,
          Finset.filter_true_of_mem fun k _ => k.isLt] at hend
        have hlam'_mono : lam' (σ i) ≤ lam' (σ j) := hlam'_ant hσji.le
        have hσi_lt : (σ i).val < m := (σ i).isLt
        have hσj_lt : (σ j).val < m := (σ j).isLt
        have hσ_val : (σ j).val < (σ i).val := hσji
        change m - 1 - j.val + Sj.card = lam' (σ j) + (m - 1 - (σ j).val) at hsum_j
        change m - 1 - i.val + Si.card = lam' (σ i) + (m - 1 - (σ i).val) at hsum_i
        omega)]
  rw [schurPoly_eq_sum_monomial]
  let colFun (T : FinSSYT lam n) (j : Fin m) (r : Fin (lam' j)) : Fin n :=
    T.val ⟨(r.val, j.val), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩
  have hcol_strictMono : ∀ (T : FinSSYT lam n) (j : Fin m), StrictMono (colFun T j) :=
    fun T j r₁ r₂ hlt => ((mem_finSSYTFinset_iff T.val).mp T.prop).right _ _ hlt rfl
  let colSet' (T : FinSSYT lam n) (j : Fin m) : Finset (Fin n) := Finset.univ.image (colFun T j)
  have hcolSet_card : ∀ (T : FinSSYT lam n) (j : Fin m), (colSet' T j).card = lam' j :=
    fun T j => (Finset.card_image_of_injective _ (hcol_strictMono T j).injective).trans
      (Finset.card_fin _)
  have hcolSet_filter : ∀ (T : FinSSYT lam n) (j : Fin m) (y : ℕ),
      ((colSet' T j).filter fun a : Fin n => a.val < y).card =
        (Finset.univ.filter fun r : Fin (lam' j) => (colFun T j r).val < y).card := fun T j y =>
    (Finset.card_bij (fun r _ => colFun T j r)
      (fun r hr => Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), (Finset.mem_filter.mp hr).right⟩)
      (fun _ _ _ _ heq => (hcol_strictMono T j).injective heq)
      (fun a ha => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).left
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).right⟩,
          rfl⟩)).symm
  let pathOfSSYT (T : FinSSYT lam n) : Fin m → List (Fin (W * (n + 1))) := fun j =>
    diagPathOfSet (m - 1 - j.val) (colSet' T j) ((hcolSet_card T j).symm ▸ hbound j)
      0 n (Nat.zero_le n) le_rfl
  refine Finset.sum_bij (fun T _ => pathOfSSYT T) ?_ ?_ ?_ ?_
  · intro T _
    have hrow := ((mem_finSSYTFinset_iff T.val).mp T.prop).left
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
      nonIntersecting_of_lt fun j₁ j₂ hlt v hv1 hv2 => ?_⟩,
      fun j => (diagPathOfSet_spec stepWt _ _ _ (Nat.zero_le n) le_rfl
        (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)).left⟩
    · have hsp := diagPathOfSet_spec stepWt (m - 1 - j.val) (colSet' T j)
        ((hcolSet_card T j).symm ▸ hbound j)
        (Nat.zero_le n) le_rfl (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)
      refine mem_dagPaths_iff.mpr
        ⟨List.IsChain.pairwise (hsp.left.imp fun _ _ h => diagStep_lt hW h), hsp.right.left, ?_⟩
      rw [hsp.right.right.left]
      congr 2
      refine Fin.ext ?_
      dsimp [jtSnk]
      rw [hcolSet_card T j, Nat.add_comm]
    · have hm1 := (diagPathOfSet_spec stepWt _ _ _ (Nat.zero_le n) le_rfl
        (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)).right.right.right.left v |>.mp hv1
      have hm2 := (diagPathOfSet_spec stepWt _ _ _ (Nat.zero_le n) le_rfl
        (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)).right.right.right.left v |>.mp hv2
      have hcard_le :
          ((colSet' T j₂).filter fun a : Fin n => 0 ≤ a.val ∧ a.val < v.val / W).card ≤
          ((colSet' T j₁).filter fun a : Fin n => 0 ≤ a.val ∧ a.val < v.val / W).card := by
        simp only [Nat.zero_le, true_and]
        rw [hcolSet_filter T j₂, hcolSet_filter T j₁]
        exact Finset.card_le_card_of_injOn
          (fun r : Fin (lam' j₂) =>
            (⟨r.val, r.isLt.trans_le (hlam'_ant hlt.le)⟩ : Fin (lam' j₁)))
          (fun r hr => by
            have hle_row : colFun T j₁ ⟨r.val, r.isLt.trans_le (hlam'_ant hlt.le)⟩ ≤
                colFun T j₂ r :=
              hrow _ _ rfl hlt.le
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_lt hle_row (Finset.mem_filter.mp hr).right⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hstart : m - 1 - j₂.val < m - 1 - j₁.val :=
        Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt j₂.isLt)) hlt
      omega
  · intro T₁ _ T₂ _ heq
    have hset_eq : ∀ j : Fin m, colSet' T₁ j = colSet' T₂ j := fun j =>
      diagPathOfSet_injective_set (Nat.zero_le n) le_rfl
        (fun a _ => ⟨Nat.zero_le _, a.isLt⟩) (fun a _ => ⟨Nat.zero_le _, a.isLt⟩) (congrFun heq j)
    apply Subtype.ext
    funext cell
    let j : Fin m := ⟨cell.val.snd, hbox_col cell⟩
    let r : Fin (lam' j) := ⟨cell.val.fst, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩
    exact fin_eq_of_val_lt_iff fun y => by
      have h1 := monotone_row_lt_iff_val_lt_card (hcol_strictMono T₁ j).monotone r y
      have h2 := monotone_row_lt_iff_val_lt_card (hcol_strictMono T₂ j).monotone r y
      rw [← hcolSet_filter T₁ j y, hset_eq j] at h1
      rw [← hcolSet_filter T₂ j y] at h2
      exact h1.trans h2.symm
  · intro P hP
    have hPni := (Finset.mem_filter.mp hP).left
    have hPch := (Finset.mem_filter.mp hP).right
    have hPpi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hPni).left
    have hex_set : ∀ j : Fin m, ∃ (S : Finset (Fin n)) (hcard : S.card = lam' j),
        P j = diagPathOfSet (m - 1 - j.val) S (hcard.symm ▸ hbound j)
          0 n (Nat.zero_le n) le_rfl := by
      intro j
      obtain ⟨S, hsum, _, hPj_eq⟩ := diag_chain_path_eq hW (Nat.zero_le n) le_rfl (hPpi j) (hPch j)
      have hcard : S.card = lam' j := by
        change m - 1 - j.val + S.card = lam' j + (m - 1 - j.val) at hsum
        omega
      exact ⟨S, hcard, hPj_eq⟩
    choose S hScard hPeq using hex_set
    let colEmb (j : Fin m) : Fin (lam' j) ↪o Fin n := (S j).orderEmbOfFin (hScard j)
    let Tfn : YoungBox lam → Fin n := fun cell =>
      colEmb ⟨cell.val.snd, hbox_col cell⟩
        ⟨cell.val.fst, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩
    have hTmem : Tfn ∈ finSSYTFinset lam n := by
      rw [mem_finSSYTFinset_iff]
      refine ⟨?_, ?_⟩
      · have hadj_col : ∀ (j : Fin m) (hj : j.val + 1 < m) (r : Fin (lam' ⟨j.val + 1, hj⟩)),
            colEmb j ⟨r.val, r.isLt.trans_le
              (hlam'_ant (show j ≤ ⟨j.val + 1, hj⟩ from Nat.le_succ j.val))⟩ ≤
              colEmb ⟨j.val + 1, hj⟩ r := by
          intro j hj r
          let j' : Fin m := ⟨j.val + 1, hj⟩
          have hjj' : j < j' := Nat.lt_succ_self j.val
          have hr_lt_j : r.val < lam' j := r.isLt.trans_le (hlam'_ant hjj'.le)
          have hstart : m - 1 - j'.val < m - 1 - j.val :=
            Nat.sub_lt_sub_left (lt_of_lt_of_le hjj' (Nat.le_sub_one_of_lt j'.isLt)) hjj'
          by_contra hgt
          have hlt : colEmb j' r < colEmb j ⟨r.val, hr_lt_j⟩ := lt_of_not_ge hgt
          let y := (colEmb j ⟨r.val, hr_lt_j⟩).val
          have hlev := diag_disjoint_level_bound le_rfl le_rfl (fun k _ => k.isLt)
            (fun k _ => k.isLt) hstart (nonIntersecting_disjoint_of_lt hPni hjj' (hPeq j') (hPeq j))
            y (by
              simp only [min_self]
              exact (colEmb j ⟨r.val, hr_lt_j⟩).isLt.le)
          have hcard_j : ((S j).filter fun a : Fin n => a.val < y).card = r.val :=
            Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin (S j) (hScard j) ⟨r.val, hr_lt_j⟩
          have hcard_j' : r.val + 1 ≤ ((S j').filter fun a : Fin n => a.val < y).card := by
            have hsub : insert (colEmb j' r)
                ((S j').filter fun a : Fin n => a.val < (colEmb j' r).val) ⊆
                (S j').filter fun a : Fin n => a.val < y := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, hlt⟩
              · exact Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp ha').left, lt_trans (Finset.mem_filter.mp ha').right hlt⟩
            have hnot : colEmb j' r ∉ (S j').filter fun a : Fin n => a.val < (colEmb j' r).val := by
              simp
            have hcard_r :
                ((S j').filter fun a : Fin n => a.val < (colEmb j' r).val).card = r.val :=
              Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin (S j') (hScard j') r
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot, hcard_r] at hle
            exact hle
          dsimp only [j'] at hlev hcard_j'
          omega
        intro a b hr hc
        rcases eq_or_lt_of_le hc with hc_eq | hlt
        · rw [Subtype.ext (Prod.ext hr hc_eq)]
        · have hstep := rel_of_adj_fin
            (R := fun x y => ∀ (hx : a.val.fst < lam' x) (hy : a.val.fst < lam' y),
              colEmb x ⟨a.val.fst, hx⟩ ≤ colEmb y ⟨a.val.fst, hy⟩)
            (fun _ hyz h1 h2 hx hz => (h1 hx (hz.trans_le (hlam'_ant hyz.le))).trans (h2 _ hz))
            (fun j hj _ hy => hadj_col j hj ⟨a.val.fst, hy⟩)
            (show (⟨a.val.snd, hbox_col a⟩ : Fin m) < ⟨b.val.snd, hbox_col b⟩ from hlt)
            (YoungDiagram.mem_iff_lt_colLen.mp a.prop)
            (hr ▸ YoungDiagram.mem_iff_lt_colLen.mp b.prop)
          simpa only [Tfn, hr] using hstep
      · rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hr hc
        dsimp only at hr hc ⊢
        subst hc
        exact (colEmb _).lt_iff_lt.mpr hr
    refine ⟨⟨Tfn, hTmem⟩, Finset.mem_univ _, funext fun j => ?_⟩
    rw [hPeq j]
    have hcol_eq : colSet' ⟨Tfn, hTmem⟩ j = S j := by
      ext a
      simp only [colSet', colFun, Tfn, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem (S j) (hScard j) r, fun ha => ?_⟩
      let q := ((S j).orderIsoOfFin (hScard j)).symm ⟨a, ha⟩
      refine ⟨q, ?_⟩
      change ((S j).orderIsoOfFin (hScard j) q).val = a
      simp [q]
    dsimp only [pathOfSSYT]
    simp only [hcol_eq]
  · intro T _
    have hprod_col : ∀ j : Fin m,
        dagPathWeight (diagWeight W n stepWt) (pathOfSSYT T j) =
          ∏ a ∈ colSet' T j, (MvPolynomial.X a : MvPolynomial (Fin n) R) := fun j =>
      (diagPathOfSet_spec stepWt _ _ _ (Nat.zero_le n) le_rfl
        (fun a _ => ⟨Nat.zero_le _, a.isLt⟩)).right.right.right.right
    simp_rw [hprod_col, MvPolynomial.prod_X_eq_monomial_indicator]
    rw [← MvPolynomial.monomial_sum_one]
    have hwt_eq : (∑ j : Fin m, Finsupp.equivFunOnFinite.symm fun a : Fin n =>
        if a ∈ colSet' T j then 1 else 0) =
        Finsupp.equivFunOnFinite.symm (finSSYTCount T.val) := by
      ext a
      rw [sum_apply]
      change ∑ j : Fin m, (if a ∈ colSet' T j then 1 else 0) =
        (Finset.univ.filter fun cell : YoungBox lam => T.val cell = a).card
      rw [Finset.sum_boole]
      have hcol := ((mem_finSSYTFinset_iff T.val).mp T.prop).right
      have hbij : (Finset.univ.filter fun j : Fin m => a ∈ colSet' T j).card =
          (Finset.univ.filter fun cell : YoungBox lam => T.val cell = a).card := by
        refine (Finset.card_bij (fun cell _ => (⟨cell.val.snd, hbox_col cell⟩ : Fin m))
          ?_ ?_ ?_).symm
        · intro cell hcell
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
            ⟨⟨cell.val.fst, YoungDiagram.mem_iff_lt_colLen.mp cell.prop⟩,
              Finset.mem_univ _, (Finset.mem_filter.mp hcell).right⟩⟩
        · intro c₁ h1 c₂ h2 heq_j
          have hT1 : T.val c₁ = a := (Finset.mem_filter.mp h1).right
          have hT2 : T.val c₂ = a := (Finset.mem_filter.mp h2).right
          have hval : c₁.val.snd = c₂.val.snd := congrArg Fin.val heq_j
          have hnotlt : ∀ {x y : YoungBox lam},
              T.val x = a → T.val y = a → x.val.snd = y.val.snd → ¬ x.val.fst < y.val.fst :=
            fun hTx hTy hxy hlt => by
              have h12 := hcol _ _ hlt hxy
              rw [hTx, hTy] at h12
              exact lt_irrefl a h12
          have hrow_eq : c₁.val.fst = c₂.val.fst :=
            le_antisymm (not_lt.mp (hnotlt hT2 hT1 hval.symm)) (not_lt.mp (hnotlt hT1 hT2 hval))
          exact Subtype.ext (Prod.ext hrow_eq hval)
        · intro j hj
          obtain ⟨r, _, hTr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).right
          exact ⟨⟨(r.val, j.val), YoungDiagram.mem_iff_lt_colLen.mpr r.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTr⟩, Fin.ext rfl⟩
      exact_mod_cast hbij
    rw [hwt_eq]

/-! #### 2C. Single-row/col, Cauchy Bialternant, & Weyl Dimension -/

/-- Single-row (`s_{(d)} = h_d`) and single-column (`s_{(1^d)} = e_d`) Schur specializations. -/
theorem schurPoly_singleRow_and_singleCol (R : Type u) [CommRing R] (n d : ℕ) :
    schurPoly R n (ofAntitone (fun (_ _ : Fin 1) _ => le_rfl : Antitone fun _ : Fin 1 => d)) =
      MvPolynomial.hsymm (Fin n) R d ∧
    schurPoly R n (ofAntitone (fun (_ _ : Fin d) _ => le_rfl : Antitone fun _ : Fin d => 1)) =
      MvPolynomial.esymm (Fin n) R d := by
  let hrow : Antitone (fun _ : Fin 1 => d) := fun _ _ _ => le_rfl
  let hcol : Antitone (fun _ : Fin d => 1) := fun _ _ _ => le_rfl
  constructor
  · have h1 := schurPoly_eq_det_hsymm R n 1 (ofAntitone hrow) (colLen_ofAntitone_le hrow)
    rw [h1, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      rowLen_ofAntitone hrow ⟨0, Nat.zero_lt_one⟩]
  · have hm : (ofAntitone hcol).rowLen 0 ≤ 1 := by
      cases d with
      | zero => rw [rowLen_ofAntitone_of_ge hcol le_rfl]; exact Nat.zero_le 1
      | succ d' => rw [rowLen_ofAntitone hcol ⟨0, Nat.succ_pos d'⟩]
    have h2 := schurPoly_eq_det_esymm R n 1 (ofAntitone hcol) hm
    rw [h2, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      colLen_ofAntitone_eq hcol 0, Nat.zero_lt_one, Finset.filter_true, Finset.card_fin]

private noncomputable def elemSymOmit (R : Type u) [CommRing R] (n : ℕ) (j : Fin n) (r : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ S ∈ (Finset.univ.erase j).powersetCard r, ∏ i ∈ S, MvPolynomial.X i

private theorem sum_alt_elemSymOmit_mul_completeHomogSym (R : Type u) [CommRing R] {n : ℕ}
    (j : Fin n) (M : ℕ) :
    ∑ r ∈ Finset.range n,
      (-1 : MvPolynomial (Fin n) R) ^ r * elemSymOmit R n j r *
        (if r ≤ M then completeHomogSym R n (M - r) else 0) =
      (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ M := by
  ext μ
  rw [MvPolynomial.coeff_sum, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  let S_other : Finset (Fin n) := (Finset.univ.erase j).filter fun i => 0 < μ i
  have hterm : ∀ r ∈ Finset.range n,
      ((-1 : MvPolynomial (Fin n) R) ^ r * elemSymOmit R n j r *
        (if r ≤ M then completeHomogSym R n (M - r) else 0)).coeff μ =
      if ∑ i : Fin n, μ i = M then (-1 : R) ^ r * (S_other.card.choose r : R) else 0 := by
    intro r _
    by_cases hrM : r ≤ M
    · simp only [hrM, ↓reduceIte]
      have hmul : (-1 : MvPolynomial (Fin n) R) ^ r * elemSymOmit R n j r *
          completeHomogSym R n (M - r) =
          MvPolynomial.C ((-1 : R) ^ r) * (elemSymOmit R n j r * completeHomogSym R n (M - r)) := by
        rw [map_pow, map_neg, map_one, mul_assoc]
      rw [hmul, MvPolynomial.coeff_C_mul, elemSymOmit,
        coeff_sum_powersetCard_mul_completeHomogSym, Nat.add_sub_cancel' hrM,
        Finset.card_powersetCard]
      split_ifs <;> simp [S_other]
    · simp only [hrM, ↓reduceIte, mul_zero]
      change (0 : R) = _
      by_cases hsum : ∑ i : Fin n, μ i = M
      · simp only [hsum, ↓reduceIte]
        have hs_le : S_other.card ≤ M := by
          calc S_other.card = ∑ _i ∈ S_other, 1 := by simp
            _ ≤ ∑ i ∈ S_other, μ i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right
            _ ≤ ∑ i : Fin n, μ i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = M := hsum
        rw [Nat.choose_eq_zero_of_lt (by omega : S_other.card < r), Nat.cast_zero, mul_zero]
      · simp [hsum]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : ∑ i : Fin n, μ i = M
  · simp only [hsum, ↓reduceIte]
    have hs_lt : S_other.card < n := by
      have h1 : S_other.card ≤ (Finset.univ.erase j).card := Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at h1
      have := j.isLt; omega
    rw [sum_range_neg_one_pow_mul_choose R hs_lt]
    by_cases hs0 : S_other.card = 0
    · have hμ_eq : Finsupp.single j M = μ := by
        ext i
        by_cases hij : i = j
        · subst hij
          rw [Finsupp.single_eq_same]
          have h0 : ∑ k ∈ Finset.univ.erase i, μ k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            by_contra hne
            have hmem : k ∈ S_other := Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hne⟩
            have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
            omega
          have hsp := Finset.add_sum_erase Finset.univ (fun k => μ k) (Finset.mem_univ i)
          omega
        · simp only [Finsupp.single_apply, hij, ↓reduceIte]
          by_contra hne
          have hmem : i ∈ S_other := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, Nat.pos_of_ne_zero (Ne.symm hne)⟩
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      simp [hs0, hμ_eq]
    · have hμ_ne : Finsupp.single j M ≠ μ := by
        intro heq
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
        have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).left).left
        have hpos : 0 < μ i := (Finset.mem_filter.mp hi).right
        have h0 : μ i = 0 := by
          rw [← heq]
          simp [Ne.symm hne]
        omega
      simp [hs0, hμ_ne.symm]
  · have hμ_ne : Finsupp.single j M ≠ μ := by
      intro heq
      apply hsum
      rw [← heq]
      simp
    simp [hsum, hμ_ne.symm]

/-- **Cauchy's Bialternant Identity** over every `[CommRing R]` on `YoungDiagram`. -/
theorem det_alternant_eq_schurPoly_mul_det_vandermonde (R : Type u) [CommRing R] {n : ℕ}
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n) :
    Matrix.det (Matrix.of fun i j : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (lam.rowLen j.val + (n - 1 - j.val))) =
      schurPoly R n lam *
        Matrix.det (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (n - 1 - j.val)) := by
  let U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun k j =>
    (-1 : MvPolynomial (Fin n) R) ^ (n - 1 - k.val) * elemSymOmit R n j (n - 1 - k.val)
  let H (μ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun i k =>
    if i.val ≤ μ i + k.val then completeHomogSym R n (μ i + k.val - i.val) else 0
  let A (μ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun i j =>
    (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (μ j + (n - 1 - j.val))
  have hmul : ∀ μ : Fin n → ℕ, H μ * U = (A μ).transpose := by
    intro μ
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [H, U, A, Matrix.of_apply]
    set M := μ i + (n - 1 - i.val)
    have hsum_eq : ∑ k : Fin n,
        (if i.val ≤ μ i + k.val then completeHomogSym R n (μ i + k.val - i.val) else 0) *
          ((-1 : MvPolynomial (Fin n) R) ^ (n - 1 - k.val) * elemSymOmit R n j (n - 1 - k.val)) =
        ∑ r ∈ Finset.range n,
          (-1 : MvPolynomial (Fin n) R) ^ r * elemSymOmit R n j r *
            (if r ≤ M then completeHomogSym R n (M - r) else 0) := by
      refine Finset.sum_bij (fun k _ => n - 1 - k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (by have := k.isLt; omega)
      · intro k₁ _ k₂ _ h; apply Fin.ext; have := k₁.isLt; have := k₂.isLt; omega
      · intro r hr
        have hlt := Finset.mem_range.mp hr
        exact ⟨⟨n - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        have hk := k.isLt; have hi := i.isLt
        have hiff : i.val ≤ μ i + k.val ↔ n - 1 - k.val ≤ M := by dsimp [M]; omega
        by_cases hc : i.val ≤ μ i + k.val
        · have hc' : n - 1 - k.val ≤ M := hiff.mp hc
          have hsub : μ i + k.val - i.val = M - (n - 1 - k.val) := by dsimp [M]; omega
          simp only [hc, hc', ↓reduceIte, hsub]
          ring
        · have hc' : ¬ (n - 1 - k.val ≤ M) := fun h => hc (hiff.mpr h)
          simp only [hc, hc', ↓reduceIte, zero_mul, mul_zero]
    rw [hsum_eq, sum_alt_elemSymOmit_mul_completeHomogSym]
  have hdet_A : Matrix.det (A fun i => lam.rowLen i.val) = schurPoly R n lam * Matrix.det U := by
    rw [← Matrix.det_transpose, ← hmul (fun i => lam.rowLen i.val), Matrix.det_mul,
      ← schurPoly_eq_det_completeHomogSym R n lam hn]
  have hH0_det : Matrix.det (H (fun _ => 0)) = 1 := by
    have htri : (H (fun _ => 0)).BlockTriangular id := by
      intro i k hik
      change k.val < i.val at hik
      simp only [H, Matrix.of_apply, zero_add]
      have hnot : ¬ (i.val ≤ k.val) := by omega
      simp [hnot]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [H, Matrix.of_apply, zero_add, le_rfl, ↓reduceIte, Nat.sub_self]
    ext μ
    rw [coeff_completeHomogSym, MvPolynomial.coeff_one]
    have hiff : ∑ k : Fin n, μ k = 0 ↔ 0 = μ := by
      constructor
      · intro h0
        ext k
        have hle := Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
        change 0 = μ k; omega
      · rintro rfl; simp
    by_cases h : 0 = μ
    · simp [h, hiff.mpr h]
    · simp [Ne.symm h, mt hiff.mp h]
  have hU_eq : Matrix.det U = Matrix.det (A (fun _ => 0)) := by
    calc Matrix.det U = 1 * Matrix.det U := (one_mul _).symm
      _ = Matrix.det (H (fun _ => 0)) * Matrix.det U := by rw [hH0_det]
      _ = Matrix.det (H (fun _ => 0) * U) := (Matrix.det_mul _ _).symm
      _ = Matrix.det ((A (fun _ => 0)).transpose) := by rw [hmul]
      _ = Matrix.det (A (fun _ => 0)) := Matrix.det_transpose _
  have hA0 : A (fun _ => 0) = Matrix.of fun i j : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (n - 1 - j.val) := by
    ext i j; simp [A]
  rw [hdet_A, hU_eq, hA0]

private theorem map_schurPoly_of_map_X_eq_one {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : MvPolynomial (Fin n) R →+* S) (hf : ∀ i : Fin n, f (MvPolynomial.X i) = 1)
    (lam : YoungDiagram) :
    f (schurPoly R n lam) = ((boundedSSYTFinset lam n).card : S) := by
  rw [schurPoly_eq_sum_finSSYT, map_sum]
  have hterm : ∀ T : FinSSYT lam n,
      f (∏ c : YoungBox lam, MvPolynomial.X (T.val c)) = 1 := fun T => by
    rw [map_prod]
    exact Finset.prod_eq_one fun c _ => hf (T.val c)
  rw [Finset.sum_congr rfl fun T _ => hterm T, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_coe, ← card_boundedSSYTFinset_eq_card_finSSYT]

/-- **Weyl's `GL_n` Dimension Formula** (exact cleared-denominator `ℕ` identity on
`boundedSSYTFinset lam n`). -/
theorem card_boundedSSYTFinset_mul_prod_diff {n : ℕ}
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n) :
    (boundedSSYTFinset lam n).card *
        (∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (t.val - s.val)) =
      ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((lam.rowLen s.val + (n - 1 - s.val)) - (lam.rowLen t.val + (n - 1 - t.val))) := by
  let ev : MvPolynomial (Fin n) (Polynomial ℚ) →+* Polynomial ℚ :=
    MvPolynomial.eval fun i : Fin n => (Polynomial.X : Polynomial ℚ) ^ i.val
  have hbialt := congrArg ev
    (det_alternant_eq_schurPoly_mul_det_vandermonde (Polynomial ℚ) lam hn)
  rw [map_mul, RingHom.map_det, RingHom.map_det] at hbialt
  -- Rewrite both matrices as transposes of Vandermonde matrices `vandermonde (X ^ e j)`.
  let μ : Fin n → ℕ := fun j => lam.rowLen j.val + (n - 1 - j.val)
  let δ : Fin n → ℕ := fun j => n - 1 - j.val
  have hvand : ∀ (e : Fin n → ℕ),
      Matrix.det (ev.mapMatrix (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℚ)) ^ e j)) =
        ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t - (Polynomial.X : Polynomial ℚ) ^ e s) := by
    intro e
    have hmat : ev.mapMatrix (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℚ)) ^ e j) =
        (Matrix.vandermonde fun j : Fin n => (Polynomial.X : Polynomial ℚ) ^ e j).transpose := by
      apply Matrix.ext
      intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply, map_pow, ev, MvPolynomial.eval_X, ← pow_mul, mul_comm]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
  rw [hvand μ, hvand δ] at hbialt
  -- Factor `-(X - 1)` from each `(s, t)` (`s < t`) pair on both sides!
  have hgeom_sub : ∀ (a b : ℕ), a ≤ b →
      (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ b =
        (-((Polynomial.X : Polynomial ℚ) - 1)) *
          ((Polynomial.X : Polynomial ℚ) ^ a *
            ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u) := by
    intro a b hab
    calc (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ b
        = -((Polynomial.X : Polynomial ℚ) ^ a * ((Polynomial.X : Polynomial ℚ) ^ (b - a) - 1)) := by
            rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
            ring
      _ = -((Polynomial.X : Polynomial ℚ) ^ a * (((Polynomial.X : Polynomial ℚ) - 1) *
            ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u)) := by
            rw [mul_geom_sum]
      _ = (-((Polynomial.X : Polynomial ℚ) - 1)) *
            ((Polynomial.X : Polynomial ℚ) ^ a *
              ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u) := by ring
  let linFac : Polynomial ℚ := ∏ s : Fin n, ∏ _t ∈ Finset.Ioi s,
    (-((Polynomial.X : Polynomial ℚ) - 1))
  have hμ_dec : ∀ (s : Fin n), ∀ t ∈ Finset.Ioi s, μ t ≤ μ s := fun s t ht => by
    have hlt : s < t := Finset.mem_Ioi.mp ht
    have hlam_le : lam.rowLen t.val ≤ lam.rowLen s.val := lam.rowLen_anti _ _ hlt.le
    have hs := s.isLt; have ht' := t.isLt; have hstv : s.val < t.val := hlt
    dsimp only [μ]; omega
  have hδ_dec : ∀ (s : Fin n), ∀ t ∈ Finset.Ioi s, δ t ≤ δ s := fun s t ht => by
    have hlt : s < t := Finset.mem_Ioi.mp ht
    have hs := s.isLt; have ht' := t.isLt; have hstv : s.val < t.val := hlt
    dsimp only [δ]; omega
  have hfact_prod : ∀ (e : Fin n → ℕ), (∀ s : Fin n, ∀ t ∈ Finset.Ioi s, e t ≤ e s) →
      (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t - (Polynomial.X : Polynomial ℚ) ^ e s)) =
        linFac * ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t *
            ∑ u ∈ Finset.range (e s - e t), (Polynomial.X : Polynomial ℚ) ^ u) := by
    intro e he
    have hpt : ∀ s : Fin n,
        (∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t - (Polynomial.X : Polynomial ℚ) ^ e s)) =
        (∏ _t ∈ Finset.Ioi s, (-((Polynomial.X : Polynomial ℚ) - 1))) *
          ∏ t ∈ Finset.Ioi s, ((Polynomial.X : Polynomial ℚ) ^ e t *
            ∑ u ∈ Finset.range (e s - e t), (Polynomial.X : Polynomial ℚ) ^ u) := fun s => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t ht => hgeom_sub (e t) (e s) (he s t ht)
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib]
  rw [hfact_prod μ hμ_dec, hfact_prod δ hδ_dec] at hbialt
  have hlin_ne : linFac ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
    intro h0
    have hval := congrArg (Polynomial.eval 0) h0
    simp at hval
  have hcancel : (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((Polynomial.X : Polynomial ℚ) ^ μ t *
          ∑ u ∈ Finset.range (μ s - μ t), (Polynomial.X : Polynomial ℚ) ^ u)) =
      ev (schurPoly (Polynomial ℚ) n lam) *
        ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ δ t *
            ∑ u ∈ Finset.range (δ s - δ t), (Polynomial.X : Polynomial ℚ) ^ u) := by
    apply mul_left_cancel₀ hlin_ne
    rw [hbialt]
    ring
  let ev1 : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (1 : ℚ)
  have hev1 := congrArg ev1 hcancel
  have hschur1 : ev1 (ev (schurPoly (Polynomial ℚ) n lam)) =
      ((boundedSSYTFinset lam n).card : ℚ) :=
    map_schurPoly_of_map_X_eq_one (ev1.comp ev) (fun i => by simp [ev, ev1]) lam
  have hprod1 : ∀ (e : Fin n → ℕ),
      ev1 (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((Polynomial.X : Polynomial ℚ) ^ e t *
          ∑ u ∈ Finset.range (e s - e t), (Polynomial.X : Polynomial ℚ) ^ u)) =
        ((∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (e s - e t) : ℕ) : ℚ) := by
    intro e
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, map_sum]
    simp [ev1]
  rw [map_mul, hschur1, hprod1 μ, hprod1 δ] at hev1
  have hδ_diff : ∀ s : Fin n, ∀ t ∈ Finset.Ioi s, δ s - δ t = t.val - s.val := by
    intro s t ht
    have hlt : s < t := Finset.mem_Ioi.mp ht
    have hltv : s.val < t.val := hlt
    have hs := s.isLt; have ht' := t.isLt
    dsimp only [δ]; omega
  have hδ_prod : (∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (δ s - δ t)) =
      ∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (t.val - s.val) :=
    Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t ht => hδ_diff s t ht
  rw [hδ_prod, ← Nat.cast_mul] at hev1
  exact (Nat.cast_injective (R := ℚ) hev1).symm

end GridAndJacobiTrudi

/-! ### 3. Binomial total nonnegativity, Catalan Hankel determinants, & MacMahon box formula -/

section EnumerativeCorollaries

/-- **Gessel–Viennot binomial minor total nonnegativity** for all strictly increasing `a, b`. -/
theorem det_choose_nonneg {k : ℕ} {a b : Fin k → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ Matrix.det (Matrix.of fun i j : Fin k => ((a i).choose (b j) : ℤ)) := by
  let B : ℕ := Finset.univ.sup b + 1
  let H : ℕ := Finset.univ.sup a + 1
  let W : ℕ := B + 1
  have hW : 0 < W := by omega
  have hb_le : ∀ j : Fin k, b j ≤ B := fun j =>
    (Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_succ _)
  have ha_le : ∀ i : Fin k, a i ≤ H := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  let stepWt : Fin H → ℤ := fun _ => 1
  let src : Fin k → Fin (W * (H + 1)) := fun j =>
    gridIdx W H ⟨B - b j, by have := hb_le j; omega⟩ ⟨0, Nat.succ_pos H⟩
  let snk : Fin k → Fin (W * (H + 1)) := fun i =>
    gridIdx W H ⟨B, by omega⟩ ⟨a i, by have := ha_le i; omega⟩
  have hmat : Matrix.of (fun j i : Fin k =>
      dagPathWeightSum (diagWeight W H stepWt) (src j) (snk i)) =
      (Matrix.of fun i j : Fin k => ((a i).choose (b j) : ℤ)).transpose := by
    apply Matrix.ext
    intro j i
    simp only [Matrix.of_apply, Matrix.transpose_apply, src, snk]
    rw [dagPathWeightSum_diag hW stepWt _ _ 0 (a i) (Nat.zero_le _) (ha_le i)]
    dsimp only
    have hleB : B - b j ≤ B := Nat.sub_le B (b j)
    have hsub : B - (B - b j) = b j := Nat.sub_sub_self (hb_le j)
    simp only [hleB, ↓reduceIte, hsub, stepWt, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_powersetCard]
    have hcard_a : (Finset.univ.filter fun t : Fin H => 0 ≤ t.val ∧ t.val < a i).card = a i := by
      simpa using Fin.card_filter_val_lt_of_le (n := H) (ha_le i)
    rw [hcard_a]
  rw [← Matrix.det_transpose, ← hmat,
    det_dagPathWeightSum_eq_sum_nonIntersecting_isChain (diagWeight W H stepWt) (diagStep W H)
      (diagWeight_eq_zero_of_not_step W H stepWt) src snk (by
        intro σ j₁ j₂ hjlt hσ21 P hP hall
        have hp1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) j₁
        have hp2 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hP).left) j₂
        obtain ⟨S₁, hsum₁, hS₁_sub, hP1_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le _) (ha_le (σ j₁)) hp1 (hall j₁)
        obtain ⟨S₂, hsum₂, hS₂_sub, hP2_eq⟩ :=
          diag_chain_path_eq hW (Nat.zero_le _) (ha_le (σ j₂)) hp2 (hall j₂)
        have hstart : B - b j₂ < B - b j₁ := by
          have hblt : b j₁ < b j₂ := hb hjlt
          have hb2 := hb_le j₂
          omega
        have halt : a (σ j₂) < a (σ j₁) := ha hσ21
        have hend := diag_disjoint_level_bound (ha_le (σ j₂)) (ha_le (σ j₁))
          (fun t ht => (hS₂_sub t ht).right) (fun t ht => (hS₁_sub t ht).right)
          hstart (nonIntersecting_disjoint_of_lt hP hjlt hP2_eq hP1_eq) (a (σ j₂)) (by omega)
        have hf2 : (S₂.filter fun t : Fin H => t.val < a (σ j₂)) = S₂ := by
          ext t
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun ht => (hS₂_sub t ht).right
        have hf1 : (S₁.filter fun t : Fin H => t.val < a (σ j₂)).card ≤ S₁.card :=
          Finset.card_filter_le _ _
        rw [hf2] at hend
        change B - b j₂ + S₂.card = B at hsum₂
        change B - b j₁ + S₁.card = B at hsum₁
        omega)]
  refine Finset.sum_nonneg fun P _ => Finset.prod_nonneg fun i _ => ?_
  have hw_nn : ∀ (u v : Fin (W * (H + 1))), 0 ≤ diagWeight W H stepWt u v := fun u v => by
    unfold diagWeight
    split_ifs <;> simp [stepWt]
  have hpw_nn : ∀ p : List (Fin (W * (H + 1))), 0 ≤ dagPathWeight (diagWeight W H stepWt) p := by
    intro p
    induction p with
    | nil => simp [dagPathWeight]
    | cons u rest ih =>
      cases rest with
      | nil => simp [dagPathWeight]
      | cons v rest' => exact mul_nonneg (hw_nn u v) ih
  exact hpw_nn (P i)

private theorem ballot_eq_catalan (n : ℕ) :
    (2 * n).choose n - (2 * n).choose (n + 1) = catalan n := by
  have hrec := Nat.choose_succ_right_eq (2 * n) n
  have h2n : 2 * n - n = n := by omega
  rw [h2n] at hrec
  have hmul_eq : ((2 * n).choose n - (2 * n).choose (n + 1)) * (n + 1) = (2 * n).choose n := by
    rw [Nat.sub_mul, hrec, Nat.mul_succ]
    omega
  have hcat : catalan n * (n + 1) = (2 * n).choose n := by
    rw [Nat.mul_comm, succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (hmul_eq.trans hcat.symm)

-- Non-negative lattice walk count from height `h₁` to height `h₂` in `m` steps.
private def dyckWalk : ℕ → ℕ → ℕ → ℕ
  | 0, h₁, h₂ => if h₁ = h₂ then 1 else 0
  | m + 1, 0, h₂ => dyckWalk m 1 h₂
  | m + 1, h₁ + 1, h₂ => dyckWalk m h₁ h₂ + dyckWalk m (h₁ + 2) h₂

private theorem dyckWalk_eq_zero_of_lt {m h₁ h₂ : ℕ} (h : h₁ + m < h₂ ∨ h₂ + m < h₁) :
    dyckWalk m h₁ h₂ = 0 := by
  induction m generalizing h₁ h₂ with
  | zero =>
    simp only [dyckWalk, add_zero] at h ⊢
    have hne : h₁ ≠ h₂ := by omega
    simp [hne]
  | succ m ih =>
    cases h₁ with
    | zero =>
      simp only [dyckWalk]
      exact ih (by omega)
    | succ h₁ =>
      simp only [dyckWalk]
      rw [ih (by omega), ih (by omega), add_zero]

private theorem dyckWalk_eq_zero_of_odd {m h₁ h₂ : ℕ} (h : (m + h₁ + h₂) % 2 = 1) :
    dyckWalk m h₁ h₂ = 0 := by
  induction m generalizing h₁ h₂ with
  | zero =>
    simp only [dyckWalk]
    have hne : h₁ ≠ h₂ := by omega
    simp [hne]
  | succ m ih =>
    cases h₁ with
    | zero => exact ih (by omega)
    | succ h₁ =>
      simp only [dyckWalk]
      rw [ih (by omega), ih (by omega), add_zero]

private theorem dyckWalk_diag (m : ℕ) : dyckWalk m m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dyckWalk, ih]
    rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), add_zero]

private theorem dyckWalk_add (m₁ m₂ h₁ h₃ : ℕ) :
    dyckWalk (m₁ + m₂) h₁ h₃ =
      ∑ h₂ ∈ Finset.range (h₁ + m₁ + 1), dyckWalk m₁ h₁ h₂ * dyckWalk m₂ h₂ h₃ := by
  induction m₁ generalizing h₁ with
  | zero =>
    simp only [zero_add, dyckWalk, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  | succ m₁ ih =>
    have hsum_ext : ∀ (a b : ℕ) (f : ℕ → ℕ), a ≤ b → (∀ t, a ≤ t → f t = 0) →
        ∑ t ∈ Finset.range a, f t = ∑ t ∈ Finset.range b, f t := by
      intro a b f hab hf0
      refine Finset.sum_subset (Finset.range_mono hab) fun t _ ht => hf0 t ?_
      simp only [Finset.mem_range, not_lt] at ht; exact ht
    rw [Nat.succ_add]
    cases h₁ with
    | zero =>
      simp only [dyckWalk]
      rw [ih 1]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      congr 1; omega
    | succ h₁ =>
      simp only [dyckWalk, add_mul, Finset.sum_add_distrib]
      rw [ih h₁, ih (h₁ + 2)]
      have h1 := hsum_ext (h₁ + m₁ + 1) (h₁ + 1 + (m₁ + 1) + 1)
        (fun h₂ => dyckWalk m₁ h₁ h₂ * dyckWalk m₂ h₂ h₃) (by omega)
        (fun t ht => by rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul])
      have h2 := hsum_ext (h₁ + 2 + m₁ + 1) (h₁ + 1 + (m₁ + 1) + 1)
        (fun h₂ => dyckWalk m₁ (h₁ + 2) h₂ * dyckWalk m₂ h₂ h₃) (by omega)
        (fun t ht => by rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul])
      rw [h1, h2]

private theorem dyckWalk_symm (m h₁ h₂ : ℕ) : dyckWalk m h₁ h₂ = dyckWalk m h₂ h₁ := by
  induction m generalizing h₁ h₂ with
  | zero =>
    simp only [dyckWalk, eq_comm]
  | succ m ih =>
    have hstep1 : dyckWalk (m + 1) h₁ h₂ =
        ∑ t ∈ Finset.range (h₁ + m + 1), dyckWalk m h₁ t * dyckWalk 1 t h₂ :=
      dyckWalk_add m 1 h₁ h₂
    have h1_symm : ∀ a b : ℕ, dyckWalk 1 a b = dyckWalk 1 b a := by
      intro a b
      cases a with
      | zero => cases b with
        | zero => rfl
        | succ b => cases b with | zero => rfl | succ b => simp [dyckWalk]
      | succ a => cases b with
        | zero => cases a with | zero => rfl | succ a => simp [dyckWalk]
        | succ b =>
          simp only [dyckWalk]
          split_ifs <;> omega
    have hstep2 : dyckWalk (1 + m) h₂ h₁ =
        ∑ t ∈ Finset.range (h₂ + 1 + 1), dyckWalk 1 h₂ t * dyckWalk m t h₁ :=
      dyckWalk_add 1 m h₂ h₁
    rw [hstep1, show m + 1 = 1 + m by omega, hstep2]
    let N := max (h₁ + m + 1) (h₂ + 2)
    have hl : ∑ t ∈ Finset.range (h₁ + m + 1), dyckWalk m h₁ t * dyckWalk 1 t h₂ =
        ∑ t ∈ Finset.range N, dyckWalk m h₁ t * dyckWalk 1 t h₂ := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun t _ ht => ?_
      simp only [Finset.mem_range, not_lt] at ht
      rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul]
    have hr : ∑ t ∈ Finset.range (h₂ + 1 + 1), dyckWalk 1 h₂ t * dyckWalk m t h₁ =
        ∑ t ∈ Finset.range N, dyckWalk 1 h₂ t * dyckWalk m t h₁ := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun t _ ht => ?_
      simp only [Finset.mem_range, not_lt] at ht
      rw [dyckWalk_eq_zero_of_lt (Or.inl (by omega)), zero_mul]
    rw [hl, hr]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih h₁ t, h1_symm t h₂, mul_comm]

private theorem dyckWalk_ballot_formula :
    ∀ (m h k : ℕ), m = h + 2 * k →
      dyckWalk m h 0 = m.choose k - (if k = 0 then 0 else m.choose (k - 1)) := by
  intro m
  induction m with
  | zero =>
    intro h k hm
    have hh : h = 0 := by omega
    have hk : k = 0 := by omega
    subst hh; subst hk; rfl
  | succ m ih =>
    intro h k hm
    cases k with
    | zero =>
      have hh : h = m + 1 := by omega
      subst hh
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.sub_zero]
      exact dyckWalk_diag (m + 1)
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases h with
      | zero =>
        have hm' : m = 1 + 2 * r := by omega
        simp only [dyckWalk]
        rw [ih 1 r hm']
        have hsymm : m.choose (r + 1) = m.choose r := by
          have := Nat.choose_symm (n := m) (k := r) (by omega)
          rwa [show m - r = r + 1 by omega] at this
        have hch1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
          Nat.choose_succ_succ m r
        cases r with
        | zero =>
          have hm1 : m = 1 := by omega
          subst hm1; decide
        | succ r' =>
          have hch2 : (m + 1).choose (r' + 1) = m.choose r' + m.choose (r' + 1) :=
            Nat.choose_succ_succ m r'
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [hch1, hch2, hsymm]
          omega
      | succ h' =>
        have hm1 : m = h' + 2 * (r + 1) := by omega
        have hm2 : m = (h' + 2) + 2 * r := by omega
        simp only [dyckWalk]
        rw [ih h' (r + 1) hm1, ih (h' + 2) r hm2]
        have hch1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
          Nat.choose_succ_succ m r
        have hle_m : ∀ (a b : ℕ), 2 * b ≤ a →
            a.choose b ≥ (if b = 0 then 0 else a.choose (b - 1)) := by
          intro a b hab
          cases b with
          | zero => simp
          | succ b' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hrec := Nat.choose_succ_right_eq a b'
            have hge : a - b' ≥ b' + 1 := by omega
            have hmul : a.choose b' * (b' + 1) ≤ a.choose (b' + 1) * (b' + 1) := by
              rw [hrec]; exact Nat.mul_le_mul_left _ hge
            exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos b')
        have h1 := hle_m m (r + 1) (by omega)
        have h2 := hle_m m r (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
        cases r with
        | zero =>
          simp only [↓reduceIte, Nat.one_ne_zero, Nat.sub_self, zero_add, Nat.choose_zero_right,
            Nat.sub_zero] at h1 h2 ⊢
          rw [hch1]
          simp only [zero_add, Nat.choose_zero_right]
          omega
        | succ r' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h2 ⊢
          have hch2 : (m + 1).choose (r' + 1) = m.choose r' + m.choose (r' + 1) :=
            Nat.choose_succ_succ m r'
          rw [hch1, hch2]
          omega

private theorem dyckWalk_two_mul_zero (n : ℕ) : dyckWalk (2 * n) 0 0 = catalan n := by
  rw [← ballot_eq_catalan, dyckWalk_ballot_formula (2 * n) 0 n (by omega)]
  cases n with
  | zero => rfl
  | succ n' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsymm := Nat.choose_symm (n := 2 * (n' + 1)) (k := n') (by omega)
    rw [show 2 * (n' + 1) - n' = n' + 1 + 1 by omega] at hsymm
    rw [hsymm]

private theorem det_catalan_hankel_shift (R : Type u) [CommRing R] (k p : ℕ) (hp : p ≤ 1) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val + p) : R)) = 1 := by
  let L : Matrix (Fin k) (Fin k) R := Matrix.of fun i r =>
    (dyckWalk (2 * i.val + p) (2 * r.val + p) 0 : R)
  have hmul : L * L.transpose =
      Matrix.of fun i j : Fin k => (catalan (i.val + j.val + p) : R) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [L, Matrix.of_apply, Matrix.transpose_apply]
    have hnat : ∑ r : Fin k, dyckWalk (2 * i.val + p) (2 * r.val + p) 0 *
        dyckWalk (2 * j.val + p) (2 * r.val + p) 0 = catalan (i.val + j.val + p) := by
      rw [← dyckWalk_two_mul_zero,
        show 2 * (i.val + j.val + p) = (2 * i.val + p) + (2 * j.val + p) by omega,
        dyckWalk_add]
      have hterm_symm : ∀ h : ℕ, dyckWalk (2 * i.val + p) 0 h * dyckWalk (2 * j.val + p) h 0 =
          dyckWalk (2 * i.val + p) h 0 * dyckWalk (2 * j.val + p) h 0 := fun h => by
        rw [dyckWalk_symm (2 * i.val + p) 0 h]
      simp_rw [hterm_symm]
      symm
      rw [zero_add]
      have hfilt : ∑ h ∈ Finset.range (2 * i.val + p + 1),
            dyckWalk (2 * i.val + p) h 0 * dyckWalk (2 * j.val + p) h 0 =
          ∑ h ∈ (Finset.range (2 * i.val + p + 1)).filter (fun h => h % 2 = p),
            dyckWalk (2 * i.val + p) h 0 * dyckWalk (2 * j.val + p) h 0 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_).symm
        simp only [Finset.mem_filter, hh, true_and] at hnot
        rw [dyckWalk_eq_zero_of_odd (by omega), zero_mul]
      rw [hfilt]
      have hbij : ∑ h ∈ (Finset.range (2 * i.val + p + 1)).filter (fun h => h % 2 = p),
            dyckWalk (2 * i.val + p) h 0 * dyckWalk (2 * j.val + p) h 0 =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val ≤ i.val),
            dyckWalk (2 * i.val + p) (2 * r.val + p) 0 *
              dyckWalk (2 * j.val + p) (2 * r.val + p) 0 := by
        refine (Finset.sum_bij (fun r _ => 2 * r.val + p) ?_ ?_ ?_ ?_).symm
        · intro r hr
          have hle := (Finset.mem_filter.mp hr).right
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro r₁ _ r₂ _ h; apply Fin.ext; omega
        · intro h hh
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hh).left
          have hpar := (Finset.mem_filter.mp hh).right
          refine ⟨⟨h / 2, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), zero_mul]
    rw [← hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [Nat.cast_mul]
  have htri : L.transpose.BlockTriangular id := by
    intro r i hri
    change i.val < r.val at hri
    simp only [L, Matrix.transpose_apply, Matrix.of_apply]
    rw [dyckWalk_eq_zero_of_lt (Or.inr (by omega)), Nat.cast_zero]
  have hdetL : Matrix.det L = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [L, Matrix.transpose_apply, Matrix.of_apply, dyckWalk_diag, Nat.cast_one]
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose, hdetL, mul_one]

/-- Unit-exact unshifted Catalan Hankel determinant `det[C_{i + j}] = 1` over every `CommRing`. -/
theorem det_catalan_hankel (R : Type u) [CommRing R] (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val) : R)) = 1 := by
  simpa using det_catalan_hankel_shift R k 0 (Nat.zero_le 1)

/-- Unit-exact shifted Catalan Hankel determinant `det[C_{i + j + 1}] = 1` over every `CommRing`. -/
theorem det_catalan_shifted_hankel (R : Type u) [CommRing R] (k : ℕ) :
    Matrix.det (Matrix.of fun i j : Fin k => (catalan (i.val + j.val + 1) : R)) = 1 :=
  det_catalan_hankel_shift R k 1 le_rfl

/-- Computable `Finset` of plane partitions inside an `a × b × c` box. -/
@[expose] def planePartitions (a b c : ℕ) : Finset (Fin a → Fin b → Fin (c + 1)) :=
  Finset.univ.filter fun π =>
    (∀ (i₁ i₂ : Fin a) (j : Fin b), i₁ ≤ i₂ → π i₂ j ≤ π i₁ j) ∧
    (∀ (i : Fin a) (j₁ j₂ : Fin b), j₁ ≤ j₂ → π i j₂ ≤ π i j₁)

private def rectDiagram (a b : ℕ) : YoungDiagram :=
  ofAntitone (antitone_const : Antitone fun _ : Fin a => b)

private theorem mem_rectDiagram_iff {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ rectDiagram a b ↔ c.fst < a ∧ c.snd < b := by
  unfold rectDiagram
  rw [mem_ofAntitone_iff]
  exact exists_prop

private theorem rowLen_rectDiagram (a b i : ℕ) :
    (rectDiagram a b).rowLen i = if i < a then b else 0 := by
  unfold rectDiagram
  by_cases hi : i < a
  · simp only [hi, ↓reduceIte]
    exact rowLen_ofAntitone (antitone_const : Antitone fun _ : Fin a => b) ⟨i, hi⟩
  · simp only [hi, ↓reduceIte]
    exact rowLen_ofAntitone_of_ge (antitone_const : Antitone fun _ : Fin a => b) (not_lt.mp hi)

private theorem colLen_rectDiagram (a b j : ℕ) :
    (rectDiagram a b).colLen j = if j < b then a else 0 := by
  unfold rectDiagram
  rw [colLen_ofAntitone_eq]
  by_cases hj : j < b
  · simp [hj]
  · simp [hj]

private theorem card_planePartitions_eq_card_ssyt (a b c : ℕ) :
    (planePartitions a b c).card = (boundedSSYTFinset (rectDiagram a b) (a + c)).card := by
  rw [card_boundedSSYTFinset_eq_card_finSSYT]
  let cellOf (i : Fin a) (j : Fin b) : YoungBox (rectDiagram a b) :=
    ⟨(i.rev.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨i.rev.isLt, j.rev.isLt⟩⟩
  let toSSYT (π : Fin a → Fin b → Fin (c + 1)) : YoungBox (rectDiagram a b) → Fin (a + c) :=
    fun cell =>
      have ⟨hi, hj⟩ := mem_rectDiagram_iff.mp cell.prop
      ⟨(π (⟨cell.val.fst, hi⟩ : Fin a).rev (⟨cell.val.snd, hj⟩ : Fin b).rev).val + cell.val.fst, by
        have := (π (⟨cell.val.fst, hi⟩ : Fin a).rev (⟨cell.val.snd, hj⟩ : Fin b).rev).isLt
        omega⟩
  refine Finset.card_bij (fun π _ => toSSYT π) ?_ ?_ ?_
  · intro π hπ
    have hdec1 := (Finset.mem_filter.mp hπ).right.left
    have hdec2 := (Finset.mem_filter.mp hπ).right.right
    have hπ_mono : ∀ (x y : YoungBox (rectDiagram a b)),
        x.val.fst ≤ y.val.fst → x.val.snd ≤ y.val.snd →
        have ⟨hxr, hxc⟩ := mem_rectDiagram_iff.mp x.prop
        have ⟨hyr, hyc⟩ := mem_rectDiagram_iff.mp y.prop
        (π (⟨x.val.fst, hxr⟩ : Fin a).rev (⟨x.val.snd, hxc⟩ : Fin b).rev).val ≤
          (π (⟨y.val.fst, hyr⟩ : Fin a).rev (⟨y.val.snd, hyc⟩ : Fin b).rev).val := by
      intro x y hr hc
      have ⟨hxr, hxc⟩ := mem_rectDiagram_iff.mp x.prop
      have ⟨hyr, hyc⟩ := mem_rectDiagram_iff.mp y.prop
      exact le_trans
        (hdec1 _ _ _ (Fin.rev_le_rev.mpr hr))
        (hdec2 _ _ _ (Fin.rev_le_rev.mpr hc))
    rw [mem_finSSYTFinset_iff]
    refine ⟨fun x y hr hc => ?_, fun x y hr hc => ?_⟩
    · have hle := hπ_mono x y hr.le hc
      change (π _ _).val + x.val.fst ≤ (π _ _).val + y.val.fst
      omega
    · have hle := hπ_mono x y hr.le hc.le
      change (π _ _).val + x.val.fst < (π _ _).val + y.val.fst
      omega
  · intro π₁ _ π₂ _ heq
    funext i j
    have hval := congrArg Fin.val (congrFun heq (cellOf i j))
    dsimp only [toSSYT, cellOf] at hval
    simp only [Fin.eta, Fin.rev_rev] at hval
    exact Fin.ext (by omega)
  · intro T hT
    have hTssyt := (mem_finSSYTFinset_iff T).mp hT
    have hrow := hTssyt.left
    have hcol := hTssyt.right
    have hle_row : ∀ (r : ℕ) (hr : r < a) (col : ℕ) (hcol_lt : col < b),
        (T ⟨(r, col), mem_rectDiagram_iff.mpr ⟨hr, hcol_lt⟩⟩).val ≤ r + c := by
      have hg : ∀ (d : ℕ) (r : ℕ) (hr : r < a), a - 1 - r = d →
          ∀ (col : ℕ) (hcol_lt : col < b),
            (T ⟨(r, col), mem_rectDiagram_iff.mpr ⟨hr, hcol_lt⟩⟩).val ≤ r + c := by
        intro d
        induction d with
        | zero =>
          intro r hr hd col hcol_lt
          have := (T ⟨(r, col), mem_rectDiagram_iff.mpr ⟨hr, hcol_lt⟩⟩).isLt
          omega
        | succ d ihd =>
          intro r hr hd col hcol_lt
          have hr1 : r + 1 < a := by omega
          have h1 := ihd (r + 1) hr1 (by omega) col hcol_lt
          have h2 : (T ⟨(r, col), mem_rectDiagram_iff.mpr ⟨hr, hcol_lt⟩⟩).val <
              (T ⟨(r + 1, col), mem_rectDiagram_iff.mpr ⟨hr1, hcol_lt⟩⟩).val :=
            hcol _ _ (Nat.lt_succ_self r) rfl
          omega
      exact fun r hr col hcol_lt => hg (a - 1 - r) r hr rfl col hcol_lt
    let π : Fin a → Fin b → Fin (c + 1) := fun i j =>
      ⟨(T (cellOf i j)).val - i.rev.val, by
        have h1 : (T (cellOf i j)).val ≤ i.rev.val + c :=
          hle_row i.rev.val i.rev.isLt j.rev.val j.rev.isLt
        omega⟩
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ j hi
      rcases eq_or_lt_of_le (Fin.rev_le_rev.mpr hi) with heq_r | hlt_r
      · rw [Fin.rev_inj.mp heq_r]
      · exact rel_of_adj_fin
          (R := fun r₁ r₂ : Fin a =>
            (T ⟨(r₁.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨r₁.isLt, j.rev.isLt⟩⟩).val - r₁.val ≤
            (T ⟨(r₂.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨r₂.isLt, j.rev.isLt⟩⟩).val - r₂.val)
          (fun _ _ h1 h2 => h1.trans h2)
          (fun r hr => by
            have h2 : (T ⟨(r.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨r.isLt, j.rev.isLt⟩⟩).val <
                (T ⟨(r.val + 1, j.rev.val), mem_rectDiagram_iff.mpr ⟨hr, j.rev.isLt⟩⟩).val :=
              hcol _ _ (Nat.lt_succ_self r.val) rfl
            have hge1 := finSSYT_row_le_val hTssyt
              ⟨(r.val, j.rev.val), mem_rectDiagram_iff.mpr ⟨r.isLt, j.rev.isLt⟩⟩
            dsimp only at h2 hge1 ⊢
            omega)
          hlt_r
    · intro i j₁ j₂ hj
      have h1 : (T (cellOf i j₂)).val ≤ (T (cellOf i j₁)).val :=
        hrow _ _ rfl (Fin.rev_le_rev.mpr hj)
      change (T (cellOf i j₂)).val - i.rev.val ≤ (T (cellOf i j₁)).val - i.rev.val
      omega
    · funext ⟨⟨r, col⟩, hrc⟩
      have ⟨hr, hcol_lt⟩ := mem_rectDiagram_iff.mp hrc
      apply Fin.ext
      dsimp only [toSSYT, π]
      have hcell : cellOf (⟨r, hr⟩ : Fin a).rev (⟨col, hcol_lt⟩ : Fin b).rev =
          ⟨(r, col), hrc⟩ := by
        apply Subtype.ext
        simp only [cellOf, Fin.rev_rev]
      rw [hcell]
      simp only [Fin.rev_rev]
      have hge := finSSYT_row_le_val hTssyt ⟨(r, col), hrc⟩
      dsimp only at hge
      omega

/-- **MacMahon's Plane-Partition Box Formula** (exact LGV determinant, cleared-denominator product,
divisibility, and `ℕ` quotient). -/
theorem card_planePartitions_macmahon (a b c : ℕ) :
    let num := ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 2)
    let den := ∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + 1)
    ((planePartitions a b c).card : ℤ) =
        Matrix.det (Matrix.of fun i j : Fin a =>
          if j.val ≤ b + i.val then ((b + c).choose (b + i.val - j.val) : ℤ) else 0) ∧
      (planePartitions a b c).card * den = num ∧
      den ∣ num ∧
      (planePartitions a b c).card = num / den := by
  intro num den
  -- Part 1: Determinant identity via transpose + Second Jacobi–Trudi at `X = 1`.
  have htrans : (planePartitions a b c).card = (planePartitions b a c).card := by
    refine Finset.card_bij (fun π _ j i => π i j)
      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j₁ j₂ i hj => (Finset.mem_filter.mp hπ).right.right i j₁ j₂ hj,
        fun j i₁ i₂ hi => (Finset.mem_filter.mp hπ).right.left i₁ i₂ j hi⟩)
      (fun _ _ _ _ h => funext fun i => funext fun j => congrFun (congrFun h j) i)
      (fun σ hσ => ⟨fun i j => σ j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ j hi => (Finset.mem_filter.mp hσ).right.right j i₁ i₂ hi,
        fun i j₁ j₂ hj => (Finset.mem_filter.mp hσ).right.left j₁ j₂ i hj⟩, rfl⟩)
  have hdet_eq : ((planePartitions a b c).card : ℤ) =
      Matrix.det (Matrix.of fun i j : Fin a =>
        if j.val ≤ b + i.val then ((b + c).choose (b + i.val - j.val) : ℤ) else 0) := by
    rw [htrans, card_planePartitions_eq_card_ssyt b a c]
    have hhm : (rectDiagram b a).rowLen 0 ≤ a := by
      rw [rowLen_rectDiagram]
      split_ifs <;> omega
    have hjt2 := schurPoly_eq_det_esymm ℤ (b + c) a (rectDiagram b a) hhm
    have hcol_rect : ∀ i : Fin a, (rectDiagram b a).colLen i.val = b := fun i => by
      simp only [colLen_rectDiagram, i.isLt, ↓reduceIte]
    simp_rw [hcol_rect] at hjt2
    let ev1 : MvPolynomial (Fin (b + c)) ℤ →+* ℤ := MvPolynomial.eval fun _ => (1 : ℤ)
    have hev := congrArg ev1 hjt2
    rw [RingHom.map_det] at hev
    have hlhs : ev1 (schurPoly ℤ (b + c) (rectDiagram b a)) =
        ((boundedSSYTFinset (rectDiagram b a) (b + c)).card : ℤ) :=
      map_schurPoly_of_map_X_eq_one ev1 (fun _ => MvPolynomial.eval_X _) _
    have helem1 : ∀ d : ℕ, ev1 (MvPolynomial.esymm (Fin (b + c)) ℤ d) = ((b + c).choose d : ℤ) :=
        fun d => by
      have hterm : ∀ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (b + c))),
          ev1 (∏ x ∈ S, MvPolynomial.X x) = 1 := fun S _ => by
        rw [map_prod]
        exact Finset.prod_eq_one fun i _ => MvPolynomial.eval_X _
      rw [MvPolynomial.esymm, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hlhs] at hev
    rw [hev, ← Matrix.det_transpose]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · exact helem1 _
    · exact map_zero _
  -- Part 2: Exact Weyl product `card * den = num`.
  have hmul_eq : (planePartitions a b c).card * den = num := by
    rw [card_planePartitions_eq_card_ssyt a b c]
    have hcol_le : (rectDiagram a b).colLen 0 ≤ a + c := by
      rw [colLen_rectDiagram]
      split_ifs <;> omega
    have hweyl := card_boundedSSYTFinset_mul_prod_diff (rectDiagram a b) hcol_le
    let fL (s t : Fin (a + c)) : ℕ := t.val - s.val
    let fR (s t : Fin (a + c)) : ℕ :=
      ((rectDiagram a b).rowLen s.val + (a + c - 1 - s.val)) -
        ((rectDiagram a b).rowLen t.val + (a + c - 1 - t.val))
    have hsplit : ∀ (f : Fin (a + c) → Fin (a + c) → ℕ),
        (∏ s : Fin (a + c), ∏ t ∈ Finset.Ioi s, f s t) =
          (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) *
          (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
            f s t) := fun f => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hsame_prod :
        (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
          fR s t) =
        (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)),
          fL s t) := by
      refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t ht => ?_
      have hstv : s.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp (Finset.mem_filter.mp ht).left)
      have hnot := (Finset.mem_filter.mp ht).right
      have hs := s.isLt
      have ht' := t.isLt
      by_cases h1 : s.val < a
      · have h2 : t.val < a := by omega
        simp only [fR, fL, rowLen_rectDiagram, h1, h2, ↓reduceIte]
        omega
      · have h2 : ¬ t.val < a := by omega
        simp only [fR, fL, rowLen_rectDiagram, h1, h2, ↓reduceIte]
        omega
    have hsame_pos : 0 < ∏ s : Fin (a + c),
        ∏ t ∈ (Finset.Ioi s).filter (fun t => ¬ (s.val < a ∧ a ≤ t.val)), fL s t :=
      Finset.prod_pos fun s _ => Finset.prod_pos fun t ht => by
        have hstv : s.val < t.val :=
          Fin.lt_def.mp (Finset.mem_Ioi.mp (Finset.mem_filter.mp ht).left)
        dsimp only [fL]
        omega
    have hcross_eq : (boundedSSYTFinset (rectDiagram a b) (a + c)).card *
        (∏ s : Fin (a + c), ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), fL s t) =
        ∏ s : Fin (a + c),
          ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), fR s t := by
      rw [hsplit fL, hsplit fR, hsame_prod, ← mul_assoc] at hweyl
      exact Nat.mul_right_cancel hsame_pos hweyl
    have hcross_reindex : ∀ (f : Fin (a + c) → Fin (a + c) → ℕ),
        (∏ s : Fin (a + c),
          ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) =
        ∏ i : Fin a, ∏ m : Fin c, f (Fin.castAdd c i.rev) (Fin.natAdd a m) := by
      intro f
      have h1 : (∏ s : Fin (a + c),
            ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t) =
          ∏ s ∈ Finset.univ.filter (fun s : Fin (a + c) => s.val < a),
            ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), f s t := by
        refine (Finset.prod_subset (Finset.filter_subset _ _) fun s _ hs => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hemp : (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun t _ h => hs h.left
        rw [hemp, Finset.prod_empty]
      rw [h1]
      refine (Finset.prod_bij (fun i _ => Fin.castAdd c i.rev)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.rev.isLt⟩)
        (fun _ _ _ _ h => Fin.rev_inj.mp (Fin.castAdd_injective a c h))
        (fun s hs => ⟨(⟨s.val, (Finset.mem_filter.mp hs).right⟩ : Fin a).rev, Finset.mem_univ _,
          by simp⟩)
        (fun i _ => Finset.prod_bij (fun m _ => Fin.natAdd a m)
          (fun m _ => Finset.mem_filter.mpr
            ⟨Finset.mem_Ioi.mpr (by
              change i.rev.val < a + m.val
              have := i.rev.isLt
              omega),
             i.rev.isLt, Nat.le_add_right a m.val⟩)
          (fun _ _ _ _ h => Fin.natAdd_injective c a h)
          (fun t ht => by
            have hta := (Finset.mem_filter.mp ht).right.right
            exact ⟨⟨t.val - a, by have := t.isLt; omega⟩, Finset.mem_univ _,
              Fin.ext (Nat.add_sub_of_le hta)⟩)
          (fun _ _ => rfl))).symm
    have hcross_L : (∏ s : Fin (a + c),
          ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), fL s t) =
        ∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1) := by
      rw [hcross_reindex fL]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
      dsimp only [fL]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev]
      omega
    have hcross_R : (∏ s : Fin (a + c),
          ∏ t ∈ (Finset.Ioi s).filter (fun t => s.val < a ∧ a ≤ t.val), fR s t) =
        ∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1) := by
      rw [hcross_reindex fR]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
      have hi_r : (Fin.castAdd c i.rev).val < a := i.rev.isLt
      have hnot_a : ¬ (Fin.natAdd a m).val < a := by
        simp only [Fin.val_natAdd]
        omega
      dsimp only [fR]
      simp only [rowLen_rectDiagram, hi_r, hnot_a, ↓reduceIte]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev]
      omega
    rw [hcross_L, hcross_R] at hcross_eq
    have htele : ∀ (k x : ℕ), (x + 1) * (∏ j : Fin k, (x + j.val + 2)) =
        (x + k + 1) * (∏ j : Fin k, (x + j.val + 1)) := by
      intro k
      induction k with
      | zero =>
        intro x
        simp
      | succ k' ihk =>
        intro x
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        calc (x + 1) * ((∏ j : Fin k', (x + j.val + 2)) * (x + k' + 2))
            = ((x + 1) * ∏ j : Fin k', (x + j.val + 2)) * (x + k' + 2) := by ring
          _ = ((x + k' + 1) * ∏ j : Fin k', (x + j.val + 1)) * (x + k' + 2) := by rw [ihk x]
          _ = (x + (k' + 1) + 1) * ((∏ j : Fin k', (x + j.val + 1)) * (x + k' + 1)) := by ring
    have hswap_prod : ∀ k : ℕ,
        (∏ i : Fin a, ∏ j : Fin b, ∏ m : Fin c, (i.val + j.val + m.val + k)) =
        ∏ i : Fin a, ∏ m : Fin c, ∏ j : Fin b, (i.val + m.val + j.val + k) := fun k =>
      Finset.prod_congr rfl fun i _ => by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun j _ => by omega
    have htele_prod :
        (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) * num =
        (∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1)) * den := by
      rw [show num = _ from hswap_prod 2, show den = _ from hswap_prod 1,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have h := htele b (i.val + m.val)
      rwa [show i.val + m.val + b + 1 = i.val + b + m.val + 1 by omega] at h
    have hL_pos : 0 < ∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1) :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.succ_pos _
    apply Nat.mul_left_cancel hL_pos
    calc (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) *
            ((boundedSSYTFinset (rectDiagram a b) (a + c)).card * den)
        = ((boundedSSYTFinset (rectDiagram a b) (a + c)).card *
            (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1))) * den := by ring
      _ = (∏ i : Fin a, ∏ m : Fin c, (i.val + b + m.val + 1)) * den := by rw [hcross_eq]
      _ = (∏ i : Fin a, ∏ m : Fin c, (i.val + m.val + 1)) * num := htele_prod.symm
  have hden_pos : 0 < den :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.succ_pos _
  refine ⟨hdet_eq, hmul_eq, ⟨(planePartitions a b c).card, by rw [← hmul_eq, mul_comm]⟩, ?_⟩
  rw [← hmul_eq, Nat.mul_div_cancel _ hden_pos]

end EnumerativeCorollaries

end Cslib.Combinatorics.LGV
