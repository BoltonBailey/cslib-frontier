/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Algebraic Infrastructure for Subfield-Evaluated Reed–Solomon Obstructions

Self-contained finite-field and characteristic-`p` linear algebra supporting the subfield
Reed–Solomon and small-characteristic multiplicity proximity-gap obstructions:
1. Exact `𝔽_p`-subspace counting (`gaussianBinom`, `card_submodules_finrank_eq`) and the strict
   lower bound `p ^ (s * (m - s)) < gaussianBinom p m s` (`pow_lt_gaussianBinom`).
2. `p`-linearized subspace polynomials (`pSubspacePoly_linearized`) and the `p`-Moore hyperplane
   spanning lemma (`exists_moore_linear_comb`) [Ore1933].
3. Sharp fiber cardinality bound `|Φ(S)| ≥ |S| - (q ^ (d - 1) - 1)` for the rational witness map
   `phiMap` (`card_image_phiMap_ge`).
4. Exact cardinality `p ^ (m - s)` of simultaneous `𝔽_q → 𝔽_p` trace-kernel intersections
   (`trace_surj_zmod_tuple`).

## Main definitions

* `Cslib.Code.Capacity.IsCorrelatedAgreeLe`: upper bound on maximum correlated agreement of two
  words with a code.
* `Cslib.Code.Capacity.gaussianBinom`: exact Gaussian binomial coefficient counting `s`-dimensional
  `𝔽_p`-subspaces of `𝔽_p ^ m`.
* `Cslib.Code.Capacity.pSubspacePoly`: monic vanishing polynomial `∏_{w ∈ W} (X - C w)`.
* `Cslib.Code.Capacity.phiMap`: rational witness map sending linearized coefficients to `𝔽_Q`.

## Main results

* `Cslib.Code.Capacity.card_linearIndependent_fin`,
  `Cslib.Code.Capacity.card_submodules_finrank_eq`, `Cslib.Code.Capacity.pow_lt_gaussianBinom`:
  exact `𝔽_p`-subspace counting and strict lower bound.
* `Cslib.Code.Capacity.pSubspacePoly_linearized`,
  `Cslib.Code.Capacity.submodule_eq_of_pSubspacePoly_eq`,
  `Cslib.Code.Capacity.exists_moore_linear_comb`: `p`-linearized polynomials and Moore span.
* `Cslib.Code.Capacity.card_image_phiMap_ge`: rational map fiber bound.
* `Cslib.Code.Capacity.trace_surj_zmod_tuple`: simultaneous trace-kernel cardinality `p ^ (m - s)`.

## References

* [O. Ore, *On a special class of polynomials*][Ore1933]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Finset Polynomial Module Cslib.Code

/-! ### Core Definitions -/

/-- Upper bound `b` on the maximum correlated agreement of `(u₀, u₁)` with a code `C`. -/
def IsCorrelatedAgreeLe {ι α : Type*} (C : Set (ι → α)) (u₀ u₁ : ι → α) (b : ℕ) : Prop :=
  ∀ (T : Finset ι) (v₀ v₁ : ι → α),
    v₀ ∈ C → v₁ ∈ C → (∀ i ∈ T, u₀ i = v₀ i ∧ u₁ i = v₁ i) → T.card ≤ b

/-- Exact Gaussian binomial coefficient `∏_{i < s} (p^m - p^i) / ∏_{i < s} (p^s - p^i)`. -/
def gaussianBinom (p m s : ℕ) : ℕ :=
  (∏ i ∈ Finset.range s, (p ^ m - p ^ i)) / (∏ i ∈ Finset.range s, (p ^ s - p ^ i))

/-- Monic vanishing polynomial `∏_{w ∈ W} (X - C w)` of a finite set `W ⊆ F`. -/
noncomputable def pSubspacePoly {F : Type*} [Field F] (W : Finset F) : F[X] :=
  ∏ w ∈ W, (X - C w)

/-- Rational witness map `Φ(n₁, ..., n_d) = -(1 + ∑_{j=1}^{d-1} n_j ω^j) / (∑_{j=1}^d n_j ω^{j-1})`
indexed on `Fin d → Fq` with `n ⟨j, _⟩` standing for `n_{j+1}`. -/
noncomputable def phiMap {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ] {d : ℕ}
    (ω : FQ) (n : Fin d → Fq) : FQ :=
  -(1 + ∑ j : Fin (d - 1), algebraMap Fq FQ (n ⟨j.val, by have := j.isLt; omega⟩) *
      ω ^ (j.val + 1)) /
    (∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val)

/-- Helper: a `p`-linearized polynomial `∑ t : Fin s, C (b t) * X ^ (p ^ t)` vanishing on at least
`p ^ s` distinct points is identically zero. -/
private theorem pLinearized_coeff_eq_zero_of_card_roots {p s : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] (b : Fin s → K) {α : Type*} [Fintype α]
    {g : α → K} (hg : Function.Injective g) (hcard : p ^ s ≤ Fintype.card α)
    (hzero : ∀ x, (∑ t : Fin s, C (b t) * X ^ (p ^ t.val)).eval (g x) = 0) (t : Fin s) :
    b t = 0 := by
  classical
  let P : K[X] := ∑ t : Fin s, C (b t) * X ^ (p ^ t.val)
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ p ^ (s - 1) :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))
    have hle := card_filter_eval_eq_zero_le hg hne
    rw [Finset.filter_eq_self.2 (fun x _ => hzero x), card_univ] at hle
    have hlt : p ^ (s - 1) < p ^ s :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by have := t.isLt; omega)
    omega
  have hct := congrArg (fun Q : K[X] => Q.coeff (p ^ t.val)) hP0
  simp only [P, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at hct
  rw [Finset.sum_eq_single t (fun j _ hne => ite_eq_right fun h =>
    hne (Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h.symm)))
    (fun h => absurd (mem_univ _) h)] at hct
  simpa using hct

/-! ### `𝔽_p`-Subspace Counting and Gaussian Binomial Lower Bound -/

section SubspaceCounting

/-- Cardinality of the complement of the span of `s` linearly independent vectors over `ZMod p`. -/
private theorem card_notMem_span_fin {p m s : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] (hm : finrank (ZMod p) E = m)
    {u : Fin s → E} (hu : LinearIndependent (ZMod p) u) :
    open scoped Classical in
    #{x : E | x ∉ Submodule.span (ZMod p) (Set.range u)} = p ^ m - p ^ s := by
  classical
  let W := Submodule.span (ZMod p) (Set.range u)
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset E)) (· ∈ W)
  rw [card_univ, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod p) (V := W),
    Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card, hm, finrank_span_eq_card hu,
    Fintype.card_fin] at htot
  exact Nat.eq_sub_of_add_eq' htot

/-- Number of ordered linearly independent `s`-tuples in an `m`-dimensional `ZMod p`-space. -/
theorem card_linearIndependent_fin {p m : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod p) E] [Finite E] (hm : finrank (ZMod p) E = m) (s : ℕ) :
    Nat.card {v : Fin s → E // LinearIndependent (ZMod p) v} =
      ∏ i ∈ Finset.range s, (p ^ m - p ^ i) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction s with
  | zero =>
    rw [Finset.prod_range_zero, Finset.filter_eq_self.2 (fun _ _ => linearIndependent_empty_type),
      Finset.card_univ, Fintype.card_unique]
  | succ s ih =>
    let T := univ.filter fun u : Fin s → E => LinearIndependent (ZMod p) u
    rw [Finset.prod_range_succ, ← ih,
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (s + 1) → E => Fin.init v) (t := T)
        fun v hv => mem_filter.2 ⟨mem_univ _, (linearIndependent_finSucc'.1 (mem_filter.1 hv).2).1⟩]
    have hfib (u : Fin s → E) (hu : u ∈ T) :
        #{v ∈ univ.filter (fun v : Fin (s + 1) → E => LinearIndependent (ZMod p) v) |
          Fin.init v = u} = p ^ m - p ^ s := by
      rw [← card_notMem_span_fin hm (mem_filter.1 hu).2]
      refine Finset.card_bij (fun v _ => v (Fin.last s))
        (fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv
          exact mem_filter.2 ⟨mem_univ _, hv.2 ▸ (linearIndependent_finSucc'.1 hv.1).2⟩)
        (fun v₁ h₁ v₂ h₂ h => by
          rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂,
            (mem_filter.1 h₁).2, (mem_filter.1 h₂).2, h])
        (fun x hx => ⟨Fin.snoc u x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
            linearIndependent_finSnoc.2 ⟨(mem_filter.1 hu).2, (mem_filter.1 hx).2⟩⟩,
            by simp⟩, by simp⟩)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Exact count of `s`-dimensional `ZMod p`-submodules of an `m`-dimensional `ZMod p`-space,
together with exact divisibility of the Gaussian binomial product. -/
theorem card_submodules_finrank_eq {p m : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod p) E] [Finite E] (hm : finrank (ZMod p) E = m) (s : ℕ) :
    (∏ i ∈ Finset.range s, (p ^ s - p ^ i)) *
        Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = s} =
      ∏ i ∈ Finset.range s, (p ^ m - p ^ i) ∧
    Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = s} = gaussianBinom p m s := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have hprod_pos : 0 < ∏ i ∈ Finset.range s, (p ^ s - p ^ i) :=
    Finset.prod_pos fun i hi => Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Finset.mem_range.1 hi))
  have hmul : (∏ i ∈ Finset.range s, (p ^ s - p ^ i)) *
      Nat.card {W : Submodule (ZMod p) E // finrank (ZMod p) W = s} =
      ∏ i ∈ Finset.range s, (p ^ m - p ^ i) := by
    let S := univ.filter fun W : Submodule (ZMod p) E => finrank (ZMod p) W = s
    rw [← card_linearIndependent_fin hm s, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm,
      Finset.card_eq_sum_card_fiberwise
        (f := fun v : Fin s → E => Submodule.span (ZMod p) (Set.range v)) (t := S)
        (fun v hv => mem_filter.2 ⟨mem_univ _,
          by rw [finrank_span_eq_card (mem_filter.1 hv).2, Fintype.card_fin]⟩)]
    have hfib (W : Submodule (ZMod p) E) (hW : W ∈ S) :
        #{v ∈ univ.filter (fun v : Fin s → E => LinearIndependent (ZMod p) v) |
          Submodule.span (ZMod p) (Set.range v) = W} = ∏ i ∈ Finset.range s, (p ^ s - p ^ i) := by
      have hWdim : finrank (ZMod p) W = s := (mem_filter.1 hW).2
      rw [← card_linearIndependent_fin hWdim s, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij
        (fun v hv i => ⟨v i, (mem_filter.1 hv).2 ▸ Submodule.subset_span ⟨i, rfl⟩⟩)
        (fun v hv => mem_filter.2 ⟨mem_univ _,
          LinearIndependent.of_comp W.subtype (mem_filter.1 (mem_filter.1 hv).1).2⟩)
        (fun _ _ _ _ heq => funext fun i => congrArg Subtype.val (congrFun heq i))
        (fun u hu => ?_)
      have hu_li : LinearIndependent (ZMod p) (fun i => (u i : E)) :=
        (mem_filter.1 hu).2.map' W.subtype W.ker_subtype
      have hspan : Submodule.span (ZMod p) (Set.range fun i => (u i : E)) = W :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ (u i).property)
          (by rw [finrank_span_eq_card hu_li, Fintype.card_fin, hWdim])
      exact ⟨fun i => (u i : E), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hu_li⟩, hspan⟩,
        funext fun _ => Subtype.ext rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  exact ⟨hmul, by rw [gaussianBinom, ← hmul, Nat.mul_div_cancel_left _ hprod_pos]⟩

/-- Strict lower bound `p ^ (s * (m - s)) < gaussianBinom p m s` for prime `p` and `1 ≤ s < m`. -/
theorem pow_lt_gaussianBinom {p m s : ℕ} [Fact p.Prime] (hs1 : 1 ≤ s) (hsm : s < m) :
    p ^ (s * (m - s)) < gaussianBinom p m s := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 := card_submodules_finrank_eq (p := p) (m := m) (E := Fin m → ZMod p)
    (Module.finrank_fin_fun (ZMod p)) s
  have hlt : ∏ i ∈ Finset.range s, (p ^ (m - s) * (p ^ s - p ^ i)) <
      ∏ i ∈ Finset.range s, (p ^ m - p ^ i) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i hi => Nat.mul_pos (pow_pos (by omega) _)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp1 (mem_range.1 hi))))
      (fun i hi => by
        have hi' := mem_range.1 hi
        rw [Nat.mul_sub, ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ m)]
        exact Nat.sub_lt_sub_left (Nat.pow_lt_pow_right hp1 (by omega))
          (Nat.pow_lt_pow_right hp1 (by omega)))
      (Finset.nonempty_range_iff.2 (by omega))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (m - s),
    ← h1.1, h1.2, mul_comm (∏ i ∈ Finset.range s, (p ^ s - p ^ i))] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

end SubspaceCounting

/-! ### `p`-Linearized Subspace Polynomials and `p`-Moore Hyperplane Span -/

section SubspacePolynomials

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- Characteristic-`p` subtraction identity `(a - b) ^ (p ^ k) = a ^ (p ^ k) - b ^ (p ^ k)`. -/
theorem sub_pow_prime_pow (k : ℕ) (a b : F) :
    (a - b) ^ (p ^ k) = a ^ (p ^ k) - b ^ (p ^ k) := by
  have h := add_pow_char_pow (a - b) b p k
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Fixed-point power identity for `ZMod p` scalars inside a characteristic-`p` field. -/
theorem zmod_cast_pow_prime_pow (c : ZMod p) (k : ℕ) :
    (ZMod.castHom (dvd_refl p) F c) ^ (p ^ k) = ZMod.castHom (dvd_refl p) F c := by
  rw [← map_pow]; congr 1
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

omit [Fact p.Prime] in
/-- Uniqueness of `ZMod p`-scalar multiplication in a characteristic-`p` field. -/
theorem zmod_smul_eq [Algebra (ZMod p) F] (c : ZMod p) (x : F) :
    c • x = ZMod.castHom (dvd_refl p) F c * x := by
  rw [Algebra.smul_def]
  have hhom : algebraMap (ZMod p) F = ZMod.castHom (dvd_refl p) F := Subsingleton.elim _ _
  rw [hhom]

/-- Polynomial identity `∏_{c : ZMod p} (X - C (c • β)) = X ^ p - C (β ^ (p - 1)) * X`. -/
private theorem prod_zmod_X_sub_smul [Algebra (ZMod p) F] (β : F) (hβ : β ≠ 0) :
    ∏ c : ZMod p, (X - C (c • β)) = X ^ p - C (β ^ (p - 1)) * X := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : (C (β ^ (p - 1)) * X : F[X]).degree < (X ^ p : F[X]).degree :=
    (degree_C_mul_X_le _).trans_lt (by rw [degree_X_pow]; exact_mod_cast hp2)
  rw [← Lagrange.nodal_eq]
  refine (ForMathlib.Lagrange.eq_nodal_of_monic (fun c₁ _ c₂ _ h => ?_)
    ((monic_X_pow p).sub_of_left hlt) ?_ fun c _ => ?_).symm
  · exact (smul_left_injective (ZMod p) hβ) h
  · rw [natDegree_sub_eq_left_of_natDegree_lt (natDegree_lt_natDegree (by simp [hβ]) hlt),
      natDegree_X_pow, card_univ, ZMod.card]
  · simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, zmod_smul_eq, mul_pow]
    have hcp : (ZMod.castHom (dvd_refl p) F c) ^ p = ZMod.castHom (dvd_refl p) F c := by
      simpa using zmod_cast_pow_prime_pow (F := F) c 1
    have hbp : β ^ (p - 1) * β = β ^ p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hcp]
    linear_combination -ZMod.castHom (dvd_refl p) F c * hbp

/-- Helper: `p`-linearized polynomial `L = ∑ j, C (a j) * X ^ (p ^ (s - j))` satisfies
`L(X - C y) = L(X) - C (L.eval y)` in characteristic `p`. -/
private theorem pLinearized_comp_X_sub_C {s : ℕ} (a : Fin (s + 1) → F) (y : F) :
    let L : F[X] := ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val))
    L.comp (X - C y) = L - C (L.eval y) := by
  intro L
  simp only [L, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := add_pow_char_pow (X - C y) (C y) p (s - j.val)
  rw [sub_add_cancel, ← map_pow] at h
  rw [eq_sub_of_add_eq h.symm, mul_sub, map_mul]

/-- Inductive step for `p`-linearized subspace polynomials: `L ^ p - C c * L` is again monic
`p`-linearized of degree `p ^ (s + 1)`. -/
private theorem pLinearized_step_form {s : ℕ} (a : Fin (s + 1) → F) (ha0 : a 0 = 1) (c : F) :
    let L : F[X] := ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val))
    ∃ b : Fin (s + 2) → F, b 0 = 1 ∧
      L ^ p - C c * L = ∑ j : Fin (s + 2), C (b j) * X ^ (p ^ (s + 1 - j.val)) := by
  intro L
  let b : Fin (s + 2) → F := fun j =>
    (if hj : j.val ≤ s then (a ⟨j.val, by omega⟩) ^ p else 0) -
    (if hj0 : 1 ≤ j.val then c * a ⟨j.val - 1, by omega⟩ else 0)
  refine ⟨b, by simp [b, ha0], ?_⟩
  simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [L, sum_pow_char, mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.not_succ_le_self, dite_false, map_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.le_of_lt_succ j.isLt, ↓reduceDIte]
    congr 3
    omega
  · simp only [L, Finset.mul_sum, ← mul_assoc, ← map_mul]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp

/-- Helper: decomposing `pSubspacePoly Wfin` into cosets of a hyperplane `W' ≤ W`. -/
private theorem pSubspacePoly_coset_step [Algebra (ZMod p) F] {s : ℕ}
    {W W' : Submodule (ZMod p) F} {Wfin W'fin : Finset F} {v : F} {a : Fin (s + 1) → F}
    (hWfin : ∀ x, x ∈ Wfin ↔ x ∈ W) (hW'fin : ∀ x, x ∈ W'fin ↔ x ∈ W')
    (hW'le : W' ≤ W) (hvW : v ∈ W) (hv_not : v ∉ W')
    (hspan : ∀ x ∈ W, ∃ (c : ZMod p) (w : F), w ∈ W' ∧ x = c • v + w)
    (hL' : pSubspacePoly W'fin = ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val))) :
    let β := (pSubspacePoly W'fin).eval v
    pSubspacePoly Wfin = (pSubspacePoly W'fin) ^ p - C (β ^ (p - 1)) * pSubspacePoly W'fin := by
  classical
  intro β
  have hβ : β ≠ 0 := by
    simp only [β, pSubspacePoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 fun h => hv_not (h ▸ (hW'fin w).1 hw)
  have hdecomp : Wfin = (univ : Finset (ZMod p)).biUnion fun c => W'fin.image (c • v + ·) := by
    ext x
    simp only [hWfin, mem_biUnion, mem_univ, true_and, mem_image, hW'fin]
    exact ⟨fun hx => let ⟨c, w, hw, h⟩ := hspan x hx; ⟨c, w, hw, h.symm⟩,
      fun ⟨c, w, hw, h⟩ => h ▸ W.add_mem (W.smul_mem c hvW) (hW'le hw)⟩
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (ZMod p)) : Set (ZMod p))
      (fun c => W'fin.image (c • v + ·)) := fun c₁ _ c₂ _ hne =>
    Finset.disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 h1
      obtain ⟨w₂, hw₂, heq⟩ := mem_image.1 h2
      have hmem : (c₁ - c₂) • v ∈ W' := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add.2
          (by rw [← heq, add_comm] : c₁ • v + w₁ = w₂ + c₂ • v)]
        exact W'.sub_mem ((hW'fin w₂).1 hw₂) ((hW'fin w₁).1 hw₁)
      exact hv_not (by simpa [smul_smul, sub_ne_zero.2 hne] using W'.smul_mem (c₁ - c₂)⁻¹ hmem)
  rw [pSubspacePoly, hdecomp, Finset.prod_biUnion hdisj]
  have hterm (c : ZMod p) :
      ∏ w ∈ W'fin.image (c • v + ·), (X - C w) = pSubspacePoly W'fin - C (c • β) := by
    rw [Finset.prod_image (fun _ _ _ _ h => add_left_cancel h),
      show ∏ w ∈ W'fin, (X - C (c • v + w)) = (pSubspacePoly W'fin).comp (X - C (c • v)) by
        simp only [pSubspacePoly, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp, map_add, sub_add_eq_sub_sub],
      hL', pLinearized_comp_X_sub_C]
    congr 2
    simp only [β, hL', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zmod_smul_eq, mul_pow, Finset.mul_sum,
      zmod_cast_pow_prime_pow]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [hterm]
  simpa only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.X_comp, Polynomial.C_comp] using
    congrArg (fun P : F[X] => P.comp (pSubspacePoly W'fin)) (prod_zmod_X_sub_smul β hβ)

/-- Helper: inductive existence of monic `p`-linearized representation of `pSubspacePoly Wfin`. -/
private theorem pSubspacePoly_linearized_aux [Algebra (ZMod p) F] :
    ∀ (s : ℕ) (W : Submodule (ZMod p) F) (Wfin : Finset F),
      (∀ x, x ∈ Wfin ↔ x ∈ W) → finrank (ZMod p) W = s →
      ∃ a : Fin (s + 1) → F, a 0 = 1 ∧
        pSubspacePoly Wfin = ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val)) := by
  classical
  intro s
  induction s with
  | zero =>
    intro W Wfin hWfin hdim
    have : Finite W :=
      Finite.of_injective (fun x : W => (⟨x.val, (hWfin x.val).2 x.property⟩ : ↥Wfin))
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥Wfin → F) h))
    have : FiniteDimensional (ZMod p) W := Module.Finite.of_finite
    have hW0 : Wfin = {0} := by ext x; simp [hWfin, Submodule.finrank_eq_zero.1 hdim]
    exact ⟨fun _ => 1, rfl, by simp [pSubspacePoly, hW0]⟩
  | succ s ih =>
    intro W Wfin hWfin hdim
    have : FiniteDimensional (ZMod p) W :=
      Module.finite_of_finrank_pos (by omega : 0 < finrank (ZMod p) W)
    let b : Basis (Fin (s + 1)) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hdim
    let w : Fin s → F := Fin.init fun i : Fin (s + 1) => (b i : F)
    let W' : Submodule (ZMod p) F := Submodule.span (ZMod p) (Set.range w)
    have hli : LinearIndependent (ZMod p) fun i : Fin (s + 1) => (b i : F) :=
      b.linearIndependent.map' W.subtype W.ker_subtype
    obtain ⟨hw_li, hv_not⟩ := linearIndependent_finSucc'.1 hli
    have hW'le : W' ≤ W := Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ (b i.castSucc).property
    have hW'fin (x : F) : x ∈ Wfin.filter (· ∈ W') ↔ x ∈ W' := by
      simp only [mem_filter, hWfin]
      exact and_iff_right_of_imp fun h => hW'le h
    obtain ⟨a, ha0, hL'⟩ := ih W' (Wfin.filter (· ∈ W')) hW'fin
      (by rw [finrank_span_eq_card hw_li, Fintype.card_fin])
    have hspan (x : F) (hx : x ∈ W) :
        ∃ (c : ZMod p) (w₀ : F), w₀ ∈ W' ∧ x = c • (b (Fin.last s) : F) + w₀ :=
      ⟨b.repr ⟨x, hx⟩ (Fin.last s), ∑ i : Fin s, b.repr ⟨x, hx⟩ i.castSucc • w i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), by
          simpa only [w, Fin.init, Fin.sum_univ_castSucc, Submodule.coe_add, Submodule.coe_sum,
            Submodule.coe_smul_of_tower, add_comm] using
            (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm⟩
    obtain ⟨b', hb'0, hb'eq⟩ :=
      pLinearized_step_form a ha0
        (((pSubspacePoly (Wfin.filter (· ∈ W'))).eval (b (Fin.last s) : F)) ^ (p - 1))
    exact ⟨b', hb'0, by
      rw [pSubspacePoly_coset_step hWfin hW'fin hW'le (b (Fin.last s)).property
        hv_not hspan hL',
        ← hb'eq, ← hL']⟩

/-- **Subspace Polynomial Theorem:** For every `s`-dimensional `ZMod p`-submodule `W ≤ F` (with
`Wfin` its finset of elements), `pSubspacePoly Wfin` is a monic `p`-linearized polynomial
`∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j))` with `a 0 = 1` and `a (Fin.last s) ≠ 0`
[Ore1933]. -/
theorem pSubspacePoly_linearized [Algebra (ZMod p) F] {s : ℕ} (W : Submodule (ZMod p) F)
    (Wfin : Finset F) (hWfin : ∀ x, x ∈ Wfin ↔ x ∈ W) (hdim : finrank (ZMod p) W = s) :
    ∃ a : Fin (s + 1) → F, a 0 = 1 ∧ a (Fin.last s) ≠ 0 ∧
      pSubspacePoly Wfin = ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val)) := by
  classical
  obtain ⟨a, ha0, hpoly⟩ := pSubspacePoly_linearized_aux s W Wfin hWfin hdim
  refine ⟨a, ha0, ?_, hpoly⟩
  have hcoeff1 : (pSubspacePoly Wfin).coeff 1 = a (Fin.last s) := by
    rw [hpoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last s)]
    · simp
    · intro j _ hne
      have hlt : j.val < s := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hne (Fin.ext h)
      have hgt : 1 < p ^ (s - j.val) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
      simp [Nat.ne_of_lt hgt]
    · exact fun h => absurd (mem_univ _) h
  rw [← hcoeff1, pSubspacePoly, ← Finset.mul_prod_erase Wfin _ ((hWfin 0).2 W.zero_mem),
    map_zero, sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun w hw => by
    simp [neg_ne_zero.2 (Finset.ne_of_mem_erase hw)]

/-- Injectivity of the subspace-polynomial map: two subspaces with the same vanishing polynomial
are equal. -/
theorem submodule_eq_of_pSubspacePoly_eq {R : Type*} [Ring R] [Module R F]
    {W₁ W₂ : Submodule R F} {W₁f W₂f : Finset F}
    (h1 : ∀ x, x ∈ W₁f ↔ x ∈ W₁) (h2 : ∀ x, x ∈ W₂f ↔ x ∈ W₂)
    (heq : pSubspacePoly W₁f = pSubspacePoly W₂f) : W₁ = W₂ := by
  ext x
  rw [← h1 x, ← h2 x]
  have hr (S : Finset F) : x ∈ S ↔ (pSubspacePoly S).eval x = 0 := by
    simp [pSubspacePoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  rw [hr W₁f, hr W₂f, heq]

/-- Helper: `p`-Moore row vectors `t ↦ (i ↦ (w i) ^ (p ^ t))` are `K`-linearly independent for any
`ZMod p`-linearly independent tuple `w : Fin s → K`. -/
private theorem moore_rows_linearIndependent {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    {s : ℕ} (w : Fin s → K) (hw : LinearIndependent (ZMod p) w) :
    LinearIndependent K (fun t : Fin s => fun i : Fin s => (w i) ^ (p ^ t.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb
  refine pLinearized_coeff_eq_zero_of_card_roots (p := p) b
    (g := fun c : Fin s → ZMod p => ∑ i, c i • w i)
    (fun c₁ c₂ h => funext fun i => sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hw) (c₁ - c₂)
      (by simp [sub_smul, sub_eq_zero.2 h]) i))
    (by simp [ZMod.card]) fun c => ?_
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, sum_pow_char_pow, zmod_smul_eq, mul_pow,
    zmod_cast_pow_prime_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hbi : ∑ t : Fin s, b t * (w i) ^ (p ^ t.val) = 0 := by
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hb i
  rw [Finset.sum_congr rfl fun t _ => mul_left_comm (b t) _ _, ← Finset.mul_sum, hbi, mul_zero]

/-- **Moore Hyperplane Span:** If `w : Fin s → K` is `ZMod p`-linearly independent (`CharP K p`) and
`a : Fin (s + 1) → K` satisfies `a 0 = 1` and `∑ r, a r * (w i) ^ (p ^ (s - r)) = 0` for all `i`,
then every `γ : Fin (s + 1) → K` with `∑ r, a r * γ r = 0` is a `K`-linear combination of the `s`
Moore vectors [Ore1933]. -/
theorem exists_moore_linear_comb {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] {s : ℕ}
    (w : Fin s → K) (hw : LinearIndependent (ZMod p) w)
    (a : Fin (s + 1) → K) (ha0 : a 0 = 1)
    (hroot : ∀ i : Fin s, ∑ r : Fin (s + 1), a r * (w i) ^ (p ^ (s - r.val)) = 0)
    (γ : Fin (s + 1) → K) (hγ : ∑ r : Fin (s + 1), a r * γ r = 0) :
    ∃ lam : Fin s → K, ∀ r : Fin (s + 1), γ r = ∑ i : Fin s, lam i * (w i) ^ (p ^ (s - r.val)) := by
  classical
  let v : Fin s → (Fin (s + 1) → K) := fun i r => (w i) ^ (p ^ (s - r.val))
  have hv_li : LinearIndependent K v := by
    let f : (Fin s → K) →ₗ[K] (Fin s → K) :=
      LinearMap.pi fun i => ∑ t : Fin s, (w i) ^ (p ^ t.val) • LinearMap.proj t
    have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 <|
      (injective_iff_map_eq_zero f).2 fun b hb => funext <|
        (Fintype.linearIndependent_iff.1 (moore_rows_linearIndependent (p := p) w hw)) b
          (funext fun i => by simpa [f, Finset.sum_apply, mul_comm] using congrFun hb i)
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i₀
    obtain ⟨b, hb⟩ := hfsurj (Pi.single i₀ 1)
    have h0 (t : Fin s) : ∑ i : Fin s, lam i * (w i) ^ (p ^ t.val) = 0 := by
      simpa [v, Finset.sum_apply, smul_eq_mul, show s - (s - t.val) = t.val by omega] using
        congrFun hlam ⟨s - t.val, by omega⟩
    calc lam i₀ = ∑ i : Fin s, lam i * f b i := by simp [hb, Pi.single_apply]
      _ = ∑ t : Fin s, b t * ∑ i : Fin s, lam i * (w i) ^ (p ^ t.val) := by
          simp only [f, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [h0]
  let φ : (Fin (s + 1) → K) →ₗ[K] K := ∑ r : Fin (s + 1), a r • LinearMap.proj r
  have hsurj : Function.Surjective φ := fun c => ⟨Pi.single 0 c, by
    simp [φ, Pi.single_apply, ha0]⟩
  have heq : Submodule.span K (Set.range v) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ by simpa [φ] using hroot i)
      (by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
          Module.finrank_self] at hrn
        rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        omega)
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (heq ▸ LinearMap.mem_ker.2 (by simpa [φ] using hγ))
  exact ⟨lam, fun r => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] using (congrFun hlam r).symm⟩

end SubspacePolynomials

/-! ### Rational Map Fiber Bound -/

section FiberBound

variable {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ]

/-- Helper: algebraic identity `(ω + z) * B(ω) = n_d ω^d - 1` for `z = phiMap ω n`. -/
private theorem phiMap_mul_rel {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    {n : Fin d → Fq} (hn : n ⟨d - 1, by omega⟩ ≠ 0) {z : FQ} (hz : phiMap ω n = z) :
    (ω + z) * (∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val) =
      algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * ω ^ d - 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hB : ∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val ≠ 0 := fun h0 =>
    hn ((Fintype.linearIndependent_iff.1 b.linearIndependent) n
      (by simpa only [Algebra.smul_def, hb] using h0) (Fin.last d'))
  have hA : 1 + ∑ j : Fin d', algebraMap Fq FQ (n j.castSucc) * ω ^ (j.val + 1) =
      -(z * ∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val) := by
    rw [← hz, phiMap, div_mul_cancel₀ _ hB, neg_neg]
    rfl
  have hsplit : ω * (∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val) =
      (∑ j : Fin d', algebraMap Fq FQ (n j.castSucc) * ω ^ (j.val + 1)) +
        algebraMap Fq FQ (n ⟨d' + 1 - 1, by omega⟩) * ω ^ (d' + 1) := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_left_comm ω, ← pow_succ']
    rfl
  linear_combination hsplit + hA

/-- Helper: extracting the top `ω ^ (d - 1)` coordinate of `∑ j, n_j ω^j`. -/
private theorem phiMap_top_coord {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) (n : Fin d → Fq) :
    b.coord ⟨d - 1, by omega⟩ (∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val) =
      n ⟨d - 1, by omega⟩ := by
  have h : ∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val = ∑ j : Fin d, n j • b j := by
    simp only [Algebra.smul_def, hb]
  rw [h, map_sum]
  simp [b.coord_apply, Finsupp.single_apply]

/-- Helper: fiberwise image lower bound when fibers outside `B` have size `≤ 1` and fibers in `B`
have size `≤ k + 1`. -/
private theorem card_le_card_image_add_of_fiber_le {α β : Type*} [DecidableEq β]
    {S : Finset α} {f : α → β} {B : Finset β} {k : ℕ}
    (hbad : ∀ z ∈ B, (S.filter fun x => f x = z).card ≤ k + 1)
    (hgood : ∀ z ∈ S.image f, z ∉ B → (S.filter fun x => f x = z).card ≤ 1) :
    S.card ≤ (S.image f).card + B.card * k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    fun _ hx => mem_image_of_mem _ hx]
  calc ∑ z ∈ S.image f, (S.filter fun x => f x = z).card
      ≤ ∑ z ∈ S.image f, (1 + if z ∈ B then k else 0) :=
        Finset.sum_le_sum fun z hz => by
          split_ifs with hB
          · exact (hbad z hB).trans (by omega)
          · exact (hgood z hz hB).trans (by omega)
    _ = (S.image f).card + ((S.image f).filter (· ∈ B)).card * k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ ≤ (S.image f).card + B.card * k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right k
          (Finset.card_le_card fun _ hx => (mem_filter.1 hx).2)) _

/-- Helper: universal per-fiber bound for `phiMap ω` away from the pole `-ω`. -/
private theorem phiMap_fiber_le [Fintype Fq] [DecidableEq FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0)
    {z : FQ} (hz : z ≠ -ω) :
    open scoped Classical in
    (S.filter fun n => phiMap ω n = z).card ≤
      if b.coord ⟨d - 1, by omega⟩ (ω + z)⁻¹ = 0 ∧
         b.coord ⟨d - 1, by omega⟩ (ω ^ d * (ω + z)⁻¹) = 1 then
        Fintype.card Fq - 1
      else 1 := by
  classical
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  let y := (ω + z)⁻¹
  have hωz : ω + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
  have hB_eq (n : Fin d → Fq) (hn : n ∈ S.filter fun n => phiMap ω n = z) :
      ∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val =
        algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * (ω ^ d * y) - y := by
    have hrel := phiMap_mul_rel hd ω b hb (hS n (mem_filter.1 hn).1) (mem_filter.1 hn).2
    refine mul_left_cancel₀ hωz (hrel.trans ?_)
    linear_combination (1 - algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * ω ^ d) * mul_inv_cancel₀ hωz
  have hnd_eq (n : Fin d → Fq) (hn : n ∈ S.filter fun n => phiMap ω n = z) :
      n ⟨d - 1, by omega⟩ * (1 - ℓ (ω ^ d * y)) = -ℓ y := by
    have hl := congrArg ℓ (hB_eq n hn)
    rw [phiMap_top_coord hd ω b hb, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul] at hl
    linear_combination hl
  have hinj_last : Set.InjOn (fun n : Fin d → Fq => n ⟨d - 1, by omega⟩)
      (S.filter fun n => phiMap ω n = z) := fun n₁ hn₁ n₂ hn₂ hlast =>
    b.equivFun.symm.injective <| by
      simp only [Basis.equivFun_symm_apply, Algebra.smul_def, hb]
      rw [hB_eq n₁ hn₁, hB_eq n₂ hn₂, show n₁ ⟨d - 1, by omega⟩ = n₂ ⟨d - 1, by omega⟩ from hlast]
  split_ifs with hy
  · refine (Finset.card_le_card_of_injOn (fun n => n ⟨d - 1, by omega⟩) (t := univ.erase 0)
      (fun n hn => mem_erase.2 ⟨hS n (mem_filter.1 hn).1, mem_univ _⟩) hinj_last).trans_eq ?_
    rw [card_erase_of_mem (mem_univ _), card_univ]
  · refine Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ => ?_
    by_cases hden : 1 - ℓ (ω ^ d * y) = 0
    · exact absurd ⟨show ℓ y = 0 from neg_eq_zero.1 (by simpa [hden] using (hnd_eq n₁ hn₁).symm),
        (sub_eq_zero.1 hden).symm⟩ hy
    · exact hinj_last hn₁ hn₂ (mul_right_cancel₀ hden ((hnd_eq n₁ hn₁).trans (hnd_eq n₂ hn₂).symm))

/-- Helper: fibers of `phiMap ω` when `ω ^ d ∈ range (algebraMap Fq FQ)`. -/
private theorem card_image_phiMap_ge_of_mem_range [Fintype Fq] [DecidableEq FQ] {d : ℕ}
    (hd : 2 ≤ d) (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    {c : Fq} (hωd : ω ^ d = algebraMap Fq FQ c)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) := by
  classical
  have hfib_neg : (S.filter fun n => phiMap ω n = -ω).card ≤ Fintype.card Fq ^ (d - 1) := by
    have hinj : Set.InjOn (fun (n : Fin d → Fq) (j : Fin (d - 1)) => n ⟨j.val, by omega⟩)
        (S.filter fun n => phiMap ω n = -ω) := fun n₁ hn₁ n₂ hn₂ heq => by
      have hc (n : Fin d → Fq) (hn : n ∈ S.filter fun n => phiMap ω n = -ω) :
          n ⟨d - 1, by omega⟩ * c = 1 := by
        have hrel := phiMap_mul_rel hd ω b hb (hS n (mem_filter.1 hn).1) (mem_filter.1 hn).2
        rw [add_neg_cancel, zero_mul, hωd, ← map_mul] at hrel
        exact (algebraMap Fq FQ).injective (by rw [map_one]; linear_combination -hrel)
      funext j
      by_cases hj : j.val < d - 1
      · exact congrFun heq ⟨j.val, hj⟩
      · rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by simp; omega)]
        exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hc n₁ hn₁))
          ((hc n₁ hn₁).trans (hc n₂ hn₂).symm)
    exact (Finset.card_le_card_of_injOn _ (t := univ) (fun _ _ => mem_univ _) hinj).trans_eq
      (by rw [card_univ, Fintype.card_pi_const])
  simpa only [card_singleton, one_mul] using
    card_le_card_image_add_of_fiber_le (f := phiMap ω) (B := {-ω})
      (k := Fintype.card Fq ^ (d - 1) - 1)
      (fun z hz => by
        rw [mem_singleton.1 hz]
        have := Nat.one_le_pow (d - 1) (Fintype.card Fq) Fintype.card_pos
        omega)
      (fun z _ hz => by
        have hfb := phiMap_fiber_le hd ω b hb S hS (by simpa using hz)
        rwa [ite_eq_right fun ⟨h0, h1⟩ => zero_ne_one <| by
          simpa only [hωd, ← Algebra.smul_def, map_smul, h0, smul_zero] using h1] at hfb)

/-- Helper: cardinality bound `|Y_bad| ≤ q ^ (d - 2)` when `ω ^ d ∉ Fq`. -/
private theorem phiMap_bad_y_card_le [Fintype Fq] [Fintype FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hωd : ∀ c : Fq, ω ^ d ≠ algebraMap Fq FQ c) :
    open scoped Classical in
    let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
    #{y : FQ | ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1} ≤ Fintype.card Fq ^ (d - 2) := by
  classical
  intro ℓ
  let ψ : FQ →ₗ[Fq] Fq × Fq := ℓ.prod (ℓ.comp (LinearMap.mulLeft Fq (ω ^ d)))
  have hsurj : Function.Surjective ψ :=
    LinearMap.dualMap_injective_iff.1 <| (injective_iff_map_eq_zero _).2 fun φ hφ => by
    have hφ_eq (p : Fq × Fq) : φ p = p.1 * φ (1, 0) + p.2 * φ (0, 1) := by
      conv_lhs => rw [show p = p.1 • (1, 0) + p.2 • (0, 1) by ext <;> simp]
      simp only [map_add, map_smul, smul_eq_mul]
    let ξ : FQ := algebraMap Fq FQ (φ (1, 0)) + algebraMap Fq FQ (φ (0, 1)) * ω ^ d
    have hξ0 : ξ = 0 := by
      by_contra hξ
      have h0 : φ (ψ (ξ⁻¹ * b ⟨d - 1, by omega⟩)) = 0 := LinearMap.congr_fun hφ _
      have hmul : ξ * (ξ⁻¹ * b ⟨d - 1, by omega⟩) =
          φ (1, 0) • (ξ⁻¹ * b ⟨d - 1, by omega⟩) +
            φ (0, 1) • (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩)) := by
        simp only [ξ, Algebra.smul_def]
        ring
      have h1 : ℓ (ξ * (ξ⁻¹ * b ⟨d - 1, by omega⟩)) = φ (ψ (ξ⁻¹ * b ⟨d - 1, by omega⟩)) := by
        rw [hmul, map_add, map_smul, map_smul, hφ_eq (ψ _)]
        change φ (1, 0) * ℓ (ξ⁻¹ * b ⟨d - 1, by omega⟩) +
            φ (0, 1) * ℓ (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩)) =
          ℓ (ξ⁻¹ * b ⟨d - 1, by omega⟩) * φ (1, 0) +
            ℓ (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩)) * φ (0, 1)
        ring
      rw [← mul_assoc, mul_inv_cancel₀ hξ, one_mul, h0] at h1
      simp [ℓ] at h1
    have hc2 : φ (0, 1) = 0 := by
      by_contra hc2
      have hc2' : algebraMap Fq FQ (φ (0, 1)) ≠ 0 := (_root_.map_ne_zero (algebraMap Fq FQ)).2 hc2
      exact hωd (-(φ (1, 0) / φ (0, 1))) (mul_left_cancel₀ hc2' (by
        rw [map_neg, map_div₀, mul_neg, mul_div_cancel₀ _ hc2']
        linear_combination hξ0))
    have hc1 : φ (1, 0) = 0 := (algebraMap Fq FQ).injective (by simpa [ξ, hc2] using hξ0)
    exact LinearMap.ext fun q => by rw [hφ_eq, hc1, hc2]; simp
  obtain ⟨y₀, hy₀⟩ := hsurj (0, 1)
  refine (Finset.card_le_card_of_injOn (· - y₀) (t := univ.filter (· ∈ LinearMap.ker ψ))
    (fun y hy => mem_filter.2 ⟨mem_univ _, LinearMap.mem_ker.2 <| by
      rw [map_sub, hy₀, sub_eq_zero]
      exact Prod.ext (mem_filter.1 hy).2.1 (mem_filter.1 hy).2.2⟩)
    sub_left_injective.injOn).trans_eq ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_eq_card_basis b,
    Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at hrn
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := Fq),
    show finrank Fq (LinearMap.ker ψ) = d - 2 by omega]

/-- Helper: fibers of `phiMap ω` when `ω ^ d ∉ range (algebraMap Fq FQ)`. -/
private theorem card_image_phiMap_ge_of_not_mem_range [Fintype Fq] [DecidableEq FQ] {d : ℕ}
    (hd : 2 ≤ d) (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (hωd : ∀ c : Fq, ω ^ d ≠ algebraMap Fq FQ c)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) := by
  classical
  have : Fintype FQ := Fintype.ofEquiv (Fin d → Fq) b.equivFun.symm
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  have hneg_empty (z : FQ) (hz : z ∈ S.image (phiMap ω)) : z ≠ -ω := fun h => by
    obtain ⟨n, hnS, hnz⟩ := mem_image.1 hz
    have hrel := phiMap_mul_rel hd ω b hb (hS n hnS) (hnz.trans h)
    rw [add_neg_cancel, zero_mul] at hrel
    exact hωd (n ⟨d - 1, by omega⟩)⁻¹ (mul_left_cancel₀
      ((_root_.map_ne_zero (algebraMap Fq FQ)).2 (hS n hnS)) (by
        rw [← map_mul, mul_inv_cancel₀ (hS n hnS), map_one]
        linear_combination -hrel))
  let Zbad : Finset FQ :=
    (S.image (phiMap ω)).filter fun z => ℓ (ω + z)⁻¹ = 0 ∧ ℓ (ω ^ d * (ω + z)⁻¹) = 1
  have hZbad_card : Zbad.card ≤ Fintype.card Fq ^ (d - 2) :=
    (Finset.card_le_card_of_injOn (fun z => (ω + z)⁻¹)
      (t := univ.filter fun y : FQ => ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1)
      (fun _ hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩)
      fun _ _ _ _ h => add_left_cancel (inv_injective h)).trans (phiMap_bad_y_card_le hd ω b hωd)
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hsum : S.card ≤ (S.image (phiMap ω)).card + Zbad.card * (Fintype.card Fq - 2) :=
    card_le_card_image_add_of_fiber_le (f := phiMap ω) (B := Zbad) (k := Fintype.card Fq - 2)
      (fun z hz => by
        have hfb := phiMap_fiber_le hd ω b hb S hS (hneg_empty z (mem_filter.1 hz).1)
        split_ifs at hfb <;> omega)
      (fun z hz hnot => by
        have hfb := phiMap_fiber_le hd ω b hb S hS (hneg_empty z hz)
        rwa [ite_eq_right fun h => hnot (mem_filter.2 ⟨hz, h⟩)] at hfb)
  refine hsum.trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hZbad_card).trans ?_) _)
  have := Nat.one_le_pow (d - 2) (Fintype.card Fq) Fintype.card_pos
  rw [Nat.mul_sub, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
  omega

/-- **Rational Map Fiber Bound:** for any subset `S ⊆ 𝔽_q^{d-1} × 𝔽_q^*`,
`|Φ(S)| ≥ |S| - (q ^ (d - 1) - 1)`. -/
theorem card_image_phiMap_ge [Fintype Fq] [DecidableEq FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) :=
  (em (∃ c : Fq, ω ^ d = algebraMap Fq FQ c)).elim
    (fun ⟨_, hc⟩ => card_image_phiMap_ge_of_mem_range hd ω b hb hc S hS)
    (fun h => card_image_phiMap_ge_of_not_mem_range hd ω b hb (not_exists.1 h) S hS)

end FiberBound

/-! ### Finite-Field Trace Surjectivity -/

section TraceKernel

variable {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper: trace `Tr(x) = ∑_{e < m} x ^ (p ^ e)` is not identically zero on `Fq`. -/
private theorem trace_exists_ne_zero (hcardq : Fintype.card Fq = p ^ m) (hm1 : 1 ≤ m) :
    ∃ y : Fq, ∑ e ∈ Finset.range m, y ^ (p ^ e) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact one_ne_zero <| pLinearized_coeff_eq_zero_of_card_roots (p := p) (fun _ : Fin m => (1 : Fq))
    Function.injective_id hcardq.symm.le (fun x => by
      simpa only [id, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_mul,
        Fin.sum_univ_eq_sum_range (fun e => x ^ p ^ e)] using hall x)
    ⟨0, hm1⟩

/-- Helper: trace `Tr : Fq → Fq` takes values in the prime subfield `ZMod p` and is
`ZMod p`-linear. -/
private theorem trace_linearMap_zmod [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) :
    let Tr : Fq → Fq := fun x => ∑ e ∈ Finset.range m, x ^ (p ^ e)
    ∃ trZ : Fq →ₗ[ZMod p] ZMod p, ∀ x : Fq, ZMod.castHom (dvd_refl p) Fq (trZ x) = Tr x := by
  classical
  intro Tr
  have hTr_fp (x : Fq) : (Tr x) ^ p = Tr x := by
    simp only [Tr, sum_pow_char, ← pow_mul, ← pow_succ]
    have h1 := Finset.sum_range_succ' (fun e => x ^ p ^ e) m
    have h2 := Finset.sum_range_succ (fun e => x ^ p ^ e) m
    rw [pow_zero, pow_one] at h1
    rw [← hcardq, FiniteField.pow_card] at h2
    linear_combination h2 - h1
  have hTr_mem (x : Fq) : ∃ a : ZMod p, ZMod.castHom (dvd_refl p) Fq a = Tr x := by
    have h0 : (∏ a : ZMod p, (X - C (a • (1 : Fq)))).eval (Tr x) = 0 := by
      rw [prod_zmod_X_sub_smul (p := p) (1 : Fq) one_ne_zero]
      simp [one_pow, hTr_fp x]
    rw [Polynomial.eval_prod] at h0
    obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨a, (sub_eq_zero.1 (by simpa [zmod_smul_eq] using ha)).symm⟩
  choose trZ htrZ using hTr_mem
  have hinj : Function.Injective (ZMod.castHom (dvd_refl p) Fq) := RingHom.injective _
  refine ⟨{ toFun := trZ
            map_add' := fun x y => hinj (by
              simp only [map_add, htrZ, Tr, add_pow_char_pow, Finset.sum_add_distrib])
            map_smul' := fun a x => hinj (by
              simp only [RingHom.id_apply, smul_eq_mul, map_mul, htrZ, Tr, zmod_smul_eq, mul_pow,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by rw [zmod_cast_pow_prime_pow]) }, htrZ⟩

/-- Helper: surjectivity of the simultaneous trace tuple map `x ↦ (trZ (c i * x))_i`. -/
private theorem trace_tuple_surjective [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) (hm1 : 1 ≤ m)
    (trZ : Fq →ₗ[ZMod p] ZMod p)
    (htrZ : ∀ x : Fq, ZMod.castHom (dvd_refl p) Fq (trZ x) = ∑ e ∈ Finset.range m, x ^ (p ^ e))
    {s : ℕ} (c : Fin s → Fq) (hc : LinearIndependent (ZMod p) c) :
    Function.Surjective (fun (x : Fq) (i : Fin s) => trZ (c i * x)) := by
  let τ : Fq →ₗ[ZMod p] (Fin s → ZMod p) :=
    LinearMap.pi fun i => trZ.comp (LinearMap.mulLeft (ZMod p) (c i))
  refine LinearMap.dualMap_injective_iff (f := τ).1 <|
    (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
  let eB : Fin s → (Fin s → ZMod p) := fun i j => if i = j then 1 else 0
  let α : Fin s → ZMod p := fun i => φ (eB i)
  have hlin0 : ∑ i : Fin s, α i • c i = 0 := by
    by_contra hne0
    obtain ⟨y, hy⟩ := trace_exists_ne_zero (p := p) (m := m) hcardq hm1
    let x₀ : Fq := (∑ i, α i • c i)⁻¹ * y
    have h2 : trZ ((∑ i, α i • c i) * x₀) = 0 := by
      have hφx : φ (τ x₀) = ∑ i, trZ (α i • c i * x₀) := by
        conv_lhs => rw [show τ x₀ = ∑ i, τ x₀ i • eB i from pi_eq_sum_univ (τ x₀)]
        simp only [map_sum, map_smul, smul_eq_mul, smul_mul_assoc, α, τ, LinearMap.pi_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [Finset.sum_mul, map_sum, ← hφx]
      exact LinearMap.congr_fun hφ x₀
    have h0 := htrZ ((∑ i, α i • c i) * x₀)
    rw [h2, map_zero] at h0
    simp only [x₀, ← mul_assoc, mul_inv_cancel₀ hne0, one_mul] at h0
    exact hy h0.symm
  have hα0 : ∀ i, α i = 0 := (Fintype.linearIndependent_iff.1 hc) α hlin0
  exact LinearMap.ext fun v => by
    rw [show v = ∑ i, v i • eB i from pi_eq_sum_univ v, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [show φ (eB i) = 0 from hα0 i]

/-- `ZMod p`-dimension of a finite field of cardinality `p ^ m`. -/
theorem finrank_zmod_of_card_pow [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) : finrank (ZMod p) Fq = m := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := Fq)
  rw [hcardq, ZMod.card] at hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard.symm

/-- **Trace-kernel cardinality (`p ^ (m - s)`):** for any `ZMod p`-linearly independent
`c : Fin s → Fq` (`|Fq| = p ^ m`), the simultaneous trace kernel has exact size `p ^ (m - s)`. -/
theorem trace_surj_zmod_tuple [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) (hm1 : 1 ≤ m)
    {s : ℕ} (c : Fin s → Fq) (hc : LinearIndependent (ZMod p) c) :
    let Tr : Fq → Fq := fun x => ∑ e ∈ Finset.range m, x ^ (p ^ e)
    Nat.card {x : Fq // ∀ i : Fin s, Tr (c i * x) = 0} = p ^ (m - s) := by
  classical
  intro Tr
  obtain ⟨trZ, htrZ⟩ := trace_linearMap_zmod (p := p) (m := m) hcardq
  dsimp only at htrZ
  let τ : Fq →ₗ[ZMod p] (Fin s → ZMod p) :=
    LinearMap.pi fun i => trZ.comp (LinearMap.mulLeft (ZMod p) (c i))
  have hcard_eq : Nat.card {x : Fq // ∀ i : Fin s, Tr (c i * x) = 0} = Nat.card (LinearMap.ker τ) :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun x => by
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, τ, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, Tr]
      exact forall_congr' fun i => by rw [← htrZ (c i * x), map_eq_zero_iff _ (RingHom.injective _)]
  have hrn := LinearMap.finrank_range_add_finrank_ker τ
  rw [LinearMap.range_eq_top.2 (trace_tuple_surjective hcardq hm1 trZ htrZ c hc), finrank_top,
    finrank_zmod_of_card_pow hcardq, Module.finrank_fin_fun] at hrn
  rw [hcard_eq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
    show finrank (ZMod p) (LinearMap.ker τ) = m - s by omega]

end TraceKernel

end Cslib.Code.Capacity
