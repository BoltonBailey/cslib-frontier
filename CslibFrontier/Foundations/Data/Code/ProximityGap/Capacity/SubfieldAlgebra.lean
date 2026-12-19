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

/-- Helper: any proper submodule `S` of a finite-dimensional space `W` (`finrank S < finrank W`)
admits a nonzero dual functional `φ : Dual K W` vanishing on `S`. -/
private theorem exists_nonzero_dual_vanishing_on_of_finrank_lt {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (S : Submodule K W) (h : finrank K S < finrank K W) :
    ∃ φ : Module.Dual K W, φ ≠ 0 ∧ ∀ x ∈ S, φ x = 0 := by
  have hker : 0 < finrank K (LinearMap.ker S.subtype.dualMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker S.subtype.dualMap
    have hle := Submodule.finrank_le (LinearMap.range S.subtype.dualMap)
    rw [Subspace.dual_finrank_eq] at hrn hle
    omega
  obtain ⟨φ, hφker, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.ker S.subtype.dualMap)
    (fun hbot => by rw [hbot, finrank_bot] at hker; exact lt_irrefl 0 hker)
  refine ⟨φ, hφne, fun x hx => ?_⟩
  exact LinearMap.congr_fun (LinearMap.mem_ker.1 hφker) ⟨x, hx⟩

/-! ### `𝔽_p`-Subspace Counting and Gaussian Binomial Lower Bound -/

section SubspaceCounting

/-- Cardinality of the complement of the span of `s` linearly independent vectors over `ZMod p`. -/
private theorem card_notMem_span_fin {p m s : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] (hm : finrank (ZMod p) E = m)
    {u : Fin s → E} (hu : LinearIndependent (ZMod p) u) :
    open scoped Classical in
    #{x : E | x ∉ Submodule.span (ZMod p) (Set.range u)} = p ^ m - p ^ s := by
  classical
  have hcardE : Fintype.card E = p ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card, hm]
  let W := Submodule.span (ZMod p) (Set.range u)
  have hdimW : finrank (ZMod p) W = s := by rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hcardW : Fintype.card W = p ^ s := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := W), ZMod.card, hdimW]
  have h1 : #{x : E | x ∈ W} = p ^ s := by rw [← hcardW, ← Fintype.card_subtype]
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset E)) (fun x => x ∈ W)
  change #{x : E | x ∈ W} + #{x : E | x ∉ W} = (univ : Finset E).card at htot
  rw [card_univ, hcardE, h1] at htot
  change #{x : E | x ∉ W} = p ^ m - p ^ s
  omega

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
    rw [Finset.prod_range_succ, ← ih]
    let e : (Fin (s + 1) → E) ≃ (Fin s → E) × E :=
      { toFun := fun v => (Fin.init v, v (Fin.last s))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun ⟨u, x⟩ => by ext <;> simp }
    have hbij : #{v : Fin (s + 1) → E | LinearIndependent (ZMod p) v} =
        ((univ.filter fun u : Fin s → E => LinearIndependent (ZMod p) u).sigma fun u =>
          univ.filter fun x : E => x ∉ Submodule.span (ZMod p) (Set.range u)).card := by
      refine Finset.card_bij (fun v _ => ⟨Fin.init v, v (Fin.last s)⟩) ?_ ?_ ?_
      · intro v hv
        have hsn := linearIndependent_finSucc'.1 (mem_filter.1 hv).2
        exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hsn.1⟩, mem_filter.2 ⟨mem_univ _, hsn.2⟩⟩
      · intro v₁ _ v₂ _ h
        exact e.injective (Prod.ext (Sigma.mk.inj_iff.1 h).1
          (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
      · rintro ⟨u, x⟩ hq
        rw [mem_sigma, mem_filter, mem_filter] at hq
        refine ⟨Fin.snoc u x,
          mem_filter.2 ⟨mem_univ _, linearIndependent_finSnoc.2 ⟨hq.1.2, hq.2.2⟩⟩,
          Sigma.ext (by simp) (heq_of_eq (by simp))⟩
    rw [hbij, Finset.card_sigma,
      Finset.sum_congr rfl fun u hu => card_notMem_span_fin hm (mem_filter.1 hu).2,
      Finset.sum_const, smul_eq_mul]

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
    rw [← card_linearIndependent_fin hm s, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    let S := univ.filter fun W : Submodule (ZMod p) E => finrank (ZMod p) W = s
    have hpart : #{v : Fin s → E | LinearIndependent (ZMod p) v} =
        ∑ W ∈ S, #{v : Fin s → E | LinearIndependent (ZMod p) v ∧
          Submodule.span (ZMod p) (Set.range v) = W} := by
      rw [← Finset.card_biUnion (fun W₁ _ W₂ _ hne => Finset.disjoint_left.2 fun v h1 h2 =>
        hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2))]
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, mem_biUnion, S]
      exact ⟨fun hv => ⟨Submodule.span (ZMod p) (Set.range v),
        by rw [finrank_span_eq_card hv, Fintype.card_fin], hv, rfl⟩,
        fun ⟨_, _, hv, _⟩ => hv⟩
    rw [hpart, mul_comm]
    have hfib : ∀ W ∈ S, #{v : Fin s → E | LinearIndependent (ZMod p) v ∧
        Submodule.span (ZMod p) (Set.range v) = W} = ∏ i ∈ Finset.range s, (p ^ s - p ^ i) := by
      intro W hW
      have hWdim : finrank (ZMod p) W = s := (mem_filter.1 hW).2
      rw [← card_linearIndependent_fin hWdim s, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun v hv => fun i => ⟨v i, by
        rw [← (mem_filter.1 hv).2.2]; exact Submodule.subset_span ⟨i, rfl⟩⟩) ?_ ?_ ?_
      · intro v hv
        exact mem_filter.2 ⟨mem_univ _, LinearIndependent.of_comp W.subtype (mem_filter.1 hv).2.1⟩
      · intro v₁ _ v₂ _ heq; funext i; exact congrArg Subtype.val (congrFun heq i)
      · intro u hu
        have hu_li : LinearIndependent (ZMod p) (fun i => (u i : E)) :=
          (mem_filter.1 hu).2.map' W.subtype W.ker_subtype
        have hspan : Submodule.span (ZMod p) (Set.range fun i => (u i : E)) = W :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (u i).property))
            (by rw [finrank_span_eq_card hu_li, Fintype.card_fin, hWdim])
        exact ⟨fun i => (u i : E), mem_filter.2 ⟨mem_univ _, hu_li, hspan⟩,
          funext fun i => Subtype.ext rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  exact ⟨hmul, by rw [gaussianBinom, ← hmul, Nat.mul_div_cancel_left _ hprod_pos]⟩

/-- Strict lower bound `p ^ (s * (m - s)) < gaussianBinom p m s` for prime `p` and `1 ≤ s < m`. -/
theorem pow_lt_gaussianBinom {p m s : ℕ} [Fact p.Prime] (hs1 : 1 ≤ s) (hsm : s < m) :
    p ^ (s * (m - s)) < gaussianBinom p m s := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 := card_submodules_finrank_eq (p := p) (m := m) (E := Fin m → ZMod p)
    (Module.finrank_fin_fun (ZMod p)) s
  set D := ∏ i ∈ Finset.range s, (p ^ s - p ^ i)
  have hstep : ∀ i < s, p ^ (m - s) * (p ^ s - p ^ i) < p ^ m - p ^ i := fun i hi => by
    rw [Nat.mul_sub, ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ m)]
    exact Nat.sub_lt_sub_left (Nat.pow_lt_pow_right (by omega) (by omega))
      (Nat.pow_lt_pow_right (by omega) (by omega))
  have hprod_lt : ∀ r, 1 ≤ r → r ≤ s →
      ∏ i ∈ Finset.range r, (p ^ (m - s) * (p ^ s - p ^ i)) <
        ∏ i ∈ Finset.range r, (p ^ m - p ^ i) := by
    intro r hr1 hrs; induction r with
    | zero => omega
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa using hstep 0 (by omega)
      · exact Nat.mul_lt_mul'' (ih hrpos (by omega)) (hstep r (by omega))
  have hpow : p ^ (s * (m - s)) * D = ∏ i ∈ Finset.range s, (p ^ (m - s) * (p ^ s - p ^ i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm s]
  have hlt := hpow ▸ hprod_lt s hs1 le_rfl
  rw [← h1.1, h1.2, mul_comm D] at hlt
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
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let P : F[X] := ∏ c : ZMod p, (X - C (c • β))
  let Q : F[X] := X ^ p - C (β ^ (p - 1)) * X
  have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [ZMod.card]
  have hQ_mon : Q.Monic := Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p) <| by
    have h1 : (C (β ^ (p - 1)) * X).degree ≤ 1 := calc
      (C (β ^ (p - 1)) * X).degree ≤ (C (β ^ (p - 1))).degree + X.degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
      _ = 1 := zero_add 1
    exact h1.trans_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : 1 < p))
  have hQ_deg : Q.natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · have h1 : (C (β ^ (p - 1)) * X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      rw [Polynomial.natDegree_X_pow]; omega
  have hinj : Function.Injective fun c : ZMod p => c • β := fun c₁ c₂ h => by
    dsimp only at h
    have h' : (c₁ - c₂) • β = 0 := by rw [sub_smul, h, sub_self]
    rw [zmod_smul_eq, mul_eq_zero] at h'
    exact sub_eq_zero.1 ((RingHom.injective (ZMod.castHom (dvd_refl p) F))
      (by rw [map_zero]; exact h'.resolve_right hβ))
  have hdvd : P ∣ Q := Finset.prod_dvd_of_coprime
    (fun a _ b _ hne => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h => hne (hinj h))))
    fun c _ => Polynomial.dvd_iff_isRoot.2 <| by
      simp only [Q, IsRoot, eval_sub, eval_pow, eval_mul, eval_C, eval_X, zmod_smul_eq, mul_pow]
      have hcp : (ZMod.castHom (dvd_refl p) F c) ^ p = ZMod.castHom (dvd_refl p) F c := by
        simpa using zmod_cast_pow_prime_pow (F := F) c 1
      have hbp : β ^ (p - 1) * β = β ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      rw [hcp]; linear_combination -ZMod.castHom (dvd_refl p) F c * hbp
  by_contra hne
  have hdiff : Q - P ≠ 0 := sub_ne_zero.2 fun h => hne h.symm
  have hle := Polynomial.natDegree_le_of_dvd (dvd_sub hdvd dvd_rfl) hdiff
  have hlt : (Q - P).natDegree < p := by
    by_contra hge; push Not at hge
    have hdeg_eq : (Q - P).natDegree = p :=
      le_antisymm ((Polynomial.natDegree_sub_le Q P).trans (max_le hQ_deg.le hP_deg.le)) hge
    have hlc : (Q - P).coeff p = 0 := by
      rw [Polynomial.coeff_sub, ← hQ_deg, Polynomial.coeff_natDegree, hQ_mon.leadingCoeff,
        hQ_deg, ← hP_deg, Polynomial.coeff_natDegree, hP_mon.leadingCoeff, sub_self]
    exact Polynomial.leadingCoeff_ne_zero.2 hdiff
      (by rw [Polynomial.leadingCoeff, hdeg_eq]; exact hlc)
  omega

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
  have hsub : (X - C y) ^ (p ^ (s - j.val)) =
      X ^ (p ^ (s - j.val)) - C (y ^ (p ^ (s - j.val))) := by
    have h := add_pow_char_pow (X - C y) (C y) p (s - j.val)
    rw [sub_add_cancel, ← map_pow] at h
    exact eq_sub_of_add_eq h.symm
  rw [hsub, mul_sub, map_mul]

/-- Inductive step for `p`-linearized subspace polynomials: `L ^ p - C c * L` is again monic
`p`-linearized of degree `p ^ (s + 1)`. -/
private theorem pLinearized_step_form {s : ℕ} (a : Fin (s + 1) → F) (ha0 : a 0 = 1) (c : F) :
    let L : F[X] := ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val))
    ∃ b : Fin (s + 2) → F, b 0 = 1 ∧
      L ^ p - C c * L = ∑ j : Fin (s + 2), C (b j) * X ^ (p ^ (s + 1 - j.val)) := by
  intro L
  let b : Fin (s + 2) → F := fun j =>
    (if hj : j.val ≤ s then (a ⟨j.val, by omega⟩) ^ p else 0) -
    (if hj0 : 1 ≤ j.val then c * a ⟨j.val - 1, by have := j.isLt; omega⟩ else 0)
  refine ⟨b, ?_, ?_⟩
  · simp [b, ha0]
  · have hLp : L ^ p = ∑ j : Fin (s + 1), C ((a j) ^ p) * X ^ (p ^ (s + 1 - j.val)) := by
      simp only [L, sum_pow_char, mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
      refine Finset.sum_congr rfl fun j _ => by have := j.isLt; congr 3; omega
    have hcL : C c * L = ∑ j : Fin (s + 1), C (c * a j) * X ^ (p ^ (s - j.val)) := by
      simp only [L, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [hLp, hcL]
    have hsplit : ∑ j : Fin (s + 2), C (b j) * X ^ (p ^ (s + 1 - j.val)) =
        (∑ j : Fin (s + 2), C (if hj : j.val ≤ s then (a ⟨j.val, by omega⟩) ^ p else 0) *
          X ^ (p ^ (s + 1 - j.val))) -
        (∑ j : Fin (s + 2), C (if hj0 : 1 ≤ j.val then
          c * a ⟨j.val - 1, by have := j.isLt; omega⟩ else 0) * X ^ (p ^ (s + 1 - j.val))) := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit]; congr 1
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.not_succ_le_self, dite_false, map_zero,
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ => by simp [Nat.le_of_lt_succ j.isLt]
    · conv_rhs => rw [Fin.sum_univ_succ]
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
    ext x; simp only [hWfin, mem_biUnion, mem_univ, true_and, mem_image, hW'fin]
    constructor
    · intro hx; obtain ⟨c, w, hw, rfl⟩ := hspan x hx; exact ⟨c, w, hw, rfl⟩
    · rintro ⟨c, w, hw, rfl⟩; exact W.add_mem (W.smul_mem c hvW) (hW'le hw)
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (ZMod p)) : Set (ZMod p))
      (fun c => W'fin.image (c • v + ·)) := fun c₁ _ c₂ _ hne =>
    Finset.disjoint_left.2 fun x h1 h2 => by
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 h1; obtain ⟨w₂, hw₂, heq⟩ := mem_image.1 h2
      have hsub : (c₁ - c₂) • v = w₂ - w₁ := by
        rw [sub_smul]; apply sub_eq_sub_iff_add_eq_add.2
        rw [← heq, add_comm]
      have hmem : (c₁ - c₂) • v ∈ W' := hsub ▸ W'.sub_mem ((hW'fin w₂).1 hw₂) ((hW'fin w₁).1 hw₁)
      have hinv := W'.smul_mem (c₁ - c₂)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at hinv
      exact hv_not hinv
  rw [pSubspacePoly, hdecomp, Finset.prod_biUnion hdisj]
  have hterm : ∀ c : ZMod p,
      ∏ w ∈ W'fin.image (c • v + ·), (X - C w) = pSubspacePoly W'fin - C (c • β) := fun c => by
    rw [Finset.prod_image (fun _ _ _ _ h => add_left_cancel h)]
    have h1 : ∏ w ∈ W'fin, (X - C (c • v + w)) = (pSubspacePoly W'fin).comp (X - C (c • v)) := by
      simp only [pSubspacePoly, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, map_add, sub_add_eq_sub_sub]
    rw [h1, hL', pLinearized_comp_X_sub_C]
    congr 2
    simp only [β, hL', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zmod_smul_eq, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [zmod_cast_pow_prime_pow]; ring
  simp_rw [hterm]
  have hcomp := congrArg (fun P : F[X] => P.comp (pSubspacePoly W'fin)) (prod_zmod_X_sub_smul β hβ)
  simpa only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.X_comp, Polynomial.C_comp] using hcomp

/-- Helper: inductive existence of monic `p`-linearized representation of `pSubspacePoly Wfin`. -/
private theorem pSubspacePoly_linearized_aux [Algebra (ZMod p) F] :
    ∀ (s : ℕ) (W : Submodule (ZMod p) F) (Wfin : Finset F),
      (∀ x, x ∈ Wfin ↔ x ∈ W) → finrank (ZMod p) W = s →
      ∃ a : Fin (s + 1) → F, a 0 = 1 ∧
        pSubspacePoly Wfin = ∑ j : Fin (s + 1), C (a j) * X ^ (p ^ (s - j.val)) := by
  classical
  intro s; induction s with
  | zero =>
    intro W Wfin hWfin hdim
    have hfinW : Finite W := Finite.of_injective
      (fun x : W => (⟨x.val, (hWfin x.val).2 x.property⟩ : ↥Wfin))
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥Wfin → F) h))
    have : FiniteDimensional (ZMod p) W := Module.Finite.of_finite
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.1 hdim
    have hW0 : Wfin = {0} := by ext x; simp [hWfin, hWbot]
    exact ⟨fun _ => 1, rfl, by simp [pSubspacePoly, hW0]⟩
  | succ s ih =>
    intro W Wfin hWfin hdim
    have : FiniteDimensional (ZMod p) W :=
      Module.finite_of_finrank_pos (by omega : 0 < finrank (ZMod p) W)
    let b : Basis (Fin (s + 1)) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hdim
    let W' : Submodule (ZMod p) F :=
      Submodule.span (ZMod p) (Set.range fun i : Fin s => (b i.castSucc : F))
    let v : F := (b (Fin.last s) : F)
    have hli : LinearIndependent (ZMod p) fun i : Fin (s + 1) => (b i : F) :=
      b.linearIndependent.map' W.subtype W.ker_subtype
    have hli' : LinearIndependent (ZMod p) fun i : Fin s => (b i.castSucc : F) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective s)
    have hW'dim : finrank (ZMod p) W' = s := by rw [finrank_span_eq_card hli', Fintype.card_fin]
    have hW'le : W' ≤ W := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i.castSucc).property)
    let W'fin : Finset F := Wfin.filter fun x => x ∈ W'
    have hW'fin : ∀ x, x ∈ W'fin ↔ x ∈ W' := fun x => by
      simp only [W'fin, mem_filter, hWfin]; exact ⟨fun h => h.2, fun h => ⟨hW'le h, h⟩⟩
    obtain ⟨a, ha0, hL'⟩ := ih W' W'fin hW'fin hW'dim
    have hv_not : v ∉ W' := by
      have hsnoc : Fin.snoc (fun i : Fin s => (b i.castSucc : F)) v = fun i => (b i : F) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [v]
      rw [← hsnoc] at hli; exact (linearIndependent_finSnoc.1 hli).2
    have hspan : ∀ x ∈ W, ∃ (c : ZMod p) (w : F), w ∈ W' ∧ x = c • v + w := fun x hx => by
      let y : W := ⟨x, hx⟩
      refine ⟨b.repr y (Fin.last s), ∑ i : Fin s, b.repr y i.castSucc • (b i.castSucc : F),
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
      have hsum := congrArg Subtype.val (b.sum_repr y)
      rw [Fin.sum_univ_castSucc, Submodule.coe_add, Submodule.coe_sum] at hsum
      simpa only [v, Submodule.coe_smul_of_tower, add_comm] using hsum.symm
    have hstep := pSubspacePoly_coset_step hWfin hW'fin hW'le
      (b (Fin.last s)).property hv_not hspan hL'
    obtain ⟨b', hb'0, hb'eq⟩ :=
      pLinearized_step_form a ha0 (((pSubspacePoly W'fin).eval v) ^ (p - 1))
    refine ⟨b', hb'0, hstep.trans ?_⟩
    rw [← hb'eq, ← hL']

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
  have h0mem : (0 : F) ∈ Wfin := (hWfin 0).2 W.zero_mem
  have hcoeff1 : (pSubspacePoly Wfin).coeff 1 = a (Fin.last s) := by
    rw [hpoly, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Fin.last s)]
    · simp
    · intro j _ hne
      have hlt : j.val < s := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) (fun h => hne (Fin.ext h))
      have hgt : 1 < p ^ (s - j.val) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
      simp [Nat.ne_of_lt hgt]
    · intro h; exact absurd (mem_univ _) h
  have hprod_split : pSubspacePoly Wfin = X * ∏ w ∈ Wfin.erase 0, (X - C w) := by
    rw [pSubspacePoly, ← Finset.mul_prod_erase Wfin _ h0mem, map_zero, sub_zero]
  rw [← hcoeff1, hprod_split, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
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
  have hr : ∀ (S : Finset F) (x : F), x ∈ S ↔ (pSubspacePoly S).eval x = 0 := fun S x => by
    simp [pSubspacePoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  rw [hr W₁f x, hr W₂f x, heq]

/-- Helper: `p`-Moore row vectors `t ↦ (i ↦ (w i) ^ (p ^ t))` are `K`-linearly independent for any
`ZMod p`-linearly independent tuple `w : Fin s → K`. -/
private theorem moore_rows_linearIndependent {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    {s : ℕ} (w : Fin s → K) (hw : LinearIndependent (ZMod p) w) :
    LinearIndependent K (fun t : Fin s => fun i : Fin s => (w i) ^ (p ^ t.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro b hb t
  let P : K[X] := ∑ t : Fin s, C (b t) * X ^ (p ^ t.val)
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ p ^ (s - 1) :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by have := j.isLt; omega)))
    have hspan_zero : ∀ c : Fin s → ZMod p, P.eval (∑ i, c i • w i) = 0 := fun c => by
      have hlin : ∀ t : Fin s,
          (∑ i, c i • w i) ^ (p ^ t.val) = ∑ i, c i • (w i) ^ (p ^ t.val) := fun t => by
        rw [sum_pow_char_pow]
        refine Finset.sum_congr rfl fun i _ => by
          rw [zmod_smul_eq, mul_pow, zmod_cast_pow_prime_pow, ← zmod_smul_eq]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hlin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hbi := congrFun hb i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hbi
      have : ∑ t : Fin s, b t * (c i • w i ^ p ^ t.val) =
          ZMod.castHom (dvd_refl p) K (c i) * ∑ t : Fin s, b t * w i ^ p ^ t.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [zmod_smul_eq]; ring
      rw [this, hbi, mul_zero]
    have hinj : Function.Injective (fun c : Fin s → ZMod p => ∑ i, c i • w i) := fun c₁ c₂ h => by
      have h0 : ∑ i, (c₁ i - c₂ i) • w i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
      exact funext fun i => sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hw) _ h0 i)
    have hcard := card_filter_eval_eq_zero_le hinj hne
    rw [Finset.filter_eq_self.2 (fun c _ => hspan_zero c), card_univ, Fintype.card_pi_const,
      ZMod.card] at hcard
    have hlt : p ^ (s - 1) < p ^ s :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by have := t.isLt; omega)
    omega
  have hct := congrArg (fun Q : K[X] => Q.coeff (p ^ t.val)) hP0
  simp only [P, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at hct
  rw [Finset.sum_eq_single t] at hct
  · simpa using hct
  · intro j _ hne
    have hne' : p ^ t.val ≠ p ^ j.val := fun h =>
      hne (Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h.symm))
    exact ite_eq_right hne'
  · intro h; exact absurd (mem_univ _) h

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
  have hrow_li := moore_rows_linearIndependent (p := p) w hw
  let v : Fin s → (Fin (s + 1) → K) := fun i r => (w i) ^ (p ^ (s - r.val))
  have hv_li : LinearIndependent K v := by
    let f : (Fin s → K) →ₗ[K] (Fin s → K) :=
      { toFun := fun b i => ∑ t : Fin s, b t * (w i) ^ (p ^ t.val)
        map_add' := fun x y => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => funext fun i => by simp [Finset.mul_sum, mul_assoc] }
    have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).2 fun b hb => funext fun t =>
        (Fintype.linearIndependent_iff.1 hrow_li) b (funext fun i => by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, LinearMap.coe_mk,
            AddHom.coe_mk] using congrFun (LinearMap.mem_ker.1 hb) i) t
    have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 hfinj
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i₀
    obtain ⟨b, hb⟩ := hfsurj (Pi.single i₀ 1)
    have h1 : lam i₀ = ∑ i : Fin s, lam i * f b i := by rw [hb]; simp [Pi.single_apply]
    rw [h1]; simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht := congrFun hlam ⟨s - t.val, by have := t.isLt; omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at ht
    have hsub : s - (s - t.val) = t.val := by have := t.isLt; omega
    rw [hsub] at ht
    calc ∑ i : Fin s, lam i * (b t * (w i) ^ (p ^ t.val))
        = b t * ∑ i : Fin s, lam i * (w i) ^ (p ^ t.val) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ht, mul_zero]
  let φ : (Fin (s + 1) → K) →ₗ[K] K :=
    { toFun := fun y => ∑ r : Fin (s + 1), a r * y r
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  have hle : Submodule.span K (Set.range v) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hroot i)
  have hsurj : Function.Surjective φ := fun c => ⟨fun r => if r = 0 then c else 0, by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (0 : Fin (s + 1)) (fun r _ hr => by simp [hr])
      (fun h => absurd (mem_univ _) h)]; simp [ha0]⟩
  have hdim_ker : finrank K (LinearMap.ker φ) = s := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn; omega
  have heq : Submodule.span K (Set.range v) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hdim_ker])
  have hmem : γ ∈ Submodule.span K (Set.range v) := heq ▸ hγ
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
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
  have hB : ∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val ≠ 0 := fun h0 => by
    have hlin : ∑ j : Fin (d' + 1), n j • b j = 0 := by simpa only [Algebra.smul_def, hb] using h0
    exact hn ((Fintype.linearIndependent_iff.1 b.linearIndependent) n hlin (Fin.last d'))
  have hA : 1 + ∑ j : Fin d', algebraMap Fq FQ (n j.castSucc) * ω ^ (j.val + 1) =
      -(z * ∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val) := by
    rw [← hz, phiMap, div_mul_cancel₀ _ hB, neg_neg]; rfl
  have hsplit : ω * (∑ j : Fin (d' + 1), algebraMap Fq FQ (n j) * ω ^ j.val) =
      (∑ j : Fin d', algebraMap Fq FQ (n j.castSucc) * ω ^ (j.val + 1)) +
        algebraMap Fq FQ (n (Fin.last d')) * ω ^ (d' + 1) := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [pow_succ']; ring
    · simp only [Fin.val_last, pow_succ']; ring
  have hlast : n ⟨d' + 1 - 1, by omega⟩ = n (Fin.last d') := rfl
  rw [hlast]; linear_combination hsplit + hA

/-- Helper: extracting the top `ω ^ (d - 1)` coordinate of `∑ j, n_j ω^j`. -/
private theorem phiMap_top_coord {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val) (n : Fin d → Fq) :
    b.coord ⟨d - 1, by omega⟩ (∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val) =
      n ⟨d - 1, by omega⟩ := by
  have : ∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val = ∑ j : Fin d, n j • b j := by
    simp only [Algebra.smul_def, hb]
  rw [this, map_sum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
  · simp
  · intro j _ hne; simp [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne.symm]
  · intro h; exact absurd (mem_univ _) h

/-- Helper: non-pole fibers of `phiMap ω` have size `≤ 1` when `ω ^ d = algebraMap Fq FQ c`. -/
private theorem phiMap_fiber_le_one_of_mem_range [DecidableEq FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    {c : Fq} (hωd : ω ^ d = algebraMap Fq FQ c)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0)
    {z : FQ} (hz : z ≠ -ω) :
    (S.filter fun n => phiMap ω n = z).card ≤ 1 := by
  refine Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ => ?_
  obtain ⟨hn₁S, hz₁⟩ := mem_filter.1 hn₁; obtain ⟨hn₂S, hz₂⟩ := mem_filter.1 hn₂
  have hωz : ω + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
  set y := (ω + z)⁻¹
  have hB : ∀ n ∈ S, phiMap ω n = z →
      ∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val =
        algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * algebraMap Fq FQ c * y - y := fun n hnS hnz => by
    have hrel := phiMap_mul_rel hd ω b hb (hS n hnS) hnz; rw [hωd] at hrel
    refine mul_left_cancel₀ hωz (hrel.trans ?_)
    have hinv : (ω + z) * y = 1 := mul_inv_cancel₀ hωz
    linear_combination (1 - algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * algebraMap Fq FQ c) * hinv
  have hnd : ∀ n ∈ S, phiMap ω n = z →
      n ⟨d - 1, by omega⟩ * (1 - c * b.coord ⟨d - 1, by omega⟩ y) =
        -b.coord ⟨d - 1, by omega⟩ y := fun n hnS hnz => by
    have hl := congrArg (b.coord ⟨d - 1, by omega⟩) (hB n hnS hnz)
    rw [phiMap_top_coord hd ω b hb, map_sub, ← map_mul, ← Algebra.smul_def, map_smul,
      smul_eq_mul] at hl
    linear_combination hl
  have h1 := hnd n₁ hn₁S hz₁; have h2 := hnd n₂ hn₂S hz₂
  have hden : 1 - c * b.coord ⟨d - 1, by omega⟩ y ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    have hly0 : b.coord ⟨d - 1, by omega⟩ y = 0 := neg_eq_zero.1 h1.symm
    rw [hly0, mul_zero, sub_zero] at h0; exact one_ne_zero h0
  have hlast : n₁ ⟨d - 1, by omega⟩ = n₂ ⟨d - 1, by omega⟩ :=
    mul_right_cancel₀ hden (h1.trans h2.symm)
  have hBeq : ∑ j : Fin d, n₁ j • b j = ∑ j : Fin d, n₂ j • b j := by
    simp only [Algebra.smul_def, hb]; rw [hB n₁ hn₁S hz₁, hB n₂ hn₂S hz₂, hlast]
  funext j; exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 b.linearIndependent) (n₁ - n₂)
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hBeq, sub_self]) j)

/-- Helper: fibers of `phiMap ω` when `ω ^ d ∈ range (algebraMap Fq FQ)`. -/
private theorem card_image_phiMap_ge_of_mem_range [Fintype Fq] [DecidableEq FQ] {d : ℕ}
    (hd : 2 ≤ d) (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    {c : Fq} (hωd : ω ^ d = algebraMap Fq FQ c)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) := by
  classical
  have hω0 : ω ≠ 0 := fun h0 => by
    have h1 := hb ⟨1, by omega⟩; rw [h0, pow_one] at h1; exact b.ne_zero ⟨1, by omega⟩ h1
  have hfib_ne : ∀ z : FQ, z ≠ -ω → (S.filter fun n => phiMap ω n = z).card ≤ 1 := fun z hz => by
    have hle := phiMap_fiber_le_one_of_mem_range hd ω b hb hωd S hS hz
    convert hle using 2
  have hfib_neg : (S.filter fun n => phiMap ω n = -ω).card ≤ Fintype.card Fq ^ (d - 1) := by
    have hhc : c ≠ 0 := fun hc0 => by rw [hc0, map_zero] at hωd; exact pow_ne_zero d hω0 hωd
    let inj : (Fin d → Fq) → (Fin (d - 1) → Fq) := fun n j => n ⟨j.val, by have := j.isLt; omega⟩
    have hinj : Set.InjOn inj (S.filter fun n => phiMap ω n = -ω) := fun n₁ hn₁ n₂ hn₂ heq => by
      obtain ⟨hn₁S, hz₁⟩ := mem_filter.1 hn₁; obtain ⟨hn₂S, hz₂⟩ := mem_filter.1 hn₂
      have h1 := phiMap_mul_rel hd ω b hb (hS n₁ hn₁S) hz₁
      have h2 := phiMap_mul_rel hd ω b hb (hS n₂ hn₂S) hz₂
      rw [add_neg_cancel, zero_mul, hωd, ← map_mul] at h1 h2
      have hc1 : n₁ ⟨d - 1, by omega⟩ * c = 1 :=
        (algebraMap Fq FQ).injective (by rw [map_one]; linear_combination -h1)
      have hc2 : n₂ ⟨d - 1, by omega⟩ * c = 1 :=
        (algebraMap Fq FQ).injective (by rw [map_one]; linear_combination -h2)
      funext j
      by_cases hj : j.val < d - 1
      · exact congrFun heq ⟨j.val, hj⟩
      · rw [show j = ⟨d - 1, by omega⟩ from Fin.ext (by simp; have := j.isLt; omega)]
        exact mul_right_cancel₀ hhc (hc1.trans hc2.symm)
    calc (S.filter fun n => phiMap ω n = -ω).card
        = ((S.filter fun n => phiMap ω n = -ω).image inj).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (univ : Finset (Fin (d - 1) → Fq)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card Fq ^ (d - 1) := by rw [card_univ, Fintype.card_pi_const]
  rw [Finset.card_eq_sum_card_fiberwise (f := phiMap ω) (s := S) (t := S.image (phiMap ω))
    (fun _ hx => mem_image_of_mem _ hx)]
  by_cases hmem : -ω ∈ S.image (phiMap ω)
  · rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ z ∈ (S.image (phiMap ω)).erase (-ω), (S.filter fun n => phiMap ω n = z).card ≤
        ((S.image (phiMap ω)).erase (-ω)).card :=
      (Finset.sum_le_sum fun z hz => hfib_ne z (Finset.ne_of_mem_erase hz)).trans (by simp)
    have hcard_er := Finset.card_erase_add_one hmem
    have h1 : 1 ≤ Fintype.card Fq ^ (d - 1) := Nat.one_le_pow _ _ Fintype.card_pos
    omega
  · have hall : ∑ z ∈ S.image (phiMap ω), (S.filter fun n => phiMap ω n = z).card ≤
        (S.image (phiMap ω)).card :=
      (Finset.sum_le_sum fun z hz => hfib_ne z (fun h => hmem (h ▸ hz))).trans (by simp)
    omega

/-- Helper: the two functionals `y ↦ ℓ y` and `y ↦ ℓ (ω ^ d * y)` are linearly independent over
`Fq` whenever `ω ^ d ∉ range (algebraMap Fq FQ)`. -/
private theorem phiMap_dual_ne_zero {d : ℕ} (hd : 2 ≤ d) (ω : FQ) (b : Basis (Fin d) Fq FQ)
    (hωd : ∀ c : Fq, ω ^ d ≠ algebraMap Fq FQ c) (c₁ c₂ : Fq) (hc : (c₁, c₂) ≠ (0, 0)) :
    let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
    ∃ y : FQ, c₁ * ℓ y + c₂ * ℓ (ω ^ d * y) ≠ 0 := by
  intro ℓ
  let ξ : FQ := algebraMap Fq FQ c₁ + algebraMap Fq FQ c₂ * ω ^ d
  have hξ : ξ ≠ 0 := fun h0 => by
    by_cases hc2 : c₂ = 0
    · subst hc2; simp only [ξ, map_zero, zero_mul, add_zero] at h0
      exact hc (Prod.ext ((algebraMap Fq FQ).injective (by rwa [map_zero])) rfl)
    · exact hωd (-(c₁ / c₂)) (by
        have hc2' : algebraMap Fq FQ c₂ ≠ 0 := (_root_.map_ne_zero (algebraMap Fq FQ)).2 hc2
        exact mul_left_cancel₀ hc2' (by
          rw [map_neg, map_div₀, mul_neg, mul_div_cancel₀ _ hc2']; linear_combination h0))
  refine ⟨ξ⁻¹ * b ⟨d - 1, by omega⟩, ?_⟩
  have hsum : c₁ * ℓ (ξ⁻¹ * b ⟨d - 1, by omega⟩) +
      c₂ * ℓ (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩)) = ℓ (b ⟨d - 1, by omega⟩) := by
    have hlin := map_add ℓ (c₁ • (ξ⁻¹ * b ⟨d - 1, by omega⟩))
      (c₂ • (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩)))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
    rw [← hlin]; congr 1
    calc c₁ • (ξ⁻¹ * b ⟨d - 1, by omega⟩) + c₂ • (ω ^ d * (ξ⁻¹ * b ⟨d - 1, by omega⟩))
        = (ξ * ξ⁻¹) * b ⟨d - 1, by omega⟩ := by simp only [Algebra.smul_def, ξ]; ring
      _ = b ⟨d - 1, by omega⟩ := by rw [mul_inv_cancel₀ hξ, one_mul]
  rw [hsum]; simp [ℓ]

/-- Helper: cardinality bound `|Y_bad| ≤ q ^ (d - 2)` when `ω ^ d ∉ Fq`. -/
private theorem phiMap_bad_y_card_le [Fintype Fq] [Fintype FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hωd : ∀ c : Fq, ω ^ d ≠ algebraMap Fq FQ c) :
    open scoped Classical in
    let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
    #{y : FQ | ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1} ≤ Fintype.card Fq ^ (d - 2) := by
  classical
  intro ℓ
  let ψ : FQ →ₗ[Fq] Fq × Fq :=
    { toFun := fun y => (ℓ y, ℓ (ω ^ d * y))
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun c x => Prod.ext (map_smul ℓ c x) (by
        change ℓ (ω ^ d * (c • x)) = c • ℓ (ω ^ d * x)
        rw [Algebra.smul_def, ← mul_assoc, mul_comm (ω ^ d), mul_assoc, ← Algebra.smul_def,
          map_smul]) }
  have hsurj : Function.Surjective ψ := by
    have hdim_range : finrank Fq (LinearMap.range ψ) = 2 := by
      by_contra hlt
      have hlt2 : finrank Fq (LinearMap.range ψ) < finrank Fq (Fq × Fq) := by
        have hle := Submodule.finrank_le (LinearMap.range ψ)
        rw [Module.finrank_prod, Module.finrank_self] at hle ⊢; omega
      obtain ⟨φ, hφ_ne, hφ_ker⟩ := exists_nonzero_dual_vanishing_on_of_finrank_lt
        (LinearMap.range ψ) hlt2
      have hc_ne : (φ (1, 0), φ (0, 1)) ≠ (0, 0) := fun h => hφ_ne <| LinearMap.ext fun q => by
        have : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul, (Prod.mk.inj h).1, (Prod.mk.inj h).2]; simp
      obtain ⟨y, hy⟩ := phiMap_dual_ne_zero hd ω b hωd (φ (1, 0)) (φ (0, 1)) hc_ne
      have h0 := hφ_ker (ψ y) ⟨y, rfl⟩
      have hval : φ (ψ y) = φ (1, 0) * ℓ y + φ (0, 1) * ℓ (ω ^ d * y) := by
        have : ψ y = ℓ y • (1, 0) + ℓ (ω ^ d * y) • (0, 1) := by ext <;> simp [ψ]
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      exact hy (hval ▸ h0)
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
      (by rw [hdim_range, Module.finrank_prod, Module.finrank_self]))
  have hker_dim : finrank Fq (LinearMap.ker ψ) = d - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_eq_card_basis b, Fintype.card_fin] at hrn; omega
  set Ybad : Finset FQ := univ.filter fun y : FQ => ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1
  rcases Ybad.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · have hsub : Ybad.image (· - y₀) ⊆ univ.filter (fun x : FQ => x ∈ LinearMap.ker ψ) := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      refine mem_filter.2 ⟨mem_univ _, LinearMap.mem_ker.2 ?_⟩
      rw [map_sub, sub_eq_zero]
      exact Prod.ext ((mem_filter.1 hy).2.1.trans (mem_filter.1 hy₀).2.1.symm)
        ((mem_filter.1 hy).2.2.trans (mem_filter.1 hy₀).2.2.symm)
    calc Ybad.card = (Ybad.image (· - y₀)).card :=
          (Finset.card_image_of_injective _ sub_left_injective).symm
      _ ≤ #{x : FQ | x ∈ LinearMap.ker ψ} := Finset.card_le_card hsub
      _ = Fintype.card (LinearMap.ker ψ) := (Fintype.card_subtype _).symm
      _ = Fintype.card Fq ^ (d - 2) := by rw [Module.card_eq_pow_finrank (K := Fq), hker_dim]

/-- Helper: per-fiber bound for `phiMap ω` when `ω ^ d ∉ Fq`. -/
private theorem phiMap_fiber_le_of_not_mem_range [Fintype Fq] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0)
    {z : FQ} (hz : z ≠ -ω) :
    open scoped Classical in
    let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
    let y := (ω + z)⁻¹
    (S.filter fun n => phiMap ω n = z).card ≤
      if ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1 then Fintype.card Fq - 1 else 1 := by
  classical
  intro ℓ y
  have hωz : ω + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
  have hB_eq : ∀ n ∈ S.filter fun n => phiMap ω n = z,
      ∑ j : Fin d, algebraMap Fq FQ (n j) * ω ^ j.val =
        algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * (ω ^ d * y) - y := fun n hn => by
    have hrel := phiMap_mul_rel hd ω b hb (hS n (mem_filter.1 hn).1) (mem_filter.1 hn).2
    refine mul_left_cancel₀ hωz (hrel.trans ?_)
    have hinv : (ω + z) * y = 1 := mul_inv_cancel₀ hωz
    linear_combination (1 - algebraMap Fq FQ (n ⟨d - 1, by omega⟩) * ω ^ d) * hinv
  have hnd_eq : ∀ n ∈ S.filter fun n => phiMap ω n = z,
      n ⟨d - 1, by omega⟩ * (1 - ℓ (ω ^ d * y)) = -ℓ y := fun n hn => by
    have hl := congrArg ℓ (hB_eq n hn)
    rw [phiMap_top_coord hd ω b hb, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul] at hl
    linear_combination hl
  have hinj_last : Set.InjOn (fun n : Fin d → Fq => n ⟨d - 1, by omega⟩)
      (S.filter fun n => phiMap ω n = z) := fun n₁ hn₁ n₂ hn₂ hlast => by
    dsimp only at hlast
    have hBeq : ∑ j : Fin d, n₁ j • b j = ∑ j : Fin d, n₂ j • b j := by
      simp only [Algebra.smul_def, hb]; rw [hB_eq n₁ hn₁, hB_eq n₂ hn₂, hlast]
    funext j; exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 b.linearIndependent)
      (n₁ - n₂) (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hBeq, sub_self]) j)
  split_ifs with hy
  · have hsub : (S.filter fun n => phiMap ω n = z).image (fun n => n ⟨d - 1, by omega⟩) ⊆
        univ.erase 0 := fun x hx => by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
      exact mem_erase.2 ⟨hS n (mem_filter.1 hn).1, mem_univ _⟩
    calc (S.filter fun n => phiMap ω n = z).card
        = ((S.filter fun n => phiMap ω n = z).image (fun n => n ⟨d - 1, by omega⟩)).card :=
            (Finset.card_image_of_injOn hinj_last).symm
      _ ≤ (univ.erase (0 : Fq)).card := Finset.card_le_card hsub
      _ = Fintype.card Fq - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
  · refine Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ => ?_
    by_cases hden : 1 - ℓ (ω ^ d * y) = 0
    · have hly1 : ℓ (ω ^ d * y) = 1 := (sub_eq_zero.1 hden).symm
      have hly0 : ℓ y = 0 := by
        have h1 := hnd_eq n₁ hn₁; rw [hden, mul_zero] at h1; exact neg_eq_zero.1 h1.symm
      exact absurd ⟨hly0, hly1⟩ hy
    · exact hinj_last hn₁ hn₂ (mul_right_cancel₀ hden ((hnd_eq n₁ hn₁).trans (hnd_eq n₂ hn₂).symm))

/-- Helper: fibers of `phiMap ω` when `ω ^ d ∉ range (algebraMap Fq FQ)`. -/
private theorem card_image_phiMap_ge_of_not_mem_range [Fintype Fq] [DecidableEq FQ] {d : ℕ}
    (hd : 2 ≤ d) (ω : FQ) (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (hωd : ∀ c : Fq, ω ^ d ≠ algebraMap Fq FQ c)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) := by
  classical
  have : Fintype FQ := Fintype.ofEquiv (Fin d → Fq) b.equivFun.symm
  let ℓ : FQ →ₗ[Fq] Fq := b.coord ⟨d - 1, by omega⟩
  let Ybad : Finset FQ := univ.filter fun y : FQ => ℓ y = 0 ∧ ℓ (ω ^ d * y) = 1
  have hYbad_card : Ybad.card ≤ Fintype.card Fq ^ (d - 2) := phiMap_bad_y_card_le hd ω b hωd
  have hneg_empty : ∀ z ∈ S.image (phiMap ω), z ≠ -ω := fun z hz h => by
    obtain ⟨n, hnS, hnz⟩ := mem_image.1 hz
    have hrel := phiMap_mul_rel hd ω b hb (hS n hnS) (hnz.trans h)
    rw [add_neg_cancel, zero_mul] at hrel
    have hne : algebraMap Fq FQ (n ⟨d - 1, by omega⟩) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap Fq FQ)).2 (hS n hnS)
    exact hωd (n ⟨d - 1, by omega⟩)⁻¹ (mul_left_cancel₀ hne (by
      rw [← map_mul, mul_inv_cancel₀ (hS n hnS), map_one]; linear_combination -hrel))
  let Zbad : Finset FQ := (S.image (phiMap ω)).filter fun z => (ω + z)⁻¹ ∈ Ybad
  have hZbad_card : Zbad.card ≤ Ybad.card := by
    have hinj : Set.InjOn (fun z : FQ => (ω + z)⁻¹) Zbad := fun z₁ _ z₂ _ h =>
      add_left_cancel (inv_injective h)
    calc Zbad.card = (Zbad.image (fun z => (ω + z)⁻¹)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Ybad.card := Finset.card_le_card fun y hy => by
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hy; exact (mem_filter.1 hz).2
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hsum : S.card ≤ (S.image (phiMap ω)).card + Zbad.card * (Fintype.card Fq - 2) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := phiMap ω) (s := S) (t := S.image (phiMap ω))
      (fun _ hx => mem_image_of_mem _ hx)]
    calc ∑ z ∈ S.image (phiMap ω), (S.filter fun n => phiMap ω n = z).card
        ≤ ∑ z ∈ S.image (phiMap ω), (1 + if (ω + z)⁻¹ ∈ Ybad then Fintype.card Fq - 2 else 0) :=
          Finset.sum_le_sum fun z hz => by
            have hfb := phiMap_fiber_le_of_not_mem_range hd ω b hb S hS (hneg_empty z hz)
            dsimp only at hfb
            by_cases hy : (ω + z)⁻¹ ∈ Ybad
            · have hy' : ℓ (ω + z)⁻¹ = 0 ∧ ℓ (ω ^ d * (ω + z)⁻¹) = 1 := (mem_filter.1 hy).2
              rw [ite_eq_left hy]; rw [ite_eq_left hy'] at hfb
              exact le_trans (by convert hfb using 2; ext; simp) (by omega)
            · have hy' : ¬(ℓ (ω + z)⁻¹ = 0 ∧ ℓ (ω ^ d * (ω + z)⁻¹) = 1) :=
                fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
              rw [ite_eq_right hy]; rw [ite_eq_right hy'] at hfb
              exact le_trans (by convert hfb using 2; ext; simp) (by omega)
      _ = (S.image (phiMap ω)).card + Zbad.card * (Fintype.card Fq - 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hpow_ge : 1 ≤ Fintype.card Fq ^ (d - 2) := Nat.one_le_pow _ _ Fintype.card_pos
  have hpow_eq : Fintype.card Fq ^ (d - 2) * Fintype.card Fq = Fintype.card Fq ^ (d - 1) := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hbound :
      Fintype.card Fq ^ (d - 2) * (Fintype.card Fq - 2) ≤ Fintype.card Fq ^ (d - 1) - 1 := by
    rw [Nat.mul_sub, hpow_eq]; omega
  exact hsum.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_right _ (hZbad_card.trans hYbad_card)).trans hbound) _)

/-- **Rational Map Fiber Bound:** for any subset `S ⊆ 𝔽_q^{d-1} × 𝔽_q^*`,
`|Φ(S)| ≥ |S| - (q ^ (d - 1) - 1)`. -/
theorem card_image_phiMap_ge [Fintype Fq] [DecidableEq FQ] {d : ℕ} (hd : 2 ≤ d) (ω : FQ)
    (b : Basis (Fin d) Fq FQ) (hb : ∀ j : Fin d, b j = ω ^ j.val)
    (S : Finset (Fin d → Fq)) (hS : ∀ n ∈ S, n ⟨d - 1, by omega⟩ ≠ 0) :
    S.card ≤ (S.image (phiMap ω)).card + (Fintype.card Fq ^ (d - 1) - 1) := by
  by_cases h : ∃ c : Fq, ω ^ d = algebraMap Fq FQ c
  · obtain ⟨c, hc⟩ := h; exact card_image_phiMap_ge_of_mem_range hd ω b hb hc S hS
  · push Not at h; exact card_image_phiMap_ge_of_not_mem_range hd ω b hb h S hS

end FiberBound

/-! ### Finite-Field Trace Surjectivity -/

section TraceKernel

variable {p m : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper: trace `Tr(x) = ∑_{e < m} x ^ (p ^ e)` is not identically zero on `Fq`. -/
private theorem trace_exists_ne_zero (hcardq : Fintype.card Fq = p ^ m) (hm1 : 1 ≤ m) :
    ∃ y : Fq, ∑ e ∈ Finset.range m, y ^ (p ^ e) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  let P : Fq[X] := ∑ e ∈ Finset.range m, X ^ (p ^ e)
  have hP_ne : P ≠ 0 := fun h0 => by
    have h1 := congrArg (fun Q : Fq[X] => Q.coeff 1) h0
    simp only [P, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at h1
    rw [Finset.sum_eq_single 0] at h1
    · simp at h1
    · intro e _ he0
      have hlt : 1 < p ^ e := one_lt_pow₀ (Fact.out : p.Prime).one_lt he0
      exact ite_eq_right (Nat.ne_of_lt hlt)
    · intro h; exact absurd (Finset.mem_range.2 hm1) h
  have hP_deg : P.natDegree ≤ p ^ (m - 1) :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he =>
      (Polynomial.natDegree_X_pow _).le.trans
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by have := Finset.mem_range.1 he; omega)))
  have hcard := card_filter_eval_eq_zero_le Function.injective_id hP_ne
  have hallP : #{x : Fq | P.eval (id x) = 0} = p ^ m := by
    rw [Finset.filter_eq_self.2 (fun x _ => by
      simp only [id, P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
      exact hall x), card_univ, hcardq]
  have hlt : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
  omega

/-- Helper: trace `Tr : Fq → Fq` takes values in the prime subfield `ZMod p` and is
`ZMod p`-linear. -/
private theorem trace_linearMap_zmod [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) :
    let Tr : Fq → Fq := fun x => ∑ e ∈ Finset.range m, x ^ (p ^ e)
    ∃ trZ : Fq →ₗ[ZMod p] ZMod p, ∀ x : Fq, ZMod.castHom (dvd_refl p) Fq (trZ x) = Tr x := by
  classical
  intro Tr
  have hpowq : ∀ x : Fq, x ^ (p ^ m) = x := fun x => by rw [← hcardq]; exact FiniteField.pow_card x
  have hTr_fp : ∀ x : Fq, (Tr x) ^ p = Tr x := fun x => by
    simp only [Tr, sum_pow_char, ← pow_mul, ← pow_succ]
    have hshift : ∀ k : ℕ, ∑ e ∈ Finset.range k, x ^ p ^ (e + 1) =
        (∑ e ∈ Finset.range k, x ^ p ^ e) + x ^ p ^ k - x ^ p ^ 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    rw [hshift m, hpowq, pow_zero, pow_one, add_sub_cancel_right]
  have hTr_mem : ∀ x : Fq, ∃ a : ZMod p, ZMod.castHom (dvd_refl p) Fq a = Tr x := fun x => by
    have hfac : (X ^ p - X : Fq[X]) = ∏ a : ZMod p, (X - C (a • (1 : Fq))) := by
      simpa [one_pow] using (prod_zmod_X_sub_smul (p := p) (1 : Fq) one_ne_zero).symm
    have h0 : (X ^ p - X : Fq[X]).eval (Tr x) = 0 := by simp [hTr_fp x]
    rw [hfac, Polynomial.eval_prod] at h0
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
              exact Finset.sum_congr rfl fun e _ => by rw [zmod_cast_pow_prime_pow]) }, htrZ⟩

/-- Helper: surjectivity of the simultaneous trace tuple map `x ↦ (trZ (c i * x))_i`. -/
private theorem trace_tuple_surjective [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcardq : Fintype.card Fq = p ^ m) (hm1 : 1 ≤ m)
    (trZ : Fq →ₗ[ZMod p] ZMod p)
    (htrZ : ∀ x : Fq, ZMod.castHom (dvd_refl p) Fq (trZ x) = ∑ e ∈ Finset.range m, x ^ (p ^ e))
    {s : ℕ} (c : Fin s → Fq) (hc : LinearIndependent (ZMod p) c) :
    Function.Surjective (fun (x : Fq) (i : Fin s) => trZ (c i * x)) := by
  let τ : Fq →ₗ[ZMod p] (Fin s → ZMod p) :=
    { toFun := fun x i => trZ (c i * x)
      map_add' := fun x y => funext fun i => by simp [mul_add]
      map_smul' := fun a x => funext fun i => by simp }
  change Function.Surjective τ
  have hdim_range : finrank (ZMod p) (LinearMap.range τ) = s := by
    by_contra hlt
    have hlt_s : finrank (ZMod p) (LinearMap.range τ) < finrank (ZMod p) (Fin s → ZMod p) := by
      have hle := Submodule.finrank_le (LinearMap.range τ)
      rw [Module.finrank_fin_fun] at hle ⊢; omega
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := exists_nonzero_dual_vanishing_on_of_finrank_lt
      (LinearMap.range τ) hlt_s
    let eB : Fin s → (Fin s → ZMod p) := fun i j => if i = j then 1 else 0
    let α : Fin s → ZMod p := fun i => φ (eB i)
    have hα_ne : α ≠ 0 := fun h0 => hφ_ne <| LinearMap.ext fun v => by
      rw [show v = ∑ i, v i • eB i from pi_eq_sum_univ v, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, show φ (eB i) = 0 from congrFun h0 i, smul_zero]
    have hlin0 : ∑ i : Fin s, α i • c i = 0 := by
      by_contra hne0
      obtain ⟨y, hy⟩ := trace_exists_ne_zero (p := p) (m := m) hcardq hm1
      let x₀ : Fq := (∑ i, α i • c i)⁻¹ * y
      have h1 := hφ_ker (τ x₀) ⟨x₀, rfl⟩
      have h2 : trZ ((∑ i, α i • c i) * x₀) = 0 := by
        rw [Finset.sum_mul, map_sum]
        have hv : φ (τ x₀) = ∑ i, φ (τ x₀ i • eB i) := by
          conv_lhs => rw [show τ x₀ = ∑ i, τ x₀ i • eB i from pi_eq_sum_univ (τ x₀)]
          exact map_sum φ _ _
        have h3 : ∑ i : Fin s, trZ (α i • c i * x₀) = φ (τ x₀) := by
          rw [hv]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
        exact h3.trans h1
      have h0 := htrZ ((∑ i, α i • c i) * x₀)
      rw [h2, map_zero] at h0
      simp only [x₀, ← mul_assoc, mul_inv_cancel₀ hne0, one_mul] at h0
      exact hy h0.symm
    exact hα_ne (funext fun i => (Fintype.linearIndependent_iff.1 hc) α hlin0 i)
  exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (by rw [hdim_range, Module.finrank_fin_fun]))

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
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨trZ, htrZ⟩ := trace_linearMap_zmod (p := p) (m := m) hcardq
  have hinj : Function.Injective (ZMod.castHom (dvd_refl p) Fq) := RingHom.injective _
  let τ : Fq →ₗ[ZMod p] (Fin s → ZMod p) :=
    { toFun := fun x i => trZ (c i * x)
      map_add' := fun x y => funext fun i => by simp [mul_add]
      map_smul' := fun a x => funext fun i => by simp }
  have hsurj : Function.Surjective τ := trace_tuple_surjective hcardq hm1 trZ htrZ c hc
  have hdim_q : finrank (ZMod p) Fq = m := finrank_zmod_of_card_pow hcardq
  have hker_dim : finrank (ZMod p) (LinearMap.ker τ) = m - s := by
    have hrn := LinearMap.finrank_range_add_finrank_ker τ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, hdim_q] at hrn; omega
  have hset : univ.filter (fun x : Fq => ∀ i : Fin s, Tr (c i * x) = 0) =
      univ.filter (fun x : Fq => x ∈ LinearMap.ker τ) := by
    ext x; simp only [mem_filter, mem_univ, true_and, LinearMap.mem_ker]
    refine ⟨fun hx => funext fun i => hinj (by
      change ZMod.castHom (dvd_refl p) Fq (trZ (c i * x)) = ZMod.castHom (dvd_refl p) Fq 0
      rw [htrZ, map_zero]; exact hx i), fun hx i => ?_⟩
    change (fun x => ∑ e ∈ Finset.range m, x ^ (p ^ e)) (c i * x) = 0
    rw [← htrZ (c i * x)]
    have hi : trZ (c i * x) = 0 := congrFun hx i
    rw [hi, map_zero]
  rw [hset, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hker_dim]

end TraceKernel

end Cslib.Code.Capacity
