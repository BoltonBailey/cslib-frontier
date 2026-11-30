/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers Theorem and Freiman-Homomorphism Extraction

This module establishes quantitative additive-combinatorics tools for finite abelian groups under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Cauchy–Schwarz reduction from three-term additive equations** (`test_to_additive_nat`): any
  triple of maps `F, G, H : A → B` on a finite abelian group `A` satisfies
  `#{(x, y) | F x + G y + H (-(x + y)) = 0} ^ 4 ≤ |A| ^ 5 * E[graph(F)]`, using Mathlib's
  `Finset.addEnergy` on the graph `{(x, F x) | x ∈ A}`.
* **Balog–Szemerédi–Gowers theorem** (`balog_szemeredi_gowers_explicit`, `balog_szemeredi_gowers`):
  any finite subset `Γ` of an abelian group with additive energy at least `ξ |Γ|³` contains a
  subset `Γ' ⊆ Γ` of size at least `(1 / 4) ξ |Γ|` with difference-set doubling
  `|Γ' - Γ'| ≤ 16384 ξ⁻⁴ |Γ'|`.
* **Freiman-homomorphism extraction** (`gowers_freiman_hom_explicit`, `gowers_freiman_hom`): any
  map `φ : (ℤ/2ℤ)^n → (ℤ/4ℤ)^n` whose graph has additive energy at least `ξ (2^n)³` restricts to
  an order-8 Freiman homomorphism on a subset `A ⊆ (ℤ/2ℤ)^n` of size at least
  `2⁻⁹⁰⁰ ξ²⁵⁷ 2^n`.
* **Coset rigidity** (`evenVecSet`, `freiman_hom_zmod2_zmod4_coset`): every order-4 Freiman
  homomorphism from a subset `A ⊆ (ℤ/2ℤ)^n` into `(ℤ/4ℤ)^n` maps `A` into a single coset
  `s + {0, 2}^n`.

## Provenance and Source Mapping

* `balog_szemeredi_gowers_explicit` / `balog_szemeredi_gowers`: quantitative Balog–Szemerédi–Gowers
  theorem with the asymptotic shape of Reiher–Schoen (2024), §1, Theorem 1.1
  (https://link.springer.com/article/10.1007/s00493-024-00092-5, under `K = 1 / ξ` on nonempty
  finite sets; Lean additionally handles the empty set). The explicit constants `1 / 4` and `16384`
  are derived directly in this proof rather than matching sharp published constants.
* `gowers_freiman_hom_explicit` / `gowers_freiman_hom`: documented self-contained extraction step
  combining BSG, Mathlib's Plünnecke–Ruzsa inequality, and linear-algebraic subset-sum hashing to
  produce an order-8 Freiman homomorphism with explicit constant `2⁻⁹⁰⁰` and exponent `257`.

## Main definitions

* `Cslib.evenVecSet`

## Main results

* `Cslib.test_to_additive_nat`
* `Cslib.balog_szemeredi_gowers_explicit`
* `Cslib.balog_szemeredi_gowers`
* `Cslib.gowers_freiman_hom_explicit`
* `Cslib.gowers_freiman_hom`
* `Cslib.freiman_hom_zmod2_zmod4_coset`
-/

public section

namespace Cslib

open Finset
open scoped Pointwise

/-! ### Graph additive energy and `{0, 2}^n ⊆ (ℤ/4ℤ)^n` -/

/-- Ordered-quadruple characterization of the additive energy of the graph of `F`. -/
private theorem addEnergy_graph_eq_card {G H : Type*} [Add G] [Add H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (F : G → H) :
    Finset.addEnergy (Finset.univ.image fun x : G ↦ (x, F x))
      (Finset.univ.image fun x : G ↦ (x, F x)) =
      (Finset.univ.filter fun (((x, y), (u, v)) : (G × G) × (G × G)) ↦
        x + y = u + v ∧ F x + F y = F u + F v).card := by
  rw [Finset.addEnergy_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun q _ ↦ (((q.1.1, F q.1.1), (q.1.2, F q.1.2)), ((q.2.1, F q.2.1), (q.2.2, F q.2.2))))
    ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨?_, Prod.ext hq.2.1 hq.2.2⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨⟨q.1.1, rfl⟩, ⟨q.1.2, rfl⟩⟩, ⟨⟨q.2.1, rfl⟩, ⟨q.2.2, rfl⟩⟩⟩
  · intro q₁ _ q₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Prod.ext heq.1.1.1 heq.1.2.1) (Prod.ext heq.2.1.1 heq.2.2.1)
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hmem, hsum⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    refine ⟨((x, y), (u, v)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hx, ← hy, ← hu, ← hv, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk.injEq] at hsum
      exact hsum
    · exact Prod.ext (Prod.ext hx hy) (Prod.ext hu hv)

/-- Fiberwise cardinality of a filtered product over its first coordinate. -/
private theorem card_filter_prod_eq_sum_fst {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] :
    (Finset.univ.filter fun t : α × β ↦ p t.1 t.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ p a b).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset α)) (f := Prod.fst)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.card_bij (fun t _ ↦ t.2) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [ht.2] using ht.1.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_filter] at ht₁ ht₂
    exact Prod.ext (ht₁.2.trans ht₂.2.symm) heq
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hb.2⟩, rfl⟩

/-- The subgroup `{0, 2}^n ⊆ (ℤ/4ℤ)^n` of vectors whose coordinates are even modulo `4`. -/
def evenVecSet (n : ℕ) : Set (Fin n → ZMod 4) :=
  {v | ∀ i, v i = 0 ∨ v i = 2}

/-- Coordinatewise characterization of `evenVecSet n`. -/
theorem mem_evenVecSet_iff {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ evenVecSet n ↔ ∀ i, v i = 0 ∨ v i = 2 := by
  rfl

/-- A vector `v : Fin n → ZMod 4` lies in `{0, 2}^n` iff `2 • v = 0`. -/
theorem mem_evenVecSet_iff_two_nsmul_eq_zero {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ evenVecSet n ↔ (2 : ℕ) • v = 0 := by
  rw [mem_evenVecSet_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  change (v i = 0 ∨ v i = 2) ↔ (2 : ℕ) • v i = 0
  rw [two_nsmul]
  have hlt : (v i).val < 4 := (v i).val_lt
  have h0 : v i = 0 ↔ (v i).val = 0 := ZMod.val_eq_zero _ |>.symm
  have h2 : v i = 2 ↔ (v i).val = 2 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h
      apply ZMod.val_injective
      rw [h]; rfl
  have hadd : v i + v i = 0 ↔ ((v i).val + (v i).val) % 4 = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_add]
  rw [h0, h2, hadd]
  omega

/-- Membership in a coset `s + {0, 2}^n` is equivalent to `2 • (v - s) = 0`. -/
theorem mem_vadd_evenVecSet_iff {n : ℕ} {s v : Fin n → ZMod 4} :
    v ∈ s +ᵥ evenVecSet n ↔ (2 : ℕ) • (v - s) = 0 := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    change (2 : ℕ) • (s + L - s) = 0
    rw [add_sub_cancel_left]
    exact mem_evenVecSet_iff_two_nsmul_eq_zero.mp hL
  · intro h
    exact ⟨v - s, mem_evenVecSet_iff_two_nsmul_eq_zero.mpr h, add_sub_cancel s v⟩

/-- Computable decidability of membership in a coset `s + {0, 2}^n ⊆ (ℤ/4ℤ)^n`. -/
instance instDecidableMemVAddEvenVecSet {n : ℕ} (s v : Fin n → ZMod 4) :
    Decidable (v ∈ s +ᵥ evenVecSet n) :=
  decidable_of_iff ((2 : ℕ) • (v - s) = 0) mem_vadd_evenVecSet_iff.symm

/-! ### Three-term additive equations to additive quadruples -/

/-- Pure counting Cauchy–Schwarz reduction for any finite abelian group `A` and abelian group `B`:
`(card {(x, y) | F x + G y + H (-(x + y)) = 0})⁴ ≤ |A|⁵ · E[graph(F)]`. -/
theorem test_to_additive_nat {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [DecidableEq B] (F G H : A → B) :
    ((Finset.univ.filter fun p : A × A ↦ F p.1 + G p.2 + H (-(p.1 + p.2)) = 0).card) ^ 4 ≤
      Fintype.card A ^ 5 *
        Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x)) := by
  let N : ℕ := Fintype.card A
  let M : ℕ := (Finset.univ.filter fun p : A × A ↦ F p.1 + G p.2 + H (-(p.1 + p.2)) = 0).card
  let cnt₁ : A → ℕ := fun y ↦
    (Finset.univ.filter fun x : A ↦ F x + G y + H (-(x + y)) = 0).card
  have hM_sum : M = ∑ y : A, cnt₁ y := by
    rw [← card_filter_prod_eq_sum_fst (fun y x ↦ F x + G y + H (-(x + y)) = 0)]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
  have hcs1 : M ^ 2 ≤ N * ∑ y : A, (cnt₁ y) ^ 2 := by
    rw [hM_sum]
    simpa [N, Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := cnt₁)
  have hsq1_le : ∑ y : A, (cnt₁ y) ^ 2 ≤
      ∑ y : A, (Finset.univ.filter fun p : A × A ↦
        F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y))).card := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    dsimp only [cnt₁]
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : F p.1 + G y + H (-(p.1 + y)) = 0 := hp.1.2
    have h2 : F p.2 + G y + H (-(p.2 + y)) = 0 := hp.2.2
    have hsub : (F p.1 + G y + H (-(p.1 + y))) - (F p.2 + G y + H (-(p.2 + y))) = 0 := by
      rw [h1, h2, sub_self]
    have hrearr : F p.1 - F p.2 = (H (-(p.2 + y)) - H (-(p.1 + y))) +
        ((F p.1 + G y + H (-(p.1 + y))) - (F p.2 + G y + H (-(p.2 + y)))) := by abel
    rw [hrearr, hsub, add_zero]
  let cnt₂ : A × A → ℕ := fun p ↦
    (Finset.univ.filter fun x : A ↦ F x - F (x + p.1 - p.2) = H p.2 - H p.1).card
  let S₁ : ℕ := ∑ p : A × A, cnt₂ p
  have hcov1 : ∑ y : A, (Finset.univ.filter fun p : A × A ↦
      F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y))).card = S₁ := by
    have hL := card_filter_prod_eq_sum_fst
      (fun (y : A) (p : A × A) ↦ F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y)))
    have hR := card_filter_prod_eq_sum_fst
      (fun (p : A × A) (x : A) ↦ F x - F (x + p.1 - p.2) = H p.2 - H p.1)
    dsimp only [S₁, cnt₂]
    rw [← hL, ← hR]
    refine Finset.card_bij (fun t _ ↦ ((-(t.2.1 + t.1), -(t.2.2 + t.1)), t.2.1)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx' : t.2.1 + -(t.2.1 + t.1) - -(t.2.2 + t.1) = t.2.2 := by abel
      rw [hx']
      exact ht.2
    · intro t₁ _ t₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hu, hu'⟩, hx⟩
      have hy : t₁.1 = t₂.1 := by
        have h1 : t₁.2.1 + t₁.1 = t₂.2.1 + t₂.1 := neg_injective hu
        rw [hx] at h1
        exact add_left_cancel h1
      have hx' : t₁.2.2 = t₂.2.2 := by
        have h2 : t₁.2.2 + t₁.1 = t₂.2.2 + t₂.1 := neg_injective hu'
        rw [hy] at h2
        exact add_right_cancel h2
      exact Prod.ext hy (Prod.ext hx hx')
    · intro t ht
      rw [Finset.mem_filter] at ht
      let y := -(t.2 + t.1.1)
      let x' := t.2 + t.1.1 - t.1.2
      refine ⟨(y, t.2, x'), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : -(t.2 + y) = t.1.1 := by dsimp [y]; abel
        have h2 : -(x' + y) = t.1.2 := by dsimp [y, x']; abel
        rw [h1, h2]
        exact ht.2
      · ext
        · dsimp [y]; abel
        · dsimp [y, x']; abel
        · rfl
  have hM2_le : M ^ 2 ≤ N * S₁ := hcs1.trans (Nat.mul_le_mul_left N (hsq1_le.trans_eq hcov1))
  have hcs2 : S₁ ^ 2 ≤ N ^ 2 * ∑ p : A × A, (cnt₂ p) ^ 2 := by
    have hcard : (Finset.univ : Finset (A × A)).card = N ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, sq]
    simpa [S₁, hcard] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := cnt₂)
  have hsq2_le : ∑ p : A × A, (cnt₂ p) ^ 2 ≤
      ∑ p : A × A, (Finset.univ.filter fun q : A × A ↦
        F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2)).card := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    dsimp only [cnt₂]
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.1.2.trans hq.2.2.symm⟩
  have hcov2 : ∑ p : A × A, (Finset.univ.filter fun q : A × A ↦
      F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2)).card =
      N * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
        (Finset.univ.image fun x : A ↦ (x, F x)) := by
    have hL := card_filter_prod_eq_sum_fst
      (fun (p q : A × A) ↦ F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2))
    rw [← hL, addEnergy_graph_eq_card]
    have hR : N * (Finset.univ.filter fun q : (A × A) × (A × A) ↦
        q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ F q.1.1 + F q.1.2 = F q.2.1 + F q.2.2).card =
        ((Finset.univ : Finset A) ×ˢ (Finset.univ.filter fun q : (A × A) × (A × A) ↦
          q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ F q.1.1 + F q.1.2 = F q.2.1 + F q.2.2)).card := by
      rw [Finset.card_product, Finset.card_univ]
    rw [hR]
    refine Finset.card_bij
      (fun t _ ↦ (t.1.2, ((t.2.1, t.2.2 + t.1.1 - t.1.2), (t.2.2, t.2.1 + t.1.1 - t.1.2))))
      ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, ?_⟩
      · dsimp only
        rw [add_sub_assoc, add_sub_assoc, add_left_comm]
      · exact sub_eq_sub_iff_add_eq_add.mp ht.2
    · intro t₁ _ t₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hu', ⟨hx, _⟩, ⟨hx', hxd⟩⟩
      have hu : t₁.1.1 = t₂.1.1 := by
        rw [hx, hu'] at hxd
        exact add_left_cancel (sub_left_injective hxd)
      exact Prod.ext (Prod.ext hu hu') (Prod.ext hx hx')
    · intro w hw
      rw [Finset.mem_product, Finset.mem_filter] at hw
      rcases hw with ⟨_, _, hsumA, hsumF⟩
      let u' := w.1
      let a := w.2.1.1
      let b := w.2.1.2
      let c := w.2.2.1
      let e := w.2.2.2
      let u := u' + (e - a)
      have h1 : a + u - u' = e := by dsimp [u]; abel
      have h2 : c + u - u' = b := by
        dsimp [u]
        have hadd : a + b = c + e := hsumA
        calc
          c + (u' + (e - a)) - u' = (c + e) - a := by abel
          _ = (a + b) - a := by rw [← hadd]
          _ = b := by abel
      refine ⟨((u, u'), (a, c)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [h1, h2]
        exact sub_eq_sub_iff_add_eq_add.mpr hsumF
      · exact Prod.ext rfl (Prod.ext (Prod.ext rfl h2) (Prod.ext rfl h1))
  have hS1_sq : S₁ ^ 2 ≤ N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
      (Finset.univ.image fun x : A ↦ (x, F x)) := by
    calc
      S₁ ^ 2 ≤ N ^ 2 * ∑ p : A × A, (cnt₂ p) ^ 2 := hcs2
      _ ≤ N ^ 2 * (N * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
            (Finset.univ.image fun x : A ↦ (x, F x))) :=
          Nat.mul_le_mul_left _ (hsq2_le.trans_eq hcov2)
      _ = N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
            (Finset.univ.image fun x : A ↦ (x, F x)) := by ring
  calc
    M ^ 4 = (M ^ 2) ^ 2 := by ring
    _ ≤ (N * S₁) ^ 2 := Nat.pow_le_pow_left hM2_le 2
    _ = N ^ 2 * S₁ ^ 2 := by ring
    _ ≤ N ^ 2 * (N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x))) := Nat.mul_le_mul_left _ hS1_sq
    _ = N ^ 5 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x)) := by ring

/-! ### Balog–Szemerédi–Gowers theorem -/

section BSG

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def diffRep (Γ : Finset G) (d : G) : ℕ :=
  ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = d).card

private def diffSlice (Γ : Finset G) (x : G) : Finset G :=
  Γ.filter fun a ↦ a - x ∈ Γ

private lemma diffSlice_subset (Γ : Finset G) (x : G) : diffSlice Γ x ⊆ Γ :=
  Finset.filter_subset _ _

private lemma diffSlice_card_eq_diffRep (Γ : Finset G) (x : G) :
    (diffSlice Γ x).card = diffRep Γ x := by
  refine Finset.card_bij (fun a _ ↦ (a, a - x)) ?_ ?_ ?_
  · intro a ha
    rw [diffSlice, Finset.mem_filter] at ha
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha.1, ha.2⟩, sub_sub_cancel a x⟩
  · intro a₁ _ a₂ _ h
    exact congr_arg Prod.fst h
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨p.1, ?_, ?_⟩
    · rw [diffSlice, Finset.mem_filter]
      refine ⟨hp.1.1, ?_⟩
      have hsub : p.1 - x = p.2 := by rw [← hp.2, sub_sub_cancel]
      rw [hsub]
      exact hp.1.2
    · ext
      · rfl
      · dsimp; rw [← hp.2, sub_sub_cancel]

private lemma diffRep_neg (Γ : Finset G) (d : G) : diffRep Γ (-d) = diffRep Γ d := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← neg_sub, hp.2, neg_neg]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← neg_sub, hp.2]

private lemma sum_diffRep_eq_card_sq (Γ : Finset G) :
    ∑ d ∈ Γ - Γ, diffRep Γ d = Γ.card ^ 2 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Γ ×ˢ Γ) (t := Γ - Γ)
    (f := fun p : G × G ↦ p.1 - p.2) (fun p hp ↦ by
      rw [Finset.mem_coe, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.sub_mem_sub hp.1 hp.2))
  rw [Finset.card_product, ← sq] at h
  simpa [diffRep] using h.symm

private lemma sum_diffRep_sq_eq_addEnergy (Γ : Finset G) :
    ∑ d ∈ Γ - Γ, (diffRep Γ d) ^ 2 = Finset.addEnergy Γ Γ := by
  have hterm : ∀ d ∈ Γ - Γ, (diffRep Γ d) ^ 2 =
      (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
        q.1.1 - q.1.2 = d ∧ q.2.1 - q.2.2 = d).card := by
    intro d _
    rw [diffRep, sq, ← Finset.card_product]
    congr 1
    ext q
    simp [Finset.mem_filter, Finset.mem_product, and_assoc, and_left_comm]
  rw [Finset.sum_congr rfl hterm]
  have hfib : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
      q.1.1 - q.1.2 = q.2.1 - q.2.2).card =
      ∑ d ∈ Γ - Γ, (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
        q.1.1 - q.1.2 = d ∧ q.2.1 - q.2.2 = d).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦ q.1.1 - q.1.2 = q.2.1 - q.2.2)
      (t := Γ - Γ) (f := fun q : (G × G) × (G × G) ↦ q.1.1 - q.1.2)
      (fun q hq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq
        exact Finset.mem_coe.mpr (Finset.sub_mem_sub hq.1.1.1 hq.1.1.2))
    rw [h]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hq, heq⟩, hd⟩ ↦ ⟨hq, hd, heq.symm.trans hd⟩,
      fun ⟨hq, h1, h2⟩ ↦ ⟨⟨hq, h1.trans h2.symm⟩, h1⟩⟩
  rw [← hfib, Finset.addEnergy]
  refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.1.2), (q.2.2, q.2.1))) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hq ⊢
    refine ⟨⟨hq.1.1, ⟨hq.1.2.2, hq.1.2.1⟩⟩, ?_⟩
    dsimp only
    exact (sub_eq_sub_iff_add_eq_add.mp hq.2).trans (add_comm _ _)
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.2 h.2.1)
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hq
    refine ⟨((q.1.1, q.1.2), (q.2.2, q.2.1)), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨hq.1.1, ⟨hq.1.2.2, hq.1.2.1⟩⟩, ?_⟩
    dsimp only
    exact sub_eq_sub_iff_add_eq_add.mpr (hq.2.trans (add_comm _ _))

private lemma sum_bad_pairs_eq (Γ : Finset G) (B : Finset (G × G)) (hB : B ⊆ Γ ×ˢ Γ) :
    ∑ x ∈ Γ - Γ, ((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card =
      ∑ p ∈ B, diffRep Γ (p.1 - p.2) := by
  have hrewrite : ∀ x ∈ Γ - Γ,
      ((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card =
        ∑ p ∈ B, if p ∈ diffSlice Γ x ×ˢ diffSlice Γ x then 1 else 0 := by
    intro x _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp [Finset.mem_filter, and_comm]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]
  have hpΓ : p.1 ∈ Γ ∧ p.2 ∈ Γ := Finset.mem_product.mp (hB hp)
  refine Finset.card_bij (fun x _ ↦ (p.1 - x, p.2 - x)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, diffSlice] at hx
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx.2.1.2, hx.2.2.2⟩, sub_sub_sub_cancel_right p.1 p.2 x⟩
  · intro x₁ _ x₂ _ h
    have h1 : p.1 - x₁ = p.1 - x₂ := congr_arg Prod.fst h
    exact sub_right_injective h1
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    have hq2 : p.2 - (p.1 - q.1) = q.2 := by
      have hadd : q.1 + p.2 = p.1 + q.2 := sub_eq_sub_iff_add_eq_add.mp hq.2
      calc
        p.2 - (p.1 - q.1) = q.1 + p.2 - p.1 := by abel
        _ = p.1 + q.2 - p.1 := by rw [hadd]
        _ = q.2 := by abel
    refine ⟨p.1 - q.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, diffSlice]
      refine ⟨Finset.sub_mem_sub hpΓ.1 hq.1.1,
        ⟨hpΓ.1, by rw [sub_sub_cancel]; exact hq.1.1⟩,
        ⟨hpΓ.2, by rw [hq2]; exact hq.1.2⟩⟩
    · exact Prod.ext (sub_sub_cancel p.1 q.1) hq2

private lemma bsg_final_algebra {n u g d ξ : ℝ} (hn : 0 < n) (hu : 0 < u) (hξ : 0 < ξ)
    (hu_low : (ξ / 2) * n < u) (hg_low : (1 / 2 : ℝ) * u < g)
    (hprod : d * (((1 / 2 : ℝ) * u) * ((ξ / 32) * n) ^ 2) ≤ n ^ 4) :
    d ≤ 16384 * ξ⁻¹ ^ 4 * g := by
  have h1 : d * ((1 / 2 : ℝ) * u * (ξ / 32) ^ 2) * n ^ 2 ≤ n ^ 2 * n ^ 2 := by
    have heq : d * (((1 / 2 : ℝ) * u) * ((ξ / 32) * n) ^ 2) =
        d * ((1 / 2 : ℝ) * u * (ξ / 32) ^ 2) * n ^ 2 := by ring
    have hn4 : n ^ 4 = n ^ 2 * n ^ 2 := by ring
    linarith
  have h2 : d * ((1 / 2 : ℝ) * u * (ξ / 32) ^ 2) ≤ n ^ 2 :=
    le_of_mul_le_mul_right h1 (by positivity)
  have hn_le : n ≤ (2 * ξ⁻¹) * u := by
    have hmul : ξ * n ≤ 2 * u := by linarith
    calc
      n = ξ⁻¹ * (ξ * n) := by field_simp
      _ ≤ ξ⁻¹ * (2 * u) := by gcongr
      _ = (2 * ξ⁻¹) * u := by ring
  have hnsq : n ^ 2 ≤ 4 * ξ⁻¹ ^ 2 * u ^ 2 := by
    have hsq := sq_le_sq' (by nlinarith) hn_le
    linarith
  have h3 : d * ((1 / 2 : ℝ) * (ξ / 32) ^ 2) * u ≤ (4 * ξ⁻¹ ^ 2 * u) * u := by
    nlinarith
  have h4 : d * ((1 / 2 : ℝ) * (ξ / 32) ^ 2) ≤ 4 * ξ⁻¹ ^ 2 * u :=
    le_of_mul_le_mul_right h3 hu
  have h5 : d * ((1 / 2 : ℝ) * (ξ / 32) ^ 2) ≤ 8 * ξ⁻¹ ^ 2 * g := by
    have hnn : 0 ≤ 4 * ξ⁻¹ ^ 2 := by positivity
    nlinarith
  have hmult : (16384 * ξ⁻¹ ^ 4 * g) * ((1 / 2 : ℝ) * (ξ / 32) ^ 2) = 8 * ξ⁻¹ ^ 2 * g := by
    field_simp
    ring
  exact le_of_mul_le_mul_right (h5.trans_eq hmult.symm) (by positivity)

/-- **Balog–Szemerédi–Gowers theorem** with explicit constants: if `Γ ⊆ G` has additive energy at
least `ξ |Γ|³`, then there is `Γ' ⊆ Γ` with `|Γ'| ≥ (1 / 4) ξ |Γ|` and
`|Γ' - Γ'| ≤ 16384 ξ⁻⁴ |Γ'|`. -/
theorem balog_szemeredi_gowers_explicit (Γ : Finset G) {ξ : ℝ} (hξ : 0 < ξ)
    (hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ)) :
    ∃ Γ' ⊆ Γ, (1 / 4 : ℝ) * ξ * (Γ.card : ℝ) ≤ (Γ'.card : ℝ) ∧
      ((Γ' - Γ').card : ℝ) ≤ 16384 * ξ⁻¹ ^ 4 * (Γ'.card : ℝ) := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  have hn_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓ.card_pos
  let δ : ℝ := ξ / 32
  have hδ_pos : 0 < δ := by positivity
  let B : Finset (G × G) := (Γ ×ˢ Γ).filter fun p ↦ (diffRep Γ (p.1 - p.2) : ℝ) < δ * (Γ.card : ℝ)
  have hB_sub : B ⊆ Γ ×ˢ Γ := Finset.filter_subset _ _
  have hB_symm : ∀ a b : G, (a, b) ∈ B ↔ (b, a) ∈ B := by
    intro a b
    simp only [B, Finset.mem_filter, Finset.mem_product]
    have hrep : diffRep Γ (b - a) = diffRep Γ (a - b) := by
      rw [← neg_sub a b, diffRep_neg]
    rw [hrep]
    tauto
  have hsum_sq : ∑ x ∈ Γ - Γ, ((diffSlice Γ x).card : ℝ) ^ 2 = (Finset.addEnergy Γ Γ : ℝ) := by
    have h := sum_diffRep_sq_eq_addEnergy Γ
    have hcast : (∑ x ∈ Γ - Γ, ((diffRep Γ x : ℝ) ^ 2)) = (Finset.addEnergy Γ Γ : ℝ) := by
      exact_mod_cast h
    rw [← hcast]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [diffSlice_card_eq_diffRep]
  have hsum_lin : ∑ x ∈ Γ - Γ, ((diffSlice Γ x).card : ℝ) = (Γ.card : ℝ) ^ 2 := by
    have h := sum_diffRep_eq_card_sq Γ
    have hcast : (∑ x ∈ Γ - Γ, (diffRep Γ x : ℝ)) = (Γ.card : ℝ) ^ 2 := by
      exact_mod_cast h
    rw [← hcast]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [diffSlice_card_eq_diffRep]
  have hsum_bad :
      ∑ x ∈ Γ - Γ, (((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card : ℝ) ≤
        δ * (Γ.card : ℝ) ^ 3 := by
    have heq : ∑ x ∈ Γ - Γ, (((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card : ℝ) =
        ∑ p ∈ B, (diffRep Γ (p.1 - p.2) : ℝ) := by
      exact_mod_cast sum_bad_pairs_eq Γ B hB_sub
    rw [heq]
    calc
      ∑ p ∈ B, (diffRep Γ (p.1 - p.2) : ℝ)
        ≤ ∑ _p ∈ B, (δ * (Γ.card : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact le_of_lt (Finset.mem_filter.mp hp).2
      _ = (B.card : ℝ) * (δ * (Γ.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Γ ×ˢ Γ).card : ℝ) * (δ * (Γ.card : ℝ)) := by gcongr
      _ = δ * (Γ.card : ℝ) ^ 3 := by
          rw [Finset.card_product, Nat.cast_mul]; ring
  let score : G → ℝ := fun x ↦
    ((diffSlice Γ x).card : ℝ) ^ 2 -
      8 * (((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card : ℝ) -
      (ξ / 2) * (Γ.card : ℝ) * ((diffSlice Γ x).card : ℝ)
  have hsum_score : 0 < ∑ x ∈ Γ - Γ, score x := by
    have hsplit : ∑ x ∈ Γ - Γ, score x =
        (∑ x ∈ Γ - Γ, ((diffSlice Γ x).card : ℝ) ^ 2) -
          8 * (∑ x ∈ Γ - Γ, (((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card : ℝ)) -
          (ξ / 2) * (Γ.card : ℝ) * (∑ x ∈ Γ - Γ, ((diffSlice Γ x).card : ℝ)) := by
      simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hsum_sq, hsum_lin]
    have hbad' : ∑ x ∈ Γ - Γ, (((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)).card : ℝ) ≤
        (ξ / 32) * (Γ.card : ℝ) ^ 3 := hsum_bad
    have hpos : 0 < (ξ / 4) * (Γ.card : ℝ) ^ 3 := by positivity
    linarith [hE, hbad']
  have hex_x : ∃ x ∈ Γ - Γ, 0 < score x := by
    by_contra h
    push Not at h
    have hle : ∑ x ∈ Γ - Γ, score x ≤ 0 := Finset.sum_nonpos h
    linarith
  obtain ⟨x, _hx, hscore⟩ := hex_x
  set U : Finset G := diffSlice Γ x
  have hU_sub : U ⊆ Γ := diffSlice_subset Γ x
  have hscoreU : 0 < (U.card : ℝ) ^ 2 - 8 * (((U ×ˢ U).filter (· ∈ B)).card : ℝ) -
      (ξ / 2) * (Γ.card : ℝ) * (U.card : ℝ) := hscore
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    by_contra h0
    have hcard0 : U.card = 0 := by
      have : (U.card : ℝ) ≤ 0 := le_of_not_gt h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hbad0 : ((U ×ˢ U).filter (· ∈ B)).card = 0 := by
      rw [Finset.card_eq_zero.mp hcard0]; simp
    rw [hcard0, hbad0] at hscoreU
    norm_num at hscoreU
  have hU_lower : (ξ / 2) * (Γ.card : ℝ) < (U.card : ℝ) := by
    have hbad_nonneg : (0 : ℝ) ≤ (((U ×ˢ U).filter (· ∈ B)).card : ℝ) := Nat.cast_nonneg _
    have hsq : (ξ / 2) * (Γ.card : ℝ) * (U.card : ℝ) < (U.card : ℝ) ^ 2 := by linarith [hscoreU]
    nlinarith
  have hU_bad : (((U ×ˢ U).filter (· ∈ B)).card : ℝ) < (1 / 8 : ℝ) * (U.card : ℝ) ^ 2 := by
    have hlin_nonneg : 0 ≤ (ξ / 2) * (Γ.card : ℝ) * (U.card : ℝ) := by positivity
    linarith [hscoreU]
  let badDeg : G → ℕ := fun a ↦ (U.filter fun c ↦ (a, c) ∈ B).card
  let Γ' : Finset G := U.filter fun a ↦ (badDeg a : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ)
  have hΓ'_sub_U : Γ' ⊆ U := Finset.filter_subset _ _
  have hΓ'_sub : Γ' ⊆ Γ := hΓ'_sub_U.trans hU_sub
  have hsum_deg : ∑ a ∈ U, badDeg a = ((U ×ˢ U).filter (· ∈ B)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (U ×ˢ U).filter (· ∈ B)) (t := U)
      (f := Prod.fst) (fun p hp ↦ by
        rw [Finset.mem_coe] at hp ⊢
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [h]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    refine Finset.card_bij (fun c _ ↦ (a, c)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha, hc.1⟩, hc.2⟩, rfl⟩
    · intro c₁ _ c₂ _ heq
      exact congr_arg Prod.snd heq
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
      rw [Finset.mem_filter]
      have hpeq : (a, p.2) = p := Prod.ext hp.2.symm rfl
      exact ⟨hp.1.1.2, hpeq.symm ▸ hp.1.2⟩
  have hsdiff_lt : ((U \ Γ').card : ℝ) < (1 / 2 : ℝ) * (U.card : ℝ) := by
    have h1 : (1 / 4 : ℝ) * (U.card : ℝ) * ((U \ Γ').card : ℝ) ≤
        ∑ a ∈ U \ Γ', (badDeg a : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_sdiff] at ha
      have hnot : ¬ (badDeg a : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ) := by
        intro hlt
        exact ha.2 (Finset.mem_filter.mpr ⟨ha.1, hlt⟩)
      exact le_of_not_gt hnot
    have h2 : ∑ a ∈ U \ Γ', (badDeg a : ℝ) ≤ ∑ a ∈ U, (badDeg a : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 : ∑ a ∈ U, (badDeg a : ℝ) = (((U ×ˢ U).filter (· ∈ B)).card : ℝ) := by
      exact_mod_cast hsum_deg
    nlinarith [h1, h2, h3, hU_bad, hU_pos]
  have hΓ'_gt_half_U : (1 / 2 : ℝ) * (U.card : ℝ) < (Γ'.card : ℝ) := by
    have hadd : (Γ'.card : ℝ) + ((U \ Γ').card : ℝ) = (U.card : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_eq_card hΓ'_sub_U
      have hnatR : ((U \ Γ').card : ℝ) + (Γ'.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hΓ'_lower : (1 / 4 : ℝ) * ξ * (Γ.card : ℝ) ≤ (Γ'.card : ℝ) := by
    nlinarith [hΓ'_gt_half_U, hU_lower]
  have hdiff_bound : ∀ d ∈ Γ' - Γ',
      ((1 / 2 : ℝ) * (U.card : ℝ)) * (δ * (Γ.card : ℝ)) ^ 2 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
          (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card : ℝ) := by
    intro d hd
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hd
    let Cd : Finset G := U.filter fun c ↦ (a, c) ∉ B ∧ (c, b) ∉ B
    have hCd_lower : (1 / 2 : ℝ) * (U.card : ℝ) ≤ (Cd.card : ℝ) := by
      let S1 := U.filter fun c ↦ (a, c) ∈ B
      let S2 := U.filter fun c ↦ (c, b) ∈ B
      have hcov : U ⊆ Cd ∪ (S1 ∪ S2) := by
        intro c hc
        by_cases h1 : (a, c) ∈ B
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, h1⟩))
        · by_cases h2 : (c, b) ∈ B
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, h1, h2⟩)
      have hcard_le : U.card ≤ Cd.card + S1.card + S2.card := by
        calc
          U.card ≤ (Cd ∪ (S1 ∪ S2)).card := Finset.card_le_card hcov
          _ ≤ Cd.card + (S1 ∪ S2).card := Finset.card_union_le _ _
          _ ≤ Cd.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = Cd.card + S1.card + S2.card := by omega
      have hS1 : (S1.card : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ) := (Finset.mem_filter.mp ha).2
      have hS2_eq : S2.card = badDeg b := by
        congr 1
        ext c
        simp only [S2, Finset.mem_filter, hB_symm]
      have hS2 : (S2.card : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ) := by
        rw [hS2_eq]
        exact (Finset.mem_filter.mp hb).2
      have hcard_leR : (U.card : ℝ) ≤ (Cd.card : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    let fiber : G → Finset ((G × G) × (G × G)) := fun c ↦
      ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = a - c) ×ˢ ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = c - b)
    have hdisj : (Cd : Set G).PairwiseDisjoint fiber := by
      intro c₁ _ c₂ _ hne
      change Disjoint (fiber c₁) (fiber c₂)
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 : q.1.1 - q.1.2 = a - c₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).1).2
      have h2 : q.1.1 - q.1.2 = a - c₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).1).2
      exact hne (sub_right_injective (h1.symm.trans h2))
    have hsub : Cd.biUnion fiber ⊆ ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
        (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d := by
      intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨c, _hc, hqc⟩ := hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hqc
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hqc.1.1, hqc.2.1⟩, ?_⟩
      rw [hqc.1.2, hqc.2.2, ← hab]
      abel
    have hnat : ∑ c ∈ Cd, diffRep Γ (a - c) * diffRep Γ (c - b) ≤
        (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦ (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card := by
      calc
        ∑ c ∈ Cd, diffRep Γ (a - c) * diffRep Γ (c - b)
          = ∑ c ∈ Cd, (fiber c).card := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.card_product, diffRep, diffRep]
        _ = (Cd.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hreal : ∑ c ∈ Cd, (diffRep Γ (a - c) : ℝ) * (diffRep Γ (c - b) : ℝ) ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
          (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card : ℝ) := by
      exact_mod_cast hnat
    have hterm : ∀ c ∈ Cd,
        (δ * (Γ.card : ℝ)) ^ 2 ≤ (diffRep Γ (a - c) : ℝ) * (diffRep Γ (c - b) : ℝ) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have haΓ : a ∈ Γ := hΓ'_sub ha
      have hbΓ : b ∈ Γ := hΓ'_sub hb
      have hcΓ : c ∈ Γ := hU_sub hc.1
      have h1 : δ * (Γ.card : ℝ) ≤ (diffRep Γ (a - c) : ℝ) := by
        by_contra hlt
        exact hc.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haΓ, hcΓ⟩, lt_of_not_ge hlt⟩)
      have h2 : δ * (Γ.card : ℝ) ≤ (diffRep Γ (c - b) : ℝ) := by
        by_contra hlt
        exact hc.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcΓ, hbΓ⟩, lt_of_not_ge hlt⟩)
      rw [sq]
      exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    calc
      ((1 / 2 : ℝ) * (U.card : ℝ)) * (δ * (Γ.card : ℝ)) ^ 2
        ≤ (Cd.card : ℝ) * (δ * (Γ.card : ℝ)) ^ 2 := by gcongr
      _ = ∑ _c ∈ Cd, (δ * (Γ.card : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ Cd, (diffRep Γ (a - c) : ℝ) * (diffRep Γ (c - b) : ℝ) := Finset.sum_le_sum hterm
      _ ≤ _ := hreal
  have hsum_Q : ∑ d ∈ Γ' - Γ',
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
        (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card : ℝ) ≤ (Γ.card : ℝ) ^ 4 := by
    have hnat : ∑ d ∈ Γ' - Γ',
        (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦ (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card ≤
        ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun q hq ↦ ?_
        rw [Finset.mem_biUnion] at hq
        obtain ⟨_, _, hq'⟩ := hq
        exact (Finset.mem_filter.mp hq').1
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
    have hcard4 : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).card : ℝ) = (Γ.card : ℝ) ^ 4 := by
      simp only [Finset.card_product, Nat.cast_mul]
      ring
    rw [← hcard4]
    exact_mod_cast hnat
  have hprod_le : ((Γ' - Γ').card : ℝ) * (((1 / 2 : ℝ) * (U.card : ℝ)) * (δ * (Γ.card : ℝ)) ^ 2) ≤
      (Γ.card : ℝ) ^ 4 := by
    calc
      ((Γ' - Γ').card : ℝ) * (((1 / 2 : ℝ) * (U.card : ℝ)) * (δ * (Γ.card : ℝ)) ^ 2)
        = ∑ _d ∈ Γ' - Γ', (((1 / 2 : ℝ) * (U.card : ℝ)) * (δ * (Γ.card : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Γ' - Γ',
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
              (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d).card : ℝ) :=
          Finset.sum_le_sum hdiff_bound
      _ ≤ (Γ.card : ℝ) ^ 4 := hsum_Q
  exact ⟨Γ', hΓ'_sub, hΓ'_lower,
    bsg_final_algebra hn_pos hU_pos hξ hU_lower hΓ'_gt_half_U hprod_le⟩

/-- **Balog–Szemerédi–Gowers theorem**: universal-constant formulation with `ξ⁻⁴` doubling
exponent. -/
theorem balog_szemeredi_gowers :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (Γ : Finset G) (ξ : ℝ),
        0 < ξ → ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) →
        ∃ Γ' ⊆ Γ, c₁ * ξ * (Γ.card : ℝ) ≤ (Γ'.card : ℝ) ∧
          ((Γ' - Γ').card : ℝ) ≤ c₂ * ξ⁻¹ ^ 4 * (Γ'.card : ℝ) :=
  ⟨1 / 4, by positivity, 16384, by positivity, fun Γ _ hξ hE ↦
    balog_szemeredi_gowers_explicit Γ hξ hE⟩

end BSG

/-! ### Plünnecke–Ruzsa sumset bound -/

/-- **Plünnecke–Ruzsa inequality**: if `|Γ - Γ| ≤ C |Γ|` for a nonempty finite subset `Γ` of an
abelian group, then `|m • Γ - r • Γ| ≤ C^(m + r) |Γ|`. -/
private theorem pluennecke_inequality {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Γ : Finset G) (hΓ : Γ.Nonempty) {C : ℝ} (hC : ((Γ - Γ).card : ℝ) ≤ C * (Γ.card : ℝ))
    (m r : ℕ) :
    (((m • Γ - r • Γ).card : ℝ)) ≤ C ^ (m + r) * (Γ.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hΓ Γ m r
  have hprR : (((m • Γ - r • Γ).card : ℝ)) ≤
      (((Γ - Γ).card : ℝ) / (Γ.card : ℝ)) ^ (m + r) * (Γ.card : ℝ) := by
    have hq : (((m • Γ - r • Γ).card : ℚ≥0) : ℝ) ≤
        (((((Γ - Γ).card : ℚ≥0) / (Γ.card : ℚ≥0)) ^ (m + r) * (Γ.card : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast hpr
    simpa [NNRat.cast_pow, NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast] using hq
  have hΓ_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓ.card_pos
  have hratio : ((Γ - Γ).card : ℝ) / (Γ.card : ℝ) ≤ C := (div_le_iff₀ hΓ_pos).mpr hC
  refine hprR.trans ?_
  gcongr

/-! ### Extraction of an order-8 Freiman homomorphism -/

section Gowers

private lemma multiset_split_of_card_eq {α : Type*} {m : Multiset α} {a b : ℕ}
    (h : m.card = a + b) :
    ∃ m₁ m₂ : Multiset α, m = m₁ + m₂ ∧ m₁.card = a ∧ m₂.card = b := by
  induction m using Quotient.inductionOn with
  | h l =>
    refine ⟨(l.take a : Multiset α), (l.drop a : Multiset α), ?_, ?_, ?_⟩
    · exact ((Multiset.coe_add (l.take a) (l.drop a)).symm.trans
        (congr_arg Multiset.ofList (List.take_append_drop a l))).symm
    · simp only [Multiset.coe_card, List.length_take]
      have hl : l.length = a + b := by simpa using h
      omega
    · simp only [Multiset.coe_card, List.length_drop]
      have hl : l.length = a + b := by simpa using h
      omega

private lemma multiset_sum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} {m : Multiset G} (hm : ∀ x ∈ m, x ∈ S) :
    m.sum ∈ m.card • S := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    refine Finset.add_mem_add (hm a (Multiset.mem_cons_self a m)) ?_
    exact ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)

private lemma nsmul_sub_add_nsmul_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (k : ℕ) {a b : G}
    (ha : a ∈ k • S - k • S) (hb : b ∈ k • S - k • S) :
    a + b ∈ (2 * k) • S - (2 * k) • S := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_sub.mp ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Finset.mem_sub.mp hb
  have heq : (x₁ - y₁) + (x₂ - y₂) = (x₁ + x₂) - (y₁ + y₂) := by abel
  rw [heq]
  have h2k : (2 * k) • S = k • S + k • S := by rw [two_mul, add_nsmul]
  rw [h2k]
  exact Finset.sub_mem_sub (Finset.add_mem_add hx₁ hx₂) (Finset.add_mem_add hy₁ hy₂)

private lemma nsmul_sub_sub_nsmul_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (k : ℕ) {a b : G}
    (ha : a ∈ k • S - k • S) (hb : b ∈ k • S - k • S) :
    a - b ∈ (2 * k) • S - (2 * k) • S := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_sub.mp ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Finset.mem_sub.mp hb
  have heq : (x₁ - y₁) - (x₂ - y₂) = (x₁ + y₂) - (y₁ + x₂) := by abel
  rw [heq]
  have h2k : (2 * k) • S = k • S + k • S := by rw [two_mul, add_nsmul]
  rw [h2k]
  exact Finset.sub_mem_sub (Finset.add_mem_add hx₁ hy₂) (Finset.add_mem_add hy₁ hx₂)

private lemma card_subset_sum_zero_le {n : ℕ} {y : Fin n → ZMod 4} (hy : y ≠ 0) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ ∑ j ∈ J, y j = 0).card ≤
      2 ^ n := by
  have hex : ∃ k : Fin n, y k ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨k, hk⟩ := hex
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0
  let toggle : Finset (Fin n) → Finset (Fin n) :=
    fun J ↦ if k ∈ J then J.erase k else insert k J
  have hinv : Function.Involutive toggle := by
    intro J
    by_cases h : k ∈ J
    · simp [toggle, h]
    · simp [toggle, h]
  have hdisj : Disjoint S (S.image toggle) := by
    rw [Finset.disjoint_left]
    intro J hJS hJim
    obtain ⟨J', hJ'S, rfl⟩ := Finset.mem_image.mp hJim
    have hsum1 : ∑ j ∈ J', y j = 0 := (Finset.mem_filter.mp hJ'S).2
    have hsum2 : ∑ j ∈ toggle J', y j = 0 := (Finset.mem_filter.mp hJS).2
    by_cases h : k ∈ J'
    · simp only [toggle, h, ite_true] at hsum2
      have hadd := Finset.add_sum_erase J' y h
      rw [hsum1, hsum2, add_zero] at hadd
      exact hk hadd
    · simp only [toggle, h, ite_false] at hsum2
      rw [Finset.sum_insert h, hsum1, add_zero] at hsum2
      exact hk hsum2
  have hunion : (S ∪ S.image toggle).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinv.injective,
    ← two_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hunion
  exact hunion

private def subsetSumHom {n t : ℕ} (I : Fin t → Finset (Fin n)) :
    (Fin n → ZMod 4) →+ (Fin t → ZMod 4) where
  toFun y i := ∑ j ∈ I i, y j
  map_zero' := by funext i; simp
  map_add' y₁ y₂ := by funext i; simp [Finset.sum_add_distrib]

private lemma exists_separating_linear_map {n : ℕ} (Y : Finset (Fin n → ZMod 4))
    (h0 : (0 : Fin n → ZMod 4) ∈ Y) :
    ∃ I : Fin (Nat.log 2 Y.card + 1) → Finset (Fin n),
      ∀ y ∈ Y, subsetSumHom I y = 0 → y = 0 := by
  classical
  set t : ℕ := Nat.log 2 Y.card + 1
  let Y₀ : Finset (Fin n → ZMod 4) := Y.erase 0
  have hY₀_lt : Y₀.card < 2 ^ t := by
    have h1 : Y₀.card < Y.card := Finset.card_erase_lt_of_mem h0
    have h2 : Y.card < 2 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y.card
    exact h1.trans h2
  have hsingle : ∀ y ∈ Y₀,
      2 ^ t * ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
        fun I ↦ subsetSumHom I y = 0).card ≤ (2 ^ n) ^ t := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    let good : Finset (Finset (Fin n)) := Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0
    have hfilt : (Finset.univ.filter fun I : Fin t → Finset (Fin n) ↦ subsetSumHom I y = 0) =
        Fintype.piFinset fun _ : Fin t ↦ good := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good,
        funext_iff, subsetSumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow]
    exact Nat.pow_le_pow_left (card_subset_sum_zero_le hy0) t
  have hsum_swap : ∑ I : Fin t → Finset (Fin n),
      (Y₀.filter fun y ↦ subsetSumHom I y = 0).card =
      ∑ y ∈ Y₀, ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
        fun I ↦ subsetSumHom I y = 0).card := by
    calc
      ∑ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card
        = ∑ I : Fin t → Finset (Fin n), ∑ y ∈ Y₀, if subsetSumHom I y = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ y ∈ Y₀, ∑ I : Fin t → Finset (Fin n), if subsetSumHom I y = 0 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ Y₀, ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
            fun I ↦ subsetSumHom I y = 0).card := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
  have hsum_lt : ∑ I : Fin t → Finset (Fin n),
      (Y₀.filter fun y ↦ subsetSumHom I y = 0).card < (2 ^ n) ^ t := by
    have hmul : 2 ^ t * ∑ I : Fin t → Finset (Fin n),
        (Y₀.filter fun y ↦ subsetSumHom I y = 0).card < 2 ^ t * (2 ^ n) ^ t := by
      rw [hsum_swap, Finset.mul_sum]
      calc
        ∑ y ∈ Y₀, 2 ^ t * ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
            fun I ↦ subsetSumHom I y = 0).card
          ≤ ∑ _y ∈ Y₀, (2 ^ n) ^ t := Finset.sum_le_sum hsingle
        _ = Y₀.card * (2 ^ n) ^ t := by rw [Finset.sum_const, smul_eq_mul]
        _ < 2 ^ t * (2 ^ n) ^ t := Nat.mul_lt_mul_of_pos_right hY₀_lt (by positivity)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcard_univ : (Finset.univ : Finset (Fin t → Finset (Fin n))).card = (2 ^ n) ^ t := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
  have hex : ∃ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : (2 ^ n) ^ t ≤ ∑ I : Fin t → Finset (Fin n),
        (Y₀.filter fun y ↦ subsetSumHom I y = 0).card := by
      calc
        (2 ^ n) ^ t = ∑ _I : Fin t → Finset (Fin n), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_univ]
        _ ≤ ∑ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card :=
          Finset.sum_le_sum fun I _ ↦ Nat.one_le_iff_ne_zero.mpr (hall I)
    omega
  obtain ⟨I, hI⟩ := hex
  refine ⟨I, fun y hy hzero ↦ ?_⟩
  by_contra hy0
  have hmem : y ∈ Y₀.filter fun y ↦ subsetSumHom I y = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, hy⟩, hzero⟩
  exact Finset.notMem_empty y (Finset.card_eq_zero.mp hI ▸ hmem)

private lemma exists_heavy_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset α) (g : α → β) :
    ∃ b : β, s.card ≤ Fintype.card β * (s.filter fun p ↦ g p = b).card := by
  have hfib_sum : ∑ b : β, (s.filter fun p ↦ g p = b).card = s.card :=
    (Finset.card_eq_sum_card_fiberwise
      (s := s) (t := (Finset.univ : Finset β)) (f := g)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))).symm
  by_contra hall
  push Not at hall
  have hlt : Fintype.card β * s.card < Fintype.card β * s.card := by
    calc
      Fintype.card β * s.card
        = ∑ b : β, Fintype.card β * (s.filter fun p ↦ g p = b).card := by
          rw [← Finset.mul_sum, hfib_sum]
      _ < ∑ _b : β, s.card := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hall b
      _ = Fintype.card β * s.card := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  omega

private lemma multiset_map_prod_sum {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (φ : α → β) (m : Multiset α) :
    (m.map fun u ↦ (u, φ u)).sum = (m.sum, (m.map φ).sum) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.sum_cons, ih, Prod.mk_add_mk]

private lemma gowers_size_algebra {ξ twon a : ℝ} (hξ : 0 < ξ)
    (hprod : (1 / 4 : ℝ) * ξ * twon ≤ (4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2) * a) :
    ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon ≤ a := by
  have hC_eval : 4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2 = (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have h16384 : (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
    rw [h4, h16384, mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
      ← pow_add]
  rw [hC_eval] at hprod
  have hpow_split : (2 : ℝ) ^ 900 = 4 * (2 : ℝ) ^ 898 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_add]
  have hξ_cancel : ξ ^ 257 * ξ⁻¹ ^ 256 = ξ := by
    rw [show (257 : ℕ) = 1 + 256 by decide, pow_add, pow_one, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hξ.ne', one_pow, mul_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 898 := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256 := by positivity
  have heq : (((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon) * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) =
      (1 / 4 : ℝ) * ξ * twon := by
    rw [hpow_split]
    have hstep : (((1 : ℝ) / (4 * (2 : ℝ) ^ 898)) * ξ ^ 257 * twon) *
        ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) =
        ((1 / 4 : ℝ) * ((2 : ℝ) ^ 898)⁻¹ * (2 : ℝ) ^ 898) * (ξ ^ 257 * ξ⁻¹ ^ 256) * twon := by
      generalize (2 : ℝ) ^ 898 = P
      rw [one_div, mul_inv, ← one_div]
      ring
    rw [hstep, mul_assoc (1 / 4 : ℝ), inv_mul_cancel₀ h2pos.ne', mul_one, hξ_cancel]
  have hmul : (((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon) * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) ≤
      a * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) := by
    rw [heq]
    exact hprod.trans_eq (mul_comm _ _)
  exact le_of_mul_le_mul_right hmul hden_pos

/-- **Order-8 Freiman-homomorphism extraction** with explicit constant `2⁻⁹⁰⁰`: if the graph of
`φ : (ℤ/2ℤ)^n → (ℤ/4ℤ)^n` has additive energy at least `ξ (2^n)³` (`ξ > 0`), then there is a
subset `A ⊆ (ℤ/2ℤ)^n` of cardinality at least `2⁻⁹⁰⁰ ξ²⁵⁷ 2^n` on which `φ` is an order-8 Freiman
homomorphism. -/
theorem gowers_freiman_hom_explicit (n : ℕ) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 4))
    {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : ξ * ((2 ^ n : ℕ) : ℝ) ^ 3 ≤
      (Finset.addEnergy (Finset.univ.image fun x ↦ (x, φ x))
        (Finset.univ.image fun x ↦ (x, φ x)) : ℝ)) :
    ∃ A : Finset (Fin n → ZMod 2),
      IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ ∧
      ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * ((2 ^ n : ℕ) : ℝ) ≤ (A.card : ℝ) := by
  classical
  let Γ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 4)) :=
    Finset.univ.image fun x ↦ (x, φ x)
  have hΓ_card : Γ.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ congr_arg Prod.fst h,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) := by
    rw [hΓ_card]
    exact hQ
  obtain ⟨Γ', hΓ'_sub, hΓ'_size, hΓ'_dbl⟩ := balog_szemeredi_gowers_explicit Γ hξ hE
  have hΓ'_pos : (0 : ℝ) < (Γ'.card : ℝ) := by
    have h2n : (0 : ℝ) < (Γ.card : ℝ) := by rw [hΓ_card]; positivity
    have hlow : 0 < (1 / 4 : ℝ) * ξ * (Γ.card : ℝ) := by positivity
    linarith
  have hΓ'_ne : Γ'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hΓ'_pos)
  have hplu := pluennecke_inequality Γ' hΓ'_ne hΓ'_dbl 16 16
  let C : ℝ := (16384 * ξ⁻¹ ^ 4) ^ 32
  have hC_pos : 0 < C := by positivity
  have hplu' : (((16 • Γ' - 16 • Γ').card : ℝ)) ≤ C * (Γ'.card : ℝ) := by
    simpa [C] using hplu
  let Y : Finset (Fin n → ZMod 4) :=
    Finset.univ.filter fun y ↦ ((0 : Fin n → ZMod 2), y) ∈ 8 • Γ' - 8 • Γ'
  obtain ⟨p₀, hp₀⟩ := hΓ'_ne
  have h0Y : (0 : Fin n → ZMod 4) ∈ Y := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h8 : 8 • p₀ ∈ 8 • Γ' := Finset.nsmul_mem_nsmul hp₀
    have hsub : 8 • p₀ - 8 • p₀ ∈ 8 • Γ' - 8 • Γ' := Finset.sub_mem_sub h8 h8
    have hzero : 8 • p₀ - 8 • p₀ = ((0 : Fin n → ZMod 2), (0 : Fin n → ZMod 4)) := sub_self _
    rwa [hzero] at hsub
  have hY_le_C : (Y.card : ℝ) ≤ C := by
    have hinj : (Γ' ×ˢ Y).card ≤ (16 • Γ' - 16 • Γ').card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ (q.1 - p₀) + (0, q.2)) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_product] at hq
        have hp_mem : q.1 - p₀ ∈ 8 • Γ' - 8 • Γ' := by
          have h1 : q.1 + 7 • p₀ ∈ 8 • Γ' := by
            have h8 : (8 : ℕ) • Γ' = Γ' + 7 • Γ' := by
              rw [show (8 : ℕ) = 1 + 7 by decide, add_nsmul, one_nsmul]
            rw [h8]
            exact Finset.add_mem_add hq.1 (Finset.nsmul_mem_nsmul hp₀)
          have h2 : 8 • p₀ ∈ 8 • Γ' := Finset.nsmul_mem_nsmul hp₀
          have hsub : (q.1 + 7 • p₀) - 8 • p₀ ∈ 8 • Γ' - 8 • Γ' := Finset.sub_mem_sub h1 h2
          have heq : (q.1 + 7 • p₀) - 8 • p₀ = q.1 - p₀ := by
            have h8p : 8 • p₀ = p₀ + 7 • p₀ := by
              rw [show (8 : ℕ) = 1 + 7 by decide, add_nsmul, one_nsmul]
            rw [h8p]; abel
          rwa [heq] at hsub
        have hy_mem : (0, q.2) ∈ 8 • Γ' - 8 • Γ' := (Finset.mem_filter.mp hq.2).2
        have h16 := nsmul_sub_add_nsmul_sub Γ' 8 hp_mem hy_mem
        exact Finset.mem_coe.mpr (by simpa using h16)
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
        have hfst : q₁.1.1 - p₀.1 = q₂.1.1 - p₀.1 := by
          have h1 := congr_arg Prod.fst heq
          simpa using h1
        have hx : q₁.1.1 = q₂.1.1 := sub_left_injective hfst
        have hp1 : q₁.1 ∈ Γ := hΓ'_sub hq₁.1
        have hp2 : q₂.1 ∈ Γ := hΓ'_sub hq₂.1
        obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hp1
        obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hp2
        have hp_eq : q₁.1 = q₂.1 := by
          rw [← hx₁, ← hx₂] at hx ⊢
          dsimp at hx
          rw [hx]
        have hsnd : q₁.1.2 - p₀.2 + q₁.2 = q₂.1.2 - p₀.2 + q₂.2 := congr_arg Prod.snd heq
        rw [hp_eq] at hsnd
        exact Prod.ext hp_eq (add_left_cancel hsnd)
    have hprodR : (Γ'.card : ℝ) * (Y.card : ℝ) ≤ C * (Γ'.card : ℝ) := by
      have h1 : (Γ'.card : ℝ) * (Y.card : ℝ) ≤ ((16 • Γ' - 16 • Γ').card : ℝ) := by
        rw [← Nat.cast_mul, ← Finset.card_product]
        exact_mod_cast hinj
      exact h1.trans hplu'
    nlinarith [hΓ'_pos]
  set t : ℕ := Nat.log 2 Y.card + 1
  obtain ⟨I, hI⟩ := exists_separating_linear_map Y h0Y
  have hI' : ∀ y ∈ Y, subsetSumHom (t := t) I y = 0 → y = 0 := hI
  obtain ⟨b, hb'⟩ := exists_heavy_fiber Γ' (fun p ↦ subsetSumHom (t := t) I p.2)
  have hcard_beta : Fintype.card (Fin t → ZMod 4) = 4 ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hb : Γ'.card ≤ 4 ^ t * (Γ'.filter fun p ↦ subsetSumHom (t := t) I p.2 = b).card := by
    simpa only [hcard_beta] using hb'
  let Γ'b : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 4)) :=
    Γ'.filter fun p ↦ subsetSumHom (t := t) I p.2 = b
  let A : Finset (Fin n → ZMod 2) := Γ'b.image Prod.fst
  have hA_card : A.card = Γ'b.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have h1 := Finset.mem_image.mp (hΓ'_sub (Finset.mem_filter.mp hp₁).1)
    have h2 := Finset.mem_image.mp (hΓ'_sub (Finset.mem_filter.mp hp₂).1)
    obtain ⟨x₁, _, rfl⟩ := h1
    obtain ⟨x₂, _, rfl⟩ := h2
    dsimp at heq
    rw [heq]
  have h2t_le : (2 ^ t : ℝ) ≤ 2 * C := by
    have hY_ne : Y.card ≠ 0 := (Finset.card_pos.mpr ⟨0, h0Y⟩).ne'
    have hpow : 2 ^ Nat.log 2 Y.card ≤ Y.card := Nat.pow_log_le_self 2 hY_ne
    have hpowR : (2 : ℝ) ^ Nat.log 2 Y.card ≤ (Y.card : ℝ) := by exact_mod_cast hpow
    calc
      (2 ^ t : ℝ) = 2 * (2 : ℝ) ^ Nat.log 2 Y.card := by rw [pow_succ, mul_comm]
      _ ≤ 2 * (Y.card : ℝ) := mul_le_mul_of_nonneg_left hpowR (by norm_num)
      _ ≤ 2 * C := by gcongr
  have h4t_le : ((4 ^ t : ℕ) : ℝ) ≤ 4 * C ^ 2 := by
    have h4eq : ((4 ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ 2 := by
      push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4eq]
    have hsq : ((2 : ℝ) ^ t) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) h2t_le 2
    linarith
  have hA_size : ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * ((2 ^ n : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    have hbR : (Γ'.card : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) * (A.card : ℝ) := by
      rw [hA_card]
      exact_mod_cast hb
    have hΓ'R : (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (Γ'.card : ℝ) := by
      simpa [hΓ_card] using hΓ'_size
    have hprod : (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (4 * C ^ 2) * (A.card : ℝ) := by
      calc
        (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (Γ'.card : ℝ) := hΓ'R
        _ ≤ ((4 ^ t : ℕ) : ℝ) * (A.card : ℝ) := hbR
        _ ≤ (4 * C ^ 2) * (A.card : ℝ) := by gcongr
    exact gowers_size_algebra hξ hprod
  have hA_mem : ∀ u ∈ A, (u, φ u) ∈ Γ' ∧ subsetSumHom (t := t) I (φ u) = b := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hp_filt := Finset.mem_filter.mp hp
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hΓ'_sub hp_filt.1)
    have hpeq : p = (p.1, φ p.1) := by rw [← hx]
    rw [hpeq] at hp_filt
    exact hp_filt
  have hFreiman : IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ := by
    refine ⟨Set.mapsTo_univ _ _, ?_⟩
    intro s r hsA hrA hs hr hsum
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := multiset_split_of_card_eq (a := 4) (b := 4) hs
    obtain ⟨r₁, r₂, rfl, hr₁, hr₂⟩ := multiset_split_of_card_eq (a := 4) (b := 4) hr
    have hsum_split : s₁.sum + s₂.sum = r₁.sum + r₂.sum := by
      simpa [Multiset.sum_add] using hsum
    let x : Fin n → ZMod 2 := s₁.sum - r₂.sum
    let y : Fin n → ZMod 4 := (s₁.map φ).sum - (r₂.map φ).sum
    let y' : Fin n → ZMod 4 := (r₁.map φ).sum - (s₂.map φ).sum
    have hx_eq : r₁.sum - s₂.sum = x := by
      dsimp [x]
      exact sub_eq_sub_iff_add_eq_add.mpr hsum_split.symm
    have hmem4 : ∀ m : Multiset (Fin n → ZMod 2), (∀ u ∈ m, u ∈ A) → m.card = 4 →
        (m.sum, (m.map φ).sum) ∈ 4 • Γ' := by
      intro m hm hcard
      have hpair := multiset_sum_mem_nsmul (S := Γ') (m := m.map fun u ↦ (u, φ u)) (fun p hp ↦ by
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hp
        exact (hA_mem u (hm u hu)).1)
      rw [Multiset.card_map, hcard, multiset_map_prod_sum] at hpair
      exact hpair
    have hs₁A : ∀ u ∈ s₁, u ∈ A := fun u hu ↦ hsA (Multiset.mem_add.mpr (Or.inl hu))
    have hs₂A : ∀ u ∈ s₂, u ∈ A := fun u hu ↦ hsA (Multiset.mem_add.mpr (Or.inr hu))
    have hr₁A : ∀ u ∈ r₁, u ∈ A := fun u hu ↦ hrA (Multiset.mem_add.mpr (Or.inl hu))
    have hr₂A : ∀ u ∈ r₂, u ∈ A := fun u hu ↦ hrA (Multiset.mem_add.mpr (Or.inr hu))
    have hxy : (x, y) ∈ 4 • Γ' - 4 • Γ' :=
      Finset.sub_mem_sub (hmem4 s₁ hs₁A hs₁) (hmem4 r₂ hr₂A hr₂)
    have hxy' : (x, y') ∈ 4 • Γ' - 4 • Γ' := by
      rw [← hx_eq]
      exact Finset.sub_mem_sub (hmem4 r₁ hr₁A hr₁) (hmem4 s₂ hs₂A hs₂)
    have hdiffY : y - y' ∈ Y := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h8 := nsmul_sub_sub_nsmul_sub Γ' 4 hxy hxy'
      simpa using h8
    have hmap_sum : ∀ m : Multiset (Fin n → ZMod 2), (∀ u ∈ m, u ∈ A) → m.card = 4 →
        subsetSumHom (t := t) I (m.map φ).sum = 4 • b := by
      intro m hm hcard
      rw [map_multiset_sum, Multiset.map_map]
      have hcongr : m.map (subsetSumHom (t := t) I ∘ φ) = Multiset.replicate m.card b := by
        refine Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun c hc ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hc
        exact (hA_mem u (hm u hu)).2
      rw [hcongr, hcard, Multiset.sum_replicate]
    have hΦ_zero : subsetSumHom (t := t) I (y - y') = 0 := by
      rw [map_sub]
      have hy0 : subsetSumHom (t := t) I y = 0 := by
        dsimp [y]
        rw [map_sub, hmap_sum s₁ hs₁A hs₁, hmap_sum r₂ hr₂A hr₂, sub_self]
      have hy'0 : subsetSumHom (t := t) I y' = 0 := by
        dsimp [y']
        rw [map_sub, hmap_sum r₁ hr₁A hr₁, hmap_sum s₂ hs₂A hs₂, sub_self]
      rw [hy0, hy'0, sub_self]
    have hy_eq : y = y' := sub_eq_zero.mp (hI' (y - y') hdiffY hΦ_zero)
    rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
    exact sub_eq_sub_iff_add_eq_add.mp hy_eq
  exact ⟨A, hFreiman, hA_size⟩

/-- **Order-8 Freiman-homomorphism extraction**: universal-constant formulation. -/
theorem gowers_freiman_hom :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 4)) (ξ : ℝ),
        0 < ξ →
        ξ * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 ≤
          (Finset.addEnergy (Finset.univ.image fun x ↦ (x, φ x))
            (Finset.univ.image fun x ↦ (x, φ x)) : ℝ) →
        ∃ A : Finset (Fin n → ZMod 2),
          IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ ∧
          c * ξ ^ 257 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (A.card : ℝ) := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 900, by positivity, fun n φ ξ hξ hQ ↦ ?_⟩
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard] at hQ ⊢
  exact gowers_freiman_hom_explicit n φ hξ hQ

end Gowers

/-! ### Coset rigidity of order-4 Freiman homomorphisms -/

/-- Any order-4 Freiman homomorphism `φ : A → (ℤ/4ℤ)^n` on `A ⊆ (ℤ/2ℤ)^n` takes values inside a
single coset `s + {0, 2}^n`. -/
theorem freiman_hom_zmod2_zmod4_coset {n : ℕ} {A : Set (Fin n → ZMod 2)}
    {φ : (Fin n → ZMod 2) → (Fin n → ZMod 4)}
    (hφ : IsAddFreimanHom 4 A Set.univ φ) :
    ∃ s : Fin n → ZMod 4, ∀ x ∈ A, φ x ∈ s +ᵥ evenVecSet n := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  refine ⟨φ a, fun x hx ↦ ?_⟩
  let u : Multiset (Fin n → ZMod 2) := x ::ₘ x ::ₘ a ::ₘ a ::ₘ 0
  let v : Multiset (Fin n → ZMod 2) := a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0
  have huA : ∀ z ∈ u, z ∈ A := by
    intro z hz
    simp only [u, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hvA : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp only [v, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact ha
  have hu_card : u.card = 4 := by simp [u]
  have hv_card : v.card = 4 := by simp [v]
  have hsum_eq : u.sum = v.sum := by
    funext i
    simp only [u, v, Multiset.sum_cons, Multiset.sum_zero, add_zero, Pi.add_apply]
    have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by
      apply ZMod.val_injective
      have hlt := z.val_lt
      rw [ZMod.val_add, ZMod.val_zero]
      omega
    rw [← add_assoc, h2, zero_add, h2, ← add_assoc, h2, zero_add]
  have hmap := hφ.map_sum_eq_map_sum huA hvA hu_card hv_card hsum_eq
  simp only [u, v, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, add_zero] at hmap
  have h2 : (2 : ℕ) • (φ x - φ a) = 0 := by
    funext i
    have hi := congr_fun hmap i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, two_nsmul] at hi ⊢
    have hcancel : φ x i + φ x i = φ a i + φ a i := by
      have h1 : (φ x i + φ x i) + (φ a i + φ a i) = (φ a i + φ a i) + (φ a i + φ a i) := by
        simpa [add_assoc] using hi
      exact add_right_cancel h1
    calc
      (φ x i - φ a i) + (φ x i - φ a i) = (φ x i + φ x i) - (φ a i + φ a i) := by abel
      _ = 0 := by rw [hcancel, sub_self]
  have heven : φ x - φ a ∈ evenVecSet n := mem_evenVecSet_iff_two_nsmul_eq_zero.mpr h2
  exact ⟨φ x - φ a, heven, add_sub_cancel (φ a) (φ x)⟩

end Cslib
