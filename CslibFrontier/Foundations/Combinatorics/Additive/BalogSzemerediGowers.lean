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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers Theorem and Freiman-Homomorphism Extraction

This module establishes quantitative additive-combinatorics tools for finite abelian groups under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Graph additive energy & difference-representation identity** (`addEnergy_image_graph_eq_card`,
  `addEnergy_eq_sum_sub_sq`): quadruple characterization of `E[graph(φ|_S)]` for any finite set `S`
  and map `φ : G → H`, and `E[A, B] = ∑ d ∈ A - B, r_{A - B}(d)²`.
* **Cauchy–Schwarz reduction from three-term additive equations** (`test_to_additive_nat`): any
  triple of maps `F, G, H : A → B` on a finite abelian group `A` satisfies
  `#{(x, y) | F x + G y + H (-(x + y)) = 0} ^ 4 ≤ |A| ^ 5 * E[graph(F)]`, using Mathlib's
  `Finset.addEnergy` on the graph `{(x, F x) | x ∈ A}`.
* **Balog–Szemerédi–Gowers theorem** (`balog_szemeredi_gowers_explicit`, `balog_szemeredi_gowers`):
  any finite subset `Γ` of an abelian group with additive energy at least `ξ |Γ|³` contains a
  subset `Γ' ⊆ Γ` of size at least `(1 / 4) ξ |Γ|` with difference-set doubling
  `|Γ' - Γ'| ≤ 16384 ξ⁻⁴ |Γ'|`.
* **Plünnecke–Ruzsa inequality & Ruzsa covering** (`card_nsmul_sub_nsmul_le_of_card_add_le_nat`,
  `exists_ruzsa_covering_nsmul_sub_nsmul`): natural-valued sumset/difference-set bounds and
  iterated-sumset covering via Mathlib's `Finset.ruzsa_covering_add`.
* **Torsion Freiman bound over `𝔽₂`** (`card_submodule_span_le_of_doubling`): any nonempty finite
  subset `A` of a finite `𝔽₂`-vector space with `|A + A| ≤ K |A|` generates a subspace of
  cardinality at most `K · 2 ^ ⌊K⁴⌋ · |A|`.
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
* `card_submodule_span_le_of_doubling`: foundational torsion Freiman bound over finite `𝔽₂`-vector
  spaces via Plünnecke–Ruzsa and `Finset.ruzsa_covering_add`.
* `gowers_freiman_hom_explicit` / `gowers_freiman_hom`: documented self-contained extraction step
  combining BSG, Mathlib's Plünnecke–Ruzsa inequality, and linear-algebraic subset-sum hashing to
  produce an order-8 Freiman homomorphism with explicit constant `2⁻⁹⁰⁰` and exponent `257`.

## Main definitions

* `Cslib.evenVecSet`

## Main results

* `Cslib.addEnergy_image_graph_eq_card`
* `Cslib.addEnergy_eq_sum_sub_sq`
* `Cslib.test_to_additive_nat`
* `Cslib.balog_szemeredi_gowers_explicit`
* `Cslib.balog_szemeredi_gowers`
* `Cslib.card_nsmul_sub_nsmul_le_of_card_add_le_nat`
* `Cslib.exists_ruzsa_covering_nsmul_sub_nsmul`
* `Cslib.card_submodule_span_le_of_doubling`
* `Cslib.gowers_freiman_hom_explicit`
* `Cslib.gowers_freiman_hom`
* `Cslib.freiman_hom_zmod2_zmod4_coset`
-/

public section

namespace Cslib

open Finset
open scoped Pointwise

/-! ### Graph additive energy and `{0, 2}^n ⊆ (ℤ/4ℤ)^n` -/

/-- Ordered-quadruple characterization of the additive energy of the graph `{(x, φ x) | x ∈ S}`
for any finite subset `S` and map `φ : G → H`. -/
theorem addEnergy_image_graph_eq_card {G H : Type*} [Add G] [Add H]
    [DecidableEq G] [DecidableEq H] (S : Finset G) (φ : G → H) :
    Finset.addEnergy (S.image fun x ↦ (x, φ x)) (S.image fun x ↦ (x, φ x)) =
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun ((a, b), (c, d)) ↦
        a + b = c + d ∧ φ a + φ b = φ c + φ d).card := by
  rw [Finset.addEnergy_eq_card_filter]
  refine card_nbij' (fun w ↦ ((w.1.1.1, w.1.2.1), (w.2.1.1, w.2.2.1)))
    (fun q ↦ (((q.1.1, φ q.1.1), (q.1.2, φ q.1.2)), ((q.2.1, φ q.2.1), (q.2.2, φ q.2.2))))
    ?_ ?_ ?_ ?_
  all_goals simp +contextual [Set.MapsTo, Set.LeftInvOn, Prod.ext_iff]

/-- Difference-representation formula for additive energy in any abelian group:
`E[A, B] = ∑ d ∈ A - B, #{p ∈ A ×ˢ B | p.1 - p.2 = d}²`. -/
theorem addEnergy_eq_sum_sub_sq {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    Finset.addEnergy A B = ∑ d ∈ A - B, ((A ×ˢ B).filter fun p ↦ p.1 - p.2 = d).card ^ 2 := by
  set S := ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun w ↦ w.1.1 - w.1.2 = w.2.1 - w.2.2
  have hS : Finset.addEnergy A B = S.card := by
    rw [Finset.addEnergy_eq_card_filter]
    refine card_nbij' (fun w ↦ ((w.1.1, w.2.2), (w.2.1, w.1.2)))
      (fun w ↦ ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    all_goals simp +contextual [S, Set.MapsTo, sub_eq_sub_iff_add_eq_add]
  rw [hS, ← filter_true_of_mem (s := S) (p := fun w ↦ w.1.1 - w.1.2 ∈ A - B)
      (by simp +contextual [S, sub_mem_sub]),
    ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sq, ← card_product]
  congr 1
  ext
  simp only [S, mem_filter, mem_product]
  grind

/-- Fiberwise cardinality of a filtered product over its first coordinate. -/
private theorem card_filter_prod_eq_sum_fst {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] :
    (Finset.univ.filter fun t : α × β ↦ p t.1 t.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ p a b).card := by
  simp only [card_filter, Fintype.sum_prod_type]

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
  have h4 : ∀ a : ZMod 4, (a = 0 ∨ a = 2) ↔ (2 : ℕ) • a = 0 := by decide
  rw [mem_evenVecSet_iff, funext_iff]
  exact forall_congr' fun i ↦ h4 (v i)

/-- Membership in a coset `s + {0, 2}^n` is equivalent to `2 • (v - s) = 0`. -/
theorem mem_vadd_evenVecSet_iff {n : ℕ} {s v : Fin n → ZMod 4} :
    v ∈ s +ᵥ evenVecSet n ↔ (2 : ℕ) • (v - s) = 0 := by
  rw [← mem_evenVecSet_iff_two_nsmul_eq_zero, Set.mem_vadd_set]
  exact ⟨fun ⟨_, ha, h⟩ ↦ by simpa [← h] using ha, fun h ↦ ⟨v - s, h, add_sub_cancel s v⟩⟩

/-- Computable decidability of membership in a coset `s + {0, 2}^n ⊆ (ℤ/4ℤ)^n`. -/
instance instDecidableMemVAddEvenVecSet {n : ℕ} (s v : Fin n → ZMod 4) :
    Decidable (v ∈ s +ᵥ evenVecSet n) :=
  decidable_of_iff ((2 : ℕ) • (v - s) = 0) mem_vadd_evenVecSet_iff.symm

/-! ### Three-term additive equations to additive quadruples -/

/-- Cauchy–Schwarz bound for fiberwise-filtered products: if `p a b₁` and `p a b₂` imply
`q a (b₁, b₂)`, then `#{(a, b) | p a b}² ≤ |α| · #{(a, (b₁, b₂)) | q a (b₁, b₂)}`. -/
private lemma card_filter_prod_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) (q : α → β × β → Prop)
    [∀ a, DecidablePred (p a)] [∀ a, DecidablePred (q a)]
    (himp : ∀ a b₁ b₂, p a b₁ → p a b₂ → q a (b₁, b₂)) :
    (Finset.univ.filter fun t : α × β ↦ p t.1 t.2).card ^ 2 ≤
      Fintype.card α * (Finset.univ.filter fun t : α × (β × β) ↦ q t.1 t.2).card := by
  rw [card_filter_prod_eq_sum_fst p, card_filter_prod_eq_sum_fst q]
  have hcs : (∑ a : α, #{b : β | p a b}) ^ 2 ≤ Fintype.card α * ∑ a : α, #{b : β | p a b} ^ 2 := by
    simpa [card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun a ↦ #{b : β | p a b})
  refine hcs.trans (Nat.mul_le_mul_left _ (sum_le_sum fun a _ ↦ ?_))
  rw [sq, ← card_product]
  exact card_le_card fun ⟨b₁, b₂⟩ h ↦ by
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    exact himp a b₁ b₂ h.1 h.2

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
  let E : ℕ := Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
    (Finset.univ.image fun x : A ↦ (x, F x))
  let S₁ : ℕ := (Finset.univ.filter fun t : (A × A) × A ↦
    F t.2 - F (t.2 + t.1.1 - t.1.2) = H t.1.2 - H t.1.1).card
  have hcov1 : (Finset.univ.filter fun t : A × (A × A) ↦
      F t.2.1 - F t.2.2 = H (-(t.2.2 + t.1)) - H (-(t.2.1 + t.1))).card = S₁ := by
    refine card_nbij' (fun t ↦ ((-(t.2.1 + t.1), -(t.2.2 + t.1)), t.2.1))
      (fun s ↦ (-(s.2 + s.1.1), (s.2, s.2 + s.1.1 - s.1.2))) ?_ ?_ ?_ ?_ <;>
      simp [Set.MapsTo, Set.LeftInvOn]
  have hM2_le : M ^ 2 ≤ N * S₁ := by
    rw [show M = (Finset.univ.filter fun t : A × A ↦
          F t.2 + G t.1 + H (-(t.2 + t.1)) = 0).card from card_equiv (.prodComm _ _) (by simp),
      ← hcov1]
    refine card_filter_prod_sq_le (fun y x ↦ F x + G y + H (-(x + y)) = 0)
      (fun y p ↦ F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y))) fun y x₁ x₂ h₁ h₂ ↦ ?_
    grind
  have hcov2 : (Finset.univ.filter fun t : (A × A) × (A × A) ↦
      F t.2.1 - F (t.2.1 + t.1.1 - t.1.2) = F t.2.2 - F (t.2.2 + t.1.1 - t.1.2)).card =
      N * E := by
    rw [show N = (Finset.univ : Finset A).card from Finset.card_univ.symm,
      show E = _ from by
        simpa only [univ_product_univ] using addEnergy_image_graph_eq_card Finset.univ F,
      ← Finset.card_product]
    refine card_nbij'
      (fun t ↦ (t.1.2, ((t.2.1, t.2.2 + t.1.1 - t.1.2), (t.2.2, t.2.1 + t.1.1 - t.1.2))))
      (fun w ↦ ((w.1 + (w.2.2.2 - w.2.1.1), w.1), (w.2.1.1, w.2.2.1))) ?_ ?_ ?_ ?_
    · simp [Set.MapsTo]; grind
    · rintro ⟨u, ⟨a, b⟩, ⟨c, e⟩⟩ hw
      simp only [coe_product, coe_filter, coe_univ, Set.mem_prod, Set.mem_univ,
        Set.mem_ofPred_eq, mem_univ, true_and] at hw ⊢
      rw [show a + (u + (e - a)) - u = e by abel, show c + (u + (e - a)) - u = b by grind]
      exact sub_eq_sub_iff_add_eq_add.mpr hw.2
    all_goals simp [Set.LeftInvOn, Prod.ext_iff]; grind
  have hS1_sq : S₁ ^ 2 ≤ N ^ 2 * (N * E) := by
    simpa only [Fintype.card_prod, sq, hcov2] using card_filter_prod_sq_le
      (fun (p : A × A) (x : A) ↦ F x - F (x + p.1 - p.2) = H p.2 - H p.1)
      (fun (p q : A × A) ↦ F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2))
      fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm
  calc M ^ 4 = (M ^ 2) ^ 2 := by ring
    _ ≤ (N * S₁) ^ 2 := Nat.pow_le_pow_left hM2_le 2
    _ = N ^ 2 * S₁ ^ 2 := by ring
    _ ≤ N ^ 2 * (N ^ 2 * (N * E)) := Nat.mul_le_mul_left _ hS1_sq
    _ = N ^ 5 * E := by ring

/-! ### Balog–Szemerédi–Gowers theorem -/

section BSG

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Number of representations `d = a - b` with `a, b ∈ Γ`. -/
private def diffRep (Γ : Finset G) (d : G) : ℕ :=
  ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = d).card

/-- The elements `a ∈ Γ` with `a - x ∈ Γ`; it has `diffRep Γ x` elements. -/
private def diffSlice (Γ : Finset G) (x : G) : Finset G :=
  Γ.filter fun a ↦ a - x ∈ Γ

private lemma diffSlice_subset (Γ : Finset G) (x : G) : diffSlice Γ x ⊆ Γ :=
  Finset.filter_subset _ _

private lemma diffSlice_card_eq_diffRep (Γ : Finset G) (x : G) :
    #(diffSlice Γ x) = diffRep Γ x := by
  refine card_nbij' (fun a ↦ (a, a - x)) Prod.fst ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, diffSlice, sub_eq_iff_eq_add]

private lemma diffRep_neg (Γ : Finset G) (d : G) : diffRep Γ (-d) = diffRep Γ d :=
  card_equiv (.prodComm _ _) fun ⟨x, y⟩ ↦ by
    simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk,
      and_comm, ← neg_sub x y, neg_eq_iff_eq_neg]

private lemma sum_diffRep_eq_card_sq (Γ : Finset G) :
    ∑ d ∈ Γ - Γ, diffRep Γ d = #Γ ^ 2 := by
  rw [sq, ← card_product, ← filter_true_of_mem (s := Γ ×ˢ Γ)
    (p := fun p : G × G ↦ p.1 - p.2 ∈ Γ - Γ) (by simp +contextual [sub_mem_sub]),
    ← sum_card_fiberwise_eq_card_filter]
  rfl

private lemma sum_bad_pairs_eq (Γ : Finset G) (B : Finset (G × G)) (hB : B ⊆ Γ ×ˢ Γ) :
    ∑ x ∈ Γ - Γ, #((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)) =
      ∑ p ∈ B, diffRep Γ (p.1 - p.2) := by
  simp_rw [filter_mem_eq_inter, inter_comm _ B, ← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← card_filter]
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp (hB hp)
  refine card_nbij' (fun x ↦ (p.1 - x, p.2 - x)) (fun q ↦ p.1 - q.1) ?_ ?_ ?_ ?_
  · simp +contextual [Set.MapsTo, diffSlice]
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_filter, Set.mem_ofPred_eq, diffSlice] at h ⊢
    refine ⟨sub_mem_sub hp₁ h.1.1, ⟨hp₁, by simpa using h.1.1⟩, ⟨hp₂, ?_⟩⟩
    exact (show p.2 - (p.1 - a) = b by grind) ▸ h.1.2
  · simp [Set.LeftInvOn]
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    ext <;> grind

/-- Final arithmetic of the BSG bound: from `d · (u / 2) (ξ n / 32)² ≤ n⁴`, `u > ξ n / 2` and
`g > u / 2`, deduce `d ≤ 16384 ξ⁻⁴ g`. -/
private lemma bsg_final_algebra {n u g d ξ : ℝ} (hn : 0 < n) (hu : 0 < u) (hξ : 0 < ξ)
    (hu_low : ξ / 2 * n < u) (hg_low : u / 2 < g)
    (hprod : d * (u / 2 * (ξ / 32 * n) ^ 2) ≤ n ^ 4) :
    d ≤ 16384 * ξ⁻¹ ^ 4 * g := by
  have h₁ : d * u * ξ ^ 2 ≤ 2048 * n ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : 0 < n ^ 2)
  have h₂ : (ξ * n) ^ 2 < 4 * u ^ 2 := by nlinarith [mul_pos hξ hn]
  have h₃ : d * ξ ^ 4 ≤ 8192 * u :=
    le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ξ)]) hu
  rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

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
  set n : ℝ := (#Γ : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.mpr hΓ.card_pos
  -- `B`: pairs of `Γ` whose difference has fewer than `ξ n / 32` representations.
  let B : Finset (G × G) := (Γ ×ˢ Γ).filter fun p ↦ (diffRep Γ (p.1 - p.2) : ℝ) < ξ / 32 * n
  let bad : G → ℕ := fun x ↦ #((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B))
  have hsum_bad : ∑ x ∈ Γ - Γ, (bad x : ℝ) ≤ ξ / 32 * n ^ 3 :=
    calc ∑ x ∈ Γ - Γ, (bad x : ℝ) = ∑ p ∈ B, (diffRep Γ (p.1 - p.2) : ℝ) := by
          exact_mod_cast sum_bad_pairs_eq Γ B (filter_subset _ _)
      _ ≤ #B • (ξ / 32 * n) := sum_le_card_nsmul _ _ _ fun _ hp ↦ (mem_filter.mp hp).2.le
      _ ≤ n ^ 2 * (ξ / 32 * n) := by
          rw [nsmul_eq_mul, hn_def]
          gcongr
          exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_product, sq])
      _ = ξ / 32 * n ^ 3 := by ring
  -- Averaging over `x ∈ Γ - Γ`: some slice `U = Γ ∩ (Γ + x)` is large and has few bad pairs.
  obtain ⟨x, -, hx⟩ : ∃ x ∈ Γ - Γ,
      8 * (bad x : ℝ) + ξ / 2 * n * diffRep Γ x < (diffRep Γ x : ℝ) ^ 2 :=
    exists_lt_of_sum_lt <| by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        show ∑ x ∈ Γ - Γ, (diffRep Γ x : ℝ) ^ 2 = addEnergy Γ Γ by
          exact_mod_cast (addEnergy_eq_sum_sub_sq Γ Γ).symm,
        show ∑ x ∈ Γ - Γ, (diffRep Γ x : ℝ) = n ^ 2 by
          rw [hn_def]; exact_mod_cast sum_diffRep_eq_card_sq Γ]
      nlinarith [show 0 < ξ * n ^ 3 by positivity]
  rw [← diffSlice_card_eq_diffRep] at hx
  set U := diffSlice Γ x
  have hU_lower : ξ / 2 * n < #U := by
    nlinarith [(bad x).cast_nonneg (α := ℝ), (#U).cast_nonneg (α := ℝ)]
  have hU_pos : 0 < (#U : ℝ) := (by positivity : 0 < ξ / 2 * n).trans hU_lower
  -- `Γ'`: elements of `U` in fewer than `|U| / 4` bad pairs; by Markov, `|Γ'| > |U| / 2`.
  let badDeg : G → ℕ := fun a ↦ #(U.filter fun c ↦ (a, c) ∈ B)
  let Γ' := U.filter fun a ↦ (badDeg a : ℝ) < #U / 4
  have hΓ'_sub : Γ' ⊆ Γ := (filter_subset _ _).trans (diffSlice_subset Γ x)
  have hΓ'_large : (#U : ℝ) / 2 < #Γ' := by
    have hmarkov : #(U.filter fun a ↦ ¬ (badDeg a : ℝ) < #U / 4) * ((#U : ℝ) / 4) ≤ bad x := by
      rw [← nsmul_eq_mul, show (bad x : ℝ) = ∑ a ∈ U, (badDeg a : ℝ) by
        exact_mod_cast (by simp only [badDeg, bad, card_filter, sum_product]; rfl :
          bad x = ∑ a ∈ U, badDeg a)]
      exact (card_nsmul_le_sum _ _ _ fun _ ha ↦ not_lt.mp (mem_filter.mp ha).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
    have hsplit : (#Γ' : ℝ) + #(U.filter fun a ↦ ¬ (badDeg a : ℝ) < #U / 4) = #U := by
      exact_mod_cast card_filter_add_card_filter_not (s := U) _
    nlinarith [show 0 < ξ / 2 * n * #U by positivity]
  -- Every `d = a - b ∈ Γ' - Γ'` has at least `(|U| / 2) (ξ n / 32)²` representations through `U`.
  let Q : G → ℕ := fun d ↦
    #(((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦ (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d)
  have hQ : ∀ d ∈ Γ' - Γ', #U / 2 * (ξ / 32 * n) ^ 2 ≤ Q d := fun d hd ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    let C := U.filter fun c ↦ (a, c) ∉ B ∧ (b, c) ∉ B
    have hcov : (#U : ℝ) ≤ #C + badDeg a + badDeg b := by
      exact_mod_cast (card_le_card fun c hc ↦ by simp only [C, mem_union, mem_filter]; tauto).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    let fiber (c : G) :=
      ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = a - c) ×ˢ ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = c - b)
    have hsig : ∑ c ∈ C, #(fiber c) ≤ Q (a - b) := by
      rw [← card_sigma]
      refine card_le_card_of_injOn Sigma.snd (fun ⟨_, q⟩ hq ↦ ?_) fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hq ↦ ?_
      · simp only [mem_coe, mem_sigma, mem_product, mem_filter, fiber] at hq ⊢
        exact ⟨⟨hq.2.1.1, hq.2.2.1⟩, by rw [hq.2.1.2, hq.2.2.2]; abel⟩
      · subst hq
        simp only [mem_coe, mem_sigma, mem_product, mem_filter, fiber] at h₁ h₂
        exact Sigma.ext (sub_right_injective (h₁.2.1.2.symm.trans h₂.2.1.2)) (heq_of_eq rfl)
    have hrep {u c : G} (hu : u ∈ Γ') (hc : c ∈ U) (hnc : (u, c) ∉ B) :
        ξ / 32 * n ≤ diffRep Γ (u - c) := by
      simpa [B, hΓ'_sub hu, diffSlice_subset Γ x hc] using hnc
    have hgood : ∀ c ∈ C, (ξ / 32 * n) ^ 2 ≤ (#(fiber c) : ℝ) := fun c hc ↦ by
      obtain ⟨hcU, hac, hbc⟩ := mem_filter.mp hc
      rw [card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hrep ha hcU hac)
        (show ξ / 32 * n ≤ diffRep Γ (c - b) from
          (neg_sub b c ▸ diffRep_neg Γ (b - c)).symm ▸ hrep hb hcU hbc)
        (by positivity) (Nat.cast_nonneg _)
    calc #U / 2 * (ξ / 32 * n) ^ 2 ≤ #C • (ξ / 32 * n) ^ 2 := by
          rw [nsmul_eq_mul]
          gcongr
          linarith [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
      _ ≤ ∑ c ∈ C, (#(fiber c) : ℝ) := card_nsmul_le_sum _ _ _ hgood
      _ ≤ Q (a - b) := by exact_mod_cast hsig
  refine ⟨Γ', hΓ'_sub, by linarith, bsg_final_algebra hn hU_pos hξ hU_lower hΓ'_large ?_⟩
  calc ((Γ' - Γ').card : ℝ) * (#U / 2 * (ξ / 32 * n) ^ 2)
      ≤ ∑ d ∈ Γ' - Γ', (Q d : ℝ) := by rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hQ
    _ ≤ n ^ 4 := by
      rw [hn_def]
      exact_mod_cast (sum_card_fiberwise_eq_card_filter (s := (Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ))
        (t := Γ' - Γ') (g := fun q ↦ (q.1.1 - q.1.2) + (q.2.1 - q.2.2))).trans_le
        ((card_filter_le _ _).trans_eq (by simp only [card_product]; ring))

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

/-! ### Plünnecke–Ruzsa inequalities and Ruzsa covering -/

/-- **Real-valued Plünnecke–Ruzsa inequality (sumset form)**: if `|A + B| ≤ K |A|` for a nonempty
finite subset `A` of an abelian group, then `|m • B - r • B| ≤ K ^ (m + r) * |A|`. -/
private theorem card_nsmul_sub_nsmul_le_of_card_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : ((A + B).card : ℝ) ≤ K * (A.card : ℝ))
    (m r : ℕ) :
    ((m • B - r • B).card : ℝ) ≤ K ^ (m + r) * (A.card : ℝ) := by
  have hq : (((m • B - r • B).card : ℚ≥0) : ℝ) ≤
      (((((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (m + r) * (A.card : ℚ≥0) : ℚ≥0) : ℝ) := by
    exact_mod_cast Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m r
  simp only [NNRat.cast_pow, NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hA.card_pos)).mpr hK) _)
    (Nat.cast_nonneg _))

/-- **Real-valued Plünnecke–Ruzsa inequality (difference form)**: if `|A - B| ≤ K |A|` for a
nonempty finite subset `A` of an abelian group, then `|m • B - r • B| ≤ K ^ (m + r) * |A|`. -/
private theorem card_nsmul_sub_nsmul_le_of_card_sub_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : ((A - B).card : ℝ) ≤ K * (A.card : ℝ))
    (m r : ℕ) :
    ((m • B - r • B).card : ℝ) ≤ K ^ (m + r) * (A.card : ℝ) := by
  rw [← Finset.card_neg, neg_sub', ← neg_nsmul, ← neg_nsmul]
  exact card_nsmul_sub_nsmul_le_of_card_add_le hA (by rwa [← sub_eq_add_neg]) m r

/-- **Natural-valued Plünnecke–Ruzsa inequality**: if `|A + B| ≤ K * |A|` for a nonempty finite
subset `A` of an abelian group, then `|m • B - r • B| ≤ K ^ (m + r) * |A|`. -/
theorem card_nsmul_sub_nsmul_le_of_card_add_le_nat {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℕ} (hK : (A + B).card ≤ K * A.card) (m r : ℕ) :
    (m • B - r • B).card ≤ K ^ (m + r) * A.card := by
  exact_mod_cast card_nsmul_sub_nsmul_le_of_card_add_le hA (K := (K : ℝ)) (by exact_mod_cast hK) m r

/-- **Ruzsa's covering lemma on iterated sum-difference sets**: if `|A + B| ≤ K |A|` with `A`
nonempty and `|A| ≤ |B|`, then `m • B - r • B` is covered by `T + (B - B)` for some
`T ⊆ m • B - r • B` of cardinality at most `⌊K ^ (m + r + 1)⌋₊`. -/
theorem exists_ruzsa_covering_nsmul_sub_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hAB : A.card ≤ B.card) {K : ℝ}
    (hK : ((A + B).card : ℝ) ≤ K * (A.card : ℝ)) (m r : ℕ) :
    ∃ T ⊆ m • B - r • B,
      T.card ≤ Nat.floor (K ^ (m + r + 1)) ∧ m • B - r • B ⊆ T + (B - B) := by
  have hB : B.Nonempty := Finset.card_pos.mp (hA.card_pos.trans_le hAB)
  have hK0 : 0 ≤ K := by
    have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) (A + B).card]
  have hbound : (((m • B - r • B) + B).card : ℝ) ≤ K ^ (m + r + 1) * (B.card : ℝ) := by
    rw [sub_add_eq_add_sub, ← succ_nsmul]
    refine (card_nsmul_sub_nsmul_le_of_card_add_le hA hK (m + 1) r).trans ?_
    rw [show m + 1 + r = m + r + 1 by omega]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hAB) (pow_nonneg hK0 _)
  obtain ⟨T, hTsub, hTcard, hTcov⟩ := Finset.ruzsa_covering_add hB hbound
  exact ⟨T, hTsub, Nat.le_floor hTcard, hTcov⟩

/-! ### Foundational Torsion Freiman Bound over `𝔽₂` -/

/-- Every element in the `ZMod p`-submodule generated by a finite set `A` lies in `k • A` for some
`k : ℕ`. -/
private theorem mem_nsmul_of_mem_span_zmod {p : ℕ} [NeZero p] {E : Type*} [AddCommGroup E]
    [Module (ZMod p) E] [DecidableEq E] {A : Finset E} {x : E}
    (hx : x ∈ Submodule.span (ZMod p) (A : Set E)) :
    ∃ k : ℕ, x ∈ k • A := by
  obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hx
  have hsum : ∀ s : Finset E, s ⊆ A → (∑ a ∈ s, f a • a) ∈ (∑ a ∈ s, (f a).val) • A := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul,
        show f a • a = (f a).val • a by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]]
      exact add_mem_add (nsmul_mem_nsmul (hs (mem_insert_self a s)))
        (ih (Subset.trans (subset_insert a s) hs))
  exact ⟨∑ a ∈ A, (f a).val, hsum A Subset.rfl⟩

/-- **Foundational torsion Freiman bound over `𝔽₂`**: if `A` is a nonempty finite subset of a
finite `𝔽₂`-vector space with `|A + A| ≤ K |A|`, then the `𝔽₂`-linear span of `A` has cardinality
at most `K * 2 ^ ⌊K ^ 4⌋₊ * |A|`. -/
theorem card_submodule_span_le_of_doubling {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (A : Finset E) (hA : A.Nonempty) {K : ℝ}
    (hdouble : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    [DecidablePred fun x : E ↦ x ∈ Submodule.span (ZMod 2) (A : Set E)] :
    ((univ.filter fun x : E ↦ x ∈ Submodule.span (ZMod 2) (A : Set E)).card : ℝ) ≤
      K * (2 : ℝ) ^ Nat.floor (K ^ 4) * (A.card : ℝ) := by
  obtain ⟨T, -, hTcard, hTcov⟩ := exists_ruzsa_covering_nsmul_sub_nsmul hA le_rfl hdouble 2 1
  let spanT : Finset E := (univ : Finset (T → ZMod 2)).image fun c ↦ ∑ t : T, c t • t.val
  have hmem_spanT : ∀ y : E, y ∈ spanT ↔ y ∈ Submodule.span (ZMod 2) (T : Set E) := fun y ↦ by
    simp only [spanT, mem_image, mem_univ, true_and, Submodule.mem_span_finset']
  have hspanT_card : spanT.card ≤ 2 ^ T.card :=
    card_image_le.trans (by simp [ZMod.card])
  have hnsmul_sub : ∀ k : ℕ, k • A ⊆ spanT + (A - A) := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨a₀, ha₀⟩ := hA
      intro x hx
      rw [zero_nsmul, mem_zero] at hx
      subst hx
      exact zero_add (0 : E) ▸ add_mem_add
        ((hmem_spanT 0).mpr (Submodule.zero_mem _)) (sub_self a₀ ▸ sub_mem_sub ha₀ ha₀)
    | succ k ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp hx
      obtain ⟨s, hs, w, hw, rfl⟩ := mem_add.mp (ih hy)
      have hwa : w + a ∈ 2 • A - 1 • A := by
        rw [two_nsmul, one_nsmul, ← sub_add_eq_add_sub]
        exact add_mem_add hw ha
      obtain ⟨t, ht, w', hw', htw'⟩ := mem_add.mp (hTcov hwa)
      have hs' : s + t ∈ spanT := (hmem_spanT _).mpr
        (Submodule.add_mem _ ((hmem_spanT s).mp hs) (Submodule.subset_span ht))
      simpa only [add_assoc, htw'] using add_mem_add hs' hw'
  have hsub : (univ.filter fun x : E ↦ x ∈ Submodule.span (ZMod 2) (A : Set E)) ⊆
      spanT + (A - A) := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_nsmul_of_mem_span_zmod (mem_filter.mp hx).2
    exact hnsmul_sub k hxk
  have hneg : ∀ a : E, -a = a := fun a ↦ (eq_neg_of_add_eq_zero_left <| by
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]).symm
  have hsubA : A - A = A + A := by
    rw [sub_eq_add_neg]
    congr 1
    ext x
    simp only [mem_neg, hneg, exists_eq_right]
  have hcard : ((univ.filter fun x : E ↦ x ∈ Submodule.span (ZMod 2) (A : Set E)).card : ℝ) ≤
      (2 : ℝ) ^ Nat.floor (K ^ 4) * ((A + A).card : ℝ) := by
    rw [← hsubA]
    exact_mod_cast (card_le_card hsub).trans (card_add_le.trans
      (Nat.mul_le_mul_right _ (hspanT_card.trans (Nat.pow_le_pow_right (by decide) hTcard))))
  exact hcard.trans ((mul_le_mul_of_nonneg_left hdouble (by positivity)).trans_eq (by ring))

/-! ### Extraction of an order-8 Freiman homomorphism -/

section Gowers

private lemma nsmul_sub_add_nsmul_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (k : ℕ) {a b : G}
    (ha : a ∈ k • S - k • S) (hb : b ∈ k • S - k • S) :
    a + b ∈ (2 * k) • S - (2 * k) • S := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_sub.mp ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Finset.mem_sub.mp hb
  rw [two_mul, add_nsmul, ← add_sub_add_comm]
  exact Finset.sub_mem_sub (Finset.add_mem_add hx₁ hx₂) (Finset.add_mem_add hy₁ hy₂)

private lemma card_subset_sum_zero_le {n : ℕ} {y : Fin n → ZMod 4} (hy : y ≠ 0) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ ∑ j ∈ J, y j = 0).card ≤
      2 ^ n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0
  let toggle : Finset (Fin n) → Finset (Fin n) :=
    fun J ↦ if k ∈ J then J.erase k else insert k J
  have hinv : Function.Involutive toggle := fun J ↦ by by_cases h : k ∈ J <;> simp [toggle, h]
  have hdisj : Disjoint S (S.image toggle) := Finset.disjoint_left.mpr fun _ hJS hJim ↦ by
    obtain ⟨J', hJ'S, rfl⟩ := Finset.mem_image.mp hJim
    have h1 : ∑ j ∈ J', y j = 0 := (Finset.mem_filter.mp hJ'S).2
    have h2 : ∑ j ∈ toggle J', y j = 0 := (Finset.mem_filter.mp hJS).2
    by_cases h : k ∈ J'
    · simp only [toggle, h, ↓reduceIte] at h2
      exact hk (by simpa [h1, h2] using Finset.add_sum_erase J' y h)
    · simp only [toggle, h, ↓reduceIte, Finset.sum_insert h, h1, add_zero] at h2
      exact hk h2
  simpa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinv.injective,
    ← two_mul] using Finset.card_le_univ (S ∪ S.image toggle)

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
  have hsum_lt : ∑ I : Fin t → Finset (Fin n),
      (Y₀.filter fun y ↦ subsetSumHom I y = 0).card < ∑ _I : Fin t → Finset (Fin n), 1 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) ?_
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc ∑ y ∈ Y₀, 2 ^ t * ∑ I : Fin t → Finset (Fin n),
            (if subsetSumHom I y = 0 then 1 else 0)
        ≤ ∑ _y ∈ Y₀, (2 ^ n) ^ t := sum_le_sum fun y hy ↦ by
          have hfilt : (Finset.univ.filter fun I : Fin t → Finset (Fin n) ↦
              subsetSumHom I y = 0) =
              Fintype.piFinset fun _ : Fin t ↦ Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0 := by
            ext I
            simp [Fintype.mem_piFinset, funext_iff, subsetSumHom]
          rw [← card_filter, hfilt, Fintype.card_piFinset, prod_const, card_univ,
            Fintype.card_fin, ← mul_pow]
          exact Nat.pow_le_pow_left (card_subset_sum_zero_le (mem_erase.mp hy).1) t
      _ < 2 ^ t * (2 ^ n) ^ t := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_lt_mul_of_pos_right
            ((card_erase_lt_of_mem h0).trans (Nat.lt_pow_succ_log_self (by decide) _))
            (by positivity)
      _ = 2 ^ t * ∑ _I : Fin t → Finset (Fin n), 1 := by simp
  obtain ⟨I, -, hI⟩ := exists_lt_of_sum_lt hsum_lt
  exact ⟨I, fun y hy hzero ↦ by_contra fun hy0 ↦ Finset.notMem_empty y
    (card_eq_zero.mp (Nat.lt_one_iff.mp hI) ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hy0, hy⟩, hzero⟩)⟩

private lemma exists_heavy_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset α) (g : α → β) :
    ∃ b : β, s.card ≤ Fintype.card β * (s.filter fun p ↦ g p = b).card := by
  have hβ : (0 : ℚ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := g)
    (b := (s.card : ℚ) / Fintype.card β) (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hβ.ne'])
  rw [div_le_iff₀' hβ] at hb
  exact ⟨b, by exact_mod_cast hb⟩

private lemma gowers_size_algebra {ξ twon a : ℝ} (hξ : 0 < ξ)
    (hprod : (1 / 4 : ℝ) * ξ * twon ≤ (4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2) * a) :
    ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon ≤ a := by
  have hC : 4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2 = (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (16384 : ℝ) = 2 ^ 14 by norm_num,
      mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256)
  have hmul : ((1 : ℝ) / (2 : ℝ) ^ 900 * ξ ^ 257 * twon) * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) =
      (1 / 4 : ℝ) * ξ * twon := by
    rw [show (2 : ℝ) ^ 900 = 4 * (2 : ℝ) ^ 898 from
      (by norm_num : (2 : ℝ) ^ 2 = 4) ▸ pow_add (2 : ℝ) 2 898]
    field_simp [hξ.ne', (by positivity : (2 : ℝ) ^ 898 ≠ 0)]
  exact hmul.trans_le ((hC ▸ hprod).trans_eq (mul_comm _ _))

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
  let Γ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 4)) := univ.image fun x ↦ (x, φ x)
  have hΓ_card : Γ.card = 2 ^ n := by
    rw [card_image_of_injective _ fun _ _ h ↦ congr_arg Prod.fst h,
      card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨Γ', hΓ'_sub, hΓ'_size, hΓ'_dbl⟩ :=
    balog_szemeredi_gowers_explicit Γ hξ (hΓ_card.symm ▸ hQ)
  have hgraph : (↑Γ' : Set _) ⊆ (Set.univ : Set (Fin n → ZMod 2)).graphOn φ := fun p hp ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.mp (hΓ'_sub hp)
    exact Set.mem_graphOn.mpr ⟨Set.mem_univ _, rfl⟩
  have hfst_inj := Set.InjOn.mono hgraph (Set.fst_injOn_graph (f := φ))
  have hΓ'_pos : (0 : ℝ) < Γ'.card := lt_of_lt_of_le (by rw [hΓ_card]; positivity) hΓ'_size
  obtain ⟨p₀, hp₀⟩ : Γ'.Nonempty := card_pos.mp (Nat.cast_pos.mp hΓ'_pos)
  let C : ℝ := (16384 * ξ⁻¹ ^ 4) ^ 32
  let Y : Finset (Fin n → ZMod 4) :=
    univ.filter fun y ↦ ((0 : Fin n → ZMod 2), y) ∈ 8 • Γ' - 8 • Γ'
  have h0Y : (0 : Fin n → ZMod 4) ∈ Y := mem_filter.mpr ⟨mem_univ _, by
    simpa only [sub_self, Prod.zero_eq_mk] using
      sub_mem_sub (nsmul_mem_nsmul hp₀ (n := 8)) (nsmul_mem_nsmul hp₀ (n := 8))⟩
  have hY_le_C : (Y.card : ℝ) ≤ C := by
    have hinj : (Γ' ×ˢ Y).card ≤ (16 • Γ' - 16 • Γ').card :=
      card_le_card_of_injOn (fun q ↦ (q.1 - p₀) + (0, q.2)) (fun q hq ↦ by
        rw [mem_coe, mem_product] at hq
        have hpad (p) (hp : p ∈ Γ') : p + 7 • p₀ ∈ 8 • Γ' :=
          succ_nsmul' Γ' 7 ▸ add_mem_add hp (nsmul_mem_nsmul hp₀)
        exact mem_coe.mpr (nsmul_sub_add_nsmul_sub Γ' 8
          (by simpa only [add_sub_add_right_eq_sub] using sub_mem_sub (hpad _ hq.1) (hpad _ hp₀))
          (mem_filter.mp hq.2).2)) fun q₁ hq₁ q₂ hq₂ heq ↦ by
        rw [mem_coe, mem_product] at hq₁ hq₂
        have hp_eq : q₁.1 = q₂.1 := hfst_inj hq₁.1 hq₂.1 <|
          sub_left_injective (b := p₀.1) (by simpa using congr_arg Prod.fst heq)
        exact Prod.ext hp_eq (by simpa [hp_eq] using congr_arg Prod.snd heq)
    nlinarith [hΓ'_pos, (by exact_mod_cast (card_product Γ' Y ▸ hinj) :
      (Γ'.card : ℝ) * Y.card ≤ ((16 • Γ' - 16 • Γ').card : ℝ)).trans
      (card_nsmul_sub_nsmul_le_of_card_sub_le ⟨p₀, hp₀⟩ hΓ'_dbl 16 16)]
  set t : ℕ := Nat.log 2 Y.card + 1
  obtain ⟨I, hI⟩ := exists_separating_linear_map Y h0Y
  obtain ⟨b, hb⟩ := exists_heavy_fiber Γ' (fun p ↦ subsetSumHom (t := t) I p.2)
  let A := (Γ'.filter fun p ↦ subsetSumHom (t := t) I p.2 = b).image Prod.fst
  have h4t_le : ((4 ^ t : ℕ) : ℝ) ≤ 4 * C ^ 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 Y.card ≤ Y.card := by
      exact_mod_cast Nat.pow_log_le_self 2 (card_pos.mpr ⟨0, h0Y⟩).ne'
    have h2t : (2 : ℝ) ^ t ≤ 2 * C := by rw [pow_succ']; linarith
    rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm,
      pow_mul]
    nlinarith [show (0 : ℝ) ≤ 2 ^ t by positivity]
  have hA_size : ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * ((2 ^ n : ℕ) : ℝ) ≤ A.card := by
    have hbR : (Γ'.card : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) * A.card := by
      simpa [A, card_image_of_injOn (Set.InjOn.mono (filter_subset _ Γ') hfst_inj),
        Fintype.card_fun, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr hb
    exact gowers_size_algebra hξ <| le_trans (by simpa [hΓ_card] using hΓ'_size)
      (hbR.trans (mul_le_mul_of_nonneg_right h4t_le (Nat.cast_nonneg _)))
  have hA_mem : ∀ u ∈ A, (u, φ u) ∈ Γ' ∧ subsetSumHom (t := t) I (φ u) = b := fun u hu ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hpΓ, hpb⟩ := mem_filter.mp hp
    simpa only [(Set.mem_graphOn.mp (hgraph hpΓ)).2, Prod.mk.eta] using And.intro hpΓ hpb
  refine ⟨A, ⟨Set.mapsTo_univ _ _, fun {s r} hsA hrA hs hr hsum ↦ ?_⟩, hA_size⟩
  have hgraph_sum (m : Multiset (Fin n → ZMod 2)) (hm : ∀ u ∈ m, u ∈ A) (hcard : m.card = 8) :
      (m.sum, (m.map φ).sum) ∈ 8 • Γ' := by
    have hsp : (m.map fun u ↦ (u, φ u)).sum = (m.sum, (m.map φ).sum) := by
      simpa only [id_eq, Multiset.map_id'] using m.sum_hom₂ Prod.mk (fun _ _ _ _ ↦ rfl) rfl id φ
    simpa only [Multiset.map_const', Multiset.sum_replicate, hcard, ← coe_nsmul, mem_coe,
      hsp] using Set.multiset_sum_mem_multiset_sum m (fun _ ↦ (↑Γ' : Set _))
        (fun u ↦ (u, φ u)) fun u hu ↦ (hA_mem u (hm u hu)).1
  have hmap_sum (m : Multiset (Fin n → ZMod 2)) (hm : ∀ u ∈ m, u ∈ A) (hcard : m.card = 8) :
      subsetSumHom (t := t) I (m.map φ).sum = 8 • b := by
    rw [map_multiset_sum, Multiset.map_map,
      Multiset.map_congr (f := ⇑(subsetSumHom (t := t) I) ∘ φ) (g := fun _ ↦ b) rfl
        fun u hu ↦ (hA_mem u (hm u hu)).2,
      Multiset.map_const', hcard, Multiset.sum_replicate]
  refine sub_eq_zero.mp (hI _ (mem_filter.mpr ⟨mem_univ _, ?_⟩) ?_)
  · simpa only [Prod.mk_sub_mk, hsum, sub_self] using
      sub_mem_sub (hgraph_sum s hsA hs) (hgraph_sum r hrA hr)
  · rw [map_sub, hmap_sum s hsA hs, hmap_sum r hrA hr, sub_self]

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
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hQ ⊢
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
  · exact ⟨0, fun _ ↦ False.elim⟩
  refine ⟨φ a, fun x hx ↦ mem_vadd_evenVecSet_iff.mpr ?_⟩
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hmap := hφ.map_sum_eq_map_sum (s := {x, x, a, a}) (t := {a, a, a, a})
    (by simp [hx, ha]) (by simp [ha]) (by simp) (by simp)
    (funext fun i ↦ by simp [← add_assoc, h2])
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hmap
  have hcancel : φ x + φ x = φ a + φ a := add_right_cancel (by simpa [add_assoc] using hmap)
  rw [two_nsmul, show (φ x - φ a) + (φ x - φ a) = (φ x + φ x) - (φ a + φ a) by abel,
    hcancel, sub_self]

end Cslib
