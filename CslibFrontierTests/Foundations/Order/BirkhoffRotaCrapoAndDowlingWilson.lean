/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
import CslibFrontier.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson
import CslibFrontier.Foundations.Order.Mirsky
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Birkhoff

/-!
# Tests for `BirkhoffRotaCrapoAndDowlingWilson`

Client-side transparency checks, top-level zero-`Real` and zero-`Complex` verification
(`assert_not_exists Real`, `assert_not_exists Complex`), concrete non-vacuous witnesses across
Boolean `B_2`, `B_3`, and `B_4`, partition lattices `Π_3` and `Π_4` (`Setoid (Fin n)`,
`W_1 = 6 < 7 = W_2`), uniform matroid `U_{3, 4}` (`4 < 6`), Fano `PG(2, 2)`
(`Submodule (ZMod 2) (Fin 3 → ZMod 2)`, `7 = 7`), non-distributive diamond `M_3` and pentagon `N_5`
contrast lattices, and Rota–Weisner–Crapo Möbius evaluations.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson

open Cslib.Order.LatticeCombinatorics
open Finset
open Cslib.ForMathlib.Order (height_lt_top_of_finite)

/-! ### 1. Interface & `@[expose]` Transparency Checks -/

example : (lowerSetEquivAntichain (Fin 3) ⊥).val = ∅ := by
  rw [lowerSetEquivAntichain_apply]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun hx => hx.prop

example (c : Fin 4 → Finset (Fin 3)) :
    IsMaxBotTopChain c ↔
      c 0 = ⊥ ∧ c (Fin.last 3) = ⊤ ∧ ∀ i : Fin 3, c i.castSucc ⋖ c i.succ :=
  Iff.rfl

example (k : ℕ) :
    whitneySnd (Finset (Fin 3)) k = Nat.card {x : Finset (Fin 3) // Order.height x = k} :=
  rfl

example :
    IsAtomistic (Finset (Fin 3)) ∧
    IsAtomistic (Setoid (Fin 4)) ∧
    IsUpperModularLattice (Setoid (Fin 4)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### 2. Boolean Lattice `B_3`, Birkhoff Representation, & Jordan–Dedekind -/

open Classical in
example :
    (OrderIso.lowerSetSupIrred (α := Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :
        Set {x : Finset (Fin 3) // SupIrred x}) =
      {x : {x : Finset (Fin 3) // SupIrred x} | x.val ≤ ({0, 1} : Finset (Fin 3))} :=
  rfl

example :
    Nonempty (Fin 3 ≃o Fin 3) ∧
    Nonempty (LowerSet (Fin 3) ≃o LowerSet (Fin 3)) ∧
    Nonempty (ℕ ≃o ℕ) :=
  ⟨⟨OrderIso.refl (Fin 3)⟩,
   (nonempty_orderIso_iff_lowerSet (Fin 3) (Fin 3)).mp ⟨OrderIso.refl (Fin 3)⟩,
   (nonempty_orderIso_iff_lowerSet ℕ ℕ).mpr ⟨OrderIso.refl (LowerSet ℕ)⟩⟩

/-- Concrete maximal chain `∅ ⊂ {0} ⊂ {0, 1} ⊂ {0, 1, 2}` in `B_3` of Jordan–Dedekind length
`Nat.card {x : Finset (Fin 3) // SupIrred x} = 3`, with `|SupIrred| = |InfIrred|`. -/
example :
    (∃ c : Fin (Nat.card {x : Finset (Fin 3) // SupIrred x} + 1) → Finset (Fin 3),
      IsMaxBotTopChain c) ∧
    Nat.card {x : Finset (Fin 3) // SupIrred x} = 3 ∧
    Nat.card {x : Finset (Fin 3) // SupIrred x} = Nat.card {x : Finset (Fin 3) // InfIrred x} := by
  have hjd := jordan_dedekind_distribLattice (Finset (Fin 3))
  let c₃ : Fin 4 → Finset (Fin 3) := fun i =>
    match i with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {0}
    | ⟨2, _⟩ => {0, 1}
    | ⟨3, _⟩ => univ
  have hc₃ : IsMaxBotTopChain c₃ := by
    refine ⟨rfl, rfl, fun i => ?_⟩
    fin_cases i
    · change (∅ : Finset (Fin 3)) ⋖ {0}
      simpa only [insert_empty_eq] using
        (Finset.covBy_insert (s := (∅ : Finset (Fin 3))) (a := 0) (by decide))
    · change ({0} : Finset (Fin 3)) ⋖ {0, 1}
      have h01 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
      simpa only [h01] using
        (Finset.covBy_insert (s := ({0} : Finset (Fin 3))) (a := 1) (by decide))
    · change ({0, 1} : Finset (Fin 3)) ⋖ univ
      have h012 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = univ := by decide
      simpa only [h012] using
        (Finset.covBy_insert (s := ({0, 1} : Finset (Fin 3))) (a := 2) (by decide))
  exact ⟨hjd.1, (hjd.2 3 c₃ hc₃).symm, card_supIrred_eq_card_infIrred (Finset (Fin 3))⟩

/-! ### 3. Rota–Weisner–Crapo Möbius Theory & Partition Lattices `Π_3, Π_4` -/

theorem mu_of_two_elem_interval {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] {x y : P} (hne : x ≠ y) (hset : Icc x y = {x, y}) :
    IncidenceAlgebra.mu ℤ x y = -1 := by
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) x y
  rw [hset, sum_pair hne, IncidenceAlgebra.mu_self, ite_eq_right hne] at h
  omega

example :
    IncidenceAlgebra.mu ℤ (∅ : Finset (Fin 3)) univ = -1 ∧
    (∑ S ∈ Icc (⊥ : Finset (Fin 3)) ⊤, IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) S) = 0 ∧
    (∑ S ∈ Icc (⊥ : Finset (Fin 3)) ⊤, IncidenceAlgebra.mu ℤ S (⊤ : Finset (Fin 3))) = 0 := by
  have hmu := mu_finset_subset (∅ : Finset (Fin 3)) univ
  have hne : (⊥ : Finset (Fin 3)) ≠ ⊤ := by decide
  refine ⟨hmu.trans (by decide), ?_, ?_⟩
  · rw [IncidenceAlgebra.sum_Icc_mu_right, ite_eq_right hne]
  · rw [IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right hne]

example :
    let f : Fin 3 → ℤ := fun i => (i.val : ℤ) + 1
    let g : Fin 3 → ℤ := fun y => ∑ x ∈ Iic y, f x
    let h : Fin 3 → ℤ := fun x => ∑ y ∈ Ici x, f y
    (∀ y : Fin 3, f y = ∑ x ∈ Iic y, IncidenceAlgebra.mu ℤ x y • g x) ∧
    (∀ x : Fin 3, f x = ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • h y) := by
  intro f g h
  exact ⟨(moebius_inversion_left f g).mp (fun _ => rfl),
    (moebius_inversion_right f h).mp (fun _ => rfl)⟩

example :
    IncidenceAlgebra.mu ℤ (OrderDual.toDual (2 : Fin 3)) (OrderDual.toDual (0 : Fin 3)) =
      IncidenceAlgebra.mu ℤ (0 : Fin 3) (2 : Fin 3) ∧
    IncidenceAlgebra.mu ℤ ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) = 1 := by
  refine ⟨IncidenceAlgebra.mu_toDual ℤ (2 : Fin 3) (0 : Fin 3), ?_⟩
  have h01 : IncidenceAlgebra.mu ℤ (0 : Fin 2) 1 = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  rw [← IncidenceAlgebra.mu_prod_mu, IncidenceAlgebra.prod_apply, h01]
  rfl

example :
    (∑ x ∈ (Iic (univ : Finset (Fin 3))).filter (fun x : Finset (Fin 3) => x ⊔ {0} = univ),
      IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) x = 0) ∧
    (∑ x ∈ (Ici (⊥ : Finset (Fin 3))).filter (fun x : Finset (Fin 3) => x ⊓ {0, 1} = ⊥),
      IncidenceAlgebra.mu ℤ x (⊤ : Finset (Fin 3)) = 0) :=
  ⟨weisner_sum_join_eq_zero (by decide : (⊥ : Finset (Fin 3)) < {0}) univ,
   weisner_sum_meet_eq_zero (by decide : ({0, 1} : Finset (Fin 3)) < ⊤) ⊥⟩

example :
    IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) (⊤ : Finset (Fin 3)) =
      ∑ x ∈ (Icc (⊥ : Finset (Fin 3)) ⊤).filter (IsCompl · ({0} : Finset (Fin 3))),
        ∑ y ∈ (Icc x ⊤).filter (IsCompl · ({0} : Finset (Fin 3))),
          IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) x *
            IncidenceAlgebra.mu ℤ y (⊤ : Finset (Fin 3)) :=
  crapo_complementation ({0} : Finset (Fin 3))

/-- Non-complemented 3-element chain `Fin 3` (`1` has no complement) has `μ(⊥, ⊤) = 0`. -/
example : IncidenceAlgebra.mu ℤ (⊥ : Fin 3) (⊤ : Fin 3) = 0 := by
  refine mu_eq_zero_of_not_complemented fun ⟨hcomp⟩ => ?_
  obtain ⟨x, hx⟩ := hcomp (1 : Fin 3)
  have h1 : x ⊓ (1 : Fin 3) = ⊥ := disjoint_iff.mp hx.disjoint.symm
  have h2 : x ⊔ (1 : Fin 3) = ⊤ := codisjoint_iff.mp hx.codisjoint.symm
  fin_cases x <;> exact absurd (And.intro h1 h2) (by decide)

open Classical in
/-- Partition-lattice exact Möbius values `μ(Π_1) = 1`, `μ(Π_2) = -1`, `μ(Π_3) = 2`, and
`μ(Π_4) = -6` on `Setoid (Fin n)`, including the minimal nonempty boundary `n = 1`. -/
example :
    (letI : Fintype (Setoid (Fin 1)) := Fintype.ofFinite _
     letI : LocallyFiniteOrder (Setoid (Fin 1)) := Fintype.toLocallyFiniteOrder
     IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin 1)) (⊤ : Setoid (Fin 1)) = 1) ∧
    (letI : Fintype (Setoid (Fin 2)) := Fintype.ofFinite _
     letI : LocallyFiniteOrder (Setoid (Fin 2)) := Fintype.toLocallyFiniteOrder
     IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin 2)) (⊤ : Setoid (Fin 2)) = -1) ∧
    (letI : Fintype (Setoid (Fin 3)) := Fintype.ofFinite _
     letI : LocallyFiniteOrder (Setoid (Fin 3)) := Fintype.toLocallyFiniteOrder
     IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin 3)) (⊤ : Setoid (Fin 3)) = 2) ∧
    (letI : Fintype (Setoid (Fin 4)) := Fintype.ofFinite _
     letI : LocallyFiniteOrder (Setoid (Fin 4)) := Fintype.toLocallyFiniteOrder
     IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin 4)) (⊤ : Setoid (Fin 4)) = -6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let _ : Fintype (Setoid (Fin 1)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Setoid (Fin 1)) := Fintype.toLocallyFiniteOrder
    rw [mu_partitionLattice, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · let _ : Fintype (Setoid (Fin 2)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Setoid (Fin 2)) := Fintype.toLocallyFiniteOrder
    rw [mu_partitionLattice, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · let _ : Fintype (Setoid (Fin 3)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Setoid (Fin 3)) := Fintype.toLocallyFiniteOrder
    rw [mu_partitionLattice, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · let _ : Fintype (Setoid (Fin 4)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Setoid (Fin 4)) := Fintype.toLocallyFiniteOrder
    rw [mu_partitionLattice, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl

/-! ### 4. Non-Distributive Contrast Witnesses: Diamond `M_3` & Pentagon `N_5` -/

/-- The 5-element modular non-distributive diamond lattice `M_3`. -/
inductive M3 : Type
  | bot | a | b | c | top
  deriving DecidableEq, Repr

instance : Fintype M3 where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

def m3Le : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .b, .b | .c, .c => true
  | _, _ => false

def m3Sup : M3 → M3 → M3
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

def m3Inf : M3 → M3 → M3
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

instance : Lattice M3 where
  le x y := m3Le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := m3Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := m3Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : BoundedOrder M3 where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

instance : DecidableLE M3 := fun x y => inferInstanceAs (Decidable (m3Le x y = true))
instance : DecidableLT M3 := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance : LocallyFiniteOrder M3 := Fintype.toLocallyFiniteOrder

/-- `M_3` is non-distributive (`a ⊓ (b ⊔ c) = a ≠ ⊥ = (a ⊓ b) ⊔ (a ⊓ c)`), and its `3`
join-irreducibles form a lower-set lattice of size `8 ≠ 5 = |M_3|` (refuting Birkhoff without
distributivity). -/
example :
    (M3.a ⊓ (M3.b ⊔ M3.c) ≠ (M3.a ⊓ M3.b) ⊔ (M3.a ⊓ M3.c)) ∧
    Nat.card {x : M3 // SupIrred x} = 3 ∧
    Nat.card (LowerSet {x : M3 // SupIrred x}) = 8 ∧
    Nat.card M3 = 5 := by
  have hsup (x : M3) : SupIrred x ↔ x = .a ∨ x = .b ∨ x = .c := by
    cases x
    · exact ⟨fun h => False.elim (h.1 fun _ _ => bot_le),
        fun h => by rcases h with h | h | h <;> exact absurd h (by decide)⟩
    · refine ⟨fun _ => Or.inl rfl, fun _ => ⟨fun h => absurd (h (bot_le : M3.bot ≤ .a)) (by decide),
        fun u v huv => by cases u <;> cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd huv (by decide)⟩⟩
    · refine ⟨fun _ => Or.inr (Or.inl rfl),
        fun _ => ⟨fun h => absurd (h (bot_le : M3.bot ≤ .b)) (by decide),
        fun u v huv => by cases u <;> cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd huv (by decide)⟩⟩
    · refine ⟨fun _ => Or.inr (Or.inr rfl),
        fun _ => ⟨fun h => absurd (h (bot_le : M3.bot ≤ .c)) (by decide),
        fun u v huv => by cases u <;> cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd huv (by decide)⟩⟩
    · refine ⟨fun h => False.elim ?_,
        fun h => by rcases h with h | h | h <;> exact absurd h (by decide)⟩
      rcases h.2 (rfl : M3.a ⊔ M3.b = M3.top) with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
  have hcard3 : Nat.card {x : M3 // SupIrred x} = 3 := by
    have heq : Nat.card {x : M3 // SupIrred x} = Nat.card {x : M3 // x = .a ∨ x = .b ∨ x = .c} :=
      Nat.card_congr (Equiv.subtypeEquivRight hsup)
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hcard8 : Nat.card (LowerSet {x : M3 // SupIrred x}) = 8 := by
    have hle_eq : ∀ p q : {x : M3 // SupIrred x}, p ≤ q → p = q := fun p q hpq => by
      rcases (hsup p.val).mp p.property with hp | hp | hp <;>
        rcases (hsup q.val).mp q.property with hq | hq | hq <;>
        first
        | exact Subtype.ext (hp.trans hq.symm)
        | exact absurd (show m3Le p.val q.val = true from hpq) (by
            rw [hp, hq]
            decide)
    let e : LowerSet {x : M3 // SupIrred x} ≃ Set {x : M3 // SupIrred x} :=
      { toFun := fun I => (I : Set _)
        invFun := fun S => ⟨S, fun _ _ hle hx => (hle_eq _ _ hle) ▸ hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    classical
    have : Fintype {x : M3 // SupIrred x} := Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
      hcard3]
    rfl
  refine ⟨by decide, hcard3, hcard8, ?_⟩
  rw [Nat.card_eq_fintype_card]
  decide

/-- The diamond lattice `M_3` has `μ_{M_3}(⊥, ⊤) = 2`. -/
example : IncidenceAlgebra.mu ℤ (⊥ : M3) (⊤ : M3) = 2 := by
  have ha : IncidenceAlgebra.mu ℤ (⊥ : M3) .a = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  have hb : IncidenceAlgebra.mu ℤ (⊥ : M3) .b = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  have hc : IncidenceAlgebra.mu ℤ (⊥ : M3) .c = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  have hsum := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : M3) ⊤
  have huniv : Icc (⊥ : M3) ⊤ = {.bot, .a, .b, .c, .top} := by decide
  rw [huniv] at hsum
  simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
    sum_singleton, ↓reduceIte] at hsum
  have h0 : IncidenceAlgebra.mu ℤ (⊥ : M3) .bot = 1 := IncidenceAlgebra.mu_self ⊥
  change IncidenceAlgebra.mu ℤ (⊥ : M3) .bot +
    (IncidenceAlgebra.mu ℤ (⊥ : M3) .a +
      (IncidenceAlgebra.mu ℤ (⊥ : M3) .b +
        (IncidenceAlgebra.mu ℤ (⊥ : M3) .c + IncidenceAlgebra.mu ℤ (⊥ : M3) (⊤ : M3)))) = 0 at hsum
  omega

/-- The 5-element non-modular pentagon lattice `N_5` (`⊥ < x < y < ⊤` and incomparable `z`). -/
inductive N5 : Type
  | bot | x | y | z | top
  deriving DecidableEq, Repr

instance : Fintype N5 where
  elems := {.bot, .x, .y, .z, .top}
  complete u := by cases u <;> decide

def n5Le : N5 → N5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .x, .x | .x, .y | .y, .y | .z, .z => true
  | _, _ => false

def n5Sup : N5 → N5 → N5
  | .bot, v => v
  | u, .bot => u
  | .x, .x => .x
  | .x, .y | .y, .x | .y, .y => .y
  | .z, .z => .z
  | _, _ => .top

def n5Inf : N5 → N5 → N5
  | .top, v => v
  | u, .top => u
  | .y, .y => .y
  | .x, .y | .y, .x | .x, .x => .x
  | .z, .z => .z
  | _, _ => .bot

instance : Lattice N5 where
  le u v := n5Le u v = true
  le_refl u := by cases u <;> rfl
  le_trans u v w := by cases u <;> cases v <;> cases w <;> decide
  le_antisymm u v := by cases u <;> cases v <;> decide
  sup := n5Sup
  le_sup_left u v := by cases u <;> cases v <;> decide
  le_sup_right u v := by cases u <;> cases v <;> decide
  sup_le u v w := by cases u <;> cases v <;> cases w <;> decide
  inf := n5Inf
  inf_le_left u v := by cases u <;> cases v <;> decide
  inf_le_right u v := by cases u <;> cases v <;> decide
  le_inf u v w := by cases u <;> cases v <;> cases w <;> decide

instance : BoundedOrder N5 where
  top := .top
  le_top u := by cases u <;> rfl
  bot := .bot
  bot_le u := by cases u <;> rfl

instance : DecidableLE N5 := fun u v => inferInstanceAs (Decidable (n5Le u v = true))
instance : DecidableLT N5 := fun u v => inferInstanceAs (Decidable (u ≤ v ∧ ¬ v ≤ u))
instance : LocallyFiniteOrder N5 := Fintype.toLocallyFiniteOrder

/-- `N_5` violates Jordan–Dedekind (maximal `⊥–⊤` chains of lengths `2` and `3`). -/
example :
    (let c₂ : Fin 3 → N5 := fun i =>
        match i with | ⟨0, _⟩ => N5.bot | ⟨1, _⟩ => N5.z | ⟨2, _⟩ => N5.top;
      IsMaxBotTopChain c₂) ∧
    (let c₃ : Fin 4 → N5 := fun i =>
        match i with
        | ⟨0, _⟩ => N5.bot | ⟨1, _⟩ => N5.x | ⟨2, _⟩ => N5.y | ⟨3, _⟩ => N5.top;
      IsMaxBotTopChain c₃) := by
  have hcov (u v : N5) (hlt : u < v) (hmid : ∀ w : N5, ¬ (u < w ∧ w < v)) : u ⋖ v :=
    ⟨hlt, fun w h1 h2 => hmid w ⟨h1, h2⟩⟩
  refine ⟨⟨rfl, rfl, fun i => ?_⟩, ⟨rfl, rfl, fun i => ?_⟩⟩
  · fin_cases i
    · exact hcov .bot .z (by decide) (fun w => by cases w <;> decide)
    · exact hcov .z .top (by decide) (fun w => by cases w <;> decide)
  · fin_cases i
    · exact hcov .bot .x (by decide) (fun w => by cases w <;> decide)
    · exact hcov .x .y (by decide) (fun w => by cases w <;> decide)
    · exact hcov .y .top (by decide) (fun w => by cases w <;> decide)

open scoped Classical in
/-- `N_5` verifies Crapo's ordered `x ≤ y` complementation condition at `N5.z`: `μ(⊥, ⊤) = 1`,
whereas reversing `x ≤ y` to `y ≤ x` gives `0 ≠ 1`. -/
example :
    IncidenceAlgebra.mu ℤ (⊥ : N5) (⊤ : N5) = 1 ∧
    (∑ u ∈ (Icc (⊥ : N5) ⊤).filter (IsCompl · N5.z),
      ∑ v ∈ (Icc (⊥ : N5) u).filter (IsCompl · N5.z),
        IncidenceAlgebra.mu ℤ (⊥ : N5) u * IncidenceAlgebra.mu ℤ v (⊤ : N5)) = 0 := by
  have hbx : IncidenceAlgebra.mu ℤ (⊥ : N5) .x = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  have hby : IncidenceAlgebra.mu ℤ (⊥ : N5) .y = 0 := by
    have hs := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : N5) .y
    have hf : Icc (⊥ : N5) .y = {.bot, .x, .y} := by decide
    have hb0 : IncidenceAlgebra.mu ℤ (⊥ : N5) .bot = 1 := IncidenceAlgebra.mu_self ⊥
    rw [hf] at hs
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, ↓reduceIte] at hs
    change IncidenceAlgebra.mu ℤ (⊥ : N5) .bot +
      (IncidenceAlgebra.mu ℤ (⊥ : N5) .x + IncidenceAlgebra.mu ℤ (⊥ : N5) .y) = 0 at hs
    omega
  have hyt : IncidenceAlgebra.mu ℤ N5.y (⊤ : N5) = -1 :=
    mu_of_two_elem_interval (by decide) (by decide)
  have hxt : IncidenceAlgebra.mu ℤ N5.x (⊤ : N5) = 0 := by
    have hs := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) N5.x (⊤ : N5)
    have hf : Icc N5.x (⊤ : N5) = {.x, .y, .top} := by decide
    have ht0 : IncidenceAlgebra.mu ℤ (⊤ : N5) (⊤ : N5) = 1 := IncidenceAlgebra.mu_self ⊤
    rw [hf] at hs
    simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, ↓reduceIte] at hs
    change IncidenceAlgebra.mu ℤ N5.x (⊤ : N5) +
      (IncidenceAlgebra.mu ℤ N5.y (⊤ : N5) + IncidenceAlgebra.mu ℤ (⊤ : N5) (⊤ : N5)) = 0 at hs
    omega
  have hcomp_iff (u : N5) : IsCompl u N5.z ↔ u = N5.x ∨ u = N5.y := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    cases u <;> decide
  have hcomp : (Icc (⊥ : N5) ⊤).filter (IsCompl · N5.z) = {N5.x, N5.y} := by
    ext u
    simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and, hcomp_iff, mem_insert,
      mem_singleton]
  have hf_x_le : (Icc N5.x (⊤ : N5)).filter (IsCompl · N5.z) = {N5.x, N5.y} := by
    ext u
    simp only [mem_filter, mem_Icc, le_top, and_true, hcomp_iff, mem_insert, mem_singleton]
    cases u <;> decide
  have hf_y_le : (Icc N5.y (⊤ : N5)).filter (IsCompl · N5.z) = {N5.y} := by
    ext u
    simp only [mem_filter, mem_Icc, le_top, and_true, hcomp_iff, mem_singleton]
    cases u <;> decide
  have hf_x_ge : (Icc (⊥ : N5) N5.x).filter (IsCompl · N5.z) = {N5.x} := by
    ext u
    simp only [mem_filter, mem_Icc, bot_le, true_and, hcomp_iff, mem_singleton]
    cases u <;> decide
  have hf_y_ge : (Icc (⊥ : N5) N5.y).filter (IsCompl · N5.z) = {N5.x, N5.y} := by
    ext u
    simp only [mem_filter, mem_Icc, bot_le, true_and, hcomp_iff, mem_insert, mem_singleton]
    cases u <;> decide
  refine ⟨?_, ?_⟩
  · rw [crapo_complementation N5.z, hcomp, sum_pair (by decide), hf_x_le, hf_y_le,
      sum_pair (by decide), sum_singleton, hbx, hby, hxt, hyt]
    decide
  · rw [hcomp, sum_pair (by decide), hf_x_ge, hf_y_ge, sum_singleton, sum_pair (by decide),
      hbx, hby, hxt, hyt]
    decide

/-! ### 5. Geometric Lattices, Dowling–Wilson Top-Heavy, Modular Symmetry, & Greene -/

theorem height_finset_eq_card {n : ℕ} (S : Finset (Fin n)) : Order.height S = #S := by
  induction S using Finset.induction with
  | empty => exact Order.height_bot (Finset (Fin n))
  | insert i T hiT ih =>
    rw [(covBy_iff_height_eq_add_one.mp (Finset.covBy_insert hiT)).2, ih,
      card_insert_of_notMem hiT, Nat.cast_add, Nat.cast_one]

open Classical in
/-- Concrete partition-lattice `Π_4 = Setoid (Fin 4)` checks: strict Dowling–Wilson gap
`W_1 = 6 < 7 = W_2`, Rota sign alternation, Dowling–Wilson top-heavy sum, and Greene's bound. -/
example :
    Order.height (⊥ : Setoid (Fin 4)) = 0 ∧
    1 ≤ (Order.height (⊤ : Setoid (Fin 4))).toNat ∧
    (letI : Fintype (Setoid (Fin 4)) := Fintype.ofFinite _
     letI : LocallyFiniteOrder (Setoid (Fin 4)) := Fintype.toLocallyFiniteOrder
     0 < (-1 : ℤ) ^ ((Order.height (⊤ : Setoid (Fin 4))).toNat -
       (Order.height (⊥ : Setoid (Fin 4))).toNat) *
       IncidenceAlgebra.mu ℤ (⊥ : Setoid (Fin 4)) (⊤ : Setoid (Fin 4))) ∧
    whitneySnd (Setoid (Fin 4)) 1 = 6 ∧
    whitneySnd (Setoid (Fin 4)) 2 = 7 ∧
    whitneySnd (Setoid (Fin 4)) 1 < whitneySnd (Setoid (Fin 4)) 2 ∧
    ∑ i ∈ range 2, whitneySnd (Setoid (Fin 4)) i ≤
      ∑ j ∈ range 2, whitneySnd (Setoid (Fin 4)) ((Order.height (⊤ : Setoid (Fin 4))).toNat - j) ∧
    whitneySnd (Setoid (Fin 4)) 1 ≤
      whitneySnd (Setoid (Fin 4)) ((Order.height (⊤ : Setoid (Fin 4))).toNat - 1) := by
  have hw := exists_geometric_strict_and_eq_whitneySnd
  have hr1 : 1 ≤ (Order.height (⊤ : Setoid (Fin 4))).toNat := by
    have hlt : (⊥ : Setoid (Fin 4)) < ⊤ := lt_of_le_of_ne bot_le fun h =>
      absurd (Eq.symm (Setoid.eq_top_iff.mp h (0 : Fin 4) 1)) (by decide)
    have hpos := Order.height_pos_of_bot_lt hlt
    have hfin : (Order.height (⊤ : Setoid (Fin 4))).toNat ≠ 0 := fun h0 => by
      have hcoe := ENat.natCast_toNat (height_lt_top_of_finite (⊤ : Setoid (Fin 4))).ne
      rw [h0, Nat.cast_zero] at hcoe
      exact hpos.ne' hcoe.symm
    omega
  refine ⟨Order.height_bot _, hr1, ?_, hw.1, hw.2.1, ?_, dowling_wilson_top_heavy hr1,
    (greene_atoms_le_coatoms_and_whitneySnd (L := Setoid (Fin 4))).1 hr1⟩
  · let _ : Fintype (Setoid (Fin 4)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Setoid (Fin 4)) := Fintype.toLocallyFiniteOrder
    exact mu_geometric_sign_pos (bot_le : (⊥ : Setoid (Fin 4)) ≤ ⊤)
  · rw [hw.1, hw.2.1]
    decide

/-- Concrete modular Whitney symmetry across Boolean lattices `B_2` (`W_1 = 2`), `B_3`
(`W_1 = W_2 = 3`), and `B_4` (`Order.height ⊤ = 4`, `W_2 = 6`). -/
example :
    (whitneySnd (Finset (Fin 2)) 1 =
        whitneySnd (Finset (Fin 2)) ((Order.height (⊤ : Finset (Fin 2))).toNat - 1) ∧
      whitneySnd (Finset (Fin 2)) 1 = 2) ∧
    (whitneySnd (Finset (Fin 3)) 1 = whitneySnd (Finset (Fin 3)) 2 ∧
      whitneySnd (Finset (Fin 3)) 1 = 3) ∧
    (Order.height (⊤ : Finset (Fin 4)) = 4 ∧ whitneySnd (Finset (Fin 4)) 2 = 6) := by
  have hW {n : ℕ} (k : ℕ) : whitneySnd (Finset (Fin n)) k =
      #(univ.filter fun S : Finset (Fin n) => #S = k) := by
    rw [whitneySnd, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun S => ?_)
    simp only [mem_filter, mem_univ, true_and, height_finset_eq_card, Nat.cast_inj]
  have htop {n : ℕ} : Order.height (⊤ : Finset (Fin n)) = n := by
    change Order.height (univ : Finset (Fin n)) = n
    rw [height_finset_eq_card, card_univ, Fintype.card_fin]
  have htop2 : (Order.height (⊤ : Finset (Fin 2))).toNat = 2 := by rw [htop]; rfl
  have htop3 : (Order.height (⊤ : Finset (Fin 3))).toNat = 3 := by rw [htop]; rfl
  have hsym3 := whitneySnd_symm_of_modular (L := Finset (Fin 3)) (k := 1) (by rw [htop3]; decide)
  rw [htop3] at hsym3
  exact ⟨⟨whitneySnd_symm_of_modular (L := Finset (Fin 2)) (k := 1) (by rw [htop2]; decide),
      (hW 1).trans (by decide)⟩,
    ⟨hsym3, (hW 1).trans (by decide)⟩,
    ⟨htop, (hW 2).trans (by decide)⟩⟩

open scoped Classical in
/-- Concrete uniform matroid `U_{3, 4}` (`W_1 = 4 < 6 = W_2`) and Fano `PG(2, 2)`
(`Submodule (ZMod 2) (Fin 3 → ZMod 2)`, `W_1 = 7 = W_2`) checked against `dowling_wilson_top_heavy`,
`whitneySnd_symm_of_modular`, `greene_atoms_le_coatoms_and_whitneySnd`, and
`mu_geometric_sign_pos`. -/
example :
    (∃ (L : Type) (hLat : Lattice L) (hBd : BoundedOrder L) (hFin : Finite L),
      letI := hLat; letI := hBd; letI := hFin
      letI : Fintype L := Fintype.ofFinite L
      letI : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
      IsAtomistic L ∧ IsUpperModularLattice L ∧ Order.height (⊤ : L) = 3 ∧
      whitneySnd L 1 = 4 ∧ whitneySnd L 2 = 6 ∧
      whitneySnd L 1 < whitneySnd L ((Order.height (⊤ : L)).toNat - 1) ∧
      ∑ i ∈ range 2, whitneySnd L i ≤
        ∑ j ∈ range 2, whitneySnd L ((Order.height (⊤ : L)).toNat - j) ∧
      0 < (-1 : ℤ) ^ ((Order.height (⊤ : L)).toNat - (Order.height (⊥ : L)).toNat) *
        IncidenceAlgebra.mu ℤ (⊥ : L) (⊤ : L)) ∧
    (Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 = 7 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 = 7 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 =
        whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 ∧
      ∑ i ∈ range 2, whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) i ≤
        ∑ j ∈ range 2, whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2))
          ((Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat - j) ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 ≤
        whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 ∧
      (letI : Finite (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
        Finite.of_injective ((↑) : Submodule (ZMod 2) (Fin 3 → ZMod 2) → Set (Fin 3 → ZMod 2))
          SetLike.coe_injective
       letI : Fintype (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
       letI : LocallyFiniteOrder (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
         Fintype.toLocallyFiniteOrder
       0 < (-1 : ℤ) ^ ((Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat -
         (Order.height (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat) *
         IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ⊤)) := by
  rcases exists_geometric_strict_and_eq_whitneySnd.2.2 with ⟨hU, hFano⟩
  refine ⟨?_, ?_⟩
  · rcases hU with ⟨L, hLat, hBd, hFin, hA, hUM, hr, hW1, hW2⟩
    let _ := hLat; let _ := hBd; let _ := hFin
    let _ : Fintype L := Fintype.ofFinite L
    let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
    have hr_nat : (Order.height (⊤ : L)).toNat = 3 := by rw [hr]; rfl
    have hr1 : 1 ≤ (Order.height (⊤ : L)).toNat := by omega
    refine ⟨L, hLat, hBd, hFin, hA, hUM, hr, hW1, hW2, ?_, dowling_wilson_top_heavy hr1,
      mu_geometric_sign_pos (bot_le : (⊥ : L) ≤ ⊤)⟩
    rw [hr_nat, show 3 - 1 = 2 from rfl, hW1, hW2]
    decide
  · have : Finite (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
      Finite.of_injective ((↑) : Submodule (ZMod 2) (Fin 3 → ZMod 2) → Set (Fin 3 → ZMod 2))
        SetLike.coe_injective
    have hr_nat : (Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat = 3 := by
      rw [hFano.1]
      rfl
    have hr1 : 1 ≤ (Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat := by omega
    have hr2 : 2 + 1 ≤ (Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).toNat := by omega
    have hsym := whitneySnd_symm_of_modular (L := Submodule (ZMod 2) (Fin 3 → ZMod 2)) (k := 1) hr1
    rw [hr_nat] at hsym
    refine ⟨hFano.1, hFano.2.1, hFano.2.2, hsym, dowling_wilson_top_heavy hr1,
      (greene_atoms_le_coatoms_and_whitneySnd (L := Submodule (ZMod 2) (Fin 3 → ZMod 2))).2 2
        (by decide) hr2, ?_⟩
    let _ : Fintype (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.toLocallyFiniteOrder
    exact mu_geometric_sign_pos (bot_le : (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≤ ⊤)

/-- `mu_geometric_sign_pos` applies to `Finset ℕ`, which has `[OrderBot]` and no `[OrderTop]`. -/
example :
    0 < (-1 : ℤ) ^
        ((Order.height ({0, 1, 2} : Finset ℕ)).toNat - (Order.height ({0} : Finset ℕ)).toNat) *
      IncidenceAlgebra.mu ℤ ({0} : Finset ℕ) {0, 1, 2} :=
  mu_geometric_sign_pos (by decide : ({0} : Finset ℕ) ≤ {0, 1, 2})

end CslibFrontierTests.Foundations.Order.BirkhoffRotaCrapoAndDowlingWilson
