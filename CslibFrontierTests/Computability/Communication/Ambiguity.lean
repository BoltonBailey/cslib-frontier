/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

import CslibFrontier.Computability.Communication.Nondeterministic.Ambiguity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Intersection
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! Boundary and characteristic-two clients for rectangle-cover rank bounds. -/

-- This test module exports no API; its anonymous examples are intentionally private.
set_option linter.privateModule false

open Finset Cslib.Communication Cslib.Communication.Nondeterministic

private def nonemptyTwo : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

-- The alternating-sign factorization is still invertible in characteristic two.
example : (Matrix.intersectionMatrix (ZMod 2) nonemptyTwo).rank = 3 := by
  rw [Matrix.rank_intersectionMatrix nonemptyTwo (by decide) (by decide)]
  decide

example : (Matrix.intersectionMatrix ℤ nonemptyTwo).det = -1 := by
  rw [Matrix.det_intersectionMatrix nonemptyTwo (by decide) (by decide)]
  decide

-- An empty indexing family is allowed; an empty member would instead give a zero row.
example : (Matrix.intersectionMatrix ℚ (∅ : Finset (Finset (Fin 2)))).rank = 0 := by
  simpa using Matrix.rank_intersectionMatrix (R := ℚ) (∅ : Finset (Finset (Fin 2)))
    (by simp) (by simp)

example : Matrix.intersectionMatrix ℚ ({∅} : Finset (Finset (Fin 2))) = 0 := by
  ext S T
  have hS : S.val = ∅ := by simpa only [Finset.mem_singleton] using S.prop
  simp [Matrix.intersectionMatrix, hS]

-- Zero ambiguity and an empty witness type give the zero matrix.
example : (communicationMatrix ℚ (fun (_ _ : Unit) => false)).rank ≤ 0 := by
  let C : Fin 0 → Set Unit × Set Unit := fun i => Fin.elim0 i
  have hC : IsCover true (fun (_ _ : Unit) b => false = b) Set.univ Set.univ C := by
    refine isCover_fun_iff.mpr ⟨?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro x hx y hy h
      cases h
  simpa using hC.rank_le_sum_choose_of_ambiguity (R := ℚ) (a := 0) (by intro x y; simp)

-- Duplicate rectangles are counted as separate accepting witnesses.
example : (communicationMatrix ℚ (fun (_ _ : Unit) => true)).rank ≤ 3 := by
  have hC : IsCover true (fun (_ _ : Unit) b => true = b) Set.univ Set.univ
      (fun _ : Fin 2 => (Set.univ, Set.univ)) := by
    refine isCover_fun_iff.mpr ⟨?_, ?_⟩
    · intro i x hx hi y hy hj
      rfl
    · intro x hx y hy h
      exact ⟨0, Set.mem_univ x, Set.mem_univ y⟩
  have h := hC.rank_le_sum_choose_of_ambiguity (R := ℚ) (a := 2) (by intro x y; simp)
  norm_num at h ⊢
  exact h

private def threeSquareFun (x y : Fin 4) : Bool := decide (x = 0 ∨ y = 0 ∨ x = y)

private def threeSquareCover (i : Fin 3) : Set (Fin 4) × Set (Fin 4) :=
  ({0, i.succ}, {0, i.succ})

private theorem threeSquareCover_isCover :
    IsCover true (fun x y b => threeSquareFun x y = b) Set.univ Set.univ threeSquareCover := by
  refine isCover_fun_iff.mpr ⟨?_, ?_⟩
  · intro i x _ hx y _ hy
    simp only [threeSquareCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [threeSquareFun]
  · intro x _ y _ h
    simp only [threeSquareFun, decide_eq_true_eq] at h
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
      · exact ⟨0, by simp [threeSquareCover]⟩
      · exact ⟨j, by simp [threeSquareCover]⟩
    · exact ⟨i, by simp [threeSquareCover], by
        rcases h with h0 | rfl | rfl
        · exact (Fin.succ_ne_zero i h0).elim
        · simp [threeSquareCover]
        · simp [threeSquareCover]⟩

private theorem threeSquareCover_family :
    intersectionFamily threeSquareCover = univ.erase ∅ := by
  ext S
  simp only [mem_intersectionFamily, mem_erase, mem_univ, and_true]
  exact ⟨fun h => h.1.ne_empty, fun h => ⟨ne_empty_iff_nonempty.mp h, 0, 0, by
    simp [threeSquareCover]⟩⟩

private theorem threeSquareCover_ne_origin (i : Fin 3) : threeSquareCover i ≠ ({0}, {0}) := by
  intro h
  have hi : i.succ ∈ (threeSquareCover i).1 := Or.inr rfl
  rw [h] at hi
  exact Fin.succ_ne_zero i hi

private theorem threeSquareCover_injective : Function.Injective threeSquareCover := by
  intro i j h
  have hi : i.succ ∈ (threeSquareCover i).1 := Or.inr rfl
  rw [h] at hi
  exact Fin.succ_injective _ (hi.resolve_left (Fin.succ_ne_zero i))

private theorem threeSquareCover_key_ge2 {S : Finset (Fin 3)} (hS : 2 ≤ S.card) :
    ({x | ∀ i ∈ S, x ∈ (threeSquareCover i).1}, {y | ∀ i ∈ S, y ∈ (threeSquareCover i).2}) =
      ({0}, {0}) := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hS
  have hside : {x : Fin 4 | ∀ k ∈ S, x ∈ (threeSquareCover k).1} = {0} := by
    ext x
    simp only [threeSquareCover, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    exact ⟨fun h => (h i hi).elim id fun hxi => (h j hj).elim id fun hxj =>
      (hij (Fin.succ_injective _ (hxi.symm.trans hxj))).elim, fun hx _ _ => Or.inl hx⟩
  exact Prod.ext hside hside

private theorem threeSquareCover_mem_support {R : Type} [Ring R]
    (P : Set (Fin 4) × Set (Fin 4)) :
    P ∈ intersectionSupport R threeSquareCover ↔
      (∃ i, P = threeSquareCover i) ∧ (1 : R) ≠ 0 ∨ P = ({0}, {0}) ∧ -(2 : R) ≠ 0 := by
  classical
  let key : Finset (Fin 3) → Set (Fin 4) × Set (Fin 4) := fun S =>
    ({x | ∀ i ∈ S, x ∈ (threeSquareCover i).1}, {y | ∀ i ∈ S, y ∈ (threeSquareCover i).2})
  have hsing (i : Fin 3) : key {i} = threeSquareCover i := by
    ext x <;> simp [key, threeSquareCover]
  have hpart (S : Finset (Fin 3)) (hne : S ≠ ∅) :
      (∃ i, S = {i} ∧ key S = threeSquareCover i) ∨ (2 ≤ S.card ∧ key S = ({0}, {0})) := by
    by_cases hcard : 2 ≤ S.card
    · exact Or.inr ⟨hcard, threeSquareCover_key_ge2 hcard⟩
    · have hpos : 0 < S.card := card_pos.mpr (ne_empty_iff_nonempty.mp hne)
      have h1 : S.card = 1 := by omega
      obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      exact Or.inl ⟨i, rfl, hsing i⟩
  rw [mem_intersectionSupport]
  change (∑ S ∈ intersectionFamily threeSquareCover with key S = P, (-1 : R) ^ (S.card + 1)) ≠ 0 ↔ _
  by_cases h0 : P = ({0}, {0})
  · subst h0
    have hge2_eq : univ.filter (fun T : Finset (Fin 3) => 2 ≤ T.card) =
        {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    have hfib : (intersectionFamily threeSquareCover).filter (fun S => key S = ({0}, {0})) =
        {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
      ext S
      rw [threeSquareCover_family, mem_filter, mem_erase, ← hge2_eq, mem_filter]
      refine ⟨fun ⟨⟨hne, _⟩, hk⟩ => ⟨mem_univ S, ?_⟩, fun ⟨_, h2⟩ =>
        ⟨⟨(card_pos.mp (by omega)).ne_empty, mem_univ S⟩, threeSquareCover_key_ge2 h2⟩⟩
      rcases hpart S hne with ⟨i, _, hi⟩ | ⟨hcard, _⟩
      · exact (threeSquareCover_ne_origin i (hi.symm.trans hk)).elim
      · exact hcard
    have hsum : (∑ S ∈ ({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))),
        (-1 : R) ^ (S.card + 1)) = -(2 : R) := by
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have hcards : (#({0, 1} : Finset (Fin 3)) = 2) ∧ (#({0, 2} : Finset (Fin 3)) = 2) ∧
          (#({1, 2} : Finset (Fin 3)) = 2) ∧ (#({0, 1, 2} : Finset (Fin 3)) = 3) := by decide
      rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
      norm_num
    rw [hfib, hsum]
    simp [fun i => (threeSquareCover_ne_origin i).symm]
  · by_cases hi : ∃ i, P = threeSquareCover i
    · obtain ⟨i, rfl⟩ := hi
      have hfib : (intersectionFamily threeSquareCover).filter
          (fun S => key S = threeSquareCover i) = {{i}} := by
        ext S
        rw [threeSquareCover_family, mem_filter, mem_erase, mem_singleton]
        refine ⟨fun ⟨⟨hne, _⟩, hk⟩ => ?_, fun h =>
          h ▸ ⟨⟨(singleton_nonempty i).ne_empty, mem_univ _⟩, hsing i⟩⟩
        rcases hpart S hne with ⟨j, rfl, hj⟩ | ⟨_, h2⟩
        · rw [threeSquareCover_injective (hj.symm.trans hk)]
        · exact (threeSquareCover_ne_origin i (hk.symm.trans h2)).elim
      rw [hfib]
      simp [threeSquareCover_ne_origin i]
    · have hemp : (intersectionFamily threeSquareCover).filter (fun S => key S = P) = ∅ := by
        ext S
        rw [threeSquareCover_family, mem_filter, mem_erase]
        simp only [notMem_empty, iff_false, not_and]
        rintro ⟨hne, _⟩ hk
        rcases hpart S hne with ⟨j, _, hj⟩ | ⟨_, h2⟩
        · exact hi ⟨j, hk.symm.trans hj⟩
        · exact h0 (hk.symm.trans h2)
      rw [hemp, sum_empty]
      simp [h0, hi]

-- Three irredundant squares `{0, i} × {0, i}` (`i = 1, 2, 3`) have 7 nonempty overlap subsets,
-- 4 distinct intersection rectangles (matching rank over `ℚ`), and weight `-2 = 0` on `{0} × {0}`
-- in characteristic 2 (matching rank 3 over `ZMod 2`).
example :
    (intersectionFamily threeSquareCover).card = 7 ∧
    (intersectionSupport ℚ threeSquareCover).card = 4 ∧
    (communicationMatrix ℚ threeSquareFun).rank = 4 ∧
    (intersectionSupport (ZMod 2) threeSquareCover).card = 3 ∧
    (communicationMatrix (ZMod 2) threeSquareFun).rank = 3 := by
  classical
  have hcard_rat : (intersectionSupport ℚ threeSquareCover).card = 4 := by
    have hset : intersectionSupport ℚ threeSquareCover =
        insert ({0}, {0}) (univ.image threeSquareCover) := by
      ext P
      rw [threeSquareCover_mem_support]
      simp [eq_comm, or_comm]
    rw [hset, card_insert_of_notMem (by simp [threeSquareCover_ne_origin]),
      card_image_of_injective _ threeSquareCover_injective]
    decide
  have hcard_zmod2 : (intersectionSupport (ZMod 2) threeSquareCover).card = 3 := by
    have hset : intersectionSupport (ZMod 2) threeSquareCover = univ.image threeSquareCover := by
      ext P
      have h2 : -(2 : ZMod 2) = 0 := by decide
      rw [threeSquareCover_mem_support]
      simp [h2, eq_comm]
    rw [hset, card_image_of_injective _ threeSquareCover_injective]
    decide
  have hrank_rat : (communicationMatrix ℚ threeSquareFun).rank = 4 := by
    refine le_antisymm
      ((threeSquareCover_isCover.rank_le_intersectionSupport (R := ℚ)).trans_eq hcard_rat) ?_
    let inv : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
      if i = 0 ∧ j = 0 then -(1 / 2 : ℚ)
      else if i = 0 ∨ j = 0 ∨ i = j then (1 / 2 : ℚ) else -(1 / 2 : ℚ)
    have hmul : communicationMatrix ℚ threeSquareFun * inv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        norm_num [communicationMatrix, threeSquareFun, inv]
    have h1 := Matrix.rank_mul_le_left (communicationMatrix ℚ threeSquareFun) inv
    rw [hmul, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  have hrank_zmod2 : (communicationMatrix (ZMod 2) threeSquareFun).rank = 3 := by
    refine le_antisymm
      ((threeSquareCover_isCover.rank_le_intersectionSupport (R := ZMod 2)).trans_eq hcard_zmod2) ?_
    have hsub : (communicationMatrix (ZMod 2) threeSquareFun).submatrix Fin.succ Fin.succ = 1 := by
      ext i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [communicationMatrix, threeSquareFun]
    have h1 := Matrix.rank_submatrix_le_of_finite_width
      (communicationMatrix (ZMod 2) threeSquareFun) Fin.succ Fin.succ
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  have hcard_fam : (intersectionFamily threeSquareCover).card = 7 := by
    rw [threeSquareCover_family]
    decide
  exact ⟨hcard_fam, hcard_rat, hrank_rat, hcard_zmod2, hrank_zmod2⟩

-- Infinite column types are supported without a `Finite Y` hypothesis.
example : (communicationMatrix ℚ fun x y : ℕ => decide (x = 0 ∧ y = 0)).rank ≤ 1 := by
  let C : Fin 1 → Set ℕ × Set ℕ := fun _ => ({0}, {0})
  have hC : IsCover true (fun (x y : ℕ) b => decide (x = 0 ∧ y = 0) = b) Set.univ Set.univ C := by
    refine isCover_fun_iff.mpr ⟨fun _ x _ hx y _ hy => ?_, fun x _ y _ h => ?_⟩
    · simp only [C, Set.mem_singleton_iff] at hx hy
      simp [hx, hy]
    · simp only [decide_eq_true_eq] at h
      exact ⟨0, h.1, h.2⟩
  refine (hC.rank_le_intersectionSupport (R := ℚ)).trans ?_
  have hsub : intersectionSupport ℚ C ⊆ {({0}, {0})} := by
    intro P hP
    rw [mem_intersectionSupport] at hP
    by_contra hne
    apply hP
    refine sum_eq_zero fun S hS => ?_
    have hS' := mem_filter.mp hS
    obtain ⟨i, hi⟩ := (mem_intersectionFamily.mp hS'.1).1
    have hkey : ({x : ℕ | ∀ j ∈ S, x ∈ (C j).1}, {y : ℕ | ∀ j ∈ S, y ∈ (C j).2}) = ({0}, {0}) := by
      have hSi : S = {i} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ => Subsingleton.elim j i⟩
      ext x <;> simp [C, hSi]
    exact (hne (mem_singleton.mpr (hS'.2.symm.trans hkey))).elim
  exact (card_le_card hsub).trans_eq (card_singleton _)
