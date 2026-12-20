/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-!
# Consecutive pairs in lists

This module relates `List.consecutivePairs` to `List.IsChain` and describes its endpoints,
length, distinctness, and interaction with `flatMap`.
-/

public section

namespace Cslib.ForMathlib.List

@[simp] theorem consecutivePairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    List.consecutivePairs (a :: b :: l) = (a, b) :: List.consecutivePairs (b :: l) := rfl

end Cslib.ForMathlib.List

namespace List

@[simp] theorem consecutivePairs_nil {α : Type*} :
    List.consecutivePairs ([] : List α) = [] := rfl

@[simp] theorem consecutivePairs_singleton {α : Type*} (a : α) :
    List.consecutivePairs [a] = [] := rfl

/-- Mapping a function over a list maps both endpoints of every consecutive pair. -/
theorem consecutivePairs_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).consecutivePairs = l.consecutivePairs.map fun e => (f e.1, f e.2) := by
  unfold List.consecutivePairs
  rw [← List.map_tail, List.zip_map_left, List.zip_map_right, List.map_map]
  rfl

theorem length_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.length = l.length - 1 := by
  simp only [consecutivePairs, length_zip, length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

private theorem zip_dropLast_tail {α : Type*} (l : List α) :
    l.dropLast.zip l.tail = l.consecutivePairs := by
  symm
  calc
    l.consecutivePairs = l.consecutivePairs.take l.tail.length := by
      rw [take_of_length_le (by rw [length_consecutivePairs, length_tail])]
    _ = l.dropLast.zip l.tail := by
      rw [consecutivePairs, zip_eq_zipWith, take_zipWith, take_length, length_tail,
        ← dropLast_eq_take, ← zip_eq_zipWith]

/-- A list is an `r`-chain exactly when each consecutive pair satisfies `r`. -/
theorem isChain_iff_forall_mem_consecutivePairs {α : Type*} {r : α → α → Prop} {l : List α} :
    l.IsChain r ↔ ∀ e ∈ l.consecutivePairs, r e.1 e.2 := by
  rw [isChain_iff_forall₂, forall₂_iff_zip, zip_dropLast_tail]
  exact ⟨fun h ⟨_, _⟩ he => h.2 he,
    fun h => ⟨length_dropLast.trans length_tail.symm, fun he => h _ he⟩⟩

theorem fst_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.1 ∈ l :=
  (of_mem_zip he).1

theorem snd_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.2 ∈ l :=
  mem_of_mem_tail (of_mem_zip he).2

theorem map_fst_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.fst = l.dropLast := by
  rw [← zip_dropLast_tail, map_fst_zip (by rw [length_dropLast, length_tail])]

theorem map_snd_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.snd = l.tail :=
  map_snd_zip (length_tail.trans_le (Nat.sub_le _ _))

theorem length_consecutivePairs_add_one {α : Type*} {l : List α} (hl : l ≠ []) :
    l.consecutivePairs.length + 1 = l.length := by
  rw [length_consecutivePairs, Nat.sub_add_cancel (length_pos_iff_ne_nil.mpr hl)]

theorem consecutivePairs_ne_nil_of_head?_ne_getLast? {α : Type*} {l : List α} {a b : α}
    (hab : a ≠ b) (ha : l.head? = some a) (hb : l.getLast? = some b) :
    l.consecutivePairs ≠ [] := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at ha
  · simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    exact absurd (ha.symm.trans hb) hab
  · simp

theorem ne_of_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : a ≠ b :=
  isChain_iff_forall_mem_consecutivePairs.mp (Pairwise.isChain hl) (a, b) he

theorem Nodup.consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) :
    l.consecutivePairs.Nodup :=
  Nodup.of_map Prod.fst (map_fst_consecutivePairs l ▸ hl.sublist (dropLast_sublist l))

theorem not_swap_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : (b, a) ∉ l.consecutivePairs := by
  induction l using twoStepInduction with
  | nil => simp at he
  | singleton => simp at he
  | cons_cons x y rest _ ih =>
    obtain ⟨hx, hnodup⟩ := nodup_cons.mp hl
    simp only [Cslib.ForMathlib.List.consecutivePairs_cons_cons, mem_cons, Prod.mk.injEq] at he ⊢
    intro hswap
    rcases he with ⟨rfl, rfl⟩ | he'
    · rcases hswap with ⟨hyx, _⟩ | hswap'
      · exact hx (hyx ▸ mem_cons_self)
      · exact hx (snd_mem_of_mem_consecutivePairs hswap')
    · rcases hswap with ⟨rfl, rfl⟩ | hswap'
      · exact hx (snd_mem_of_mem_consecutivePairs he')
      · exact ih y hnodup he' hswap'

/-- A list starting inside `S` and ending outside it has a consecutive pair leaving `S`. -/
theorem exists_mem_consecutivePairs_boundary {α : Type*} (S : α → Prop) :
    ∀ {l : List α} {a b : α}, l.head? = some a → l.getLast? = some b → S a → ¬ S b →
      ∃ e ∈ l.consecutivePairs, S e.1 ∧ ¬ S e.2
  | [], _, _, ha, _, _, _ => by simp at ha
  | [x], a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact absurd hSa hSb
  | x :: y :: rest, a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hy : S y
    · obtain ⟨e, he, hSe⟩ :=
        exists_mem_consecutivePairs_boundary S (l := y :: rest) rfl (by simpa using hb) hy hSb
      exact ⟨e, mem_cons_of_mem _ he, hSe⟩
    · exact ⟨(x, y), mem_cons_self, hSa, hy⟩

/-- Every list member distinct from the head is the second entry of a consecutive pair. -/
theorem exists_mem_consecutivePairs_snd_eq {α : Type*} {l : List α} {b : α}
    (hb : b ∈ l) (hh : l.head? ≠ some b) : ∃ a, (a, b) ∈ l.consecutivePairs := by
  have htail : b ∈ l.tail := by
    cases l with
    | nil => simp at hb
    | cons x xs => exact (mem_cons.mp hb).resolve_left fun h => hh (congrArg some h.symm)
  rw [← map_snd_consecutivePairs] at htail
  obtain ⟨⟨a, _⟩, he, rfl⟩ := mem_map.mp htail
  exact ⟨a, he⟩

theorem consecutivePairs_append {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    List.consecutivePairs (l₁ ++ l₂) =
      List.consecutivePairs l₁ ++ (l₁.getLast h₁, l₂.head h₂) :: List.consecutivePairs l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a xs ih =>
    rcases xs with _ | ⟨b, ys⟩
    · rcases l₂ with _ | ⟨c, zs⟩
      · exact absurd rfl h₂
      · rfl
    · simp only [List.cons_append, Cslib.ForMathlib.List.consecutivePairs_cons_cons,
        List.getLast_cons (List.cons_ne_nil b ys)]
      exact congrArg ((a, b) :: ·) (ih (List.cons_ne_nil b ys))

theorem consecutivePairs_append_singleton {α : Type*} {l : List α} {a b : α} (hl : l ≠ [])
    (ha : l.getLast? = some a) : (l ++ [b]).consecutivePairs = l.consecutivePairs ++ [(a, b)] := by
  rw [getLast?_eq_some_getLast hl, Option.some.injEq] at ha
  simp only [consecutivePairs_append hl (cons_ne_nil _ _), head_cons, consecutivePairs_singleton,
    ha]

theorem flatMap_ne_nil {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    L.flatMap f ≠ [] := by
  rcases L with _ | ⟨b, bs⟩
  · exact absurd rfl hL
  · simp [hf b List.mem_cons_self]

theorem head_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    (L.flatMap f).head (flatMap_ne_nil hL hf) = (f (L.head hL)).head (hf _ (List.head_mem hL)) := by
  rcases L with _ | ⟨b, bs⟩
  · exact absurd rfl hL
  · simp [List.head_append_of_ne_nil (hf b List.mem_cons_self)]

theorem getLast_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b ∈ L, f b ≠ []) :
    (L.flatMap f).getLast (flatMap_ne_nil hL hf) =
      (f (L.getLast hL)).getLast (hf _ (List.getLast_mem hL)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b bs ih =>
    rcases bs with _ | ⟨b', bs'⟩
    · simp
    · have htail : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      have hft : ∀ x ∈ b' :: bs', f x ≠ [] := fun x hx => hf x (List.mem_cons_of_mem b hx)
      have h1 : ((b :: b' :: bs').flatMap f).getLast (flatMap_ne_nil hL hf) =
          ((b' :: bs').flatMap f).getLast (flatMap_ne_nil htail hft) :=
        List.getLast_append_of_ne_nil _ (flatMap_ne_nil htail hft)
      rw [h1, ih htail hft]
      simp only [List.getLast_cons htail]

theorem mem_consecutivePairs_flatMap {α β : Type*} {L : List β} (hL : L ≠ [])
    {f : β → List α} (hf : ∀ b, f b ≠ []) {x y : α} :
    (x, y) ∈ List.consecutivePairs (L.flatMap f) ↔
      (∃ b ∈ L, (x, y) ∈ List.consecutivePairs (f b)) ∨
      (∃ p ∈ List.consecutivePairs L,
        x = (f p.1).getLast (hf p.1) ∧ y = (f p.2).head (hf p.2)) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons b bs ih =>
    rcases bs with _ | ⟨b', bs'⟩
    · simp
    · have htail : b' :: bs' ≠ [] := List.cons_ne_nil b' bs'
      rw [List.flatMap_cons,
        List.consecutivePairs_append (hf b) (flatMap_ne_nil htail fun z _ => hf z),
        List.mem_append, List.mem_cons, Prod.mk.injEq, ih htail,
        head_flatMap htail fun z _ => hf z, List.head_cons]
      simp only [Cslib.ForMathlib.List.consecutivePairs_cons_cons, List.mem_cons]
      constructor
      · rintro (h | ⟨rfl, rfl⟩ | ⟨c, hc, hxy⟩ | ⟨p, hp, h1, h2⟩)
        · exact Or.inl ⟨b, Or.inl rfl, h⟩
        · exact Or.inr ⟨(b, b'), Or.inl rfl, rfl, rfl⟩
        · exact Or.inl ⟨c, Or.inr hc, hxy⟩
        · exact Or.inr ⟨p, Or.inr hp, h1, h2⟩
      · rintro (⟨c, rfl | hc, hxy⟩ | ⟨⟨p₁, p₂⟩, hbb | hp, h1, h2⟩)
        · exact Or.inl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨c, hc, hxy⟩))
        · cases hbb; exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨(p₁, p₂), hp, h1, h2⟩))

theorem getElem_mem_consecutivePairs {α : Type*} (l : List α) (i : ℕ)
    (hi : i + 1 < l.length) : (l[i], l[i + 1]) ∈ List.consecutivePairs l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rcases xs, i with ⟨_ | ⟨b, ys⟩, _ | j⟩
    · simp at hi
    · simp at hi
    · simp
    · exact List.mem_cons_of_mem _ (ih j (by simpa using hi))

theorem mem_consecutivePairs_iff_exists_getElem {α : Type*} {l : List α} {x y : α} :
    (x, y) ∈ List.consecutivePairs l ↔
      ∃ i, ∃ hi : i + 1 < l.length, l[i] = x ∧ l[i + 1] = y := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rcases xs with _ | ⟨b, ys⟩
    · simp
    · simp only [Cslib.ForMathlib.List.consecutivePairs_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
      refine ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨j, hj, h1, h2⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, h1, h2⟩
      · rintro ⟨_ | j, hi, h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, h1, h2⟩

theorem step_mem_cyclicPairs {α : Type*} (l : List α) [NeZero l.length] (hl : l ≠ [])
    (i : Fin l.length) (h2 : 2 ≤ l.length) :
    (l[i.val], l[(i + 1 : Fin l.length).val]) ∈
      (l.getLast hl, l.head hl) :: List.consecutivePairs l := by
  have h1 : (1 : Fin l.length).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlast : i.val + 1 = l.length
  · have hi1 : (i + 1 : Fin l.length).val = 0 := by
      rw [Fin.val_add, h1, hlast, Nat.mod_self]
    have hlast_eq : l[i.val] = l.getLast hl := by
      rw [List.getLast_eq_getElem hl]
      congr 1
      omega
    rw [hlast_eq]
    simp only [hi1, ← List.head_eq_getElem hl, List.mem_cons, true_or]
  · have hlt : i.val + 1 < l.length := by omega
    have hi1 : (i + 1 : Fin l.length).val = i.val + 1 := by
      rw [Fin.val_add, h1]
      exact Nat.mod_eq_of_lt hlt
    simp only [hi1]
    exact List.mem_cons_of_mem _ (getElem_mem_consecutivePairs l i.val hlt)

theorem cyclicPairs_mem_iff {α : Type*} (l : List α) [NeZero l.length] (hl : l ≠ [])
    (h2 : 2 ≤ l.length) {x y : α} :
    (∃ i : Fin l.length, l[i.val] = x ∧ l[(i + 1 : Fin l.length).val] = y) ↔
      (x, y) ∈ (l.getLast hl, l.head hl) :: List.consecutivePairs l := by
  have h1 : (1 : Fin l.length).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun ⟨i, hxi, hyi⟩ => hxi ▸ hyi ▸ step_mem_cyclicPairs l hl i h2, ?_⟩
  rw [List.mem_cons, Prod.mk.injEq, mem_consecutivePairs_iff_exists_getElem]
  rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
  · refine ⟨⟨l.length - 1, by omega⟩, (List.getLast_eq_getElem hl).symm, ?_⟩
    have hi1 : (⟨l.length - 1, by omega⟩ + 1 : Fin l.length).val = 0 := by
      rw [Fin.val_add, h1]
      dsimp only
      rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    simp only [hi1, ← List.head_eq_getElem hl]
  · refine ⟨⟨j, by omega⟩, rfl, ?_⟩
    have hi1 : (⟨j, by omega⟩ + 1 : Fin l.length).val = j + 1 := by
      rw [Fin.val_add, h1]
      exact Nat.mod_eq_of_lt hj
    simp only [hi1]

end List
