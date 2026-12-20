/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Order
import Mathlib.Data.Fintype.BigOperators -- shake: keep
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Foundations.Combinatorics.Words.SquareFree

/-!
# Word Pattern Reflection, Avoidability, Free Sets, and Zimin Words

A finite pattern `u : List A` is *reflected* by a word `v : List B` (`Cslib.Word.Reflects v u`)
if there is a map `φ : A → List B` sending every letter occurring in `u` to a nonempty word over
`B` such that `u.flatMap φ` occurs as a contiguous factor of `v`. Following Bean, Ehrenfeucht, and
McNulty [BeanEhrenfeuchtMcNulty1979], a pattern `w : List A` is *unavoidable*
(`Cslib.Word.IsUnavoidable`) if for every finite alphabet `B`, only finitely many words over `B`
fail to reflect `w`; otherwise `w` is *avoidable* (`Cslib.Word.IsAvoidable`).

This module develops the foundational algebra of pattern reflection, avoidability of repeated
adjacent letters via Thue's ternary square-free words [Thue1906], letter deletion and
identification, free letters and free sets via alternating `2`-factor chains
[BeanEhrenfeuchtMcNulty1979, Definition 3.18], the Bean–Ehrenfeucht–McNulty telescoping morphism
lift across free-set deletion [BeanEhrenfeuchtMcNulty1979, Lemma 3.20], canonical Zimin words
`Z_k` (`Cslib.Word.ziminWord`) [Zimin1984], the equivalence between free-set reducibility and
reflection in `Z_k` [Sapir2014, Section 2.5], and the unavoidability of every `Z_k` under standard
Lean axioms.

## Main definitions

* `Cslib.Word.Reflects`: non-erasing morphic factor relation `u.flatMap φ <:+: v`.
* `Cslib.Word.IsUnavoidableFor`: finiteness of non-reflecting words inside a language `L`.
* `Cslib.Word.IsUnavoidable` / `Cslib.Word.IsAvoidable`: unavoidability and avoidability of a
  word pattern across all finite alphabets.
* `Cslib.Word.deleteLetters` / `Cslib.Word.deleteLetter` / `Cslib.Word.identifyLetters`:
  letter-set deletion `w^X`, single-letter deletion `w^x`, and letter identification `x ↦ y`.
* `Cslib.Word.HasAlternatingChain` / `Cslib.Word.IsFreeLetter` / `Cslib.Word.IsFreeSet`:
  alternating `2`-factor chains, free letters, and free sets in a pattern.
* `Cslib.Word.SameRightNeighbor`: shared-right-neighbor relation on left components of
  `2`-factors.
* `Cslib.Word.ziminWord`: canonical Zimin words `Z_0 = []`, `Z_{k+1} = Z_k ++ [k] ++ Z_k`.
* `Cslib.Word.IsFreeSetReducible` / `Cslib.Word.IsBEMReducible`: Sapir/Zimin free-set
  reducibility and Bean–Ehrenfeucht–McNulty reducibility to `[]`.

## Main results

* `Cslib.Word.Reflects.trans`: word reflection is transitive across morphisms.
* `Cslib.Word.isAvoidable_of_pair_infix`: any pattern containing `[x, x]` as a factor is
  avoidable.
* `Cslib.Word.hasAlternatingChain_iff_reflTransGen`: reachability characterization of alternating
  `2`-factor chains.
* `Cslib.Word.flatMap_telescoping`: boundary-cancelling telescoping identity for word morphisms.
* `Cslib.Word.reflects_append_singleton_of_isFreeSet`: telescoping morphism lift across deletion
  of a free set.
* `Cslib.Word.isFreeSetReducible_iff_reflects_ziminWord`: free-set reducibility is equivalent to
  reflection in `ziminWord w.toFinset.card`.
* `Cslib.Word.isUnavoidable_ziminWord`: every canonical Zimin word `ziminWord k` is unavoidable.
-/

public section

namespace Cslib.Word

section ReflectionAndAvoidability

variable {A B C : Type*}

/-- A word `v : List B` *reflects* a pattern `u : List A` if there is a map `φ : A → List B`
sending
every letter occurring in `u` to a nonempty word over `B` such that `u.flatMap φ` is a contiguous
factor (infix) of `v`. -/
def Reflects (v : List B) (u : List A) : Prop :=
  ∃ φ : A → List B, (∀ a ∈ u, φ a ≠ []) ∧ u.flatMap φ <:+: v

/-- Unfolded characterization of `Reflects`. -/
theorem reflects_iff {v : List B} {u : List A} :
    Reflects v u ↔ ∃ φ : A → List B, (∀ a ∈ u, φ a ≠ []) ∧ u.flatMap φ <:+: v := by
  rfl

/-- Over a nonempty target alphabet `B`, `Reflects v u` is equivalent to existence of a globally
non-erasing morphism `φ : A → List B` (`∀ a, φ a ≠ []`) with `u.flatMap φ <:+: v`. -/
theorem reflects_iff_exists_forall_ne_nil [Nonempty B] {v : List B} {u : List A} :
    Reflects v u ↔ ∃ φ : A → List B, (∀ a : A, φ a ≠ []) ∧ u.flatMap φ <:+: v := by
  classical
  refine ⟨fun ⟨φ, hφ, hinf⟩ ↦ ?_, fun ⟨φ, hφ, hinf⟩ ↦ ⟨φ, fun a _ ↦ hφ a, hinf⟩⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine ⟨fun a ↦ if a ∈ u then φ a else [b₀], fun a ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with ha
    · exact hφ a ha
    · exact List.cons_ne_nil _ _
  · rwa [List.flatMap_congr fun a ha ↦ ite_eq_left ha]

/-- Every word reflects the empty pattern. -/
@[simp]
theorem reflects_nil (v : List B) : Reflects v ([] : List A) :=
  ⟨fun _ ↦ [], by simp, List.nil_infix⟩

/-- Reflection is reflexive. -/
theorem Reflects.refl (w : List A) : Reflects w w :=
  ⟨fun a ↦ [a], fun _ _ ↦ List.cons_ne_nil _ _,
    (List.flatMap_singleton' w).symm ▸ List.infix_refl w⟩

/-- Reflection is preserved when extending the host word by factor containment. -/
theorem Reflects.of_infix {u : List A} {v₁ v₂ : List B} (h₁ : Reflects v₁ u) (h₂ : v₁ <:+: v₂) :
    Reflects v₂ u := by
  rcases h₁ with ⟨φ, hφ, hinf⟩
  exact ⟨φ, hφ, hinf.trans h₂⟩

/-- Every contiguous factor of `w` is reflected by `w`. -/
theorem Reflects.of_isInfix {u w : List A} (h : u <:+: w) : Reflects w u :=
  (Reflects.refl u).of_infix h

/-- Reflection is transitive across morphisms. -/
theorem Reflects.trans {u : List A} {v : List B} {w : List C} (h₁ : Reflects v u)
    (h₂ : Reflects w v) : Reflects w u := by
  rcases h₁ with ⟨φ, hφ, hinf₁⟩
  rcases h₂ with ⟨ψ, hψ, hinf₂⟩
  refine ⟨fun a ↦ (φ a).flatMap ψ, fun a ha ↦ ?_,
    List.flatMap_assoc ▸ (hinf₁.flatMap ψ).trans hinf₂⟩
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hφ a ha)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
    (hψ b (hinf₁.subset (List.mem_flatMap.mpr ⟨a, ha, hb⟩)))
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨b, hb, hc⟩)

/-- Any letter-wise image `w.map f` reflects `w`. -/
theorem reflects_map (f : A → B) (w : List A) : Reflects (w.map f) w :=
  ⟨fun a ↦ [f a], fun _ _ ↦ List.cons_ne_nil _ _,
    (List.map_eq_flatMap (f := f) (l := w)).symm ▸ List.infix_refl _⟩

/-- An injective letter-wise renaming reflects in both directions: `w` reflects `w.map f`. -/
theorem Reflects.of_injective_map {f : A → B} (hf : Function.Injective f) (w : List A) :
    Reflects w (w.map f) := by
  refine ⟨Function.extend f (fun a ↦ [a]) (fun _ ↦ []), ?_,
    by simp [List.flatMap_map, hf.extend_apply]⟩
  intro b hb
  rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
  simp [hf.extend_apply]

/-- Any word reflecting `u` has length at least `u.length`. -/
theorem Reflects.length_le {v : List B} {u : List A} (h : Reflects v u) :
    u.length ≤ v.length := by
  rcases h with ⟨φ, hφ, hinf⟩
  refine Nat.le_trans ?_ hinf.length_le
  clear hinf
  induction u with
  | nil => simp
  | cons a as ih =>
    have hpos := List.length_pos_iff.mpr (hφ a List.mem_cons_self)
    have htail := ih fun x hx ↦ hφ x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- A pattern `w : List A` is *unavoidable for* a language `L : Set (List B)` if all but finitely
many words in `L` reflect `w`. -/
def IsUnavoidableFor (L : Set (List B)) (w : List A) : Prop :=
  {v ∈ L | ¬ Reflects v w}.Finite

/-- Unfolded characterization of `IsUnavoidableFor`. -/
theorem isUnavoidableFor_iff {L : Set (List B)} {w : List A} :
    IsUnavoidableFor L w ↔ {v ∈ L | ¬ Reflects v w}.Finite := by
  rfl

/-- A pattern `w : List A` is *unavoidable* if for every finite alphabet `Fin k`, all but finitely
many words over `Fin k` reflect `w`. -/
def IsUnavoidable (w : List A) : Prop :=
  ∀ k : ℕ, IsUnavoidableFor (Set.univ : Set (List (Fin k))) w

/-- Unfolded characterization of `IsUnavoidable`. -/
theorem isUnavoidable_iff {w : List A} :
    IsUnavoidable w ↔ ∀ k : ℕ, IsUnavoidableFor (Set.univ : Set (List (Fin k))) w := by
  rfl

/-- A pattern `w : List A` is *avoidable* if it is not unavoidable. -/
def IsAvoidable (w : List A) : Prop :=
  ¬ IsUnavoidable w

/-- Unfolded characterization of `IsAvoidable`. -/
theorem isAvoidable_iff {w : List A} : IsAvoidable w ↔ ¬ IsUnavoidable w := by
  rfl

/-- An unavoidable pattern is unavoidable for `Set.univ : Set (List B)` over any finite alphabet
`B`. -/
theorem IsUnavoidable.isUnavoidableFor_univ [Finite B] {w : List A} (hw : IsUnavoidable w) :
    IsUnavoidableFor (Set.univ : Set (List B)) w := by
  have := Fintype.ofFinite B
  let e := Fintype.equivFin B
  refine Set.Finite.of_finite_image ((hw (Fintype.card B)).subset ?_)
    (List.map_injective_iff.mpr e.injective).injOn
  rintro _ ⟨v, ⟨_, hnv⟩, rfl⟩
  exact ⟨trivial, fun href ↦ hnv (href.trans (Reflects.of_injective_map e.injective v))⟩

/-- Over any finite alphabet `B` and any language `L : Set (List B)`, an unavoidable pattern is
unavoidable for `L`. -/
theorem IsUnavoidable.isUnavoidableFor [Finite B] {w : List A} (hw : IsUnavoidable w)
    (L : Set (List B)) : IsUnavoidableFor L w :=
  (hw.isUnavoidableFor_univ (B := B)).subset fun _ ⟨_, hnr⟩ ↦ ⟨trivial, hnr⟩

/-- Existence of an infinite language over a finite alphabet avoiding `w` implies
`IsAvoidable w`. -/
theorem isAvoidable_of_infinite_not_reflects [Finite B] {L : Set (List B)} {w : List A}
    (hL : L.Infinite) (hav : ∀ v ∈ L, ¬ Reflects v w) : IsAvoidable w :=
  fun hw ↦ hL ((hw.isUnavoidableFor L).subset fun v hv ↦ ⟨hv, hav v hv⟩)

/-- Over any finite alphabet `B`, `w` is unavoidable for `Set.univ : Set (List B)` if and only if
there exists a threshold length `N` such that every word over `B` of length at least `N` reflects
`w`. -/
theorem isUnavoidableFor_univ_iff_exists_length [Finite B] {w : List A} :
    IsUnavoidableFor (Set.univ : Set (List B)) w ↔
      ∃ N : ℕ, ∀ v : List B, N ≤ v.length → Reflects v w := by
  constructor
  · intro hfin
    obtain ⟨M, hM⟩ := Finset.exists_le (hfin.image List.length).toFinset
    refine ⟨M + 1, fun v hv ↦ ?_⟩
    by_contra hnr
    have := hM v.length (by simpa using ⟨v, hnr, rfl⟩)
    omega
  · rintro ⟨N, hN⟩
    refine (List.finite_length_lt B N).subset fun v ⟨_, hnr⟩ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_contra! hle
    exact hnr (hN v hle)

/-- Over any finite alphabet `B`, an unavoidable pattern is reflected by every sufficiently long
word over `B`. -/
theorem IsUnavoidable.exists_length_forall_reflects [Finite B] {w : List A}
    (hw : IsUnavoidable w) : ∃ N : ℕ, ∀ v : List B, N ≤ v.length → Reflects v w :=
  isUnavoidableFor_univ_iff_exists_length.mp hw.isUnavoidableFor_univ

/-- The empty word is unavoidable. -/
@[simp]
theorem isUnavoidable_nil : IsUnavoidable ([] : List A) := fun _ ↦
  isUnavoidableFor_univ_iff_exists_length.mpr ⟨0, fun v _ ↦ reflects_nil v⟩

/-- Every single-letter pattern is unavoidable. -/
@[simp]
theorem isUnavoidable_singleton (x : A) : IsUnavoidable [x] := fun _ ↦
  isUnavoidableFor_univ_iff_exists_length.mpr
    ⟨1, fun
      | [], hv => by simp at hv
      | b :: bs, _ => ⟨fun _ ↦ [b], by simp, ⟨[], bs, by simp⟩⟩⟩

/-- If `v` reflects `u` and `v` is unavoidable, then `u` is unavoidable. -/
theorem Reflects.isUnavoidable {u : List A} {v : List B} (huv : Reflects v u)
    (hv : IsUnavoidable v) : IsUnavoidable u := fun k ↦
  (hv k).subset fun _ ⟨_, hnr⟩ ↦ ⟨trivial, fun hwu ↦ hnr (huv.trans hwu)⟩

/-- Injective letter renaming preserves unavoidability in both directions. -/
theorem isUnavoidable_map_iff {f : A → B} (hf : Function.Injective f) {w : List A} :
    IsUnavoidable (w.map f) ↔ IsUnavoidable w :=
  ⟨(reflects_map f w).isUnavoidable, (Reflects.of_injective_map hf w).isUnavoidable⟩

/-- Any pattern containing an adjacent repeated letter `[x, x]` is avoidable (via Thue's ternary
square-free words). -/
theorem isAvoidable_of_pair_infix {w : List A} {x : A} (hx : [x, x] <:+: w) :
    IsAvoidable w :=
  isAvoidable_of_infinite_not_reflects infinite_setOf_isSquareFree fun _ hv ⟨φ, hφ, hinf⟩ ↦
    isSquareFree_iff.mp hv (φ x) (hφ x (hx.subset (by simp)))
      ((by simpa using hx.flatMap φ : φ x ++ φ x <:+: _).trans hinf)

end ReflectionAndAvoidability

section OperationsAndFreeSets

variable {A B : Type*}

/-- Delete all occurrences of letters belonging to `X : Set A` from `w : List A` (`w^X`). -/
noncomputable def deleteLetters (X : Set A) (w : List A) : List A :=
  open scoped Classical in
  w.filter (fun a ↦ ¬ decide (a ∈ X))

/-- Delete all occurrences of a single letter `x : A` from `w : List A` (`w^x`). -/
noncomputable def deleteLetter (x : A) (w : List A) : List A :=
  deleteLetters {x} w

/-- Singleton-set characterization of `deleteLetter`. -/
theorem deleteLetter_eq_deleteLetters (x : A) (w : List A) :
    deleteLetter x w = deleteLetters {x} w := by
  rfl

/-- Replace every occurrence of `x` in `w` by `y` (letter identification). -/
noncomputable def identifyLetters (x y : A) (w : List A) : List A :=
  open scoped Classical in
  w.map (fun a ↦ if a = x then y else a)

/-- Deleting any letter set from `[]` yields `[]`. -/
@[simp]
theorem deleteLetters_nil (X : Set A) : deleteLetters X ([] : List A) = [] := by
  simp [deleteLetters]

/-- `deleteLetters` distributes over word concatenation. -/
@[simp]
theorem deleteLetters_append (X : Set A) (u v : List A) :
    deleteLetters X (u ++ v) = deleteLetters X u ++ deleteLetters X v := by
  simp [deleteLetters]

/-- `deleteLetters X` drops a head letter belonging to `X`. -/
theorem deleteLetters_cons_of_mem {X : Set A} {a : A} (ha : a ∈ X) (w : List A) :
    deleteLetters X (a :: w) = deleteLetters X w := by
  classical simp [deleteLetters, ha]

/-- `deleteLetters X` retains a head letter outside `X`. -/
theorem deleteLetters_cons_of_not_mem {X : Set A} {a : A} (ha : a ∉ X) (w : List A) :
    deleteLetters X (a :: w) = a :: deleteLetters X w := by
  classical simp [deleteLetters, ha]

/-- Membership in `deleteLetters X w` holds iff the letter lies in `w` and outside `X`. -/
@[simp]
theorem mem_deleteLetters {X : Set A} {w : List A} {a : A} :
    a ∈ deleteLetters X w ↔ a ∈ w ∧ a ∉ X := by
  classical simp [deleteLetters]

/-- Deleting letters does not increase word length. -/
theorem length_deleteLetters_le (X : Set A) (w : List A) :
    (deleteLetters X w).length ≤ w.length := by
  classical exact List.length_filter_le _ _

/-- Computable `List.filter` characterization of `deleteLetters` under `[DecidablePred (· ∈ X)]`.
-/
theorem deleteLetters_eq_filter (X : Set A) [DecidablePred (· ∈ X)] (w : List A) :
    deleteLetters X w = w.filter (fun a ↦ ¬ decide (a ∈ X)) :=
  List.filter_congr fun _ _ ↦ by classical simp

/-- `deleteLetters` distributes over `List.flatMap`. -/
theorem deleteLetters_flatMap (X : Set A) (f : B → List A) (l : List B) :
    deleteLetters X (l.flatMap f) = l.flatMap fun b ↦ deleteLetters X (f b) := by
  classical simp only [deleteLetters_eq_filter, List.filter_flatMap]

/-- Deleting letters before a `flatMap` is the same as sending deleted letters to `[]`. -/
theorem flatMap_deleteLetters (X : Set A) [DecidablePred (· ∈ X)] (f : A → List B) (l : List A) :
    (deleteLetters X l).flatMap f = l.flatMap fun z ↦ if z ∈ X then [] else f z := by
  induction l with
  | nil => simp
  | cons z l ih =>
    by_cases hz : z ∈ X
    · simp [deleteLetters_cons_of_mem hz, hz, ih]
    · simp [deleteLetters_cons_of_not_mem hz, hz, ih]

/-- Deleting `X` then `Y` equals deleting `X ∪ Y`. -/
theorem deleteLetters_deleteLetters (X Y : Set A) (w : List A) :
    deleteLetters Y (deleteLetters X w) = deleteLetters (X ∪ Y) w := by
  classical
  rw [deleteLetters_eq_filter, deleteLetters_eq_filter, deleteLetters_eq_filter, List.filter_filter]
  exact List.filter_congr fun _ _ ↦ by simp [not_or, Bool.and_comm]

/-- If no letter of `X` occurs in `w`, `deleteLetters X w = w`. -/
theorem deleteLetters_eq_self {X : Set A} {w : List A} (h : ∀ a ∈ w, a ∉ X) :
    deleteLetters X w = w := by
  classical
  rw [deleteLetters_eq_filter, List.filter_eq_self]
  simpa using h

/-- Factor containment is preserved under `deleteLetters`. -/
theorem IsInfix.deleteLetters {u v : List A} (h : u <:+: v) (X : Set A) :
    Word.deleteLetters X u <:+: Word.deleteLetters X v := by
  rcases h with ⟨l₁, l₂, rfl⟩
  exact ⟨Word.deleteLetters X l₁, Word.deleteLetters X l₂, by simp⟩

/-- Deleting `x` from `[]` yields `[]`. -/
@[simp]
theorem deleteLetter_nil (x : A) : deleteLetter x ([] : List A) = [] :=
  deleteLetters_nil {x}

/-- `deleteLetter` distributes over word concatenation. -/
@[simp]
theorem deleteLetter_append (x : A) (u v : List A) :
    deleteLetter x (u ++ v) = deleteLetter x u ++ deleteLetter x v :=
  deleteLetters_append {x} u v

/-- `deleteLetter x` drops a matching head letter `x`. -/
theorem deleteLetter_cons_eq (x : A) (w : List A) :
    deleteLetter x (x :: w) = deleteLetter x w :=
  deleteLetters_cons_of_mem (Set.mem_singleton x) w

/-- `deleteLetter x` retains any head letter `a ≠ x`. -/
theorem deleteLetter_cons_ne {x a : A} (hne : a ≠ x) (w : List A) :
    deleteLetter x (a :: w) = a :: deleteLetter x w :=
  deleteLetters_cons_of_not_mem (by simpa using hne) w

/-- Membership in `deleteLetter x w` holds iff the letter lies in `w` and differs from `x`. -/
@[simp]
theorem mem_deleteLetter {x a : A} {w : List A} :
    a ∈ deleteLetter x w ↔ a ∈ w ∧ a ≠ x := by
  simp [deleteLetter]

/-- Computable `List.filter` characterization of `deleteLetter` under `[DecidableEq A]`. -/
theorem deleteLetter_eq_filter [DecidableEq A] (x : A) (w : List A) :
    deleteLetter x w = w.filter (· ≠ x) := by
  rw [deleteLetter, deleteLetters_eq_filter]
  exact List.filter_congr fun _ _ ↦ by simp

/-- Letter identification on `[]` yields `[]`. -/
@[simp]
theorem identifyLetters_nil (x y : A) : identifyLetters x y ([] : List A) = [] := by
  simp [identifyLetters]

/-- `identifyLetters` distributes over word concatenation. -/
@[simp]
theorem identifyLetters_append (x y : A) (u v : List A) :
    identifyLetters x y (u ++ v) = identifyLetters x y u ++ identifyLetters x y v := by
  simp [identifyLetters]

/-- `identifyLetters x y` replaces a head `x` by `y`. -/
theorem identifyLetters_cons_eq (x y : A) (w : List A) :
    identifyLetters x y (x :: w) = y :: identifyLetters x y w := by
  classical simp [identifyLetters]

/-- `identifyLetters x y` leaves any head `a ≠ x` unchanged. -/
theorem identifyLetters_cons_ne {x y a : A} (hne : a ≠ x) (w : List A) :
    identifyLetters x y (a :: w) = a :: identifyLetters x y w := by
  classical simp [identifyLetters, hne]

/-- Computable `List.map` characterization of `identifyLetters` under `[DecidableEq A]`. -/
theorem identifyLetters_eq_map [DecidableEq A] (x y : A) (w : List A) :
    identifyLetters x y w = w.map (fun a ↦ if a = x then y else a) :=
  List.map_congr_left fun _ _ ↦ by classical split_ifs <;> rfl

/-- `identifyLetters x y w` always reflects `w`. -/
theorem reflects_identifyLetters (x y : A) (w : List A) :
    Reflects (identifyLetters x y w) w := by
  classical
  simpa [identifyLetters] using reflects_map (fun a ↦ if a = x then y else a) w

/-- Existence of an alternating `2`-factor chain `x a₁, b₁ a₁, b₁ a₂, …, b_{n-1} a_n, b_n a_n,
b_n y` (`n > 0`) among the contiguous `2`-factors of `w`. -/
def HasAlternatingChain (w : List A) (x y : A) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (a b : Fin n → A),
    [x, a ⟨0, hn⟩] <:+: w ∧
    (∀ i : Fin n, [b i, a i] <:+: w) ∧
    (∀ (i : ℕ) (hi : i + 1 < n), [b ⟨i, Nat.lt_of_succ_lt hi⟩, a ⟨i + 1, hi⟩] <:+: w) ∧
    [b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, y] <:+: w

/-- A letter `x : A` is *free for* `w : List A` if `x` occurs in `w` and has no alternating
`2`-factor chain from `x` back to `x` in `w`. -/
def IsFreeLetter (w : List A) (x : A) : Prop :=
  x ∈ w ∧ ¬ HasAlternatingChain w x x

/-- Unfolded characterization of `IsFreeLetter`. -/
theorem isFreeLetter_iff {w : List A} {x : A} :
    IsFreeLetter w x ↔ x ∈ w ∧ ¬ HasAlternatingChain w x x := by
  rfl

/-- A set of letters `X : Set A` is *free for* `w : List A` if no pair `x, y ∈ X` is linked by an
alternating `2`-factor chain in `w`. -/
def IsFreeSet (w : List A) (X : Set A) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ HasAlternatingChain w x y

/-- Unfolded characterization of `IsFreeSet`. -/
theorem isFreeSet_iff {w : List A} {X : Set A} :
    IsFreeSet w X ↔ ∀ x ∈ X, ∀ y ∈ X, ¬ HasAlternatingChain w x y := by
  rfl

/-- A letter `x` occurring in `w` is free if and only if `{x}` is a free set for `w`. -/
theorem isFreeLetter_iff_singleton_isFreeSet {w : List A} {x : A} :
    IsFreeLetter w x ↔ x ∈ w ∧ IsFreeSet w {x} := by
  simp [IsFreeLetter, IsFreeSet]

/-- Every letter of a free set `X` that occurs in `w` is a free letter for `w`. -/
theorem IsFreeSet.isFreeLetter {w : List A} {X : Set A} (hX : IsFreeSet w X) {x : A}
    (hxX : x ∈ X) (hxw : x ∈ w) : IsFreeLetter w x :=
  ⟨hxw, hX x hxX x hxX⟩

/-- Every subset of a free set is a free set. -/
theorem IsFreeSet.mono {w : List A} {X Y : Set A} (hY : IsFreeSet w Y) (hXY : X ⊆ Y) :
    IsFreeSet w X :=
  fun x hx y hy ↦ hY x (hXY hx) y (hXY hy)

/-- Any direct `2`-factor `[x, y] <:+: w` yields a length-`1` alternating chain from `x` to `y`.
-/
theorem hasAlternatingChain_of_pair_infix {w : List A} {x y : A} (hxy : [x, y] <:+: w) :
    HasAlternatingChain w x y := by
  refine ⟨1, Nat.one_pos, fun _ ↦ y, fun _ ↦ x, hxy, fun _ ↦ hxy, ?_, hxy⟩
  intro i hi
  omega

/-- No two letters of a free set can occur adjacently in `w`. -/
theorem IsFreeSet.not_pair_infix {w : List A} {X : Set A} (hX : IsFreeSet w X) {x y : A}
    (hx : x ∈ X) (hy : y ∈ X) : ¬ ([x, y] <:+: w) :=
  fun hxy ↦ hX x hx y hy (hasAlternatingChain_of_pair_infix hxy)

/-- Shared-right-neighbor step `∃ c, [u, c] <:+: w ∧ [v, c] <:+: w` on left components of
`2`-factors of `w`. -/
def SameRightNeighbor (w : List A) (u v : A) : Prop :=
  ∃ c : A, [u, c] <:+: w ∧ [v, c] <:+: w

/-- Unfolded characterization of `SameRightNeighbor`. -/
theorem sameRightNeighbor_iff {w : List A} {u v : A} :
    SameRightNeighbor w u v ↔ ∃ c : A, [u, c] <:+: w ∧ [v, c] <:+: w := by
  rfl

/-- Graph-reachability characterization of `HasAlternatingChain`: an alternating `2`-factor chain
from `x` to `y` exists if and only if some `b` reachable from `x` via `SameRightNeighbor w` steps
satisfies `[b, y] <:+: w`. -/
theorem hasAlternatingChain_iff_reflTransGen {w : List A} {x y : A} :
    HasAlternatingChain w x y ↔
      ∃ b : A, Relation.ReflTransGen (SameRightNeighbor w) x b ∧ [b, y] <:+: w := by
  constructor
  · rintro ⟨n, hn, a, b, hxa0, hba, hstep, hby⟩
    have hreach : ∀ (j : ℕ) (hj : j < n),
        Relation.ReflTransGen (SameRightNeighbor w) x (b ⟨j, hj⟩) := by
      intro j
      induction j with
      | zero => exact fun hj ↦ .single ⟨a ⟨0, hn⟩, hxa0, hba ⟨0, hj⟩⟩
      | succ j ih =>
          exact fun hj ↦ (ih (by omega)).tail ⟨a ⟨j + 1, hj⟩, hstep j hj, hba ⟨j + 1, hj⟩⟩
    exact ⟨b ⟨n - 1, by omega⟩, hreach (n - 1) (by omega), hby⟩
  · rintro ⟨b, hxb, hby⟩
    induction hxb using Relation.ReflTransGen.head_induction_on with
    | refl => exact hasAlternatingChain_of_pair_infix hby
    | @head x₁ x₂ hstep _ ih =>
      rcases hstep with ⟨c, hxc, hx'c⟩
      rcases ih with ⟨_ | m, hn, a', b', hx'a0, hba', hstep', hb'y⟩
      · omega
      · let aNew : Fin (m + 2) → A := fun i ↦ if h : i.val = 0 then c else a' ⟨i.val - 1, by omega⟩
        let bNew : Fin (m + 2) → A := fun i ↦ if h : i.val = 0 then x₂ else b' ⟨i.val - 1, by omega⟩
        refine ⟨m + 2, by omega, aNew, bNew, by simpa [aNew] using hxc, fun i ↦ ?_, ?_,
          by simpa [bNew] using hb'y⟩
        · rcases i with ⟨_ | k, hk⟩
          · simpa [aNew, bNew] using hx'c
          · simpa [aNew, bNew] using hba' ⟨k, by omega⟩
        · rintro (_ | k) hi
          · simpa [aNew, bNew] using hx'a0
          · simpa [aNew, bNew] using hstep' k (by omega)

/-- Boundary-cancelling telescoping identity for word morphisms along any nonempty word `v`. -/
theorem flatMap_telescoping {δR δL ψ φ₀ : A → List B} :
    ∀ (v : List A) (hv : v ≠ []),
      (∀ z ∈ v, δR z ++ ψ z = φ₀ z ++ δL z) →
      (∀ y z : A, [y, z] <:+: v → δL y = δR z) →
      δR (v.head hv) ++ v.flatMap ψ = v.flatMap φ₀ ++ δL (v.getLast hv)
  | [], hne, _, _ => absurd rfl hne
  | [z], _, hletter, _ => by simpa using hletter z List.mem_cons_self
  | y :: z :: rest, _, hletter, hadj => by
    have hih := flatMap_telescoping (z :: rest) (List.cons_ne_nil _ _)
      (fun u hu ↦ hletter u (List.mem_cons_of_mem y hu))
      (fun u₁ u₂ hu ↦ hadj u₁ u₂ (hu.trans ⟨[y], [], by simp⟩))
    simp only [List.head_cons, List.flatMap_cons, List.getLast_cons (List.cons_ne_nil _ _)] at hih ⊢
    rw [← List.append_assoc, hletter y List.mem_cons_self, List.append_assoc,
      hadj y z ⟨[], rest, rfl⟩, hih, ← List.append_assoc]

/-- **Telescoping Block-Morphism Lemma**: if `X` is a free set for `w : List A` and every letter
`z ∈ w` outside `X` maps under `φ` to a word `a :: u z` starting with `a : B` of length at least
`2` (`u z ≠ []`), then there exists a morphism `ψ : A → List B` sending every letter of `w` to a
nonempty word such that `w.flatMap ψ <:+: (deleteLetters X w).flatMap φ ++ [a]`. -/
theorem reflects_append_singleton_of_isFreeSet {w : List A} {X : Set A} (hX : IsFreeSet w X)
    (a : B) {φ : A → List B} (hφ : ∀ z ∈ w, z ∉ X → ∃ u : List B, u ≠ [] ∧ φ z = a :: u) :
    ∃ ψ : A → List B, (∀ z ∈ w, ψ z ≠ []) ∧
      w.flatMap ψ <:+: (deleteLetters X w).flatMap φ ++ [a] := by
  classical
  by_cases hw : w = []
  · exact ⟨fun _ ↦ [a], by simp [hw], by simp [hw]⟩
  have hφ' : ∀ z, ∃ u : List B, z ∈ w → z ∉ X → u ≠ [] ∧ φ z = a :: u := fun z ↦
    if hz : z ∈ w ∧ z ∉ X then let ⟨u, h1, h2⟩ := hφ z hz.1 hz.2; ⟨u, fun _ _ ↦ ⟨h1, h2⟩⟩
    else ⟨[], fun h1 h2 ↦ absurd ⟨h1, h2⟩ hz⟩
  choose uFn hu using hφ'
  let SL : Set A := {u : A | ∃ x ∈ X, Relation.ReflTransGen (SameRightNeighbor w) x u}
  let SR : Set A := {c : A | ∃ u ∈ SL, [u, c] <:+: w}
  have hX_not_SR : ∀ y ∈ X, y ∉ SR := fun y hy ⟨u, ⟨x, hx, hxu⟩, huy⟩ ↦
    hX x hx y hy (hasAlternatingChain_iff_reflTransGen.mpr ⟨u, hxu, huy⟩)
  have hSL_iff_SR (y z : A) (hyz : [y, z] <:+: w) : y ∈ SL ↔ z ∈ SR :=
    ⟨fun hy ↦ ⟨y, hy, hyz⟩, fun ⟨_, ⟨x, hx, hxu⟩, huz⟩ ↦ ⟨x, hx, hxu.tail ⟨z, huz, hyz⟩⟩⟩
  let δR : A → List B := fun z ↦ if z ∈ SR then [a] else []
  let δL : A → List B := fun z ↦ if z ∈ SL then [a] else []
  let φ₀ : A → List B := fun z ↦ if z ∈ X then [] else a :: uFn z
  let ψ : A → List B := fun z ↦
    if z ∈ X then [a] else (if z ∈ SR then [] else [a]) ++ uFn z ++ δL z
  have hψ_ne : ∀ z ∈ w, ψ z ≠ [] := fun z hzw ↦ by
    by_cases hzX : z ∈ X
    · simp [ψ, hzX]
    · simp [ψ, hzX, (hu z hzw hzX).1]
  have hletter : ∀ z ∈ w, δR z ++ ψ z = φ₀ z ++ δL z := fun z _ ↦ by
    by_cases hzX : z ∈ X
    · simp [δR, δL, φ₀, ψ, hzX, hX_not_SR z hzX, show z ∈ SL from ⟨z, hzX, .refl⟩]
    · by_cases hzR : z ∈ SR <;> simp [δR, φ₀, ψ, hzX, hzR]
  have hflat_del : w.flatMap φ₀ = (deleteLetters X w).flatMap φ := by
    rw [flatMap_deleteLetters]
    refine List.flatMap_congr fun z hz ↦ ?_
    by_cases hzX : z ∈ X
    · simp [φ₀, hzX]
    · simp only [φ₀, hzX, ↓reduceIte, (hu z hz hzX).2]
  refine ⟨ψ, hψ_ne, δR (w.head hw), if w.getLast hw ∈ SL then [] else [a], ?_⟩
  rw [flatMap_telescoping w hw hletter (fun y z hyz ↦ by simp [δL, δR, hSL_iff_SR y z hyz]),
    hflat_del, List.append_assoc]
  by_cases hlast : w.getLast hw ∈ SL <;> simp [δL, hlast]

end OperationsAndFreeSets

section ZiminAndReducibility

variable {A : Type*}

/-- Canonical Zimin words `ziminWord k : List ℕ` (`Z_0 = []`, `Z_{k+1} = Z_k ++ [k] ++ Z_k`). -/
def ziminWord : ℕ → List ℕ
  | 0 => []
  | k + 1 => ziminWord k ++ [k] ++ ziminWord k

/-- The `0`-th Zimin word is empty. -/
@[simp]
theorem ziminWord_zero : ziminWord 0 = [] := by
  rfl

/-- Recursive unfolding `ziminWord (k + 1) = ziminWord k ++ [k] ++ ziminWord k`. -/
theorem ziminWord_succ (k : ℕ) : ziminWord (k + 1) = ziminWord k ++ [k] ++ ziminWord k := by
  rfl

/-- Canonical Zimin words are nested by prefix inclusion: `ziminWord j <+: ziminWord k` whenever
`j ≤ k`. -/
theorem ziminWord_prefix_of_le {j k : ℕ} (h : j ≤ k) : ziminWord j <+: ziminWord k := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    exact ih.trans ⟨[m] ++ ziminWord m, by simp only [ziminWord_succ, List.append_assoc]⟩

/-- Length of the `k`-th Zimin word is `2 ^ k - 1`. -/
@[simp]
theorem length_ziminWord (k : ℕ) : (ziminWord k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ziminWord_succ, List.length_append, List.length_singleton, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Every letter occurring in `ziminWord k` is strictly less than `k`. -/
theorem mem_ziminWord_lt {k m : ℕ} (hm : m ∈ ziminWord k) : m < k := by
  induction k with
  | zero => simp at hm
  | succ k ih =>
    simp only [ziminWord_succ, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | rfl) | hm
    · exact Nat.lt_succ_of_lt (ih hm)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih hm)

/-- Interleaved `0`-block expansion
`ziminWord (k + 1) = (ziminWord k).flatMap (fun m ↦ [0, m + 1]) ++ [0]`. -/
theorem ziminWord_succ_eq_flatMap (k : ℕ) :
    ziminWord (k + 1) = (ziminWord k).flatMap (fun m ↦ [0, m + 1]) ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [ziminWord_succ, ih]
    simp [ziminWord_succ, List.flatMap_append, List.append_assoc]

private theorem isInfix_flatMap_zero_succ {s v : List ℕ} (h : s <:+: v) :
    s.flatMap (fun m ↦ [0, m + 1]) ++ [0] <:+: v.flatMap (fun m ↦ [0, m + 1]) ++ [0] := by
  rcases h with ⟨l₁, l₂, rfl⟩
  cases l₂ with
  | nil =>
    exact ⟨l₁.flatMap (fun m ↦ [0, m + 1]), [], by simp [List.flatMap_append, List.append_assoc]⟩
  | cons m₂ l₂' =>
    exact ⟨l₁.flatMap (fun m ↦ [0, m + 1]),
      [m₂ + 1] ++ l₂'.flatMap (fun m ↦ [0, m + 1]) ++ [0],
      by simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]⟩

/-- If `X` is a free set for `w` and `ziminWord k` reflects `deleteLetters X w`, then
`ziminWord (k + 1)` reflects `w`. -/
theorem IsFreeSet.reflects_ziminWord_succ {w : List A} {X : Set A} (hX : IsFreeSet w X) {k : ℕ}
    (hk : Reflects (ziminWord k) (deleteLetters X w)) : Reflects (ziminWord (k + 1)) w := by
  rcases hk with ⟨φ₀, hφ₀, hinf₀⟩
  have hφ_form : ∀ z ∈ w, z ∉ X → ∃ u : List ℕ, u ≠ [] ∧
      (φ₀ z).flatMap (fun m ↦ [0, m + 1]) = 0 :: u := fun z hzw hzX ↦ by
    cases h : φ₀ z with
    | nil => exact absurd h (hφ₀ z (mem_deleteLetters.mpr ⟨hzw, hzX⟩))
    | cons m₀ ms =>
      exact ⟨(m₀ + 1) :: ms.flatMap (fun m ↦ [0, m + 1]), List.cons_ne_nil _ _,
        by simp [List.flatMap_cons]⟩
  obtain ⟨ψ, hψ, hinf⟩ := reflects_append_singleton_of_isFreeSet hX 0 hφ_form
  rw [← List.flatMap_assoc] at hinf
  exact ⟨ψ, hψ, ziminWord_succ_eq_flatMap k ▸ hinf.trans (isInfix_flatMap_zero_succ hinf₀)⟩

/-- Reducibility of a pattern to `[]` by iteratively deleting free sets
([Zimin1984]; [Sapir2014, Section 2.5]). -/
inductive IsFreeSetReducible : List A → Prop where
  | nil : IsFreeSetReducible []
  | delete_freeSet {w : List A} {X : Set A} :
      IsFreeSet w X → IsFreeSetReducible (deleteLetters X w) → IsFreeSetReducible w

/-- Reducibility of a pattern to `[]` by iteratively deleting a free letter or identifying two
distinct letters occurring in the pattern ([BeanEhrenfeuchtMcNulty1979, Section 3, p. 284]). -/
inductive IsBEMReducible : List A → Prop where
  | nil : IsBEMReducible []
  | delete_freeLetter {w : List A} {x : A} :
      IsFreeLetter w x → IsBEMReducible (deleteLetter x w) → IsBEMReducible w
  | identify_letters {w : List A} {x y : A} :
      x ∈ w → y ∈ w → x ≠ y → IsBEMReducible (identifyLetters x y w) → IsBEMReducible w

private theorem zero_alt_in_interleaved :
    ∀ (l : List ℕ) {p q : ℕ}, [p, q] <:+: l.flatMap (fun m ↦ [0, m + 1]) ++ [0] →
      (p = 0 ↔ q ≠ 0)
  | [], _, _, h => by
    have := h.length_le
    simp at this
  | _ :: _, _, _, ⟨[], _, hst⟩ => by simp_all
  | _ :: ms, _, _, ⟨[_], _, hst⟩ => by cases ms <;> simp_all
  | _ :: ms, _, _, ⟨_ :: _ :: s'', t, hst⟩ => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at hst
    exact zero_alt_in_interleaved ms ⟨s'', t, hst.2.2⟩

/-- The last letter of a nonempty word `u` followed by the first letter of a nonempty word `v`
forms a contiguous `2`-factor of `u ++ v`. -/
theorem pair_getLast_head_infix {u v : List A} (hu : u ≠ []) (hv : v ≠ []) :
    [u.getLast hu, v.head hv] <:+: u ++ v := by
  refine ⟨u.dropLast, v.tail, ?_⟩
  rw [List.append_assoc, List.cons_append, List.singleton_append, List.cons_head_tail hv,
    ← List.singleton_append, ← List.append_assoc, List.dropLast_append_getLast hu]

private def unzeroWord : List ℕ → List ℕ :=
  List.filterMap fun n ↦ if n = 0 then none else some (n - 1)

private theorem isInfix_unzeroWord {s v : List ℕ} (h : s <:+: v) :
    unzeroWord s <:+: unzeroWord v := by
  rcases h with ⟨l₁, l₂, rfl⟩
  exact ⟨unzeroWord l₁, unzeroWord l₂, by simp [unzeroWord, List.filterMap_append]⟩

private theorem unzeroWord_ziminWord_succ (k : ℕ) :
    unzeroWord (ziminWord (k + 1)) = ziminWord k := by
  rw [ziminWord_succ_eq_flatMap, unzeroWord, List.filterMap_append, List.filterMap_flatMap]
  simp [List.flatMap_singleton']

/-- Every free-set-reducible pattern whose letters belong to `s : Finset A` is reflected by the
canonical Zimin word `ziminWord s.card`. -/
theorem IsFreeSetReducible.reflects_ziminWord_of_subset {w : List A}
    (hfs : IsFreeSetReducible w) (s : Finset A) (hs : ∀ a ∈ w, a ∈ s) :
    Reflects (ziminWord s.card) w := by
  classical
  induction hfs generalizing s with
  | nil => exact reflects_nil _
  | @delete_freeSet u X hX _ ih =>
    by_cases hex : ∃ x ∈ u, x ∈ X
    · rcases hex with ⟨x₀, hx₀u, hx₀X⟩
      let s' := s.filter (· ∉ X)
      have hcard_lt : s'.card < s.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x₀, hs x₀ hx₀u, not_not.mpr hx₀X⟩)
      refine (hX.reflects_ziminWord_succ (ih s' fun a ha ↦ ?_)).of_infix
        (ziminWord_prefix_of_le hcard_lt).isInfix
      have ⟨hau, haX⟩ := mem_deleteLetters.mp ha
      exact Finset.mem_filter.mpr ⟨hs a hau, haX⟩
    · push Not at hex
      rw [deleteLetters_eq_self hex] at ih
      exact ih s hs

/-- Any pattern reflected by some canonical Zimin word `ziminWord k` is free-set-reducible. -/
theorem Reflects.isFreeSetReducible_of_ziminWord {w : List A} {k : ℕ}
    (hk : Reflects (ziminWord k) w) : IsFreeSetReducible w := by
  induction k generalizing w with
  | zero =>
    have := hk.length_le
    rw [List.eq_nil_of_length_eq_zero (l := w) (by simpa using this)]
    exact .nil
  | succ k ih =>
    rcases hk with ⟨φ, hφ, hinf⟩
    let X : Set A := {x : A | φ x = [0]}
    have hpair_alt {u v : A} (huv : [u, v] <:+: w) (hu : φ u ≠ []) (hv : φ v ≠ []) :
        (φ u).getLast hu = 0 ↔ (φ v).head hv ≠ 0 :=
      zero_alt_in_interleaved (ziminWord k) <| ziminWord_succ_eq_flatMap k ▸
        (pair_getLast_head_infix hu hv).trans
          ((by simpa using huv.flatMap φ : φ u ++ φ v <:+: _).trans hinf)
    have hX_free : IsFreeSet w X := fun x hxX y hyX hchain ↦ by
      rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, hxb, hby⟩
      have hlast : ∀ u, Relation.ReflTransGen (SameRightNeighbor w) x u →
          ∀ hu : φ u ≠ [], (φ u).getLast hu = 0 := by
        intro u hxu
        induction hxu with
        | refl => exact fun _ ↦ by simp [show φ x = [0] from hxX]
        | tail _ hstep ihu =>
          rcases hstep with ⟨c, h₁, h₂⟩
          intro hu₂
          have hc := hφ c (h₁.subset (by simp))
          exact (hpair_alt h₂ hu₂ hc).mpr
            ((hpair_alt h₁ (hφ _ (h₁.subset (by simp))) hc).mp (ihu _))
      have hy := (hpair_alt hby (hφ b (hby.subset (by simp)))
        (hφ y (hby.subset (by simp)))).mp (hlast b hxb _)
      simp [show φ y = [0] from hyX] at hy
    refine .delete_freeSet hX_free (ih ⟨fun a ↦ unzeroWord (φ a), ?_, ?_⟩)
    · intro a ha hunz
      rcases mem_deleteLetters.mp ha with ⟨haw, haX⟩
      have hall0 : ∀ m ∈ φ a, m = 0 := fun m hm ↦ by
        by_contra hm0
        have hmem : m - 1 ∈ unzeroWord (φ a) := List.mem_filterMap.mpr ⟨m, hm, by simp [hm0]⟩
        simp [hunz] at hmem
      match h_eq : φ a with
      | [] => exact hφ a haw h_eq
      | [m₀] => exact haX (by simpa [X, h_eq] using hall0 m₀ (by simp [h_eq]))
      | m₀ :: m₁ :: ms =>
        rcases List.append_of_mem haw with ⟨s₁, s₂, hws⟩
        have hfa : φ a <:+: w.flatMap φ :=
          ⟨s₁.flatMap φ, s₂.flatMap φ, by simp [hws, List.flatMap_append]⟩
        have hp : [0, 0] <:+: φ a :=
          ⟨[], ms, by simp [h_eq, hall0 m₀ (by simp [h_eq]), hall0 m₁ (by simp [h_eq])]⟩
        exact (zero_alt_in_interleaved (ziminWord k)
          (ziminWord_succ_eq_flatMap k ▸ (hp.trans (hfa.trans hinf)))).mp rfl rfl
    · have heq : (deleteLetters X w).flatMap (fun a ↦ unzeroWord (φ a)) =
          unzeroWord (w.flatMap φ) := by
        classical
        rw [unzeroWord, List.filterMap_flatMap, flatMap_deleteLetters]
        refine List.flatMap_congr fun a _ ↦ ?_
        split_ifs with haX
        · simp [show φ a = [0] from haX]
        · rfl
      rw [heq, ← unzeroWord_ziminWord_succ]
      exact isInfix_unzeroWord hinf

/-- Free-set reducibility is equivalent to reflection in the canonical Zimin word indexed by the
number of distinct letters occurring in `w` ([Sapir2014, Section 2.5]). -/
theorem isFreeSetReducible_iff_reflects_ziminWord [DecidableEq A] {w : List A} :
    IsFreeSetReducible w ↔ Reflects (ziminWord w.toFinset.card) w :=
  ⟨fun h ↦ h.reflects_ziminWord_of_subset w.toFinset (fun _ ↦ List.mem_toFinset.mpr),
    Reflects.isFreeSetReducible_of_ziminWord⟩

/-- Every canonical Zimin word `ziminWord k` is unavoidable. -/
theorem isUnavoidable_ziminWord (k : ℕ) : IsUnavoidable (ziminWord k) := by
  induction k with
  | zero => exact isUnavoidable_nil
  | succ k ih =>
    intro r
    rw [isUnavoidableFor_univ_iff_exists_length]
    rcases Nat.eq_zero_or_pos r with rfl | _
    · exact ⟨1, fun | [], hv => by simp at hv | b :: _, _ => b.elim0⟩
    · obtain ⟨M₀, hM₀⟩ := (isUnavoidableFor_univ_iff_exists_length (B := Fin r)).mp (ih r)
      let M := max M₀ 1
      let B_cnt := r ^ M + 1
      refine ⟨(M + 1) * B_cnt, fun v hv ↦ ?_⟩
      have hidx : ∀ (t : Fin B_cnt) (j : Fin M), (M + 1) * t.val + j.val < v.length := fun t j ↦ by
        have := Nat.mul_le_mul_left (M + 1) t.isLt
        have : (M + 1) * t.val + M + 1 ≤ (M + 1) * B_cnt := by
          simpa [Nat.mul_succ, Nat.add_assoc] using this
        omega
      let sliceFn : Fin B_cnt → (Fin M → Fin r) := fun t j ↦ v[(M + 1) * t.val + j.val]'(hidx t j)
      obtain ⟨t₁, _, t₂, _, hne, hseq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.univ) (t := Finset.univ) (f := sliceFn) (by simp [B_cnt])
        (fun _ _ ↦ Finset.mem_univ _)
      have ⟨i₁, i₂, hi_lt, hi₂_lt, hU_eq⟩ :
          ∃ i₁ i₂ : Fin B_cnt, i₁.val < i₂.val ∧ i₂.val < B_cnt ∧ sliceFn i₁ = sliceFn i₂ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨t₁, t₂, hlt, t₂.isLt, hseq⟩
        · exact ⟨t₂, t₁, hgt, t₁.isLt, hseq.symm⟩
      let a := (M + 1) * i₁.val
      let b := (M + 1) * i₂.val
      have hab : a + M < b := by
        have := Nat.mul_le_mul_left (M + 1) hi_lt
        have : a + M + 1 ≤ b := by simpa [a, b, Nat.mul_succ, Nat.add_assoc] using this
        omega
      have hblen : b + M ≤ v.length := by
        have := Nat.mul_le_mul_left (M + 1) hi₂_lt
        have : b + M + 1 ≤ (M + 1) * B_cnt := by
          simpa [b, Nat.mul_succ, Nat.add_assoc] using this
        omega
      let U := (v.drop a).take M
      let d := b - (a + M)
      let mid := (v.drop (a + M)).take d
      have hU_len : U.length = M := by
        simp only [U, List.length_take, List.length_drop]
        omega
      have hU₂ : (v.drop b).take M = U := by
        refine List.ext_getElem ?_ fun j hj₁ _ ↦ ?_
        · simp only [List.length_take, List.length_drop, hU_len]
          omega
        · simp only [U, List.getElem_take, List.getElem_drop]
          have hjM : j < M := lt_of_lt_of_le hj₁ (List.length_take_le _ _)
          exact (congrFun hU_eq ⟨j, hjM⟩).symm
      have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos <| by
        simp only [mid, d, List.length_take, List.length_drop]
        omega
      have hfactor : U ++ mid ++ U <:+: v := ⟨v.take a, v.drop (b + M), by
        have hb : a + M + d = b := by omega
        calc v.take a ++ (U ++ mid ++ U) ++ v.drop (b + M)
            = v.take a ++ (U ++ (mid ++ ((v.drop b).take M ++ (v.drop b).drop M))) := by
              rw [hU₂, List.drop_drop]
              simp [List.append_assoc]
          _ = v.take a ++ (U ++ (mid ++ (v.drop (a + M)).drop d)) := by
              rw [List.take_append_drop, ← hb, List.drop_drop]
          _ = v.take a ++ (U ++ (v.drop a).drop M) := by
              rw [List.take_append_drop, List.drop_drop]
          _ = v := by rw [List.take_append_drop, List.take_append_drop]⟩
      obtain ⟨φ, hφ, s₁, s₂, hsU⟩ := hM₀ U (by omega)
      let ψ : ℕ → List (Fin r) := fun m ↦ if m = k then s₂ ++ mid ++ s₁ else φ m
      have hflat : (ziminWord k).flatMap ψ = (ziminWord k).flatMap φ :=
        List.flatMap_congr fun m hm ↦ ite_eq_right (mem_ziminWord_lt hm).ne
      refine ⟨ψ, fun m hm ↦ ?_, ?_⟩
      · by_cases hmk : m = k
        · simp [ψ, hmk, hmid_ne]
        · simp only [ziminWord_succ, List.mem_append, List.mem_singleton] at hm
          have hmk' : m ∈ ziminWord k := hm.elim (·.elim id (fun h ↦ absurd h hmk)) id
          simp [ψ, hmk, hφ m hmk']
      · refine List.IsInfix.trans ⟨s₁, s₂, ?_⟩ hfactor
        rw [ziminWord_succ, List.flatMap_append, List.flatMap_append, hflat]
        simp [ψ, ← hsU, List.append_assoc]

end ZiminAndReducibility

end Cslib.Word
