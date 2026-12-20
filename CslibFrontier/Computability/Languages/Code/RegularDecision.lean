/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

/-!
# Deciding whether a regular language is a code

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.2, p. 527] state that, given
a deterministic finite automaton accepting `K`, it is decidable whether `K` is a code. This module
proves the case of unrestricted concatenation (`*`-codes): for any finite DFA `M` over a finite
alphabet, `InformationTheory.IsUniquelyDecodable M.accepts` is decidable.

The decision reduces unique decodability to nonemptiness of a product automaton. A factorization
of a word into codewords is encoded by marking the last letter of every factor.
A finite automaton reads such marked words and checks that each marked factor is accepted by
`M`. Two copies of it read the two marking tracks of a word over `α × Bool × Bool`, and a third
component records whether the tracks ever differ (`pairDFA M`). A language without the empty word
is a code exactly when `pairDFA M` accepts nothing (`isUniquelyDecodable_accepts_iff`).

Nonemptiness is decided by computing the reachable states (`DFA.reachFinset`) and testing
whether any is accepting.

## Main definitions

* `Cslib.Language.pairDFA`: the automaton of pairs of distinct cut-marked factorizations.

## Main results

* `Cslib.Language.isUniquelyDecodable_accepts_iff`: `M.accepts` is a code iff it does not
  contain the empty word and `pairDFA M` accepts nothing.
* `Cslib.Language.instDecidableIsUniquelyDecodableAccepts`: Theorem 3.2 for `*`-codes.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory

universe u v

variable {α : Type u} {σ : Type v}

/-- Mark every letter of a word with whether it is the last letter. -/
private def markLast : List α → List (α × Bool)
  | [] => []
  | a :: t => (a, t.isEmpty) :: markLast t

/-- A factorization written as one word, with the last letter of each factor marked `true`. -/
private def encodeCuts (L : List (List α)) : List (α × Bool) :=
  (L.map markLast).flatten

@[simp] private theorem encodeCuts_nil : encodeCuts ([] : List (List α)) = [] := rfl

@[simp] private theorem encodeCuts_cons (u : List α) (L : List (List α)) :
    encodeCuts (u :: L) = markLast u ++ encodeCuts L := rfl

private theorem map_fst_markLast (u : List α) : (markLast u).map Prod.fst = u := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [markLast, ih]

private theorem map_fst_encodeCuts (L : List (List α)) :
    (encodeCuts L).map Prod.fst = L.flatten := by
  induction L with
  | nil => rfl
  | cons u L ih => simp [map_fst_markLast, ih]

private theorem markLast_ne_nil {u : List α} (hu : u ≠ []) : markLast u ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a t => simp [markLast]

/-- A marked factor is determined by the marked word it starts. -/
private theorem markLast_append_inj {u u' : List α} {r r' : List (α × Bool)} (hu : u ≠ [])
    (hu' : u' ≠ []) (h : markLast u ++ r = markLast u' ++ r') : u = u' ∧ r = r' := by
  induction u generalizing u' with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    obtain _ | ⟨a', t'⟩ := u'
    · exact absurd rfl hu'
    simp only [markLast, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, ht⟩, h⟩ := h
    cases t with
    | nil =>
      cases t' with
      | nil => simpa [markLast] using h
      | cons => simp at ht
    | cons b t =>
      cases t' with
      | nil => simp at ht
      | cons b' t' =>
        obtain ⟨h1, h2⟩ := ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h
        exact ⟨by rw [h1], h2⟩

/-- Cut-marked encodings are injective on factorizations into nonempty words. -/
private theorem encodeCuts_injective {L₁ L₂ : List (List α)} (h₁ : ∀ u ∈ L₁, u ≠ [])
    (h₂ : ∀ u ∈ L₂, u ≠ []) (h : encodeCuts L₁ = encodeCuts L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    obtain _ | ⟨u, L₂⟩ := L₂
    · rfl
    · simp only [encodeCuts_nil, encodeCuts_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (markLast_ne_nil (h₂ u (by simp)))
  | cons u L₁ ih =>
    obtain _ | ⟨u', L₂⟩ := L₂
    · simp only [encodeCuts_nil, encodeCuts_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (markLast_ne_nil (h₁ u (by simp)))
    obtain ⟨rfl, ht⟩ := markLast_append_inj (h₁ u (by simp)) (h₂ u' (by simp)) h
    rw [ih (fun v hv => h₁ v (by simp [hv])) (fun v hv => h₂ v (by simp [hv])) ht]

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- The automaton of pairs of distinct cut-marked factorizations of the same word over
`M.accepts`: the word carries one marking track for each factorization. -/
@[expose] def pairDFA :
    DFA (α × Bool × Bool) ((Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) :=
  ((cutDFA.comap fun (a, left, _) => (a, left)).inter
    (cutDFA.comap fun (a, _, right) => (a, right))).inter divergeDFA
where
  /-- The automaton of cut-marked factorizations over `M.accepts`. The state `some none` lies
  between factors, `some (some p)` inside a factor with `M` in state `p`, and `none` is dead. -/
  cutDFA : DFA (α × Bool) (Option (Option σ)) :=
    { step := fun s (a, cut) => s.bind fun o =>
        if cut then (if M.step (o.getD M.start) a ∈ M.accept then some none else none)
        else some (some (M.step (o.getD M.start) a))
      start := some none
      accept := {some none} }
  /-- Record whether the marking tracks ever differ. -/
  divergeDFA : DFA (α × Bool × Bool) (ULift.{v} Bool) :=
    { step := fun d (_, left, right) => ⟨d.down || left != right⟩
      start := ⟨false⟩
      accept := {⟨true⟩} }

private theorem cutDFA_evalFrom_none (z : List (α × Bool)) :
    (pairDFA.cutDFA M).evalFrom none z = none := by
  induction z with
  | nil => rfl
  | cons x z ih => simpa [DFA.evalFrom_cons, pairDFA.cutDFA] using ih

private theorem cutDFA_evalFrom_markLast (o : Option σ) {u : List α} (hu : u ≠ []) :
    (pairDFA.cutDFA M).evalFrom (some o) (markLast u) =
      if M.evalFrom (o.getD M.start) u ∈ M.accept then some none else none := by
  induction u generalizing o with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [markLast, List.isEmpty_cons, DFA.evalFrom_cons]
      exact ih (some _) (List.cons_ne_nil _ _)

private theorem cutDFA_evalFrom_encodeCuts {L : List (List α)}
    (hL : ∀ u ∈ L, u ∈ M.accepts ∧ u ≠ []) :
    (pairDFA.cutDFA M).evalFrom (some none) (encodeCuts L) = some none := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    obtain ⟨hu, hne⟩ := hL u (by simp)
    have hu' : M.evalFrom M.start u ∈ M.accept := hu
    rw [encodeCuts_cons, DFA.evalFrom_of_append, cutDFA_evalFrom_markLast M _ hne,
      Option.getD_none]
    simp only [hu', ↓reduceIte]
    exact ih fun v hv => hL v (by simp [hv])

/-- A run of `pairDFA.cutDFA M` that ends between factors finishes the current factor and then reads
whole factors. -/
private theorem exists_of_cutDFA_evalFrom {o : Option σ} {z : List (α × Bool)}
    (h : (pairDFA.cutDFA M).evalFrom (some o) z = some none) :
    (z = [] ∧ o = none) ∨ ∃ u L, u ≠ [] ∧ M.evalFrom (o.getD M.start) u ∈ M.accept ∧
      (∀ v ∈ L, v ∈ M.accepts ∧ v ≠ []) ∧ z = markLast u ++ encodeCuts L := by
  induction z generalizing o with
  | nil => exact Or.inl ⟨rfl, by simpa using h⟩
  | cons x z ih =>
    right
    obtain ⟨a, b⟩ := x
    rw [DFA.evalFrom_cons] at h
    cases b with
    | true =>
      by_cases hp : M.step (o.getD M.start) a ∈ M.accept
      · have hs : (pairDFA.cutDFA M).step (some o) (a, true) = some none := by
          simp [pairDFA.cutDFA, hp]
        rw [hs] at h
        rcases ih h with ⟨rfl, -⟩ | ⟨u, L, hu, hacc, hL, rfl⟩
        · exact ⟨[a], [], by simp, by simpa using hp, by simp, by simp [markLast]⟩
        · refine ⟨[a], u :: L, by simp, by simpa using hp, ?_, by simp [markLast]⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨hacc, hu⟩, hL⟩
      · have hs : (pairDFA.cutDFA M).step (some o) (a, true) = none := by simp [pairDFA.cutDFA, hp]
        rw [hs, cutDFA_evalFrom_none] at h
        exact absurd h (by simp)
    | false =>
      have hs : (pairDFA.cutDFA M).step (some o) (a, false) =
          some (some (M.step (o.getD M.start) a)) := by
        simp [pairDFA.cutDFA]
      rw [hs] at h
      rcases ih h with ⟨-, h'⟩ | ⟨u, L, hu, hacc, hL, rfl⟩
      · simp at h'
      · exact ⟨a :: u, L, by simp, by simpa using hacc, hL, by simp [markLast, hu]⟩

/-- `pairDFA.cutDFA M` accepts exactly the cut-marked factorizations into nonempty words of
`M.accepts`. -/
private theorem mem_accepts_cutDFA {z : List (α × Bool)} :
    z ∈ (pairDFA.cutDFA M).accepts ↔ ∃ L, (∀ u ∈ L, u ∈ M.accepts ∧ u ≠ []) ∧ encodeCuts L = z := by
  constructor
  · intro h
    rcases exists_of_cutDFA_evalFrom M (o := none) h with ⟨rfl, -⟩ | ⟨u, L, hu, hacc, hL, rfl⟩
    · exact ⟨[], by simp, rfl⟩
    · refine ⟨u :: L, ?_, rfl⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hacc, hu⟩, hL⟩
  · rintro ⟨L, hL, rfl⟩
    exact cutDFA_evalFrom_encodeCuts M hL

private theorem divergeDFA_evalFrom (d : ULift.{v} Bool) (z : List (α × Bool × Bool)) :
    ((pairDFA.divergeDFA.{u, v} (α := α)).evalFrom d z).down = true ↔
      d.down = true ∨ ∃ x ∈ z, (let (_, left, right) := x; left ≠ right) := by
  induction z generalizing d with
  | nil => simp
  | cons x z ih =>
    obtain ⟨a, left, right⟩ := x
    rw [DFA.evalFrom_cons, ih]
    simp only [pairDFA.divergeDFA, Bool.or_eq_true, bne_iff_ne, List.mem_cons, exists_eq_or_imp]
    tauto

private theorem mem_accepts_pairDFA {z : List (α × Bool × Bool)} :
    z ∈ (pairDFA M).accepts ↔ z.map (fun (a, left, _) => (a, left)) ∈ (pairDFA.cutDFA M).accepts ∧
      z.map (fun (a, _, right) => (a, right)) ∈ (pairDFA.cutDFA M).accepts ∧
      ∃ x ∈ z, (let (_, left, right) := x; left ≠ right) := by
  have hd : z ∈ (pairDFA.divergeDFA : DFA (α × Bool × Bool) (ULift.{v} Bool)).accepts ↔
      ∃ x ∈ z, (let (_, left, right) := x; left ≠ right) := by
    have := divergeDFA_evalFrom (α := α) (d := (⟨false⟩ : ULift.{v} Bool)) z
    simp only [Bool.false_eq_true, false_or] at this
    rw [← this]
    change (pairDFA.divergeDFA.{u, v} (α := α)).evalFrom ⟨false⟩ z ∈
      ({⟨true⟩} : Set (ULift.{v} Bool)) ↔ _
    rw [Set.mem_singleton_iff, ULift.ext_iff]
  rw [pairDFA, DFA.accepts_inter, Language.mem_inf, DFA.accepts_inter, Language.mem_inf,
    DFA.accepts_comap, DFA.accepts_comap, hd, and_assoc]
  rfl

/-- Acceptance in `pairDFA M` is decidable when state equality in `M` is decidable. -/
instance instDecidableMemAcceptPairDFA [DecidableEq σ] : DecidablePred (· ∈ (pairDFA M).accept) :=
  fun ((s₁, s₂), differs) => inferInstanceAs
    (Decidable ((s₁ = some none ∧ s₂ = some none) ∧ differs = (⟨true⟩ : ULift.{v} Bool)))

/-- Two tracks over the same letters combine into one word over `α × Bool × Bool`. -/
private theorem map_zipWith_tracks {e₁ e₂ : List (α × Bool)}
    (h : e₁.map Prod.fst = e₂.map Prod.fst) :
    let zipped := List.zipWith (fun x y => (x.1, x.2, y.2)) e₁ e₂
    zipped.map (fun (a, left, _) => (a, left)) = e₁ ∧
      zipped.map (fun (a, _, right) => (a, right)) = e₂ := by
  induction e₁ generalizing e₂ with
  | nil => cases e₂ <;> simp_all
  | cons x e₁ ih =>
    obtain _ | ⟨y, e₂⟩ := e₂
    · simp at h
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    simp only [List.zipWith_cons_cons, List.map_cons, h₁, h₂, List.cons.injEq, and_true]
    exact ⟨trivial, Prod.ext h.1 rfl⟩

/-- **Codes recognized by automata.** `M.accepts` is a code exactly when it does not contain the
empty word and no word has two distinct factorizations into its words, i.e. `pairDFA M` accepts
nothing. -/
theorem isUniquelyDecodable_accepts_iff :
    IsUniquelyDecodable (M.accepts : Set (List α)) ↔
      M.start ∉ M.accept ∧ ¬∃ z, z ∈ (pairDFA M).accepts := by
  constructor
  · intro h
    refine ⟨h.epsilon_notMem, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨h₁, h₂, x, hx, hne⟩ := (mem_accepts_pairDFA M).mp hz
    obtain ⟨L₁, hL₁, he₁⟩ := (mem_accepts_cutDFA M).mp h₁
    obtain ⟨L₂, hL₂, he₂⟩ := (mem_accepts_cutDFA M).mp h₂
    have hflat : L₁.flatten = L₂.flatten := by
      rw [← map_fst_encodeCuts, ← map_fst_encodeCuts, he₁, he₂, List.map_map, List.map_map]
      rfl
    have heq := h L₁ L₂ (fun u hu => (hL₁ u hu).1) (fun u hu => (hL₂ u hu).1) hflat
    have hmap :
        z.map (fun (a, left, _) => (a, left)) = z.map (fun (a, _, right) => (a, right)) := by
      rw [← he₁, ← he₂, heq]
    rw [List.map_inj_left] at hmap
    exact hne (congrArg Prod.snd (hmap x hx))
  · rintro ⟨hstart, hpair⟩ L₁ L₂ h₁ h₂ hflat
    have hne : ∀ u ∈ (M.accepts : Set (List α)), u ≠ [] := by
      rintro u hu rfl
      exact hstart hu
    by_contra hL
    set e₁ := encodeCuts L₁
    set e₂ := encodeCuts L₂
    have hfst : e₁.map Prod.fst = e₂.map Prod.fst := by
      rw [map_fst_encodeCuts, map_fst_encodeCuts, hflat]
    obtain ⟨hz₁, hz₂⟩ := map_zipWith_tracks hfst
    refine hpair ⟨List.zipWith (fun x y => (x.1, x.2, y.2)) e₁ e₂,
      (mem_accepts_pairDFA M).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hz₁, mem_accepts_cutDFA]
      exact ⟨L₁, fun u hu => ⟨h₁ u hu, hne u (h₁ u hu)⟩, rfl⟩
    · rw [hz₂, mem_accepts_cutDFA]
      exact ⟨L₂, fun u hu => ⟨h₂ u hu, hne u (h₂ u hu)⟩, rfl⟩
    · by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply hL
      refine encodeCuts_injective (fun u hu => hne u (h₁ u hu)) (fun u hu => hne u (h₂ u hu)) ?_
      change e₁ = e₂
      refine hz₁.symm.trans (Eq.trans ?_ hz₂)
      exact List.map_congr_left fun x hx => by simp only [hall x hx]

/-- **Jürgensen–Konstantinidis, Theorem 3.2 (`*`-codes).** Whether the language of a finite
DFA over a finite alphabet is a code is decidable. -/
instance instDecidableIsUniquelyDecodableAccepts [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (IsUniquelyDecodable (M.accepts : Set (List α))) :=
  decidable_of_iff _ (isUniquelyDecodable_accepts_iff M).symm

private example : IsUniquelyDecodable
    ({ step := fun _ _ => (), start := (), accept := ∅ } : DFA Unit Unit).accepts := by
  decide

end Cslib.Language
