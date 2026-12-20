/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Intercode
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid

/-!
# Deciding intercodes of index `n` for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes `L_inter_n` of intercodes of index `n` as decidable for regular languages, citing [125].
This module proves that entry for every `n`: for a finite DFA `M` over a finite alphabet, it is
decidable whether `M.accepts` is an intercode of index `n` (`IsIntercode n`, p. 554).

A language `K` of nonempty words is an intercode of index `n` iff no word lies in both `K^{n+1}`
and `X⁺ Kⁿ X⁺`. A common word, together with its two factorizations, is guessed by marking the
first letter of every factor: `segmentDFA M m cs` reads a word whose letters carry a flag and
accepts iff the flags cut it into `m` nonempty segments, the `k`-th of which passes check
`cs[k]` on the state `M` reaches on it (`mem_accepts_segmentDFA_iff`). `intercodeDFA M n` runs two
such automata side by side, one for the factorization `u₁ ⋯ uₙ₊₁` and one for `w₁ v₁ ⋯ vₙ w₂`, so
`M.accepts` is an intercode of index `n` iff `M.start ∉ M.accept` and `intercodeDFA M n` accepts
no word (`isIntercode_accepts_iff`).

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet. The source takes `n ≥ 1` (p. 516); here `n = 0` is
included. The table cites [125] and gives no procedure; this procedure is not taken from the
source. The table's undecidability entry for linear languages and the
separate row `L_inter` (intercodes of some index) are not formalized here.

## Main definitions

* `Cslib.Language.markFirst`: flag the first letter of a word.
* `Cslib.Language.segmentDFA`, `Cslib.Language.intercodeDFA`: the automata above.

## Main results

* `Cslib.Language.mem_accepts_segmentDFA_iff`, `Cslib.Language.isIntercode_accepts_iff`: the
  automaton characterizations.
* `Cslib.Language.instDecidableIsIntercodeAccepts`: the decision procedure.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open DFA

variable {α σ : Type*}

/-- `markFirst w` pairs each letter of `w` with a flag that is `true` exactly at the first letter.
Concatenating `markFirst` over a list of nonempty words flags where each word starts. -/
@[expose] def markFirst : List α → List (α × Bool)
  | [] => []
  | a :: t => (a, true) :: t.map (·, false)

private theorem map_fst_flatten_markFirst (ws : List (List α)) :
    ((ws.map markFirst).flatten).map Prod.fst = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w <;> simp [markFirst, ih, Function.comp_def]

/-- The check of segment `i`, counted from `1`, in the check list `cs`; index `0` (before the
first segment) passes every state. -/
@[expose] def segmentCheck (cs : List (σ → Bool)) (i : ℕ) (p : σ) : Bool :=
  ((fun _ => true) :: cs).getD i (fun _ => true) p

variable (M : DFA α σ)

/-- `segmentDFA M m cs` reads a word with flagged letters, a flag marking the start of a new
segment. It accepts iff the word splits into exactly `m` nonempty segments starting at the flags,
and the state `M` reaches on segment `k` passes check `cs[k]` (`mem_accepts_segmentDFA_iff`, for
`cs.length = m`). A state records the run of `M` on the current segment and the number of segments
started; `none` is a sink. -/
@[expose] def segmentDFA (m : ℕ) (cs : List (σ → Bool)) :
    DFA (α × Bool) (Option (σ × Fin (m + 1))) where
  step
    | none, _ => none
    | some (p, i), (a, true) =>
      if h : i.val < m ∧ segmentCheck cs i p = true then
        some (M.step M.start a, ⟨i.val + 1, by omega⟩)
      else none
    | some (p, i), (a, false) => if i.val = 0 then none else some (M.step p a, i)
  start := some (M.start, 0)
  accept := {s | s.elim false (fun x => decide (x.2 = Fin.last m) && segmentCheck cs m x.1)}

instance instDecidableMemAcceptSegmentDFA (m : ℕ) (cs : List (σ → Bool)) :
    DecidablePred (· ∈ (segmentDFA M m cs).accept) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

variable {M} {m : ℕ} {cs : List (σ → Bool)}

private theorem evalFrom_segmentDFA_none (l : List (α × Bool)) :
    (segmentDFA M m cs).evalFrom none l = none := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

private theorem evalFrom_segmentDFA_map_false {p : σ} {i : Fin (m + 1)} (hi : i.val ≠ 0)
    (t : List α) :
    (segmentDFA M m cs).evalFrom (some (p, i)) (t.map (·, false)) = some (M.evalFrom p t, i) := by
  induction t generalizing p with
  | nil => rfl
  | cons a t ih =>
    have hstep : (segmentDFA M m cs).step (some (p, i)) (a, false) = some (M.step p a, i) :=
      ite_eq_right hi
    rw [List.map_cons, evalFrom_cons, hstep]
    exact ih

private theorem evalFrom_segmentDFA_mem_accept_iff (hcs : cs.length = m) (segs : List (List α))
    (hsegs : ∀ s ∈ segs, s ≠ []) (p : σ) (i : Fin (m + 1)) :
    (segmentDFA M m cs).evalFrom (some (p, i)) (segs.map markFirst).flatten ∈
        (segmentDFA M m cs).accept ↔
      segmentCheck cs i p = true ∧
        List.Forall₂ (fun s c => c (M.eval s) = true) segs (cs.drop i) := by
  subst hcs
  induction segs generalizing p i with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, evalFrom_nil, List.forall₂_nil_left_iff,
      List.drop_eq_nil_iff]
    change (decide (i = Fin.last _) && segmentCheck cs cs.length p) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_iff, Fin.ext_iff, Fin.val_last]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨by rw [h]; exact hc, h.ge⟩
    · rintro ⟨hc, h⟩
      have h' : i.val = cs.length := le_antisymm (Nat.lt_succ_iff.mp i.isLt) h
      exact ⟨h', h' ▸ hc⟩
  | cons s segs ih =>
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hsegs _ List.mem_cons_self)
    have ih' := ih (fun s hs => hsegs s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons, List.flatten_cons, markFirst, List.cons_append, evalFrom_cons,
      evalFrom_of_append]
    by_cases h : i.val < cs.length ∧ segmentCheck cs i p = true
    · have hstep : (segmentDFA M cs.length cs).step (some (p, i)) (a, true) =
          some (M.step M.start a, ⟨i.val + 1, by omega⟩) := dite_eq_left h
      rw [hstep, evalFrom_segmentDFA_map_false (by simp), ih', List.drop_eq_getElem_cons h.1,
        List.forall₂_cons]
      have hc : ∀ q, segmentCheck cs (i.val + 1) q = cs[i.val] q := fun q => by
        simp [segmentCheck, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]
      simp [h.2, hc, eval, evalFrom_cons]
    · have hstep : (segmentDFA M cs.length cs).step (some (p, i)) (a, true) = none :=
        dite_eq_right h
      rw [hstep, evalFrom_segmentDFA_none, evalFrom_segmentDFA_none]
      simp only [not_and] at h
      refine iff_of_false (by simp [segmentDFA]) fun ⟨hc, hf⟩ => ?_
      have hi : i.val < cs.length := by
        by_contra hi
        rw [List.drop_eq_nil_of_le (by omega)] at hf
        cases hf
      exact absurd hc (by simpa using h hi)

private theorem exists_eq_map_false_append (l : List (α × Bool)) :
    ∃ t : List α, ∃ segs : List (List α), (∀ s ∈ segs, s ≠ []) ∧
      l = t.map (·, false) ++ (segs.map markFirst).flatten := by
  induction l with
  | nil => exact ⟨[], [], by simp, rfl⟩
  | cons x l ih =>
    obtain ⟨t, segs, hs, rfl⟩ := ih
    obtain ⟨a, _ | _⟩ := x
    · exact ⟨a :: t, segs, hs, rfl⟩
    · refine ⟨[], (a :: t) :: segs, ?_, by simp [markFirst]⟩
      simpa using hs

/-- `segmentDFA M m cs` accepts exactly the words obtained by flagging the first letters of `m`
nonempty segments, the `k`-th of which passes check `cs[k]`. -/
theorem mem_accepts_segmentDFA_iff (hcs : cs.length = m) {l : List (α × Bool)} :
    l ∈ (segmentDFA M m cs).accepts ↔ ∃ segs : List (List α), (∀ s ∈ segs, s ≠ []) ∧
      l = (segs.map markFirst).flatten ∧
        List.Forall₂ (fun s c => c (M.eval s) = true) segs cs := by
  constructor
  · intro hl
    obtain ⟨t, segs, hs, rfl⟩ := exists_eq_map_false_append l
    cases t with
    | cons a t =>
      have hstep : (segmentDFA M m cs).step (some (M.start, 0)) (a, false) = none := rfl
      rw [mem_accepts, eval, List.map_cons, List.cons_append, evalFrom_cons] at hl
      rw [show (segmentDFA M m cs).start = some (M.start, 0) from rfl, hstep,
        evalFrom_segmentDFA_none] at hl
      simp [segmentDFA] at hl
    | nil =>
      exact ⟨segs, hs, rfl,
        ((evalFrom_segmentDFA_mem_accept_iff hcs segs hs M.start 0).1 hl).2⟩
  · rintro ⟨segs, hs, rfl, h⟩
    exact (evalFrom_segmentDFA_mem_accept_iff hcs segs hs M.start 0).2 ⟨rfl, h⟩

private theorem forall₂_replicate_right_iff {β : Type*} {R : α → β → Prop} {l : List α} {b : β}
    {n : ℕ} : List.Forall₂ R l (List.replicate n b) ↔ l.length = n ∧ ∀ a ∈ l, R a b := by
  induction n generalizing l with
  | zero =>
    simp only [List.replicate_zero, List.forall₂_nil_right_iff, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩
  | succ n ih => cases l <;> simp [List.replicate_succ, ih, and_left_comm]

private theorem map_zipWith_of_map_fst_eq {a b : List (α × Bool)}
    (h : a.map Prod.fst = b.map Prod.fst) :
    (List.zipWith (fun x y => (x.1, x.2, y.2)) a b).map (Prod.map id Prod.fst) = a ∧
      (List.zipWith (fun x y => (x.1, x.2, y.2)) a b).map (Prod.map id Prod.snd) = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [ih h]

variable (M) [DecidablePred (· ∈ M.accept)]

/-- Reads a word over `α × Bool × Bool`: the first flags must cut it into `n + 1` words of
`M.accepts`, the second flags into `n + 2` nonempty segments `w₁, v₁, …, vₙ, w₂` with every `vᵢ`
in `M.accepts`. It accepts some word iff `M.accepts` is not an intercode of index `n`, provided
`M` rejects the empty word (`isIntercode_accepts_iff`). -/
@[expose] def intercodeDFA (n : ℕ) :
    DFA (α × Bool × Bool) (Option (σ × Fin (n + 1 + 1)) × Option (σ × Fin (n + 2 + 1))) :=
  ((segmentDFA M (n + 1) (List.replicate (n + 1) fun p => decide (p ∈ M.accept))).comap
      (Prod.map id Prod.fst)).inter
    ((segmentDFA M (n + 2) ((fun _ => true) ::
        (List.replicate n (fun p => decide (p ∈ M.accept)) ++ [fun _ => true]))).comap
      (Prod.map id Prod.snd))

instance instDecidableMemAcceptIntercodeDFA (n : ℕ) :
    DecidablePred (· ∈ (intercodeDFA M n).accept) :=
  fun s => show Decidable (s.1 ∈ (segmentDFA M _ _).accept ∧ s.2 ∈ (segmentDFA M _ _).accept)
    from inferInstance

/-- `M.accepts` is an intercode of index `n` iff `M` rejects the empty word and
`intercodeDFA M n` accepts no word. -/
theorem isIntercode_accepts_iff (n : ℕ) :
    IsIntercode n M.accepts ↔ M.start ∉ M.accept ∧ ¬∃ l, l ∈ (intercodeDFA M n).accepts := by
  simp only [intercodeDFA, accepts_inter, accepts_comap]
  constructor
  · rintro ⟨h0, hK⟩
    refine ⟨h0, fun ⟨l, hu, hv⟩ => ?_⟩
    obtain ⟨us, -, hus, hu⟩ := (mem_accepts_segmentDFA_iff (by simp)).1 hu
    obtain ⟨segs, hs, hvs, hv⟩ := (mem_accepts_segmentDFA_iff (by simp)).1 hv
    obtain ⟨w₁, rest, -, hrest, rfl⟩ := List.forall₂_cons_right_iff.1 hv
    have hvt := List.forall₂_take_append _ _ _ hrest
    obtain ⟨w₂, r, -, hr, hd⟩ :=
      List.forall₂_cons_right_iff.1 (List.forall₂_drop_append _ _ _ hrest)
    rw [List.forall₂_nil_right_iff.1 hr] at hd
    simp only [List.length_replicate] at hvt hd
    rw [forall₂_replicate_right_iff] at hu hvt
    have hrest' : rest = rest.take n ++ [w₂] := by rw [← hd, List.take_append_drop]
    refine hK us (rest.take n) hu.1 hvt.1
      (fun u hu' => show M.eval u ∈ M.accept by simpa using hu.2 u hu')
      (fun v hv' => show M.eval v ∈ M.accept by simpa using hvt.2 v hv') w₁ w₂
      (hs _ List.mem_cons_self) (hs _ (by rw [hrest']; simp)) ?_
    have h₁ := congrArg (List.map Prod.fst) hus
    have h₂ := congrArg (List.map Prod.fst) hvs
    simp only [List.map_map, Function.comp_def, Prod.map_fst, id_eq, map_fst_flatten_markFirst]
      at h₁ h₂
    rw [← h₁, h₂]
    conv_lhs => rw [hrest']
    simp
  · rintro ⟨h0, hD⟩
    refine ⟨h0, fun us vs hus hvs huK hvK w₁ w₂ h₁ h₂ heq => hD ?_⟩
    have hne : ∀ u ∈ M.accepts, u ≠ [] := fun u hu h => h0 (by subst h; exact hu)
    have hfst := map_zipWith_of_map_fst_eq (a := (us.map markFirst).flatten)
      (b := ((w₁ :: (vs ++ [w₂])).map markFirst).flatten)
      (by simp only [map_fst_flatten_markFirst, heq]; simp)
    refine ⟨List.zipWith (fun x y => (x.1, x.2, y.2)) (us.map markFirst).flatten
      ((w₁ :: (vs ++ [w₂])).map markFirst).flatten, ?_, ?_⟩
    · change List.map _ _ ∈ (segmentDFA M _ _).accepts
      rw [hfst.1, mem_accepts_segmentDFA_iff (by simp)]
      exact ⟨us, fun u hu => hne u (huK u hu), rfl,
        forall₂_replicate_right_iff.2
          ⟨hus, fun u hu => by simpa using (mem_accepts (M := M)).1 (huK u hu)⟩⟩
    · change List.map _ _ ∈ (segmentDFA M _ _).accepts
      rw [hfst.2, mem_accepts_segmentDFA_iff (by simp)]
      refine ⟨_, ?_, rfl, .cons rfl (List.rel_append
        (forall₂_replicate_right_iff.2 ⟨hvs, fun v hv => ?_⟩) (.cons rfl .nil))⟩
      · intro s hs
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | hs | rfl
        exacts [h₁, hne s (hvK s hs), h₂]
      · simpa using (mem_accepts (M := M)).1 (hvK v hv)

variable [Fintype α] [Fintype σ] [DecidableEq σ]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is an
intercode of index `n`, for every `n` (the row `L_inter_n`, L regular). -/
instance instDecidableIsIntercodeAccepts (n : ℕ) : Decidable (IsIntercode n M.accepts) :=
  decidable_of_iff _ (isIntercode_accepts_iff M n).symm

end Cslib.Language
