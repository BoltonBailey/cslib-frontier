/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Trace.Basic
public import Mathlib.Order.Minimal

/-!
# Dependence graph and dependence order of a Mazurkiewicz trace

Because every letter `a` depends on itself (`¬ I.Adj a a`), all occurrences of `a` in equivalent
words appear in the same relative order. Thus every trace `t : Trace I` has a canonical finite set
of letter occurrences `Trace.Occ t`, whose elements are pairs `(a, k)` with `k < t.count a`.

In any word `w` representing `t`, position `i : Fin w.length` denotes the occurrence
`wordOcc w i = ⟨w[i.val], (w.take i.val).count w[i.val]⟩`. Direct dependence between occurrences—
dependent letters (`¬ I.Adj e₁.letter e₂.letter`) with `e₁` occurring strictly before `e₂`—is
invariant under adjacent swaps of independent letters (`wordDepEdge_of_adjSwap`) and descends to
a relation `Trace.depEdge t` on `Occurrence α`. Its reflexive-transitive closure equips
`Trace.Occ t` with a canonical `PartialOrder`, the **dependence order** (or **dependence poset**)
of `t` (Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8
[DiekertMetivier1997]).

## Main definitions

* `Cslib.Language.Trace.Occurrence`: a letter paired with its zero-based occurrence index.
* `Cslib.Language.Trace.Occ`: the finite set of occurrences belonging to a trace `t`, equipped
  with its canonical `PartialOrder` (the dependence order).
* `Cslib.Language.Trace.depEdge`: direct dependence relation between occurrences of a trace.
* `Cslib.Language.Trace.HasDepChain`: existence of a strictly increasing chain of length `n` in
  the dependence order ending at a given occurrence.
* `Cslib.Language.Trace.depHeight`: the zero-based height (longest strict chain length ending at
  the occurrence) in the dependence order.

## Main results

* `Cslib.Language.Trace.eq_iff_depEdge`: two traces are equal iff they have the same letter
  multiplicities and the same direct dependence relation on occurrences.
* `Cslib.Language.Trace.Occ.isMin_iff_index_zero_and_of_dvd`: minimal elements of the dependence
  order are precisely the first (`index = 0`) occurrences of letters that left-divide the trace.
* `Cslib.Language.Trace.depHeight_eq_zero_iff_isMin`: height `0` characterizes minimal occurrences.
* `Cslib.Language.Trace.depHeight_lt_of_lt`: strict dependence order strictly increases height.
* `Cslib.Language.Trace.exists_depEdge_depHeight_eq`: every occurrence of height `k + 1` has a
  direct predecessor of height `k`.

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
-/

public section

universe u

namespace Cslib.Language.Trace

variable {α : Type u} {I : SimpleGraph α}

/-- A letter occurrence: `(letter, index)` denotes the `index`-th (0-based) copy of `letter`. -/
@[ext]
structure Occurrence (α : Type u) where
  /-- The letter at this occurrence. -/
  letter : α
  /-- Zero-based occurrence index among copies of `letter`. -/
  index : ℕ

/-- The canonical occurrence at position `i` of a word `w`. -/
@[expose] def wordOcc [DecidableEq α] (w : List α) (i : Fin w.length) : Occurrence α :=
  ⟨w[i.val], (w.take i.val).count w[i.val]⟩

theorem wordOcc_append_left [DecidableEq α] (u v : List α) (i : Fin u.length) :
    wordOcc (u ++ v)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (List.length_append ▸ Nat.le_add_right _ _)⟩ =
      wordOcc u i :=
  Occurrence.ext (List.getElem_append_left i.isLt) <| by
    simp only [wordOcc, List.getElem_append_left i.isLt, List.take_append_of_le_length i.isLt.le]

theorem wordOcc_append_right [DecidableEq α] (u v : List α) (j : Fin v.length) :
    wordOcc (u ++ v) ⟨u.length + j.val, by
      rw [List.length_append]
      exact Nat.add_lt_add_left j.isLt _⟩ =
      ⟨v[j.val], u.count v[j.val] + (v.take j.val).count v[j.val]⟩ :=
  Occurrence.ext (by simp [wordOcc]) <| by
    simp [wordOcc, List.take_append, List.take_of_length_le, List.count_append]

/-- Shift an occurrence's index up by `1` when prepending a single letter `c`. -/
private def shiftCons [DecidableEq α] (c : α) (e : Occurrence α) : Occurrence α :=
  ⟨e.letter, if e.letter = c then e.index + 1 else e.index⟩

private theorem shiftCons_injective [DecidableEq α] (c : α) :
    Function.Injective (shiftCons c) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [shiftCons, Occurrence.mk.injEq] at h
  grind

private theorem shiftCons_ne_zero [DecidableEq α] (c : α) (e : Occurrence α) :
    shiftCons c e ≠ ⟨c, 0⟩ := by
  cases e
  simp only [shiftCons, ne_eq, Occurrence.mk.injEq]
  grind

private theorem wordOcc_cons_succ [DecidableEq α] (c : α) (ws : List α) (i : Fin ws.length) :
    wordOcc (c :: ws) i.succ = shiftCons c (wordOcc ws i) := by
  ext
  · rfl
  · simp only [wordOcc, shiftCons, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ,
      List.count_cons, beq_iff_eq]
    grind

private theorem exists_shiftCons_of_ne_zero [DecidableEq α] (c : α) {e : Occurrence α}
    (hne : e ≠ ⟨c, 0⟩) : ∃ e', shiftCons c e' = e := by
  rcases e with ⟨a, k⟩
  refine ⟨⟨a, if a = c then k - 1 else k⟩, ?_⟩
  simp only [shiftCons, ne_eq, Occurrence.mk.injEq] at hne ⊢
  grind

theorem wordOcc_index_lt [DecidableEq α] (w : List α) (i : Fin w.length) :
    (wordOcc w i).index < w.count (wordOcc w i).letter := by
  have hc := congrArg (List.count w[i.val]) (List.take_append_drop i.val w)
  rw [List.drop_eq_getElem_cons i.isLt, List.count_append, List.count_cons_self] at hc
  simp only [wordOcc]
  omega

theorem wordOcc_index_lt_of_lt [DecidableEq α] {w : List α} {i j : Fin w.length}
    (hij : i < j) (heq : w[i.val] = w[j.val]) : (wordOcc w i).index < (wordOcc w j).index := by
  have h := wordOcc_index_lt (w.take j.val)
    ⟨i.val, List.length_take ▸ Nat.lt_min.mpr ⟨hij, i.isLt⟩⟩
  simpa [wordOcc, List.take_take, Nat.min_eq_left hij.le, heq] using h

theorem wordOcc_injective [DecidableEq α] (w : List α) : Function.Injective (wordOcc w) := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd (congrArg Occurrence.index h)
      (wordOcc_index_lt_of_lt hij (congrArg Occurrence.letter h)).ne
  · rfl
  · exact absurd (congrArg Occurrence.index h)
      (wordOcc_index_lt_of_lt hji (congrArg Occurrence.letter h).symm).ne'

theorem exists_wordOcc_eq [DecidableEq α] {w : List α} {a : α} {k : ℕ} (hk : k < w.count a) :
    ∃ i : Fin w.length, wordOcc w i = ⟨a, k⟩ := by
  induction w generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    by_cases h0 : b = a ∧ k = 0
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [wordOcc, h0.1, h0.2]⟩
    · obtain ⟨i, hi⟩ := ih (k := if b = a then k - 1 else k) (by
        simp only [List.count_cons, beq_iff_eq] at hk
        grind)
      refine ⟨i.succ, ?_⟩
      rw [wordOcc_cons_succ, hi]
      simp only [shiftCons, Occurrence.mk.injEq]
      grind

/-- Occurrence `e₁` strictly precedes `e₂` in a word `w`. -/
@[expose] def wordPrecedes [DecidableEq α] (w : List α) (e₁ e₂ : Occurrence α) : Prop :=
  ∃ i j : Fin w.length, i < j ∧ wordOcc w i = e₁ ∧ wordOcc w j = e₂

private theorem not_wordPrecedes_cons_zero [DecidableEq α] (c : α) (ws : List α)
    (e₁ : Occurrence α) : ¬ wordPrecedes (c :: ws) e₁ ⟨c, 0⟩ := by
  rintro ⟨i, j, hij, _, hj⟩
  have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := wordOcc_injective (c :: ws) hj
  exact Nat.not_lt_zero _ (hj0 ▸ hij)

private theorem wordPrecedes_cons_shiftCons [DecidableEq α] (c : α) (ws : List α)
    (e₁ e₂ : Occurrence α) :
    wordPrecedes (c :: ws) (shiftCons c e₁) (shiftCons c e₂) ↔ wordPrecedes ws e₁ e₂ :=
  ⟨fun ⟨i, j, hij, hi, hj⟩ => match i, j, hij, hi, hj with
    | ⟨0, _⟩, _, _, hi, _ => (shiftCons_ne_zero c e₁ hi.symm).elim
    | ⟨_ + 1, _⟩, ⟨0, _⟩, hij, _, _ => (Nat.not_lt_zero _ hij).elim
    | ⟨i' + 1, hi'⟩, ⟨j' + 1, hj'⟩, hij, hi, hj =>
      ⟨⟨i', Nat.lt_of_succ_lt_succ hi'⟩, ⟨j', Nat.lt_of_succ_lt_succ hj'⟩,
        Nat.lt_of_succ_lt_succ hij, shiftCons_injective c (wordOcc_cons_succ c ws _ ▸ hi),
        shiftCons_injective c (wordOcc_cons_succ c ws _ ▸ hj)⟩,
    fun ⟨i, j, hij, hi, hj⟩ => ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij,
      (wordOcc_cons_succ c ws i).trans (congrArg _ hi),
      (wordOcc_cons_succ c ws j).trans (congrArg _ hj)⟩⟩

private theorem wordPrecedes_cons_zero_shiftCons [DecidableEq α] (c : α) (ws : List α)
    (e₂ : Occurrence α) :
    wordPrecedes (c :: ws) ⟨c, 0⟩ (shiftCons c e₂) ↔ e₂.index < ws.count e₂.letter :=
  ⟨fun ⟨_, j, _, _, hj⟩ => match j, hj with
    | ⟨0, _⟩, hj => (shiftCons_ne_zero c e₂ hj.symm).elim
    | ⟨j' + 1, hj'⟩, hj =>
      shiftCons_injective c (wordOcc_cons_succ c ws ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ ▸ hj) ▸
        wordOcc_index_lt ws ⟨j', Nat.lt_of_succ_lt_succ hj'⟩,
    fun hlt => let ⟨j, hj⟩ := exists_wordOcc_eq hlt
      ⟨⟨0, Nat.zero_lt_succ _⟩, j.succ, Nat.zero_lt_succ _, rfl,
        (wordOcc_cons_succ c ws j).trans (congrArg _ hj)⟩⟩

/-- Filtering to `P` preserves `wordPrecedes` for occurrences whose letters satisfy `P`. -/
private theorem wordPrecedes_filter_iff [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {w : List α} {e₁ e₂ : Occurrence α} (h₁ : P e₁.letter) (h₂ : P e₂.letter) :
    wordPrecedes (w.filter (fun x => decide (P x))) e₁ e₂ ↔ wordPrecedes w e₁ e₂ := by
  induction w generalizing e₁ e₂ with
  | nil => simp [wordPrecedes]
  | cons c ws ih =>
    by_cases hc : P c
    · simp only [List.filter_cons, hc, decide_true, ↓reduceIte]
      by_cases h2 : e₂ = ⟨c, 0⟩
      · subst h2
        simp only [not_wordPrecedes_cons_zero]
      · obtain ⟨e₂', rfl⟩ := exists_shiftCons_of_ne_zero c h2
        by_cases h1 : e₁ = ⟨c, 0⟩
        · subst h1
          rw [wordPrecedes_cons_zero_shiftCons, wordPrecedes_cons_zero_shiftCons,
            List.count_filter (a := e₂'.letter) (p := fun x => decide (P x)) (decide_eq_true h₂)]
        · obtain ⟨e₁', rfl⟩ := exists_shiftCons_of_ne_zero c h1
          rw [wordPrecedes_cons_shiftCons, wordPrecedes_cons_shiftCons]
          exact ih h₁ h₂
    · have hs : ∀ {e : Occurrence α}, P e.letter → shiftCons c e = e := fun he =>
        Occurrence.ext rfl (by simp [shiftCons, show _ ≠ c from fun h => hc (h ▸ he)])
      simp only [List.filter_cons, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih h₁ h₂, ← wordPrecedes_cons_shiftCons c ws, hs h₁, hs h₂]

/-- Direct dependence between two occurrences in a word `w`: their letters are dependent and `e₁`
strictly precedes `e₂` in `w`. -/
@[expose] def wordDepEdge [DecidableEq α] (I : SimpleGraph α) (w : List α)
    (e₁ e₂ : Occurrence α) : Prop :=
  ¬ I.Adj e₁.letter e₂.letter ∧ wordPrecedes w e₁ e₂

/-- Adjacent swaps of independent letters preserve the direct dependence relation. -/
theorem wordDepEdge_of_adjSwap [DecidableEq α] {u v : List α} (hswap : AdjSwap I u v) :
    wordDepEdge I u = wordDepEdge I v := by
  funext e₁ e₂
  refine propext (and_congr_right fun hdep => ?_)
  have hfilt := ofList_eq_iff_filter_pair.mp (ofList_eq_ofList_of_adjSwap hswap)
    e₁.letter e₂.letter hdep
  rw [← wordPrecedes_filter_iff (fun x => x = e₁.letter ∨ x = e₂.letter) (Or.inl rfl) (Or.inr rfl),
    hfilt, wordPrecedes_filter_iff (fun x => x = e₁.letter ∨ x = e₂.letter)
      (Or.inl rfl) (Or.inr rfl)]

/-- Direct dependence relation between letter occurrences in a trace `t`. -/
def depEdge [DecidableEq α] (t : Trace I) (e₁ e₂ : Occurrence α) : Prop :=
  Trace.liftOn I (fun w => wordDepEdge I w e₁ e₂)
    (fun _ _ h => congrFun (congrFun (wordDepEdge_of_adjSwap h) e₁) e₂) t

@[simp] theorem depEdge_ofList [DecidableEq α] (w : List α) (e₁ e₂ : Occurrence α) :
    (Trace.ofList I w).depEdge e₁ e₂ ↔ wordDepEdge I w e₁ e₂ := by
  rw [depEdge, liftOn_ofList]

theorem depEdge_not_adj [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : ¬ I.Adj e₁.letter e₂.letter :=
  t.induction_on (motive := fun t => t.depEdge e₁ e₂ → _)
    (fun w h => ((depEdge_ofList w e₁ e₂).mp h).1) h

theorem depEdge_index_lt_left [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : e₁.index < t.count e₁.letter :=
  t.induction_on (motive := fun t => t.depEdge e₁ e₂ → e₁.index < t.count e₁.letter)
    (fun w h =>
      let ⟨_, i, _, _, hi, _⟩ := (depEdge_ofList w e₁ e₂).mp h
      hi ▸ count_ofList _ w ▸ wordOcc_index_lt w i) h

theorem depEdge_index_lt_right [DecidableEq α] {t : Trace I} {e₁ e₂ : Occurrence α}
    (h : t.depEdge e₁ e₂) : e₂.index < t.count e₂.letter :=
  t.induction_on (motive := fun t => t.depEdge e₁ e₂ → e₂.index < t.count e₂.letter)
    (fun w h =>
      let ⟨_, _, j, _, _, hj⟩ := (depEdge_ofList w e₁ e₂).mp h
      hj ▸ count_ofList _ w ▸ wordOcc_index_lt w j) h

/-- Two words over `{a, b}` that are permutations with identical occurrence precedence are equal. -/
private theorem binary_list_eq_of_precedes [DecidableEq α] {a b : α} (hab : a ≠ b)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (hl : ∀ x ∈ l₁, x = a ∨ x = b)
    (hprec : ∀ j k, wordPrecedes l₁ ⟨a, j⟩ ⟨b, k⟩ ↔ wordPrecedes l₂ ⟨a, j⟩ ⟨b, k⟩) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hperm.nil_eq
  | cons x xs ih =>
    cases l₂ with
    | nil => exact (List.cons_ne_nil x xs hperm.symm.nil_eq.symm).elim
    | cons y ys =>
      have hmem (c d : α) (cs ds : List α) (hcd : c ≠ d) (hp : (c :: cs).Perm (d :: ds)) :
          wordPrecedes (c :: cs) ⟨c, 0⟩ ⟨d, 0⟩ :=
        (show shiftCons c ⟨d, 0⟩ = ⟨d, 0⟩ by simp [shiftCons, hcd.symm]) ▸
          (wordPrecedes_cons_zero_shiftCons c cs ⟨d, 0⟩).mpr (List.count_pos_iff.mpr <|
            (List.mem_cons.mp (hp.mem_iff.mpr List.mem_cons_self)).resolve_left hcd.symm)
      have hxy : x = y := by
        rcases hl x List.mem_cons_self with rfl | rfl <;>
          rcases hl y (hperm.mem_iff.mpr List.mem_cons_self) with rfl | rfl
        · rfl
        · exact (not_wordPrecedes_cons_zero _ _ _ ((hprec 0 0).mp (hmem _ _ _ _ hab hperm))).elim
        · exact (not_wordPrecedes_cons_zero _ _ _
            ((hprec 0 0).mpr (hmem _ _ _ _ hab hperm.symm))).elim
        · rfl
      subst hxy
      refine congrArg (x :: ·) (ih hperm.cons_inv
        (fun z hz => hl z (List.mem_cons_of_mem _ hz)) fun j k => ?_)
      rw [← wordPrecedes_cons_shiftCons x xs, ← wordPrecedes_cons_shiftCons x ys]
      rcases hl x List.mem_cons_self with rfl | rfl
      · simpa only [shiftCons, ↓reduceIte, hab.symm] using hprec (j + 1) k
      · simpa only [shiftCons, ↓reduceIte, hab] using hprec j (k + 1)

/-- **Dependence-graph characterization of traces** [DiekertMetivier1997]: two traces are
equal if and only if they have the same letter multiplicities and the same direct dependence
relation on occurrences. -/
theorem eq_iff_depEdge [DecidableEq α] {t₁ t₂ : Trace I} :
    t₁ = t₂ ↔ (∀ a, t₁.count a = t₂.count a) ∧ t₁.depEdge = t₂.depEdge := by
  refine ⟨fun h => h ▸ ⟨fun _ => rfl, rfl⟩, fun ⟨hcount, hedge⟩ => ?_⟩
  induction t₁ using Trace.induction_on with | h u =>
  induction t₂ using Trace.induction_on with | h v =>
  have hperm : u.Perm v :=
    List.perm_iff_count.mpr fun a => by simpa only [count_ofList] using hcount a
  refine ofList_eq_iff_filter_pair.mpr fun a b hab => ?_
  have hpf := hperm.filter fun x => decide (x = a ∨ x = b)
  by_cases heq : a = b
  · subst heq
    have h1 : ∀ x ∈ u.filter (fun x => decide (x = a ∨ x = a)), x = a := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    rw [List.eq_replicate_iff.mpr ⟨rfl, h1⟩,
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => h1 x (hpf.mem_iff.mpr hx)⟩, hpf.length_eq]
  · refine binary_list_eq_of_precedes heq hpf
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) fun j k => ?_
    rw [wordPrecedes_filter_iff (fun x => x = a ∨ x = b) (Or.inl rfl) (Or.inr rfl),
      wordPrecedes_filter_iff (fun x => x = a ∨ x = b) (Or.inl rfl) (Or.inr rfl)]
    have he := congrFun (congrFun hedge ⟨a, j⟩) ⟨b, k⟩
    simp only [depEdge_ofList, wordDepEdge] at he
    exact ⟨fun hp => ((eq_iff_iff.mp he).mp ⟨hab, hp⟩).2,
      fun hp => ((eq_iff_iff.mp he).mpr ⟨hab, hp⟩).2⟩

/-! ### The dependence poset `Occ t` -/

/-- The canonical finite set of letter occurrences of a trace `t`, equipped with the dependence
partial order. -/
@[ext]
structure Occ [DecidableEq α] (t : Trace I) where
  /-- The letter at this occurrence. -/
  letter : α
  /-- Zero-based index among copies of `letter` in `t`. -/
  index : ℕ
  /-- The index is strictly less than the multiplicity of `letter` in `t`. -/
  index_lt : index < t.count letter

namespace Occ

/-- Forget the trace bound to obtain the underlying `Occurrence α`. -/
@[expose] def toOccurrence [DecidableEq α] {t : Trace I} (e : Occ t) : Occurrence α :=
  ⟨e.letter, e.index⟩

theorem toOccurrence_injective [DecidableEq α] {t : Trace I} :
    Function.Injective (toOccurrence (t := t)) :=
  fun _ _ h => Occ.ext (congrArg Occurrence.letter h) (congrArg Occurrence.index h)

/-- The unique position of an occurrence `e : Occ (ofList I w)` inside `w`. -/
private theorem exists_pos [DecidableEq α] {w : List α} (e : Occ (Trace.ofList I w)) :
    ∃ i : Fin w.length, wordOcc w i = e.toOccurrence :=
  exists_wordOcc_eq (by simpa only [count_ofList] using e.index_lt)

/-- Direct dependence lifted to `Occ t`. -/
@[expose] def Edge [DecidableEq α] {t : Trace I} (e₁ e₂ : Occ t) : Prop :=
  t.depEdge e₁.toOccurrence e₂.toOccurrence

/-- The dependence order on `Occ t`: reflexive-transitive closure of direct dependence. -/
instance [DecidableEq α] (t : Trace I) : PartialOrder (Occ t) where
  le e₁ e₂ := Relation.ReflTransGen Edge e₁ e₂
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    induction t using Trace.induction_on with
    | h w =>
      have hpos : ∀ {x y : Occ (Trace.ofList I w)},
          Relation.ReflTransGen Edge x y →
          ∀ {i j : Fin w.length}, wordOcc w i = x.toOccurrence → wordOcc w j = y.toOccurrence →
            i ≤ j := by
        intro x y hxy
        induction hxy with
        | refl =>
          intro i j hi hj
          exact le_of_eq (wordOcc_injective w (hi.trans hj.symm))
        | tail _ hstep ih =>
          intro i k hi hk
          rcases (depEdge_ofList w _ _).mp hstep with ⟨_, i', k', hlt, hi', hk'⟩
          have hk_eq : k' = k := wordOcc_injective w (hk'.trans hk.symm)
          exact le_trans (ih hi hi') (le_of_lt (hk_eq ▸ hlt))
      obtain ⟨i₁, hi₁⟩ := exists_pos e₁
      obtain ⟨i₂, hi₂⟩ := exists_pos e₂
      have hij : i₁ = i₂ := le_antisymm (hpos h₁₂ hi₁ hi₂) (hpos h₂₁ hi₂ hi₁)
      exact toOccurrence_injective (hi₁.symm.trans ((congrArg (wordOcc w) hij).trans hi₂))

theorem le_iff_reflTransGen [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} :
    e₁ ≤ e₂ ↔ Relation.ReflTransGen Edge e₁ e₂ := Iff.rfl

theorem lt_of_edge [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (h : Edge e₁ e₂) : e₁ < e₂ := by
  refine lt_of_le_of_ne (.single h) fun heq => ?_
  subst heq
  induction t using Trace.induction_on with | h w =>
  rcases (depEdge_ofList w _ _).mp h with ⟨_, i, j, hij, hi, hj⟩
  exact hij.ne (wordOcc_injective w (hi.trans hj.symm))

theorem lt_iff_transGen [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} :
    e₁ < e₂ ↔ Relation.TransGen Edge e₁ e₂ :=
  ⟨fun h => (Relation.reflTransGen_iff_eq_or_transGen.mp h.le).resolve_left h.ne.symm,
    fun h => h.head_induction_on lt_of_edge fun hstep _ ih => lt_trans (lt_of_edge hstep) ih⟩

/-- Position monotonicity in any representative word along `<` in `Occ (ofList I w)`. -/
theorem pos_lt_of_lt [DecidableEq α] {w : List α} {e₁ e₂ : Occ (Trace.ofList I w)}
    (hlt : e₁ < e₂) {i₁ i₂ : Fin w.length}
    (h₁ : wordOcc w i₁ = e₁.toOccurrence) (h₂ : wordOcc w i₂ = e₂.toOccurrence) : i₁ < i₂ := by
  have htg := lt_iff_transGen.mp hlt
  clear hlt
  induction htg generalizing i₂ with
  | single hedge =>
    rcases (depEdge_ofList w _ _).mp hedge with ⟨_, j₁, j₂, hjlt, hj₁, hj₂⟩
    exact wordOcc_injective w (h₁.trans hj₁.symm) ▸ wordOcc_injective w (h₂.trans hj₂.symm) ▸ hjlt
  | tail _ hstep ih =>
    rcases (depEdge_ofList w _ _).mp hstep with ⟨_, j₁, j₂, hjlt, hj₁, hj₂⟩
    exact lt_trans (ih hj₁) (wordOcc_injective w (h₂.trans hj₂.symm) ▸ hjlt)

/-- Every strict inequality `e₁ < e₂` in `Occ t` factors through a direct dependence edge into
`e₂`. -/
private theorem exists_edge_of_lt [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (hlt : e₁ < e₂) :
    ∃ e' : Occ t, e₁ ≤ e' ∧ Edge e' e₂ := by
  cases lt_iff_transGen.mp hlt with
  | single hedge => exact ⟨e₁, le_rfl, hedge⟩
  | tail htg hedge => exact ⟨_, htg.to_reflTransGen, hedge⟩

/-- Minimal elements of the dependence order `Occ t` are precisely the first (`index = 0`)
occurrences of letters that left-divide `t`. -/
theorem isMin_iff_index_zero_and_of_dvd [DecidableEq α] {t : Trace I} {e : Occ t} :
    IsMin e ↔ e.index = 0 ∧ Trace.of I e.letter ∣ t := by
  induction t using Trace.induction_on with | h w =>
  obtain ⟨i, hi⟩ := exists_pos e
  have hletter : w[i.val] = e.letter := congrArg Occurrence.letter hi
  have hmin : IsMin e ↔ ∀ b ∈ w.take i.val, I.Adj b e.letter :=
    ⟨fun hmin b hb => by_contra fun hdep => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      have hki : k < i.val := (Nat.lt_min.mp (List.length_take ▸ hk)).1
      let j : Fin w.length := ⟨k, hki.trans i.isLt⟩
      have hlt : (⟨w[j.val], (wordOcc w j).index,
          by simpa only [count_ofList, wordOcc] using wordOcc_index_lt w j⟩ :
            Occ (Trace.ofList I w)) < e :=
        lt_of_edge ((depEdge_ofList w _ _).mpr
          ⟨by simpa only [List.getElem_take, toOccurrence, j] using hdep, j, i, hki, rfl, hi⟩)
      exact not_lt_of_ge (hmin hlt.le) hlt,
    fun hind e' hle => hle.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt => by
      obtain ⟨_, _, hedge⟩ := exists_edge_of_lt hlt
      rcases (depEdge_ofList w _ _).mp hedge with ⟨hdep, j₁, j₂, hjlt, hj₁, hj₂⟩
      have hj' : j₁.val < (w.take i.val).length :=
        List.length_take ▸ Nat.lt_min.mpr ⟨wordOcc_injective w (hj₂.trans hi.symm) ▸ hjlt, j₁.isLt⟩
      exact (hdep ((congrArg Occurrence.letter hj₁).symm ▸
        hind w[j₁.val] (List.getElem_take (h := hj') ▸ List.getElem_mem hj'))).elim⟩
  rw [hmin]
  refine ⟨fun hind => ⟨by
      simpa [wordOcc, toOccurrence, hletter,
        List.count_eq_zero.mpr fun hm => I.loopless.irrefl _ (hind _ hm)] using
        (congrArg Occurrence.index hi).symm,
      of_dvd_ofList_iff.mpr ⟨w.take i.val, w.drop (i.val + 1),
        by rw [← hletter, ← List.drop_eq_getElem_cons i.isLt, List.take_append_drop], hind⟩⟩,
    fun ⟨hzero, hdvd⟩ => by
      obtain ⟨w₁, w₂, hw, hind⟩ := of_dvd_ofList_iff.mp hdvd
      have hocc : wordOcc w ⟨w₁.length, by simp [hw]⟩ = e.toOccurrence := by
        ext <;> simp [wordOcc, toOccurrence, hw, hzero,
          List.count_eq_zero.mpr fun hm => I.loopless.irrefl _ (hind _ hm)]
      simpa [congrArg Fin.val (wordOcc_injective w (hi.trans hocc.symm)), hw] using hind⟩

end Occ

/-! ### Chains and dependence height -/

/-- `HasDepChain n e` holds when there is a strictly increasing chain of `n` steps
`e₀ < e₁ < ⋯ < eₙ = e` in the dependence order `Occ t`. -/
inductive HasDepChain [DecidableEq α] {t : Trace I} : ℕ → Occ t → Prop
  /-- A trivial chain of `0` steps ending at `e`. -/
  | zero (e : Occ t) : HasDepChain 0 e
  /-- Extending a chain of `n` steps ending at `e₁` by one strict order step `e₁ < e₂`. -/
  | succ {n : ℕ} {e₁ e₂ : Occ t} : HasDepChain n e₁ → e₁ < e₂ → HasDepChain (n + 1) e₂

theorem HasDepChain.lt_length [DecidableEq α] {t : Trace I} {n : ℕ} {e : Occ t}
    (hc : HasDepChain n e) : n < t.length := by
  induction t using Trace.induction_on with | h w =>
  suffices ∀ {m} {x : Occ (Trace.ofList I w)}, HasDepChain m x →
      ∀ i : Fin w.length, wordOcc w i = x.toOccurrence → m ≤ i.val by
    obtain ⟨i, hi⟩ := Occ.exists_pos e
    exact length_ofList w ▸ (this hc i hi).trans_lt i.isLt
  intro m x hm
  induction hm with
  | zero _ => exact fun _ _ => Nat.zero_le _
  | @succ _ e₁ _ _ hlt ih =>
    intro i₂ hi₂
    obtain ⟨i₁, hi₁⟩ := Occ.exists_pos e₁
    exact Nat.succ_le_of_lt ((ih i₁ hi₁).trans_lt (Occ.pos_lt_of_lt hlt hi₁ hi₂))

open Classical in
/-- The zero-based height of an occurrence `e : Occ t` in the dependence order: the maximum `n`
for which a strictly increasing chain of `n` steps ends at `e`. -/
noncomputable def depHeight [DecidableEq α] {t : Trace I} (e : Occ t) : ℕ :=
  Nat.findGreatest (fun n => HasDepChain n e) t.length

theorem hasDepChain_depHeight [DecidableEq α] {t : Trace I} (e : Occ t) :
    HasDepChain (depHeight e) e := by
  classical
  exact Nat.findGreatest_spec (P := fun n => HasDepChain n e) (Nat.zero_le _) (.zero e)

theorem le_depHeight_of_hasDepChain [DecidableEq α] {t : Trace I} {n : ℕ} {e : Occ t}
    (h : HasDepChain n e) : n ≤ depHeight e := by
  classical
  exact Nat.le_findGreatest (P := fun n => HasDepChain n e) h.lt_length.le h

theorem depHeight_eq_iff [DecidableEq α] {t : Trace I} {e : Occ t} {k : ℕ} :
    depHeight e = k ↔ HasDepChain k e ∧ ∀ n, HasDepChain n e → n ≤ k :=
  ⟨fun h => h ▸ ⟨hasDepChain_depHeight e, fun _ => le_depHeight_of_hasDepChain⟩,
    fun ⟨hk, hm⟩ => le_antisymm (hm _ (hasDepChain_depHeight e)) (le_depHeight_of_hasDepChain hk)⟩

/-- Strict inequality in the dependence order strictly increases `depHeight`. -/
theorem depHeight_lt_of_lt [DecidableEq α] {t : Trace I} {e₁ e₂ : Occ t} (h : e₁ < e₂) :
    depHeight e₁ < depHeight e₂ :=
  Nat.lt_of_succ_le (le_depHeight_of_hasDepChain ((hasDepChain_depHeight e₁).succ h))

/-- An occurrence has dependence height `0` if and only if it is minimal in the dependence order. -/
theorem depHeight_eq_zero_iff_isMin [DecidableEq α] {t : Trace I} {e : Occ t} :
    depHeight e = 0 ↔ IsMin e := by
  refine ⟨fun h0 e' hle => hle.eq_or_lt.elim (fun h => h ▸ le_rfl)
    fun hlt => absurd (depHeight_lt_of_lt hlt) (by omega), fun hmin => ?_⟩
  refine depHeight_eq_iff.mpr ⟨.zero e, fun n hn => ?_⟩
  cases hn with
  | zero => exact Nat.le_refl 0
  | succ _ hlt => exact (not_lt_of_ge (hmin hlt.le) hlt).elim

/-- Every occurrence of dependence height `k + 1` has a direct dependence predecessor of height
`k`. -/
theorem exists_depEdge_depHeight_eq [DecidableEq α] {t : Trace I} {e : Occ t} {k : ℕ}
    (h : depHeight e = k + 1) : ∃ e' : Occ t, Occ.Edge e' e ∧ depHeight e' = k := by
  rcases h ▸ hasDepChain_depHeight e with _ | ⟨hc₁, hlt⟩
  obtain ⟨e', hle, hedge⟩ := Occ.exists_edge_of_lt hlt
  have hge : k ≤ depHeight e' :=
    (le_depHeight_of_hasDepChain hc₁).trans (hle.eq_or_lt.elim (fun h => h ▸ le_rfl)
      fun hlt' => (depHeight_lt_of_lt hlt').le)
  have hlt'' : depHeight e' < k + 1 := h ▸ depHeight_lt_of_lt (Occ.lt_of_edge hedge)
  exact ⟨e', hedge, by omega⟩

end Cslib.Language.Trace
