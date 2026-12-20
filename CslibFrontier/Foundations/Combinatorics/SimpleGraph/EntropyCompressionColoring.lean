/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.SquareFree
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Entropy-Compression Thue Choice (`≤ 4`) and Rosenfeld Graph List Coloring (`2 Δ² + 2`)

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization in `Foundations` of:

1. **Grytczuk–Kozik–Micek Entropy-Compression Thue Choice Theorem** ([Thue1906];
   [GrytczukKozikMicek2013], Theorem 1): explicit retraction loop `gkmRun`, Catalan Dyck-word
   failure bound `card_gkmRun_fail_le` (reusing Mathlib's `DyckWord` and `catalan`), Thue choice
   upper bound `π_ℓ(P_n) ≤ 4` for all paths (`exists_nonrepetitive_path_listColoring`, reusing
   `Cslib.Word.IsSquareFree`), and `P_4` `2`-color impossibility
   (`not_exists_nonrepetitive_bool_fin_four`).
2. **Non-Repetitive Graph List Coloring via Rosenfeld's Counting Method**
   ([AlonGrytczukHaluszczakRiordan2002]; [DujmovicJoretKozikWood2016]; [Rosenfeld2020]):
   `exists_nonrepetitive_graph_listColoring` proves `π_ℓ(G) ≤ 2 Δ² + 2` for every finite simple
   graph of maximum degree `≤ Δ`. Choosing the rational growth factor `β = 2 (Δ - 1)²` in
   Rosenfeld's inductive counting recurrence collapses the path-counting series to
   `∑ (r + 1) (1 / 2) ^ r ≤ 4` over `ℚ`, keeping the entire development zero-`Real` (whereas the
   asymptotically tighter `(1 + o(1)) Δ²` leading constant of [DujmovicJoretKozikWood2016] and
   [Rosenfeld2020] optimizes `β` using real cube roots).

## Main definitions

* `Cslib.Combinatorics.SimpleGraph.shortestSquareSuffix`: half-length of the shortest nonempty
  square suffix of a list (`0` if none exists).
* `Cslib.Combinatorics.SimpleGraph.gkmRun`: Grytczuk–Kozik–Micek entropy-compression loop
  returning the partial coloring and retraction-length log.
* `Cslib.Combinatorics.SimpleGraph.IsNonrepetitiveGraphColoring`: predicate asserting that no
  simple path on `2 * k` (`k ≥ 1`) vertices forms a color square.

## Main results

* `Cslib.Combinatorics.SimpleGraph.card_gkmRun_fail_le`: Catalan Dyck-word upper bound on the
  number of failing length-`M` input sequences for `gkmRun` ([GrytczukKozikMicek2013], Theorem 1).
* `Cslib.Combinatorics.SimpleGraph.exists_nonrepetitive_path_listColoring`: Grytczuk–Kozik–Micek
  Thue choice theorem (`π_ℓ(P_n) ≤ 4` for all `n`; [GrytczukKozikMicek2013], Theorem 1).
* `Cslib.Combinatorics.SimpleGraph.not_exists_nonrepetitive_bool_fin_four`: `P_4` `2`-color
  impossibility showing no `Bool` coloring of `Fin 4` is square-free ([Thue1906]).
* `Cslib.Combinatorics.SimpleGraph.exists_nonrepetitive_graph_listColoring`: `O(Δ²)`
  non-repetitive graph list coloring (`π_ℓ(G) ≤ 2 * Δ ^ 2 + 2`) on every finite simple graph of
  maximum degree `≤ Δ`, proved via Rosenfeld's counting method ([Rosenfeld2020]; cf.
  [AlonGrytczukHaluszczakRiordan2002], [DujmovicJoretKozikWood2016]).

## References

* [A. Thue, *Über unendliche Zeichenreihen*, 1906][Thue1906].
* [N. Alon, J. Grytczuk, M. Hałuszczak, and O. Riordan, *Non-repetitive colorings of graphs*,
  *Random Structures & Algorithms* 21(3–4):336–346, 2002][AlonGrytczukHaluszczakRiordan2002].
* [J. Grytczuk, J. Kozik, and P. Micek, *New approach to nonrepetitive sequences*,
  *Random Structures & Algorithms* 42(2):214–225, 2013][GrytczukKozikMicek2013].
* [V. Dujmović, G. Joret, J. Kozik, and D. R. Wood, *Nonrepetitive colouring via entropy
  compression*, *Combinatorica* 36(6):661–686, 2016][DujmovicJoretKozikWood2016].
* [M. Rosenfeld, *Another approach to non-repetitive colorings of graphs of bounded degree*,
  *Electron. J. Combin.* 27(3):P3.43, 2020][Rosenfeld2020].
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph

open Cslib.Word

public section

/-- Shortest nonempty square-suffix half-length of `s` (`0` if `s` has no nonempty square
suffix). -/
@[expose] def shortestSquareSuffix {α : Type*} [DecidableEq α] (s : List α) : ℕ :=
  match (List.range (s.length / 2)).find? fun idx =>
    let k := idx + 1
    decide ((s.drop (s.length - 2 * k)).take k = s.drop (s.length - k)) with
  | some idx => idx + 1
  | none => 0

/-- Grytczuk–Kozik–Micek entropy-compression loop on `Fin n` with `4`-element color lists,
returning `(partialColoring, retractionHistory)`. -/
@[expose] def gkmRun {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) : List α × List ℕ :=
  inputs.foldl (fun st u =>
    if h : st.1.length < n then
      let s' := st.1 ++ [L ⟨st.1.length, h⟩ u]
      let k := shortestSquareSuffix s'
      (s'.take (s'.length - k), st.2 ++ [k])
    else st) ([], [])

/-- Non-repetitive graph coloring: no simple path on `2 * k` (`k ≥ 1`) vertices forms a square. -/
@[expose] def IsNonrepetitiveGraphColoring {V α : Type*} (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ p : Fin (2 * k) → V, Function.Injective p →
    (∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) →
    ∃ j : Fin k, c (p ⟨j.val, by omega⟩) ≠ c (p ⟨k + j.val, by omega⟩)

end

/-! ### Part 1: GKM Entropy-Compression Thue Choice (`π_ℓ(P_n) ≤ 4`) -/

private theorem shortestSquareSuffix_spec {α : Type*} [DecidableEq α] (s : List α)
    (hpos : 0 < shortestSquareSuffix s) :
    2 * shortestSquareSuffix s ≤ s.length ∧
      (s.drop (s.length - 2 * shortestSquareSuffix s)).take (shortestSquareSuffix s) =
        s.drop (s.length - shortestSquareSuffix s) := by
  unfold shortestSquareSuffix at hpos ⊢
  cases hfind : (List.range (s.length / 2)).find? (fun idx =>
      let k := idx + 1
      decide ((s.drop (s.length - 2 * k)).take k = s.drop (s.length - k))) with
  | none => simp [hfind] at hpos
  | some idx =>
    dsimp only
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    exact ⟨by omega, by simpa only [decide_eq_true_eq] using List.find?_some hfind⟩

private theorem shortestSquareSuffix_le_half {α : Type*} [DecidableEq α] (s : List α) :
    2 * shortestSquareSuffix s ≤ s.length := by
  by_cases h0 : shortestSquareSuffix s = 0
  · simp [h0]
  · exact (shortestSquareSuffix_spec s (Nat.pos_of_ne_zero h0)).1

private theorem shortestSquareSuffix_eq_zero_imp {α : Type*} [DecidableEq α] {s : List α}
    (h0 : shortestSquareSuffix s = 0) {k : ℕ} (hk : 0 < k) (hlen : 2 * k ≤ s.length) :
    (s.drop (s.length - 2 * k)).take k ≠ s.drop (s.length - k) := by
  unfold shortestSquareSuffix at h0
  cases hfind : (List.range (s.length / 2)).find? (fun idx =>
      let m := idx + 1
      decide ((s.drop (s.length - 2 * m)).take m = s.drop (s.length - m))) with
  | some idx => simp [hfind] at h0
  | none =>
    have hnone := List.find?_eq_none.mp hfind (k - 1) (List.mem_range.mpr (by omega))
    simpa only [show k - 1 + 1 = k by omega, decide_eq_true_eq] using hnone

private theorem shortestSquareSuffix_recover {α : Type*} [DecidableEq α] (s : List α) :
    let k := shortestSquareSuffix s
    let t := s.take (s.length - k)
    s = if k = 0 then t else t ++ t.drop (t.length - k) := by
  intro k t
  by_cases hk : k = 0
  · simp [hk, t]
  · simp only [hk, ↓reduceIte]
    have ⟨hlen, hsq⟩ := shortestSquareSuffix_spec s (Nat.pos_of_ne_zero hk)
    have htlen : t.length = s.length - k := by
      simp only [t, List.length_take]
      omega
    have hdrop : t.drop (t.length - k) = s.drop (s.length - k) := by
      rw [htlen, show t = s.take (s.length - k) from rfl, List.drop_take,
        show s.length - k - k = s.length - 2 * k by omega,
        show s.length - k - (s.length - 2 * k) = k by omega]
      exact hsq
    rw [hdrop]
    exact (List.take_append_drop (s.length - k) s).symm

private theorem isSquareFree_append_singleton_of_zero {α : Type*} [DecidableEq α]
    {s : List α} (hs : IsSquareFree s) (x : α)
    (h0 : shortestSquareSuffix (s ++ [x]) = 0) : IsSquareFree (s ++ [x]) := by
  rw [isSquareFree_iff_forall_slice] at hs ⊢
  intro i k hk hlen
  have hlen' : i + 2 * k ≤ s.length + 1 := by simpa using hlen
  by_cases hlt : i + 2 * k ≤ s.length
  · obtain ⟨j, hj, hne⟩ := hs i k hk hlt
    exact ⟨j, hj, by simpa [List.getElem_append_left (by omega : i + j < s.length),
      List.getElem_append_left (by omega : i + k + j < s.length)] using hne⟩
  · by_contra! hall
    have hlen_eq : (s ++ [x]).length = i + 2 * k := by
      simp only [List.length_append, List.length_singleton]
      omega
    refine shortestSquareSuffix_eq_zero_imp h0 hk (by omega)
      (List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega) ?_)
    intro j hj1 _
    simp only [List.length_take, List.length_drop] at hj1
    simp only [List.getElem_take, List.getElem_drop]
    simpa only [show (s ++ [x]).length - 2 * k + j = i + j by omega,
      show (s ++ [x]).length - k + j = i + k + j by omega] using hall j (by omega)

private def gkmStep {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (st : List α × List ℕ) (u : Fin 4) : List α × List ℕ :=
  if h : st.1.length < n then
    let s' := st.1 ++ [L ⟨st.1.length, h⟩ u]
    let k := shortestSquareSuffix s'
    (s'.take (s'.length - k), st.2 ++ [k])
  else st

private theorem gkmRun_eq_foldl {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) :
    gkmRun L inputs = inputs.foldl (gkmStep L) ([], []) := rfl

private theorem gkmRun_nil {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α) :
    gkmRun L [] = ([], []) := rfl

private theorem gkmRun_append_singleton {n : ℕ} {α : Type*} [DecidableEq α]
    (L : Fin n → Fin 4 → α) (xs : List (Fin 4)) (u : Fin 4) :
    gkmRun L (xs ++ [u]) = gkmStep L (gkmRun L xs) u := by
  simp only [gkmRun_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]

private abbrev HasNonnegBalance (w : List DyckStep) : Prop :=
  ∀ i : ℕ, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U

private def dyckRaw (ks : List ℕ) : List DyckStep :=
  ks.flatMap fun k => DyckStep.U :: List.replicate k DyckStep.D

private def dyckList (ks : List ℕ) (r : ℕ) : List DyckStep :=
  dyckRaw ks ++ List.replicate r DyckStep.D

private theorem dyckRaw_nil : dyckRaw [] = [] := rfl

private theorem dyckRaw_cons (k : ℕ) (ks : List ℕ) :
    dyckRaw (k :: ks) = DyckStep.U :: (List.replicate k DyckStep.D ++ dyckRaw ks) := by
  simp only [dyckRaw, List.flatMap_cons, List.cons_append]

private theorem dyckRaw_append_singleton (ks : List ℕ) (k : ℕ) :
    dyckRaw (ks ++ [k]) = dyckRaw ks ++ (DyckStep.U :: List.replicate k DyckStep.D) := by
  simp only [dyckRaw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem dyckRaw_count_U (ks : List ℕ) :
    (dyckRaw ks).count DyckStep.U = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [dyckRaw_cons, List.count_replicate, ih]

private theorem dyckRaw_count_D (ks : List ℕ) :
    (dyckRaw ks).count DyckStep.D = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [dyckRaw_cons, ih]

private theorem hasNonnegBalance_append_replicate_D {w : List DyckStep} (hw : HasNonnegBalance w)
    {r : ℕ} (hbal : w.count DyckStep.D + r ≤ w.count DyckStep.U) :
    HasNonnegBalance (w ++ List.replicate r DyckStep.D) := fun i => by
  by_cases hi : i ≤ w.length
  · rw [List.take_append_of_le_length hi]
    exact hw i
  · simp only [List.take_append, List.take_of_length_le (show w.length ≤ i by omega),
      List.take_replicate, List.count_append, List.count_replicate, beq_self_eq_true, beq_iff_eq,
      reduceCtorEq, ↓reduceIte, add_zero]
    omega

private theorem hasNonnegBalance_append_step {w : List DyckStep} (hw : HasNonnegBalance w) {k : ℕ}
    (hk : w.count DyckStep.D + k ≤ w.count DyckStep.U + 1) :
    HasNonnegBalance (w ++ (DyckStep.U :: List.replicate k DyckStep.D)) := fun i => by
  by_cases hi : i ≤ w.length
  · rw [List.take_append_of_le_length hi]
    exact hw i
  · obtain ⟨r, hr⟩ : ∃ r, i - w.length = r + 1 := ⟨i - w.length - 1, by omega⟩
    simp only [List.take_append, List.take_of_length_le (show w.length ≤ i by omega), hr,
      List.take_succ_cons, List.take_replicate, List.count_append, List.count_cons,
      List.count_replicate, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero]
    omega

private theorem dyckRaw_inj : Function.Injective dyckRaw := by
  intro ks₁ ks₂ h
  induction ks₁ generalizing ks₂ with
  | nil => cases ks₂ <;> simp_all [dyckRaw_nil, dyckRaw_cons]
  | cons k₁ ks₁ ih =>
    cases ks₂ with
    | nil => simp [dyckRaw_nil, dyckRaw_cons] at h
    | cons k₂ ks₂ =>
      simp only [dyckRaw_cons, List.cons.injEq, true_and] at h
      have hle {a b as bs} (heq : List.replicate a DyckStep.D ++ dyckRaw as =
          List.replicate b DyckStep.D ++ dyckRaw bs) : b ≤ a := by_contra fun hlt => by
        have hget := congrArg (·[a]?) heq
        rw [List.getElem?_append_right List.length_replicate.le,
          List.getElem?_append_left (List.length_replicate.symm ▸ Nat.lt_of_not_ge hlt)] at hget
        cases as <;> simp [dyckRaw_nil, dyckRaw_cons, Nat.lt_of_not_ge hlt] at hget
      obtain rfl : k₁ = k₂ := le_antisymm (hle h.symm) (hle h)
      rw [ih (List.append_cancel_left h)]

private theorem dyckList_inj_left {r : ℕ} {ks₁ ks₂ : List ℕ}
    (h : dyckList ks₁ r = dyckList ks₂ r) : ks₁ = ks₂ :=
  dyckRaw_inj (List.append_cancel_right h)

private theorem gkmStep_invariants {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    {st : List α × List ℕ} {m : ℕ} (u : Fin 4) (hlt : st.1.length < n)
    (hnr : IsSquareFree st.1)
    (hmem : ∀ (i : ℕ) (hi : i < st.1.length) (hn : i < n), ∃ c : Fin 4, st.1[i] = L ⟨i, hn⟩ c)
    (hks_len : st.2.length = m) (hks_sum : st.1.length + st.2.sum = m)
    (hpref : HasNonnegBalance (dyckRaw st.2)) :
    let st' := gkmStep L st u
    st'.1.length ≤ n ∧
    IsSquareFree st'.1 ∧
    (∀ (i : ℕ) (hi : i < st'.1.length) (hn : i < n), ∃ c : Fin 4, st'.1[i] = L ⟨i, hn⟩ c) ∧
    (st'.2.length = m + 1 ∧ st'.1.length + st'.2.sum = m + 1 ∧
      HasNonnegBalance (dyckRaw st'.2)) := by
  intro st'
  dsimp only [st', gkmStep]
  rw [dite_eq_left hlt]
  dsimp only
  set s' := st.1 ++ [L ⟨st.1.length, hlt⟩ u]
  set k := shortestSquareSuffix s'
  have hs'len : s'.length = st.1.length + 1 := by simp [s']
  have hk_half : 2 * k ≤ s'.length := shortestSquareSuffix_le_half s'
  have hnewlen : (s'.take (s'.length - k)).length = st.1.length + 1 - k := by
    simp only [List.length_take, hs'len]
    omega
  refine ⟨by omega, ?_, ?_, by simp [hks_len],
    by simp only [List.sum_append, List.sum_singleton, hnewlen]; omega, ?_⟩
  · by_cases hk0 : k = 0
    · simpa [hk0] using isSquareFree_append_singleton_of_zero hnr _ hk0
    · rw [List.take_append_of_le_length (by omega)]
      exact hnr.take _
  · intro i hi hn
    rw [List.getElem_take]
    by_cases hix : i < st.1.length
    · simpa only [s', List.getElem_append_left hix] using hmem i hix hn
    · refine ⟨u, ?_⟩
      have hieq : i = st.1.length := by omega
      simp [s', hieq]
  · rw [dyckRaw_append_singleton]
    exact hasNonnegBalance_append_step hpref (by rw [dyckRaw_count_D, dyckRaw_count_U]; omega)

private theorem gkmRun_invariants {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (inputs : List (Fin 4)) :
    let st := gkmRun L inputs
    st.1.length ≤ n ∧
    IsSquareFree st.1 ∧
    (∀ (i : ℕ) (hi : i < st.1.length) (hn : i < n), ∃ c : Fin 4, st.1[i] = L ⟨i, hn⟩ c) ∧
    (st.1.length < n →
      st.2.length = inputs.length ∧
      st.1.length + st.2.sum = inputs.length ∧
      HasNonnegBalance (dyckRaw st.2)) := by
  induction inputs using List.reverseRecOn with
  | nil =>
    exact ⟨Nat.zero_le n, isSquareFree_nil, fun _ hi _ => by simp [gkmRun_nil] at hi,
      fun _ => ⟨rfl, rfl, fun _ => by simp [gkmRun_nil, dyckRaw_nil]⟩⟩
  | append_singleton xs u ih =>
    obtain ⟨hlen, hnr, hmem, hfail⟩ := ih
    rw [gkmRun_append_singleton]
    by_cases hlt : (gkmRun L xs).1.length < n
    · obtain ⟨hks_len, hks_sum, hpref⟩ := hfail hlt
      obtain ⟨h1, h2, h3, h4a, h4b, h4c⟩ :=
        gkmStep_invariants L u hlt hnr hmem hks_len hks_sum hpref
      exact ⟨h1, h2, h3, fun _ => ⟨by simpa using h4a, by simpa using h4b, h4c⟩⟩
    · simp only [gkmStep, hlt, ↓reduceDIte]
      exact ⟨hlen, hnr, hmem, fun hlt' => False.elim hlt'⟩

private theorem gkmStep_inj_of_lt {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) {st₁ st₂ : List α × List ℕ} {u v : Fin 4}
    (h1lt : st₁.1.length < n) (h2lt : st₂.1.length < n)
    (heq : gkmStep L st₁ u = gkmStep L st₂ v) : st₁ = st₂ ∧ u = v := by
  simp only [gkmStep, h1lt, h2lt, ↓reduceDIte, Prod.mk.injEq] at heq
  set s₁' := st₁.1 ++ [L ⟨st₁.1.length, h1lt⟩ u]
  set s₂' := st₂.1 ++ [L ⟨st₂.1.length, h2lt⟩ v]
  obtain ⟨h2_eq, hk_eq⟩ := List.append_inj' heq.2 rfl
  simp only [List.cons.injEq, and_true] at hk_eq
  have hs'_eq : s₁' = s₂' := by
    have hr1 := shortestSquareSuffix_recover s₁'
    have hr2 := shortestSquareSuffix_recover s₂'
    dsimp only at hr1 hr2
    rw [hr1, hr2, heq.1, hk_eq]
  obtain ⟨hs_eq, huv_eq⟩ := List.append_inj' hs'_eq rfl
  simp only [List.cons.injEq, and_true] at huv_eq
  exact ⟨Prod.ext hs_eq h2_eq, hinj _ (by simpa [hs_eq] using huv_eq)⟩

private theorem gkmRun_inj_of_lt {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) {xs ys : List (Fin 4)}
    (hx : (gkmRun L xs).1.length < n) (heq : gkmRun L xs = gkmRun L ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    have hylen := ((gkmRun_invariants L ys).2.2.2 (heq ▸ hx)).1
    rw [← heq, gkmRun_nil] at hylen
    exact (List.eq_nil_of_length_eq_zero hylen.symm).symm
  | append_singleton p u ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      have hxlen := ((gkmRun_invariants L (p ++ [u])).2.2.2 hx).1
      simp [heq, gkmRun_nil] at hxlen
    | append_singleton q v =>
      rw [gkmRun_append_singleton] at heq hx
      rw [gkmRun_append_singleton] at heq
      have hprev {r w} (h : (gkmStep L (gkmRun L r) w).1.length < n) : (gkmRun L r).1.length < n :=
        by_contra fun hge => by simp [gkmStep, hge] at h
      obtain ⟨hst_eq, huv⟩ := gkmStep_inj_of_lt L hinj (hprev hx) (hprev (heq ▸ hx)) heq
      rw [ih (hprev hx) hst_eq, huv]

private def findColor {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (i : Fin n) (a : α) : Fin 4 :=
  ((List.finRange 4).find? fun c => decide (L i c = a)).getD 0

private theorem findColor_apply {n : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) (i : Fin n) (c : Fin 4) :
    findColor L i (L i c) = c := by
  unfold findColor
  cases hfind : (List.finRange 4).find? (fun d => decide (L i d = L i c)) with
  | none => simpa using List.find?_eq_none.mp hfind c (List.mem_finRange c)
  | some d => exact hinj i (by simpa using List.find?_some hfind)

private abbrev Fin4Seq (n : ℕ) := Σ r : Fin n, (Fin r.val → Fin 4)

private theorem card_fin4Seq_le (n : ℕ) : Fintype.card (Fin4Seq n) ≤ 4 ^ n - 1 := by
  refine Nat.le_sub_of_add_le ?_
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private def gkmFailDyckWord {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (u : Fin M → Fin 4) (hu : (gkmRun L (List.ofFn u)).1.length < n) :
    { p : DyckWord // p.semilength = M } :=
  let st := gkmRun L (List.ofFn u)
  have hinv := (gkmRun_invariants L (List.ofFn u)).2.2.2 hu
  have hks_len : st.2.length = M := by simpa only [List.length_ofFn] using hinv.1
  have hks_sum : st.1.length + st.2.sum = M := by simpa only [List.length_ofFn] using hinv.2.1
  have hcntU : (dyckList st.2 st.1.length).count DyckStep.U = M := by
    simp only [dyckList, List.count_append, dyckRaw_count_U, List.count_replicate,
      beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero, hks_len]
  have hcntD : (dyckList st.2 st.1.length).count DyckStep.D = M := by
    simp only [dyckList, List.count_append, dyckRaw_count_D, List.count_replicate,
      beq_self_eq_true, ↓reduceIte]
    omega
  ⟨⟨dyckList st.2 st.1.length, hcntU.trans hcntD.symm,
    hasNonnegBalance_append_replicate_D hinv.2.2 (by
      rw [dyckRaw_count_D, dyckRaw_count_U]
      dsimp only [st] at hks_len hks_sum ⊢
      omega)⟩, hcntU⟩

private theorem gkmFail_enc_inj {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i))
    {u₁ u₂ : Fin M → Fin 4}
    (hu₁ : (gkmRun L (List.ofFn u₁)).1.length < n)
    (hu₂ : (gkmRun L (List.ofFn u₂)).1.length < n)
    (hd : gkmFailDyckWord L u₁ hu₁ = gkmFailDyckWord L u₂ hu₂)
    (hf : (⟨⟨(gkmRun L (List.ofFn u₁)).1.length, hu₁⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u₁)).1[i.val]'i.isLt)⟩ : Fin4Seq n) =
      ⟨⟨(gkmRun L (List.ofFn u₂)).1.length, hu₂⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u₂)).1[i.val]'i.isLt)⟩) :
    u₁ = u₂ := by
  have hlen_eq : (gkmRun L (List.ofFn u₁)).1.length = (gkmRun L (List.ofFn u₂)).1.length :=
    congrArg (fun z : Fin4Seq n => z.1.val) hf
  have hs_eq : (gkmRun L (List.ofFn u₁)).1 = (gkmRun L (List.ofFn u₂)).1 :=
    List.ext_getElem hlen_eq fun i hi₁ hi₂ => by
      obtain ⟨c₁, hc₁⟩ := (gkmRun_invariants L (List.ofFn u₁)).2.2.1 i hi₁ (by omega)
      obtain ⟨c₂, hc₂⟩ := (gkmRun_invariants L (List.ofFn u₂)).2.2.1 i hi₂ (by omega)
      have hdep := congrArg (fun (z : Fin4Seq n) => if h : i < z.1.val then z.2 ⟨i, h⟩ else 0) hf
      simp only [hi₁, hi₂, ↓reduceDIte, hc₁, hc₂, findColor_apply L hinj] at hdep
      rw [hc₁, hc₂, hdep]
  have hdl_eq := congrArg (fun z : { p : DyckWord // p.semilength = M } => z.val.toList) hd
  change dyckList _ _ = dyckList _ _ at hdl_eq
  rw [← hlen_eq] at hdl_eq
  exact List.ofFn_injective (gkmRun_inj_of_lt L hinj hu₁ (Prod.ext hs_eq
    (dyckList_inj_left hdl_eq)))

private theorem exists_injective_fin4_mem {α : Type*} {S : Finset α} (hS : 4 ≤ S.card) :
    ∃ f : Fin 4 → α, Function.Injective f ∧ ∀ j, f j ∈ S :=
  ⟨fun j => (S.equivFin.symm (Fin.castLE hS j)).val,
    fun _ _ h => Fin.castLE_injective hS (S.equivFin.symm.injective (Subtype.ext h)),
    fun _ => (S.equivFin.symm _).property⟩

private theorem choose_two_mul_le_four_pow (M : ℕ) : Nat.choose (2 * M) M ≤ 4 ^ M := by
  calc Nat.choose (2 * M) M
      ≤ ∑ k ∈ Finset.range (2 * M + 1), Nat.choose (2 * M) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * M) := Nat.sum_range_choose _
    _ = 4 ^ M := by rw [pow_mul]; norm_num

public section

/-- **GKM Entropy-Compression Catalan Tail Bound** ([GrytczukKozikMicek2013], Theorem 1): the
number of length-`M` input sequences on which `gkmRun L` fails to reach length `n` satisfies
`|fail| * (M + 1) ≤ Nat.choose (2 * M) M * (4 ^ n - 1)`. -/
theorem card_gkmRun_fail_le {n M : ℕ} {α : Type*} [DecidableEq α] (L : Fin n → Fin 4 → α)
    (hinj : ∀ i, Function.Injective (L i)) :
    ((Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
      (gkmRun L (List.ofFn u)).1.length < n).card * (M + 1) ≤
        Nat.choose (2 * M) M * (4 ^ n - 1) := by
  set fail := (Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
    (gkmRun L (List.ofFn u)).1.length < n
  let enc : { u : Fin M → Fin 4 // u ∈ fail } →
      { p : DyckWord // p.semilength = M } × Fin4Seq n := fun u =>
    have hu : (gkmRun L (List.ofFn u.val)).1.length < n := (Finset.mem_filter.mp u.property).2
    (gkmFailDyckWord L u.val hu,
      ⟨⟨(gkmRun L (List.ofFn u.val)).1.length, hu⟩, fun i =>
        findColor L ⟨i.val, by omega⟩ ((gkmRun L (List.ofFn u.val)).1[i.val]'i.isLt)⟩)
  have hfail_le : fail.card ≤ catalan M * Fintype.card (Fin4Seq n) := by
    have hcard := Fintype.card_le_of_injective enc fun u₁ u₂ heq =>
      Subtype.ext (gkmFail_enc_inj L hinj (Finset.mem_filter.mp u₁.property).2
        (Finset.mem_filter.mp u₂.property).2 (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    rwa [Fintype.card_coe, Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan] at hcard
  calc fail.card * (M + 1)
      ≤ ((M + 1) * catalan M) * Fintype.card (Fin4Seq n) := by
        nlinarith [Nat.mul_le_mul_right (M + 1) hfail_le]
    _ = Nat.choose (2 * M) M * Fintype.card (Fin4Seq n) := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    _ ≤ Nat.choose (2 * M) M * (4 ^ n - 1) := Nat.mul_le_mul_left _ (card_fin4Seq_le n)

/-- **Grytczuk–Kozik–Micek Thue Choice Theorem** ([GrytczukKozikMicek2013], Theorem 1):
every path `P_n` has Thue choice number `π_ℓ(P_n) ≤ 4`, i.e., for any assignment of color lists
`L : Fin n → Finset α` of size at least `4`, there exists a square-free list coloring. -/
theorem exists_nonrepetitive_path_listColoring {n : ℕ} {α : Type*}
    (L : Fin n → Finset α) (hL : ∀ i, 4 ≤ (L i).card) :
    ∃ c : Fin n → α, (∀ i, c i ∈ L i) ∧ IsSquareFree (List.ofFn c) := by
  classical
  choose f hfinj hfmem using fun i => exists_injective_fin4_mem (hL i)
  let M : ℕ := 4 ^ n
  set fail := (Finset.univ : Finset (Fin M → Fin 4)).filter fun u =>
    (gkmRun f (List.ofFn u)).1.length < n
  have hfail_lt : fail.card < (Finset.univ : Finset (Fin M → Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_right <| lt_of_le_of_lt
      ((card_gkmRun_fail_le (M := M) f hfinj).trans
        (Nat.mul_le_mul_right (4 ^ n - 1) (choose_two_mul_le_four_pow M)))
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt_succ (4 ^ n) 1) (pow_pos (by omega) M))
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hfail_lt
  have hinv := gkmRun_invariants f (List.ofFn u)
  have hlen : (gkmRun f (List.ofFn u)).1.length = n := le_antisymm hinv.1 <|
    not_lt.mp fun hlt => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
  refine ⟨fun i => (gkmRun f (List.ofFn u)).1[i.val]'(by omega), fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hinv.2.2.1 i.val (by omega) i.isLt
    dsimp only
    rw [hj]
    exact hfmem i j
  · convert hinv.2.1 using 1
    exact List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp

/-- Thue `P_4` lower bound ([Thue1906]): no `2`-coloring of `Fin 4` is square-free. -/
theorem not_exists_nonrepetitive_bool_fin_four :
    ¬ ∃ c : Fin 4 → Bool, IsSquareFree (List.ofFn c) := by
  rintro ⟨c, hc⟩
  have h1 (i : Fin 3) : c ⟨i.val, by omega⟩ ≠ c ⟨i.val + 1, by omega⟩ := by
    have h := hc.getElem_ne_succ (i := i.val) (by rw [List.length_ofFn]; omega)
    rwa [List.getElem_ofFn, List.getElem_ofFn] at h
  have hbool (a b d : Bool) (h1 : a ≠ b) (h2 : b ≠ d) : a = d := by
    cases a <;> cases b <;> cases d <;> first | rfl | exact (h1 rfl).elim | exact (h2 rfl).elim
  obtain ⟨j, hj, hne⟩ :=
    (isSquareFree_iff_forall_slice.mp hc) 0 2 (by decide) (by rw [List.length_ofFn])
  rw [List.getElem_ofFn, List.getElem_ofFn] at hne
  match j, hj with
  | 0, _ => exact hne (hbool _ _ _ (h1 0) (h1 1))
  | 1, _ => exact hne (hbool _ _ _ (h1 1) (h1 2))
  | j + 2, hj => omega

end

/-! ### Part 2: Non-Repetitive Graph List Coloring via Rosenfeld's Counting Method (`2 Δ² + 2`) -/

private def nbWalks {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → Option V → Finset (List V)
  | 0, v, _ => {[v]}
  | L + 1, v, forb =>
    ((G.neighborFinset v).filter fun u => some u ≠ forb).biUnion fun u =>
      (nbWalks G L u (some v)).image (v :: ·)

private theorem card_nbWalks_biUnion_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L Δ : ℕ} {v : V} {S : Finset V}
    (hS : S ⊆ G.neighborFinset v)
    (hih : ∀ u ∈ G.neighborFinset v, (nbWalks G L u (some v)).card ≤ (Δ - 1) ^ L) :
    (S.biUnion fun u => (nbWalks G L u (some v)).image (v :: ·)).card ≤ S.card * (Δ - 1) ^ L :=
  Finset.card_biUnion_le.trans <| by
    simpa [Finset.sum_const] using Finset.sum_le_sum fun u hu =>
      Finset.card_image_le.trans (hih u (hS hu))

private theorem nbWalks_card_some_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) :
    ∀ (L : ℕ) (v w : V), w ∈ G.neighborFinset v →
      (nbWalks G L v (some w)).card ≤ (Δ - 1) ^ L
  | 0, _, _, _ => by simp [nbWalks]
  | L + 1, v, w, hw => by
    have hfilt : ((G.neighborFinset v).filter fun u => some u ≠ some w) =
        (G.neighborFinset v).erase w := Finset.ext fun u => by simp [and_comm]
    rw [nbWalks, hfilt, pow_succ']
    exact (card_nbWalks_biUnion_le G (Finset.erase_subset w _) fun u hu =>
      nbWalks_card_some_le G hdeg L u v ((G.mem_neighborFinset ..).mpr
        ((G.mem_neighborFinset ..).mp hu).symm)).trans <| by
      rw [Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hdeg v) 1)

private theorem nbWalks_card_none_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : ℕ) (v : V) :
    (nbWalks G (L + 1) v none).card ≤ Δ * (Δ - 1) ^ L := by
  rw [nbWalks, show ((G.neighborFinset v).filter fun u => some u ≠ none) = G.neighborFinset v by
    simp]
  exact (card_nbWalks_biUnion_le G Finset.Subset.rfl fun u hu =>
    nbWalks_card_some_le G hdeg L u v ((G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp hu).symm)).trans <| by
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_right _ (hdeg v)

private theorem nbWalks_mem_snd_neighbor {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (v : V) (w : List V)
    (hw : w ∈ nbWalks G (L + 1) v none) :
    ∃ u ∈ G.neighborFinset v, w[1]? = some u := by
  simp only [nbWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hw
  obtain ⟨u, ⟨hu, _⟩, w', hw', rfl⟩ := hw
  refine ⟨u, hu, ?_⟩
  cases L <;> simp only [nbWalks, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image] at hw'
  · rw [hw']
    rfl
  · obtain ⟨_, _, _, _, rfl⟩ := hw'
    rfl

private theorem mem_nbWalks {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (L : ℕ) (v : V) (forb : Option V) (w : List V),
      w.length = L + 1 →
      w[0]? = some v →
      (∀ (i : ℕ) (hi : i + 1 < w.length), G.Adj (w[i]'(by omega)) (w[i + 1]'hi)) →
      (∀ (i : ℕ) (hi : i + 2 < w.length), w[i]'(by omega) ≠ w[i + 2]'hi) →
      (w[1]? ≠ forb) →
      w ∈ nbWalks G L v forb
  | 0, v, _, w, hlen, h0, _, _, _ => by
    rcases w with _ | ⟨x, _ | _⟩ <;> simp_all [nbWalks]
  | L + 1, v, forb, w, hlen, h0, hadj, hnb, hforb => by
    rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simp only [nbWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      refine ⟨y, ⟨(G.mem_neighborFinset ..).mpr (hadj 0 (by simp)), hforb⟩, y :: ys,
        mem_nbWalks G L y (some x) (y :: ys) (by simp_all) rfl
          (fun i hi => hadj (i + 1) (by simp_all)) (fun i hi => hnb (i + 1) (by simp_all)) ?_, rfl⟩
      cases ys with
      | nil => simp
      | cons z zs => simpa using (hnb 0 (by simp)).symm

private theorem mem_nbWalks_ofFn {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} {v : V} {forb : Option V}
    (f : Fin (L + 1) → V) (h0 : f ⟨0, Nat.succ_pos L⟩ = v)
    (hadj : ∀ i : Fin L, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hinj : Function.Injective f) (hforb : (List.ofFn f)[1]? ≠ forb) :
    List.ofFn f ∈ nbWalks G L v forb := by
  refine mem_nbWalks G L v forb (List.ofFn f) (List.length_ofFn)
    (by rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, h0])
    (fun i hi => ?_) (fun i hi heq => ?_) hforb
  · rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hadj ⟨i, by omega⟩
  · simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn] at heq
    have := congrArg Fin.val (hinj heq)
    dsimp only at this
    omega

private def pathAt {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (j₀ : Fin k) (v : V) :
    Finset (Fin (2 * k) → V) :=
  Finset.univ.filter fun p =>
    Function.Injective p ∧
    p ⟨j₀.val, by omega⟩ = v ∧
    ∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)

private theorem card_pathAt_zero_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    {k : ℕ} (hk : 0 < k) {j₀ : Fin k} (hj0 : j₀.val = 0) (v : V) :
    (pathAt G k hk j₀ v).card ≤ Δ * (Δ - 1) ^ (2 * k - 2) := by
  have hcard : (pathAt G k hk j₀ v).card ≤ (nbWalks G (2 * k - 1) v none).card := by
    refine Finset.card_le_card_of_injOn (fun p => List.ofFn fun i : Fin ((2 * k - 1) + 1) =>
        p ⟨i.val, by omega⟩) (fun p hp => ?_) (fun p₁ _ p₂ _ h => funext fun i => by
      simpa using congrFun (List.ofFn_injective h) ⟨i.val, by omega⟩)
    obtain ⟨hinj, hpv, hadj⟩ := (Finset.mem_filter.mp hp).2
    exact mem_nbWalks_ofFn G _
      (by rw [show (⟨0, by omega⟩ : Fin (2 * k)) = ⟨j₀.val, by omega⟩ from Fin.ext hj0.symm, hpv])
      (fun i => hadj i) (fun _ _ h => Fin.ext (congrArg (fun x : Fin (2 * k) => x.val) (hinj h)))
      (by simp only [ne_eq, List.getElem?_eq_none_iff, List.length_ofFn]; omega)
  rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega] at hcard
  exact hcard.trans (nbWalks_card_none_le G hdeg (2 * k - 2) v)

private theorem pathAt_split_mem_pairs {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) {j₀ : Fin k}
    (hj0 : j₀.val ≠ 0) (v : V) {p : Fin (2 * k) → V} (hp : p ∈ pathAt G k hk j₀ v) :
    (⟨List.ofFn (fun i : Fin (j₀.val + 1) => p ⟨j₀.val - i.val, by omega⟩),
      List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p ⟨j₀.val + i.val, by omega⟩)⟩ :
      Σ _ : List V, List V) ∈
      (nbWalks G j₀.val v none).sigma fun wL => nbWalks G (2 * k - 1 - j₀.val) v (wL[1]?) := by
  obtain ⟨hinj, hpv, hadj⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_sigma.mpr ⟨mem_nbWalks_ofFn G _ hpv (fun i => ?_) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      omega)) (by simp only [ne_eq, List.getElem?_eq_none_iff, List.length_ofFn]; omega),
    mem_nbWalks_ofFn G _ hpv (fun i => hadj ⟨j₀.val + i.val, by omega⟩) (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      omega)) ?_⟩
  · convert (hadj ⟨j₀.val - (i.val + 1), by omega⟩).symm using 2
    exact Fin.ext (by dsimp only; omega)
  · simp only [List.getElem?_ofFn, show 1 < 2 * k - 1 - j₀.val + 1 by omega,
      show 1 < j₀.val + 1 by omega, ↓reduceDIte, ne_eq, Option.some.injEq]
    intro h
    have := congrArg Fin.val (hinj h)
    dsimp only at this
    omega

private theorem pathAt_split_inj {V : Type*} {k : ℕ} {j₀ : Fin k}
    {p₁ p₂ : Fin (2 * k) → V}
    (hL : List.ofFn (fun i : Fin (j₀.val + 1) => p₁ ⟨j₀.val - i.val, by omega⟩) =
      List.ofFn (fun i : Fin (j₀.val + 1) => p₂ ⟨j₀.val - i.val, by omega⟩))
    (hR : List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p₁ ⟨j₀.val + i.val, by omega⟩) =
      List.ofFn (fun i : Fin (2 * k - 1 - j₀.val + 1) => p₂ ⟨j₀.val + i.val, by omega⟩)) :
    p₁ = p₂ := by
  funext i
  by_cases hi : i.val ≤ j₀.val
  · simpa [show (⟨j₀.val - (j₀.val - i.val), by omega⟩ : Fin (2 * k)) = i from
      Fin.ext (by dsimp only; omega)] using
        congrFun (List.ofFn_injective hL) ⟨j₀.val - i.val, by omega⟩
  · simpa [show (⟨j₀.val + (i.val - j₀.val), by omega⟩ : Fin (2 * k)) = i from
      Fin.ext (by dsimp only; omega)] using
        congrFun (List.ofFn_injective hR) ⟨i.val - j₀.val, by omega⟩

private theorem card_pathAt_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    {k : ℕ} (hk : 0 < k) (j₀ : Fin k) (v : V) :
    (pathAt G k hk j₀ v).card ≤ Δ * (Δ - 1) ^ (2 * k - 2) := by
  by_cases hj0 : j₀.val = 0
  · exact card_pathAt_zero_le G hdeg hk hj0 v
  · set a := j₀.val
    set b := 2 * k - 1 - j₀.val
    have hle_pairs : (pathAt G k hk j₀ v).card ≤
        ((nbWalks G a v none).sigma fun wL => nbWalks G b v (wL[1]?)).card :=
      Finset.card_le_card_of_injOn
        (fun p => ⟨List.ofFn (fun i : Fin (a + 1) => p ⟨a - i.val, by omega⟩),
          List.ofFn (fun i : Fin (b + 1) => p ⟨a + i.val, by omega⟩)⟩)
        (fun _ hp => pathAt_split_mem_pairs G hk hj0 v hp)
        (fun _ _ _ _ henc => pathAt_split_inj (congrArg Sigma.fst henc)
          (by simpa only [eq_rec_constant] using congrArg Sigma.snd henc))
    have ha' : a = (a - 1) + 1 := by omega
    refine hle_pairs.trans ?_
    rw [Finset.card_sigma]
    calc ∑ wL ∈ nbWalks G a v none, (nbWalks G b v (wL[1]?)).card
        ≤ (nbWalks G a v none).card * (Δ - 1) ^ b := by
          simpa [Finset.sum_const] using Finset.sum_le_sum (g := fun _ => (Δ - 1) ^ b)
            fun wL hwL => by
              obtain ⟨u, hu, hu1⟩ := nbWalks_mem_snd_neighbor G (a - 1) v wL (ha' ▸ hwL)
              rw [hu1]
              exact nbWalks_card_some_le G hdeg b v u hu
      _ ≤ (Δ * (Δ - 1) ^ (a - 1)) * (Δ - 1) ^ b :=
          Nat.mul_le_mul_right _ (ha' ▸ nbWalks_card_none_le G hdeg (a - 1) v)
      _ = Δ * (Δ - 1) ^ (2 * k - 2) := by
          rw [mul_assoc, ← pow_add, show a - 1 + b = 2 * k - 2 by omega]

private theorem sum_succ_mul_half_pow_eq (N : ℕ) :
    (∑ m ∈ Finset.range N, ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ m) +
      (2 * (N : ℚ) + 4) * (1 / 2 : ℚ) ^ N = 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.cast_succ]
    linarith

private theorem sum_succ_mul_half_pow_le (N : ℕ) :
    (∑ m ∈ Finset.range N, ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ m) ≤ 4 := by
  have heq := sum_succ_mul_half_pow_eq N
  have hnonneg : (0 : ℚ) ≤ (2 * (N : ℚ) + 4) * (1 / 2 : ℚ) ^ N := by positivity
  linarith

private abbrev IsNonrepOn {V α : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (c : V → α) : Prop :=
  ∀ k : Fin (Fintype.card V + 1), 0 < k.val →
    ∀ p : Fin (2 * k.val) → V, (∀ a b, p a = p b → a = b) →
      (∀ i, p i ∈ S) →
      (∀ t : Fin (2 * k.val - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩)) →
      ∃ j : Fin k.val, c (p ⟨j.val, by omega⟩) ≠ c (p ⟨k.val + j.val, by omega⟩)

private def validColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) : Finset (V → α) :=
  (Fintype.piFinset fun v => if v ∈ S then L v else {d v}).filter (IsNonrepOn G S)

private theorem mem_validColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (c : V → α) :
    c ∈ validColorings G L d S ↔
      (∀ v ∈ S, c v ∈ L v) ∧ (∀ v ∉ S, c v = d v) ∧ IsNonrepOn G S c := by
  simp only [validColorings, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun ⟨hpi, hnr⟩ => ⟨fun v hv => by simpa [hv] using hpi v,
    fun v hv => by simpa [hv] using hpi v, hnr⟩,
    fun ⟨hm, ho, hnr⟩ => ⟨fun v => by by_cases hv : v ∈ S <;> simp [hv, hm, ho], hnr⟩⟩

private theorem card_validColorings_empty {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) :
    (validColorings G L d ∅).card = 1 := by
  rw [show validColorings G L d ∅ = {d} from Finset.ext fun c => by
    rw [mem_validColorings, Finset.mem_singleton]
    exact ⟨fun ⟨_, ho, _⟩ => funext fun v => ho v (Finset.notMem_empty v),
      fun h => h ▸ ⟨fun _ hv => (Finset.notMem_empty _ hv).elim, fun _ _ => rfl,
        fun k hk _ _ hp _ => (Finset.notMem_empty _ (hp ⟨0, by omega⟩)).elim⟩⟩,
    Finset.card_singleton]

private theorem exists_properListColoring_deg_le_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : Δ ≤ 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (hL : ∀ v, 2 ≤ (L v).card) :
    ∀ S : Finset V, ∃ c : V → α, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    choose d _ using fun v => Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hL v))
    exact ⟨d, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert w S hw ih =>
    obtain ⟨c, hmem, hprop⟩ := ih
    have hused_lt : ((G.neighborFinset w ∩ S).image c).card < (L w).card := by
      have h1 := (Finset.card_image_le (s := G.neighborFinset w ∩ S) (f := c)).trans <|
        (Finset.card_le_card Finset.inter_subset_left).trans <|
          G.card_neighborFinset_eq_degree w ▸ (hdeg w).trans hΔ
      have := hL w
      omega
    obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    have hne {x} (hx : x ∈ S) : x ≠ w := fun h => hw (h ▸ hx)
    have hnew {x} (hxS : x ∈ S) (hadj : G.Adj w x) : a ≠ c x := fun heq =>
      haNot (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w x).mpr hadj, hxS⟩, heq.symm⟩)
    refine ⟨Function.update c w a, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvS
      · simpa using haL
      · simpa only [Function.update_of_ne (hne hvS)] using hmem v hvS
    · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact (G.irrefl hadj).elim
      · simpa only [Function.update_self, Function.update_of_ne (G.ne_of_adj hadj).symm] using
          hnew hvS hadj
      · simpa only [Function.update_self, Function.update_of_ne (G.ne_of_adj hadj)] using
          (hnew huS hadj.symm).symm
      · simpa only [Function.update_of_ne (hne huS), Function.update_of_ne (hne hvS)] using
          hprop u huS v hvS hadj

private theorem exists_nonrep_deg_le_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : Δ ≤ 1)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  classical
  obtain ⟨c, hmem, hprop⟩ :=
    exists_properListColoring_deg_le_one G hΔ hdeg L (fun v => (Nat.le_add_left 2 _).trans (hL v))
      Finset.univ
  refine ⟨c, fun v => hmem v (Finset.mem_univ v), fun k hk p hinj hadj => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨⟨0, by omega⟩, hprop _ (Finset.mem_univ _) _ (Finset.mem_univ _) (hadj ⟨0, by omega⟩)⟩
  · have hne : p ⟨0, by omega⟩ ≠ p ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      omega
    have hsub : ({p ⟨0, by omega⟩, p ⟨2, by omega⟩} : Finset V) ⊆
        G.neighborFinset (p ⟨1, by omega⟩) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact (G.mem_neighborFinset ..).mpr (hadj ⟨0, by omega⟩).symm
      · exact Finset.mem_singleton.mp hx2 ▸ (G.mem_neighborFinset ..).mpr (hadj ⟨1, by omega⟩)
    have hcard : 2 ≤ G.degree (p ⟨1, by omega⟩) :=
      (Finset.card_pair hne).symm.trans_le <|
        (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree _)
    have := hdeg (p ⟨1, by omega⟩)
    omega

private theorem rosenfeld_subset_step {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) (β : ℕ)
    {S₀ : Finset V}
    (hIH : ∀ S' : Finset V, S'.card ≤ S₀.card → ∀ w ∈ S',
      β * (validColorings G L d (S'.erase w)).card ≤ (validColorings G L d S').card) :
    ∀ T : Finset V, ∀ S' : Finset V, S' ⊆ S₀ → T ⊆ S' →
      β ^ T.card * (validColorings G L d (S' \ T)).card ≤ (validColorings G L d S').card := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp
  | @insert w T hw ih =>
    intro S' hS' hT
    have hT' : T ⊆ S'.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hw (h ▸ hx), hT (Finset.mem_insert_of_mem hx)⟩
    have hsdiff : S' \ insert w T = (S'.erase w) \ T := Finset.ext fun x => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [Finset.card_insert_of_notMem hw, hsdiff, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left β <| ih _ ((Finset.erase_subset w S').trans hS') hT').trans
      (hIH S' (Finset.card_le_card hS') w (hT (Finset.mem_insert_self w T)))

private def extColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) : Finset (V → α) :=
  (validColorings G L d (S.erase v) ×ˢ L v).image fun p => Function.update p.1 v p.2

private theorem card_extColorings {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) :
    (extColorings G L d S v).card = (validColorings G L d (S.erase v)).card * (L v).card := by
  rw [extColorings, Finset.card_image_of_injOn, Finset.card_product]
  intro ⟨c₁, a₁⟩ hp₁ ⟨c₂, a₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  have hout {c} (hc : c ∈ validColorings G L d (S.erase v)) : c v = d v :=
    ((mem_validColorings G L d (S.erase v) c).mp hc).2.1 v (Finset.notMem_erase v S)
  refine Prod.ext (funext fun x => ?_) (by simpa using congrFun heq v)
  by_cases hx : x = v
  · rw [hx, hout hp₁.1, hout hp₂.1]
  · simpa [hx] using congrFun heq x

private def badForPath {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) (k : ℕ) (p : Fin (2 * k) → V) : Finset (V → α) :=
  (extColorings G L d S v).filter fun c =>
    ∀ j : Fin k, c (p ⟨j.val, by omega⟩) = c (p ⟨k + j.val, by omega⟩)

private theorem erase_mem_validColorings_of_ext {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S T' : Finset V) (v : V) {c : V → α} (hc : c ∈ extColorings G L d S v) :
    (fun x => if x ∈ T' ∨ x = v then d x else c x) ∈ validColorings G L d ((S.erase v) \ T') := by
  obtain ⟨⟨c₀, a⟩, hc₀a, rfl⟩ := Finset.mem_image.mp hc
  have hc₀ := (mem_validColorings G L d (S.erase v) c₀).mp (Finset.mem_product.mp hc₀a).1
  rw [mem_validColorings]
  have hval {x} (hxT : x ∉ T') (hxv : x ≠ v) :
      (if x ∈ T' ∨ x = v then d x else Function.update c₀ v a x) = c₀ x := by
    simp only [hxT, hxv, or_self, ↓reduceIte, Function.update_of_ne hxv]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun k' hk' q hqinj hqS hqadj => ?_⟩
  · obtain ⟨hxe, hxT⟩ := Finset.mem_sdiff.mp hx
    rw [hval hxT (Finset.mem_erase.mp hxe).1]
    exact hc₀.1 x hxe
  · split_ifs with h
    · rfl
    · rw [Function.update_of_ne fun h' => h (.inr h')]
      exact hc₀.2.1 x fun hm => hx (Finset.mem_sdiff.mpr ⟨hm, fun ht => h (.inl ht)⟩)
  · obtain ⟨j, hj⟩ := hc₀.2.2 k' hk' q hqinj (fun i => (Finset.mem_sdiff.mp (hqS i)).1) hqadj
    have hq (i) := Finset.mem_sdiff.mp (hqS i)
    exact ⟨j, by simpa only [hval (hq _).2 (Finset.mem_erase.mp (hq _).1).1] using hj⟩

private theorem badForPath_erase_injOn {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) (v : V) {k : ℕ} (hk : 0 < k) (j₀ : Fin k) {p : Fin (2 * k) → V}
    (hinj : Function.Injective p) (hpv : p ⟨j₀.val, by omega⟩ = v) :
    let T' : Finset V := (Finset.univ.erase j₀).image fun j : Fin k => p ⟨k + j.val, by omega⟩
    Set.InjOn (fun (c : V → α) x => if x ∈ T' ∨ x = v then d x else c x)
      (badForPath G L d S v k p : Set (V → α)) := by
  intro T' c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe, badForPath, Finset.mem_filter] at hc₁ hc₂
  have hagree {x} (hxT : x ∉ T') (hxv : x ≠ v) : c₁ x = c₂ x := by
    simpa only [not_or.mpr ⟨hxT, hxv⟩, ↓reduceIte] using congrFun heq x
  have hne {a b : Fin (2 * k)} (hab : a.val ≠ b.val) : p a ≠ p b :=
    fun h => hab (congrArg Fin.val (hinj h))
  funext x
  by_cases hxv : x = v
  · subst hxv
    rw [← hpv, hc₁.2 j₀, hc₂.2 j₀]
    refine hagree (fun hm => ?_)
      (hpv ▸ hne (a := ⟨k + j₀.val, by omega⟩) (b := ⟨j₀.val, by omega⟩) (by dsimp only; omega))
    obtain ⟨j, hj, hpeq⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_erase.mp hj).1 (Fin.ext (by_contra fun h =>
      hne (a := ⟨k + j.val, by omega⟩) (b := ⟨k + j₀.val, by omega⟩) (by dsimp only; omega) hpeq))
  · by_cases hxT : x ∈ T'
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxT
      rw [← hc₁.2 j, ← hc₂.2 j]
      refine hagree (fun hm => ?_) (hpv ▸ hne (a := ⟨j.val, by omega⟩) (b := ⟨j₀.val, by omega⟩)
        (show j.val ≠ j₀.val from Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1))
      obtain ⟨j', _, hpeq⟩ := Finset.mem_image.mp hm
      exact hne (a := ⟨k + j'.val, by omega⟩) (b := ⟨j.val, by omega⟩) (by dsimp only; omega) hpeq
    · exact hagree hxT hxv

private theorem card_badForPath_le {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α) (β : ℕ)
    (S : Finset V) (v : V)
    (hsub_bound : ∀ T : Finset V, T ⊆ S.erase v →
      β ^ T.card * (validColorings G L d ((S.erase v) \ T)).card ≤
        (validColorings G L d (S.erase v)).card)
    {k : ℕ} (hk : 0 < k) (j₀ : Fin k) {p : Fin (2 * k) → V}
    (hp : p ∈ pathAt G k hk j₀ v) (hpS : ∀ i, p i ∈ S) :
    β ^ (k - 1) * (badForPath G L d S v k p).card ≤ (validColorings G L d (S.erase v)).card := by
  obtain ⟨hinj, hpv, _⟩ := (Finset.mem_filter.mp hp).2
  let T' : Finset V := (Finset.univ.erase j₀).image fun j : Fin k => p ⟨k + j.val, by omega⟩
  have hT'_sub : T' ⊆ S.erase v := fun x hx => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => by
      have := congrArg Fin.val (hinj (h.trans hpv.symm))
      dsimp only at this
      omega, hpS _⟩
  have hT'_card : T'.card = k - 1 := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val (hinj h)
      dsimp only at this
      omega), Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ <| Finset.card_le_card_of_injOn _
    (fun _ hc => erase_mem_validColorings_of_ext G L d S T' v (Finset.mem_filter.mp hc).1)
    (badForPath_erase_injOn G L d S v hk j₀ hinj hpv)).trans (hT'_card ▸ hsub_bound T' hT'_sub)

private theorem exists_firstHalf_square_through {V α : Type*} (G : SimpleGraph V) (S : Finset V)
    (c : V → α) (v : V) {k : ℕ} {p : Fin (2 * k) → V}
    (hpinj : Function.Injective p) (hpS : ∀ i, p i ∈ S)
    (hpadj : ∀ t : Fin (2 * k - 1), G.Adj (p ⟨t.val, by omega⟩) (p ⟨t.val + 1, by omega⟩))
    (hpsq : ∀ j : Fin k, c (p ⟨j.val, by omega⟩) = c (p ⟨k + j.val, by omega⟩))
    {i₀ : Fin (2 * k)} (hi₀ : p i₀ = v) :
    ∃ (j₀ : Fin k) (q : Fin (2 * k) → V),
      Function.Injective q ∧ q ⟨j₀.val, by omega⟩ = v ∧ (∀ i, q i ∈ S) ∧
      (∀ t : Fin (2 * k - 1), G.Adj (q ⟨t.val, by omega⟩) (q ⟨t.val + 1, by omega⟩)) ∧
      (∀ j : Fin k, c (q ⟨j.val, by omega⟩) = c (q ⟨k + j.val, by omega⟩)) := by
  by_cases hlt : i₀.val < k
  · exact ⟨⟨i₀.val, hlt⟩, p, hpinj, hi₀, hpS, hpadj, hpsq⟩
  · refine ⟨⟨i₀.rev.val, by simp only [Fin.val_rev]; omega⟩, p ∘ Fin.rev,
      hpinj.comp Fin.rev_injective, by simpa only [Function.comp_apply, Fin.eta, Fin.rev_rev] using
        hi₀, fun _ => hpS _, fun t => ?_, fun j => ?_⟩
    · convert (hpadj ⟨2 * k - 2 - t.val, by omega⟩).symm using 2 <;>
        exact congrArg p (Fin.ext (by simp only [Fin.val_rev]; omega))
    · convert (hpsq ⟨k - 1 - j.val, by omega⟩).symm using 2 <;>
        exact congrArg p (Fin.ext (by simp only [Fin.val_rev]; omega))

private theorem badExtColorings_subset_biUnion {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (d : V → α)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    extColorings G L d S v \ validColorings G L d S ⊆
      (Finset.range (Fintype.card V)).biUnion fun r =>
        (Finset.univ : Finset (Fin (r + 1))).biUnion fun j₀ =>
          ((pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter fun p => ∀ i, p i ∈ S).biUnion
            fun p => badForPath G L d S v (r + 1) p := by
  intro c hc
  obtain ⟨hcext, hcnot⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨⟨c₀, a⟩, hc₀a, rfl⟩ := Finset.mem_image.mp hcext
  rw [Finset.mem_product] at hc₀a
  have hc₀ := (mem_validColorings G L d (S.erase v) c₀).mp hc₀a.1
  have hnot_nr : ¬ IsNonrepOn G S (Function.update c₀ v a) := fun hnr =>
    hcnot <| (mem_validColorings G L d S _).mpr ⟨fun x hx => by
      rcases eq_or_ne x v with rfl | hxv
      · simpa using hc₀a.2
      · simpa only [Function.update_of_ne hxv] using hc₀.1 x (Finset.mem_erase.mpr ⟨hxv, hx⟩),
      fun x hx => by
        rw [Function.update_of_ne (show x ≠ v from fun h => hx (h ▸ hv))]
        exact hc₀.2.1 x fun h => hx (Finset.mem_of_mem_erase h), hnr⟩
  simp only [IsNonrepOn, not_forall, not_exists, not_ne_iff] at hnot_nr
  obtain ⟨k, hkpos, p, hpinj, hpS, hpadj, hpsq⟩ := hnot_nr
  have h2k_le : 2 * k.val ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective p hpinj
  have ⟨i₀, hi₀⟩ : ∃ i, p i = v := by_contra fun hnone => by
    have hpS0 (i) : p i ∈ S.erase v := Finset.mem_erase.mpr ⟨fun h => hnone ⟨i, h⟩, hpS i⟩
    obtain ⟨j, hj⟩ := hc₀.2.2 k hkpos p hpinj hpS0 hpadj
    exact hj (by simpa only [Function.update_of_ne (Finset.mem_erase.mp (hpS0 _)).1] using hpsq j)
  obtain ⟨j₀, q, hqinj, hqv, hqS, hqadj, hqsq⟩ :=
    exists_firstHalf_square_through G S (Function.update c₀ v a) v hpinj hpS hpadj hpsq hi₀
  refine Finset.mem_biUnion.mpr ⟨k.val - 1, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨⟨j₀.val, by omega⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨fun i => q ⟨i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ _ h => Fin.ext (congrArg (fun x : Fin (2 * k.val) => x.val) (hqinj h)),
          hqv, fun t => hqadj ⟨t.val, by omega⟩⟩, fun _ => hqS _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c₀, a), Finset.mem_product.mpr hc₀a, rfl⟩,
          fun j => by
            convert hqsq ⟨j.val, by omega⟩ using 2
            exact congrArg q (Fin.ext (by dsimp only; omega))⟩⟩⟩⟩

private theorem card_badExtColorings_rat_le {V α : Type*} [DecidableEq V] [DecidableEq α]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α) (d : V → α) (S : Finset V) {v : V}
    (hv : v ∈ S)
    (hbadForPath_le : ∀ (k : ℕ) (hk : 0 < k) (j₀ : Fin k) (p : Fin (2 * k) → V),
      p ∈ pathAt G k hk j₀ v → (∀ i, p i ∈ S) →
      (2 * (Δ - 1) ^ 2) ^ (k - 1) * (badForPath G L d S v k p).card ≤
        (validColorings G L d (S.erase v)).card) :
    ((extColorings G L d S v \ validColorings G L d S).card : ℚ) ≤
      4 * (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) := by
  set β : ℕ := 2 * (Δ - 1) ^ 2
  let P (r : ℕ) (j₀ : Fin (r + 1)) :=
    (pathAt G (r + 1) (Nat.succ_pos r) j₀ v).filter fun p => ∀ i, p i ∈ S
  have hsub : ((Δ - 1 : ℕ) : ℚ) = (Δ : ℚ) - 1 := Nat.cast_sub (by omega)
  have hβ_rat : (β : ℚ) = 2 * ((Δ : ℚ) - 1) ^ 2 := by
    simp only [β, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hsub]
  have hΔ1 : (0 : ℚ) < (Δ : ℚ) - 1 := hsub ▸ by exact_mod_cast (show 0 < Δ - 1 by omega)
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by
    rw [hβ_rat]
    positivity
  calc ((extColorings G L d S v \ validColorings G L d S).card : ℚ)
      ≤ ∑ r ∈ Finset.range (Fintype.card V), ∑ j₀ : Fin (r + 1),
          ∑ p ∈ P r j₀, ((badForPath G L d S v (r + 1) p).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card (badExtColorings_subset_biUnion G L d S hv)).trans <|
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
            Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (Fintype.card V), ∑ _j₀ : Fin (r + 1),
          ((Δ : ℚ) * ((Δ : ℚ) - 1) ^ (2 * r)) *
            (((validColorings G L d (S.erase v)).card : ℚ) / (β : ℚ) ^ r) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j₀ _ => ?_
        have hcard_q : ((P r j₀).card : ℚ) ≤ (Δ : ℚ) * ((Δ : ℚ) - 1) ^ (2 * r) := by
          rw [← hsub]
          exact_mod_cast (Finset.card_filter_le _ _).trans <| by
            simpa only [show 2 * (r + 1) - 2 = 2 * r by omega] using
              card_pathAt_le G hdeg (Nat.succ_pos r) j₀ v
        refine (Finset.sum_le_sum (g := fun _ =>
            ((validColorings G L d (S.erase v)).card : ℚ) / (β : ℚ) ^ r) fun p hp =>
            (le_div_iff₀ (pow_pos hβ_pos r)).mpr ?_).trans ?_
        · rw [mul_comm]
          exact_mod_cast hbadForPath_le (r + 1) (Nat.succ_pos r) j₀ p (Finset.mem_filter.mp hp).1
            (Finset.mem_filter.mp hp).2
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_q (by positivity)
    _ = (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) *
          ∑ r ∈ Finset.range (Fintype.card V), ((r : ℚ) + 1) * (1 / 2 : ℚ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hβ_rat, mul_pow,
          pow_mul, one_div, inv_pow]
        push_cast
        field_simp [pow_ne_zero r (pow_ne_zero 2 hΔ1.ne'), pow_ne_zero r (two_ne_zero (α := ℚ))]
    _ ≤ 4 * (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) := by
        linarith [mul_le_mul_of_nonneg_left (sum_succ_mul_half_pow_le (Fintype.card V))
          (show (0 : ℚ) ≤ (Δ : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) by positivity)]

private theorem rosenfeld_induction {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) (d : V → α) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → ∀ v ∈ S,
      (2 * (Δ - 1) ^ 2) * (validColorings G L d (S.erase v)).card ≤
        (validColorings G L d S).card := by
  set β : ℕ := 2 * (Δ - 1) ^ 2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hScard v hv
    have hS0_card : (S.erase v).card < m := by
      have := Finset.card_pos.mpr ⟨v, hv⟩
      rw [Finset.card_erase_of_mem hv, hScard]
      omega
    have hsub_bound (T : Finset V) (hT : T ⊆ S.erase v) :=
      rosenfeld_subset_step G L d β (fun S' hle w hw => ih S'.card (lt_of_le_of_lt hle hS0_card)
        S' rfl w hw) T (S.erase v) Finset.Subset.rfl hT
    have hbad_rat := card_badExtColorings_rat_le G hΔ hdeg L d S hv fun _ hk j₀ _ hp hpS =>
      card_badForPath_le G L d β S v hsub_bound hk j₀ hp hpS
    have hlow_q : (2 * (Δ : ℚ) ^ 2 + 2) * ((validColorings G L d (S.erase v)).card : ℚ) ≤
        ((validColorings G L d S).card : ℚ) +
          ((extColorings G L d S v \ validColorings G L d S).card : ℚ) := by
      exact_mod_cast ((Nat.mul_le_mul_right _ (hL v)).trans_eq
        ((mul_comm _ _).trans (card_extColorings G L d S v).symm)).trans <|
        (Finset.card_le_card_sdiff_add_card (s := extColorings G L d S v)
          (t := validColorings G L d S)).trans_eq (add_comm _ _)
    have hgoal_q : (β : ℚ) * ((validColorings G L d (S.erase v)).card : ℚ) ≤
        ((validColorings G L d S).card : ℚ) := by
      rw [show (β : ℚ) = 2 * ((Δ : ℚ) - 1) ^ 2 by
        simp only [β, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Δ),
          Nat.cast_one]]
      linarith
    exact_mod_cast hgoal_q

public section

/-- **Non-Repetitive Graph List Coloring Theorem** (`π_ℓ(G) ≤ 2 * Δ ^ 2 + 2`), proved via
Rosenfeld's inductive counting method ([Rosenfeld2020]; cf. [AlonGrytczukHaluszczakRiordan2002],
[DujmovicJoretKozikWood2016]): lists of size `2 * Δ ^ 2 + 2` suffice on every finite simple graph
of maximum degree `≤ Δ`. -/
theorem exists_nonrepetitive_graph_listColoring {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, 2 * Δ ^ 2 + 2 ≤ (L v).card) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ IsNonrepetitiveGraphColoring G c := by
  classical
  by_cases hΔ : Δ ≤ 1
  · exact exists_nonrep_deg_le_one G hΔ hdeg L hL
  · choose d _ using fun v => Finset.card_pos.mp (by have := hL v; nlinarith)
    have hpos (S : Finset V) : 0 < (validColorings G L d S).card := by
      induction S using Finset.induction_on with
      | empty => simp [card_validColorings_empty]
      | @insert v S hv ih =>
        have hstep := rosenfeld_induction G (by omega) hdeg L hL d (insert v S).card
          (insert v S) rfl v (Finset.mem_insert_self v S)
        rw [Finset.erase_insert hv] at hstep
        exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide)
          (pow_pos (by omega : 0 < Δ - 1) 2)) ih) hstep
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (hpos Finset.univ)
    rw [mem_validColorings] at hc
    refine ⟨c, fun v => hc.1 v (Finset.mem_univ v), fun k hk p hinj hadj => ?_⟩
    have h2k_le : 2 * k ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective p hinj
    exact hc.2.2 ⟨k, by omega⟩ hk p hinj (fun _ => Finset.mem_univ _) hadj

end

end Cslib.Combinatorics.SimpleGraph
