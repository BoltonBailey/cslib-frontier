/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.Classes.Selective.Selman
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Foundations.Data.List.Sort
import CslibFrontier.Tactic.PolyTime

/-!
# Selector chains, selector folds, and positive truth-table closure of `P`-selective sets

Given a Boolean selector `g` for a set `A`, say that `x` *covers* `y`
(`Cslib.Complexity.selectorCovers`) when `g` picks `x` over `y` in at least one argument order.
Although the covering relation need not be transitive, it is total and preserves membership
downward (`selectorCovers g x y = true → y ∈ A → x ∈ A`). Consequently, sorting any finite list
of queries by `List.insertionSort` with respect to `selectorCovers g` produces a covering chain
(`Cslib.Complexity.selectorChain`) whose members of `A` occupy a single prefix `0, ..., k - 1`
(`Cslib.Complexity.exists_cut_selectorChain`).

For a deterministic polynomial-time positive truth-table reduction to a `P`-selective set `B`
(unary query count `r` with no fixed constant bound, indexed queries `q`, and pointwise-monotone
polynomial-time evaluator `d`, which is positive under inclusion of raw-word oracles for the fixed
query batch), sorting the combined query batch of two inputs `(x, y)` collapses every monotone
combiner to a monotone Boolean sequence over the `r x + r y + 1` possible cuts. Comparing these
two monotone sequences in polynomial time yields a Boolean selector for the source language,
showing that `PSel` is downward closed under polynomial-time positive, disjunctive (empty batch
`false`), and conjunctive (empty batch `true`) truth-table reductions
(`Cslib.Complexity.PolyTimePTTReducible.mem_PSel`,
`Cslib.Complexity.PolyTimeDTTReducible.mem_PSel`,
`Cslib.Complexity.PolyTimeCTTReducible.mem_PSel`), extending the bitstring positive truth-table
closure of [Selman1982] (Definition 3, Theorem 6(iii)) to arbitrary encodings without `Inhabited` or
decoder assumptions (the stronger positive adaptive Turing closure of
[BuhrmanTorenvlietVanEmdeBoas1993], Theorem 1, is not formalized here). Combined with
`Cslib.Complexity.SAT.mem_P_of_mem_PSel` [Selman1979] and Cook–Levin, no `P`-selective set is
`≤ₚₜₜᵖ`-hard (or `≤_dtt^p`-hard or `≤_ctt^p`-hard) for `NP` unless `P = NP` ([Selman1982],
Theorem 6(iv), pp. 43–44, printed for a `≤ₚₜₜᵖ`-complete set in `NP` while its proof uses only a
positive truth-table reduction from `SAT` to the selective target; cf.
[BuhrmanTorenvlietVanEmdeBoas1993], Corollary 7 for positive adaptive Turing reductions).

## Main definitions

* `Cslib.Complexity.selectorCovers`: the total covering relation induced by a Boolean selector.
* `Cslib.Complexity.selectorChain`: insertion-sort covering chain of a finite list of instances.
* `Cslib.Complexity.selectorIndexOrder`: insertion-sort covering chain of query indices
  `0, ..., r a - 1`.
* `Cslib.Complexity.cutAnswers`: the `n`-bit answer word predicting `true` on the first `t`
  positions of an index chain.
* `Cslib.Complexity.selectorWinner`, `Cslib.Complexity.selectorLoser`: polynomial-time tournament
  folds preserving membership and non-membership, respectively.

## Main results

* `Cslib.Complexity.isChain_selectorChain`, `Cslib.Complexity.exists_cut_selectorChain`: every
  insertion-sorted selector chain is a covering chain with a unique membership prefix cut.
* `Cslib.Complexity.exists_cut_selectorIndexOrder`: some cut of `selectorIndexOrder` reproduces
  `truthTableAnswers`.
* `Cslib.Complexity.PolyTimePTTReducible.mem_PSel`: `PSel` is downward closed under unbounded
  polynomial-time positive truth-table reductions.
* `Cslib.Complexity.PolyTimeDTTReducible.mem_PSel`,
  `Cslib.Complexity.PolyTimeCTTReducible.mem_PSel`: downward closure under disjunctive and
  conjunctive truth-table reductions.
* `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_ptt`: if `SAT` reduces via a positive truth-table
  reduction to a `P`-selective set, then `P = NP`.

## References

* [A. L. Selman, *P-selective sets, tally languages, and the behavior of polynomial time
  reducibilities on NP*][Selman1979]
* [A. L. Selman, *Analogues of Semirecursive Sets and Effective Reducibilities to the Study of NP
  Complexity*][Selman1982]
* [H. Buhrman, L. Torenvliet, and P. van Emde Boas, *Twenty Questions to a
  P-Selector*][BuhrmanTorenvlietVanEmdeBoas1993]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Covering relation and generic total-relation chains -/

/-- With respect to a Boolean selector `g`, `x` *covers* `y` when `g` picks `x` from `(x, y)` or
picks `x` from `(y, x)`. -/
@[expose] def selectorCovers {α : Type*} (g : α × α → Bool) (x y : α) : Bool :=
  g (x, y) || !g (y, x)

/-- Every instance covers itself. -/
theorem selectorCovers_refl {α : Type*} (g : α × α → Bool) (x : α) :
    selectorCovers g x x = true := by
  cases h : g (x, x) <;> simp [selectorCovers, h]

/-- Covering is total: between any two instances, at least one covers the other. -/
theorem selectorCovers_total {α : Type*} (g : α × α → Bool) (x y : α) :
    selectorCovers g x y = true ∨ selectorCovers g y x = true := by
  cases h : g (x, y) <;> simp [selectorCovers, h]

/-- If `g` is a Boolean selector for `A`, covering propagates membership in `A` downward. -/
theorem selectorCovers_mem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hcov : selectorCovers g x y = true) (hy : y ∈ A) : x ∈ A := by
  unfold selectorCovers at hcov
  cases hxy : g (x, y)
  · simp only [hxy, Bool.false_or, Bool.not_eq_true'] at hcov
    simpa [hcov] using hsel y x (.inl hy)
  · simpa [hxy] using hsel x y (.inr hy)

/-- Contrapositive of `selectorCovers_mem`: non-membership propagates upward along covering. -/
theorem selectorCovers_notMem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hcov : selectorCovers g x y = true) (hx : x ∉ A) : y ∉ A :=
  fun hy => hx (selectorCovers_mem hsel hcov hy)

/-- Mutually covering instances have identical membership in `A`. -/
theorem selectorCovers_iff {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hxy : selectorCovers g x y = true) (hyx : selectorCovers g y x = true) :
    x ∈ A ↔ y ∈ A :=
  ⟨selectorCovers_mem hsel hyx, selectorCovers_mem hsel hxy⟩

/-! ### Selector chains and selector index orders -/

/-- Order a finite list of instances into a covering chain via `List.insertionSort` with respect
to `selectorCovers g`. -/
@[expose] def selectorChain {α : Type*} (g : α × α → Bool) (l : List α) : List α :=
  l.insertionSort (fun x y => selectorCovers g x y = true)

/-- `selectorChain g l` is a permutation of `l`. -/
theorem perm_selectorChain {α : Type*} (g : α × α → Bool) (l : List α) :
    (selectorChain g l).Perm l :=
  List.perm_insertionSort _ l

/-- `selectorChain g l` is a covering chain, even when `selectorCovers g` is not transitive. -/
theorem isChain_selectorChain {α : Type*} (g : α × α → Bool) (l : List α) :
    (selectorChain g l).IsChain (fun x y => selectorCovers g x y = true) :=
  Cslib.ForMathlib.List.isChain_insertionSort_of_total _ (selectorCovers_total g) l

/-- Every selector chain admits a prefix cut separating members of `A` from non-members. -/
theorem exists_cut_selectorChain {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A) (l : List α) :
    ∃ k ≤ (selectorChain g l).length,
      ∀ i (hi : i < (selectorChain g l).length), (selectorChain g l)[i] ∈ A ↔ i < k :=
  Cslib.ForMathlib.List.exists_cut_of_isChain (fun _ _ hcov hy => selectorCovers_mem hsel hcov hy)
    (selectorChain g l) (isChain_selectorChain g l)

/-- `selectorChain` is computable in polynomial time whenever `g` and the input list are. -/
theorem computableInPolyTime_selectorChain {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {g : α × α → Bool} {list : γ → List α}
    (hg : ComputableInPolyTime g (encProd encA encA) encBool)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => selectorChain g (list x)) encIn (encList encA) := by
  have hrel : ComputableInPolyTime
      (fun p : (γ × α) × α => decide (selectorCovers g p.1.2 p.2 = true))
      (encCapturedComparison encIn encA) encBool := by
    have hcov : ComputableInPolyTime (fun p : (γ × α) × α => selectorCovers g p.1.2 p.2)
        (encCapturedComparison encIn encA) encBool := by
      unfold selectorCovers
      polytime
    exact hcov.of_enc_eq fun p => by cases selectorCovers g p.1.2 p.2 <;> rfl
  exact ComputableInPolyTime.insertionSortWithInput hlist hrel

/-- Sort the query indices `0, ..., r a - 1` into a covering chain according to the images
`q (a, i)` under a Boolean selector `g`. -/
@[expose] def selectorIndexOrder {α β : Type*} (g : β × β → Bool) (q : α × ℕ → β)
    (r : α → ℕ) (a : α) : List ℕ :=
  (List.range (r a)).insertionSort (fun i j => selectorCovers g (q (a, i)) (q (a, j)) = true)

/-- `selectorIndexOrder` is a permutation of `List.range (r a)`. -/
theorem perm_selectorIndexOrder {α β : Type*} (g : β × β → Bool) (q : α × ℕ → β)
    (r : α → ℕ) (a : α) :
    (selectorIndexOrder g q r a).Perm (List.range (r a)) :=
  List.perm_insertionSort _ _

/-- `selectorIndexOrder` has length `r a`. -/
@[simp]
theorem length_selectorIndexOrder {α β : Type*} (g : β × β → Bool) (q : α × ℕ → β)
    (r : α → ℕ) (a : α) :
    (selectorIndexOrder g q r a).length = r a := by
  rw [(perm_selectorIndexOrder g q r a).length_eq, List.length_range]

/-- `selectorIndexOrder` has no duplicate indices. -/
theorem nodup_selectorIndexOrder {α β : Type*} (g : β × β → Bool) (q : α × ℕ → β)
    (r : α → ℕ) (a : α) :
    (selectorIndexOrder g q r a).Nodup :=
  (perm_selectorIndexOrder g q r a).nodup_iff.mpr List.nodup_range

/-- `selectorIndexOrder` is computable in polynomial time. -/
theorem computableInPolyTime_selectorIndexOrder {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {g : β × β → Bool} {q : α × ℕ → β} {r : α → ℕ}
    (hg : ComputableInPolyTime g (encProd encB encB) encBool)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hr : ComputableInPolyTime r encA encUnary) :
    ComputableInPolyTime (selectorIndexOrder g q r) encA (encList encUnary) := by
  have hrel : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => decide (selectorCovers g (q (p.1.1, p.1.2)) (q (p.1.1, p.2)) = true))
      (encCapturedComparison encA encUnary) encBool := by
    have hcov : ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => selectorCovers g (q (p.1.1, p.1.2)) (q (p.1.1, p.2)))
        (encCapturedComparison encA encUnary) encBool := by
      unfold selectorCovers
      polytime
    exact hcov.of_enc_eq fun p => by
      cases selectorCovers g (q (p.1.1, p.1.2)) (q (p.1.1, p.2)) <;> rfl
  exact ComputableInPolyTime.insertionSortWithInput (ComputableInPolyTime.range.comp hr) hrel

/-- The `n`-bit answer word predicting `true` on index `i` (shifted by `offset`) iff `offset + i`
appears in the first `t` entries of `order`. -/
@[expose] def cutAnswers (order : List ℕ) (offset n t : ℕ) : List Bool :=
  (List.range n).map fun i => (order.take t).any fun j => decide (j = offset + i)

/-- `cutAnswers` is pointwise monotone in the cut threshold `t`. -/
theorem cutAnswers_mono (order : List ℕ) (offset n : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    List.Forall₂ (· ≤ ·) (cutAnswers order offset n t₁) (cutAnswers order offset n t₂) := by
  unfold cutAnswers
  refine (List.forall₂_map_left_iff.trans List.forall₂_map_right_iff).mpr ?_
  refine List.forall₂_same.mpr fun i _ => ?_
  by_cases h : ((order.take t₁).any fun j => decide (j = offset + i)) = true
  · obtain ⟨j, hj, hjeq⟩ := List.any_eq_true.mp h
    have hj₂ : j ∈ order.take t₂ :=
      (List.take_prefix_take_left (l := order) ht).subset hj
    have h2 : ((order.take t₂).any fun j => decide (j = offset + i)) = true :=
      List.any_eq_true.mpr ⟨j, hj₂, hjeq⟩
    simp [h, h2]
  · simp [Bool.eq_false_iff.mpr h]

/-- Membership in `order.take k` for a duplicate-free list with a prefix cut `k` is equivalent to
satisfying the predicate `P`. -/
theorem any_take_eq_decide_of_cut {order : List ℕ} {P : ℕ → Prop} [DecidablePred P]
    {k : ℕ} (hnodup : order.Nodup) (hk : k ≤ order.length)
    (hcut : ∀ p (hp : p < order.length), P order[p] ↔ p < k)
    {idx : ℕ} (hmem : idx ∈ order) :
    ((order.take k).any fun j => decide (j = idx)) = decide (P idx) := by
  obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hmem
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, hcut pos hpos]
  constructor
  · rintro ⟨j, hj, hjeq⟩
    have hj' : j = order[pos] := of_decide_eq_true hjeq
    obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hj
    rw [List.length_take, Nat.min_eq_left hk] at hp
    rw [List.getElem_take] at hget
    have hpeq : p = pos :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hget.trans hj')
    exact hpeq ▸ hp
  · intro hlt
    refine ⟨order[pos], ?_, decide_eq_true rfl⟩
    have hlt' : pos < (order.take k).length := by
      rw [List.length_take, Nat.min_eq_left hk]; exact hlt
    have hget : (order.take k)[pos]'hlt' = order[pos] := List.getElem_take
    exact hget ▸ List.getElem_mem hlt'

/-- For a Boolean selector `g` of `B`, some cut `k ≤ r a` of `selectorIndexOrder g q r a`
reproduces the exact truth-table answer word `truthTableAnswers (q ⁻¹' B) r a`. -/
theorem exists_cut_selectorIndexOrder {α β : Type*} {B : Set β} {g : β × β → Bool}
    (hsel : ∀ x y, x ∈ B ∨ y ∈ B → (if g (x, y) then x else y) ∈ B)
    (q : α × ℕ → β) (r : α → ℕ) (a : α) :
    ∃ k ≤ r a, cutAnswers (selectorIndexOrder g q r a) 0 (r a) k =
      truthTableAnswers (q ⁻¹' B) r a := by
  classical
  have hch : (selectorIndexOrder g q r a).IsChain
      (fun i j => selectorCovers g (q (a, i)) (q (a, j)) = true) :=
    Cslib.ForMathlib.List.isChain_insertionSort_of_total _ (fun i j => selectorCovers_total g _ _) _
  obtain ⟨k, hk, hcut⟩ := Cslib.ForMathlib.List.exists_cut_of_isChain
    (P := fun i => q (a, i) ∈ B)
    (fun _ _ hcov hy => selectorCovers_mem hsel hcov hy) _ hch
  rw [length_selectorIndexOrder] at hk
  refine ⟨k, hk, ?_⟩
  rw [cutAnswers, truthTableAnswers_eq_map_range]
  refine List.map_congr_left fun i hi => ?_
  have hmem : i ∈ selectorIndexOrder g q r a :=
    (perm_selectorIndexOrder g q r a).mem_iff.mpr hi
  simpa using any_take_eq_decide_of_cut (P := fun idx => q (a, idx) ∈ B)
    (nodup_selectorIndexOrder g q r a)
    (by simpa [length_selectorIndexOrder] using hk) hcut hmem

/-- `cutAnswers` is computable in polynomial time. -/
theorem computableInPolyTime_cutAnswers {γ : Type} {encIn : γ ↪ List Bool}
    {order : γ → List ℕ} {offset n t : γ → ℕ}
    (horder : ComputableInPolyTime order encIn (encList encUnary))
    (hoffset : ComputableInPolyTime offset encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => cutAnswers (order x) (offset x) (n x) (t x)) encIn encBits := by
  unfold cutAnswers
  have htake : ComputableInPolyTime (fun x => (order x).take (t x)) encIn (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput horder ht
  have hbit : ComputableInPolyTime
      (fun p : γ × ℕ => ((order p.1).take (t p.1)).any fun j => decide (j = offset p.1 + p.2))
      (encProd encIn encUnary) encBool := by
    have hpred : ComputableInPolyTime
        (fun p : (γ × ℕ) × ℕ => decide (p.2 = offset p.1.1 + p.1.2))
        (encProd (encProd encIn encUnary) encUnary) encBool := by
      polytime
    exact ComputableInPolyTime.anyWithInput
      (htake.comp (ComputableInPolyTime.fst encIn encUnary)) hpred
  exact ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hn) hbit

/-! ### Selector winner and loser folds -/

/-- Left-fold tournament using a Boolean selector `g`: returns an element of `a :: l` that lies in
`A` whenever any element of `a :: l` lies in `A`. -/
@[expose] def selectorWinner {α : Type*} (g : α × α → Bool) (a : α) (l : List α) : α :=
  l.foldl (fun acc x => if g (acc, x) then acc else x) a

/-- Complement-selector tournament fold: returns an element of `a :: l` that lies outside `A`
whenever any element of `a :: l` lies outside `A`. -/
@[expose] def selectorLoser {α : Type*} (g : α × α → Bool) (a : α) (l : List α) : α :=
  selectorWinner (fun p => !g p) a l

/-- `selectorWinner` always outputs one of its input elements. -/
theorem selectorWinner_mem_cons {α : Type*} (g : α × α → Bool) (a : α) (l : List α) :
    selectorWinner g a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih =>
    unfold selectorWinner at ih ⊢
    rw [List.foldl_cons]
    have hmem := ih (if g (a, b) then a else b)
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]
      by_cases hgb : g (a, b) = true <;> simp [hgb]
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b h)

/-- If some element of `a :: l` lies in `A`, then `selectorWinner g a l ∈ A`. -/
theorem selectorWinner_mem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A) :
    ∀ (a : α) (l : List α), (∃ x ∈ a :: l, x ∈ A) → selectorWinner g a l ∈ A
  | a, [], ⟨x, hx, hxA⟩ => by
    have hxa : x = a := by simpa using hx
    simpa [selectorWinner, hxa] using hxA
  | a, b :: bs, ⟨x, hx, hxA⟩ => by
    unfold selectorWinner
    rw [List.foldl_cons]
    apply selectorWinner_mem hsel (if g (a, b) then a else b) bs
    rcases List.mem_cons.mp hx with hxa | hxb
    · exact ⟨_, List.mem_cons_self, hsel a b (.inl (hxa ▸ hxA))⟩
    · rcases List.mem_cons.mp hxb with hxb' | hxbs
      · exact ⟨_, List.mem_cons_self, hsel a b (.inr (hxb' ▸ hxA))⟩
      · exact ⟨x, List.mem_cons_of_mem _ hxbs, hxA⟩

/-- `selectorLoser` always outputs one of its input elements. -/
theorem selectorLoser_mem_cons {α : Type*} (g : α × α → Bool) (a : α) (l : List α) :
    selectorLoser g a l ∈ a :: l :=
  selectorWinner_mem_cons (fun p => !g p) a l

/-- If some element of `a :: l` lies outside `A`, then `selectorLoser g a l ∉ A`. -/
theorem selectorLoser_notMem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    (a : α) (l : List α) (h : ∃ x ∈ a :: l, x ∉ A) : selectorLoser g a l ∉ A :=
  selectorWinner_mem (A := Aᶜ) (boolSelector_compl hsel) a l h

/-- `selectorWinner` is computable in polynomial time. -/
theorem computableInPolyTime_selectorWinner {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {g : α × α → Bool} {init : γ → α} {list : γ → List α}
    (hg : ComputableInPolyTime g (encProd encA encA) encBool)
    (hinit : ComputableInPolyTime init encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => selectorWinner g (init x) (list x)) encIn encA := by
  have hstep : ComputableInPolyTime
      (fun p : α × α => if g (p.1, p.2) then p.1 else p.2) (encProd encA encA) encA := by
    polytime
  have hcons : ComputableInPolyTime (fun x => init x :: list x) encIn (encList encA) := by
    polytime
  refine ComputableInPolyTime.foldl' hlist hinit hstep hcons.polyBounded_length fun x i _ => ?_
  have hmem : ((list x).take i).foldl (fun acc y => if g (acc, y) then acc else y) (init x) ∈
      init x :: list x := by
    have hsub := selectorWinner_mem_cons g (init x) ((list x).take i)
    unfold selectorWinner at hsub
    rcases List.mem_cons.mp hsub with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_take h)
  exact SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _ _ hmem

/-- `selectorLoser` is computable in polynomial time. -/
theorem computableInPolyTime_selectorLoser {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {g : α × α → Bool} {init : γ → α} {list : γ → List α}
    (hg : ComputableInPolyTime g (encProd encA encA) encBool)
    (hinit : ComputableInPolyTime init encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => selectorLoser g (init x) (list x)) encIn encA :=
  computableInPolyTime_selectorWinner (ComputableInPolyTime.bool_not.comp hg) hinit hlist

/-! ### Downward closure of `PSel` under positive truth-table reductions -/

/-- Monotone cut comparison: if `valX` and `valY` are monotone Boolean functions on `0, ..., N`
and at some cut `k ≤ N` at least one is `true`, picking `x` iff `valX t = true ∧ valY t = false`
at some `t ≤ N` guarantees selecting a `true` coordinate at `k`. -/
private theorem monotone_cut_selector {N k : ℕ} {valX valY : ℕ → Bool}
    (hk : k ≤ N)
    (hX : ∀ {t₁ t₂}, t₁ ≤ t₂ → valX t₁ ≤ valX t₂)
    (hY : ∀ {t₁ t₂}, t₁ ≤ t₂ → valY t₁ ≤ valY t₂)
    (hXY : valX k = true ∨ valY k = true) :
    (if (List.range (N + 1)).any (fun t => valX t && !valY t) then valX k else valY k) = true := by
  by_cases h : ((List.range (N + 1)).any fun t => valX t && !valY t) = true
  · simp only [h, ↓reduceIte]
    obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
    have hXt : valX t = true := ((Bool.and_eq_true _ _).mp ht).1
    have hYt : valY t = false := by simpa using ((Bool.and_eq_true _ _).mp ht).2
    rcases le_total t k with htk | hkt
    · exact Bool.eq_true_of_true_le (hXt ▸ hX htk)
    · have hYk : valY k = false := Bool.eq_false_of_le_false (hYt ▸ hY hkt)
      exact hXY.resolve_right (by simp [hYk])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rcases hXY with hXk | hYk
    · by_contra hYk
      have hYkF : valY k = false := Bool.eq_false_iff.mpr hYk
      apply h
      exact List.any_eq_true.mpr
        ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), by simp [hXk, hYkF]⟩
    · exact hYk

/-- Combined query generator for two inputs `(x, y)` in a positive truth-table reduction. -/
private def pttPairQuery {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (p : (α × α) × ℕ) : β :=
  if p.2 < r p.1.1 then q (p.1.1, p.2) else q (p.1.2, p.2 - r p.1.1)

/-- Combined query index chain for two inputs `(x, y)` under a Boolean selector `g`. -/
private def pttPairOrder {α β : Type*} (g : β × β → Bool) (r : α → ℕ) (q : α × ℕ → β)
    (p : α × α) : List ℕ :=
  selectorIndexOrder g (pttPairQuery r q) (fun xy => r xy.1 + r xy.2) p

/-- Boolean selector induced by a positive truth-table reduction `(r, q, d)` to a set with
Boolean selector `g`. -/
private def pttSelector {α β : Type*} (g : β × β → Bool) (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (p : α × α) : Bool :=
  let ord := pttPairOrder g r q p
  (List.range (r p.1 + r p.2 + 1)).any fun t =>
    d (p.1, cutAnswers ord 0 (r p.1) t) && !d (p.2, cutAnswers ord (r p.1) (r p.2) t)

private theorem computableInPolyTime_pttSelector {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {g : β × β → Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool}
    (hg : ComputableInPolyTime g (encProd encB encB) encBool)
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool) :
    ComputableInPolyTime (pttSelector g r q d) (encProd encA encA) encBool := by
  let encAA := encProd encA encA
  have hord : ComputableInPolyTime (pttPairOrder g r q) encAA (encList encUnary) :=
    computableInPolyTime_selectorIndexOrder hg (by unfold pttPairQuery; polytime) (by polytime)
  have hval (pick : α × α → α) (off n : α × α → ℕ)
      (hpick : ComputableInPolyTime pick encAA encA)
      (hoff : ComputableInPolyTime off encAA encUnary)
      (hn : ComputableInPolyTime n encAA encUnary) :
      ComputableInPolyTime
        (fun p : (α × α) × ℕ =>
          d (pick p.1, cutAnswers (pttPairOrder g r q p.1) (off p.1) (n p.1) p.2))
        (encProd encAA encUnary) encBool :=
    hd.comp ((hpick.comp (ComputableInPolyTime.fst _ _)).prod
      (computableInPolyTime_cutAnswers (hord.comp (ComputableInPolyTime.fst _ _))
        (hoff.comp (ComputableInPolyTime.fst _ _))
        (hn.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)))
  have _ := hval (fun p => p.1) (fun _ => 0) (fun p => r p.1)
    (by polytime) (by polytime) (by polytime)
  have _ := hval (fun p => p.2) (fun p => r p.1) (fun p => r p.2)
    (by polytime) (by polytime) (by polytime)
  exact ComputableInPolyTime.anyWithInput (by polytime) (by polytime)

/-- **`PSel` is closed downward under unbounded polynomial-time positive truth-table reductions**,
extending [Selman1982] (Definition 3 and Theorem 6(iii), pp. 41–44) to arbitrary injective
encodings without `Inhabited` or decoder assumptions (cf. [BuhrmanTorenvlietVanEmdeBoas1993],
Theorem 1, p. 202, for the stronger positive adaptive Turing closure). Sorting the combined queries
of two inputs `(x, y)` collapses both monotone combiners to monotone functions of the cut index
`t ≤ r x + r y`, yielding a polynomial-time Boolean selector. -/
theorem PolyTimePTTReducible.mem_PSel {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimePTTReducible encA encB A B) (hB : B ∈ PSel encB) :
    A ∈ PSel encA := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd, hmono⟩, hA⟩ := h
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  refine mem_PSel_iff_bool.2 ⟨pttSelector g r q d,
    computableInPolyTime_pttSelector hg hr hq hd, fun x y hxy => ?_⟩
  let ord := pttPairOrder g r q (x, y)
  have hch : ord.IsChain
      (fun i j => selectorCovers g (pttPairQuery r q ((x, y), i))
        (pttPairQuery r q ((x, y), j)) = true) :=
    Cslib.ForMathlib.List.isChain_insertionSort_of_total _ (fun i j => selectorCovers_total g _ _) _
  obtain ⟨k, hk, hcut⟩ := Cslib.ForMathlib.List.exists_cut_of_isChain
    (P := fun i => pttPairQuery r q ((x, y), i) ∈ B)
    (fun _ _ hcov hy => selectorCovers_mem hsel hcov hy) _ hch
  have hlen : ord.length = r x + r y :=
    length_selectorIndexOrder g (pttPairQuery r q) (fun xy => r xy.1 + r xy.2) (x, y)
  have hnodup : ord.Nodup :=
    nodup_selectorIndexOrder g (pttPairQuery r q) (fun xy => r xy.1 + r xy.2) (x, y)
  have hperm : ord.Perm (List.range (r x + r y)) :=
    perm_selectorIndexOrder g (pttPairQuery r q) (fun xy => r xy.1 + r xy.2) (x, y)
  rw [hlen] at hk
  have hansX : cutAnswers ord 0 (r x) k = truthTableAnswers (q ⁻¹' B) r x := by
    rw [cutAnswers, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun i hi => ?_
    have hilt : i < r x := List.mem_range.mp hi
    have hmem : i ∈ ord := hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    simpa [pttPairQuery, hilt] using any_take_eq_decide_of_cut
      (P := fun idx => pttPairQuery r q ((x, y), idx) ∈ B) hnodup (hlen ▸ hk) hcut hmem
  have hansY : cutAnswers ord (r x) (r y) k = truthTableAnswers (q ⁻¹' B) r y := by
    rw [cutAnswers, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < r y := List.mem_range.mp hj
    have hmem : r x + j ∈ ord := hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
    have hnot : ¬ (r x + j < r x) := by omega
    simpa [pttPairQuery, hnot] using any_take_eq_decide_of_cut
      (P := fun idx => pttPairQuery r q ((x, y), idx) ∈ B) hnodup (hlen ▸ hk) hcut hmem
  have hvalXk : d (x, cutAnswers ord 0 (r x) k) = true ↔ x ∈ A := by rw [hansX, hA x]
  have hvalYk : d (y, cutAnswers ord (r x) (r y) k) = true ↔ y ∈ A := by rw [hansY, hA y]
  have hpick := monotone_cut_selector hk
    (valX := fun t => d (x, cutAnswers ord 0 (r x) t))
    (valY := fun t => d (y, cutAnswers ord (r x) (r y) t))
    (fun hle => hmono x _ _ (cutAnswers_mono ord 0 (r x) hle))
    (fun hle => hmono y _ _ (cutAnswers_mono ord (r x) (r y) hle))
    (hxy.imp hvalXk.mpr hvalYk.mpr)
  change (if pttSelector g r q d (x, y) then _ else _) = true at hpick
  by_cases hs : pttSelector g r q d (x, y) = true
  · rw [ite_eq_left hs] at hpick ⊢
    exact hvalXk.mp hpick
  · rw [ite_eq_right hs] at hpick ⊢
    exact hvalYk.mp hpick

/-- `PSel` is closed downward under polynomial-time disjunctive truth-table reductions. -/
theorem PolyTimeDTTReducible.mem_PSel {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimeDTTReducible encA encB A B) (hB : B ∈ PSel encB) :
    A ∈ PSel encA :=
  h.polyTimePTTReducible.mem_PSel hB

/-- `PSel` is closed downward under polynomial-time conjunctive truth-table reductions. -/
theorem PolyTimeCTTReducible.mem_PSel {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimeCTTReducible encA encB A B) (hB : B ∈ PSel encB) :
    A ∈ PSel encA :=
  h.polyTimePTTReducible.mem_PSel hB

/-- If `SAT` positively truth-table reduces to a `P`-selective set, then `SAT ∈ P`. -/
theorem SAT.mem_P_of_polyTimePTTReducible_mem_PSel {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimePTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  SAT.mem_P_of_mem_PSel (hred.mem_PSel hB)

/-- **No `P`-selective set is `≤ₚₜₜᵖ`-hard for `NP` unless `P = NP`**, extending [Selman1982]
(Theorem 6(iv), pp. 43–44) to arbitrary encodings via `SAT.mem_P_of_mem_PSel` [Selman1979] and
Cook–Levin: while Theorem 6(iv) is printed for a positive truth-table complete set in `NP`, its
proof on pp. 43–44 uses only a positive truth-table reduction from `SAT` to the selective target,
which directly supports this hardness formulation (`P_eq_NP_of_mem_PSel_of_ptt`) and its encoded
Cook–Levin corollary (cf. [BuhrmanTorenvlietVanEmdeBoas1993], Corollary 7, p. 204, for positive
adaptive Turing hardness). -/
theorem P_eq_NP_of_mem_PSel_of_ptt {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimePTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_polyTimePTTReducible_mem_PSel hred hB) enc

/-- No `P`-selective set is `≤_dtt^p`-hard for `NP` unless `P = NP`. -/
theorem P_eq_NP_of_mem_PSel_of_dtt {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeDTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_ptt hred.polyTimePTTReducible hB enc

/-- No `P`-selective set is `≤_ctt^p`-hard for `NP` unless `P = NP`. -/
theorem P_eq_NP_of_mem_PSel_of_ctt {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeCTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_ptt hred.polyTimePTTReducible hB enc

end Cslib.Complexity
