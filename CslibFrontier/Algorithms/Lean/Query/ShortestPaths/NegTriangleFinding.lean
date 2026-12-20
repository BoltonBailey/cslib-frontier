/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
public import CslibFrontier.Algorithms.ShortestPaths.NegativeTriangle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# Finding negative triangles and all-pairs negative triangles in `FreeM Q` (intermediate steps)

This module formalizes only the `FreeM Q` subroutine call-count steps after Vassilevska Williams
and Williams Lemmas 4.1 and 4.2, with pure matrix slicing, edge masking, loops, and bookkeeping
uncharged. It is **not** a Word-RAM running-time reduction; the faithful Word-RAM realization with
charged data movement, in-place masking, and bit-length-aware costs remains open in `#3076`.

* **Finding from detection** (after Lemma 4.1). `Cslib.Query.findNegTri det L` finds a negative
  triangle in a tripartite graph with three parts of size `2 ^ L`, or reports that there is none,
  using a detection subroutine `det`. It halves each part, runs `det` on the `8` induced
  sub-instances, and recurses into one sub-instance on which `det` answers yes; on parts of size
  `1` it calls `det` once. If every call of `det m` with `m ≠ 0` on matrices satisfying entry
  predicates `pA`, `pB`, `pC` costs at most `τ m`, the program costs at most
  `findNegTriCost τ L = τ 1 + ∑_{l < L} 8 τ (2 ^ l)` (`cost_findNegTri_le_of_det_cost_le`).
* **All pairs on negative triangles** (after the pairs form of Lemma 4.2). Lemma 4.2 outputs a
  maximal set of negative triangles with distinct `I`–`J` pairs; the paper notes that in particular
  it determines the pairs that lie on a negative triangle, and this is the form formalized here.
  `Cslib.Query.allPairsNegTri find` decides, for every pair `(x, y)`, whether it lies on a
  negative triangle, in a graph whose parts are `Fin t × κ` (`t` blocks of size `|κ|`). For every
  triple of blocks it repeatedly calls the finding subroutine `find` on the sub-instance induced
  by the three blocks, records the pair of each triangle found and removes that edge (sets the
  `I`–`J` weight to `⊤`), until `find` reports none. Every successful call removes a new edge, so
  there are at most `t ^ 3 + (t |κ|) ^ 2` calls in total (`cost_allPairsNegTri_le_of_find_cost_le`),
  assuming `pC 0` so edge masking preserves `pC`.

Correctness assumes that the subroutine is correct under the given oracle on inputs matching the
entry predicates `pA`, `pB`, `pC`; the cost bounds hold under every oracle (given nonnegative
per-call bounds on inputs matching `pA`, `pB`, `pC`, since a skipped call costs `0`).

**What is charged.** `FreeM` charges only the subroutine calls. Building the sub-instances
(relabelling, masking removed edges), the loops over octants and block triples and the
bookkeeping of the removed edges are pure code and cost `0` in `FreeM Q`. In particular,
`NegTri.maskedBlock` constructs a fresh `|κ| × |κ|` matrix per finder call rather than mutating an
array in place; charging all work in Word-RAM is tracked in `#3076`.

`Cslib.Query.padAPNT` runs an all-pairs program on a graph padded with isolated vertices, so that
the blocking program applies to any number of vertices.

## Main definitions

* `Cslib.Query.findNegTri`: `FreeM Q` finding program using a detection subroutine (after
  Lemma 4.1).
* `Cslib.Query.findNegTriCost`: its call-cost bound `τ 1 + ∑_{l < L} 8 τ (2 ^ l)`.
* `Cslib.Query.drainBlock`, `Cslib.Query.allPairsNegTri`: `FreeM Q` all-pairs program using a
  finding subroutine (after Lemma 4.2).
* `Cslib.Query.padAPNT`: an all-pairs program on a padded graph.
* `Cslib.Query.NegTri.halves`, `Cslib.Query.NegTri.octant`:
  `Fin 2 × Fin (2 ^ L) ≃ Fin (2 ^ (L + 1))` and the `8` choices of halves.
* `Cslib.Query.NegTri.block`, `Cslib.Query.NegTri.maskedBlock`: the weights between two blocks,
  with recorded pairs removed.
* `Cslib.Query.NegTri.markPair`, `Cslib.Query.NegTri.blockTriples`: record a pair; all triples of
  blocks.

## Main results

* `Cslib.Query.isNegTriangleAnswer_findNegTri`,
  `Cslib.Query.cost_findNegTri_le_of_det_cost_le`: `FreeM Q` correctness and call-cost steps after
  Lemma 4.1 (not Word-RAM running-time bounds, `#3076`).
* `Cslib.Query.findNegTriCost_zero`, `Cslib.Query.findNegTriCost_succ`,
  `Cslib.Query.findNegTriCost_nonneg`: the recurrence `T'(2 ^ (L + 1)) = 8 T(2 ^ L) + T'(2 ^ L)`.
* `Cslib.Query.allPairsNegTri_eval`, `Cslib.Query.cost_allPairsNegTri_le_of_find_cost_le`:
  `FreeM Q` correctness and call-cost steps after the pairs form of Lemma 4.2 (not Word-RAM
  running-time bounds, `#3076`).
* `Cslib.Query.NegTri.mem_blockTriples`, `Cslib.Query.NegTri.length_blockTriples`: there are
  `t ^ 3` block triples.
* `Cslib.Query.padAPNT_eval`, `Cslib.Query.cost_padAPNT`: padding.

## References

* [Vassilevska Williams and Williams, *Subcubic Equivalences Between Path, Matrix, and Triangle
  Problems*][VassilevskaWilliamsWilliams2018], Lemma 4.1 and Lemma 4.2.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Cslib.Query

variable {Q : Type → Type} {S : Type}

/-! ### Finding a negative triangle from detection (`FreeM` step after Lemma 4.1) -/

section Finding

namespace NegTri

/-- Split `Fin (2 ^ (L + 1))` into two halves of size `2 ^ L`. -/
@[expose] def halves (L : ℕ) : Fin 2 × Fin (2 ^ L) ≃ Fin (2 ^ (L + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 2 L).symm)

/-- The `8` octants: a choice of half for each of the three parts. -/
@[expose] def octant : Fin (2 * (2 * 2)) ≃ Fin 2 × Fin 2 × Fin 2 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

end NegTri

/-- Intermediate `FreeM Q` finding program after Vassilevska Williams–Williams Lemma 4.1 (not a
Word-RAM running-time reduction; pure halving and matrix slicing are uncharged, `#3076`).
On parts of size `2 ^ (L + 1)`, run the detection subroutine `det` on all `8` sub-instances
induced by a choice of halves `(a, b, c)` of `I`, `J` and `K`, and recurse into the first one on
which it answers yes. On parts of size `1`, call `det` once. -/
@[expose] def findNegTri
    (det : (m : ℕ) → Matrix (Fin m) (Fin m) S → Matrix (Fin m) (Fin m) S →
      Matrix (Fin m) (Fin m) S → FreeM Q Bool) :
    (L : ℕ) → Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) S → Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) S →
      Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) S →
        FreeM Q (Option (Fin (2 ^ L) × Fin (2 ^ L) × Fin (2 ^ L)))
  | 0, A, B, C => do
    let b ← det (2 ^ 0) A B C
    return if b then some (0, 0, 0) else none
  | L + 1, A, B, C => do
    let h : Fin 2 → Fin (2 ^ L) → Fin (2 ^ (L + 1)) := fun a i => NegTri.halves L (a, i)
    let r ← FreeM.tabulate (2 * (2 * 2)) fun x =>
      let (a, b, c) := NegTri.octant x
      det (2 ^ L) (A.submatrix (h a) (h c)) (B.submatrix (h c) (h b)) (C.submatrix (h a) (h b))
    match (List.finRange (2 * (2 * 2))).find? r with
    | none => return none
    | some x => do
      let (a, b, c) := NegTri.octant x
      let res ← findNegTri det L (A.submatrix (h a) (h c)) (B.submatrix (h c) (h b))
        (C.submatrix (h a) (h b))
      return res.map fun (i, j, k) => (h a i, h b j, h c k)

variable {R : Type} [LinearOrderedAddCommMonoidWithTop R]

/-- Intermediate `FreeM Q` correctness step after Vassilevska Williams–Williams Lemma 4.1 (not the
Word-RAM running-time theorem, tracked in `#3076`). If `det` decides negative triangles under
`oracle` on sub-instances whose entries satisfy `pA`, `pB`, `pC`, then `findNegTri det L` finds a
negative triangle or correctly reports that there is none whenever the entries of `A`, `B`, `C`
satisfy `pA`, `pB`, `pC`. -/
theorem isNegTriangleAnswer_findNegTri (oracle : {ι : Type} → Q ι → ι)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical R) →
      Matrix (Fin m) (Fin m) (MinTropical R) → Matrix (Fin m) (Fin m) (MinTropical R) →
      FreeM Q Bool}
    {pA pB pC : MinTropical R → Prop}
    (hdet : ∀ m A B C, (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) → (∀ i j, pC (C i j)) →
      (det m A B C).eval oracle = decide (HasNegTriangle A B C)) :
    ∀ (L : ℕ) (A B C : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) (MinTropical R)),
      (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) → (∀ i j, pC (C i j)) →
      IsNegTriangleAnswer A B C ((findNegTri det L A B C).eval oracle)
  | 0, A, B, C, hA, hB, hC => by
    simp only [findNegTri, FreeM.eval_bind, FreeM.eval_pure, hdet _ A B C hA hB hC]
    split_ifs with h
    · obtain ⟨i, j, k, hijk⟩ := of_decide_eq_true h
      simpa only [IsNegTriangleAnswer, (Fin.ext (by omega) : i = 0), (Fin.ext (by omega) : j = 0),
        (Fin.ext (by omega) : k = 0)] using hijk
    · simpa only [IsNegTriangleAnswer, decide_eq_true_eq] using h
  | L + 1, A, B, C, hA, hB, hC => by
    let h (a : Fin 2) (i : Fin (2 ^ L)) := NegTri.halves L (a, i)
    have hdet_sub (a b c : Fin 2) :=
      hdet (2 ^ L) (A.submatrix (h a) (h c)) (B.submatrix (h c) (h b)) (C.submatrix (h a) (h b))
        (fun _ _ => hA _ _) (fun _ _ => hB _ _) (fun _ _ => hC _ _)
    simp only [findNegTri, FreeM.eval_bind, FreeM.eval_tabulate]
    split
    · next hnone =>
      rw [FreeM.eval_pure, IsNegTriangleAnswer]
      rintro ⟨i, j, k, hijk⟩
      obtain ⟨⟨a, i⟩, rfl⟩ := (NegTri.halves L).surjective i
      obtain ⟨⟨b, j⟩, rfl⟩ := (NegTri.halves L).surjective j
      obtain ⟨⟨c, k⟩, rfl⟩ := (NegTri.halves L).surjective k
      have hx := List.find?_eq_none.1 hnone (NegTri.octant.symm (a, b, c)) (List.mem_finRange _)
      rw [Equiv.apply_symm_apply, hdet_sub, decide_eq_true_iff] at hx
      exact hx ⟨i, j, k, hijk⟩
    · next x hx =>
      rcases hoct : NegTri.octant x with ⟨a, b, c⟩
      have hdx := List.find?_some hx
      rw [hoct, hdet_sub, decide_eq_true_iff] at hdx
      have ih := isNegTriangleAnswer_findNegTri oracle hdet L
        (A.submatrix (h a) (h c)) (B.submatrix (h c) (h b)) (C.submatrix (h a) (h b))
        (fun _ _ => hA _ _) (fun _ _ => hB _ _) (fun _ _ => hC _ _)
      rw [FreeM.eval_bind, FreeM.eval_pure]
      rcases hres : (findNegTri det L _ _ _).eval oracle with _ | ⟨i, j, k⟩ <;> rw [hres] at ih
      · exact absurd hdx ih
      · exact ih

variable {T : Type} [AddCommMonoid T] [PartialOrder T] [IsOrderedAddMonoid T]

/-- The cost bound of `findNegTri det L` from per-call bounds `τ m` for `det m`:
`τ 1 + ∑_{l < L} 8 τ (2 ^ l)`. -/
@[expose] def findNegTriCost (τ : ℕ → T) (L : ℕ) : T :=
  τ 1 + ∑ l ∈ Finset.range L, 8 • τ (2 ^ l)

omit [PartialOrder T] [IsOrderedAddMonoid T] in
theorem findNegTriCost_zero (τ : ℕ → T) : findNegTriCost τ 0 = τ 1 := by
  rw [findNegTriCost, Finset.sum_range_zero, add_zero]

omit [PartialOrder T] [IsOrderedAddMonoid T] in
theorem findNegTriCost_succ (τ : ℕ → T) (L : ℕ) :
    findNegTriCost τ (L + 1) = 8 • τ (2 ^ L) + findNegTriCost τ L := by
  rw [findNegTriCost, findNegTriCost, Finset.sum_range_succ]
  abel

theorem findNegTriCost_nonneg {τ : ℕ → T} (hτ : ∀ m, 0 ≤ τ m) (L : ℕ) : 0 ≤ findNegTriCost τ L :=
  add_nonneg (hτ 1) (Finset.sum_nonneg fun _ _ => nsmul_nonneg (hτ _) _)

/-- Intermediate `FreeM Q` call-cost step after Vassilevska Williams–Williams Lemma 4.1 (not a
Word-RAM running-time bound; pure halving and matrix slicing are uncharged, `#3076`). If every call
of `det m` with `m ≠ 0` on matrices whose entries satisfy `pA`, `pB`, `pC` costs at most `τ m`
under `oracle`, and `τ ≥ 0`, then `findNegTri det L A B C` costs at most
`τ 1 + ∑_{l < L} 8 τ (2 ^ l)` whenever the entries of `A`, `B`, `C` satisfy `pA`, `pB`, `pC`. -/
theorem cost_findNegTri_le_of_det_cost_le (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) S → Matrix (Fin m) (Fin m) S →
      Matrix (Fin m) (Fin m) S → FreeM Q Bool}
    {pA pB pC : S → Prop} {τ : ℕ → T} (hτ : ∀ m, 0 ≤ τ m)
    (hdet : ∀ m, m ≠ 0 → ∀ A B C, (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) →
      (∀ i j, pC (C i j)) → (det m A B C).cost oracle weight ≤ τ m) :
    ∀ (L : ℕ) (A B C : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) S),
      (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) → (∀ i j, pC (C i j)) →
      (findNegTri det L A B C).cost oracle weight ≤ findNegTriCost τ L
  | 0, A, B, C, hA, hB, hC => by
    simp only [findNegTri, FreeM.cost_bind, FreeM.cost_pure, add_zero, findNegTriCost_zero]
    exact hdet (2 ^ 0) (pow_ne_zero _ two_ne_zero) A B C hA hB hC
  | L + 1, A, B, C, hA, hB, hC => by
    simp only [findNegTri, FreeM.cost_bind, FreeM.cost_tabulate, findNegTriCost_succ]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_card_nsmul _ _ (τ (2 ^ L)) fun x _ => ?_).trans_eq (by simp)
      rcases NegTri.octant x with ⟨a, b, c⟩
      exact hdet (2 ^ L) (pow_ne_zero _ two_ne_zero) _ _ _
        (fun _ _ => hA _ _) (fun _ _ => hB _ _) (fun _ _ => hC _ _)
    · split
      · simpa only [FreeM.cost_pure] using findNegTriCost_nonneg hτ L
      · next x _ =>
        rcases NegTri.octant x with ⟨a, b, c⟩
        rw [FreeM.cost_bind, FreeM.cost_pure, add_zero]
        exact cost_findNegTri_le_of_det_cost_le oracle weight hτ hdet L _ _ _
          (fun _ _ => hA _ _) (fun _ _ => hB _ _) (fun _ _ => hC _ _)

end Finding

/-! ### All pairs on negative triangles by blocking (`FreeM` step after Lemma 4.2) -/

section Blocking

variable {t : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace NegTri

/-- The weights between block `a` of one part and block `b` of another. -/
@[expose] def block (A : Matrix (Fin t × κ) (Fin t × κ) S) (a b : Fin t) : Matrix κ κ S :=
  Matrix.of fun i j => A (a, i) (b, j)

/-- The weights between block `a` of `I` and block `b` of `J`, with the edges recorded in `P`
removed (set to `0`, no edge). -/
@[expose] def maskedBlock [Zero S] (C : Matrix (Fin t × κ) (Fin t × κ) S)
    (P : Fin t × κ → Fin t × κ → Bool) (a b : Fin t) : Matrix κ κ S :=
  Matrix.of fun i j => if P (a, i) (b, j) then 0 else C (a, i) (b, j)

/-- Record the pair `(x, y)`. -/
@[expose] def markPair (P : Fin t × κ → Fin t × κ → Bool) (x y : Fin t × κ) :
    Fin t × κ → Fin t × κ → Bool :=
  fun x' y' => if x' = x ∧ y' = y then true else P x' y'

/-- All triples of blocks. -/
@[expose] def blockTriples (t : ℕ) : List (Fin t × Fin t × Fin t) :=
  List.finRange t ×ˢ (List.finRange t ×ˢ List.finRange t)

theorem mem_blockTriples (a b c : Fin t) : (a, b, c) ∈ blockTriples t := by
  simp [blockTriples, List.mem_product]

theorem length_blockTriples (t : ℕ) : (blockTriples t).length = t ^ 3 := by
  simp [blockTriples, List.length_product, pow_succ, mul_assoc]

end NegTri

variable [Zero S]

/-- Repeatedly find a negative triangle in the sub-instance of the block triple `(a, b, c)` with
the recorded pairs removed, record its pair, and stop when `find` reports none, or after `fuel`
calls. -/
@[expose] def drainBlock
    (find : Matrix κ κ S → Matrix κ κ S → Matrix κ κ S → FreeM Q (Option (κ × κ × κ)))
    (A B C : Matrix (Fin t × κ) (Fin t × κ) S) (a b c : Fin t) :
    ℕ → (Fin t × κ → Fin t × κ → Bool) → FreeM Q (Fin t × κ → Fin t × κ → Bool)
  | 0, P => pure P
  | f + 1, P => do
    let r ← find (NegTri.block A a c) (NegTri.block B c b) (NegTri.maskedBlock C P a b)
    match r with
    | none => pure P
    | some (i, j, _) =>
      if P (a, i) (b, j) then pure P
      else drainBlock find A B C a b c f (NegTri.markPair P (a, i) (b, j))

/-- Intermediate `FreeM Q` all-pairs program after the pairs form of Vassilevska Williams–Williams
Lemma 4.2 (not a Word-RAM running-time reduction; block extraction, edge masking, and bookkeeping
are uncharged pure code, `#3076`). Drain every block triple in turn, with `|κ| ^ 2 + 1` calls of
fuel each; the result maps `(x, y)` to whether the pair was recorded. -/
@[expose] def allPairsNegTri
    (find : Matrix κ κ S → Matrix κ κ S → Matrix κ κ S → FreeM Q (Option (κ × κ × κ)))
    (A B C : Matrix (Fin t × κ) (Fin t × κ) S) :
    FreeM Q (Fin t × κ → Fin t × κ → Bool) :=
  (NegTri.blockTriples t).foldlM
    (fun P (a, b, c) => drainBlock find A B C a b c (Fintype.card κ ^ 2 + 1) P)
    (fun _ _ => false)

/-! #### Cost -/

section Cost

variable {T : Type} [AddCommMonoid T] [PartialOrder T] [IsOrderedAddMonoid T]

/-- The number of pairs not yet recorded. -/
private def unmarked (P : Fin t × κ → Fin t × κ → Bool) : ℕ :=
  (Finset.univ.filter fun p : (Fin t × κ) × (Fin t × κ) => P p.1 p.2 = false).card

/-- Setting one `false` entry `a` of a Boolean table `f` to `true` removes exactly `a` from its
`false` entries. Shared by `unmarked_markPair` and `blockUnmarked_markPair`. -/
private theorem card_filter_eq_false_mark {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → Bool} {a : α} (ha : f a = false) (hg : ∀ p, g p = if p = a then true else f p) :
    (Finset.univ.filter fun p => f p = false).card =
      (Finset.univ.filter fun p => g p = false).card + 1 := by
  rw [← Finset.card_erase_add_one (a := a) (by simpa using ha)]
  congr 2
  ext p
  grind

private theorem unmarked_markPair {P : Fin t × κ → Fin t × κ → Bool} {x y : Fin t × κ}
    (h : P x y = false) : unmarked P = unmarked (NegTri.markPair P x y) + 1 := by
  rw [unmarked, unmarked]
  exact card_filter_eq_false_mark (a := (x, y)) h fun _ => by simp [NegTri.markPair, Prod.ext_iff]

private theorem cost_drainBlock_le (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T)
    {find : Matrix κ κ S → Matrix κ κ S → Matrix κ κ S → FreeM Q (Option (κ × κ × κ))}
    {τ : T} (hτ : 0 ≤ τ)
    (A B C : Matrix (Fin t × κ) (Fin t × κ) S) (a b c : Fin t)
    (hfind : ∀ P, (find (NegTri.block A a c) (NegTri.block B c b)
      (NegTri.maskedBlock C P a b)).cost oracle weight ≤ τ) :
    ∀ (f : ℕ) (P : Fin t × κ → Fin t × κ → Bool),
      (drainBlock find A B C a b c f P).cost oracle weight +
          unmarked ((drainBlock find A B C a b c f P).eval oracle) • τ ≤
        τ + unmarked P • τ
  | 0, P => by
    simpa [drainBlock] using le_add_of_nonneg_left hτ
  | f + 1, P => by
    simp only [drainBlock, FreeM.cost_bind, FreeM.eval_bind]
    have hc := hfind P
    generalize (find _ _ _).eval oracle = r
    rcases r with _ | ⟨i, j, _⟩
    · simpa using add_le_add hc le_rfl
    · dsimp only
      split_ifs with hP
      · simpa using add_le_add hc le_rfl
      · rw [unmarked_markPair (P := P) (Bool.eq_false_iff.2 hP), _root_.succ_nsmul, add_assoc]
        exact (add_le_add hc (cost_drainBlock_le oracle weight hτ A B C a b c hfind f _)).trans_eq
          (by abel)

private theorem cost_foldlM_drainBlock_le (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T)
    {find : Matrix κ κ S → Matrix κ κ S → Matrix κ κ S → FreeM Q (Option (κ × κ × κ))}
    {τ : T} (hτ : 0 ≤ τ)
    (A B C : Matrix (Fin t × κ) (Fin t × κ) S)
    (hfind : ∀ a b c P, (find (NegTri.block A a c) (NegTri.block B c b)
      (NegTri.maskedBlock C P a b)).cost oracle weight ≤ τ) (f : ℕ) :
    ∀ (l : List (Fin t × Fin t × Fin t)) (P : Fin t × κ → Fin t × κ → Bool),
      (l.foldlM (fun P (a, b, c) => drainBlock find A B C a b c f P) P).cost oracle
          weight ≤ l.length • τ + unmarked P • τ
  | [], P => by
    simpa using nsmul_nonneg hτ _
  | (a, b, c) :: l, P => by
    simp only [List.foldlM_cons, FreeM.cost_bind, List.length_cons, _root_.succ_nsmul]
    have h1 := cost_drainBlock_le oracle weight hτ A B C a b c (hfind a b c) f P
    have h2 := cost_foldlM_drainBlock_le oracle weight hτ A B C hfind f l
      ((drainBlock find A B C a b c f P).eval oracle)
    exact ((add_le_add le_rfl h2).trans_eq (by abel)).trans
      ((add_le_add (le_rfl (a := l.length • τ)) h1).trans_eq (by abel))

/-- Intermediate `FreeM Q` call-cost step after the pairs form of Vassilevska Williams–Williams
Lemma 4.2 (not a Word-RAM running-time bound; block extraction, edge masking, and bookkeeping are
uncharged pure code, `#3076`). If `pC 0` holds and every call of `find` on block sub-instances
whose entries satisfy `pA`, `pB`, `pC` costs at most `τ ≥ 0` under `oracle`, then
`allPairsNegTri find A B C` costs at most `(t ^ 3 + (t |κ|) ^ 2) τ`: one unsuccessful call per
block triple and at most one successful call per pair. -/
theorem cost_allPairsNegTri_le_of_find_cost_le (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T)
    {find : Matrix κ κ S → Matrix κ κ S → Matrix κ κ S → FreeM Q (Option (κ × κ × κ))}
    {pA pB pC : S → Prop} (hpC0 : pC 0) {τ : T} (hτ : 0 ≤ τ)
    (hfind : ∀ A B C, (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) → (∀ i j, pC (C i j)) →
      (find A B C).cost oracle weight ≤ τ)
    (A B C : Matrix (Fin t × κ) (Fin t × κ) S)
    (hA : ∀ i k, pA (A i k)) (hB : ∀ k j, pB (B k j)) (hC : ∀ i j, pC (C i j)) :
    (allPairsNegTri find A B C).cost oracle weight ≤ (t ^ 3 + (t * Fintype.card κ) ^ 2) • τ := by
  refine (cost_foldlM_drainBlock_le oracle weight hτ A B C (fun a b c P =>
    hfind _ _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _) fun i j => by
      dsimp only [NegTri.maskedBlock, Matrix.of_apply]
      split_ifs
      exacts [hpC0, hC _ _]) _ _ _).trans_eq ?_
  simp [NegTri.length_blockTriples, unmarked, Fintype.card_prod, sq, add_nsmul]

end Cost

/-! #### Correctness -/

section Correctness

variable {R : Type} [LinearOrderedAddCommMonoidWithTop R]

/-- Every recorded pair lies on a negative triangle. -/
private def Sound (A B C : Matrix (Fin t × κ) (Fin t × κ) (MinTropical R))
    (P : Fin t × κ → Fin t × κ → Bool) : Prop :=
  ∀ x y, P x y = true → OnNegTriangle A B C x y

/-- Every negative triangle through the block triple `(a, b, c)` has its pair recorded. -/
private def BlockDone (A B C : Matrix (Fin t × κ) (Fin t × κ) (MinTropical R))
    (P : Fin t × κ → Fin t × κ → Bool) (a b c : Fin t) : Prop :=
  ∀ i j k, IsNegTriangle A B C (a, i) (b, j) (c, k) → P (a, i) (b, j) = true

/-- The number of pairs between blocks `a` and `b` not yet recorded. -/
private def blockUnmarked (P : Fin t × κ → Fin t × κ → Bool) (a b : Fin t) : ℕ :=
  (Finset.univ.filter fun p : κ × κ => P (a, p.1) (b, p.2) = false).card

omit [DecidableEq κ] in
private theorem blockUnmarked_le (P : Fin t × κ → Fin t × κ → Bool) (a b : Fin t) :
    blockUnmarked P a b ≤ Fintype.card κ ^ 2 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_prod, sq])

private theorem blockUnmarked_markPair {P : Fin t × κ → Fin t × κ → Bool} {a b : Fin t}
    {i j : κ} (h : P (a, i) (b, j) = false) :
    blockUnmarked P a b = blockUnmarked (NegTri.markPair P (a, i) (b, j)) a b + 1 := by
  rw [blockUnmarked, blockUnmarked]
  exact card_filter_eq_false_mark (a := (i, j)) h fun _ => by simp [NegTri.markPair, Prod.ext_iff]

private theorem drainBlock_spec (oracle : {ι : Type} → Q ι → ι)
    {find : Matrix κ κ (MinTropical R) → Matrix κ κ (MinTropical R) →
      Matrix κ κ (MinTropical R) → FreeM Q (Option (κ × κ × κ))}
    (A B C : Matrix (Fin t × κ) (Fin t × κ) (MinTropical R)) (a b c : Fin t)
    (hfind : ∀ P, IsNegTriangleAnswer (NegTri.block A a c) (NegTri.block B c b)
      (NegTri.maskedBlock C P a b)
      ((find (NegTri.block A a c) (NegTri.block B c b)
        (NegTri.maskedBlock C P a b)).eval oracle)) :
    ∀ (f : ℕ) (P : Fin t × κ → Fin t × κ → Bool), Sound A B C P → blockUnmarked P a b < f →
      Sound A B C ((drainBlock find A B C a b c f P).eval oracle) ∧
        (∀ x y, P x y = true → (drainBlock find A B C a b c f P).eval oracle x y = true) ∧
        BlockDone A B C ((drainBlock find A B C a b c f P).eval oracle) a b c
  | 0, P, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, P, hP, hf => by
    simp only [drainBlock, FreeM.eval_bind]
    have hr := hfind P
    rcases hres : (find _ _ _).eval oracle with _ | ⟨i, j, k⟩ <;> rw [hres] at hr
    · simp only [FreeM.eval_pure]
      refine ⟨hP, fun _ _ h => h, fun i j k hijk => ?_⟩
      by_contra hPij
      exact hr ⟨i, j, k,
        by simpa [IsNegTriangle, NegTri.block, NegTri.maskedBlock, hPij] using hijk⟩
    · dsimp only [IsNegTriangleAnswer] at hr
      by_cases hPij : P (a, i) (b, j) = true
      · exact absurd (by simp [NegTri.maskedBlock, hPij]) hr.ne_zero_right
      · simp only [hPij, Bool.false_eq_true, ↓reduceIte]
        have htri : IsNegTriangle A B C (a, i) (b, j) (c, k) := by
          simpa [IsNegTriangle, NegTri.block, NegTri.maskedBlock, hPij] using hr
        have hP' : Sound A B C (NegTri.markPair P (a, i) (b, j)) := fun x y hxy => by
          simp only [NegTri.markPair] at hxy
          split_ifs at hxy with h
          · exact h.1 ▸ h.2 ▸ ⟨_, htri⟩
          · exact hP x y hxy
        obtain ⟨h1, h2, h3⟩ := drainBlock_spec oracle A B C a b c hfind f _ hP'
          (Nat.lt_of_add_lt_add_right (blockUnmarked_markPair (Bool.eq_false_iff.2 hPij) ▸ hf))
        exact ⟨h1, fun x y hxy => h2 x y (by simp [NegTri.markPair, hxy]), h3⟩

private theorem foldlM_drainBlock_spec (oracle : {ι : Type} → Q ι → ι)
    {find : Matrix κ κ (MinTropical R) → Matrix κ κ (MinTropical R) →
      Matrix κ κ (MinTropical R) → FreeM Q (Option (κ × κ × κ))}
    (A B C : Matrix (Fin t × κ) (Fin t × κ) (MinTropical R))
    (hfind : ∀ a b c P, IsNegTriangleAnswer (NegTri.block A a c) (NegTri.block B c b)
      (NegTri.maskedBlock C P a b)
      ((find (NegTri.block A a c) (NegTri.block B c b)
        (NegTri.maskedBlock C P a b)).eval oracle)) :
    ∀ (l : List (Fin t × Fin t × Fin t)) (P : Fin t × κ → Fin t × κ → Bool), Sound A B C P →
      let Q' := (l.foldlM (fun P (a, b, c) => drainBlock find A B C a b c
        (Fintype.card κ ^ 2 + 1) P) P).eval oracle
      Sound A B C Q' ∧ (∀ x y, P x y = true → Q' x y = true) ∧
        ∀ a b c, (a, b, c) ∈ l → BlockDone A B C Q' a b c
  | [], P, hP => ⟨hP, fun _ _ h => h, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | (a, b, c) :: l, P, hP => by
    simp only [List.foldlM_cons, FreeM.eval_bind, List.mem_cons, Prod.mk.injEq]
    obtain ⟨h1, h2, h3⟩ := drainBlock_spec oracle A B C a b c (hfind a b c)
      (Fintype.card κ ^ 2 + 1) P hP (Nat.lt_succ_of_le (blockUnmarked_le P _ _))
    obtain ⟨g1, g2, g3⟩ := foldlM_drainBlock_spec oracle A B C hfind l _ h1
    refine ⟨g1, fun x y h => g2 x y (h2 x y h), ?_⟩
    rintro a' b' c' (⟨rfl, rfl, rfl⟩ | habc)
    · exact fun i j k hijk => g2 _ _ (h3 i j k hijk)
    · exact g3 a' b' c' habc

/-- Intermediate `FreeM Q` correctness step after the pairs form of Vassilevska Williams–Williams
Lemma 4.2 (not the Word-RAM running-time theorem, tracked in `#3076`). If `pC 0` holds and `find`
finds negative triangles under `oracle` on block sub-instances whose entries satisfy `pA`, `pB`,
`pC`, then `allPairsNegTri find A B C` maps `(x, y)` to whether the pair lies on a negative
triangle. -/
theorem allPairsNegTri_eval (oracle : {ι : Type} → Q ι → ι)
    {find : Matrix κ κ (MinTropical R) → Matrix κ κ (MinTropical R) →
      Matrix κ κ (MinTropical R) → FreeM Q (Option (κ × κ × κ))}
    {pA pB pC : MinTropical R → Prop} (hpC0 : pC 0)
    (hfind : ∀ A B C, (∀ i k, pA (A i k)) → (∀ k j, pB (B k j)) → (∀ i j, pC (C i j)) →
      IsNegTriangleAnswer A B C ((find A B C).eval oracle))
    (A B C : Matrix (Fin t × κ) (Fin t × κ) (MinTropical R))
    (hA : ∀ i k, pA (A i k)) (hB : ∀ k j, pB (B k j)) (hC : ∀ i j, pC (C i j))
    (x y : Fin t × κ) :
    (allPairsNegTri find A B C).eval oracle x y = decide (OnNegTriangle A B C x y) := by
  obtain ⟨hS, -, hD⟩ := foldlM_drainBlock_spec oracle A B C (fun a b c P =>
    hfind _ _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _) fun i j => by
      dsimp only [NegTri.maskedBlock, Matrix.of_apply]
      split_ifs
      exacts [hpC0, hC _ _]) (NegTri.blockTriples t) (fun _ _ => false) (by simp [Sound])
  rw [allPairsNegTri, Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨hS x y, fun ⟨⟨c, k⟩, hk⟩ => hD x.1 y.1 c (NegTri.mem_blockTriples _ _ _) x.2 y.2 k hk⟩

end Correctness

end Blocking

/-! ### Padding with isolated vertices -/

section Pad

variable [Zero S] {I U I₁ : Type}

/-- Run the all-pairs program `apnt` on the graph padded along `e : U ≃ I ⊕ I₁` with isolated
vertices, and read off the pairs of original vertices. -/
@[expose] def padAPNT (e : U ≃ I ⊕ I₁)
    (apnt : Matrix U U S → Matrix U U S → Matrix U U S → FreeM Q (U → U → Bool))
    (A B C : Matrix I I S) : FreeM Q (I → I → Bool) := do
  let P ← apnt (padIsolated e e A) (padIsolated e e B) (padIsolated e e C)
  return fun i j => P (e.symm (.inl i)) (e.symm (.inl j))

theorem cost_padAPNT {T : Type} [AddMonoid T] (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → T) (e : U ≃ I ⊕ I₁)
    (apnt : Matrix U U S → Matrix U U S → Matrix U U S → FreeM Q (U → U → Bool))
    (A B C : Matrix I I S) :
    (padAPNT e apnt A B C).cost oracle weight =
      (apnt (padIsolated e e A) (padIsolated e e B) (padIsolated e e C)).cost oracle weight := by
  rw [padAPNT, FreeM.cost_bind, FreeM.cost_pure, add_zero]

variable {R : Type} [LinearOrderedAddCommMonoidWithTop R] [Fintype I] [Fintype U]

/-- Padding is correct: if `apnt` decides the pairs on negative triangles of the padded graph,
`padAPNT e apnt` decides those of the original graph. -/
theorem padAPNT_eval (oracle : {ι : Type} → Q ι → ι) (e : U ≃ I ⊕ I₁)
    {apnt : Matrix U U (MinTropical R) → Matrix U U (MinTropical R) →
      Matrix U U (MinTropical R) → FreeM Q (U → U → Bool)}
    (A B C : Matrix I I (MinTropical R))
    (happnt : ∀ x y, (apnt (padIsolated e e A) (padIsolated e e B) (padIsolated e e C)).eval
      oracle x y = decide (OnNegTriangle (padIsolated e e A) (padIsolated e e B)
        (padIsolated e e C) x y)) (i j : I) :
    (padAPNT e apnt A B C).eval oracle i j = decide (OnNegTriangle A B C i j) := by
  rw [padAPNT, FreeM.eval_bind, FreeM.eval_pure, happnt]
  exact decide_eq_decide.2 (onNegTriangle_padIsolated e e e A B C i j)

end Pad

end Cslib.Query
