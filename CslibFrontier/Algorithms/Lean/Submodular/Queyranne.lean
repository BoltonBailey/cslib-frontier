/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
public import Cslib.Foundations.Control.Monad.IsMonadHom
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.PairwiseDisjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Queyranne's Algorithm for Symmetric Submodular Minimization

Queyranne's algorithm ([Queyranne1998]) finds a non-trivial subset minimizing an arbitrary
symmetric submodular set function `f : Finset V → β` (`f Xᶜ = f X` and
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B`) over a finite ground set `V` with `|V| ≥ 2`. The comparison
and ordering condition are formulated without subtraction so the algorithm and proof apply uniformly
to `ℕ`, `ℤ`, `ℚ`, `ℝ`, and any `[AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]`.

Each phase contracts the ground set into a partition of active supervertices (`blocks`), greedily
builds a Queyranne ordering maximizing `f {x} - f (A ∪ {x})` (equivalently minimizing
`f (insert x A) + f {y}` against `f (insert y A) + f {x}`), records the singleton cut `{t}` of the
last block, and merges the last two blocks `(s, t)`. By Queyranne's pendent-pair lemma
([Queyranne1998]), `f t ≤ f C` for every cut separating `s` and `t`; cuts not separating `s` and
`t` survive merging them, yielding the phase recursion across `|V| - 1` phases.

* `CslibFrontier.Algorithms.Lean.Query.Submodular.Queyranne` lifts `queyranneM` into
  `FreeM (ValueQuery V β)` and proves the `O(|V|³)` value-oracle query bound.
* Applications at the bottom of this file specialize `queyranne` to **real/ordered-monoid-weighted
  Stoer–Wagner global minimum cut** ([StoerWagner1997], covering `ℚ`, `ℝ`, `ℤ`, `ℕ`) and
  **hypergraph global minimum cut**. Note that evaluating a dense graph's `cutWeight` via the
  set-function oracle evaluates full sums on each query (unlike an incremental adjacency array);
  only value-oracle queries are charged in the query-complexity companion module.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.IsSymmetric`: `f Xᶜ = f X` for all `X`.
* `Cslib.Algorithms.Lean.Submodular.IsQOrdering`: a full Queyranne ordering of `V`.
* `Cslib.Algorithms.Lean.Submodular.QScanResult`,
  `Cslib.Algorithms.Lean.Submodular.QPendentPair`,
  `Cslib.Algorithms.Lean.Submodular.QCutResult`: named output records for scan, phase pendent
  pair, and global cut results.
* `Cslib.Algorithms.Lean.Submodular.queyranneM`,
  `Cslib.Algorithms.Lean.Submodular.queyranne`: monadic and pure Queyranne symmetric submodular
  minimization algorithms.
* `Cslib.Algorithms.Lean.Submodular.hyperCutWeight`: total weight of hyperedges crossing a cut.

## Main results

* `IsSymmetric.posimodular`: every symmetric submodular function is posimodular.
* `pendentPair_le` (**Queyranne's pendent-pair lemma**, [Queyranne1998]): if `(s, t)` are the last
  two elements of a Queyranne ordering of a symmetric submodular `f`, then `f {t} ≤ f C` for every
  cut `C` separating `s` and `t`.
* `queyranne_spec` (**Queyranne's minimization theorem**, [Queyranne1998]): `queyranne f vs` returns
  a non-trivial cut minimizing `f` over all non-trivial subsets of `V`.
* `queyranne_cutWeight_spec`, `queyranne_minCut_eq` (**real/ordered-monoid Stoer–Wagner**,
  [StoerWagner1997]): global minimum cut for symmetric nonnegative edge weights in any
  `[AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]` (`ℚ`, `ℝ`, `ℤ`, `ℕ`).
* `isSymmetric_hyperCutWeight`, `isSubmodular_hyperCutWeight`, `queyranne_hyperCutWeight_spec`:
  global minimum cut of a nonnegative weighted hypergraph.

## References

* [M. Queyranne, *Minimizing symmetric submodular functions*][Queyranne1998]
* [M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*][StoerWagner1997]
-/

public section

open Cslib (IsMonadHom)
open Cslib.WeightedCut (IsNonTrivialCut cutWeight cutWeight_compl_of_symm
  cutWeight_union_add_cutWeight_inter_le_of_nonneg minCut minCut_le_cutWeight
  exists_minCut_achiever)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Symmetry, posimodularity, and the pendent-pair lemma -/

section PendentPair

/-- A set function `f : Finset V → β` on a finite type `V` is **symmetric** if `f Xᶜ = f X` for
every subset `X : Finset V`. -/
@[expose] def IsSymmetric {V β : Type*} [DecidableEq V] [Fintype V] (f : Finset V → β) : Prop :=
  ∀ X : Finset V, f Xᶜ = f X

/-- Every symmetric submodular function is posimodular: `f (A \ B) + f (B \ A) ≤ f A + f B`. -/
theorem IsSymmetric.posimodular {V β : Type*} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [Preorder β] {f : Finset V → β}
    (hf : IsSubmodular f) (hsym : IsSymmetric f) (A B : Finset V) :
    f (A \ B) + f (B \ A) ≤ f A + f B := by
  have hu : A ∪ Bᶜ = (B \ A)ᶜ := by
    ext x; by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  simpa only [hsym B, hu, hsym (B \ A), ← Finset.sdiff_eq_inter_compl, add_comm (f (A \ B))] using
    hf A Bᶜ

/-- `IsQOrderingFrom f A l`: ordering `l` after prefix `A`, each element `x` minimizes
`f (insert y A) - f {y}` among remaining elements `y`, stated without subtraction as
`f (insert x A) + f {y} ≤ f (insert y A) + f {x}`. -/
@[expose] def IsQOrderingFrom {V β : Type*} [DecidableEq V] [Add β] [LE β]
    (f : Finset V → β) : Finset V → List V → Prop
  | _, [] => True
  | A, x :: l => (∀ y ∈ l, f (insert x A) + f {y} ≤ f (insert y A) + f {x}) ∧
      IsQOrderingFrom f (insert x A) l

/-- A full **Queyranne ordering** of the finite type `V` with respect to `f`. -/
structure IsQOrdering {V β : Type*} [DecidableEq V] [Fintype V] [Add β] [LE β]
    (f : Finset V → β) (l : List V) : Prop where
  /-- No element is listed twice. -/
  nodup : l.Nodup
  /-- Every element of `V` is listed. -/
  mem : ∀ v, v ∈ l
  /-- Every prefix minimizes marginal insertion cost minus singleton value. -/
  isQOrderingFrom : IsQOrderingFrom f ∅ l

private theorem pairLe_trans {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {v₁ s₁ v₂ s₂ v₃ s₃ : β}
    (h12 : v₁ + s₂ ≤ v₂ + s₁) (h23 : v₂ + s₃ ≤ v₃ + s₂) :
    v₁ + s₃ ≤ v₃ + s₁ :=
  le_of_add_le_add_right <|
    (by ac_rfl : (v₁ + s₃) + (v₂ + s₂) = (v₁ + s₂) + (v₂ + s₃)).trans_le <|
      (add_le_add h12 h23).trans_eq (by ac_rfl : (v₂ + s₁) + (v₃ + s₂) = (v₃ + s₁) + (v₂ + s₂))

section Inv

variable {V β : Type*} [DecidableEq V]

private def qSameSide (C A : Finset V) (x : V) : Finset V :=
  A.filter fun a => (a ∈ C ↔ x ∈ C)

private def qOtherSide (C A : Finset V) (x : V) : Finset V :=
  A.filter fun a => ¬ (a ∈ C ↔ x ∈ C)

private def QInv [Add β] [LE β] (f : Finset V → β) (C A : Finset V) (last : V)
    (R : List V) : Prop :=
  ∀ x ∈ R, ¬ (x ∈ C ↔ last ∈ C) →
    f A + f {x} ≤ f (insert x (qSameSide C A x)) + f (qOtherSide C A x)

private theorem qInv_cons [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset V → β} (hf : IsSubmodular f) (C : Finset V) {A : Finset V} {last x : V}
    {l : List V} (hx : x ∉ A) (hdisj : ∀ z ∈ l, z ∉ A)
    (hma : ∀ y ∈ l, f (insert x A) + f {y} ≤ f (insert y A) + f {x})
    (hinv : QInv f C A last (x :: l)) :
    QInv f C (insert x A) x l := fun y hy hyx => by
  have hsame : qSameSide C (insert x A) y = qSameSide C A y := by
    rw [qSameSide, Finset.filter_insert, ite_eq_right fun h => hyx h.symm]
    rfl
  have hother : qOtherSide C (insert x A) y = insert x (qOtherSide C A y) := by
    rw [qOtherSide, Finset.filter_insert, ite_eq_left fun h => hyx h.symm]
    rfl
  rw [hsame, hother]
  by_cases hxl : x ∈ C ↔ last ∈ C
  · exact pairLe_trans (hf.insert_add_le x (Finset.filter_subset _ _) hx)
      (hinv y (List.mem_cons_of_mem x hy) fun h => hyx (h.trans hxl.symm))
  · have hsameSwap : qSameSide C A y = qOtherSide C A x := Finset.filter_congr fun _ _ => by tauto
    have hotherSwap : qOtherSide C A y = qSameSide C A x := Finset.filter_congr fun _ _ => by tauto
    rw [hsameSwap, hotherSwap, add_comm (f (insert y _))]
    exact (hma y hy).trans (pairLe_trans
      (hf.insert_add_le y (Finset.filter_subset _ _) (hdisj y hy)) (hinv x List.mem_cons_self hxl))

private theorem qInv_append [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset V → β} (hf : IsSubmodular f) (C : Finset V) :
    ∀ (p : List V) {A : Finset V} {last : V} {R : List V},
      (∀ z ∈ p ++ R, z ∉ A) → (p ++ R).Nodup → IsQOrderingFrom f A (p ++ R) →
      QInv f C A last (p ++ R) →
      QInv f C (p.toFinset ∪ A) (p.getLastD last) R
  | [], _, _, _, _, _, _, hinv => by simpa using hinv
  | x :: p, A, last, R, hdisj, hnd, hord, hinv => by
    rw [List.cons_append] at hdisj hnd hord hinv
    have hstep := qInv_cons hf C (hdisj x List.mem_cons_self)
      (fun z hz => hdisj z (List.mem_cons_of_mem x hz)) hord.1 hinv
    have hdisj' : ∀ z ∈ p ++ R, z ∉ insert x A := fun z hz hzx =>
      (Finset.mem_insert.mp hzx).elim (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz))
        (hdisj z (List.mem_cons_of_mem x hz))
    have h := qInv_append hf C p hdisj' (List.nodup_cons.mp hnd).2 hord.2 hstep
    simpa only [List.getLastD_cons, Finset.union_insert, Finset.insert_union,
      List.toFinset_cons] using h

end Inv

/-- **Queyranne's pendent-pair lemma** ([Queyranne1998]): if `(s, t)` are the last two elements of
a Queyranne ordering of a symmetric submodular function `f`, then `f {t} ≤ f C` for every cut `C`
separating `s` and `t`. -/
theorem pendentPair_le {V β : Type*} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset V → β} (hf : IsSubmodular f) (hsym : IsSymmetric f)
    {p : List V} {s t : V} (hl : IsQOrdering f (p ++ [s, t])) {C : Finset V}
    (hsep : s ∈ C ↔ t ∉ C) :
    f {t} ≤ f C := by
  have hinv := qInv_append hf C (p ++ [s]) (A := ∅) (last := t) (R := [t])
    (fun _ _ => Finset.notMem_empty _)
    (by simpa [List.append_assoc] using hl.nodup)
    (by simpa [List.append_assoc] using hl.isQOrderingFrom)
    (fun _ _ _ => by simp [qSameSide, qOtherSide, add_comm])
  rw [List.getLastD_concat, Finset.union_empty] at hinv
  have htA : t ∉ p ++ [s] := fun ht =>
    (List.nodup_append.mp (by simpa [List.append_assoc] using hl.nodup)).2.2
      t ht t List.mem_cons_self rfl
  have hAt : (p ++ [s]).toFinset = {t}ᶜ := by
    ext a
    simp only [List.mem_toFinset, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun ha hat => htA (hat ▸ ha), fun hat => by simpa [hat] using hl.mem a⟩
  have hkey := hinv t List.mem_cons_self (by tauto)
  rw [hAt, hsym {t}] at hkey
  have hs : insert t (qSameSide C {t}ᶜ t) = if t ∈ C then C else Cᶜ := by
    ext a; by_cases hat : a = t <;> split_ifs with htC <;> simp [qSameSide, hat, htC]
  have ho : qOtherSide C {t}ᶜ t = if t ∈ C then Cᶜ else C := by
    ext a; by_cases hat : a = t <;> split_ifs with htC <;> simp [qOtherSide, hat, htC]
  rw [hs, ho] at hkey
  split_ifs at hkey <;> rw [hsym C] at hkey <;>
    exact not_lt.mp fun h => (add_lt_add h h).not_ge hkey

end PendentPair

/-! ## Monadic and pure Queyranne minimization algorithms -/

section Algorithm

/-- Remove the first pair whose block equals `p`. -/
@[expose] def eraseBlock {V β : Type} [DecidableEq V] (p : Finset V) :
    List (Finset V × β) → List (Finset V × β)
  | [] => []
  | (b, sb) :: cs => if b = p then cs else (b, sb) :: eraseBlock p cs

/-- Precompute `ask b` for every active block `b ∈ bs`. -/
@[expose] def qSingletonsM {m : Type → Type*} [Monad m] {V β : Type}
    (ask : Finset V → m β) : List (Finset V) → m (List (Finset V × β))
  | [] => pure []
  | b :: bs => do
    let v ← ask b
    let rest ← qSingletonsM ask bs
    pure ((b, v) :: rest)

/-- Output of one scan round choosing the next block in a Queyranne ordering. -/
@[ext]
structure QScanResult (V β : Type) where
  /-- Selected candidate block minimizing marginal value `f (A ∪ best) - f best`. -/
  best : Finset V
  /-- Precomputed singleton query value `f best`. -/
  bestVal : β
  /-- Queried union value `f (A ∪ best)`. -/
  unionVal : β

instance {V β : Type} [DecidableEq V] [DecidableEq β] : DecidableEq (QScanResult V β) :=
  fun a b =>
    match decEq a.best b.best, decEq a.bestVal b.bestVal, decEq a.unionVal b.unionVal with
    | .isTrue hb, .isTrue hbv, .isTrue huv => .isTrue (QScanResult.ext hb hbv huv)
    | .isFalse hb, _, _ => .isFalse (fun h => hb (congrArg QScanResult.best h))
    | _, .isFalse hbv, _ => .isFalse (fun h => hbv (congrArg QScanResult.bestVal h))
    | _, _, .isFalse huv => .isFalse (fun h => huv (congrArg QScanResult.unionVal h))

/-- Pendent pair `(fst, snd)` returned by one ordering phase together with `f snd`. -/
@[ext]
structure QPendentPair (V β : Type) where
  /-- Penultimate block of the phase's Queyranne ordering. -/
  fst : Finset V
  /-- Last block of the phase's Queyranne ordering. -/
  snd : Finset V
  /-- Singleton query value `f snd` of the last block. -/
  sndVal : β

instance {V β : Type} [DecidableEq V] [DecidableEq β] : DecidableEq (QPendentPair V β) :=
  fun a b =>
    match decEq a.fst b.fst, decEq a.snd b.snd, decEq a.sndVal b.sndVal with
    | .isTrue hf, .isTrue hs, .isTrue hsv => .isTrue (QPendentPair.ext hf hs hsv)
    | .isFalse hf, _, _ => .isFalse (fun h => hf (congrArg QPendentPair.fst h))
    | _, .isFalse hs, _ => .isFalse (fun h => hs (congrArg QPendentPair.snd h))
    | _, _, .isFalse hsv => .isFalse (fun h => hsv (congrArg QPendentPair.sndVal h))

/-- Cut and objective value returned by Queyranne's algorithm. -/
@[ext]
structure QCutResult (V β : Type) where
  /-- Selected vertex subset. -/
  cut : Finset V
  /-- Value `f cut` achieved on the selected subset. -/
  val : β

instance {V β : Type} [DecidableEq V] [DecidableEq β] : DecidableEq (QCutResult V β) :=
  fun a b =>
    match decEq a.cut b.cut, decEq a.val b.val with
    | .isTrue hc, .isTrue hv => .isTrue (QCutResult.ext hc hv)
    | .isFalse hc, _ => .isFalse (fun h => hc (congrArg QCutResult.cut h))
    | _, .isFalse hv => .isFalse (fun h => hv (congrArg QCutResult.val h))

/-- Scan candidates `cs` left-to-right, minimizing `f (A ∪ b) - f b` (without subtraction) and
breaking ties toward earlier candidates. -/
@[expose] def qScanM {m : Type → Type*} [Monad m] {V β : Type} [DecidableEq V]
    [Add β] [LT β] [DecidableLT β]
    (ask : Finset V → m β) (A : Finset V) (best : Finset V) (sBest vBest : β) :
    List (Finset V × β) → m (QScanResult V β)
  | [] => pure ⟨best, sBest, vBest⟩
  | (b, sb) :: cs => do
    let vb ← ask (A ∪ b)
    if vb + sBest < vBest + sb then
      qScanM ask A b sb vb cs
    else
      qScanM ask A best sBest vBest cs

/-- Extend the Queyranne ordering for `k` remaining selection rounds, returning the last two blocks
`(prev, t)` and the singleton value `f t`. When only one candidate `(t, st)` remains (`cs = []`),
no query is performed. -/
@[expose] def qSearchStepsM {m : Type → Type*} [Monad m] {V β : Type} [DecidableEq V]
    [Add β] [LT β] [DecidableLT β] (ask : Finset V → m β) :
    ℕ → Finset V → Finset V → Finset V × β → List (Finset V × β) → m (QPendentPair V β)
  | 0, _, prev, (t, st), _ => pure ⟨prev, t, st⟩
  | _ + 1, _, prev, (t, st), [] => pure ⟨prev, t, st⟩
  | k + 1, A, prev, c₀, c₁ :: cs => do
    let v₀ ← ask (A ∪ c₀.1)
    let scan ← qScanM ask A c₀.1 c₀.2 v₀ (c₁ :: cs)
    match eraseBlock scan.best (c₀ :: c₁ :: cs) with
    | [] => pure ⟨prev, c₀.1, c₀.2⟩
    | d₀ :: ds => qSearchStepsM ask k (A ∪ scan.best) scan.best d₀ ds

/-- Compute the pendent pair and last singleton value for active blocks `b₀ :: b₁ :: bs`. -/
@[expose] def qSearchM {m : Type → Type*} [Monad m] {V β : Type} [DecidableEq V]
    [Add β] [LT β] [DecidableLT β] (ask : Finset V → m β)
    (b₀ b₁ : Finset V) (bs : List (Finset V)) : m (QPendentPair V β) := do
  let cands ← qSingletonsM ask (b₁ :: bs)
  match cands with
  | [] => do
    let v ← ask b₁
    pure ⟨b₀, b₁, v⟩
  | c₀ :: cs => qSearchStepsM ask bs.length b₀ b₀ c₀ cs

/-- Contract blocks `s` and `t` into `s ∪ t` in the active partition list. -/
@[expose] def mergeBlocks {V : Type*} [DecidableEq V]
    (s t : Finset V) (blocks : List (Finset V)) : List (Finset V) :=
  (s ∪ t) :: ((blocks.erase s).erase t)

/-- Execute `steps + 1` contraction phases of Queyranne's algorithm on `blocks`, returning a
non-trivial cut minimizing `f` together with its value. -/
@[expose] def queyranneRecM {m : Type → Type*} [Monad m] {V β : Type} [DecidableEq V]
    [Add β] [LT β] [DecidableLT β] (ask : Finset V → m β) :
    ℕ → List (Finset V) → m (QCutResult V β)
  | 0, _ :: b₁ :: _ => do
    let v₁ ← ask b₁
    pure ⟨b₁, v₁⟩
  | steps + 1, b₀ :: b₁ :: bs => do
    let pair ← qSearchM ask b₀ b₁ bs
    let recRes ← queyranneRecM ask steps (mergeBlocks pair.fst pair.snd (b₀ :: b₁ :: bs))
    if recRes.val < pair.sndVal then pure recRes else pure ⟨pair.snd, pair.sndVal⟩
  | _, _ => do
    let v ← ask ∅
    pure ⟨∅, v⟩

/-- Monadic Queyranne algorithm ([Queyranne1998]) on ground list `vs`, deduplicating `vs` via
`List.eraseDups` and contracting through `|vs.eraseDups| - 1` phases. -/
@[expose] def queyranneM {m : Type → Type*} [Monad m] {V β : Type} [DecidableEq V]
    [Add β] [LT β] [DecidableLT β] (ask : Finset V → m β) (vs : List V) :
    m (QCutResult V β) :=
  let u := vs.eraseDups
  queyranneRecM ask (u.length - 2) (u.map ({·}))

/-- Pure executable Queyranne algorithm ([Queyranne1998]) minimizing a symmetric submodular
function `f : Finset V → β` over `vs : List V`. -/
@[expose] def queyranne {V β : Type} [DecidableEq V] [Add β] [LT β] [DecidableLT β]
    (f : Finset V → β) (vs : List V) : QCutResult V β :=
  Id.run (queyranneM (m := Id) (fun S => pure (f S)) vs)

end Algorithm

/-! ## Monad homomorphism naturality bridges -/

section Bridges

variable {V β : Type} {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n]

private theorem map_qSingletonsM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (bs : List (Finset V)) :
    φ (qSingletonsM ask bs) = qSingletonsM (fun S => φ (ask S)) bs := by
  induction bs with
  | nil => exact hφ.map_pure _
  | cons b bs ih => simp only [qSingletonsM, hφ.map_bind, hφ.map_pure, ih]

private theorem map_qScanM [DecidableEq V] [Add β] [LT β] [DecidableLT β]
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (A best : Finset V) (sBest vBest : β) (cs : List (Finset V × β)) :
    φ (qScanM ask A best sBest vBest cs) =
      qScanM (fun S => φ (ask S)) A best sBest vBest cs := by
  induction cs generalizing best sBest vBest with
  | nil => exact hφ.map_pure _
  | cons c cs ih =>
    simp only [qScanM, hφ.map_bind]
    congr 1 with vb : 1
    split_ifs <;> exact ih _ _ _

variable [DecidableEq V] [Add β] [LT β] [DecidableLT β]

private theorem map_qSearchStepsM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (k : ℕ) (A prev : Finset V) (c₀ : Finset V × β)
    (cs : List (Finset V × β)) :
    φ (qSearchStepsM ask k A prev c₀ cs) =
      qSearchStepsM (fun S => φ (ask S)) k A prev c₀ cs := by
  induction k generalizing A prev c₀ cs with
  | zero => exact hφ.map_pure _
  | succ k ih =>
    cases cs with
    | nil => exact hφ.map_pure _
    | cons c₁ cs' =>
      simp only [qSearchStepsM, hφ.map_bind, map_qScanM hφ]
      congr 1 with v₀ : 1
      congr 1 with res : 1
      cases eraseBlock res.best (c₀ :: c₁ :: cs') with
      | nil => exact hφ.map_pure _
      | cons d₀ ds => exact ih _ _ _ _

private theorem map_qSearchM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    φ (qSearchM ask b₀ b₁ bs) = qSearchM (fun S => φ (ask S)) b₀ b₁ bs := by
  simp only [qSearchM, hφ.map_bind, map_qSingletonsM hφ]
  congr 1 with cands : 1
  cases cands with
  | nil => simp only [hφ.map_bind, hφ.map_pure]
  | cons c₀ cs => exact map_qSearchStepsM hφ _ _ _ _ _ _

private theorem map_queyranneRecM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (steps : ℕ) (blocks : List (Finset V)) :
    φ (queyranneRecM ask steps blocks) =
      queyranneRecM (fun S => φ (ask S)) steps blocks := by
  induction steps generalizing blocks with
  | zero =>
    rcases blocks with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [queyranneRecM, hφ.map_bind, hφ.map_pure]
  | succ steps ih =>
    rcases blocks with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      simp only [queyranneRecM, hφ.map_bind, hφ.map_pure, map_qSearchM hφ]
    congr 1 with p : 1
    simp only [ih]
    congr 1 with q : 1
    split_ifs <;> exact hφ.map_pure _

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_queyranneM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m β) (vs : List V) :
    φ (queyranneM ask vs) = queyranneM (fun S => φ (ask S)) vs :=
  map_queyranneRecM hφ ask (vs.eraseDups.length - 2) (vs.eraseDups.map ({·}))

end Bridges

/-! ## Correctness of Queyranne's algorithm -/

section Correctness

private structure BlockPart {V : Type} [DecidableEq V] [Fintype V]
    (blocks : List (Finset V)) : Prop where
  nonempty : ∀ b ∈ blocks, b.Nonempty
  disjoint : blocks.Pairwise Disjoint
  cover : blocks.toFinset.biUnion id = Finset.univ

private theorem blockPart_nodup {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) : blocks.Nodup :=
  hp.disjoint.nodup_of_notMem_bot fun h => (hp.nonempty ∅ h).ne_empty rfl

private theorem BlockPart.exists_mem {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) (v : V) : ∃ b ∈ blocks, v ∈ b := by
  have hv : v ∈ blocks.toFinset.biUnion id := hp.cover ▸ Finset.mem_univ v
  simpa using hv

private theorem BlockPart.eq_of_mem {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) {a b : Finset V} {v : V}
    (ha : a ∈ blocks) (hb : b ∈ blocks) (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  by_contra hne
  exact Finset.disjoint_left.mp (hp.disjoint.forall ha hb hne) hva hvb

private theorem blockPart_singletons {V : Type} [DecidableEq V] [Fintype V]
    {u : List V} (hnd : u.Nodup) (hmem : ∀ v, v ∈ u) :
    BlockPart (u.map ({·})) :=
  ⟨fun _ hb => let ⟨v, _, hv⟩ := List.mem_map.mp hb; hv ▸ Finset.singleton_nonempty v,
    List.pairwise_map.mpr (hnd.imp fun hab => Finset.disjoint_singleton.mpr hab),
    Finset.eq_univ_of_forall fun v => Finset.mem_biUnion.mpr
      ⟨{v}, List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hmem v, rfl⟩), Finset.mem_singleton_self v⟩⟩

/-- Contracting two blocks present in a list of pairwise disjoint nonempty blocks preserves
nonemptiness and pairwise disjointness. -/
theorem mergeBlocks_nonempty_disjoint {V : Type*} [DecidableEq V]
    {blocks : List (Finset V)} (hne : ∀ b ∈ blocks, b.Nonempty) (hdisj : blocks.Pairwise Disjoint)
    {s t : Finset V} (hs : s ∈ blocks) (ht : t ∈ blocks) :
    (∀ b ∈ mergeBlocks s t blocks, b.Nonempty) ∧ (mergeBlocks s t blocks).Pairwise Disjoint := by
  have hnd := hdisj.nodup_of_notMem_bot fun h => (hne ∅ h).ne_empty rfl
  have hsub : ∀ b ∈ (blocks.erase s).erase t, b ∈ blocks ∧ b ≠ s ∧ b ≠ t := fun b hb => by
    rw [(hnd.erase s).mem_erase_iff, hnd.mem_erase_iff] at hb
    exact ⟨hb.2.2, hb.2.1, hb.1⟩
  refine ⟨fun b hb => (List.mem_cons.mp hb).elim
      (fun h => h ▸ (hne s hs).mono Finset.subset_union_left) (fun hb' => hne b (hsub b hb').1),
    List.pairwise_cons.mpr ⟨fun b hb => ?_,
      (hdisj.sublist List.erase_sublist).sublist List.erase_sublist⟩⟩
  obtain ⟨hb0, hbs, hbt⟩ := hsub b hb
  exact Finset.disjoint_union_left.mpr ⟨hdisj.forall hs hb0 hbs.symm, hdisj.forall ht hb0 hbt.symm⟩

private theorem blockPart_mergeBlocks {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks)
    {s t : Finset V} (hs : s ∈ blocks) (ht : t ∈ blocks) :
    BlockPart (mergeBlocks s t blocks) := by
  obtain ⟨h1, h2⟩ := mergeBlocks_nonempty_disjoint hp.nonempty hp.disjoint hs ht
  refine ⟨h1, h2, Finset.eq_univ_of_forall fun v => ?_⟩
  obtain ⟨b, hb, hvb⟩ := hp.exists_mem v
  rw [Finset.mem_biUnion]
  by_cases hbs : b = s
  · exact ⟨s ∪ t, by simp [mergeBlocks], Finset.mem_union_left _ (hbs ▸ hvb)⟩
  · by_cases hbt : b = t
    · exact ⟨s ∪ t, by simp [mergeBlocks], Finset.mem_union_right _ (hbt ▸ hvb)⟩
    · exact ⟨b, List.mem_toFinset.mpr (List.mem_cons_of_mem _
        ((List.mem_erase_of_ne hbt).mpr ((List.mem_erase_of_ne hbs).mpr hb))), hvb⟩

/-- Contracting two distinct blocks present in `blocks` reduces the list length by `1`. -/
theorem length_mergeBlocks {V : Type*} [DecidableEq V]
    {blocks : List (Finset V)} {s t : Finset V} (hs : s ∈ blocks) (ht : t ∈ blocks)
    (hst : s ≠ t) :
    (mergeBlocks s t blocks).length + 1 = blocks.length := by
  have ht' : t ∈ blocks.erase s := (List.mem_erase_of_ne hst.symm).mpr ht
  have hpos := List.length_pos_of_mem ht'
  rw [List.length_erase_of_mem hs] at hpos
  simp only [mergeBlocks, List.length_cons, List.length_erase_of_mem ht',
    List.length_erase_of_mem hs]
  omega

private theorem block_isNonTrivialCut {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) (hlen : 2 ≤ blocks.length)
    {t : Finset V} (ht : t ∈ blocks) : IsNonTrivialCut t := by
  refine ⟨hp.nonempty t ht, fun htu => ?_⟩
  have hcard : 1 < blocks.toFinset.card :=
    (List.toFinset_card_of_nodup (blockPart_nodup hp)).symm ▸ Nat.lt_of_lt_of_le Nat.one_lt_two hlen
  obtain ⟨b, hb, hbt⟩ := Finset.exists_mem_ne hcard t
  obtain ⟨x, hx⟩ := hp.nonempty b (List.mem_toFinset.mp hb)
  exact Finset.disjoint_left.mp (hp.disjoint.forall (List.mem_toFinset.mp hb) ht hbt) hx
    (htu ▸ Finset.mem_univ x)

private def RespectsBlocks {V : Type} (blocks : List (Finset V)) (C : Finset V) : Prop :=
  ∀ b ∈ blocks, b ⊆ C ∨ Disjoint b C

private theorem respectsBlocks_singletons {V : Type} (u : List V)
    (C : Finset V) : RespectsBlocks (u.map ({·})) C := fun _ hb => by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
  by_cases hv : v ∈ C
  · exact .inl (Finset.singleton_subset_iff.mpr hv)
  · exact .inr (Finset.disjoint_singleton_left.mpr hv)

private theorem respectsBlocks_mergeBlocks {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) {s t : Finset V}
    (hs : s ∈ blocks) (ht : t ∈ blocks) {C : Finset V}
    (hC : RespectsBlocks blocks C) (hsame : ¬ (s ⊆ C ↔ ¬ t ⊆ C)) :
    RespectsBlocks (mergeBlocks s t blocks) C := fun b hb => by
  have hnd : ∀ {a}, a ∈ blocks → Disjoint a C → ¬ a ⊆ C := fun ha hD hsub =>
    let ⟨x, hx⟩ := hp.nonempty _ ha; Finset.disjoint_left.mp hD hx (hsub hx)
  rcases List.mem_cons.mp hb with rfl | hb'
  · rcases hC s hs with hsC | hsD <;> rcases hC t ht with htC | htD
    · exact .inl (Finset.union_subset hsC htC)
    · exact (hsame ⟨fun _ => hnd ht htD, fun _ => hsC⟩).elim
    · exact (hsame ⟨fun h => (hnd hs hsD h).elim, fun h => (h htC).elim⟩).elim
    · exact .inr (Finset.disjoint_union_left.mpr ⟨hsD, htD⟩)
  · exact hC b (List.mem_of_mem_erase (List.mem_of_mem_erase hb'))

private def blockUnion {V : Type} [DecidableEq V] (blocks : List (Finset V))
    (S : Finset {b : Finset V // b ∈ blocks.toFinset}) : Finset V :=
  S.biUnion Subtype.val

private theorem blockUnion_union {V : Type} [DecidableEq V] (blocks : List (Finset V))
    (S T : Finset {b : Finset V // b ∈ blocks.toFinset}) :
    blockUnion blocks (S ∪ T) = blockUnion blocks S ∪ blockUnion blocks T :=
  Finset.union_biUnion

private theorem blockUnion_inter {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks)
    (S T : Finset {b : Finset V // b ∈ blocks.toFinset}) :
    blockUnion blocks (S ∩ T) = blockUnion blocks S ∩ blockUnion blocks T := by
  ext v
  simp only [blockUnion, Finset.mem_biUnion, Finset.mem_inter]
  refine ⟨fun ⟨a, ⟨hS, hT⟩, hv⟩ => ⟨⟨a, hS, hv⟩, ⟨a, hT, hv⟩⟩,
    fun ⟨⟨a, hS, hva⟩, ⟨b, hT, hvb⟩⟩ => ?_⟩
  obtain rfl := Subtype.ext (hp.eq_of_mem (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp b.property) hva hvb)
  exact ⟨a, ⟨hS, hT⟩, hva⟩

private theorem blockUnion_compl {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks)
    (S : Finset {b : Finset V // b ∈ blocks.toFinset}) :
    blockUnion blocks Sᶜ = (blockUnion blocks S)ᶜ := by
  ext v
  simp only [blockUnion, Finset.mem_compl, Finset.mem_biUnion, not_exists, not_and]
  obtain ⟨b, hb, hvb⟩ := hp.exists_mem v
  exact ⟨fun ⟨a, haS, hva⟩ c hcS hvc => haS <|
      (Subtype.ext (hp.eq_of_mem (List.mem_toFinset.mp a.property)
        (List.mem_toFinset.mp c.property) hva hvc)) ▸ hcS,
    fun h => ⟨⟨b, List.mem_toFinset.mpr hb⟩, fun hbS => h _ hbS hvb, hvb⟩⟩

@[simp] private theorem blockUnion_singleton {V : Type} [DecidableEq V] (blocks : List (Finset V))
    (b : {b : Finset V // b ∈ blocks.toFinset}) :
    blockUnion blocks {b} = b.val := by
  simp [blockUnion]

@[simp] private theorem blockUnion_insert {V : Type} [DecidableEq V] (blocks : List (Finset V))
    (b : {b : Finset V // b ∈ blocks.toFinset})
    (S : Finset {b : Finset V // b ∈ blocks.toFinset}) :
    blockUnion blocks (insert b S) = blockUnion blocks S ∪ b.val := by
  rw [Finset.insert_eq, blockUnion_union, blockUnion_singleton, Finset.union_comm]

private theorem isSubmodular_blockUnion {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [Preorder β] {f : Finset V → β} (hf : IsSubmodular f)
    {blocks : List (Finset V)} (hp : BlockPart blocks) :
    IsSubmodular (fun S => f (blockUnion blocks S)) := fun A B => by
  simpa only [blockUnion_union, blockUnion_inter hp] using
    hf (blockUnion blocks A) (blockUnion blocks B)

private theorem isSymmetric_blockUnion {V β : Type} [DecidableEq V] [Fintype V]
    {f : Finset V → β} (hsym : IsSymmetric f) {blocks : List (Finset V)} (hp : BlockPart blocks) :
    IsSymmetric (fun S => f (blockUnion blocks S)) := fun X => by
  simpa only [blockUnion_compl hp] using hsym (blockUnion blocks X)

private theorem blockUnion_filter_subset {V : Type} [DecidableEq V] [Fintype V]
    {blocks : List (Finset V)} (hp : BlockPart blocks) {C : Finset V}
    (hC : RespectsBlocks blocks C) :
    blockUnion blocks (Finset.univ.filter fun b => b.val ⊆ C) = C := by
  ext v
  simp only [blockUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.exists]
  refine ⟨fun ⟨_, _, hbC, hvb⟩ => hbC hvb, fun hvC => ?_⟩
  obtain ⟨b, hb, hvb⟩ := hp.exists_mem v
  exact ⟨b, List.mem_toFinset.mpr hb,
    (hC b hb).resolve_right fun hD => Finset.disjoint_left.mp hD hvb hvC, hvb⟩

/-! ### Pure `Id.run` specifications for scan, search, and recursion -/

private theorem idRun_qSingletons {V β : Type} (f : Finset V → β) (bs : List (Finset V)) :
    Id.run (qSingletonsM (m := Id) (fun S => pure (f S)) bs) = bs.map fun b => (b, f b) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg ((b, f b) :: ·) ih

/-- When candidate keys are duplicate-free, `eraseBlock p cs` keeps exactly the entries of `cs`
whose block differs from `p`. -/
theorem mem_eraseBlock_iff {V β : Type} [DecidableEq V] {p : Finset V} :
    ∀ {cs : List (Finset V × β)}, (cs.map Prod.fst).Nodup →
      ∀ {c : Finset V × β}, c ∈ eraseBlock p cs ↔ c ∈ cs ∧ c.1 ≠ p
  | [], _, _ => by simp [eraseBlock]
  | (b, sb) :: cs, hnd, (x, sx) => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [eraseBlock]
    split_ifs with hbp
    · subst hbp
      exact ⟨fun hx => ⟨List.mem_cons_of_mem _ hx,
          fun h => hnd.1 (List.mem_map.mpr ⟨(x, sx), hx, h⟩)⟩,
        fun ⟨hx, hne⟩ => (List.mem_cons.mp hx).resolve_left fun h => hne (congrArg Prod.fst h)⟩
    · simp only [List.mem_cons, mem_eraseBlock_iff hnd.2]
      exact ⟨fun h => h.elim (fun h => ⟨.inl h, (Prod.mk.inj h).1 ▸ hbp⟩)
          (fun ⟨hx, hne⟩ => ⟨.inr hx, hne⟩),
        fun ⟨hx, hne⟩ => hx.imp id fun h => ⟨h, hne⟩⟩

private theorem eraseBlock_eq_eraseP {V β : Type} [DecidableEq V] (p : Finset V)
    (cs : List (Finset V × β)) :
    eraseBlock p cs = cs.eraseP (fun c => decide (c.1 = p)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [eraseBlock, List.eraseP_cons, ih]

/-- Erasing a block present in `cs` reduces its length by `1`. -/
theorem length_eraseBlock {V β : Type} [DecidableEq V] {p : Finset V}
    {cs : List (Finset V × β)} (h : ∃ sb, (p, sb) ∈ cs) :
    (eraseBlock p cs).length + 1 = cs.length := by
  obtain ⟨sb, hmem⟩ := h
  rw [eraseBlock_eq_eraseP, List.length_eraseP_of_mem hmem (by simp)]
  exact Nat.sub_add_cancel (List.length_pos_of_mem hmem)

/-- `eraseBlock` preserves duplicate-freeness of candidate blocks. -/
theorem nodup_fst_eraseBlock {V β : Type} [DecidableEq V] (p : Finset V)
    {cs : List (Finset V × β)} (hnd : (cs.map Prod.fst).Nodup) :
    ((eraseBlock p cs).map Prod.fst).Nodup :=
  eraseBlock_eq_eraseP p cs ▸ (List.eraseP_sublist.map Prod.fst).nodup hnd

private theorem qScan_spec {V β : Type} [DecidableEq V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β] (f : Finset V → β)
    (A : Finset V) :
    ∀ (cs : List (Finset V × β)) (best : Finset V) (sBest vBest : β),
      (∀ c ∈ cs, c.2 = f c.1) → sBest = f best → vBest = f (A ∪ best) →
      let res := Id.run (qScanM (m := Id) (fun S => pure (f S)) A best sBest vBest cs)
      (res.best, res.bestVal) ∈ (best, sBest) :: cs ∧ res.bestVal = f res.best ∧
        res.unionVal = f (A ∪ res.best) ∧
        ∀ c ∈ (best, sBest) :: cs, res.unionVal + c.2 ≤ f (A ∪ c.1) + res.bestVal
  | [], best, sBest, vBest, _, hsb, hvb =>
    ⟨List.mem_cons_self, hsb, hvb, fun _ hc => (List.mem_singleton.mp hc) ▸ hvb ▸ le_rfl⟩
  | (b, sb) :: cs, best, sBest, vBest, hcs, hsb, hvb => by
    have hsb_b : sb = f b := hcs (b, sb) List.mem_cons_self
    have hcs' : ∀ c ∈ cs, c.2 = f c.1 := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    have hrun : Id.run (qScanM (m := Id) (fun S => pure (f S)) A best sBest vBest ((b, sb) :: cs)) =
        if f (A ∪ b) + sBest < vBest + sb then
          Id.run (qScanM (m := Id) (fun S => pure (f S)) A b sb (f (A ∪ b)) cs)
        else Id.run (qScanM (m := Id) (fun S => pure (f S)) A best sBest vBest cs) := rfl
    dsimp only
    rw [hrun]
    split_ifs with hlt
    · have ih := qScan_spec f A cs b sb (f (A ∪ b)) hcs' hsb_b rfl
      refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ih.2.2.1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact pairLe_trans (ih.2.2.2 (b, sb) List.mem_cons_self) (le_of_lt (hvb ▸ hlt))
      · exact ih.2.2.2 c hc'
    · have ih := qScan_spec f A cs best sBest vBest hcs' hsb hvb
      refine ⟨(List.mem_cons.mp ih.1).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
        ih.2.1, ih.2.2.1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ih.2.2.2 (best, sBest) List.mem_cons_self
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · exact pairLe_trans (ih.2.2.2 (best, sBest) List.mem_cons_self) (hvb ▸ le_of_not_gt hlt)
        · exact ih.2.2.2 c (List.mem_cons_of_mem _ hc'')

private theorem qSearchSteps_spec {V β : Type} [DecidableEq V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (f : Finset V → β) {blocks : List (Finset V)} :
    ∀ (k : ℕ) (S_pref : Finset {b : Finset V // b ∈ blocks.toFinset})
      (prev : {b : Finset V // b ∈ blocks.toFinset})
      (c₀ : Finset V × β) (cs : List (Finset V × β)),
      cs.length = k →
      ((c₀ :: cs).map Prod.fst).Nodup →
      (∀ p ∈ c₀ :: cs, p.1 ∈ blocks.toFinset ∧ p.2 = f p.1) →
      (∀ b : {b : Finset V // b ∈ blocks.toFinset},
        b ∉ S_pref ↔ b.val ∈ (c₀ :: cs).map Prod.fst) →
      let res := Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) k
        (blockUnion blocks S_pref) prev.val c₀ cs)
      res.sndVal = f res.snd ∧
        ∃ (q p : List {b : Finset V // b ∈ blocks.toFinset})
          (sP tP : {b : Finset V // b ∈ blocks.toFinset}),
          q.Nodup ∧ (∀ b, b ∉ S_pref ↔ b ∈ q) ∧
          IsQOrderingFrom (fun X => f (blockUnion blocks X)) S_pref q ∧
          prev :: q = p ++ [sP, tP] ∧ sP.val = res.fst ∧ tP.val = res.snd
  | 0, _, prev, (t, st), [], _, _, hmem, hcover =>
    let tP : {b : Finset V // b ∈ blocks.toFinset} := ⟨t, (hmem (t, st) List.mem_cons_self).1⟩
    ⟨(hmem (t, st) List.mem_cons_self).2, [tP], [], prev, tP, List.nodup_singleton tP,
      fun b => by simpa [tP, Subtype.ext_iff] using hcover b,
      by simp [IsQOrderingFrom], rfl, rfl, rfl⟩
  | 0, _, _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ + 1, _, _, _, [], hlen, _, _, _ => by simp at hlen
  | k + 1, S_pref, prev, c₀, c₁ :: cs, hlen, hnd, hmem, hcover => by
    have hscan := qScan_spec f (blockUnion blocks S_pref) (c₁ :: cs) c₀.1 c₀.2
      (f (blockUnion blocks S_pref ∪ c₀.1))
      (fun c hc => (hmem c (List.mem_cons_of_mem _ hc)).2) (hmem c₀ List.mem_cons_self).2 rfl
    set scanRes := Id.run (qScanM (m := Id) (fun S => pure (f S))
      (blockUnion blocks S_pref) c₀.1 c₀.2 (f (blockUnion blocks S_pref ∪ c₀.1)) (c₁ :: cs))
    let bP : {b : Finset V // b ∈ blocks.toFinset} :=
      ⟨scanRes.best, (hmem (scanRes.best, scanRes.bestVal) hscan.1).1⟩
    have hlen_er := length_eraseBlock (p := scanRes.best) ⟨scanRes.bestVal, hscan.1⟩
    cases her : eraseBlock scanRes.best (c₀ :: c₁ :: cs) with
    | nil => simp [her] at hlen_er
    | cons d₀ ds =>
      have hds_len : ds.length = k := by
        simp only [her, List.length_cons] at hlen hlen_er
        omega
      have hsub_er : ∀ p ∈ d₀ :: ds, p ∈ c₀ :: c₁ :: cs ∧ p.1 ≠ scanRes.best :=
        fun p hp' => (mem_eraseBlock_iff hnd).mp (her ▸ hp')
      have hcover' : ∀ b : {b : Finset V // b ∈ blocks.toFinset},
          b ∉ insert bP S_pref ↔ b.val ∈ (d₀ :: ds).map Prod.fst := fun b => by
        rw [Finset.mem_insert, not_or, hcover b, List.mem_map, List.mem_map]
        exact ⟨fun ⟨hne, p, hp_mem, hpb⟩ => ⟨p, her ▸ (mem_eraseBlock_iff hnd).mpr
            ⟨hp_mem, fun he => hne (Subtype.ext (hpb ▸ he))⟩, hpb⟩,
          fun ⟨p, hp_mem, hpb⟩ => let ⟨hp_orig, hne⟩ := hsub_er p hp_mem
            ⟨fun he => hne (hpb ▸ congrArg Subtype.val he), p, hp_orig, hpb⟩⟩
      obtain ⟨hval, q', p', sP, tP, hq'nd, hq'cov, hq'ord, hq'tail, hsP, htP⟩ :=
        qSearchSteps_spec f k (insert bP S_pref) bP d₀ ds hds_len
          (her ▸ nodup_fst_eraseBlock _ hnd) (fun p hp' => hmem p (hsub_er p hp').1) hcover'
      have hstep : Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) (k + 1)
            (blockUnion blocks S_pref) prev.val c₀ (c₁ :: cs)) =
          Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) k
            (blockUnion blocks (insert bP S_pref)) bP.val d₀ ds) := by
        change (match eraseBlock scanRes.best (c₀ :: c₁ :: cs) with
          | [] => QPendentPair.mk prev.val c₀.1 c₀.2
          | d₀' :: ds' => Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) k
              (blockUnion blocks S_pref ∪ scanRes.best) scanRes.best d₀' ds')) = _
        rw [her, blockUnion_insert]
      dsimp only
      rw [hstep]
      refine ⟨hval, bP :: q', prev :: p', sP, tP,
        List.nodup_cons.mpr ⟨by simp [← hq'cov], hq'nd⟩, fun b => ?_, ⟨fun y hy => ?_, hq'ord⟩,
        congrArg (prev :: ·) hq'tail, hsP, htP⟩
      · rw [List.mem_cons, ← hq'cov b, Finset.mem_insert]
        by_cases hb : b = bP
        · subst hb
          exact ⟨fun _ => .inl rfl, fun _ =>
            (hcover bP).mpr (List.mem_map.mpr ⟨(scanRes.best, scanRes.bestVal), hscan.1, rfl⟩)⟩
        · simp [hb]
      · obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.mp
          ((hcover y).mp (not_or.mp (by simpa using (hq'cov y).mpr hy)).2)
        have hc_all := hscan.2.2.2 c hc_mem
        rw [hscan.2.1, hscan.2.2.1, (hmem c hc_mem).2, hc_eq] at hc_all
        simpa only [blockUnion_insert, blockUnion_singleton] using hc_all

private theorem qSearch_spec {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (f : Finset V → β) {blocks : List (Finset V)} (hp : BlockPart blocks)
    (b₀ b₁ : Finset V) (bs : List (Finset V)) (hblocks : blocks = b₀ :: b₁ :: bs) :
    let res := Id.run (qSearchM (m := Id) (fun S => pure (f S)) b₀ b₁ bs)
    res.fst ∈ blocks ∧ res.snd ∈ blocks ∧ res.fst ≠ res.snd ∧ res.sndVal = f res.snd ∧
      ∃ (p : List {b : Finset V // b ∈ blocks.toFinset})
        (sP tP : {b : Finset V // b ∈ blocks.toFinset}),
        sP.val = res.fst ∧ tP.val = res.snd ∧
        IsQOrdering (fun X => f (blockUnion blocks X)) (p ++ [sP, tP]) := by
  have hnd_list := List.nodup_cons.mp (hblocks ▸ blockPart_nodup hp)
  let b₀P : {b : Finset V // b ∈ blocks.toFinset} := ⟨b₀, List.mem_toFinset.mpr (by simp [hblocks])⟩
  have hcover : ∀ b : {b : Finset V // b ∈ blocks.toFinset},
      b ∉ ({b₀P} : Finset _) ↔
        b.val ∈ (((b₁ :: bs).map fun x => (x, f x)).map Prod.fst) := fun b => by
    simp only [Finset.mem_singleton, List.map_map, Function.comp_def, List.map_id',
      Subtype.ext_iff, b₀P]
    exact ⟨(List.mem_cons.mp (hblocks ▸ List.mem_toFinset.mp b.property)).resolve_left,
      fun hb' heq => hnd_list.1 (heq ▸ hb')⟩
  obtain ⟨hval, q, p, sP, tP, hq_nd, hq_cov, hq_ord, htail, hsP, htP⟩ :=
    qSearchSteps_spec f bs.length {b₀P} b₀P (b₁, f b₁) (bs.map fun b => (b, f b)) (by simp)
      (by simpa [List.map_map, Function.comp_def] using hnd_list.2)
      (fun p hp' => by
        obtain ⟨b, hb, rfl⟩ :=
          List.mem_map.mp (show p ∈ (b₁ :: bs).map (fun b => (b, f b)) from hp')
        exact ⟨List.mem_toFinset.mpr (by simp [hblocks, hb]), rfl⟩)
      (by simpa using hcover)
  have hsearch_eq : Id.run (qSearchM (m := Id) (fun S => pure (f S)) b₀ b₁ bs) =
      Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) bs.length
        (blockUnion blocks {b₀P}) b₀P.val (b₁, f b₁) (bs.map fun b => (b, f b))) := by
    change (match Id.run (qSingletonsM (m := Id) (fun S => pure (f S)) (b₁ :: bs)) with
      | [] => QPendentPair.mk b₀ b₁ (f b₁)
      | c₀ :: cs =>
        Id.run (qSearchStepsM (m := Id) (fun S => pure (f S)) bs.length b₀ b₀ c₀ cs)) = _
    simp only [idRun_qSingletons, List.map_cons, blockUnion_singleton, b₀P]
  have hord : IsQOrdering (fun X => f (blockUnion blocks X)) (p ++ [sP, tP]) := htail ▸
    ⟨List.nodup_cons.mpr ⟨by simp [← hq_cov], hq_nd⟩,
      fun v => if hv : v = b₀P then hv ▸ List.mem_cons_self
        else List.mem_cons_of_mem _ ((hq_cov v).mp (by simpa using hv)),
      ⟨fun y _ => by
        change f (blockUnion blocks {b₀P}) + f (blockUnion blocks {y}) ≤
          f (blockUnion blocks {y}) + f (blockUnion blocks {b₀P})
        exact le_of_eq (add_comm _ _), hq_ord⟩⟩
  have hne : sP ≠ tP := by simpa using (List.nodup_append.mp hord.nodup).2.1
  dsimp only
  rw [hsearch_eq]
  exact ⟨hsP ▸ List.mem_toFinset.mp sP.property, htP ▸ List.mem_toFinset.mp tP.property,
    fun h => hne (Subtype.ext (hsP.trans (h.trans htP.symm))), hval, p, sP, tP, hsP, htP, hord⟩

private theorem queyranneRec_spec {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset V → β} (hf : IsSubmodular f) (hsym : IsSymmetric f) :
    ∀ (steps : ℕ) (blocks : List (Finset V)),
      BlockPart blocks → blocks.length = steps + 2 →
      let res := Id.run (queyranneRecM (m := Id) (fun S => pure (f S)) steps blocks)
      IsNonTrivialCut res.cut ∧ res.val = f res.cut ∧
        ∀ C : Finset V, IsNonTrivialCut C → RespectsBlocks blocks C → f res.cut ≤ f C
  | 0, blocks, hp, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · change IsNonTrivialCut b₁ ∧ f b₁ = f b₁ ∧
        ∀ C : Finset V, IsNonTrivialCut C → RespectsBlocks [b₀, b₁] C → f b₁ ≤ f C
      refine ⟨block_isNonTrivialCut hp (by simp) (by simp), rfl, fun C hCnt hC => ?_⟩
      have hcov : ∀ v, v ∈ b₀ ∨ v ∈ b₁ := fun v => by simpa using hp.exists_mem v
      rcases hC b₀ (by simp) with hb₀C | hb₀D <;> rcases hC b₁ (by simp) with hb₁C | hb₁D
      · exact absurd (Finset.eq_univ_of_forall fun v => (hcov v).elim (@hb₀C v) (@hb₁C v)) hCnt.2
      · rw [show C = b₁ᶜ from Finset.ext fun v =>
          ⟨fun hvC => Finset.mem_compl.mpr fun hvb => Finset.disjoint_left.mp hb₁D hvb hvC,
            fun hnb => hb₀C ((hcov v).resolve_right (Finset.mem_compl.mp hnb))⟩, hsym b₁]
      · rw [Finset.Subset.antisymm (fun v hvC => (hcov v).resolve_left
          fun hvb => Finset.disjoint_left.mp hb₀D hvb hvC) hb₁C]
      · exact absurd (Finset.eq_empty_iff_forall_notMem.mpr fun v hvC => (hcov v).elim
          (Finset.disjoint_left.mp hb₀D · hvC) (Finset.disjoint_left.mp hb₁D · hvC)) hCnt.1.ne_empty
    · simp at hlen
  | steps + 1, blocks, hp, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩
    · simp at hlen
    · simp at hlen
    · set sr := Id.run (qSearchM (m := Id) (fun S => pure (f S)) b₀ b₁ bs)
      obtain ⟨hs_mem, ht_mem, hst_ne, hst_val, p, sP, tP, hsP, htP, hord⟩ :=
        qSearch_spec f hp b₀ b₁ bs rfl
      have hlen' : (mergeBlocks sr.fst sr.snd (b₀ :: b₁ :: bs)).length = steps + 2 :=
        Nat.add_right_cancel (m := 1) ((length_mergeBlocks hs_mem ht_mem hst_ne).trans hlen)
      set recRes := Id.run (queyranneRecM (m := Id) (fun S => pure (f S)) steps
        (mergeBlocks sr.fst sr.snd (b₀ :: b₁ :: bs)))
      have ih := queyranneRec_spec hf hsym steps _ (blockPart_mergeBlocks hp hs_mem ht_mem) hlen'
      have hboth : ∀ C : Finset V, IsNonTrivialCut C → RespectsBlocks (b₀ :: b₁ :: bs) C →
          f sr.snd ≤ f C ∨ f recRes.cut ≤ f C := fun C hCnt hC => by
        by_cases hsep : sr.fst ⊆ C ↔ ¬ sr.snd ⊆ C
        · left
          have hp_le := pendentPair_le (isSubmodular_blockUnion hf hp)
            (isSymmetric_blockUnion hsym hp) hord (C := Finset.univ.filter fun b => b.val ⊆ C)
            (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hsP, htP] using hsep)
          simpa only [blockUnion_filter_subset hp hC, blockUnion_singleton, htP] using hp_le
        · exact .inr (ih.2.2 C hCnt (respectsBlocks_mergeBlocks hp hs_mem ht_mem hC hsep))
      have hrun : Id.run (queyranneRecM (m := Id) (fun S => pure (f S)) (steps + 1)
            (b₀ :: b₁ :: bs)) =
          if recRes.val < sr.sndVal then recRes else ⟨sr.snd, sr.sndVal⟩ := rfl
      dsimp only
      rw [hrun]
      split_ifs with hlt
      · have hle : f recRes.cut ≤ f sr.snd := ih.2.1 ▸ hst_val ▸ le_of_lt hlt
        exact ⟨ih.1, ih.2.1, fun C hCnt hC => (hboth C hCnt hC).elim hle.trans id⟩
      · have hle : f sr.snd ≤ f recRes.cut := ih.2.1 ▸ hst_val ▸ le_of_not_gt hlt
        exact ⟨block_isNonTrivialCut hp (by omega) ht_mem, hst_val,
          fun C hCnt hC => (hboth C hCnt hC).elim id hle.trans⟩

end Correctness

/-! ## Main minimization theorem and combinatorial cut applications -/

section Main

/-- **Queyranne's theorem** ([Queyranne1998]): on any finite ground type `V` with `2 ≤ |V|`, for
any list `vs` containing every vertex and any symmetric submodular function `f : Finset V → β` with
values in `[AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]`, `queyranne f vs`
returns a non-trivial subset `S` achieving the global minimum of `f` over all non-trivial subsets
of `V`. -/
theorem queyranne_spec {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {f : Finset V → β} (hf : IsSubmodular f) (hsym : IsSymmetric f)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v, v ∈ vs) :
    let res := queyranne f vs
    IsNonTrivialCut res.cut ∧ res.val = f res.cut ∧
      ∀ C : Finset V, IsNonTrivialCut C → f res.cut ≤ f C := by
  have hcard : vs.eraseDups.length = Fintype.card V := by
    rw [List.length_eraseDups, Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hcov v),
      Finset.card_univ]
  have hrec := queyranneRec_spec hf hsym (vs.eraseDups.length - 2) _
    (blockPart_singletons (List.nodup_eraseDups (l := vs)) fun v => List.mem_eraseDups.mpr (hcov v))
    ((List.length_map _).trans (Nat.sub_add_cancel (hcard ▸ hV)).symm)
  exact ⟨hrec.1, hrec.2.1, fun C hCnt => hrec.2.2 C hCnt (respectsBlocks_singletons _ C)⟩

/-- **Real / ordered-monoid Stoer–Wagner global minimum cut** ([StoerWagner1997], via
[Queyranne1998]): for symmetric nonnegative edge weights `W : V → V → β` in any ordered
commutative cancellative monoid (`ℚ`, `ℝ`, `ℤ`, `ℕ`), `queyranne (cutWeight W) vs` computes a
non-trivial cut of minimum `cutWeight`. -/
theorem queyranne_cutWeight_spec {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {W : V → V → β} (hWsym : ∀ u v, W u v = W v u) (hWnonneg : ∀ u v, 0 ≤ W u v)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v, v ∈ vs) :
    let res := queyranne (cutWeight W) vs
    IsNonTrivialCut res.cut ∧ res.val = cutWeight W res.cut ∧
      ∀ C : Finset V, IsNonTrivialCut C → cutWeight W res.cut ≤ cutWeight W C :=
  queyranne_spec (cutWeight_union_add_cutWeight_inter_le_of_nonneg W hWnonneg)
    (fun X => cutWeight_compl_of_symm hWsym X) hV hcov

/-- On natural-number weighted multigraphs (`IsMultigraph W`), the value returned by `queyranne`
equals `Cslib.WeightedCut.minCut W`. -/
theorem queyranne_minCut_eq {V : Type} [DecidableEq V] [Fintype V]
    {W : V → V → ℕ} (hW : Cslib.WeightedCut.IsMultigraph W)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v, v ∈ vs) :
    ↑(queyranne (cutWeight W) vs).val = minCut W := by
  obtain ⟨hnt, hval, hle⟩ := queyranne_cutWeight_spec hW.1 (fun _ _ => Nat.zero_le _) hV hcov
  obtain ⟨C, hCnt, hC⟩ := exists_minCut_achiever hV W
  exact le_antisymm (hval ▸ hC ▸ ENat.natCast_le_natCast.mpr (hle C hCnt))
    (hval ▸ minCut_le_cutWeight W hnt)

/-- Cut weight of a weighted hypergraph `(H, w)` across vertex subset `X`: total weight of all
hyperedges `e ∈ H` having at least one vertex in `X` and at least one vertex outside `X`. -/
@[expose] def hyperCutWeight {V β : Type*} [DecidableEq V] [Fintype V] [AddCommMonoid β]
    (H : Finset (Finset V)) (w : Finset V → β) (X : Finset V) : β :=
  ∑ e ∈ H, if (e ∩ X).Nonempty ∧ (e ∩ Xᶜ).Nonempty then w e else 0

/-- The hypergraph cut function is symmetric. -/
theorem isSymmetric_hyperCutWeight {V β : Type*} [DecidableEq V] [Fintype V] [AddCommMonoid β]
    (H : Finset (Finset V)) (w : Finset V → β) :
    IsSymmetric (hyperCutWeight H w) := fun X =>
  Finset.sum_congr rfl fun e _ => by
    by_cases h1 : (e ∩ X).Nonempty <;> by_cases h2 : (e ∩ Xᶜ).Nonempty <;> simp [h1, h2]

/-- Nonnegative hypergraph cut functions are submodular. -/
theorem isSubmodular_hyperCutWeight {V β : Type*} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (H : Finset (Finset V)) {w : Finset V → β} (hw : ∀ e ∈ H, 0 ≤ w e) :
    IsSubmodular (hyperCutWeight H w) := fun A B => by
  simp only [hyperCutWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hwe := hw e he
  let P (X : Finset V) : Prop := (e ∩ X).Nonempty ∧ (e ∩ Xᶜ).Nonempty
  have hP : (P (A ∪ B) → P A ∨ P B) ∧ (P (A ∩ B) → P A ∨ P B) ∧
      (P (A ∪ B) → P (A ∩ B) → P A ∧ P B) := by
    simp only [P, Finset.Nonempty, Finset.mem_inter, Finset.mem_compl, Finset.mem_union]
    grind
  change (if P (A ∪ B) then w e else 0) + (if P (A ∩ B) then w e else 0) ≤
    (if P A then w e else 0) + (if P B then w e else 0)
  split_ifs with hU hI hA hB <;>
    simp_all [le_add_of_nonneg_left, add_nonneg]

/-- **Hypergraph global minimum cut** ([Queyranne1998]): `queyranne (hyperCutWeight H w) vs` finds
a non-trivial cut of minimum total weight of crossing hyperedges. -/
theorem queyranne_hyperCutWeight_spec {V β : Type} [DecidableEq V] [Fintype V]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (H : Finset (Finset V)) {w : Finset V → β} (hw : ∀ e ∈ H, 0 ≤ w e)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v, v ∈ vs) :
    let res := queyranne (hyperCutWeight H w) vs
    IsNonTrivialCut res.cut ∧ res.val = hyperCutWeight H w res.cut ∧
      ∀ C : Finset V, IsNonTrivialCut C → hyperCutWeight H w res.cut ≤ hyperCutWeight H w C :=
  queyranne_spec (isSubmodular_hyperCutWeight H hw) (isSymmetric_hyperCutWeight H w) hV hcov

end Main

end Cslib.Algorithms.Lean.Submodular

