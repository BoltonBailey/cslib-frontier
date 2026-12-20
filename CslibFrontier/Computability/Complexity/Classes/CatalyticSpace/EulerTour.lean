/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Local catalytic functional forests and reversible Euler-tour compression

Formalizes the finite-graph Euler-tour and compress-or-compute combinatorics of
[KouckyMertzPyneSami2025] (arXiv:2504.08444v1) for a
`LocalCatForest W c` on clean states `Fin W` and `c`-bit catalytic tapes `Fin c → Bool`, where
each parent transition inspects and flips at most one catalytic cell (`catCell w`):

- **Tree disjointness and Markov counting** (`sum_treeFinset_card_le`,
  `exists_treeFinset_card_lt`): distinct roots `(none, τ)` induce pairwise disjoint in-trees
  `treeFinset τ`, so `∑ τ, |treeFinset τ| ≤ (W + 1) * 2 ^ c`, guaranteeing a small tree
  `|treeFinset τ| < K` whenever `W + 1 < K`.
- **Global reversible Euler-tour bijection** (`tourNext`, `tourPrev`, `tourPrev_tourNext`,
  `tourNext_tourPrev`): on all vertices `(Option (Fin W) × (Fin c → Bool)) × Bool` (even outside
  trees), `tourNext` and `tourPrev` are exact mutual inverses, each touching at most two catalytic
  cells via `parentWithIdx` / `firstChildFrom` / `lastChildBelow`.
- **Subtree Euler-tour bijection & discovery-rank compression** (`tourNext_tree_spec`,
  `existsUnique_tourStep_of_rank`, `tour_unwind_spec`): on any rooted tree
  `treeFinset τ` of size `N`,
  `tourNext` visits every `(v, true)` and `(v, false)` for `v ∈ treeFinset τ` exactly once in
  `2 * N` steps, giving a pre-order rank bijection `Fin N ≃ treeFinset τ` with exact round-trip
  compression (`r < K ≤ N`) and unwinding (`tourPrev` back to `((none, τ), true)`).

## Main definitions

* `Cslib.Complexity.CatalyticStep.flipBitAt`: single-bit catalytic toggle at `Option (Fin c)`.
* `Cslib.Complexity.CatalyticStep.LocalCatForest`: local catalytic functional-graph step system.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tourPrev`: reversible Euler-tour step pair.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.treeFinset`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.enterCount`: rooted in-tree and pre-order rank
  counter.

## Main results

* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourPrev_tourNext`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext_tourPrev`: global reversibility.
* `Cslib.Complexity.CatalyticStep.LocalCatForest.sum_treeFinset_card_le`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.exists_treeFinset_card_lt`: tree disjointness
  and Markov existence of a small tree ([KouckyMertzPyneSami2025]).
* `Cslib.Complexity.CatalyticStep.LocalCatForest.tourNext_tree_spec`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.existsUnique_tourStep_of_rank`,
  `Cslib.Complexity.CatalyticStep.LocalCatForest.tour_unwind_spec`: exact tree traversal,
  discovery-rank indexing, and compress/unwind round-trip ([KouckyMertzPyneSami2025]).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

/-! ### Single-bit catalytic toggle -/

/-- Toggle bit `p` of `σ : Fin c → Bool` when `cell = some p`, leaving `σ` unchanged for `none`. -/
@[expose] def flipBitAt {c : ℕ} (σ : Fin c → Bool) : Option (Fin c) → (Fin c → Bool)
  | none => σ
  | some p => Function.update σ p (!σ p)

@[simp] theorem flipBitAt_none {c : ℕ} (σ : Fin c → Bool) : flipBitAt σ none = σ := rfl

@[simp] theorem flipBitAt_flipBitAt {c : ℕ} (σ : Fin c → Bool) (cell : Option (Fin c)) :
    flipBitAt (flipBitAt σ cell) cell = σ := by
  cases cell with
  | none => rfl
  | some p =>
    funext q
    by_cases h : q = p <;> simp [flipBitAt, h]

@[simp] theorem flipBitAt_apply_eq {c : ℕ} (σ : Fin c → Bool) (p : Fin c) :
    flipBitAt σ (some p) p = !σ p := by
  simp [flipBitAt]

@[simp] theorem flipBitAt_apply_ne {c : ℕ} (σ : Fin c → Bool) {p q : Fin c} (h : q ≠ p) :
    flipBitAt σ (some p) q = σ q := by
  simp [flipBitAt, h]

/-! ### Local catalytic functional-graph step system -/

/-- A local catalytic functional-graph step system on clean configurations `Fin W` and `c`-bit
catalytic tapes `Fin c → Bool`. Every parent step inspects at most one catalytic cell `catCell w`
and either moves to the super-root (`none`) or another clean configuration (`some w'`), optionally
flipping that same catalytic cell. -/
structure LocalCatForest (W c : ℕ) where
  /-- Catalytic cell read/flipped by clean state `w`, or `none` when on endmarkers or halted. -/
  catCell : Fin W → Option (Fin c)
  /-- Deterministic parent step from `w` given the symbol at `catCell w`: returns
  `some (nextNode, flip)` (`nextNode = none` is the super-root), or `none` when out of bounds. -/
  step : Fin W → Option Bool → Option (Option (Fin W) × Bool)
  /-- Flipping only occurs when `catCell w` lies inside `[0, c)`. -/
  flip_valid : ∀ w sym next, step w sym = some (next, true) → (catCell w).isSome

namespace LocalCatForest

variable {W c : ℕ} (F : LocalCatForest W c)

/-- Vertex of `F`: a clean node (`none` = super-root, `some w` = clean state `w`) paired with a
`c`-bit catalytic tape. -/
abbrev Vertex (W c : ℕ) : Type := Option (Fin W) × (Fin c → Bool)

/-- Clean-configuration code (`none` = super-root, `some w` = internal vertex) of a tour state. -/
@[expose] def tourCode {W c : ℕ} : Vertex W c × Bool → Option (Fin W)
  | ((v, _), _) => v

/-- Catalytic tape assignment of a tour state. -/
@[expose] def tourTape {W c : ℕ} : Vertex W c × Bool → (Fin c → Bool)
  | ((_, τ), _) => τ

@[simp] theorem tourCode_mk {W c : ℕ} (v : Vertex W c) (d : Bool) : tourCode (v, d) = v.1 := rfl

@[simp] theorem tourTape_mk {W c : ℕ} (v : Vertex W c) (d : Bool) : tourTape (v, d) = v.2 := rfl

/-- Deterministic parent of a vertex together with its canonical child index in `Fin (2 * W)`. -/
@[expose] def parentWithIdx : Vertex W c → Option (Vertex W c × Fin (2 * W))
  | (none, _) => none
  | (some w, σ) =>
    match F.step w ((F.catCell w).map σ) with
    | none => none
    | some (next, flip) =>
      some ((next, if flip then flipBitAt σ (F.catCell w) else σ),
        ⟨2 * w.val + flip.toNat,
          by cases flip <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)⟩)

/-- Deterministic parent of a vertex. -/
@[expose] def parent (u : Vertex W c) : Option (Vertex W c) :=
  (F.parentWithIdx u).map Prod.fst

/-- Candidate child vertex of `v` at index `idx : Fin (2 * W)` (`w = idx / 2`, `flip = idx % 2`). -/
@[expose] def childVertex (v : Vertex W c) (idx : Fin (2 * W)) : Vertex W c :=
  let w : Fin W := ⟨idx.val / 2, by omega⟩
  let flip : Bool := decide (idx.val % 2 = 1)
  (some w, if flip then flipBitAt v.2 (F.catCell w) else v.2)

/-- Decidable child test: does `idx : Fin (2 * W)` specify a valid child of `v`? Reads at most
one bit of `v.2` and writes nothing. -/
@[expose] def isChild (v : Vertex W c) (idx : Fin (2 * W)) : Bool :=
  let w : Fin W := ⟨idx.val / 2, by omega⟩
  let flip : Bool := decide (idx.val % 2 = 1)
  if flip && !(F.catCell w).isSome then false
  else
    let preSym := ((F.catCell w).map v.2).map (fun b => b ^^ flip)
    decide (F.step w preSym = some (v.1, flip))

private theorem condFlip_self (σ : Fin c → Bool) (cell : Option (Fin c))
    (flip : Bool) :
    (if flip then flipBitAt (if flip then flipBitAt σ cell else σ) cell
      else if flip then flipBitAt σ cell else σ) = σ := by
  cases flip <;> simp

private theorem map_flipBitAt_self (σ : Fin c → Bool) (cell : Option (Fin c))
    (flip : Bool) :
    (cell.map (if flip then flipBitAt σ cell else σ)) =
      (cell.map σ).map (fun b => b ^^ flip) := by
  cases flip <;> cases cell <;> simp

/-- Exact characterization of `parentWithIdx` in terms of `isChild` and `childVertex`. -/
private theorem parentWithIdx_eq_some_iff {u v : Vertex W c} {idx : Fin (2 * W)} :
    F.parentWithIdx u = some (v, idx) ↔ F.isChild v idx = true ∧ F.childVertex v idx = u := by
  constructor
  · intro h
    rcases u with ⟨_ | w, σ⟩
    · simp [parentWithIdx] at h
    · dsimp only [parentWithIdx] at h
      cases hst : F.step w ((F.catCell w).map σ) with
      | none => simp [hst] at h
      | some p =>
        rcases p with ⟨next, flip⟩
        simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hw : (⟨(2 * w.val + flip.toNat) / 2, by
            cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩ : Fin W) = w :=
          Fin.ext (by cases flip <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
        have hfl : decide ((2 * w.val + flip.toNat) % 2 = 1) = flip := by
          cases flip <;> simp
        have hdis : (flip && !(F.catCell w).isSome) = false := by
          cases flip
          · rfl
          · simp [F.flip_valid w _ next hst]
        refine ⟨?_, ?_⟩
        · simp only [isChild, hw, hfl, hdis, Bool.false_eq_true, ↓reduceIte, map_flipBitAt_self,
            Option.map_map]
          have hmap : ((fun b => b ^^ flip) ∘ (fun b => b ^^ flip) ∘ σ) = σ := by
            funext x
            cases flip <;> simp
          simp [hmap, hst]
        · simp only [childVertex, hw, hfl, condFlip_self]
  · rintro ⟨hch, rfl⟩
    set w : Fin W := ⟨idx.val / 2, by omega⟩
    set flip : Bool := decide (idx.val % 2 = 1)
    have hst : F.step w (((F.catCell w).map v.2).map (fun b => b ^^ flip)) = some (v.1, flip) := by
      unfold isChild at hch
      dsimp only at hch
      split_ifs at hch
      exact decide_eq_true_eq.mp hch
    have hidx : (⟨2 * w.val + flip.toNat, by
        rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [w, flip, h] <;> omega⟩ :
        Fin (2 * W)) = idx := Fin.ext (by
      rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [w, flip, h] <;> omega)
    dsimp only [childVertex, parentWithIdx]
    rw [show Option.map (if decide (idx.val % 2 = 1) = true then flipBitAt v.2 (F.catCell w)
          else v.2) (F.catCell w) = ((F.catCell w).map v.2).map (fun b => b ^^ flip) from
        map_flipBitAt_self v.2 (F.catCell w) flip, hst]
    simp only [Option.some.injEq, Prod.mk.injEq, ← show flip = decide (idx.val % 2 = 1) from rfl,
      condFlip_self]
    exact ⟨trivial, hidx⟩

private theorem parentWithIdx_childVertex {v : Vertex W c} {idx : Fin (2 * W)}
    (h : F.isChild v idx = true) :
    F.parentWithIdx (F.childVertex v idx) = some (v, idx) :=
  F.parentWithIdx_eq_some_iff.mpr ⟨h, rfl⟩

private theorem parent_childVertex {v : Vertex W c} {idx : Fin (2 * W)}
    (h : F.isChild v idx = true) :
    F.parent (F.childVertex v idx) = some v := by
  rw [parent, F.parentWithIdx_childVertex h]
  rfl

private theorem childVertex_inj_on_isChild {v : Vertex W c} {i j : Fin (2 * W)}
    (hi : F.isChild v i = true) (hj : F.isChild v j = true)
    (heq : F.childVertex v i = F.childVertex v j) : i = j := by
  have h1 := F.parentWithIdx_childVertex hi
  have h2 := heq ▸ F.parentWithIdx_childVertex hj
  exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).2

/-! ### Reversible Euler tour (`tourNext` and `tourPrev`) -/

/-- Least valid child index `idx ≥ lo` of `v`. -/
def firstChildFrom (v : Vertex W c) (lo : ℕ) : Option (Fin (2 * W)) :=
  (List.finRange (2 * W)).find? fun idx => decide (lo ≤ idx.val) && F.isChild v idx

/-- Greatest valid child index `idx < hi` of `v`. -/
def lastChildBelow (v : Vertex W c) (hi : ℕ) : Option (Fin (2 * W)) :=
  (List.finRange (2 * W)).reverse.find? fun idx => decide (idx.val < hi) && F.isChild v idx

theorem firstChildFrom_eq_some_iff {v : Vertex W c} {lo : ℕ} {idx : Fin (2 * W)} :
    F.firstChildFrom v lo = some idx ↔
      lo ≤ idx.val ∧ F.isChild v idx = true ∧
        ∀ j : Fin (2 * W), lo ≤ j.val → j.val < idx.val → F.isChild v j = false := by
  rw [firstChildFrom, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpred, i, hi, hget, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    have hival : i = idx.val := by simpa using congrArg Fin.val hget
    refine ⟨hpred.1, hpred.2, fun j hjlo hjlt => ?_⟩
    have hnot := hmin j.val (by omega)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
    exact hnot.resolve_left (not_not.mpr hjlo)
  · rintro ⟨hlo, hch, hmin⟩
    refine ⟨by simp [hlo, hch], idx.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hjlo : lo ≤ j
    · exact Or.inr (hmin ⟨j, by omega⟩ hjlo hj)
    · exact Or.inl hjlo

theorem firstChildFrom_eq_none_iff {v : Vertex W c} {lo : ℕ} :
    F.firstChildFrom v lo = none ↔
      ∀ j : Fin (2 * W), lo ≤ j.val → F.isChild v j = false := by
  simp only [firstChildFrom, List.find?_eq_none, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]

theorem lastChildBelow_eq_some_iff {v : Vertex W c} {hi : ℕ} {idx : Fin (2 * W)} :
    F.lastChildBelow v hi = some idx ↔
      idx.val < hi ∧ F.isChild v idx = true ∧
        ∀ j : Fin (2 * W), idx.val < j.val → j.val < hi → F.isChild v j = false := by
  rw [lastChildBelow, List.find?_eq_some_iff_getElem]
  have hgetRev (k : ℕ) (hk : k < (List.finRange (2 * W)).reverse.length) :
      (List.finRange (2 * W)).reverse[k]'hk = ⟨2 * W - 1 - k, by simp at hk; omega⟩ := by
    ext
    simp [List.getElem_reverse]
  constructor
  · rintro ⟨hpred, i, hil, hget, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    have hi_eq : idx.val = 2 * W - 1 - i := by
      have := congrArg Fin.val (hgetRev i hil ▸ hget)
      exact this.symm
    refine ⟨hpred.1, hpred.2, fun j hjgt hjlt => ?_⟩
    have hnot := hmin (2 * W - 1 - j.val) (by omega)
    rw [hgetRev _ (by simp; omega), show (⟨2 * W - 1 - (2 * W - 1 - j.val), _⟩ : Fin (2 * W)) = j
      from Fin.ext (by dsimp; omega)] at hnot
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
    exact hnot.resolve_left (not_not.mpr hjlt)
  · rintro ⟨hlt, hch, hmax⟩
    refine ⟨by simp [hlt, hch], 2 * W - 1 - idx.val, by simp; omega,
      (hgetRev _ (by simp; omega)).trans (Fin.ext (by dsimp; omega)), fun k hk => ?_⟩
    rw [hgetRev k (by simp; omega)]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hjlt : 2 * W - 1 - k < hi
    · exact Or.inr (hmax ⟨2 * W - 1 - k, by omega⟩ (by dsimp; omega) hjlt)
    · exact Or.inl hjlt

theorem lastChildBelow_eq_none_iff {v : Vertex W c} {hi : ℕ} :
    F.lastChildBelow v hi = none ↔
      ∀ j : Fin (2 * W), j.val < hi → F.isChild v j = false := by
  simp only [lastChildBelow, List.find?_eq_none, List.mem_reverse, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]

/-- Forward Euler-tour step on `Vertex W c × Bool` (`true` = entering `v`, `false` = leaving `v`).
Always total and bijective on the entire vertex space. -/
@[expose] def tourNext : Vertex W c × Bool → Vertex W c × Bool
  | (v, true) =>
    match F.firstChildFrom v 0 with
    | some idx => (F.childVertex v idx, true)
    | none => (v, false)
  | (v, false) =>
    match F.parentWithIdx v with
    | none => (v, true)
    | some (p, idx) =>
      match F.firstChildFrom p (idx.val + 1) with
      | some idx' => (F.childVertex p idx', true)
      | none => (p, false)

/-- Backward Euler-tour step on `Vertex W c × Bool`: exact inverse of `tourNext`. -/
@[expose] def tourPrev : Vertex W c × Bool → Vertex W c × Bool
  | (v, true) =>
    match F.parentWithIdx v with
    | none => (v, false)
    | some (p, idx) =>
      match F.lastChildBelow p idx.val with
      | some idx' => (F.childVertex p idx', false)
      | none => (p, true)
  | (v, false) =>
    match F.lastChildBelow v (2 * W) with
    | some idx => (F.childVertex v idx, false)
    | none => (v, true)

/-- **`tourPrev` is a left inverse of `tourNext`** on the entire vertex space (even with cycles). -/
theorem tourPrev_tourNext (x : Vertex W c × Bool) : F.tourPrev (F.tourNext x) = x := by
  rcases x with ⟨v, _ | _⟩
  · dsimp only [tourNext]
    rcases hp : F.parentWithIdx v with _ | ⟨p, idx⟩
    · simp [tourPrev, hp]
    · obtain ⟨hch, hcv⟩ := F.parentWithIdx_eq_some_iff.mp hp
      dsimp only
      rcases hnext : F.firstChildFrom p (idx.val + 1) with _ | idx'
      · have hno := F.firstChildFrom_eq_none_iff.mp hnext
        have hlc : F.lastChildBelow p (2 * W) = some idx :=
          F.lastChildBelow_eq_some_iff.mpr ⟨idx.isLt, hch, fun j hj _ => hno j (by omega)⟩
        simp [tourPrev, hlc, hcv]
      · obtain ⟨hge, hch', hmin⟩ := F.firstChildFrom_eq_some_iff.mp hnext
        have hlc : F.lastChildBelow p idx'.val = some idx :=
          F.lastChildBelow_eq_some_iff.mpr ⟨by omega, hch, fun j hj1 hj2 => hmin j (by omega) hj2⟩
        simp [tourPrev, F.parentWithIdx_childVertex hch', hlc, hcv]
  · dsimp only [tourNext]
    rcases hfc : F.firstChildFrom v 0 with _ | idx
    · have hno := F.firstChildFrom_eq_none_iff.mp hfc
      have hlc : F.lastChildBelow v (2 * W) = none :=
        F.lastChildBelow_eq_none_iff.mpr fun j _ => hno j (Nat.zero_le _)
      simp [tourPrev, hlc]
    · obtain ⟨_, hch, hmin⟩ := F.firstChildFrom_eq_some_iff.mp hfc
      have hlc : F.lastChildBelow v idx.val = none :=
        F.lastChildBelow_eq_none_iff.mpr fun j hj => hmin j (Nat.zero_le _) hj
      simp [tourPrev, F.parentWithIdx_childVertex hch, hlc]

/-- **`tourPrev` is a right inverse of `tourNext`** on the entire vertex space. -/
theorem tourNext_tourPrev (x : Vertex W c × Bool) : F.tourNext (F.tourPrev x) = x := by
  rcases x with ⟨v, _ | _⟩
  · dsimp only [tourPrev]
    rcases hlc : F.lastChildBelow v (2 * W) with _ | idx
    · have hno := F.lastChildBelow_eq_none_iff.mp hlc
      have hfc : F.firstChildFrom v 0 = none :=
        F.firstChildFrom_eq_none_iff.mpr fun j _ => hno j j.isLt
      simp [tourNext, hfc]
    · obtain ⟨_, hch, hmax⟩ := F.lastChildBelow_eq_some_iff.mp hlc
      have hfc : F.firstChildFrom v (idx.val + 1) = none :=
        F.firstChildFrom_eq_none_iff.mpr fun j hj => hmax j (by omega) j.isLt
      simp [tourNext, F.parentWithIdx_childVertex hch, hfc]
  · dsimp only [tourPrev]
    rcases hp : F.parentWithIdx v with _ | ⟨p, idx⟩
    · simp [tourNext, hp]
    · obtain ⟨hch, hcv⟩ := F.parentWithIdx_eq_some_iff.mp hp
      dsimp only
      rcases hprev : F.lastChildBelow p idx.val with _ | idx'
      · have hno := F.lastChildBelow_eq_none_iff.mp hprev
        have hfc : F.firstChildFrom p 0 = some idx :=
          F.firstChildFrom_eq_some_iff.mpr ⟨Nat.zero_le _, hch, fun j _ hj => hno j hj⟩
        simp [tourNext, hfc, hcv]
      · obtain ⟨hlt, hch', hmax⟩ := F.lastChildBelow_eq_some_iff.mp hprev
        have hfc : F.firstChildFrom p (idx'.val + 1) = some idx :=
          F.firstChildFrom_eq_some_iff.mpr ⟨by omega, hch, fun j hj1 hj2 => hmax j (by omega) hj2⟩
        simp [tourNext, F.parentWithIdx_childVertex hch', hfc, hcv]

theorem tourPrev_iterate_tourNext (t : ℕ) (x : Vertex W c × Bool) :
    F.tourPrev^[t] (F.tourNext^[t] x) = x :=
  Function.LeftInverse.iterate F.tourPrev_tourNext t x

theorem tourNext_iterate_tourPrev (t : ℕ) (x : Vertex W c × Bool) :
    F.tourNext^[t] (F.tourPrev^[t] x) = x :=
  Function.LeftInverse.iterate F.tourNext_tourPrev t x

/-! ### In-trees, disjointness, and Markov existence of a small tree -/

/-- Iterate `F.parent` `d` times from `v`. -/
private def parentIter (F : LocalCatForest W c) : ℕ → Vertex W c → Option (Vertex W c)
  | 0, v => some v
  | d + 1, v => (parentIter F d v).bind F.parent

private theorem parentIter_add (d₁ d₂ : ℕ) (v : Vertex W c) :
    F.parentIter (d₁ + d₂) v = (F.parentIter d₁ v).bind (F.parentIter d₂) := by
  induction d₂ with
  | zero => cases F.parentIter d₁ v <;> rfl
  | succ d₂ ih =>
    rw [← Nat.add_assoc, parentIter, ih]
    cases F.parentIter d₁ v <;> rfl

private theorem parentIter_succ_left (d : ℕ) (v : Vertex W c) :
    F.parentIter (d + 1) v = (F.parent v).bind (F.parentIter d) := by
  rw [Nat.add_comm, F.parentIter_add]
  rfl

private theorem parentIter_root_eq_none (τ : Fin c → Bool) {d : ℕ} (hd : 0 < d) :
    F.parentIter d (none, τ) = none := by
  cases d with
  | zero => omega
  | succ d => rw [F.parentIter_succ_left]; rfl

/-- `v` belongs to the in-tree rooted at `(none, τ)` if iterating `parent` reaches `(none, τ)`. -/
def InTree (τ : Fin c → Bool) (v : Vertex W c) : Prop :=
  ∃ d, F.parentIter d v = some (none, τ)

theorem root_inTree (τ : Fin c → Bool) : F.InTree τ (none, τ) := ⟨0, rfl⟩

theorem inTree_of_parent {τ : Fin c → Bool} {u v : Vertex W c}
    (hp : F.parent u = some v) (hv : F.InTree τ v) : F.InTree τ u := by
  obtain ⟨d, hd⟩ := hv
  exact ⟨d + 1, by rw [F.parentIter_succ_left, hp]; exact hd⟩

/-- Structural induction on membership in the in-tree rooted at `(none, τ)`. -/
theorem InTree.induction {F : LocalCatForest W c} {τ : Fin c → Bool} {motive : Vertex W c → Prop}
    (root : motive (none, τ))
    (parent : ∀ {u v : Vertex W c}, F.parent u = some v → F.InTree τ v → motive v → motive u)
    {v : Vertex W c} (hv : F.InTree τ v) : motive v := by
  obtain ⟨d, hd⟩ := hv
  induction d generalizing v with
  | zero =>
    change some v = some (none, τ) at hd
    cases Option.some.inj hd
    exact root
  | succ d ih =>
    rw [F.parentIter_succ_left] at hd
    cases hp : F.parent v with
    | none =>
      rw [hp] at hd
      cases hd
    | some w =>
      rw [hp] at hd
      exact parent hp ⟨d, hd⟩ (ih hd)

/-- **Disjointness of rooted trees**: distinct roots `(none, τ₁)` and `(none, τ₂)`
have disjoint in-trees. -/
private theorem inTree_disjoint {τ₁ τ₂ : Fin c → Bool} {v : Vertex W c}
    (h1 : F.InTree τ₁ v) (h2 : F.InTree τ₂ v) : τ₁ = τ₂ := by
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  wlog hle : d₁ ≤ d₂ generalizing τ₁ τ₂ d₁ d₂ with H
  · exact (H d₂ hd₂ d₁ hd₁ (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [hd₁] at hd₂
    exact (Prod.mk.inj (Option.some.inj hd₂)).2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, show d₁ + k + 1 = d₁ + (k + 1) by omega, F.parentIter_add, hd₁] at hd₂
    simp [F.parentIter_root_eq_none τ₁ (Nat.succ_pos k)] at hd₂

/-- The finite set of all vertices in the in-tree rooted at `(none, τ)`. -/
noncomputable def treeFinset (τ : Fin c → Bool) : Finset (Vertex W c) :=
  open scoped Classical in Finset.univ.filter fun v => F.InTree τ v

theorem mem_treeFinset {τ : Fin c → Bool} {v : Vertex W c} :
    v ∈ F.treeFinset τ ↔ F.InTree τ v := by
  classical simp [treeFinset]

private theorem treeFinset_disjoint {τ₁ τ₂ : Fin c → Bool} (h : τ₁ ≠ τ₂) :
    Disjoint (F.treeFinset τ₁) (F.treeFinset τ₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    h (F.inTree_disjoint (F.mem_treeFinset.mp h1) (F.mem_treeFinset.mp h2))

/-- **Average tree-size bound**: summing tree sizes over all `τ : Fin c → Bool`
gives at most `(W + 1) * 2 ^ c`. -/
theorem sum_treeFinset_card_le :
    ∑ τ : Fin c → Bool, (F.treeFinset τ).card ≤ (W + 1) * 2 ^ c := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin c → Bool))) F.treeFinset :=
    fun _ _ _ _ hne => F.treeFinset_disjoint hne
  rw [← Finset.card_biUnion hdisj]
  calc (Finset.univ.biUnion F.treeFinset).card
      ≤ Fintype.card (Vertex W c) := Finset.card_le_univ _
    _ = (W + 1) * 2 ^ c := by
        simp [Vertex, Fintype.card_prod, Fintype.card_option]

/-- **Markov existence of a small tree**: whenever `W + 1 < K`, some catalyst `τ : Fin c → Bool`
has `|treeFinset τ| < K`. -/
theorem exists_treeFinset_card_lt {K : ℕ} (hK : W + 1 < K) :
    ∃ τ : Fin c → Bool, (F.treeFinset τ).card < K := by
  by_contra hall
  push Not at hall
  have hsum : K * 2 ^ c ≤ ∑ τ : Fin c → Bool, (F.treeFinset τ).card := by
    calc K * 2 ^ c = ∑ _τ : Fin c → Bool, K := by simp [mul_comm]
      _ ≤ ∑ τ : Fin c → Bool, (F.treeFinset τ).card :=
        Finset.sum_le_sum fun τ _ => hall τ
  have hle := hsum.trans F.sum_treeFinset_card_le
  have hlt : (W + 1) * 2 ^ c < K * 2 ^ c :=
    Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos c)
  omega

/-! ### Subtree Euler-tour bijection and discovery-rank compression -/

/-- Subtree of all vertices whose `parent`-chain reaches `v`. -/
private noncomputable def subtreeFinset (v : Vertex W c) : Finset (Vertex W c) :=
  open scoped Classical in Finset.univ.filter fun u => ∃ d, F.parentIter d u = some v

private theorem mem_subtreeFinset {u v : Vertex W c} :
    u ∈ F.subtreeFinset v ↔ ∃ d, F.parentIter d u = some v := by
  classical simp [subtreeFinset]

private theorem subtreeFinset_root (τ : Fin c → Bool) :
    F.subtreeFinset (none, τ) = F.treeFinset τ := by
  ext u; simp [mem_subtreeFinset, mem_treeFinset, InTree]

private theorem parentIter_ne_self_of_inTree {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {d : ℕ} (hd : 0 < d) : F.parentIter d v ≠ some v := by
  intro heq
  obtain ⟨m, hm⟩ := hv
  have hloop : ∀ r, F.parentIter (r * d) v = some v := fun r => by
    induction r with
    | zero => simp [parentIter]
    | succ r ih =>
      rw [Nat.succ_mul, F.parentIter_add, ih]
      exact heq
  have hge : m < (m + 1) * d :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hge
  have hbig := hloop (m + 1)
  rw [hk, show m + k + 1 = m + (k + 1) by omega, F.parentIter_add, hm] at hbig
  simp [F.parentIter_root_eq_none τ (Nat.succ_pos k)] at hbig

private theorem subtreeFinset_child_disjoint {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {i j : Fin (2 * W)} (hi : F.isChild v i = true)
    (hj : F.isChild v j = true) (hne : i ≠ j) :
    Disjoint (F.subtreeFinset (F.childVertex v i)) (F.subtreeFinset (F.childVertex v j)) := by
  refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
  obtain ⟨d₁, hd₁⟩ := F.mem_subtreeFinset.mp hu1
  obtain ⟨d₂, hd₂⟩ := F.mem_subtreeFinset.mp hu2
  wlog hle : d₁ ≤ d₂ generalizing i j d₁ d₂
  · exact this hj hi hne.symm hu2 hu1 d₂ hd₂ d₁ hd₁ (by omega)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [hd₁] at hd₂
    exact hne (F.childVertex_inj_on_isChild hi hj (Option.some.inj hd₂))
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, show d₁ + k + 1 = d₁ + (k + 1) by omega, F.parentIter_add, hd₁, Option.bind_some,
      F.parentIter_succ_left, F.parent_childVertex hi, Option.bind_some] at hd₂
    have hcycle : F.parentIter (k + 1) v = some v := by
      rw [parentIter, hd₂]
      exact F.parent_childVertex hj
    exact F.parentIter_ne_self_of_inTree hv (Nat.succ_pos k) hcycle

private theorem self_notMem_subtreeFinset_child {τ : Fin c → Bool} {v : Vertex W c}
    (hv : F.InTree τ v) {i : Fin (2 * W)} (hi : F.isChild v i = true) :
    v ∉ F.subtreeFinset (F.childVertex v i) := by
  intro hmem
  obtain ⟨d, hd⟩ := F.mem_subtreeFinset.mp hmem
  have hcycle : F.parentIter (d + 1) v = some v := by
    rw [parentIter, hd]
    exact F.parent_childVertex hi
  exact F.parentIter_ne_self_of_inTree hv (Nat.succ_pos d) hcycle

private def childrenList (v : Vertex W c) : List (Fin (2 * W)) :=
  (List.finRange (2 * W)).filter (F.isChild v)

private theorem mem_childrenList {v : Vertex W c} {i : Fin (2 * W)} :
    i ∈ F.childrenList v ↔ F.isChild v i = true := by
  simp [childrenList]

private theorem childrenList_nodup (v : Vertex W c) : (F.childrenList v).Nodup :=
  (List.nodup_finRange _).filter _

private theorem childrenList_sorted (v : Vertex W c) :
    (F.childrenList v).Pairwise (fun a b => a.val < b.val) :=
  (List.pairwise_lt_finRange _).filter _

private theorem subtreeFinset_eq_insert_biUnion {v : Vertex W c} :
    F.subtreeFinset v =
      insert v ((F.childrenList v).toFinset.biUnion
        fun i => F.subtreeFinset (F.childVertex v i)) := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, mem_childrenList,
    mem_subtreeFinset]
  constructor
  · rintro ⟨d, hd⟩
    cases d with
    | zero =>
      left
      exact Option.some.inj hd
    | succ d =>
      right
      rw [parentIter] at hd
      cases hpre : F.parentIter d u with
      | none => simp [hpre] at hd
      | some w =>
        simp only [hpre, Option.bind_some, parent, Option.map_eq_some_iff] at hd
        obtain ⟨⟨v', idx⟩, hpwi, rfl⟩ := hd
        obtain ⟨hch, hcv⟩ := (F.parentWithIdx_eq_some_iff).mp hpwi
        exact ⟨idx, hch, d, hcv.symm ▸ hpre⟩
  · rintro (rfl | ⟨idx, hch, d, hd⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨d + 1, by rw [parentIter, hd]; exact F.parent_childVertex hch⟩

private theorem iterate_sub_of_eq {α : Type*} {f : α → α} {x y : α} {k t : ℕ}
    (hk : f^[k] x = y) (ht : k ≤ t) : f^[t] x = f^[t - k] y := by
  conv_lhs => rw [show t = (t - k) + k by omega]
  rw [Function.iterate_add_apply, hk]

/-- Euler-tour segment property: starting at `x`, `T` steps of `tourNext` end at `y` (at step
`T - 1`), stay within `S`, and visit every `(w, dir)` with `w ∈ S`. -/
private def TourSegmentProp (x : Vertex W c × Bool) (T : ℕ) (S : Finset (Vertex W c))
    (y : Vertex W c × Bool) : Prop :=
  F.tourNext^[T - 1] x = y ∧
  (∀ t < T, (F.tourNext^[t] x).1 ∈ S) ∧
  (∀ w ∈ S, ∀ dir : Bool, ∃ t < T, F.tourNext^[t] x = (w, dir))

/-- Concatenate two adjacent Euler-tour segments linked by `F.tourNext y₁ = x₂`. -/
private theorem tourSegment_append {x₁ y₁ x₂ y₂ : Vertex W c × Bool} {T₁ T₂ : ℕ}
    {S₁ S₂ : Finset (Vertex W c)} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hlink : F.tourNext y₁ = x₂)
    (h1 : F.TourSegmentProp x₁ T₁ S₁ y₁) (h2 : F.TourSegmentProp x₂ T₂ S₂ y₂) :
    F.TourSegmentProp x₁ (T₁ + T₂) (S₁ ∪ S₂) y₂ := by
  classical
  obtain ⟨h1_end, h1_in, h1_cov⟩ := h1
  obtain ⟨h2_end, h2_in, h2_cov⟩ := h2
  have hstart : F.tourNext^[T₁] x₁ = x₂ := by
    rw [show T₁ = (T₁ - 1) + 1 by omega, Function.iterate_succ_apply', h1_end, hlink]
  refine ⟨?_, fun t ht => ?_, fun w hw dir => ?_⟩
  · rw [show T₁ + T₂ - 1 = (T₂ - 1) + T₁ by omega, Function.iterate_add_apply, hstart, h2_end]
  · by_cases hlt : t < T₁
    · exact Finset.mem_union_left _ (h1_in t hlt)
    · rw [iterate_sub_of_eq hstart (by omega)]
      exact Finset.mem_union_right _ (h2_in (t - T₁) (by omega))
  · rcases Finset.mem_union.mp hw with hw1 | hw2
    · obtain ⟨t, ht, hteq⟩ := h1_cov w hw1 dir
      exact ⟨t, by omega, hteq⟩
    · obtain ⟨t, ht, hteq⟩ := h2_cov w hw2 dir
      exact ⟨t + T₁, by omega, by rw [Function.iterate_add_apply, hstart, hteq]⟩

/-- Wrap a children-chain segment `x → y` with entering `(v, true)` at step `0` and leaving
`(v, false)` at step `T + 1`. -/
private theorem tourSegment_wrap {v : Vertex W c} {x y : Vertex W c × Bool} {T : ℕ}
    {S : Finset (Vertex W c)} (hT : 0 < T) (h0 : F.tourNext (v, true) = x)
    (hend : F.tourNext y = (v, false)) (hseg : F.TourSegmentProp x T S y) :
    F.TourSegmentProp (v, true) (T + 2) (insert v S) (v, false) := by
  obtain ⟨hseg_end, hseg_in, hseg_cov⟩ := hseg
  have hfin : F.tourNext^[T + 1] (v, true) = (v, false) := by
    rw [show T + 1 = (T - 1) + 1 + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_add_apply, Function.iterate_one, h0, hseg_end, hend]
  refine ⟨hfin, fun t ht => ?_, fun u hu dir => ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact Finset.mem_insert_self _ _
    · by_cases hlt : t ≤ T
      · rw [iterate_sub_of_eq (k := 1) (by simpa using h0) (by omega)]
        exact Finset.mem_insert_of_mem (hseg_in (t - 1) (by omega))
      · rw [show t = T + 1 by omega, hfin]
        exact Finset.mem_insert_self _ _
  · rcases Finset.mem_insert.mp hu with rfl | huS
    · cases dir
      · exact ⟨T + 1, by omega, hfin⟩
      · exact ⟨0, by omega, rfl⟩
    · obtain ⟨t, ht, hteq⟩ := hseg_cov u huS dir
      exact ⟨t + 1, by omega, by rw [Function.iterate_add_apply, Function.iterate_one, h0, hteq]⟩

/-- Euler-tour specification bundled for a single subtree rooted at `u`. -/
private abbrev SubtreeTourProp (u : Vertex W c) : Prop :=
  F.TourSegmentProp (u, true) (2 * (F.subtreeFinset u).card) (F.subtreeFinset u) (u, false)

private theorem subtreeFinset_card_pos (u : Vertex W c) : 0 < (F.subtreeFinset u).card :=
  Finset.card_pos.mpr ⟨u, F.mem_subtreeFinset.mpr ⟨0, rfl⟩⟩

/-- Induction on a nonempty suffix of `F.childrenList v` threading `tourNext` across consecutive
subtrees via `tourSegment_append`. -/
private theorem tourNext_children_chain {v : Vertex W c}
    (hsub : ∀ i ∈ F.childrenList v, F.SubtreeTourProp (F.childVertex v i)) :
    ∀ (a : Fin (2 * W)) (rest : List (Fin (2 * W))),
      (∀ i ∈ a :: rest, i ∈ F.childrenList v) →
      (a :: rest).Pairwise (fun x y => x.val < y.val) →
      (∀ j : Fin (2 * W), F.isChild v j = true →
        ∀ x ∈ a :: rest, x.val < j.val → j ∈ a :: rest) →
      F.TourSegmentProp (F.childVertex v a, true)
        (2 * ((a :: rest).map fun i => (F.subtreeFinset (F.childVertex v i)).card).sum)
        ((a :: rest).toFinset.biUnion fun i => F.subtreeFinset (F.childVertex v i))
        (F.childVertex v ((a :: rest).getLast (by simp)), false)
  | a, [], hmem, _, _ => by
    simpa using hsub a (hmem a (by simp))
  | a, b :: rest2, hmem, hpw, htail => by
    have ha_mem := hmem a (by simp)
    have hb_mem := hmem b (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hnext_ab : F.firstChildFrom v (a.val + 1) = some b := by
      refine F.firstChildFrom_eq_some_iff.mpr
        ⟨by have := hpw_cons.1 b (by simp); omega, F.mem_childrenList.mp hb_mem, fun j h1 h2 => ?_⟩
      by_contra hne
      rcases List.mem_cons.mp (htail j (Bool.eq_true_of_not_eq_false hne) a (by simp) (by omega))
        with rfl | hjr
      · omega
      · rcases List.mem_cons.mp hjr with rfl | hjr2
        · omega
        · have := (List.pairwise_cons.mp hpw_cons.2).1 j hjr2; omega
    have hstep_ab : F.tourNext (F.childVertex v a, false) = (F.childVertex v b, true) := by
      simp [tourNext, F.parentWithIdx_childVertex (F.mem_childrenList.mp ha_mem), hnext_ab]
    have hrec := tourNext_children_chain hsub b rest2
      (fun i hi => hmem i (List.mem_cons_of_mem _ hi)) hpw_cons.2
      fun j hj x hx hxj =>
        (List.mem_cons.mp (htail j hj x (List.mem_cons_of_mem _ hx) hxj)).resolve_left fun hja => by
          have := hpw_cons.1 x hx; omega
    have hpos_a : 0 < 2 * (F.subtreeFinset (F.childVertex v a)).card := by
      have := F.subtreeFinset_card_pos (F.childVertex v a); omega
    have hpos_r : 0 < 2 * ((b :: rest2).map fun i =>
        (F.subtreeFinset (F.childVertex v i)).card).sum := by
      have := F.subtreeFinset_card_pos (F.childVertex v b)
      simp only [List.map_cons, List.sum_cons]; omega
    have happ := F.tourSegment_append hpos_a hpos_r hstep_ab (hsub a ha_mem) hrec
    simpa [List.map_cons, List.sum_cons, Nat.mul_add, Finset.biUnion_insert] using happ

private theorem subtreeFinset_card_eq {τ : Fin c → Bool} {v : Vertex W c} (hv : F.InTree τ v) :
    (F.subtreeFinset v).card =
      1 + ((F.childrenList v).map fun i => (F.subtreeFinset (F.childVertex v i)).card).sum := by
  have hdisj : Set.PairwiseDisjoint (↑(F.childrenList v).toFinset)
      (fun i => F.subtreeFinset (F.childVertex v i)) := fun i hi j hj hne =>
    F.subtreeFinset_child_disjoint hv
      (F.mem_childrenList.mp (List.mem_toFinset.mp hi))
      (F.mem_childrenList.mp (List.mem_toFinset.mp hj)) hne
  have hnotmem : v ∉ (F.childrenList v).toFinset.biUnion
      (fun i => F.subtreeFinset (F.childVertex v i)) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_childrenList, not_exists, not_and]
    exact fun i hi => F.self_notMem_subtreeFinset_child hv hi
  rw [F.subtreeFinset_eq_insert_biUnion, Finset.card_insert_of_notMem hnotmem,
    Finset.card_biUnion hdisj, List.sum_toFinset _ (F.childrenList_nodup v), Nat.add_comm]

/-- **Subtree Euler-tour traversal**: starting at `(v, true)` for any `v ∈ treeFinset τ` with
subtree size `S = |subtreeFinset v|`, `tourNext` reaches `(v, false)` in `2 * S - 1` steps and
visits every `(u, dir)` with `u ∈ subtreeFinset v` during steps `0, …, 2 * S - 1`. -/
private theorem tourNext_subtree_spec {τ : Fin c → Bool} (v : Vertex W c) (hv : F.InTree τ v) :
    F.SubtreeTourProp v := by
  induction hS : (F.subtreeFinset v).card using Nat.strong_induction_on generalizing v with
  | _ S ih =>
    have hcard_eq := F.subtreeFinset_card_eq hv
    cases hcs : F.childrenList v with
    | nil =>
      have hS1 : (F.subtreeFinset v).card = 1 := by simpa [hcs] using hcard_eq
      have hfc : F.firstChildFrom v 0 = none := F.firstChildFrom_eq_none_iff.mpr fun j _ =>
        Bool.eq_false_iff.mpr fun h => by
          have hj := F.mem_childrenList.mpr h
          simp [hcs] at hj
      have hstep : F.tourNext (v, true) = (v, false) := by simp [tourNext, hfc]
      refine ⟨by simpa [hS1] using hstep, fun t ht => ?_, fun u hu dir => ?_⟩
      · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
          exact F.mem_subtreeFinset.mpr ⟨0, by simp [hstep, parentIter]⟩
      · rw [F.subtreeFinset_eq_insert_biUnion, hcs] at hu
        obtain rfl : u = v := by simpa using hu
        cases dir
        · exact ⟨1, by omega, by simpa using hstep⟩
        · exact ⟨0, by omega, rfl⟩
    | cons a rest =>
      have hsub : ∀ i ∈ F.childrenList v, F.SubtreeTourProp (F.childVertex v i) := fun i hi => by
        have hle := List.le_sum_of_mem
          (List.mem_map_of_mem (f := fun j => (F.subtreeFinset (F.childVertex v j)).card) hi)
        exact ih _ (by omega) (F.childVertex v i)
          (F.inTree_of_parent (F.parent_childVertex (F.mem_childrenList.mp hi)) hv) rfl
      have hpw := hcs ▸ F.childrenList_sorted v
      have hfc : F.firstChildFrom v 0 = some a := F.firstChildFrom_eq_some_iff.mpr
        ⟨Nat.zero_le _, F.mem_childrenList.mp (by simp [hcs]), fun j _ hj =>
          Bool.eq_false_iff.mpr fun h => by
            rcases List.mem_cons.mp (hcs ▸ F.mem_childrenList.mpr h) with rfl | hjr
            · omega
            · have := (List.pairwise_cons.mp hpw).1 j hjr
              omega⟩
      set lastC := (a :: rest).getLast (by simp)
      have hno_after : F.firstChildFrom v (lastC.val + 1) = none :=
        F.firstChildFrom_eq_none_iff.mpr fun j hj => Bool.eq_false_iff.mpr fun h =>
          have hjm : j ∈ a :: rest := hcs ▸ F.mem_childrenList.mpr h
          have hle : j ≤ lastC :=
            (hpw.imp fun {x y} (hxy : x.val < y.val) =>
              show x ≤ y from le_of_lt hxy).rel_getLast hjm
          Nat.not_lt_of_ge hle hj
      have hstep_end : F.tourNext (F.childVertex v lastC, false) = (v, false) := by
        have hlc : F.isChild v lastC = true := F.mem_childrenList.mp <| by
          rw [hcs]
          exact List.getLast_mem _
        simp [tourNext, F.parentWithIdx_childVertex hlc, hno_after]
      have hpos : 0 < 2 * ((a :: rest).map fun i =>
          (F.subtreeFinset (F.childVertex v i)).card).sum := by
        have := F.subtreeFinset_card_pos (F.childVertex v a)
        simp only [List.map_cons, List.sum_cons]
        omega
      have hwrap := F.tourSegment_wrap hpos (by simp [tourNext, hfc]) hstep_end
        (F.tourNext_children_chain hsub a rest (fun i hi => hcs ▸ hi) hpw
          (fun j hj _ _ _ => hcs ▸ F.mem_childrenList.mpr hj))
      rwa [SubtreeTourProp, show 2 * (F.subtreeFinset v).card =
          2 * ((a :: rest).map fun i => (F.subtreeFinset (F.childVertex v i)).card).sum + 2 by
          rw [hcard_eq, hcs]
          omega,
        F.subtreeFinset_eq_insert_biUnion, hcs]

/-- **Full-tree Euler-tour bijection**: starting at `x₀ = ((none, τ), true)` with
`N = |treeFinset τ|`, `tourNext` visits `(treeFinset τ) × Bool` bijectively in `2 * N` steps and
returns to `x₀` at step `2 * N`. -/
theorem tourNext_tree_spec (τ : Fin c → Bool) :
    let N := (F.treeFinset τ).card
    let x₀ : Vertex W c × Bool := ((none, τ), true)
    F.tourNext^[2 * N] x₀ = x₀ ∧
    (∀ t < 2 * N, (F.tourNext^[t] x₀).1 ∈ F.treeFinset τ) ∧
    (∀ t₁ < 2 * N, ∀ t₂ < 2 * N, F.tourNext^[t₁] x₀ = F.tourNext^[t₂] x₀ → t₁ = t₂) ∧
    (∀ u ∈ F.treeFinset τ, ∀ dir : Bool, ∃ t < 2 * N, F.tourNext^[t] x₀ = (u, dir)) := by
  intro N x₀
  have hroot : F.InTree τ (none, τ) := F.root_inTree τ
  obtain ⟨hend, hin, hcov⟩ := F.tourNext_subtree_spec (none, τ) hroot
  rw [F.subtreeFinset_root] at hend hin hcov
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨(none, τ), F.mem_treeFinset.mpr hroot⟩
  have hwrap : F.tourNext ((none, τ), false) = x₀ := by simp [tourNext, parentWithIdx, x₀]
  have hret : F.tourNext^[2 * N] x₀ = x₀ := by
    rw [show 2 * N = (2 * N - 1) + 1 by omega, Function.iterate_succ_apply', hend, hwrap]
  let g : Fin (2 * N) → F.treeFinset τ × Bool := fun t =>
    (⟨(F.tourNext^[t.val] x₀).1, hin t.val t.isLt⟩, (F.tourNext^[t.val] x₀).2)
  have hsurj : Function.Surjective g := fun ⟨⟨u, hu⟩, dir⟩ => by
    obtain ⟨t, ht, hteq⟩ := hcov u hu dir
    exact ⟨⟨t, ht⟩, by simp [g, x₀, hteq]⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsurj, by simp [Fintype.card_prod, N, mul_comm]⟩).1
  refine ⟨hret, hin, fun t₁ ht₁ t₂ ht₂ heq => ?_, hcov⟩
  exact congrArg Fin.val (hinj (show g ⟨t₁, ht₁⟩ = g ⟨t₂, ht₂⟩ by simp [g, heq]))

/-- For `1 ≤ t < 2 * N`, the Euler tour from `((none, τ), true)` never visits any root-entering
state `((none, _), true)`. -/
theorem tourNext_ne_root_true {τ : Fin c → Bool} {t : ℕ}
    (ht0 : 0 < t) (htN : t < 2 * (F.treeFinset τ).card) :
    ¬ (tourCode (F.tourNext^[t] ((none, τ), true)) = none ∧
      (F.tourNext^[t] ((none, τ), true)).2 = true) := by
  rintro ⟨hnone, hdir⟩
  obtain ⟨_, hin, hinj, _⟩ := F.tourNext_tree_spec τ
  have hmem : (F.tourNext^[t] ((none, τ), true)).1 ∈ F.treeFinset τ := hin t htN
  rcases h1 : (F.tourNext^[t] ((none, τ), true)).1 with ⟨o, σ⟩
  obtain rfl : o = none := by
    have hpair : F.tourNext^[t] ((none, τ), true) = ((o, σ), true) := Prod.ext h1 hdir
    rwa [hpair, tourCode_mk] at hnone
  have hσ : σ = τ := F.inTree_disjoint (F.root_inTree σ) (F.mem_treeFinset.mp (h1 ▸ hmem))
  have := hinj t htN 0 (by omega) (Prod.ext (hσ ▸ h1) hdir)
  omega

/-- Number of entering (`dir = true`) states encountered at steps `1, …, t` of `tourNext`
from `x`. -/
@[expose] def enterCount (F : LocalCatForest W c) (x : Vertex W c × Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => enterCount F x t + if (F.tourNext^[t + 1] x).2 then 1 else 0

theorem enterCount_mono (x : Vertex W c × Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    F.enterCount x t₁ ≤ F.enterCount x t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private theorem enterCount_strictMono_of_true (x : Vertex W c × Bool) {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht₂ : (F.tourNext^[t₂] x).2 = true) :
    F.enterCount x t₁ < F.enterCount x t₂ := by
  have h1 := F.enterCount_mono x (show t₁ ≤ t₂ - 1 by omega)
  have h2 : F.enterCount x t₂ = F.enterCount x (t₂ - 1) + 1 := by
    conv_lhs => rw [show t₂ = (t₂ - 1) + 1 by omega]
    rw [enterCount, show t₂ - 1 + 1 = t₂ by omega, ht₂]; rfl
  omega

theorem enterCount_le_step (x : Vertex W c × Bool) (t : ℕ) : F.enterCount x t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [enterCount]; split_ifs <;> omega

/-- Exact DFS stack-depth conservation law for `tourNext` from `((none, τ), true)`:
for every `t : ℕ`, the visited vertex remains in `treeFinset τ` at depth `d` and satisfies
`2 * enterCount x₀ t + (if dir then 0 else 1) = t + d` (including across wrap-around). -/
private theorem tourNext_depth_balance (τ : Fin c → Bool) (t : ℕ) :
    let x := F.tourNext^[t] ((none, τ), true)
    ∃ d, F.parentIter d x.1 = some (none, τ) ∧
      2 * F.enterCount ((none, τ), true) t + (if x.2 then 0 else 1) = t + d := by
  induction t with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨d, hd, hbal⟩ := ih
    rcases hx : F.tourNext^[t] ((none, τ), true) with ⟨v, dir⟩
    rw [hx] at hd hbal
    rw [enterCount, Function.iterate_succ_apply', hx]
    cases dir with
    | true =>
      dsimp only [tourNext]
      rcases Option.eq_none_or_eq_some (F.firstChildFrom v 0) with hfc | ⟨idx, hfc⟩
      · refine ⟨d, by simpa [hfc] using hd, ?_⟩
        simp only [hfc, ↓reduceIte, Bool.false_eq_true] at hbal ⊢
        omega
      · have hch := (F.firstChildFrom_eq_some_iff.mp hfc).2.1
        refine ⟨d + 1, ?_, ?_⟩
        · simp only [hfc, F.parentIter_succ_left, F.parent_childVertex hch]
          exact hd
        · simp only [hfc, ↓reduceIte] at hbal ⊢
          omega
    | false =>
      dsimp only [tourNext]
      rcases Option.eq_none_or_eq_some (F.parentWithIdx v) with hp | ⟨⟨p, idx⟩, hp⟩
      · refine ⟨d, by simpa [hp] using hd, ?_⟩
        simp only [hp, ↓reduceIte, Bool.false_eq_true] at hbal ⊢
        omega
      · cases d with
        | zero =>
          obtain rfl : v = (none, τ) := Option.some.inj hd
          simp [parentWithIdx] at hp
        | succ d' =>
          have hpar : F.parent v = some p := by
            rw [parent, hp]
            rfl
          rw [F.parentIter_succ_left, hpar] at hd
          rcases Option.eq_none_or_eq_some (F.firstChildFrom p (idx.val + 1)) with hnx | ⟨idx', hnx⟩
          · refine ⟨d', by simpa [hp, hnx] using hd, ?_⟩
            simp only [hp, hnx, ↓reduceIte, Bool.false_eq_true] at hbal ⊢
            omega
          · have hch' := (F.firstChildFrom_eq_some_iff.mp hnx).2.1
            refine ⟨d' + 1, ?_, ?_⟩
            · simp only [hp, hnx, F.parentIter_succ_left, F.parent_childVertex hch']
              exact hd
            · simp only [hp, hnx, ↓reduceIte, Bool.false_eq_true] at hbal ⊢
              omega

/-- Every step of `tourNext` from `((none, τ), true)` remains inside `treeFinset τ`. -/
theorem tourNext_iterate_mem_treeFinset (τ : Fin c → Bool) (t : ℕ) :
    (F.tourNext^[t] ((none, τ), true)).1 ∈ F.treeFinset τ := by
  obtain ⟨d, hd, _⟩ := F.tourNext_depth_balance τ t
  exact F.mem_treeFinset.mpr ⟨d, hd⟩

/-- Total number of `(_, true)` states in steps `1, …, 2 * N - 1` equals `N - 1`. -/
theorem enterCount_full_tree (τ : Fin c → Bool) :
    F.enterCount ((none, τ), true) (2 * (F.treeFinset τ).card - 1) =
      (F.treeFinset τ).card - 1 := by
  have hNpos : 0 < (F.treeFinset τ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τ)⟩
  have hend := (F.tourNext_subtree_spec (none, τ) (F.root_inTree τ)).1
  rw [F.subtreeFinset_root] at hend
  obtain ⟨d, hd, hbal⟩ := F.tourNext_depth_balance τ (2 * (F.treeFinset τ).card - 1)
  rw [hend] at hd hbal
  have hd0 : d = 0 := by
    by_contra hne
    have := F.parentIter_root_eq_none τ (Nat.pos_of_ne_zero hne)
    rw [this] at hd; cases hd
  simp only [hd0, Bool.false_eq_true, ↓reduceIte, add_zero] at hbal
  omega

/-- **Step bound by pre-order rank**: for every `t : ℕ`, any entering state at step `t` satisfies
`t ≤ 2 * enterCount ((none, τ), true) t`. In particular, reaching any rank `r < K` takes fewer
than `2 * K` Euler-tour steps even when `|treeFinset τ|` is exponentially large. -/
theorem step_le_two_mul_enterCount {τ : Fin c → Bool} {t : ℕ}
    (hdir : (F.tourNext^[t] ((none, τ), true)).2 = true) :
    t ≤ 2 * F.enterCount ((none, τ), true) t := by
  obtain ⟨d, _, hbal⟩ := F.tourNext_depth_balance τ t
  simp only [hdir, ↓reduceIte, add_zero] at hbal
  omega

/-- **Pre-order discovery-rank bijection**: for every `r < |treeFinset τ|`, there is a unique
step `t < 2 * |treeFinset τ|` with `(tourNext^[t] x₀).2 = true` and `enterCount x₀ t = r`. -/
theorem existsUnique_tourStep_of_rank (τ : Fin c → Bool) {r : ℕ}
    (hr : r < (F.treeFinset τ).card) :
    ∃! t, t < 2 * (F.treeFinset τ).card ∧
      (F.tourNext^[t] ((none, τ), true)).2 = true ∧
      F.enterCount ((none, τ), true) t = r := by
  set N := (F.treeFinset τ).card
  set x₀ : Vertex W c × Bool := ((none, τ), true)
  have hreach : ∀ k ≤ 2 * N - 1, ∀ m ≤ F.enterCount x₀ k,
      ∃ t ≤ k, (F.tourNext^[t] x₀).2 = true ∧ F.enterCount x₀ t = m := fun k => by
    induction k with
    | zero => intro _ m hm; exact ⟨0, le_rfl, rfl, by simp [enterCount] at hm ⊢; omega⟩
    | succ k ih =>
      intro hk m hm
      rw [enterCount] at hm
      by_cases hle : m ≤ F.enterCount x₀ k
      · obtain ⟨t, ht, hdir, hcnt⟩ := ih (by omega) m hle
        exact ⟨t, by omega, hdir, hcnt⟩
      · cases hdir : (F.tourNext^[k + 1] x₀).2 with
        | false => simp only [hdir, Bool.false_eq_true, ↓reduceIte, add_zero] at hm; omega
        | true =>
          simp only [hdir, ↓reduceIte] at hm
          exact ⟨k + 1, le_rfl, hdir, by rw [enterCount, hdir]; simp; omega⟩
  obtain ⟨t, ht, hdir, hcnt⟩ :=
    hreach (2 * N - 1) le_rfl r (by rw [F.enterCount_full_tree]; omega)
  refine ⟨t, ⟨by omega, hdir, hcnt⟩, fun t' ⟨_, hdir', hcnt'⟩ => ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exact absurd (hcnt'.trans hcnt.symm) (ne_of_lt (F.enterCount_strictMono_of_true x₀ hlt hdir))
  · rfl
  · exact absurd (hcnt.trans hcnt'.symm) (ne_of_lt (F.enterCount_strictMono_of_true x₀ hgt hdir'))

/-- **Unwind counter**: starting from `x`, count `(_, true)` states encountered during `s` backward
`tourPrev` steps (counting `x` at step `0`, up to step `s - 1`). -/
@[expose] def unwindCount (F : LocalCatForest W c) (x : Vertex W c × Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => unwindCount F x s + if (F.tourPrev^[s] x).2 then 1 else 0

/-- Stepping `unwindCount` from the left peels off the initial direction bit `x.2`. -/
theorem unwindCount_succ_left (x : Vertex W c × Bool) (s : ℕ) :
    F.unwindCount x (s + 1) = (if x.2 then 1 else 0) + F.unwindCount (F.tourPrev x) s := by
  induction s with
  | zero => simp [unwindCount]; rfl
  | succ s ih =>
    rw [unwindCount, ih, unwindCount, Function.iterate_succ_apply]
    omega

/-- **Exact compress-and-unwind round-trip**: for any `t < 2 * |treeFinset τ|`
starting at `x₀ = ((none, τ), true)`, walking backward `t` steps via `tourPrev` from
`x = tourNext^[t] x₀` returns identically to `x₀` (never hitting any root-entering state earlier)
and accumulates `unwindCount x t = enterCount x₀ t`. -/
theorem tour_unwind_spec (τ : Fin c → Bool) {t : ℕ}
    (ht : t < 2 * (F.treeFinset τ).card) :
    let x₀ : Vertex W c × Bool := ((none, τ), true)
    let x := F.tourNext^[t] x₀
    F.tourPrev^[t] x = x₀ ∧
    (∀ s < t, ¬ (tourCode (F.tourPrev^[s] x) = none ∧ (F.tourPrev^[s] x).2 = true)) ∧
    F.unwindCount x t = F.enterCount x₀ t := by
  intro x₀ x
  have hprev_eq : ∀ s ≤ t, F.tourPrev^[s] x = F.tourNext^[t - s] x₀ := fun s hs => by
    conv_lhs => dsimp only [x]; rw [show t = s + (t - s) by omega, Function.iterate_add_apply]
    exact F.tourPrev_iterate_tourNext s _
  refine ⟨F.tourPrev_iterate_tourNext t x₀, fun s hs => ?_, ?_⟩
  · rw [hprev_eq s hs.le]
    exact F.tourNext_ne_root_true (by omega) (by omega)
  · suffices ∀ s ≤ t, F.unwindCount x s + F.enterCount x₀ (t - s) = F.enterCount x₀ t by
      simpa [enterCount] using this t le_rfl
    intro s
    induction s with
    | zero => intro _; simp [unwindCount]
    | succ s ih =>
      intro hs
      rw [unwindCount, hprev_eq s (by omega)]
      have hstep : F.enterCount x₀ (t - s) =
          F.enterCount x₀ (t - (s + 1)) + if (F.tourNext^[t - s] x₀).2 then 1 else 0 := by
        conv_lhs => rw [show t - s = (t - (s + 1)) + 1 by omega]
        rw [enterCount, show t - (s + 1) + 1 = t - s by omega]
      have := ih (by omega); omega

/-- **Pre-order vertex rank existence on `treeFinset τ`**: every `v ∈ treeFinset τ` has a
pre-order rank `r < |treeFinset τ|` realized at a tour step `t < 2 * |treeFinset τ|`. -/
theorem exists_rank_of_mem_treeFinset {τ : Fin c → Bool} {v : Vertex W c}
    (hv : v ∈ F.treeFinset τ) :
    ∃ r < (F.treeFinset τ).card, ∃ t < 2 * (F.treeFinset τ).card,
      F.tourNext^[t] ((none, τ), true) = (v, true) ∧
      F.enterCount ((none, τ), true) t = r := by
  obtain ⟨_, _, _, hcov⟩ := F.tourNext_tree_spec τ
  obtain ⟨t, ht, hteq⟩ := hcov v hv true
  have hNpos : 0 < (F.treeFinset τ).card := Finset.card_pos.mpr ⟨_, hv⟩
  have hle := F.enterCount_mono ((none, τ), true) (show t ≤ 2 * (F.treeFinset τ).card - 1 by omega)
  rw [F.enterCount_full_tree] at hle
  exact ⟨F.enterCount ((none, τ), true) t, by omega, t, ht, hteq, rfl⟩

end LocalCatForest

end Cslib.Complexity.CatalyticStep
