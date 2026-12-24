/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Basic
public import CslibFrontier.Computability.CellProbe.DecisionTree
public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.FinsetCard
import Mathlib.LinearAlgebra.Lagrange

/-!
# Static Deterministic Cell-Probe Schemes, Local-Map Duality, and Space Lower Bounds

This module formalizes Yao's static cell-probe model [Yao1981], [Miltersen1999] directly atop
`Cslib.CellProbe.Mem` and `Cslib.CellProbe.ProbeTree` from
`CslibFrontier.Computability.CellProbe.Defs`, establishes the exact structural duality between
static cell-probe data structures and `t`-local maps (the foundational duality underlying
[KortenPitassiImpagliazzo2025], ECCC TR25-030), and proves three strictly layered static space lower
bounds:

1. **Adaptive-to-bounded-locality and non-adaptive compilation:**
   * Every adaptive `t`-probe `ProbeTree S w α` reads/writes cells inside a fixed universe
     `t.allPossibleCells` of cardinality at most
     `adaptiveCellCap w t = ∑ k ∈ range t, (2 ^ w) ^ k` (`ProbeTree.card_allPossibleCells_le`),
     and `t.eval` depends only on `t.allPossibleCells`
     (`ProbeTree.dependsOn_eval_allPossibleCells`).
   * `NonAdaptiveStaticScheme D Q A S w t` models static schemes where each query reads `t` fixed
     cells `cells q : Fin t → Fin S` and applies an arbitrary decoder `decode q`. It compiles
     faithfully into a read-only depth-`t` `StaticScheme` (`NonAdaptiveStaticScheme.toStaticScheme`)
     and characterizes `StaticScheme.IsNonAdaptive t` exactly when `0 < S ∨ t = 0`.
2. **Static cell-probe ↔ `t`-local range-compression duality:**
   * `exists_nonAdaptive_solves_iff_exists_wordLocal_covers`: a static problem `f : D → Q → A` has
     a non-adaptive `t`-probe scheme on `Mem S w` if and only if there exists a `t`-local map
     `G : Mem S w → (Q → A)` (`IsWordLocal G t`) whose range covers `Set.range f`.
   * `not_solves_of_avoided_vector` and `not_solves_adaptive_of_avoided_vector`: if every `t`-local
     (respectively `adaptiveCellCap w t`-local) map avoids at least one answer table `f d`, then no
     corresponding static scheme solves `f`.
3. **Layered static space lower bounds and explicit `K`-surjective witness (`polyEvalModP`):**
   * **Trivial pigeonhole baseline (`staticScheme_pigeonhole_space_lb`):**
     `(Finset.univ.image f).card ≤ (2 ^ w) ^ S` (so `S * w ≥ log₂ |range f|`, independent of `|Q|`).
   * **Explicit `K`-surjective static problem (`polyEvalModP`):** evaluation of degree-`< K`
     polynomials over `ZMod p` (`p` prime, `N ≤ p`) at `0, …, N - 1`, outputting `1` iff the value
     equals `1`. It has `|D| = p ^ K` (`log₂ |D| = K * log₂ p`) and is `K`-surjective by Lagrange
     interpolation (`polyEvalModP_isKSurjective`).
   * **Classical Siegel-style cell-sampling baseline (`siegel_cell_sampling_lb`,
     `siegel_cell_sampling_pow_lb`, after Siegel 1989/2004):**
     for any `K`-surjective `f : D → BitString N`, any
     `NonAdaptiveStaticScheme D (Fin N) Bool S w t` solving `f`, and any `t ≤ r ≤ S` with
     `r * w < K`, `N * r.descFactorial t < K * S.descFactorial t` and
     `N * (r + 1 - t) ^ t < K * S ^ t` (giving `S = Ω(N ^ (1 / t) * K ^ (1 - 1 / t) / w)`).
     `staticScheme_cell_sampling_lb_of_adaptiveCellCap` records the naive flattening corollary
     for adaptive depth-`t` schemes via `T = ProbeTree.adaptiveCellCap w t = ∑ k < t, (2 ^ w) ^ k`
     (not exponent-`t` adaptive Siegel cell sampling): even at `w = 1` it degrades the exponent
     to `1 / (2 ^ t - 1)`, and it collapses to a trivial arithmetic inequality whenever
     `w * T ≥ N` (in particular for all `t ≥ 2` when `2 ^ w ≥ N`, `N ≥ 2`), being non-trivial
     only in the small-`(w, t)` regime `w * T < N`.
   * **Restricted `t = 2, w = 1` non-adaptive quadratic-break space lower bound
     (`static_cellProbe_twoProbe_quadratic_break_lb`):** for any `K`-surjective
     `f : D → BitString N` with `4 * (Nat.log 2 S + 1) + 2 ≤ K` (in particular
     `4 * (Nat.log 2 N + 1) + 2 ≤ K`, realized by `polyEvalModP` with `log₂ |D| = O(log² N)`),
     every non-adaptive `2`-probe `1`-bit `NonAdaptiveStaticScheme D (Fin N) Bool S 1 2` solving
     `f` satisfies **`N ≤ 3 * S`** (i.e. `S ≥ N / 3`), quadratically beating Siegel's
     `Ω(√(N * K))` exponent `1 / 2` to `1` and exponentially beating pigeonhole's `O(log² N)`.
     **Scope note:** this girth/bicycle bound covers only the `t = 2, w = 1` non-adaptive regime;
     the general word-size `w ≥ 2` `t = 2` lower bounds and unrestricted `t ≥ 4` static cell-probe
     bounds of [KortenPitassiImpagliazzo2025] are not formalized here.

## References

* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
* [O. Korten, T. Pitassi, R. Impagliazzo, *Stronger Cell Probe Lower Bounds via Local
  PRGs*][KortenPitassiImpagliazzo2025]
* After A. Siegel, *On Universal Classes of Extremely Random Constant-Time Hash Functions*
  (FOCS 1989 / SIAM J. Comput. 2004).
-/

public section

namespace Cslib.CellProbe

open Cslib Finset

/-! ### Part 1: Read-only trees, adaptive dependency caps, and non-adaptive tuple reads -/

namespace ProbeTree

variable {S S' w : ℕ} {α β : Type}

/-- Predicate stating that a `ProbeTree` performs only `.read` probes (no `.write` nodes). -/
@[expose] def IsReadOnly : ProbeTree S w α → Prop
  | .pure _ => True
  | .liftBind (.read _) k => ∀ v, IsReadOnly (k v)
  | .liftBind (.write _ _) _ => False

@[simp]
theorem isReadOnly_pure (a : α) : (pure a : ProbeTree S w α).IsReadOnly :=
  trivial

@[simp]
theorem isReadOnly_read (i : Fin S) : (read i : ProbeTree S w _).IsReadOnly :=
  fun _ => trivial

theorem isReadOnly_map (f : α → β) {t : ProbeTree S w α} (ht : t.IsReadOnly) :
    (f <$> t).IsReadOnly := by
  induction t with
  | pure a => exact trivial
  | liftBind q cont ih =>
    cases q with
    | read i =>
      intro v
      exact ih v (ht v)
    | write i v => exact False.elim ht

theorem isReadOnly_bind {t : ProbeTree S w α} {k : α → ProbeTree S w β}
    (ht : t.IsReadOnly) (hk : ∀ a, (k a).IsReadOnly) :
    (t >>= k).IsReadOnly := by
  induction t with
  | pure a => exact hk a
  | liftBind q cont ih =>
    cases q with
    | read i =>
      intro v
      exact ih v (ht v)
    | write i v => exact False.elim ht

/-- A read-only `ProbeTree` leaves memory unchanged. -/
theorem nextMem_eq_of_isReadOnly {t : ProbeTree S w α} (ht : t.IsReadOnly) (m : Mem S w) :
    t.nextMem m = m := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i => exact ih (m i) (ht (m i)) m
    | write i v => exact False.elim ht

/-- Every static Boolean `DecisionTree` embedded via `ofDecisionTree` is read-only. -/
theorem ofDecisionTree_isReadOnly {S : ℕ} {α : Type} (t : DecisionTree (Fin S) α) :
    (ofDecisionTree t).IsReadOnly := by
  induction t with
  | leaf a => exact trivial
  | node i ifFalse ifTrue ihF ihT =>
    refine isReadOnly_bind (isReadOnly_read i) fun v => ?_
    split_ifs
    · exact ihT
    · exact ihF

/-- The union of all cell indices touched along any branch of a `ProbeTree`. -/
@[expose] def allPossibleCells : ProbeTree S w α → Finset (Fin S)
  | .pure _ => ∅
  | .liftBind (.read i) k => insert i (Finset.univ.biUnion fun v => allPossibleCells (k v))
  | .liftBind (.write i _) k => insert i (allPossibleCells (k PUnit.unit))

@[simp]
theorem allPossibleCells_pure (a : α) : (pure a : ProbeTree S w α).allPossibleCells = ∅ :=
  rfl

@[simp]
theorem allPossibleCells_read (i : Fin S) :
    (read i : ProbeTree S w _).allPossibleCells = {i} := by
  change insert i (Finset.univ.biUnion fun _ : BitVec w => (∅ : Finset (Fin S))) = {i}
  ext x
  simp

@[simp]
theorem allPossibleCells_map (f : α → β) (t : ProbeTree S w α) :
    (f <$> t).allPossibleCells = t.allPossibleCells := by
  induction t with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change insert i (Finset.univ.biUnion fun v => allPossibleCells (f <$> cont v)) =
        insert i (Finset.univ.biUnion fun v => allPossibleCells (cont v))
      simp only [ih]
    | write i v =>
      change insert i (allPossibleCells (f <$> cont PUnit.unit)) =
        insert i (allPossibleCells (cont PUnit.unit))
      rw [ih PUnit.unit]

theorem allPossibleCells_padCells (h : S ≤ S') (t : ProbeTree S w α) :
    (t.padCells h).allPossibleCells = t.allPossibleCells.image (Fin.castLE h) := by
  induction t with
  | pure a => simp [padCells, allPossibleCells]
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change insert (Fin.castLE h i)
          (Finset.univ.biUnion fun v => allPossibleCells (padCells h (cont v))) =
        (insert i (Finset.univ.biUnion fun v => allPossibleCells (cont v))).image (Fin.castLE h)
      ext x
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, ih]
      constructor
      · rintro (rfl | ⟨v, a, ha, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨a, Or.inr ⟨v, ha⟩, rfl⟩
      · rintro ⟨a, rfl | ⟨v, ha⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v, a, ha, rfl⟩
    | write i v =>
      change insert (Fin.castLE h i) (allPossibleCells (padCells h (cont PUnit.unit))) =
        (insert i (allPossibleCells (cont PUnit.unit))).image (Fin.castLE h)
      rw [Finset.image_insert, ih PUnit.unit]

/-- Along every memory `m`, the probed cells lie inside `t.allPossibleCells`. -/
theorem probedCells_subset_allPossibleCells (t : ProbeTree S w α) (m : Mem S w) :
    t.probedCells m ⊆ t.allPossibleCells := by
  induction t generalizing m with
  | pure a => exact Finset.Subset.refl _
  | liftBind q cont ih =>
    cases q with
    | read i =>
      intro j hj
      change j ∈ insert i (probedCells (cont (m i)) m) at hj
      change j ∈ insert i (Finset.univ.biUnion fun v => allPossibleCells (cont v))
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨m i, Finset.mem_univ _, ih (m i) m hj'⟩)
    | write i v =>
      intro j hj
      change j ∈ insert i (probedCells (cont PUnit.unit) (Function.update m i v)) at hj
      change j ∈ insert i (allPossibleCells (cont PUnit.unit))
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih PUnit.unit (Function.update m i v) hj')

/-- Every `ProbeTree`'s return value `t.eval` semantically depends only on `t.allPossibleCells`. -/
theorem dependsOn_eval_allPossibleCells (t : ProbeTree S w α) :
    DependsOn t.eval (t.allPossibleCells : Set (Fin S)) := by
  intro m₁ m₂ hagree
  have hprobed : ∀ i ∈ t.probedCells m₁, m₂ i = m₁ i := by
    intro i hi
    exact (hagree i (t.probedCells_subset_allPossibleCells m₁ hi)).symm
  exact ((t.run_eq_of_eq_on_probedCells hprobed).1).symm

/-- Maximum number of distinct cells reachable in an adaptive `w`-bit `ProbeTree` of depth `t`:
`adaptiveCellCap w t = 1 + 2 ^ w + (2 ^ w) ^ 2 + … + (2 ^ w) ^ (t - 1)`. -/
@[expose] def adaptiveCellCap (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 1 + (2 ^ w) * adaptiveCellCap w t

theorem adaptiveCellCap_mono (w : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    adaptiveCellCap w t₁ ≤ adaptiveCellCap w t₂ := by
  have hstep : ∀ k, adaptiveCellCap w k ≤ adaptiveCellCap w (k + 1) := by
    intro k
    induction k with
    | zero => simp [adaptiveCellCap]
    | succ m ihm =>
      rw [adaptiveCellCap, adaptiveCellCap]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ w) ihm) 1
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (hstep k)

/-- Closed-form geometric sum representation `adaptiveCellCap w t = ∑ k ∈ range t, (2 ^ w) ^ k`. -/
theorem adaptiveCellCap_eq_sum (w t : ℕ) :
    adaptiveCellCap w t = ∑ k ∈ Finset.range t, (2 ^ w) ^ k := by
  induction t with
  | zero => simp [adaptiveCellCap]
  | succ t ih =>
    rw [adaptiveCellCap, ih, Finset.sum_range_succ']
    simp only [pow_zero, Finset.mul_sum]
    rw [Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']

/-- Exact telescoping identity `(2 ^ w - 1) * adaptiveCellCap w t = (2 ^ w) ^ t - 1` for `w ≥ 1`. -/
theorem mul_adaptiveCellCap (w t : ℕ) :
    (2 ^ w - 1) * adaptiveCellCap w t = (2 ^ w) ^ t - 1 := by
  induction t with
  | zero => simp [adaptiveCellCap]
  | succ t ih =>
    rw [adaptiveCellCap, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih]
    have hpos : 1 ≤ (2 ^ w) ^ t := Nat.one_le_pow t (2 ^ w) (Nat.two_pow_pos w)
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_succ']
    have hle : 2 ^ w ≤ (2 ^ w) ^ (t + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right _ hpos
    omega

/-- At word length `w = 0`, `adaptiveCellCap 0 t = t`. -/
theorem adaptiveCellCap_zero_word (t : ℕ) : adaptiveCellCap 0 t = t := by
  simp [adaptiveCellCap_eq_sum]

/-- Every adaptive `ProbeTree S w α` touches at most `adaptiveCellCap w t.depth` distinct cells
across all possible branches. -/
theorem card_allPossibleCells_le (t : ProbeTree S w α) :
    t.allPossibleCells.card ≤ adaptiveCellCap w t.depth := by
  induction t with
  | pure a => simp [allPossibleCells, depth, adaptiveCellCap]
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change (insert i
          (Finset.univ.biUnion fun v : BitVec w => allPossibleCells (cont v))).card ≤
        adaptiveCellCap w (Finset.univ.sup (fun v : BitVec w => depth (cont v)) + 1)
      set d := Finset.univ.sup fun v : BitVec w => depth (cont v)
      rw [adaptiveCellCap]
      have hins := Finset.card_insert_le i
        (Finset.univ.biUnion fun v : BitVec w => allPossibleCells (cont v))
      have hbi : (Finset.univ.biUnion fun v : BitVec w => allPossibleCells (cont v)).card ≤
          ∑ v : BitVec w, (allPossibleCells (cont v)).card := Finset.card_biUnion_le
      have hsum : (∑ v : BitVec w, (allPossibleCells (cont v)).card) ≤
          ∑ _v : BitVec w, adaptiveCellCap w d := by
        refine Finset.sum_le_sum fun v _ => ?_
        exact (ih v).trans (adaptiveCellCap_mono w
          (Finset.le_sup (f := fun u : BitVec w => depth (cont u)) (Finset.mem_univ v)))
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, smul_eq_mul] at hsum
      omega
    | write i v =>
      change (insert i (allPossibleCells (cont PUnit.unit))).card ≤
        adaptiveCellCap w (depth (cont PUnit.unit) + 1)
      rw [adaptiveCellCap]
      have hins := Finset.card_insert_le i (allPossibleCells (cont PUnit.unit))
      have hsub := ih PUnit.unit
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have hmul : adaptiveCellCap w (depth (cont PUnit.unit)) ≤
          2 ^ w * adaptiveCellCap w (depth (cont PUnit.unit)) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)
      omega

/-- Non-adaptively read a fixed `t`-tuple of cells `c : Fin t → Fin S` and return their `w`-bit
words. -/
@[expose] def readTuple {S w : ℕ} : ∀ {t : ℕ}, (Fin t → Fin S) →
    ProbeTree S w (Fin t → BitVec w)
  | 0, _ => pure Fin.elim0
  | _ + 1, c => do
      let v ← read (c 0)
      let rest ← readTuple (fun i => c i.succ)
      pure (Fin.cons v rest)

@[simp]
theorem run_readTuple {S w : ℕ} : ∀ {t : ℕ} (c : Fin t → Fin S) (m : Mem S w),
    (readTuple c).run m = (fun i => m (c i), m)
  | 0, _, m => by
    simp only [readTuple, run_pure, Prod.mk.injEq, and_true]
    funext i
    exact Fin.elim0 i
  | t + 1, c, m => by
    simp only [readTuple, run_bind, run_read, run_readTuple, run_pure, Prod.mk.injEq, and_true]
    funext i
    refine Fin.cases rfl (fun j => rfl) i

@[simp]
theorem eval_readTuple {S w t : ℕ} (c : Fin t → Fin S) (m : Mem S w) :
    (readTuple c).eval m = fun i => m (c i) := by
  simp [eval, run_readTuple]

@[simp]
theorem depth_readTuple {S w : ℕ} : ∀ {t : ℕ} (c : Fin t → Fin S),
    (readTuple c : ProbeTree S w _).depth = t
  | 0, _ => rfl
  | t + 1, c => by
    change Finset.univ.sup (fun v : BitVec w =>
      depth ((readTuple (w := w) fun i => c i.succ) >>=
        fun rest => pure (Fin.cons (α := fun _ => BitVec w) v rest))) + 1 = t + 1
    have hsub : ∀ v : BitVec w,
        depth ((readTuple (w := w) fun i => c i.succ) >>=
          fun rest => pure (Fin.cons (α := fun _ => BitVec w) v rest)) = t := by
      intro v
      have hmap : ((readTuple (w := w) fun i => c i.succ) >>=
            fun rest => pure (Fin.cons (α := fun _ => BitVec w) v rest)) =
          (Fin.cons (α := fun _ => BitVec w) v <$> readTuple (w := w) (fun i => c i.succ)) := by
        rw [bind_pure_comp]
      rw [hmap, depth_map, depth_readTuple]
    simp only [hsub]
    have hne : (Finset.univ : Finset (BitVec w)).Nonempty :=
      ⟨0, Finset.mem_univ _⟩
    rw [Finset.sup_const hne]

theorem isReadOnly_readTuple {S w : ℕ} : ∀ {t : ℕ} (c : Fin t → Fin S),
    (readTuple c : ProbeTree S w _).IsReadOnly
  | 0, _ => trivial
  | _ + 1, c =>
    isReadOnly_bind (isReadOnly_read (c 0)) fun _ =>
      isReadOnly_bind (isReadOnly_readTuple (fun i => c i.succ)) fun _ => trivial

theorem allPossibleCells_readTuple {S w : ℕ} : ∀ {t : ℕ} (c : Fin t → Fin S),
    (readTuple c : ProbeTree S w _).allPossibleCells = Finset.univ.image c
  | 0, c => by
    ext x
    simp [readTuple]
  | t + 1, c => by
    have hbind : ∀ v : BitVec w,
        allPossibleCells ((readTuple (w := w) fun i => c i.succ) >>=
          fun rest => pure (Fin.cons (α := fun _ => BitVec w) v rest)) =
          allPossibleCells (readTuple (w := w) fun i => c i.succ) := fun v => by
      rw [bind_pure_comp, allPossibleCells_map]
    change insert (c 0) (Finset.univ.biUnion fun v : BitVec w =>
      allPossibleCells ((readTuple (w := w) fun i => c i.succ) >>=
        fun rest => pure (Fin.cons (α := fun _ => BitVec w) v rest))) =
      Finset.univ.image c
    simp only [hbind, allPossibleCells_readTuple]
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      exists_const, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

end ProbeTree

/-! ### Part 2: Static deterministic cell-probe schemes & non-adaptive characterization -/

/-- A static deterministic cell-probe data structure with `S` cells of `w`-bit words for a static
problem with database space `D`, query space `Q`, and answer type `A` [Yao1981], [Miltersen1999].
Each database `d : D` is preprocessed into `encode d : Mem S w`, and each query `q : Q` is answered
by executing the adaptive cell-probe tree `query q : ProbeTree S w A`. -/
structure StaticScheme (D Q A : Type) (S w : ℕ) where
  /-- Preprocessing function mapping each database to `S` cells of `w`-bit words. -/
  encode : D → Mem S w
  /-- Adaptive cell-probe decision tree executed to answer query `q`. -/
  query : Q → ProbeTree S w A

namespace StaticScheme

variable {D Q A : Type} {S S' w t : ℕ}

/-- Answer produced by `P` on database `d` and query `q`. -/
@[expose] def answer (P : StaticScheme D Q A S w) (d : D) (q : Q) : A :=
  (P.query q).eval (P.encode d)

/-- `P` solves the static problem `f : D → Q → A` if `P.answer d q = f d q` for all `d, q`. -/
@[expose] def Solves (P : StaticScheme D Q A S w) (f : D → Q → A) : Prop :=
  ∀ d q, P.answer d q = f d q

/-- Worst-case probe-depth bound `≤ t` across all queries. -/
@[expose] def DepthBounded (P : StaticScheme D Q A S w) (t : ℕ) : Prop :=
  ∀ q, (P.query q).depth ≤ t

/-- Read-only predicate: no query tree performs any write probe. -/
@[expose] def ReadOnly (P : StaticScheme D Q A S w) : Prop :=
  ∀ q, (P.query q).IsReadOnly

/-- The induced query-table map `Mem S w → (Q → A)` evaluating every query tree on memory `m`. -/
@[expose] def tableMap (P : StaticScheme D Q A S w) : Mem S w → (Q → A) :=
  fun m q => (P.query q).eval m

theorem tableMap_encode_eq {P : StaticScheme D Q A S w} {f : D → Q → A}
    (h : P.Solves f) (d : D) :
    P.tableMap (P.encode d) = f d := by
  funext q
  exact h d q

/-- Semantic non-adaptive `t`-locality: each query's answer on `Mem S w` depends on a fixed set of
at most `t` cells (independent of cell contents). -/
@[expose] def IsNonAdaptive (P : StaticScheme D Q A S w) (t : ℕ) : Prop :=
  ∀ q : Q, ∃ I : Finset (Fin S), I.card ≤ t ∧
    DependsOn (fun m => (P.query q).eval m) (I : Set (Fin S))

/-- Pad a `StaticScheme` from `S` cells to `S'` cells (`S ≤ S'`). -/
@[expose] def padCells (h : S ≤ S') (P : StaticScheme D Q A S w) : StaticScheme D Q A S' w where
  encode d := padMem (P.encode d)
  query q := (P.query q).padCells h

theorem padCells_solves (h : S ≤ S') {P : StaticScheme D Q A S w} {f : D → Q → A}
    (hsol : P.Solves f) : (P.padCells h).Solves f := by
  intro d q
  simp only [padCells, answer, ProbeTree.eval, ProbeTree.run_padCells]
  exact hsol d q

theorem padCells_depthBounded (h : S ≤ S') {P : StaticScheme D Q A S w}
    (hdep : P.DepthBounded t) : (P.padCells h).DepthBounded t := by
  intro q
  simpa only [padCells, ProbeTree.depth_padCells] using hdep q

end StaticScheme

/-- A non-adaptive `t`-probe static cell-probe scheme with `S` cells of `w`-bit words: each query
`q` probes a fixed `t`-tuple of cells `cells q : Fin t → Fin S` and applies an arbitrary post-
processing decoder `decode q`. Repeated probes can pad shorter tuples when `0 < S`.
If `S = 0`, `t > 0`, and `Q` is nonempty, no address tuple exists, even though
`StaticScheme.IsNonAdaptive` permits a constant query using the empty support. -/
structure NonAdaptiveStaticScheme (D Q A : Type) (S w t : ℕ) where
  /-- Preprocessing function mapping each database to `S` cells of `w`-bit words. -/
  encode : D → Mem S w
  /-- Fixed `t` cell addresses read on query `q`. -/
  cells : Q → Fin t → Fin S
  /-- Arbitrary decoding function mapping the `t` read words to the query answer. -/
  decode : Q → (Fin t → BitVec w) → A

namespace NonAdaptiveStaticScheme

variable {D Q A : Type} {S w t : ℕ}

/-- Answer produced by a non-adaptive static scheme `P` on database `d` and query `q`. -/
@[expose] def answer (P : NonAdaptiveStaticScheme D Q A S w t) (d : D) (q : Q) : A :=
  P.decode q (fun i => P.encode d (P.cells q i))

/-- `P` solves `f : D → Q → A` iff `P.answer d q = f d q` for all `d, q`. -/
@[expose] def Solves (P : NonAdaptiveStaticScheme D Q A S w t) (f : D → Q → A) : Prop :=
  ∀ d q, P.answer d q = f d q

/-- The query-table map `Mem S w → (Q → A)` induced by `P`. -/
@[expose] def tableMap (P : NonAdaptiveStaticScheme D Q A S w t) : Mem S w → (Q → A) :=
  fun m q => P.decode q (fun i => m (P.cells q i))

/-- Compile a `NonAdaptiveStaticScheme` into a read-only depth-`t` `StaticScheme`. -/
@[expose] def toStaticScheme (P : NonAdaptiveStaticScheme D Q A S w t) :
    StaticScheme D Q A S w where
  encode := P.encode
  query q := P.decode q <$> ProbeTree.readTuple (P.cells q)

theorem toStaticScheme_tableMap (P : NonAdaptiveStaticScheme D Q A S w t) :
    P.toStaticScheme.tableMap = P.tableMap := by
  funext m q
  simp [toStaticScheme, StaticScheme.tableMap, tableMap, ProbeTree.eval]

theorem toStaticScheme_solves (P : NonAdaptiveStaticScheme D Q A S w t) {f : D → Q → A} :
    P.toStaticScheme.Solves f ↔ P.Solves f := by
  constructor <;> intro h d q
  · simpa [toStaticScheme, StaticScheme.answer, answer, ProbeTree.eval] using h d q
  · simpa [toStaticScheme, StaticScheme.answer, answer, ProbeTree.eval] using h d q

theorem toStaticScheme_depthBounded (P : NonAdaptiveStaticScheme D Q A S w t) :
    P.toStaticScheme.DepthBounded t := by
  intro q
  simp [toStaticScheme]

theorem toStaticScheme_readOnly (P : NonAdaptiveStaticScheme D Q A S w t) :
    P.toStaticScheme.ReadOnly := by
  intro q
  exact ProbeTree.isReadOnly_map _ (ProbeTree.isReadOnly_readTuple (P.cells q))

theorem toStaticScheme_isNonAdaptive (P : NonAdaptiveStaticScheme D Q A S w t) :
    P.toStaticScheme.IsNonAdaptive t := by
  intro q
  refine ⟨Finset.univ.image (P.cells q), ?_, fun m₁ m₂ hagree => ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · simp only [toStaticScheme, ProbeTree.eval, ProbeTree.run_map, ProbeTree.run_readTuple]
    congr 1
    funext i
    exact hagree (P.cells q i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end NonAdaptiveStaticScheme

/-! ### Part 3: `t`-local maps on `Mem S w` and exact duality with static cell-probe schemes -/

/-- A map `G : Mem S w → (Q → A)` is `t`-local (`IsWordLocal G t`) if every output coordinate `q`
semantically depends on a fixed subset of at most `t` memory cells. -/
@[expose] def IsWordLocal {S w : ℕ} {Q A : Type} (G : Mem S w → (Q → A)) (t : ℕ) : Prop :=
  ∀ q : Q, ∃ I : Finset (Fin S), I.card ≤ t ∧ DependsOn (fun m => G m q) (I : Set (Fin S))

theorem IsWordLocal.mono {S w t₁ t₂ : ℕ} {Q A : Type} {G : Mem S w → (Q → A)}
    (hG : IsWordLocal G t₁) (hle : t₁ ≤ t₂) : IsWordLocal G t₂ := by
  intro q
  obtain ⟨I, hI, hdep⟩ := hG q
  exact ⟨I, hI.trans hle, hdep⟩

/-- Bridge to 1-bit Boolean maps (`Mem S 1 ≃ BitString S`) via `Cslib.CellProbe.memToBool` and
`Cslib.CellProbe.boolToMem` from `CslibFrontier.Computability.CellProbe.DecisionTree`. -/
theorem isWordLocal_one_iff_bitString {S t : ℕ} {Q A : Type} (G : Mem S 1 → (Q → A)) :
    IsWordLocal G t ↔
      ∀ q : Q, ∃ I : Finset (Fin S), I.card ≤ t ∧
        DependsOn (fun x : BitString S => G (boolToMem x) q) (I : Set (Fin S)) := by
  constructor
  · intro h q
    obtain ⟨I, hI, hdep⟩ := h q
    refine ⟨I, hI, fun x₁ x₂ hagree => hdep fun i hi => ?_⟩
    simp only [boolToMem, hagree i hi]
  · intro h q
    obtain ⟨I, hI, hdep⟩ := h q
    refine ⟨I, hI, fun m₁ m₂ hagree => ?_⟩
    have h1 := boolToMem_memToBool m₁
    have h2 := boolToMem_memToBool m₂
    rw [← h1, ← h2]
    exact hdep fun i hi => by simp only [memToBool, hagree i hi]

/-- Every adaptive `t`-probe `StaticScheme` induces an `(adaptiveCellCap w t)`-local map. -/
theorem StaticScheme.isWordLocal_tableMap_of_depthBounded {D Q A : Type} {S w t : ℕ}
    (P : StaticScheme D Q A S w) (hdep : P.DepthBounded t) :
    IsWordLocal P.tableMap (ProbeTree.adaptiveCellCap w t) := by
  intro q
  refine ⟨(P.query q).allPossibleCells, ?_, (P.query q).dependsOn_eval_allPossibleCells⟩
  exact (P.query q).card_allPossibleCells_le.trans (ProbeTree.adaptiveCellCap_mono w (hdep q))

/-- Every `NonAdaptiveStaticScheme` induces a `t`-local map. -/
theorem NonAdaptiveStaticScheme.isWordLocal_tableMap {D Q A : Type} {S w t : ℕ}
    (P : NonAdaptiveStaticScheme D Q A S w t) :
    IsWordLocal P.tableMap t := by
  rw [← P.toStaticScheme_tableMap]
  exact P.toStaticScheme_isNonAdaptive

/-- Any `StaticScheme` solving `f` compresses `Set.range f` into `Set.range P.tableMap`. -/
theorem StaticScheme.range_subset_tableMap_of_solves {D Q A : Type} {S w : ℕ}
    {P : StaticScheme D Q A S w} {f : D → Q → A} (hsol : P.Solves f) :
    Set.range f ⊆ Set.range P.tableMap := by
  rintro y ⟨d, rfl⟩
  exact ⟨P.encode d, P.tableMap_encode_eq hsol d⟩

/-- Any `NonAdaptiveStaticScheme` solving `f` compresses `Set.range f` into
`Set.range P.tableMap`. -/
theorem NonAdaptiveStaticScheme.range_subset_tableMap_of_solves {D Q A : Type} {S w t : ℕ}
    {P : NonAdaptiveStaticScheme D Q A S w t} {f : D → Q → A} (hsol : P.Solves f) :
    Set.range f ⊆ Set.range P.tableMap := by
  rw [← P.toStaticScheme_tableMap]
  exact P.toStaticScheme.range_subset_tableMap_of_solves (P.toStaticScheme_solves.mpr hsol)

/-- Helper: surject a finite set `I : Finset (Fin S)` of cardinality `≤ t` onto `Fin t → Fin S`
whenever `0 < S ∨ t = 0`. -/
private theorem exists_tuple_covering_finset {S t : ℕ} (hSt : 0 < S ∨ t = 0)
    (I : Finset (Fin S)) (hI : I.card ≤ t) :
    ∃ c : Fin t → Fin S, ∀ x ∈ I, ∃ i : Fin t, c i = x := by
  classical
  rcases hSt with hS | rfl
  · let e : Fin I.card ≃ I := I.equivFin.symm
    refine ⟨fun i => if hi : i.val < I.card then (e ⟨i.val, hi⟩).val else ⟨0, hS⟩, fun x hx => ?_⟩
    let j : Fin I.card := I.equivFin ⟨x, hx⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hI⟩, ?_⟩
    have hj : (⟨j.val, j.isLt⟩ : Fin I.card) = j := Fin.eta j _
    simp only [j.isLt, ↓reduceDIte, hj, e, j, Equiv.symm_apply_apply]
  · refine ⟨Fin.elim0, fun x hx => ?_⟩
    have h0 : I.card = 0 := Nat.eq_zero_of_le_zero hI
    exact absurd (Finset.card_pos.mpr ⟨x, hx⟩) (by omega)

/-- Every `t`-local map `G : Mem S w → (Q → A)` can be factored through a fixed `t`-tuple of cells
`cells q : Fin t → Fin S` and decoder `decode q` whenever `0 < S ∨ t = 0`. -/
theorem exists_tuple_factor_of_isWordLocal {S w t : ℕ} {Q A : Type}
    (hSt : 0 < S ∨ t = 0) {G : Mem S w → (Q → A)} (hG : IsWordLocal G t) :
    ∃ (cells : Q → Fin t → Fin S) (decode : Q → (Fin t → BitVec w) → A),
      ∀ m q, decode q (fun i => m (cells q i)) = G m q := by
  classical
  have hq : ∀ q : Q, ∃ (c : Fin t → Fin S) (dec : (Fin t → BitVec w) → A),
      ∀ m : Mem S w, dec (fun i => m (c i)) = G m q := by
    intro q
    obtain ⟨I, hI, hdep⟩ := hG q
    obtain ⟨c, hc⟩ := exists_tuple_covering_finset hSt I hI
    let dec : (Fin t → BitVec w) → A := fun vals =>
      if hex : ∃ m : Mem S w, (fun i => m (c i)) = vals then
        G (Classical.choose hex) q
      else
        G (zeroMem S w) q
    refine ⟨c, dec, fun m => ?_⟩
    have hex : ∃ m' : Mem S w, (fun i => m' (c i)) = fun i => m (c i) := ⟨m, rfl⟩
    simp only [dec, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    refine hdep fun x hx => ?_
    obtain ⟨i, rfl⟩ := hc x hx
    exact congrFun hspec i
  exact ⟨fun q => (hq q).choose, fun q => (hq q).choose_spec.choose,
    fun m q => (hq q).choose_spec.choose_spec m⟩

/-- Any semantically `IsNonAdaptive t` `StaticScheme` compiles to a `NonAdaptiveStaticScheme` with
identical `tableMap` and `Solves` whenever `0 < S ∨ t = 0`. -/
theorem StaticScheme.exists_nonAdaptive_eq_tableMap {D Q A : Type} {S w t : ℕ}
    (hSt : 0 < S ∨ t = 0) (P : StaticScheme D Q A S w) (hna : P.IsNonAdaptive t) :
    ∃ P' : NonAdaptiveStaticScheme D Q A S w t,
      P'.encode = P.encode ∧ P'.tableMap = P.tableMap := by
  obtain ⟨cells, decode, hfac⟩ := exists_tuple_factor_of_isWordLocal hSt hna
  refine ⟨⟨P.encode, cells, decode⟩, rfl, ?_⟩
  funext m q
  exact hfac m q

/-- **Exact Static Cell-Probe ↔ `t`-Local Range-Compression Duality**
(after [KortenPitassiImpagliazzo2025], ECCC TR25-030): when `0 < S ∨ t = 0`, a static problem
`f : D → Q → A` admits a non-adaptive `t`-probe static scheme with `S` cells of `w`-bit words if
and only if there exists a `t`-local map `G : Mem S w → (Q → A)` covering `Set.range f`. -/
theorem exists_nonAdaptive_solves_iff_exists_wordLocal_covers {D Q A : Type} {S w t : ℕ}
    (hSt : 0 < S ∨ t = 0) (f : D → Q → A) :
    (∃ P : NonAdaptiveStaticScheme D Q A S w t, P.Solves f) ↔
      (∃ G : Mem S w → (Q → A), IsWordLocal G t ∧ Set.range f ⊆ Set.range G) := by
  classical
  constructor
  · rintro ⟨P, hsol⟩
    exact ⟨P.tableMap, P.isWordLocal_tableMap, P.range_subset_tableMap_of_solves hsol⟩
  · rintro ⟨G, hloc, hcov⟩
    obtain ⟨cells, decode, hfac⟩ := exists_tuple_factor_of_isWordLocal hSt hloc
    let enc : D → Mem S w := fun d => Classical.choose (hcov ⟨d, rfl⟩)
    refine ⟨⟨enc, cells, decode⟩, fun d q => ?_⟩
    dsimp only [NonAdaptiveStaticScheme.answer]
    rw [hfac (enc d) q]
    exact congrFun (Classical.choose_spec (hcov ⟨d, rfl⟩)) q

/-- **Avoidance-to-Lower-Bound Duality (Non-Adaptive):** if every `t`-local map
`G : Mem S w → (Q → A)` avoids at least one answer table `f d`, then no non-adaptive `t`-probe
static scheme on `Mem S w` solves `f`. -/
theorem not_solves_of_avoided_vector {D Q A : Type} {S w t : ℕ} {f : D → Q → A}
    (havoid : ∀ G : Mem S w → (Q → A), IsWordLocal G t → ∃ d : D, f d ∉ Set.range G)
    (P : NonAdaptiveStaticScheme D Q A S w t) : ¬ P.Solves f := by
  intro hsol
  obtain ⟨d, hd⟩ := havoid P.tableMap P.isWordLocal_tableMap
  exact hd (P.range_subset_tableMap_of_solves hsol ⟨d, rfl⟩)

/-- **Avoidance-to-Lower-Bound Duality (Adaptive):** if every `(adaptiveCellCap w t)`-local map
avoids at least one answer table `f d`, then no adaptive depth-`t` `StaticScheme` on `Mem S w`
solves `f`. -/
theorem not_solves_adaptive_of_avoided_vector {D Q A : Type} {S w t : ℕ} {f : D → Q → A}
    (havoid : ∀ G : Mem S w → (Q → A),
      IsWordLocal G (ProbeTree.adaptiveCellCap w t) → ∃ d : D, f d ∉ Set.range G)
    (P : StaticScheme D Q A S w) (hdep : P.DepthBounded t) : ¬ P.Solves f := by
  intro hsol
  obtain ⟨d, hd⟩ := havoid P.tableMap (P.isWordLocal_tableMap_of_depthBounded hdep)
  exact hd (P.range_subset_tableMap_of_solves hsol ⟨d, rfl⟩)

/-! ### Part 4: Pigeonhole baseline, `K`-surjectivity, and explicit `polyEvalModP` -/

/-- **Trivial pigeonhole space lower bound:** any `StaticScheme D Q A S w` solving `f : D → Q → A`
must have at least as many memory configurations `(2 ^ w) ^ S` as distinct answer tables in `f`. -/
theorem staticScheme_pigeonhole_space_lb {D Q A : Type} [Fintype D] [DecidableEq (Q → A)]
    {S w : ℕ} (P : StaticScheme D Q A S w) {f : D → Q → A} (hsol : P.Solves f) :
    (Finset.univ.image f).card ≤ (2 ^ w) ^ S := by
  classical
  calc (Finset.univ.image f).card
      ≤ (Finset.univ.image P.tableMap).card := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨P.encode d, Finset.mem_univ _, P.tableMap_encode_eq hsol d⟩
    _ ≤ (Finset.univ : Finset (Mem S w)).card := Finset.card_image_le
    _ = (2 ^ w) ^ S := by rw [Finset.card_univ, card_mem]

/-- When `f : D → Q → A` is injective, pigeonhole gives `Fintype.card D ≤ (2 ^ w) ^ S`
(equivalently `Nat.clog (2 ^ w) (Fintype.card D) ≤ S` for `w ≥ 1`). -/
theorem staticScheme_pigeonhole_of_injective {D Q A : Type} [Fintype D] {S w : ℕ}
    (P : StaticScheme D Q A S w) {f : D → Q → A} (hsol : P.Solves f)
    (hinj : Function.Injective f) :
    Fintype.card D ≤ (2 ^ w) ^ S := by
  classical
  have h := staticScheme_pigeonhole_space_lb P hsol
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h

/-- A Boolean static problem `f : D → BitString N` is `K`-surjective (`IsKSurjective f K`) if
for every subset `J` of at most `K` queries, every Boolean answer pattern on `J` is realized by
some database `d : D`. -/
@[expose] def IsKSurjective {D : Type} {N : ℕ} (f : D → BitString N) (K : ℕ) : Prop :=
  ∀ (J : Finset (Fin N)), J.card ≤ K →
    ∀ target : J → Bool, ∃ d : D, ∀ q : J, f d q.val = target q

theorem IsKSurjective.mono {D : Type} {N K₁ K₂ : ℕ} {f : D → BitString N}
    (h : IsKSurjective f K₂) (hle : K₁ ≤ K₂) : IsKSurjective f K₁ :=
  fun J hJ => h J (hJ.trans hle)

/-- **Explicit `K`-surjective static problem (`polyEvalModP`):**
databases are degree-`< K` polynomials over `ZMod p` (`Fin K → ZMod p`, cardinality `p ^ K`),
queries are points `q : Fin N` (`N ≤ p`), and the Boolean answer tests whether the polynomial
evaluates to `1 : ZMod p` at `q`. -/
@[expose] def polyEvalModP (p K N : ℕ) : (Fin K → ZMod p) → BitString N :=
  fun coeffs q => decide ((∑ i : Fin K, coeffs i * (q.val : ZMod p) ^ i.val) = 1)

theorem card_domain_polyEvalModP (p K : ℕ) [NeZero p] :
    Fintype.card (Fin K → ZMod p) = p ^ K := by
  simp [ZMod.card]

/-- By Lagrange interpolation over `ZMod p`, `polyEvalModP p K N` is `K`-surjective whenever `p` is
prime and `N ≤ p`. -/
theorem polyEvalModP_isKSurjective {p K N : ℕ} [Fact p.Prime] (hN : N ≤ p) :
    IsKSurjective (polyEvalModP p K N) K := by
  intro J hJK target
  by_cases hJne : J.Nonempty
  · let nodes : J → ZMod p := fun q => (q.val.val : ZMod p)
    have hinj : Set.InjOn nodes ↑(Finset.univ : Finset J) := by
      intro q₁ _ q₂ _ heq
      have h1 : q₁.val.val < p := lt_of_lt_of_le q₁.val.isLt hN
      have h2 : q₂.val.val < p := lt_of_lt_of_le q₂.val.isLt hN
      have hv1 : (nodes q₁).val = q₁.val.val := ZMod.val_natCast_of_lt h1
      have hv2 : (nodes q₂).val = q₂.val.val := ZMod.val_natCast_of_lt h2
      have hval : q₁.val.val = q₂.val.val := by rw [← hv1, ← hv2, heq]
      exact Subtype.ext (Fin.ext hval)
    let vals : J → ZMod p := fun q => if target q then 1 else 0
    let poly : Polynomial (ZMod p) := Lagrange.interpolate Finset.univ nodes vals
    have hdeg_lt : poly.degree < (Finset.univ : Finset J).card :=
      Lagrange.degree_interpolate_lt vals hinj
    have hcard_J : (Finset.univ : Finset J).card = J.card := by simp
    have hcoeff_zero : ∀ n, K ≤ n → poly.coeff n = 0 := by
      intro n hn
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hlt : poly.degree < (K : WithBot ℕ) :=
        lt_of_lt_of_le hdeg_lt (by rw [hcard_J]; exact_mod_cast hJK)
      exact lt_of_lt_of_le hlt (by exact_mod_cast hn)
    let coeffs : Fin K → ZMod p := fun i => poly.coeff i.val
    refine ⟨coeffs, fun q => ?_⟩
    have heval : (∑ i : Fin K, coeffs i * (q.val.val : ZMod p) ^ i.val) = poly.eval (nodes q) := by
      rw [Polynomial.eval_eq_sum_range' (n := K) (by
        by_cases hp0 : poly = 0
        · rw [hp0, Polynomial.natDegree_zero]
          have hpos : 0 < J.card := Finset.card_pos.mpr hJne
          omega
        · rw [Polynomial.degree_eq_natDegree hp0, hcard_J] at hdeg_lt
          have hnat : poly.natDegree < J.card := WithBot.coe_lt_coe.mp hdeg_lt
          omega)]
      rw [Fin.sum_univ_eq_sum_range (fun i => poly.coeff i * (q.val.val : ZMod p) ^ i)]
    have hat : poly.eval (nodes q) = vals q :=
      Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_univ q)
    dsimp only [polyEvalModP]
    rw [heval, hat]
    cases htb : target q
    · simp [vals, htb]
    · simp [vals, htb]
  · refine ⟨fun _ => 0, fun q => ?_⟩
    exact absurd ⟨q.val, q.property⟩ hJne

/-! ### Part 5: Classical Siegel-style cell-sampling space lower bound -/

/-- Set of queries in `Fin N` whose `t` probed cells all fall inside cell subset `C ⊆ Fin S`. -/
@[expose] def resolvedQueries {D A : Type} {N S w t : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin N) A S w t) (C : Finset (Fin S)) : Finset (Fin N) :=
  Finset.univ.filter fun q => ∀ i : Fin t, P.cells q i ∈ C

private theorem choose_sub_le_choose_sub {S r a b : ℕ} (hab : a ≤ b) (hbr : b ≤ r) (hrS : r ≤ S) :
    Nat.choose (S - b) (r - b) ≤ Nat.choose (S - a) (r - a) := by
  induction hab with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i m
    have hstep : Nat.choose (S - (m + 1)) (r - (m + 1)) ≤ Nat.choose (S - m) (r - m) := by
      have hm1 : S - m = (S - (m + 1)) + 1 := by omega
      have hm2 : r - m = (r - (m + 1)) + 1 := by omega
      rw [hm1, hm2, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    exact hstep.trans (ih (by omega))

/-- Exact cell-sampling averaging lemma: for any `NonAdaptiveStaticScheme` with `t ≤ r ≤ S`, there
exists an `r`-cell subset `C ⊆ Fin S` resolving at least `N * C(S - t, r - t) / C(S, r)` queries. -/
theorem exists_cellSubset_resolving_many {D A : Type} {N S w t r : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin N) A S w t) (htr : t ≤ r) (hrS : r ≤ S) :
    ∃ C : Finset (Fin S), C.card = r ∧
      N * Nat.choose (S - t) (r - t) ≤ (resolvedQueries P C).card * Nat.choose S r := by
  classical
  let univR := Finset.powersetCard r (Finset.univ : Finset (Fin S))
  have hcard_univR : univR.card = Nat.choose S r := by
    simp [univR]
  have hsum_eq : ∑ C ∈ univR, (resolvedQueries P C).card =
      ∑ q : Fin N, (univR.filter fun C => Finset.univ.image (P.cells q) ⊆ C).card := by
    simp only [resolvedQueries, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    have hiff : (∀ i : Fin t, P.cells q i ∈ C) ↔ Finset.univ.image (P.cells q) ⊆ C := by
      simp [Finset.subset_iff]
    simp [hiff]
  have hsum_ge : N * Nat.choose (S - t) (r - t) ≤ ∑ C ∈ univR, (resolvedQueries P C).card := by
    rw [hsum_eq]
    calc N * Nat.choose (S - t) (r - t)
        = ∑ _q : Fin N, Nat.choose (S - t) (r - t) := by simp
      _ ≤ ∑ q : Fin N, (univR.filter fun C => Finset.univ.image (P.cells q) ⊆ C).card := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hcard_q : (Finset.univ.image (P.cells q)).card ≤ t :=
            Finset.card_image_le.trans (by simp)
          rw [Finset.card_powersetCard_filter_subset (Finset.subset_univ _) (hcard_q.trans htr),
            Finset.card_univ, Fintype.card_fin]
          exact choose_sub_le_choose_sub hcard_q htr hrS
  have hne : univR.Nonempty := by
    rw [← Finset.card_pos, hcard_univR]
    exact Nat.choose_pos hrS
  obtain ⟨C, hCmem, hCmax⟩ :=
    Finset.exists_max_image univR (fun C => (resolvedQueries P C).card) hne
  refine ⟨C, (Finset.mem_powersetCard.mp hCmem).2, ?_⟩
  have hle_max : ∑ C' ∈ univR, (resolvedQueries P C').card ≤
      univR.card * (resolvedQueries P C).card := by
    calc ∑ C' ∈ univR, (resolvedQueries P C').card
        ≤ ∑ _C' ∈ univR, (resolvedQueries P C).card :=
          Finset.sum_le_sum fun C' hC' => hCmax C' hC'
      _ = univR.card * (resolvedQueries P C).card := by simp
  rw [hcard_univR, Nat.mul_comm] at hle_max
  exact hsum_ge.trans hle_max

/-- On any `K`-surjective problem solved by `P`, no cell subset `C` of size `r` with `r * w < K`
can resolve `K` or more queries. -/
theorem card_resolvedQueries_lt_of_isKSurjective {D : Type} {N S w t K : ℕ}
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S w t) (hsol : P.Solves f)
    (C : Finset (Fin S)) (hCw : C.card * w < K) :
    (resolvedQueries P C).card < K := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hge
  let phi : ((i : C) → BitVec w) → (J → Bool) := fun snap q =>
    P.decode q.val (fun k => snap ⟨P.cells q.val k, (Finset.mem_filter.mp (hJsub q.property)).2 k⟩)
  have hsurj : Function.Surjective phi := by
    intro target
    obtain ⟨d, hd⟩ := hf J (le_of_eq hJcard) target
    refine ⟨restrictMem (P.encode d) C, ?_⟩
    funext q
    rw [← hd q, ← hsol d q.val]
    rfl
  have hcard_le : Fintype.card (J → Bool) ≤ Fintype.card ((i : C) → BitVec w) :=
    Fintype.card_le_of_surjective phi hsurj
  simp only [Fintype.card_pi, Fintype.card_bool, card_bitVec, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, hJcard] at hcard_le
  rw [← pow_mul, Nat.mul_comm w C.card] at hcard_le
  have hlt : 2 ^ (C.card * w) < 2 ^ K := Nat.pow_lt_pow_right one_lt_two hCw
  omega

private theorem descFactorial_succ_left {n t : ℕ} (hn : 1 ≤ n) :
    n.descFactorial (t + 1) = n * (n - 1).descFactorial t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using Nat.succ_descFactorial_succ m t

/-- Exact binomial–falling-factorial identity:
`C(S, r) * r.descFactorial t = C(S - t, r - t) * S.descFactorial t` for `t ≤ r ≤ S`. -/
private theorem choose_mul_descFactorial {S r t : ℕ} (htr : t ≤ r) (hrS : r ≤ S) :
    Nat.choose S r * r.descFactorial t = Nat.choose (S - t) (r - t) * S.descFactorial t := by
  induction t generalizing S r with
  | zero => simp
  | succ t ih =>
    have hstep1 : Nat.choose S r * r = S * Nat.choose (S - 1) (r - 1) := by
      obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq S' r').symm
    rw [descFactorial_succ_left (by omega : 1 ≤ r), descFactorial_succ_left (by omega : 1 ≤ S)]
    calc Nat.choose S r * (r * (r - 1).descFactorial t)
        = (Nat.choose S r * r) * (r - 1).descFactorial t := by ring
      _ = S * (Nat.choose (S - 1) (r - 1) * (r - 1).descFactorial t) := by rw [hstep1]; ring
      _ = S * (Nat.choose ((S - 1) - t) ((r - 1) - t) * (S - 1).descFactorial t) := by
          rw [ih (by omega) (by omega)]
      _ = Nat.choose (S - (t + 1)) (r - (t + 1)) * (S * (S - 1).descFactorial t) := by
          have hsubS : (S - 1) - t = S - (t + 1) := by omega
          have hsubr : (r - 1) - t = r - (t + 1) := by omega
          rw [hsubS, hsubr]; ring

/-- **Classical Siegel-style cell-sampling static lower bound** (after A. Siegel, *On Universal
Classes of Extremely Random Constant-Time Hash Functions*, FOCS 1989 / SIAM J. Comput. 2004):
for any `K`-surjective problem `f : D → BitString N` (`0 < K`), any non-adaptive `t`-probe scheme
`P` with `S` cells of `w`-bit words solving `f`, and any sample size `r` with `t ≤ r ≤ S` and
`r * w < K`, `N * r.descFactorial t < K * S.descFactorial t`. -/
theorem siegel_cell_sampling_lb {D : Type} {N S w t K r : ℕ}
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S w t) (hsol : P.Solves f)
    (htr : t ≤ r) (hrS : r ≤ S) (hrw : r * w < K) :
    N * r.descFactorial t < K * S.descFactorial t := by
  obtain ⟨C, hCcard, havg⟩ := exists_cellSubset_resolving_many P htr hrS
  have hlt : (resolvedQueries P C).card < K :=
    card_resolvedQueries_lt_of_isKSurjective hf P hsol C (by rwa [hCcard])
  have hpos : 0 < Nat.choose S r := Nat.choose_pos hrS
  have hstrict : N * Nat.choose (S - t) (r - t) < K * Nat.choose S r :=
    lt_of_le_of_lt havg (Nat.mul_lt_mul_of_pos_right hlt hpos)
  have hmul : N * (Nat.choose (S - t) (r - t) * S.descFactorial t) <
      K * (Nat.choose S r * S.descFactorial t) := by
    have hdf : 0 < S.descFactorial t := Nat.descFactorial_pos.mpr (htr.trans hrS)
    have h1 := Nat.mul_lt_mul_of_pos_right hstrict hdf
    simpa [Nat.mul_assoc] using h1
  rw [← choose_mul_descFactorial htr hrS] at hmul
  have hmul' : (N * r.descFactorial t) * Nat.choose S r <
      (K * S.descFactorial t) * Nat.choose S r := by
    linarith
  exact Nat.lt_of_mul_lt_mul_right hmul'

private theorem pow_le_descFactorial {r t : ℕ} (htr : t ≤ r) :
    (r + 1 - t) ^ t ≤ r.descFactorial t := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    rw [descFactorial_succ_left (by omega : 1 ≤ r), pow_succ']
    have h1 : r + 1 - (t + 1) ≤ r := by omega
    have h2 : (r + 1 - (t + 1)) ^ t ≤ (r - 1).descFactorial t := by
      have hsub : r + 1 - (t + 1) = (r - 1) + 1 - t := by omega
      rw [hsub]
      exact ih (by omega)
    exact Nat.mul_le_mul h1 h2

/-- **Siegel cell-sampling power inequality:** under the hypotheses of `siegel_cell_sampling_lb`,
`N * (r + 1 - t) ^ t < K * S ^ t` (yielding `S = Ω(N ^ (1 / t) * K ^ (1 - 1 / t) / w)`). -/
theorem siegel_cell_sampling_pow_lb {D : Type} {N S w t K r : ℕ}
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S w t) (hsol : P.Solves f)
    (htr : t ≤ r) (hrS : r ≤ S) (hrw : r * w < K) :
    N * (r + 1 - t) ^ t < K * S ^ t := by
  have h1 := siegel_cell_sampling_lb hf P hsol htr hrS hrw
  have h2 : N * (r + 1 - t) ^ t ≤ N * r.descFactorial t :=
    Nat.mul_le_mul_left N (pow_le_descFactorial htr)
  have h3 : K * S.descFactorial t ≤ K * S ^ t :=
    Nat.mul_le_mul_left K (Nat.descFactorial_le_pow S t)
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 h3)

/-- **Naive flattening corollary of `siegel_cell_sampling_pow_lb` for adaptive depth-`t` schemes**
(not exponent-`t` adaptive Siegel cell sampling): flattening an adaptive depth-`t` `StaticScheme`
via `ProbeTree.adaptiveCellCap w t` yields a non-adaptive `T`-probe scheme with
`T = ProbeTree.adaptiveCellCap w t = ∑ k ∈ range t, (2 ^ w) ^ k`, so under `T ≤ r ≤ S` and
`r * w < K`, every such scheme solving a `K`-surjective problem obeys
`N * (r + 1 - T) ^ T < K * S ^ T`.

Unlike true adaptive Siegel cell sampling (which preserves exponent `t`), this naive flattening
degrades the exponent even for `w = 1` to `1 / (2 ^ t - 1)`, and collapses to a trivial arithmetic
inequality whenever `w * T ≥ N` (in particular for all `t ≥ 2` at standard word size `2 ^ w ≥ N`,
`N ≥ 2`, where `T ≥ 2 ^ w + 1 > N` already forces `S ≥ r > N` and `K > N`). It yields a
non-trivial lower bound only in the small-`(w, t)` regime `w * T < N` (with `w * T < K < N`). -/
theorem staticScheme_cell_sampling_lb_of_adaptiveCellCap {D : Type} {N S w t K r : ℕ}
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : StaticScheme D (Fin N) Bool S w) (hsol : P.Solves f) (hdep : P.DepthBounded t)
    (hTr : ProbeTree.adaptiveCellCap w t ≤ r) (hrS : r ≤ S) (hrw : r * w < K) :
    N * (r + 1 - ProbeTree.adaptiveCellCap w t) ^ ProbeTree.adaptiveCellCap w t <
      K * S ^ ProbeTree.adaptiveCellCap w t := by
  have hSt : 0 < S ∨ ProbeTree.adaptiveCellCap w t = 0 := by
    by_cases hS : 0 < S
    · exact Or.inl hS
    · exact Or.inr (by omega)
  obtain ⟨P', hP'enc, hP'tab⟩ :=
    P.exists_nonAdaptive_eq_tableMap hSt (P.isWordLocal_tableMap_of_depthBounded hdep)
  have hsol' : P'.Solves f := by
    intro d q
    have h1 := congrFun (congrFun hP'tab (P.encode d)) q
    dsimp only [NonAdaptiveStaticScheme.answer]
    rw [hP'enc]
    exact h1.trans (hsol d q)
  exact siegel_cell_sampling_pow_lb hf P' hsol' hTr hrS hrw

/-! ### Part 6: Unconditional `t = 2, w = 1` quadratic-break static cell-probe lower bound -/

section TwoProbeQuadraticBreak

variable {D : Type} {N S K : ℕ}

/-- Every small subset `J` (`|J| ≤ K`) of queries in a `2`-probe 1-bit scheme solving a
`K`-surjective problem must touch at least `|J|` distinct cells. -/
private theorem card_le_card_cells_of_isKSurjective
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (hsol : P.Solves f)
    (J : Finset (Fin N)) (hJK : J.card ≤ K) :
    J.card ≤ (J.biUnion fun q => {P.cells q ⟨0, by decide⟩, P.cells q ⟨1, by decide⟩}).card := by
  classical
  set U := J.biUnion fun q => {P.cells q ⟨0, by decide⟩, P.cells q ⟨1, by decide⟩}
  let phi : ((i : U) → BitVec 1) → (J → Bool) := fun snap q =>
    P.decode q.val (fun k => snap ⟨P.cells q.val k, by
      refine Finset.mem_biUnion.mpr ⟨q.val, q.property, ?_⟩
      fin_cases k <;> simp⟩)
  have hsurj : Function.Surjective phi := by
    intro target
    obtain ⟨d, hd⟩ := hf J hJK target
    refine ⟨restrictMem (P.encode d) U, ?_⟩
    funext q
    rw [← hd q, ← hsol d q.val]
    rfl
  have hcard : Fintype.card (J → Bool) ≤ Fintype.card ((i : U) → BitVec 1) :=
    Fintype.card_le_of_surjective phi hsurj
  simp only [Fintype.card_pi, Fintype.card_bool, card_bitVec, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, pow_one] at hcard
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard

/-- Endpoint pair `{P.cells q 0, P.cells q 1}` of a 2-probe query `q`. -/
private def edgeEnds {D : Type} {N S : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (q : Fin N) : Finset (Fin S) :=
  {P.cells q ⟨0, by decide⟩, P.cells q ⟨1, by decide⟩}

/-- Number of edges in `E` incident to `v` (callers pass loop-free edge sets, where this is the
multigraph degree of `v`). -/
private def cellDeg {D : Type} {N S : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (E : Finset (Fin N)) (v : Fin S) : ℕ :=
  (E.filter fun q => v ∈ edgeEnds P q).card

/-- Peeling lemma: any multigraph `(V, E)` with `2 * |V| < |E|` contains a non-empty subgraph
`(V', E')` of minimum degree at least `3`. -/
private theorem exists_minDegree_ge_three
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (V : Finset (Fin S)) (E : Finset (Fin N))
    (hV : ∀ q ∈ E, edgeEnds P q ⊆ V)
    (hdense : 2 * V.card < E.card) :
    ∃ (V' : Finset (Fin S)) (E' : Finset (Fin N)),
      V' ⊆ V ∧ E' ⊆ E ∧ V'.Nonempty ∧
      (∀ q ∈ E', edgeEnds P q ⊆ V') ∧
      (∀ v ∈ V', 3 ≤ cellDeg P E' v) := by
  classical
  induction hcard : V.card using Nat.strongRecOn generalizing V E with
  | _ n ih =>
    by_cases hall : ∀ v ∈ V, 3 ≤ cellDeg P E v
    · have hVne : V.Nonempty := by
        have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨q, hq⟩ := hEne
        exact ⟨P.cells q ⟨0, by decide⟩, hV q hq (by simp [edgeEnds])⟩
      exact ⟨V, E, Finset.Subset.refl _, Finset.Subset.refl _, hVne, hV, hall⟩
    · push Not at hall
      obtain ⟨v, hvV, hdeg⟩ := hall
      let V₁ := V.erase v
      let E₁ := E.filter fun q => v ∉ edgeEnds P q
      have hcardV₁ : V₁.card < n := by
        finset_card
      have hdense₁ : 2 * V₁.card < E₁.card := by
        finset_card [cellDeg]
      have hV₁ : ∀ q ∈ E₁, edgeEnds P q ⊆ V₁ := by
        intro q hq x hx
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_erase]
        exact ⟨fun hxv => hq.2 (hxv ▸ hx), hV q hq.1 hx⟩
      obtain ⟨V', E', hV'sub, hE'sub, hV'ne, hV'ends, hmin⟩ :=
        ih V₁.card hcardV₁ V₁ E₁ hV₁ hdense₁ rfl
      exact ⟨V', E', hV'sub.trans (Finset.erase_subset v V),
        hE'sub.trans (Finset.filter_subset _ E), hV'ne, hV'ends, hmin⟩

/-- BFS ball of radius `r` around `v₀` in `(V', E')`. -/
private noncomputable def bfsBall
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) : ℕ → Finset (Fin S)
  | 0 => {v₀}
  | r + 1 =>
    let B := bfsBall P E' v₀ r
    B ∪ (E'.filter fun q => (edgeEnds P q ∩ B).Nonempty).biUnion (edgeEnds P)

private theorem bfsBall_subset_succ
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) (r : ℕ) :
    bfsBall P E' v₀ r ⊆ bfsBall P E' v₀ (r + 1) :=
  Finset.subset_union_left

private theorem bfsBall_mono
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bfsBall P E' v₀ r₁ ⊆ bfsBall P E' v₀ r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (bfsBall_subset_succ P E' v₀ _)

private theorem mem_bfsBall_zero
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) (r : ℕ) :
    v₀ ∈ bfsBall P E' v₀ r :=
  bfsBall_mono P E' v₀ (Nat.zero_le r) (Finset.mem_singleton_self v₀)

private theorem bfsBall_subset_V'
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    {V' : Finset (Fin S)} {E' : Finset (Fin N)} {v₀ : Fin S}
    (hv₀ : v₀ ∈ V') (hV' : ∀ q ∈ E', edgeEnds P q ⊆ V') (r : ℕ) :
    bfsBall P E' v₀ r ⊆ V' := by
  induction r with
  | zero => exact Finset.singleton_subset_iff.mpr hv₀
  | succ r ih =>
    intro x hx
    simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hx
    rcases hx with hx | ⟨q, ⟨hqE, -⟩, hxq⟩
    · exact ih hx
    · exact hV' q hqE hxq

/-- Every edge of `E'` touching `bfsBall r` has both endpoints inside `bfsBall (r + 1)`. -/
private theorem edgeEnds_subset_bfsBall_succ
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) (r : ℕ)
    {q : Fin N} (hq : q ∈ E') (hinter : (edgeEnds P q ∩ bfsBall P E' v₀ r).Nonempty) :
    edgeEnds P q ⊆ bfsBall P E' v₀ (r + 1) := by
  intro x hx
  simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  exact Or.inr ⟨q, ⟨hq, hinter⟩, hx⟩

/-- Induced edge subset `E'(B) = {q ∈ E' | edgeEnds P q ⊆ B}`. -/
private def inducedEdges
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (B : Finset (Fin S)) : Finset (Fin N) :=
  E'.filter fun q => edgeEnds P q ⊆ B

/-- Boundary edges leaving `B` (for loop-free `E'`,
`∂(B) = {q ∈ E' | (edgeEnds P q ∩ B).card = 1}`). -/
private def boundaryEdges
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (B : Finset (Fin S)) : Finset (Fin N) :=
  E'.filter fun q => (edgeEnds P q ∩ B).Nonempty ∧ ¬ edgeEnds P q ⊆ B

/-- Handshaking identity on `B`: `∑ v ∈ B, deg_{E'}(v) = 2 * |E'(B)| + |∂(B)|`. -/
private theorem sum_deg_eq_two_induced_add_boundary
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (B : Finset (Fin S))
    (hnoLoop : ∀ q ∈ E', P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩) :
    ∑ v ∈ B, cellDeg P E' v =
      2 * (inducedEdges P E' B).card + (boundaryEdges P E' B).card := by
  classical
  have hswap : ∑ v ∈ B, cellDeg P E' v = ∑ q ∈ E', (edgeEnds P q ∩ B).card := by
    simp only [cellDeg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (∑ v ∈ B, if v ∈ edgeEnds P q then 1 else 0) =
        (B.filter fun v => v ∈ edgeEnds P q).card :=
      (Finset.card_filter _ _).symm
    rw [this]
    congr 1
    ext v
    simp [and_comm]
  rw [hswap]
  have hcard2 : ∀ q ∈ E', (edgeEnds P q).card = 2 := fun q hq =>
    Finset.card_pair (hnoLoop q hq)
  have hpt : ∀ q ∈ E', (edgeEnds P q ∩ B).card =
      (if edgeEnds P q ⊆ B then 2 else 0) +
      (if (edgeEnds P q ∩ B).Nonempty ∧ ¬ edgeEnds P q ⊆ B then 1 else 0) := by
    intro q hq
    by_cases hsub : edgeEnds P q ⊆ B
    · rw [Finset.inter_eq_left.mpr hsub, hcard2 q hq]
      simp [hsub]
    · by_cases hne : (edgeEnds P q ∩ B).Nonempty
      · have hpos : 1 ≤ (edgeEnds P q ∩ B).card := Finset.card_pos.mpr hne
        have hlt : (edgeEnds P q ∩ B).card < 2 := by
          rw [← hcard2 q hq]
          exact Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun heq =>
            hsub (heq ▸ Finset.inter_subset_right))
        simp only [hsub, hne, ↓reduceIte, not_false_eq_true, and_self, zero_add]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [hsub]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  simp [inducedEdges, boundaryEdges, Finset.sum_ite, Finset.sum_const, mul_comm]

/-- Every non-root vertex in `bfsBall P E' v₀ r` has a strict-layer parent edge and parent vertex
in an earlier BFS ball. -/
private theorem exists_bfs_parent
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S)
    (hnoLoop : ∀ q ∈ E', P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩)
    (r : ℕ) {u : Fin S} (hu : u ∈ bfsBall P E' v₀ r) (hne : u ≠ v₀) :
    ∃ d < r, u ∈ bfsBall P E' v₀ (d + 1) ∧ u ∉ bfsBall P E' v₀ d ∧
      ∃ q ∈ E', ∃ w ∈ bfsBall P E' v₀ d, edgeEnds P q = {u, w} := by
  let B := bfsBall P E' v₀
  obtain ⟨d, -, hdr, hu_not, hd₁_mem⟩ := Nat.exists_not_and_succ (P := fun k => u ∈ B k)
    (Nat.zero_le r) (fun h => hne (Finset.mem_singleton.mp h)) hu
  have hmem_new :
      u ∈ (E'.filter fun q => (edgeEnds P q ∩ B d).Nonempty).biUnion (edgeEnds P) := by
    rcases Finset.mem_union.mp hd₁_mem with h | h
    · exact absurd h hu_not
    · exact h
  obtain ⟨q, hqfilt, huq⟩ := Finset.mem_biUnion.mp hmem_new
  rw [Finset.mem_filter] at hqfilt
  obtain ⟨hqE, w, hwinter⟩ := hqfilt
  rw [Finset.mem_inter] at hwinter
  have hne_uw : u ≠ w := fun h => hu_not (h ▸ hwinter.2)
  have hends : edgeEnds P q = {u, w} := by
    have hqcard : (edgeEnds P q).card = 2 := Finset.card_pair (hnoLoop q hqE)
    have hsub : ({u, w} : Finset (Fin S)) ⊆ edgeEnds P q := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact huq
      · rw [Finset.mem_singleton.mp hz']
        exact hwinter.1
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hqcard, Finset.card_pair hne_uw])).symm
  exact ⟨d, by omega, hd₁_mem, hu_not, q, hqE, w, hwinter.2, hends⟩

/-- Bundled parent-layer, parent-edge, and parent-vertex assignment for a radius-`r` BFS ball. -/
private structure BfsParentTree
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S) (r : ℕ) where
  layer : Fin S → ℕ
  pEdge : Fin S → Fin N
  pVert : Fin S → Fin S
  spec : ∀ u, u ∈ bfsBall P E' v₀ r → u ≠ v₀ →
    layer u < r ∧ u ∈ bfsBall P E' v₀ (layer u + 1) ∧ u ∉ bfsBall P E' v₀ (layer u) ∧
    pEdge u ∈ E' ∧ pVert u ∈ bfsBall P E' v₀ (layer u) ∧ edgeEnds P (pEdge u) = {u, pVert u}

private theorem BfsParentTree.pEdge_injOn
    {P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2}
    {E' : Finset (Fin N)} {v₀ : Fin S} {r : ℕ}
    (pt : BfsParentTree P E' v₀ r) :
    Set.InjOn pt.pEdge ((bfsBall P E' v₀ r).erase v₀ : Set (Fin S)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rw [Finset.mem_coe, Finset.mem_erase] at hu₁ hu₂
  obtain ⟨_, hu₁_in, hu₁_out, _, hw₁, hends₁⟩ := pt.spec u₁ hu₁.2 hu₁.1
  obtain ⟨_, hu₂_in, hu₂_out, _, hw₂, hends₂⟩ := pt.spec u₂ hu₂.2 hu₂.1
  have hsets : ({u₁, pt.pVert u₁} : Finset (Fin S)) = {u₂, pt.pVert u₂} := by
    rw [← hends₁, ← hends₂, heq]
  have hlt_contra : ∀ {a b : Fin S},
      pt.layer a < pt.layer b →
      a ∈ bfsBall P E' v₀ (pt.layer a + 1) →
      pt.pVert a ∈ bfsBall P E' v₀ (pt.layer a) →
      b ∉ bfsBall P E' v₀ (pt.layer b) →
      ({a, pt.pVert a} : Finset (Fin S)) = {b, pt.pVert b} → False := by
    intro a b hlt ha_in hpa hb_out hset
    have hb_mem : b ∈ ({a, pt.pVert a} : Finset (Fin S)) := hset ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hb_mem with rfl | hb2
    · exact hb_out (bfsBall_mono P E' v₀ hlt ha_in)
    · have hb_eq : b = pt.pVert a := Finset.mem_singleton.mp hb2
      exact hb_out (hb_eq ▸ bfsBall_mono P E' v₀ (le_of_lt hlt) hpa)
  rcases lt_trichotomy (pt.layer u₁) (pt.layer u₂) with hlt | hleq | hgt
  · exact absurd hsets (fun h => hlt_contra hlt hu₁_in hw₁ hu₂_out h)
  · have hu₁_mem : u₁ ∈ ({u₂, pt.pVert u₂} : Finset (Fin S)) :=
      hsets.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hu₁_mem with rfl | h1
    · rfl
    · rw [hleq, Finset.mem_singleton.mp h1] at hu₁_out
      exact absurd hw₂ hu₁_out
  · exact absurd hsets.symm (fun h => hlt_contra hgt hu₂_in hw₂ hu₁_out h)

/-- Non-root vertices visited by climbing `k` parent steps from `u` toward `v₀`. -/
private def BfsParentTree.climb
    {P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2}
    {E' : Finset (Fin N)} {v₀ : Fin S} {r : ℕ}
    (pt : BfsParentTree P E' v₀ r) : ℕ → Fin S → Finset (Fin S)
  | 0, _ => ∅
  | k + 1, u => if u = v₀ then ∅ else insert u (pt.climb k (pt.pVert u))

private theorem BfsParentTree.climb_spec
    {P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2}
    {E' : Finset (Fin N)} {v₀ : Fin S} {r : ℕ}
    (pt : BfsParentTree P E' v₀ r) :
    ∀ k u, u ∈ bfsBall P E' v₀ k → k ≤ r →
      (pt.climb k u).card ≤ k ∧
      pt.climb k u ⊆ (bfsBall P E' v₀ r).erase v₀ ∧
      (u ≠ v₀ → u ∈ pt.climb k u) ∧
      (∀ x ∈ pt.climb k u, pt.pVert x = v₀ ∨ pt.pVert x ∈ pt.climb k u) := by
  intro k
  induction k with
  | zero =>
    intro u hu _
    have huv : u = v₀ := Finset.mem_singleton.mp hu
    exact ⟨by simp [climb], by simp [climb], fun h => absurd huv h,
      fun _ hx => by simp [climb] at hx⟩
  | succ k ih =>
    intro u hu hk
    by_cases huv : u = v₀
    · exact ⟨by simp [climb, huv], by simp [climb, huv], fun h => absurd huv h,
        fun _ hx => by simp [climb, huv] at hx⟩
    · have huBr : u ∈ bfsBall P E' v₀ r := bfsBall_mono P E' v₀ hk hu
      obtain ⟨_, _, hu_out, _, hw, _⟩ := pt.spec u huBr huv
      have hlk : pt.layer u ≤ k := by
        by_contra hgt
        push Not at hgt
        exact hu_out (bfsBall_mono P E' v₀ hgt hu)
      have hwBk : pt.pVert u ∈ bfsBall P E' v₀ k := bfsBall_mono P E' v₀ hlk hw
      obtain ⟨hcard_c, hsub_c, hmem_c, hclosed_c⟩ := ih (pt.pVert u) hwBk (by omega)
      have hdef : pt.climb (k + 1) u = insert u (pt.climb k (pt.pVert u)) := by
        simp [climb, huv]
      rw [hdef]
      refine ⟨(Finset.card_insert_le _ _).trans (by omega),
        Finset.insert_subset (Finset.mem_erase.mpr ⟨huv, huBr⟩) hsub_c,
        fun _ => Finset.mem_insert_self _ _, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · rw [hxu]
        by_cases hpv : pt.pVert u = v₀
        · exact Or.inl hpv
        · exact Or.inr (Finset.mem_insert_of_mem (hmem_c hpv))
      · rcases hclosed_c x hx' with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Finset.mem_insert_of_mem h1)

/-- Two distinct non-tree edges inside `bfsBall P E' v₀ r` together with the four root-paths of
their endpoints form a bicycle `J` of size `≤ 4 * r + 2` covering strictly fewer than `|J|`
cells. -/
private theorem BfsParentTree.exists_bicycle_of_two_nonTree
    {P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2}
    {E' : Finset (Fin N)} {v₀ : Fin S} {r : ℕ}
    (pt : BfsParentTree P E' v₀ r)
    {q₁ q₂ : Fin N} (hq₁ : q₁ ∈ inducedEdges P E' (bfsBall P E' v₀ r))
    (hq₂ : q₂ ∈ inducedEdges P E' (bfsBall P E' v₀ r))
    (hne : q₁ ≠ q₂)
    (hq₁T : q₁ ∉ ((bfsBall P E' v₀ r).erase v₀).image pt.pEdge)
    (hq₂T : q₂ ∉ ((bfsBall P E' v₀ r).erase v₀).image pt.pEdge) :
    ∃ J : Finset (Fin N), J.card ≤ 4 * r + 2 ∧ (J.biUnion (edgeEnds P)).card < J.card := by
  classical
  let B := bfsBall P E' v₀
  have hq₁sub : edgeEnds P q₁ ⊆ B r := (Finset.mem_filter.mp hq₁).2
  have hq₂sub : edgeEnds P q₂ ⊆ B r := (Finset.mem_filter.mp hq₂).2
  let a₁ := P.cells q₁ ⟨0, by decide⟩
  let b₁ := P.cells q₁ ⟨1, by decide⟩
  let a₂ := P.cells q₂ ⟨0, by decide⟩
  let b₂ := P.cells q₂ ⟨1, by decide⟩
  obtain ⟨hca₁, hsa₁, hma₁, hcla₁⟩ := pt.climb_spec r a₁ (hq₁sub (by simp [edgeEnds, a₁])) le_rfl
  obtain ⟨hcb₁, hsb₁, hmb₁, hclb₁⟩ := pt.climb_spec r b₁ (hq₁sub (by simp [edgeEnds, b₁])) le_rfl
  obtain ⟨hca₂, hsa₂, hma₂, hcla₂⟩ := pt.climb_spec r a₂ (hq₂sub (by simp [edgeEnds, a₂])) le_rfl
  obtain ⟨hcb₂, hsb₂, hmb₂, hclb₂⟩ := pt.climb_spec r b₂ (hq₂sub (by simp [edgeEnds, b₂])) le_rfl
  let W₀ := pt.climb r a₁ ∪ pt.climb r b₁ ∪ pt.climb r a₂ ∪ pt.climb r b₂
  have hW₀_card : W₀.card ≤ 4 * r := by
    finset_card [pt.climb r a₁, pt.climb r b₁, pt.climb r a₂, pt.climb r b₂]
  have hW₀_sub : W₀ ⊆ (B r).erase v₀ :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hsa₁ hsb₁) hsa₂) hsb₂
  let TW := W₀.image pt.pEdge
  have hTW_sub : TW ⊆ ((B r).erase v₀).image pt.pEdge := Finset.image_subset_image hW₀_sub
  have hTW_card : TW.card = W₀.card :=
    Finset.card_image_of_injOn (pt.pEdge_injOn.mono (by exact_mod_cast hW₀_sub))
  let J := insert q₁ (insert q₂ TW)
  have hJcard : J.card = W₀.card + 2 := by
    finset_card [TW, ((B r).erase v₀).image pt.pEdge, {q₁}, {q₂}]
  let W := insert v₀ W₀
  have hmemW_of_climb : ∀ {u : Fin S} {c : Finset (Fin S)},
      c ⊆ W₀ → (u ≠ v₀ → u ∈ c) → u ∈ W := fun {u c} hc hu => by
    by_cases h0 : u = v₀
    · exact h0 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hc (hu h0))
  have hUsub : J.biUnion (edgeEnds P) ⊆ W := by
    intro z hz
    obtain ⟨q, hqJ, hzq⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_insert.mp hqJ with rfl | hqJ'
    · simp only [edgeEnds, Finset.mem_insert, Finset.mem_singleton] at hzq
      rcases hzq with rfl | rfl
      · exact hmemW_of_climb (by intro x hx; simp [W₀, hx]) hma₁
      · exact hmemW_of_climb (by intro x hx; simp [W₀, hx]) hmb₁
    · rcases Finset.mem_insert.mp hqJ' with rfl | hqTW
      · simp only [edgeEnds, Finset.mem_insert, Finset.mem_singleton] at hzq
        rcases hzq with rfl | rfl
        · exact hmemW_of_climb (by intro x hx; simp [W₀, hx]) hma₂
        · exact hmemW_of_climb (by intro x hx; simp [W₀, hx]) hmb₂
      · obtain ⟨u, huW₀, rfl⟩ := Finset.mem_image.mp hqTW
        have huBr := Finset.mem_erase.mp (hW₀_sub huW₀)
        obtain ⟨_, _, _, _, _, hends⟩ := pt.spec u huBr.2 huBr.1
        rw [hends] at hzq
        rcases Finset.mem_insert.mp hzq with rfl | hz'
        · exact Finset.mem_insert_of_mem huW₀
        · rw [Finset.mem_singleton.mp hz']
          simp only [W₀, Finset.mem_union] at huW₀
          have hstep : ∀ h : pt.pVert u = v₀ ∨ pt.pVert u ∈ W₀, pt.pVert u ∈ W := fun h =>
            h.elim (fun h0 => h0.symm ▸ Finset.mem_insert_self v₀ W₀) Finset.mem_insert_of_mem
          rcases huW₀ with ((h | h) | h) | h
          · exact hstep ((hcla₁ u h).imp_right fun hx => by simp [W₀, hx])
          · exact hstep ((hclb₁ u h).imp_right fun hx => by simp [W₀, hx])
          · exact hstep ((hcla₂ u h).imp_right fun hx => by simp [W₀, hx])
          · exact hstep ((hclb₂ u h).imp_right fun hx => by simp [W₀, hx])
  refine ⟨J, by omega, by finset_card [J.biUnion (edgeEnds P), W₀, B r, {v₀}]⟩

/-- Constructive BFS spanning tree + short paths up to radius `r`: if no edge set `J` of size
`≤ 4 * r + 2` has `|U(J)| < |J|`, then `|E'(B_r)| ≤ |B_r|` and `|E'(B_r)| ≥ |B_r| - 1`. -/
private theorem bfs_tree_and_excess_bound
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    (E' : Finset (Fin N)) (v₀ : Fin S)
    (hnoLoop : ∀ q ∈ E', P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩)
    (r : ℕ) :
    ∃ (T : Finset (Fin N)),
      T ⊆ inducedEdges P E' (bfsBall P E' v₀ r) ∧
      T.card + 1 = (bfsBall P E' v₀ r).card ∧
      (∀ q₁ ∈ inducedEdges P E' (bfsBall P E' v₀ r),
       ∀ q₂ ∈ inducedEdges P E' (bfsBall P E' v₀ r),
        q₁ ≠ q₂ → q₁ ∉ T → q₂ ∉ T →
        ∃ J : Finset (Fin N), J.card ≤ 4 * r + 2 ∧
          (J.biUnion (edgeEnds P)).card < J.card) := by
  classical
  let B := bfsBall P E' v₀
  by_cases htriv : B r = {v₀}
  · refine ⟨∅, Finset.empty_subset _,
      by change (∅ : Finset (Fin N)).card + 1 = (B r).card; rw [htriv]; simp, ?_⟩
    intro q₁ hq₁ _ _ _ _ _
    have hq₁E := (Finset.mem_filter.mp hq₁).1
    have hq₁sub : edgeEnds P q₁ ⊆ {v₀} := htriv ▸ (Finset.mem_filter.mp hq₁).2
    have hcard : (edgeEnds P q₁).card ≤ 1 := (Finset.card_le_card hq₁sub).trans (by simp)
    have hcard2 : (edgeEnds P q₁).card = 2 := Finset.card_pair (hnoLoop q₁ hq₁E)
    omega
  · have hEne : E'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hBall : ∀ k, B k = {v₀} := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change bfsBall P E' v₀ k ∪ _ = {v₀}
          rw [show bfsBall P E' v₀ k = {v₀} from ih, hempty]
          simp
      exact htriv (hBall r)
    obtain ⟨q₀, _⟩ := hEne
    have hparent := fun u hu hne => exists_bfs_parent P E' v₀ hnoLoop r (u := u) hu hne
    let pt : BfsParentTree P E' v₀ r :=
      { layer := fun u => if h : u ∈ B r ∧ u ≠ v₀ then (hparent u h.1 h.2).choose else 0
        pEdge := fun u =>
          if h : u ∈ B r ∧ u ≠ v₀ then (hparent u h.1 h.2).choose_spec.2.2.2.choose else q₀
        pVert := fun u =>
          if h : u ∈ B r ∧ u ≠ v₀ then
            (hparent u h.1 h.2).choose_spec.2.2.2.choose_spec.2.choose
          else v₀
        spec := fun u hu hne => by
          have h : u ∈ B r ∧ u ≠ v₀ := ⟨hu, hne⟩
          simp only [dite_eq_left h]
          have hs1 := (hparent u hu hne).choose_spec
          have hs2 := hs1.2.2.2.choose_spec
          have hs3 := hs2.2.choose_spec
          exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs2.1, hs3.1, hs3.2⟩ }
    let T := ((B r).erase v₀).image pt.pEdge
    have hTsub : T ⊆ inducedEdges P E' (B r) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_erase] at hu
      obtain ⟨hl, _, _, hqE, hw, hends⟩ := pt.spec u hu.2 hu.1
      rw [inducedEdges, Finset.mem_filter]
      refine ⟨hqE, ?_⟩
      rw [hends]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu.2
      · rw [Finset.mem_singleton.mp hz']
        exact bfsBall_mono P E' v₀ (le_of_lt hl) hw
    have hTcard : T.card + 1 = (B r).card := by
      rw [Finset.card_image_of_injOn pt.pEdge_injOn,
        Finset.card_erase_add_one (mem_bfsBall_zero P E' v₀ r)]
    exact ⟨T, hTsub, hTcard, fun q₁ hq₁ q₂ hq₂ hne hq₁T hq₂T =>
      pt.exists_bicycle_of_two_nonTree hq₁ hq₂ hne hq₁T hq₂T⟩

/-- Self-loop queries (`P.cells q 0 = P.cells q 1`) cannot outnumber the `S` memory cells when the
problem is `2`-surjective. -/
private theorem card_loop_queries_le
    {f : D → BitString N} (hf : IsKSurjective f K) (hK2 : 2 ≤ K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (hsol : P.Solves f) :
    ((Finset.univ : Finset (Fin N)).filter fun q =>
      P.cells q ⟨0, by decide⟩ = P.cells q ⟨1, by decide⟩).card ≤ S := by
  classical
  let E_loop := (Finset.univ : Finset (Fin N)).filter fun q =>
    P.cells q ⟨0, by decide⟩ = P.cells q ⟨1, by decide⟩
  by_contra hloop_gt
  push Not at hloop_gt
  have hlt_card : (Finset.univ : Finset (Fin S)).card < E_loop.card := by
    simpa [E_loop] using hloop_gt
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hsame⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (f := fun q => P.cells q ⟨0, by decide⟩) (fun _ _ => Finset.mem_univ _)
  have h1 := (Finset.mem_filter.mp hq₁).2
  have h2 := (Finset.mem_filter.mp hq₂).2
  let J : Finset (Fin N) := {q₁, q₂}
  have hJcard : J.card = 2 := Finset.card_pair hne
  have hUsub : J.biUnion (fun q => {P.cells q ⟨0, by decide⟩, P.cells q ⟨1, by decide⟩}) ⊆
      {P.cells q₁ ⟨0, by decide⟩} := by
    intro x hx
    obtain ⟨q, hqJ, hxq⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hqJ with rfl | hqJ'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxq ⊢
      rcases hxq with rfl | rfl
      · rfl
      · exact h1.symm
    · rw [Finset.mem_singleton.mp hqJ'] at hxq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxq ⊢
      rcases hxq with rfl | rfl
      · exact hsame.symm
      · exact h2.symm.trans hsame.symm
  have hlb := card_le_card_cells_of_isKSurjective hf P hsol J (by omega)
  have hub :
      (J.biUnion (fun q => {P.cells q ⟨0, by decide⟩, P.cells q ⟨1, by decide⟩})).card ≤ 1 :=
    (Finset.card_le_card hUsub).trans (by simp)
  omega

/-- Exponential BFS ball growth: in a non-loop subgraph `(V', E')` of minimum degree `≥ 3` whose
balls `B_r` (`r ≤ L`) have at most `|B_r|` induced edges, `2 ^ r + 1 ≤ |B_r|` for `1 ≤ r ≤ L`. -/
private theorem card_bfsBall_ge_two_pow_add_one
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2)
    {V' : Finset (Fin S)} {E' : Finset (Fin N)} {v₀ : Fin S}
    (hv₀ : v₀ ∈ V') (hV'ends : ∀ q ∈ E', edgeEnds P q ⊆ V')
    (hnoLoop' : ∀ q ∈ E', P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩)
    (hminDeg : ∀ v ∈ V', 3 ≤ cellDeg P E' v) {L : ℕ}
    (hno_excess : ∀ r ≤ L,
      (inducedEdges P E' (bfsBall P E' v₀ r)).card ≤ (bfsBall P E' v₀ r).card)
    {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    2 ^ r + 1 ≤ (bfsBall P E' v₀ r).card := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hdeg0 : 3 ≤ cellDeg P E' v₀ := hminDeg v₀ hv₀
      have hsum := sum_deg_eq_two_induced_add_boundary P E' (bfsBall P E' v₀ 0) hnoLoop'
      have hB0 : bfsBall P E' v₀ 0 = {v₀} := rfl
      rw [hB0, Finset.sum_singleton] at hsum
      have hind0 : (inducedEdges P E' {v₀}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [inducedEdges, Finset.mem_filter] at hq
        have h2 : (edgeEnds P q).card = 2 := Finset.card_pair (hnoLoop' q hq.1)
        have h1 : (edgeEnds P q).card ≤ 1 := (Finset.card_le_card hq.2).trans (by simp)
        omega
      have hbd_sub : boundaryEdges P E' {v₀} ⊆ inducedEdges P E' (bfsBall P E' v₀ 1) := by
        intro q hq
        rw [boundaryEdges, Finset.mem_filter] at hq
        rw [inducedEdges, Finset.mem_filter]
        exact ⟨hq.1, edgeEnds_subset_bfsBall_succ P E' v₀ 0 hq.1 hq.2.1⟩
      have hex1 := hno_excess 1 hrL
      simp only [Nat.zero_add]
      finset_card
    · have hprev := ih (by omega) (by omega)
      have hsum := sum_deg_eq_two_induced_add_boundary P E' (bfsBall P E' v₀ r) hnoLoop'
      have hdeg_sum : 3 * (bfsBall P E' v₀ r).card ≤ ∑ v ∈ bfsBall P E' v₀ r, cellDeg P E' v := by
        calc 3 * (bfsBall P E' v₀ r).card
            = ∑ _v ∈ bfsBall P E' v₀ r, 3 := by simp [mul_comm]
          _ ≤ ∑ v ∈ bfsBall P E' v₀ r, cellDeg P E' v :=
              Finset.sum_le_sum fun v hv => hminDeg v (bfsBall_subset_V' P hv₀ hV'ends r hv)
      have hex_r := hno_excess r (by omega)
      have hex_s := hno_excess (r + 1) hrL
      have hdisj : Disjoint (inducedEdges P E' (bfsBall P E' v₀ r))
          (boundaryEdges P E' (bfsBall P E' v₀ r)) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hunion_sub : inducedEdges P E' (bfsBall P E' v₀ r) ∪
          boundaryEdges P E' (bfsBall P E' v₀ r) ⊆
          inducedEdges P E' (bfsBall P E' v₀ (r + 1)) := by
        intro q hq
        rw [inducedEdges, Finset.mem_filter]
        rcases Finset.mem_union.mp hq with h1 | h2
        · rw [inducedEdges, Finset.mem_filter] at h1
          exact ⟨h1.1, h1.2.trans (bfsBall_subset_succ P E' v₀ r)⟩
        · rw [boundaryEdges, Finset.mem_filter] at h2
          exact ⟨h2.1, edgeEnds_subset_bfsBall_succ P E' v₀ r h2.1 h2.2.1⟩
      have hpow_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      finset_card

/-- **Restricted `t = 2, w = 1` Non-Adaptive Quadratic-Break Static Cell-Probe Lower Bound:**
for any `K`-surjective static problem `f : D → BitString N` with
`4 * (Nat.log 2 S + 1) + 2 ≤ K`, every non-adaptive `2`-probe `1`-bit static scheme solving `f`
requires **`N ≤ 3 * S`** (i.e. `S ≥ N / 3`).

Compare against the two baselines on `polyEvalModP` with `K = 4 * (Nat.log 2 N + 1) + 2`
(`|D| = p ^ K`, `log₂ |D| = O(log² N)`):
* Trivial pigeonhole (`staticScheme_pigeonhole_space_lb`): `S ≥ Ω(log² N)`.
* Siegel cell-sampling (`siegel_cell_sampling_pow_lb`, `t = 2`): `S ≥ Ω(√(N * log N))`.
* This theorem: **`S ≥ N / 3`** (linear in `N`, beating Siegel's `N ^ (1 / 2)` quadratically).

**Scope note:** this girth/bicycle bound covers only the non-adaptive `t = 2, w = 1` regime; the
general word-size `w ≥ 2` `t = 2` bounds and unrestricted `t ≥ 4` static cell-probe lower bounds
of [KortenPitassiImpagliazzo2025] remain unformalized here. -/
theorem static_cellProbe_twoProbe_quadratic_break_lb
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (hsol : P.Solves f)
    (hK : 4 * (Nat.log 2 S + 1) + 2 ≤ K) :
    N ≤ 3 * S := by
  classical
  by_contra hgt
  push Not at hgt
  let E_loop := (Finset.univ : Finset (Fin N)).filter fun q =>
    P.cells q ⟨0, by decide⟩ = P.cells q ⟨1, by decide⟩
  let E_2 := (Finset.univ : Finset (Fin N)).filter fun q =>
    P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩
  have hsplit : E_loop.card + E_2.card = N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun q => P.cells q ⟨0, by decide⟩ = P.cells q ⟨1, by decide⟩)
    simpa [E_loop, E_2] using h
  have hloop_le : E_loop.card ≤ S := card_loop_queries_le hf (by omega) P hsol
  have hE2_dense : 2 * (Finset.univ : Finset (Fin S)).card < E_2.card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨V', E', _, hE'sub, ⟨v₀, hv₀⟩, hV'ends, hminDeg⟩ :=
    exists_minDegree_ge_three P Finset.univ E_2 (fun _ _ => Finset.subset_univ _) hE2_dense
  have hnoLoop' : ∀ q ∈ E', P.cells q ⟨0, by decide⟩ ≠ P.cells q ⟨1, by decide⟩ :=
    fun q hq => (Finset.mem_filter.mp (hE'sub hq)).2
  set L := Nat.log 2 S + 1
  have hno_excess : ∀ r ≤ L,
      (inducedEdges P E' (bfsBall P E' v₀ r)).card ≤ (bfsBall P E' v₀ r).card := by
    intro r hr
    by_contra hgt_ex
    push Not at hgt_ex
    obtain ⟨T, hTsub, hTcard, hbicycle⟩ := bfs_tree_and_excess_bound P E' v₀ hnoLoop' r
    set diff := inducedEdges P E' (bfsBall P E' v₀ r) \ T
    have hdiff_ge : 2 ≤ diff.card := by
      rw [Finset.card_sdiff_of_subset hTsub]
      omega
    obtain ⟨q₁, hq₁d, q₂, hq₂d, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < diff.card)
    rw [Finset.mem_sdiff] at hq₁d hq₂d
    obtain ⟨J, hJle, hUlt⟩ := hbicycle q₁ hq₁d.1 q₂ hq₂d.1 hne hq₁d.2 hq₂d.2
    have hlb := card_le_card_cells_of_isKSurjective hf P hsol J (by omega)
    unfold edgeEnds at hUlt
    omega
  have hL_ge : 2 ^ L + 1 ≤ (bfsBall P E' v₀ L).card :=
    card_bfsBall_ge_two_pow_add_one P hv₀ hV'ends hnoLoop' hminDeg hno_excess
      (by omega) le_rfl
  have hL_le : (bfsBall P E' v₀ L).card ≤ S := by
    simpa using Finset.card_le_univ (bfsBall P E' v₀ L)
  have hpow_gt : S < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two S
  omega

/-- Parameter-free corollary of `static_cellProbe_twoProbe_quadratic_break_lb` stated directly in
terms of `N`: if `4 * (Nat.log 2 N + 1) + 2 ≤ K`, then `N ≤ 3 * S`. -/
theorem static_cellProbe_twoProbe_quadratic_break_lb_of_N
    {f : D → BitString N} (hf : IsKSurjective f K)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 2) (hsol : P.Solves f)
    (hK : 4 * (Nat.log 2 N + 1) + 2 ≤ K) :
    N ≤ 3 * S := by
  by_cases hSN : S ≤ N
  · have hlog : Nat.log 2 S ≤ Nat.log 2 N := Nat.log_mono_right hSN
    exact static_cellProbe_twoProbe_quadratic_break_lb hf P hsol (by omega)
  · omega

/-- Explicit instantiation on `polyEvalModP p K N`: for any prime `p ≥ N` and
`K ≥ 4 * (Nat.log 2 N + 1) + 2` (database space `|D| = p ^ K`, i.e. `log₂ |D| = O(log² N)`),
every non-adaptive 2-probe 1-bit static scheme solving `polyEvalModP p K N` requires `N ≤ 3 * S`. -/
theorem polyEvalModP_twoProbe_quadratic_break_lb {p K N S : ℕ} [Fact p.Prime] (hN : N ≤ p)
    (P : NonAdaptiveStaticScheme (Fin K → ZMod p) (Fin N) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP p K N))
    (hK : 4 * (Nat.log 2 N + 1) + 2 ≤ K) :
    N ≤ 3 * S :=
  static_cellProbe_twoProbe_quadratic_break_lb_of_N (polyEvalModP_isKSurjective hN) P hsol hK

end TwoProbeQuadraticBreak

end Cslib.CellProbe
