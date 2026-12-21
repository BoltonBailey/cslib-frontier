/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Lattice
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.ModularLattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

/-!
# The Tamari Binary-Tree Rotation Lattice, Teo–Sethuraman Quantiles, and Stable Roommates

Strictly zero-`Real`, zero-`Complex`, and zero-`noncomputable` lattice combinatorics built directly
on Mathlib's `BinaryTree Unit` / `catalan` / `CovBy` / `IsModularLattice` and this repository's
canonical incomplete-list stable-matching lattice
`CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Lattice`:

1. **Tamari's binary-tree rotation lattice, Huang–Tamari bracket vectors, Stasheff's
   `(n - 1)`-regular associahedron 1-skeleton, and pentagon `N_5` non-modularity**
   (D. Tamari 1951/1962; J. D. Stasheff, *Trans. AMS*, 1963;
   S. Huang and D. Tamari, *J. Combin. Theory Ser. A*, 1972):
   right-rotation relation `TamariRotStep` on Mathlib's
   `BinaryTree Unit`, Catalan-counted `TamariTreeOfSize n` (`Fintype.card = catalan n`), nested
   bracket vectors `TamariBracketVec n`, the computable order isomorphism
   `huangTamariOrderIso : TamariTreeOfSize n ≃o TamariBracketVec n`, finite bounded `Lattice`
   structure (`⊥ = leftCombTree n`, `⊤ = rightCombTree n`, coordinatewise meet `min`, iterated
   bracket-closure join), mirror anti-automorphism `tamariMirrorOrderIso`, exact equivalence
   between single right rotations and Mathlib Hasse cover edges (`CovBy`, `⋖`), Stasheff's
   `(n - 1)`-regularity (`outDeg + inDeg = n - 1` and `2 |E_n| = (n - 1) * catalan n`), and the
   sharp pentagon `N_5` dichotomy (`IsModularLattice ↔ distributive ↔ n ≤ 2`).
2. **Teo–Sethuraman generalized median/quantile stable matchings and Gale–Shapley Stable Roommates**
   (C.-P. Teo and J. Sethuraman, *Math. Oper. Res.*, 1998;
   D. Gale and L. S. Shapley, *Amer. Math. Monthly*, 1962):
   computable `j`-th quantile stable matching `stableQuantile I M j` directly on
   `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.Stable I` via the Birkhoff threshold
   lattice polynomial, simultaneously giving every proposer its exact `j`-th best and every
   receiver its exact `(k - j)`-th best partner among `M 0, …, M k` (specializing at `k = 2s, j = s`
   to the self-dual median stable matching), and Gale–Shapley's non-bipartite Stable Roommates
   dichotomy (`Fin 4` zero-stable-matching counterexample vs `Fin 2` unique existence).

## Main definitions

* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariMirror`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.leftCombTree`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.rightCombTree`: mirror reflection and
  extremal left/right comb trees on Mathlib's `BinaryTree Unit`.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.TamariRotStep`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.TamariLe`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.TamariTreeOfSize`: single right rotation,
  Tamari rotation order, and `n`-node full binary trees.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.IsTamariBracketVec`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.TamariBracketVec`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariBracketCode`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.treeToBracketVec`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.bracketVecToTree`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.huangTamariOrderIso`: Huang–Tamari nested
  bracket vectors and computable order isomorphism `≃o`.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariMirrorOrderIso`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariOutNeighbors`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariInNeighbors`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariCoverEdges`: mirror anti-automorphism
  and associahedron 1-skeleton cover-edge finsets.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.stableQuantile`: computable Teo–Sethuraman
  `j`-th quantile stable matching on `IncompleteInstance.Stable I`.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.RoommatesPref`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.IsStableRoommates`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.galeShapleyRoommatesFour`: non-bipartite
  Stable Roommates model and Gale–Shapley's 4-agent counterexample.

## Main results

* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.card_tamariTreeOfSize`:
  `Fintype.card (TamariTreeOfSize n) = catalan n`.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariTreeOfSize_le_iff`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariBracketVec_le_iff`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.treeToBracketVec_val`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.huangTamariOrderIso_apply`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.huangTamariOrderIso_symm_apply`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.treeToBracketVec_inf`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.bot_tamariTreeOfSize_val`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.top_tamariTreeOfSize_val`: Tamari bounded
  lattice and Huang–Tamari `≃o` specifications.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariLe_mirror_iff`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariMirrorOrderIso_apply`: mirror
  order-duality laws.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamariRotStep_iff_covBy`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.card_tamariOutNeighbors_add_inNeighbors`,
  `Cslib.Combinatorics.TamariLatticeAndStableRoommates.two_mul_card_tamariCoverEdges`: exact Hasse
  cover (`⋖`) characterization and Stasheff's `(n - 1)`-regularity law.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.tamari_modular_and_distributive_iff`: sharp
  pentagon `N_5` dichotomy (`IsModularLattice ↔ distributive ↔ n ≤ 2`).
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.stableQuantile_rank_spec`: Teo–Sethuraman
  proposer `j`-th and receiver `(k - j)`-th rank theorem on `IncompleteInstance.Stable`.
* `Cslib.Combinatorics.TamariLatticeAndStableRoommates.galeShapley_roommates_counterexample`:
  non-bipartite Stable Roommates dichotomy (`Fin 4` impossibility vs `Fin 2` unique existence).

## References

* D. Tamari, *Monoïdes préordonnés et chaînes de Malcev*, Thèse, Paris (1951), and *The algebra
  of bracketings and their enumeration*, Nieuw Arch. Wisk. (1962).
* J. D. Stasheff, *Homotopy associativity of H-spaces I*, Trans. AMS (1963).
* S. Huang and D. Tamari, *Problems of associativity: A simple proof for the lattice property of
  systems ordered by a semi-associative law*, J. Combin. Theory Ser. A (1972).
* C.-P. Teo and J. Sethuraman, *The geometry of fractional stable matchings and its applications*,
  Math. Oper. Res. (1998).
* D. Gale and L. S. Shapley, *College admissions and the stability of marriage*, Amer. Math.
  Monthly (1962).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.TamariLatticeAndStableRoommates

open BinaryTree
open Cslib.Algorithms.Lean.StableMatching
open scoped BigOperators

/-! ### 1. Tamari's binary-tree rotation lattice, Huang–Tamari bracket vectors, & Stasheff `K_n` -/

/-- Left-right mirror reflection of a full binary tree (`BinaryTree Unit`). -/
@[expose] def tamariMirror : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node () L R => .node () (tamariMirror R) (tamariMirror L)

/-- Left-comb (`⊥`) full binary tree with `n` internal nodes. -/
@[expose] def leftCombTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () (leftCombTree k) .nil

/-- Right-comb (`⊤`) full binary tree with `n` internal nodes. -/
@[expose] def rightCombTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () .nil (rightCombTree k)

/-- Mirror reflection preserves the number of internal nodes. -/
theorem tamariMirror_numNodes (T : BinaryTree Unit) :
    (tamariMirror T).numNodes = T.numNodes := by
  induction T with
  | nil => rfl
  | node u L R ihL ihR =>
    cases u
    simp only [tamariMirror, BinaryTree.numNodes]
    omega

/-- Mirror reflection is an involution on `BinaryTree Unit`. -/
theorem tamariMirror_involutive (T : BinaryTree Unit) :
    tamariMirror (tamariMirror T) = T := by
  induction T with
  | nil => rfl
  | node u L R ihL ihR =>
    cases u
    simp only [tamariMirror, ihL, ihR]

/-- Single right-rotation step `((A △ B) △ C) → (A △ (B △ C))` at any internal node. -/
inductive TamariRotStep : BinaryTree Unit → BinaryTree Unit → Prop
  /-- Right rotation at the root: `((A △ B) △ C) → (A △ (B △ C))`. -/
  | rotRoot (A B C : BinaryTree Unit) :
      TamariRotStep (.node () (.node () A B) C) (.node () A (.node () B C))
  /-- Right rotation inside the left subtree. -/
  | rotLeft {L L' : BinaryTree Unit} (R : BinaryTree Unit) :
      TamariRotStep L L' → TamariRotStep (.node () L R) (.node () L' R)
  /-- Right rotation inside the right subtree. -/
  | rotRight (L : BinaryTree Unit) {R R' : BinaryTree Unit} :
      TamariRotStep R R' → TamariRotStep (.node () L R) (.node () L R')

/-- Tamari's reflexive-transitive right-rotation order on `BinaryTree Unit`. -/
@[expose] def TamariLe (S T : BinaryTree Unit) : Prop :=
  Relation.ReflTransGen TamariRotStep S T

/-- Full binary trees (`BinaryTree Unit`) with exactly `n` internal nodes. -/
@[expose] def TamariTreeOfSize (n : ℕ) : Type :=
  {T : BinaryTree Unit // T.numNodes = n}

/-- Decidable equality on `n`-node full binary trees. -/
instance instDecidableEqTamariTreeOfSize (n : ℕ) : DecidableEq (TamariTreeOfSize n) :=
  inferInstanceAs (DecidableEq {T : BinaryTree Unit // T.numNodes = n})

/-- Computable `Fintype` instance on `n`-node full binary trees. -/
@[no_expose] instance instFintypeTamariTreeOfSize (n : ℕ) : Fintype (TamariTreeOfSize n) :=
  Fintype.subtype (BinaryTree.treesOfNumNodesEq n) fun _ => BinaryTree.mem_treesOfNumNodesEq

/-- The number of `n`-node binary trees in the Tamari lattice is the `n`-th Catalan number. -/
theorem card_tamariTreeOfSize (n : ℕ) : Fintype.card (TamariTreeOfSize n) = catalan n := by
  let _ : Fintype {T : BinaryTree Unit // T.numNodes = n} := instFintypeTamariTreeOfSize n
  dsimp only [TamariTreeOfSize]
  rw [Fintype.card_of_subtype (BinaryTree.treesOfNumNodesEq n)
    fun _ => BinaryTree.mem_treesOfNumNodesEq, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- S. Huang and D. Tamari's nested bracket-vector characterization (1972; exact locator not
verified offline). -/
@[expose] def IsTamariBracketVec (n : ℕ) (v : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, i.val ≤ v i ∧ v i < n) ∧
    ∀ i j : Fin n, i ≤ j → j.val ≤ v i → v j ≤ v i

/-- Decidability of the Huang–Tamari nested bracket-vector predicate. -/
instance instDecidablePredIsTamariBracketVec (n : ℕ) : DecidablePred (IsTamariBracketVec n) :=
  fun v => inferInstanceAs (Decidable (
    (∀ i : Fin n, i.val ≤ v i ∧ v i < n) ∧
      ∀ i j : Fin n, i ≤ j → j.val ≤ v i → v j ≤ v i))

/-- Finite type of Huang–Tamari bracket vectors of length `n`. -/
@[expose] def TamariBracketVec (n : ℕ) : Type :=
  {v : Fin n → ℕ // IsTamariBracketVec n v}

/-- Decidable equality on Huang–Tamari bracket vectors of length `n`. -/
instance instDecidableEqTamariBracketVec (n : ℕ) : DecidableEq (TamariBracketVec n) :=
  inferInstanceAs (DecidableEq {v : Fin n → ℕ // IsTamariBracketVec n v})

private def bracketVecEquivFinSubtype (n : ℕ) :
    TamariBracketVec n ≃
      {w : Fin n → Fin n // IsTamariBracketVec n (fun i => (w i).val)} where
  toFun v := ⟨fun i => ⟨v.val i, (v.prop.1 i).2⟩, v.prop⟩
  invFun w := ⟨fun i => (w.val i).val, w.prop⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv w := Subtype.ext (funext fun i => Fin.eta (w.val i) _)

/-- Computable `Fintype` instance on Huang–Tamari bracket vectors of length `n`. -/
@[no_expose] instance instFintypeTamariBracketVec (n : ℕ) : Fintype (TamariBracketVec n) :=
  letI : DecidablePred (fun w : Fin n → Fin n => IsTamariBracketVec n (fun i => (w i).val)) :=
    fun w => instDecidablePredIsTamariBracketVec n (fun i => (w i).val)
  Fintype.ofEquiv _ (bracketVecEquivFinSubtype n).symm

/-! #### Private lattice operations on `TamariBracketVec n` -/

private def bracketMeet {n : ℕ} (u w : TamariBracketVec n) : TamariBracketVec n :=
  ⟨fun i => min (u.val i) (w.val i),
    ⟨fun i => ⟨le_min (u.prop.1 i).1 (w.prop.1 i).1,
        lt_of_le_of_lt (min_le_left _ _) (u.prop.1 i).2⟩,
      fun i j hij hji => le_min
        ((min_le_left _ _).trans (u.prop.2 i j hij (hji.trans (min_le_left _ _))))
        ((min_le_right _ _).trans (w.prop.2 i j hij (hji.trans (min_le_right _ _))))⟩⟩

private def bracketClosureStep {n : ℕ} (z : Fin n → ℕ) (i : Fin n) : ℕ :=
  if hi : i.val ≤ z i then
    (Finset.univ.filter fun j : Fin n => i ≤ j ∧ j.val ≤ z i).sup'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi⟩⟩ z
  else z i

private theorem le_bracketClosureStep {n : ℕ} (z : Fin n → ℕ) (i : Fin n) :
    z i ≤ bracketClosureStep z i := by
  unfold bracketClosureStep
  split_ifs with hi
  · exact Finset.le_sup' z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi⟩)
  · exact le_rfl

private theorem bracketClosureStep_bounds {n : ℕ} {z : Fin n → ℕ}
    (hz : ∀ i : Fin n, i.val ≤ z i ∧ z i < n) (i : Fin n) :
    i.val ≤ bracketClosureStep z i ∧ bracketClosureStep z i < n := by
  have hi := (hz i).1
  refine ⟨hi.trans (le_bracketClosureStep z i), ?_⟩
  simp only [bracketClosureStep, hi, ↓reduceDIte]
  obtain ⟨j, _, hjEq⟩ := Finset.exists_mem_eq_sup'
    (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi⟩⟩ :
      (Finset.univ.filter fun j : Fin n => i ≤ j ∧ j.val ≤ z i).Nonempty) z
  exact hjEq ▸ (hz j).2

private theorem bracketClosureStep_le_of_le {n : ℕ} {z : Fin n → ℕ} {v : TamariBracketVec n}
    (hzv : ∀ i : Fin n, z i ≤ v.val i) (i : Fin n) :
    bracketClosureStep z i ≤ v.val i := by
  unfold bracketClosureStep
  split_ifs with hi
  · refine Finset.sup'_le _ _ fun j hj => ?_
    obtain ⟨_, hij, hji⟩ := Finset.mem_filter.mp hj
    exact (hzv j).trans (v.prop.2 i j hij (hji.trans (hzv i)))
  · exact hzv i

private theorem bracketClosureStep_fixed_isBracket {n : ℕ} {z : Fin n → ℕ}
    (hz : ∀ i : Fin n, i.val ≤ z i ∧ z i < n)
    (hfix : bracketClosureStep z = z) :
    IsTamariBracketVec n z := by
  refine ⟨hz, fun i j hij hji => ?_⟩
  rw [← congrFun hfix i]
  simp only [bracketClosureStep, (hz i).1, ↓reduceDIte]
  exact Finset.le_sup' z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hji⟩)

private theorem bracketClosureStep_iter_bounds {n : ℕ} {z : Fin n → ℕ}
    (hz : ∀ i : Fin n, i.val ≤ z i ∧ z i < n) :
    ∀ k (i : Fin n), i.val ≤ (bracketClosureStep^[k] z) i ∧ (bracketClosureStep^[k] z) i < n
  | 0, i => hz i
  | k + 1, i => Function.iterate_succ_apply' .. ▸
      bracketClosureStep_bounds (bracketClosureStep_iter_bounds hz k) i

private theorem bracketClosureStep_iter_mono {n : ℕ} (z : Fin n → ℕ) :
    ∀ k (i : Fin n), z i ≤ (bracketClosureStep^[k] z) i
  | 0, _ => le_rfl
  | k + 1, i => Function.iterate_succ_apply' .. ▸
      (bracketClosureStep_iter_mono z k i).trans (le_bracketClosureStep _ i)

private theorem bracketClosureStep_iter_le_of_le {n : ℕ} {z : Fin n → ℕ} {v : TamariBracketVec n}
    (hzv : ∀ i : Fin n, z i ≤ v.val i) :
    ∀ k (i : Fin n), (bracketClosureStep^[k] z) i ≤ v.val i
  | 0, i => hzv i
  | k + 1, i => Function.iterate_succ_apply' .. ▸
      bracketClosureStep_le_of_le (bracketClosureStep_iter_le_of_le hzv k) i

private theorem bracketClosureStep_iter_fixed {n : ℕ} {z : Fin n → ℕ}
    (hz : ∀ i : Fin n, i.val ≤ z i ∧ z i < n) :
    bracketClosureStep (bracketClosureStep^[n * n] z) = bracketClosureStep^[n * n] z := by
  let S : ℕ → ℕ := fun k => ∑ i : Fin n, (bracketClosureStep^[k] z) i
  have hstep_lt : ∀ k, bracketClosureStep (bracketClosureStep^[k] z) ≠ bracketClosureStep^[k] z →
      S k < S (k + 1) := fun k hne => by
    have hex : ∃ i : Fin n, (bracketClosureStep^[k] z) i < (bracketClosureStep^[k + 1] z) i := by
      by_contra! hno
      exact hne (funext fun i => by
        have h := hno i
        rw [Function.iterate_succ_apply'] at h
        exact le_antisymm h (le_bracketClosureStep _ i))
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_lt_sum (fun i _ => by
      rw [Function.iterate_succ_apply']; exact le_bracketClosureStep _ i)
      ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hfix_prop : ∀ k, bracketClosureStep (bracketClosureStep^[k] z) = bracketClosureStep^[k] z →
      ∀ m, k ≤ m → bracketClosureStep (bracketClosureStep^[m] z) = bracketClosureStep^[m] z := by
    intro k hk m hkm
    induction hkm with
    | refl => exact hk
    | @step _ _ ih => rwa [Function.iterate_succ_apply', ih]
  by_contra hne
  have hall_ne : ∀ k ≤ n * n,
      bracketClosureStep (bracketClosureStep^[k] z) ≠ bracketClosureStep^[k] z :=
    fun k hk hEq => hne (hfix_prop k hEq (n * n) hk)
  have hgrow : ∀ k ≤ n * n, S 0 + k ≤ S k := fun k hk => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := ih (Nat.le_of_succ_le hk)
      have := hstep_lt k (hall_ne k (Nat.le_of_succ_le hk))
      omega
  have hsum_le : S (n * n + 1) ≤ n * n :=
    (Finset.sum_le_sum fun i _ =>
      Nat.le_of_lt (bracketClosureStep_iter_bounds hz (n * n + 1) i).2).trans_eq
      (by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin])
  have := hstep_lt (n * n) (hall_ne (n * n) le_rfl)
  have := hgrow (n * n) le_rfl
  omega

private def bracketJoin {n : ℕ} (u w : TamariBracketVec n) : TamariBracketVec n :=
  let m : Fin n → ℕ := fun i => max (u.val i) (w.val i)
  have hm : ∀ i : Fin n, i.val ≤ m i ∧ m i < n := fun i =>
    ⟨(u.prop.1 i).1.trans (le_max_left _ _), max_lt (u.prop.1 i).2 (w.prop.1 i).2⟩
  ⟨bracketClosureStep^[n * n] m,
    bracketClosureStep_fixed_isBracket (bracketClosureStep_iter_bounds hm (n * n))
      (bracketClosureStep_iter_fixed hm)⟩

/-- Lattice structure on Huang–Tamari bracket vectors (coordinatewise meet and closure join). -/
@[no_expose] instance instLatticeTamariBracketVec (n : ℕ) : Lattice (TamariBracketVec n) where
  le u v := ∀ i : Fin n, u.val i ≤ v.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := le_trans (h1 i) (h2 i)
  le_antisymm u v h1 h2 := Subtype.ext (funext fun i => le_antisymm (h1 i) (h2 i))
  sup := bracketJoin
  le_sup_left u w i :=
    le_trans (le_max_left (u.val i) (w.val i))
      (bracketClosureStep_iter_mono (fun j => max (u.val j) (w.val j)) (n * n) i)
  le_sup_right u w i :=
    le_trans (le_max_right (u.val i) (w.val i))
      (bracketClosureStep_iter_mono (fun j => max (u.val j) (w.val j)) (n * n) i)
  sup_le u w v huv hwv i :=
    bracketClosureStep_iter_le_of_le (fun j => max_le (huv j) (hwv j)) (n * n) i
  inf := bracketMeet
  inf_le_left u w i := min_le_left (u.val i) (w.val i)
  inf_le_right u w i := min_le_right (u.val i) (w.val i)
  le_inf u w v hvu hvw i := le_min (hvu i) (hvw i)

/-- Bounded-order structure on Huang–Tamari bracket vectors (`⊥ = id`, `⊤ = const (n - 1)`). -/
@[no_expose] instance instBoundedOrderTamariBracketVec (n : ℕ) :
    BoundedOrder (TamariBracketVec n) where
  bot := ⟨fun i => i.val, ⟨fun i => ⟨le_rfl, i.isLt⟩, fun _ _ _ hji => hji⟩⟩
  bot_le v i := (v.prop.1 i).1
  top := ⟨fun _ => n - 1,
    ⟨fun i => by dsimp only; have := i.isLt; exact ⟨by omega, by omega⟩, fun _ _ _ _ => le_rfl⟩⟩
  le_top v i := Nat.le_sub_one_of_lt (v.prop.1 i).2

/-- Coordinatewise characterization of the order on `TamariBracketVec n`. -/
theorem tamariBracketVec_le_iff {n : ℕ} (u v : TamariBracketVec n) :
    u ≤ v ↔ ∀ i : Fin n, u.val i ≤ v.val i :=
  Iff.rfl

/-! #### Private Huang–Tamari tree/bracket-vector bijection and rotation equivalence -/

/-- Computable in-order Huang–Tamari bracket code on `BinaryTree Unit`: `tamariBracketCode T k`
returns the rightmost in-order index inside the subtree rooted at node `k`. -/
@[expose] def tamariBracketCode : BinaryTree Unit → ℕ → ℕ
  | .nil, _ => 0
  | .node () L R, k =>
    if k < L.numNodes then tamariBracketCode L k
    else if k = L.numNodes then L.numNodes + R.numNodes
    else L.numNodes + 1 + tamariBracketCode R (k - L.numNodes - 1)

private abbrev toBV : BinaryTree Unit → ℕ → ℕ := tamariBracketCode

private theorem toBV_node_lt {L R : BinaryTree Unit} {k : ℕ} (h : k < L.numNodes) :
    toBV (.node () L R) k = toBV L k := by
  simp only [toBV, tamariBracketCode, h, ↓reduceIte]

private theorem toBV_node_eq (L R : BinaryTree Unit) :
    toBV (.node () L R) L.numNodes = L.numNodes + R.numNodes := by
  simp only [toBV, tamariBracketCode, lt_irrefl, ↓reduceIte]

private theorem toBV_node_gt {L R : BinaryTree Unit} {k : ℕ} (h : L.numNodes < k) :
    toBV (.node () L R) k = L.numNodes + 1 + toBV R (k - L.numNodes - 1) := by
  simp only [toBV, tamariBracketCode, not_lt_of_gt h, ne_of_gt h, ↓reduceIte]

private theorem toBV_bounds (T : BinaryTree Unit) :
    ∀ k < T.numNodes, k ≤ toBV T k ∧ toBV T k < T.numNodes := by
  induction T with
  | nil => intro k hk; simp only [BinaryTree.numNodes] at hk; omega
  | node u L R ihL ihR =>
    cases u
    intro k hk
    simp only [BinaryTree.numNodes] at hk ⊢
    rcases lt_trichotomy k L.numNodes with hlt | rfl | hgt
    · rw [toBV_node_lt hlt]
      have h := ihL k hlt
      omega
    · rw [toBV_node_eq]
      omega
    · rw [toBV_node_gt hgt]
      have h := ihR (k - L.numNodes - 1) (by omega)
      omega

private theorem toBV_nested (T : BinaryTree Unit) :
    ∀ i j, i ≤ j → j < T.numNodes → j ≤ toBV T i → toBV T j ≤ toBV T i := by
  induction T with
  | nil => intro i j _ hj; simp only [BinaryTree.numNodes] at hj; omega
  | node u L R ihL ihR =>
    cases u
    intro i j hij hj hji
    simp only [BinaryTree.numNodes] at hj
    rcases lt_trichotomy i L.numNodes with hiL | rfl | hiR
    · rw [toBV_node_lt hiL] at hji ⊢
      have hbL := (toBV_bounds L i hiL).2
      have hjL : j < L.numNodes := by omega
      rw [toBV_node_lt hjL]
      exact ihL i j hij hjL hji
    · rw [toBV_node_eq] at hji ⊢
      rcases eq_or_lt_of_le hij with rfl | hjR
      · rw [toBV_node_eq]
      · rw [toBV_node_gt hjR]
        have hbR := (toBV_bounds R (j - L.numNodes - 1) (by omega)).2
        omega
    · rw [toBV_node_gt hiR] at hji ⊢
      have hjR : L.numNodes < j := lt_of_lt_of_le hiR hij
      rw [toBV_node_gt hjR]
      have h := ihR (i - L.numNodes - 1) (j - L.numNodes - 1) (by omega) (by omega)
        (by omega)
      omega

private theorem toBV_isTamariBracketVec (n : ℕ) (T : TamariTreeOfSize n) :
    IsTamariBracketVec n (fun i => toBV T.val i.val) := by
  refine ⟨fun i => ?_, fun i j hij hji => ?_⟩
  · have h := toBV_bounds T.val i.val (by rw [T.prop]; exact i.isLt)
    rw [T.prop] at h
    exact h
  · exact toBV_nested T.val i.val j.val hij (by rw [T.prop]; exact j.isLt) hji

/-- Computable in-order Huang–Tamari encoding of a full binary tree as a bracket vector. -/
def treeToBracketVec (n : ℕ) : TamariTreeOfSize n → TamariBracketVec n :=
  fun T => ⟨fun i => toBV T.val i.val, toBV_isTamariBracketVec n T⟩

/-- Coordinate evaluation of `treeToBracketVec n T` via `tamariBracketCode`. -/
theorem treeToBracketVec_val {n : ℕ} (T : TamariTreeOfSize n) (i : Fin n) :
    (treeToBracketVec n T).val i = tamariBracketCode T.val i.val := by
  rfl

private def IsClosedBV (v : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  (∀ i, lo ≤ i → i < hi → i ≤ v i ∧ v i < hi) ∧
    ∀ i j, lo ≤ i → i ≤ j → j < hi → j ≤ v i → v j ≤ v i

private theorem exists_root_of_isClosedBV {v : ℕ → ℕ} {lo hi : ℕ}
    (hv : IsClosedBV v lo hi) (hlt : lo < hi) :
    ∃ r, lo ≤ r ∧ r < hi ∧ v r = hi - 1 := by
  suffices h : ∀ d i, lo ≤ i → i < hi → hi - i = d → ∃ r, i ≤ r ∧ r < hi ∧ v r = hi - 1 by
    exact h (hi - lo) lo le_rfl hlt rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hi1 hi2 hd
    have hvi := hv.1 i hi1 hi2
    by_cases hEq : v i = hi - 1
    · exact ⟨i, le_rfl, hi2, hEq⟩
    · have hnxt_lt : v i + 1 < hi := by omega
      have hnxt_d : hi - (v i + 1) < d := by omega
      obtain ⟨r, hr1, hr2, hr3⟩ := ih (hi - (v i + 1)) hnxt_d (v i + 1) (by omega) hnxt_lt rfl
      exact ⟨r, by omega, hr2, hr3⟩

private def findRoot (v : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  if _ : lo < hi then
    if v lo = hi - 1 then lo else findRoot v (lo + 1) hi
  else lo
termination_by hi - lo

private theorem findRoot_spec {v : ℕ → ℕ} {lo hi : ℕ} (hv : IsClosedBV v lo hi) (hlt : lo < hi) :
    lo ≤ findRoot v lo hi ∧ findRoot v lo hi < hi ∧ v (findRoot v lo hi) = hi - 1 ∧
      ∀ i, lo ≤ i → i < findRoot v lo hi → v i ≠ hi - 1 := by
  suffices h : ∀ d a, lo ≤ a → a < hi → hi - a = d →
      (∃ r, a ≤ r ∧ r < hi ∧ v r = hi - 1) →
      a ≤ findRoot v a hi ∧ findRoot v a hi < hi ∧ v (findRoot v a hi) = hi - 1 ∧
        ∀ i, a ≤ i → i < findRoot v a hi → v i ≠ hi - 1 by
    exact h (hi - lo) lo le_rfl hlt rfl (exists_root_of_isClosedBV hv hlt)
  intro d
  induction d with
  | zero => intro a _ ha2 hd _; omega
  | succ d ih =>
    intro a ha1 ha2 hd hex
    unfold findRoot
    simp only [ha2, ↓reduceDIte]
    split_ifs with hEq
    · exact ⟨le_rfl, ha2, hEq, fun _ hi1 hi2 => by omega⟩
    · obtain ⟨r, hr1, hr2, hr3⟩ := hex
      have ha_lt_r : a < r := by
        rcases eq_or_lt_of_le hr1 with rfl | hlt'
        · exact absurd hr3 hEq
        · exact hlt'
      have hrec := ih (a + 1) (by omega) (by omega) (by omega) ⟨r, by omega, hr2, hr3⟩
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, fun i hi1 hi2 => ?_⟩
      rcases eq_or_lt_of_le hi1 with rfl | hlt'
      · exact hEq
      · exact hrec.2.2.2 i (by omega) hi2

private theorem findRoot_left_closed {v : ℕ → ℕ} {lo hi : ℕ} (hv : IsClosedBV v lo hi)
    (hlt : lo < hi) :
    IsClosedBV v lo (findRoot v lo hi) := by
  obtain ⟨hr1, hr2, hr3, hmin⟩ := findRoot_spec hv hlt
  refine ⟨fun i hi1 hi2 => ⟨(hv.1 i hi1 (lt_trans hi2 hr2)).1, ?_⟩,
    fun i j hi1 hij hj2 hji => hv.2 i j hi1 hij (lt_trans hj2 hr2) hji⟩
  by_contra hge
  push Not at hge
  have h1 : v (findRoot v lo hi) ≤ v i :=
    hv.2 i (findRoot v lo hi) hi1 (le_of_lt hi2) hr2 hge
  have h2 : v i < hi := (hv.1 i hi1 (lt_trans hi2 hr2)).2
  exact hmin i hi1 hi2 (by omega)

private theorem findRoot_right_closed {v : ℕ → ℕ} {lo hi : ℕ} (hv : IsClosedBV v lo hi)
    (hlt : lo < hi) :
    IsClosedBV v (findRoot v lo hi + 1) hi := by
  obtain ⟨hr1, hr2, _, _⟩ := findRoot_spec hv hlt
  exact ⟨fun i hi1 hi2 => hv.1 i (by omega) hi2,
    fun i j hi1 hij hj2 hji => hv.2 i j (by omega) hij hj2 hji⟩

private def fromBVSlice (v : ℕ → ℕ) (lo hi : ℕ) : BinaryTree Unit :=
  if _ : lo < hi then
    let r := findRoot v lo hi
    if _ : lo ≤ r ∧ r < hi then
      .node () (fromBVSlice v lo r) (fromBVSlice v (r + 1) hi)
    else .nil
  else .nil
termination_by hi - lo

private theorem fromBVSlice_eq_node {v : ℕ → ℕ} {lo hi : ℕ} (hv : IsClosedBV v lo hi)
    (hlt : lo < hi) :
    fromBVSlice v lo hi =
      .node () (fromBVSlice v lo (findRoot v lo hi)) (fromBVSlice v (findRoot v lo hi + 1) hi) := by
  obtain ⟨hr1, hr2, _, _⟩ := findRoot_spec hv hlt
  rw [fromBVSlice]
  simp only [hlt, ↓reduceDIte, hr1, hr2, and_self]

private theorem fromBVSlice_size {v : ℕ → ℕ} :
    ∀ d lo hi, hi - lo = d → IsClosedBV v lo hi →
      (fromBVSlice v lo hi).numNodes = hi - lo := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hv
    by_cases hlt : lo < hi
    · obtain ⟨hr1, hr2, _, _⟩ := findRoot_spec hv hlt
      rw [fromBVSlice_eq_node hv hlt, BinaryTree.numNodes]
      have hL := ih (findRoot v lo hi - lo) (by omega) lo (findRoot v lo hi) rfl
        (findRoot_left_closed hv hlt)
      have hR := ih (hi - (findRoot v lo hi + 1)) (by omega) (findRoot v lo hi + 1) hi rfl
        (findRoot_right_closed hv hlt)
      omega
    · rw [fromBVSlice]
      simp only [hlt, ↓reduceDIte, BinaryTree.numNodes]
      omega

private theorem toBV_fromBVSlice {v : ℕ → ℕ} :
    ∀ d lo hi, hi - lo = d → IsClosedBV v lo hi →
      ∀ k, k < hi - lo → lo + toBV (fromBVSlice v lo hi) k = v (lo + k) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hv k hk
    have hlt : lo < hi := by omega
    obtain ⟨hr1, hr2, hr3, _⟩ := findRoot_spec hv hlt
    set r := findRoot v lo hi
    have hvL := findRoot_left_closed hv hlt
    have hvR := findRoot_right_closed hv hlt
    have hsL : (fromBVSlice v lo r).numNodes = r - lo := fromBVSlice_size _ lo r rfl hvL
    have hsR : (fromBVSlice v (r + 1) hi).numNodes = hi - (r + 1) :=
      fromBVSlice_size _ (r + 1) hi rfl hvR
    rw [fromBVSlice_eq_node hv hlt]
    rcases lt_trichotomy k (fromBVSlice v lo r).numNodes with h1 | h2 | h3
    · rw [toBV_node_lt h1]
      exact ih (r - lo) (by omega) lo r rfl hvL k (by omega)
    · rw [h2, toBV_node_eq, hsL, hsR, show lo + (r - lo) = r by omega, hr3]
      omega
    · rw [toBV_node_gt h3, hsL]
      have hR := ih (hi - (r + 1)) (by omega) (r + 1) hi rfl hvR (k - (r - lo) - 1) (by omega)
      rw [show r + 1 + (k - (r - lo) - 1) = lo + k by omega] at hR
      dsimp only [r] at hR ⊢
      omega

private theorem fromBVSlice_toBV (T : BinaryTree Unit) :
    ∀ (v : ℕ → ℕ) (lo : ℕ),
      (∀ k < T.numNodes, v (lo + k) = lo + toBV T k) →
      fromBVSlice v lo (lo + T.numNodes) = T := by
  induction T with
  | nil =>
    intro v lo _
    simp only [BinaryTree.numNodes, add_zero, fromBVSlice, lt_irrefl, ↓reduceDIte]
  | node u L R ihL ihR =>
    cases u
    intro v lo hv
    simp only [BinaryTree.numNodes] at hv
    have hhi : lo < lo + (BinaryTree.node () L R).numNodes := by
      simp only [BinaryTree.numNodes]
      omega
    have hval_at : ∀ i, lo ≤ i → i < lo + (BinaryTree.node () L R).numNodes →
        v i = lo + toBV (.node () L R) (i - lo) := fun i hi1 hi2 => by
      simp only [BinaryTree.numNodes] at hi2
      simpa only [show lo + (i - lo) = i by omega] using hv (i - lo) (by omega)
    have hclosed : IsClosedBV v lo (lo + (BinaryTree.node () L R).numNodes) := by
      refine ⟨fun i hi1 hi2 => ?_, fun i j hi1 hij hj2 hji => ?_⟩
      · rw [hval_at i hi1 hi2]
        have hb := toBV_bounds (.node () L R) (i - lo) (by omega)
        omega
      · rw [hval_at i hi1 (lt_of_le_of_lt hij hj2)] at hji ⊢
        rw [hval_at j (le_trans hi1 hij) hj2]
        have hn := toBV_nested (.node () L R) (i - lo) (j - lo) (by omega) (by omega) (by omega)
        omega
    have hroot : findRoot v lo (lo + (BinaryTree.node () L R).numNodes) = lo + L.numNodes := by
      obtain ⟨hr1, hr2, hr3, hmin⟩ := findRoot_spec hclosed hhi
      have hval : v (lo + L.numNodes) = lo + (BinaryTree.node () L R).numNodes - 1 := by
        rw [hv L.numNodes (by omega), toBV_node_eq]
        simp only [BinaryTree.numNodes]
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set r := findRoot v lo (lo + (BinaryTree.node () L R).numNodes)
        have hr_lt : r - lo < L.numNodes := by omega
        rw [hval_at r hr1 hr2, toBV_node_lt hr_lt] at hr3
        have hb := (toBV_bounds L (r - lo) hr_lt).2
        simp only [BinaryTree.numNodes] at hr3
        omega
      · exact hmin (lo + L.numNodes) (by omega) hgt hval
    rw [fromBVSlice_eq_node hclosed hhi, hroot]
    congr 1
    · exact ihL v lo fun k hk => (hv k (by omega)).trans (by rw [toBV_node_lt hk])
    · rw [show lo + (BinaryTree.node () L R).numNodes = (lo + L.numNodes + 1) + R.numNodes by
        simp only [BinaryTree.numNodes]; omega]
      exact ihR v (lo + L.numNodes + 1) fun k hk => by
        have h1 := hv (L.numNodes + 1 + k) (by omega)
        rw [show lo + (L.numNodes + 1 + k) = lo + L.numNodes + 1 + k by omega,
          toBV_node_gt (by omega), show L.numNodes + 1 + k - L.numNodes - 1 = k by omega] at h1
        omega

private def extendBV {n : ℕ} (v : TamariBracketVec n) (i : ℕ) : ℕ :=
  if hi : i < n then v.val ⟨i, hi⟩ else 0

private theorem extendBV_isClosedBV {n : ℕ} (v : TamariBracketVec n) :
    IsClosedBV (extendBV v) 0 n :=
  ⟨fun i _ hi => by simpa only [extendBV, hi, ↓reduceDIte] using v.prop.1 ⟨i, hi⟩,
    fun i j _ hij hj hji => by
      have hi : i < n := lt_of_le_of_lt hij hj
      simp only [extendBV, hi, hj, ↓reduceDIte] at hji ⊢
      exact v.prop.2 ⟨i, hi⟩ ⟨j, hj⟩ hij hji⟩

/-- Computable inverse reconstruction of a full binary tree from a Huang–Tamari bracket vector. -/
def bracketVecToTree (n : ℕ) : TamariBracketVec n → TamariTreeOfSize n :=
  fun v => ⟨fromBVSlice (extendBV v) 0 n, by
    simpa only [Nat.sub_zero] using
      fromBVSlice_size n 0 n (Nat.sub_zero n) (extendBV_isClosedBV v)⟩

private theorem bracketVecToTree_treeToBracketVec (n : ℕ) (T : TamariTreeOfSize n) :
    bracketVecToTree n (treeToBracketVec n T) = T := by
  apply Subtype.ext
  have h1 := fromBVSlice_toBV T.val (extendBV (treeToBracketVec n T)) 0 fun k hk => by
    have hkn : k < n := T.prop ▸ hk
    simp only [zero_add, extendBV, hkn, ↓reduceDIte, treeToBracketVec]
  rwa [zero_add, T.prop] at h1

private theorem treeToBracketVec_bracketVecToTree (n : ℕ) (v : TamariBracketVec n) :
    treeToBracketVec n (bracketVecToTree n v) = v := by
  apply Subtype.ext
  funext i
  dsimp only [treeToBracketVec, bracketVecToTree]
  have h := toBV_fromBVSlice n 0 n (Nat.sub_zero n) (extendBV_isClosedBV v) i.val
    (by simpa only [Nat.sub_zero] using i.isLt)
  simpa only [zero_add, extendBV, i.isLt, ↓reduceDIte] using h

private def treeBracketEquiv (n : ℕ) : TamariTreeOfSize n ≃ TamariBracketVec n where
  toFun := treeToBracketVec n
  invFun := bracketVecToTree n
  left_inv := bracketVecToTree_treeToBracketVec n
  right_inv := treeToBracketVec_bracketVecToTree n

private theorem tamariRotStep_size {S T : BinaryTree Unit} (h : TamariRotStep S T) :
    S.numNodes = T.numNodes := by
  induction h with
  | rotRoot A B C => simp only [BinaryTree.numNodes]; omega
  | rotLeft R _ ih => simp only [BinaryTree.numNodes]; omega
  | rotRight L _ ih => simp only [BinaryTree.numNodes]; omega

private theorem toBV_rotRoot (A B C : BinaryTree Unit) (k : ℕ) :
    toBV (.node () A (.node () B C)) k =
      if k = A.numNodes then
        A.numNodes + B.numNodes + 1 + C.numNodes
      else
        toBV (.node () (.node () A B) C) k := by
  rcases lt_trichotomy k A.numNodes with hltA | rfl | hgtA
  · simp only [ne_of_lt hltA, ↓reduceIte]
    rw [toBV_node_lt hltA, toBV_node_lt (by simp only [BinaryTree.numNodes]; omega),
      toBV_node_lt hltA]
  · simp only [↓reduceIte, toBV_node_eq, BinaryTree.numNodes]
    omega
  · simp only [ne_of_gt hgtA, ↓reduceIte, toBV_node_gt hgtA]
    rcases lt_trichotomy (k - A.numNodes - 1) B.numNodes with hltB | hEqB | hgtB
    · rw [toBV_node_lt hltB,
        toBV_node_lt (by simp only [BinaryTree.numNodes]; omega), toBV_node_gt hgtA]
    · rw [hEqB, toBV_node_eq,
        show k = (BinaryTree.node () A B).numNodes by simp only [BinaryTree.numNodes]; omega,
        toBV_node_eq]
      simp only [BinaryTree.numNodes]
      omega
    · rw [toBV_node_gt hgtB, toBV_node_gt (by simp only [BinaryTree.numNodes]; omega)]
      simp only [BinaryTree.numNodes]
      rw [show k - A.numNodes - 1 - B.numNodes - 1 = k - (A.numNodes + B.numNodes + 1) - 1 by omega]
      omega

private theorem toBV_rotStep_spec {S T : BinaryTree Unit} (h : TamariRotStep S T) :
    ∃ i < S.numNodes,
      toBV S i + 1 < S.numNodes ∧
      (∀ k < S.numNodes,
        toBV T k = if k = i then toBV S (toBV S i + 1) else toBV S k) := by
  induction h with
  | rotRoot A B C =>
    have hv : toBV (.node () (.node () A B) C) A.numNodes = A.numNodes + B.numNodes := by
      rw [toBV_node_lt (by simp only [BinaryTree.numNodes]; omega), toBV_node_eq]
    have hvp : toBV (.node () (.node () A B) C) (A.numNodes + B.numNodes + 1) =
        A.numNodes + B.numNodes + 1 + C.numNodes := by
      rw [show A.numNodes + B.numNodes + 1 = (BinaryTree.node () A B).numNodes from rfl,
        toBV_node_eq]
    refine ⟨A.numNodes, by simp only [BinaryTree.numNodes]; omega,
      by rw [hv]; simp only [BinaryTree.numNodes]; omega, fun k _ => ?_⟩
    rw [hv, hvp]
    exact toBV_rotRoot A B C k
  | @rotLeft L L' R hstep ih =>
    obtain ⟨i, hi, hip, hspec⟩ := ih
    have hsize := tamariRotStep_size hstep
    have hvi : toBV (.node () L R) i = toBV L i := toBV_node_lt hi
    have hvp : toBV (.node () L R) (toBV L i + 1) = toBV L (toBV L i + 1) := toBV_node_lt hip
    refine ⟨i, by simp only [BinaryTree.numNodes]; omega,
      by rw [hvi]; simp only [BinaryTree.numNodes]; omega, fun k hk => ?_⟩
    rw [hvi, hvp]
    rcases lt_trichotomy k L.numNodes with hkL | rfl | hkR
    · rw [toBV_node_lt (hsize ▸ hkL), toBV_node_lt hkL]
      exact hspec k hkL
    · simp only [ne_of_gt hi, ↓reduceIte]
      rw [hsize, toBV_node_eq, ← hsize, toBV_node_eq]
    · simp only [show k ≠ i by omega, ↓reduceIte]
      rw [toBV_node_gt (hsize ▸ hkR), toBV_node_gt hkR, ← hsize]
  | @rotRight L R R' hstep ih =>
    obtain ⟨i, hi, hip, hspec⟩ := ih
    have hsize := tamariRotStep_size hstep
    have hvi : toBV (.node () L R) (L.numNodes + 1 + i) = L.numNodes + 1 + toBV R i := by
      rw [toBV_node_gt (by omega), show L.numNodes + 1 + i - L.numNodes - 1 = i by omega]
    have hvp : toBV (.node () L R) (L.numNodes + 1 + toBV R i + 1) =
        L.numNodes + 1 + toBV R (toBV R i + 1) := by
      rw [toBV_node_gt (by omega),
        show L.numNodes + 1 + toBV R i + 1 - L.numNodes - 1 = toBV R i + 1 by omega]
    refine ⟨L.numNodes + 1 + i, by simp only [BinaryTree.numNodes]; omega,
      by rw [hvi]; simp only [BinaryTree.numNodes]; omega, fun k hk => ?_⟩
    rw [hvi, hvp]
    rcases lt_trichotomy k L.numNodes with hkL | rfl | hkR
    · simp only [show k ≠ L.numNodes + 1 + i by omega, ↓reduceIte, toBV_node_lt hkL]
    · simp only [show L.numNodes ≠ L.numNodes + 1 + i by omega, ↓reduceIte, toBV_node_eq, hsize]
    · rw [toBV_node_gt hkR, toBV_node_gt hkR,
        hspec _ (by simp only [BinaryTree.numNodes] at hk; omega)]
      by_cases hEq : k = L.numNodes + 1 + i
      · subst hEq
        simp only [show L.numNodes + 1 + i - L.numNodes - 1 = i by omega, ↓reduceIte]
      · simp only [hEq, show k - L.numNodes - 1 ≠ i by omega, ↓reduceIte]

private theorem toBV_le_of_rotStep {S T : BinaryTree Unit} (h : TamariRotStep S T)
    (k : ℕ) (hk : k < S.numNodes) :
    toBV S k ≤ toBV T k := by
  obtain ⟨i, _, hip, hspec⟩ := toBV_rotStep_spec h
  rw [hspec k hk]
  split_ifs with heq
  · subst heq
    have := (toBV_bounds S (toBV S k + 1) hip).1
    omega
  · exact le_rfl

private theorem toBV_le_of_tamariLe {S T : BinaryTree Unit} (h : TamariLe S T) :
    S.numNodes = T.numNodes ∧ ∀ k < S.numNodes, toBV S k ≤ toBV T k := by
  induction h with
  | refl => exact ⟨rfl, fun _ _ => le_rfl⟩
  | @tail B C _ hstep ih =>
    exact ⟨ih.1.trans (tamariRotStep_size hstep),
      fun k hk => (ih.2 k hk).trans (toBV_le_of_rotStep hstep k (ih.1 ▸ hk))⟩

private theorem exists_rotStep_at_eq (T : BinaryTree Unit) :
    ∀ i < T.numNodes,
      toBV T i + 1 < T.numNodes →
      (∀ q < i, toBV T q ≠ toBV T i) →
      ∃ T', TamariRotStep T T' ∧ T'.numNodes = T.numNodes ∧
        ∀ k < T.numNodes,
          toBV T' k = if k = i then toBV T (toBV T i + 1) else toBV T k := by
  induction T with
  | nil => intro i hi; simp only [BinaryTree.numNodes] at hi; omega
  | node u L R ihL ihR =>
    cases u
    intro i hi hip hmin
    rcases lt_trichotomy i L.numNodes with hiL | rfl | hiR
    · have hvi : toBV (.node () L R) i = toBV L i := toBV_node_lt hiL
      have hvi_lt : toBV L i < L.numNodes := (toBV_bounds L i hiL).2
      by_cases hstrict : toBV L i + 1 < L.numNodes
      · have hminL : ∀ q < i, toBV L q ≠ toBV L i := fun q hq => by
          simpa only [toBV_node_lt (lt_trans hq hiL), hvi] using hmin q hq
        obtain ⟨L', hstep, hsize, hspec⟩ := ihL i hiL hstrict hminL
        refine ⟨.node () L' R, .rotLeft R hstep, by simp only [BinaryTree.numNodes]; omega,
          fun k hk => ?_⟩
        rw [hvi, toBV_node_lt hstrict]
        rcases lt_trichotomy k L.numNodes with hkL | rfl | hkR
        · rw [toBV_node_lt (by omega), toBV_node_lt hkL]
          exact hspec k hkL
        · simp only [ne_of_gt hiL, ↓reduceIte]
          rw [← hsize, toBV_node_eq, hsize, toBV_node_eq]
        · simp only [show k ≠ i by omega, ↓reduceIte]
          rw [toBV_node_gt (by omega), toBV_node_gt hkR, hsize]
      · have hvi_eq : toBV L i = L.numNodes - 1 := by omega
        cases L with
        | nil => simp only [BinaryTree.numNodes] at hiL; omega
        | node v A B =>
          cases v
          have hrootA : toBV (.node () A B) A.numNodes = A.numNodes + B.numNodes :=
            toBV_node_eq A B
          have hiA : i = A.numNodes := by
            rcases lt_trichotomy i A.numNodes with hlt | heq | hgt
            · have := (toBV_bounds A i hlt).2
              rw [toBV_node_lt hlt] at hvi_eq
              simp only [BinaryTree.numNodes] at hvi_eq
              omega
            · exact heq
            · have h1 := hmin A.numNodes hgt
              rw [toBV_node_lt (by simp only [BinaryTree.numNodes]; omega), hvi, hrootA] at h1
              simp only [BinaryTree.numNodes] at hvi_eq
              omega
          subst hiA
          refine ⟨.node () A (.node () B R), .rotRoot A B R,
            by simp only [BinaryTree.numNodes]; omega, fun k _ => ?_⟩
          rw [hvi, hrootA,
            show A.numNodes + B.numNodes + 1 = (BinaryTree.node () A B).numNodes from rfl,
            toBV_node_eq]
          exact toBV_rotRoot A B R k
    · rw [toBV_node_eq] at hip
      simp only [BinaryTree.numNodes] at hip
      omega
    · have hiR_lt : i - L.numNodes - 1 < R.numNodes := by
        simp only [BinaryTree.numNodes] at hi; omega
      have hvi : toBV (.node () L R) i = L.numNodes + 1 + toBV R (i - L.numNodes - 1) :=
        toBV_node_gt hiR
      have hipR : toBV R (i - L.numNodes - 1) + 1 < R.numNodes := by
        rw [hvi] at hip; simp only [BinaryTree.numNodes] at hip; omega
      have hminR : ∀ q < i - L.numNodes - 1, toBV R q ≠ toBV R (i - L.numNodes - 1) :=
        fun q hq hEq => by
          have h1 := hmin (L.numNodes + 1 + q) (by omega)
          rw [toBV_node_gt (by omega), hvi,
            show L.numNodes + 1 + q - L.numNodes - 1 = q by omega, hEq] at h1
          exact h1 rfl
      obtain ⟨R', hstep, hsize, hspec⟩ := ihR (i - L.numNodes - 1) hiR_lt hipR hminR
      refine ⟨.node () L R', .rotRight L hstep, by simp only [BinaryTree.numNodes]; omega,
        fun k hk => ?_⟩
      have hvp : toBV (.node () L R) (toBV (.node () L R) i + 1) =
          L.numNodes + 1 + toBV R (toBV R (i - L.numNodes - 1) + 1) := by
        rw [hvi, toBV_node_gt (by omega),
          show L.numNodes + 1 + toBV R (i - L.numNodes - 1) + 1 - L.numNodes - 1 =
            toBV R (i - L.numNodes - 1) + 1 by omega]
      rw [hvp]
      rcases lt_trichotomy k L.numNodes with hkL | rfl | hkR
      · simp only [show k ≠ i by omega, ↓reduceIte, toBV_node_lt hkL]
      · simp only [ne_of_lt hiR, ↓reduceIte, toBV_node_eq, hsize]
      · rw [toBV_node_gt hkR, toBV_node_gt hkR,
          hspec _ (by simp only [BinaryTree.numNodes] at hk; omega)]
        by_cases hEq : k = i
        · subst hEq; simp only [↓reduceIte]
        · simp only [hEq, show k - L.numNodes - 1 ≠ i - L.numNodes - 1 by omega, ↓reduceIte]

private theorem tamariLe_of_treeToBracketVec_le {n : ℕ} :
    ∀ d (S T : TamariTreeOfSize n),
      treeToBracketVec n S ≤ treeToBracketVec n T →
      (∑ j : Fin n, ((treeToBracketVec n T).val j - (treeToBracketVec n S).val j)) = d →
      TamariLe S.val T.val := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro S T hle hd
    by_cases hEq : treeToBracketVec n S = treeToBracketVec n T
    · rw [(treeBracketEquiv n).injective hEq]
      exact Relation.ReflTransGen.refl
    · have hex : ∃ k, ∃ hk : k < n,
          (treeToBracketVec n S).val ⟨k, hk⟩ < (treeToBracketVec n T).val ⟨k, hk⟩ := by
        by_contra! hno
        exact hEq (Subtype.ext (funext fun j => le_antisymm (hle j) (hno j.val j.isLt)))
      let i : ℕ := Nat.find hex
      have hi_spec : ∃ hk : i < n,
          (treeToBracketVec n S).val ⟨i, hk⟩ < (treeToBracketVec n T).val ⟨i, hk⟩ :=
        Nat.find_spec hex
      obtain ⟨hi_lt, hi_strict⟩ := hi_spec
      have hi_min : ∀ q (hq : q < i),
          (treeToBracketVec n S).val ⟨q, lt_trans hq hi_lt⟩ =
            (treeToBracketVec n T).val ⟨q, lt_trans hq hi_lt⟩ := fun q hq => by
        have hnot := Nat.find_min hex hq
        push Not at hnot
        exact le_antisymm (hle ⟨q, lt_trans hq hi_lt⟩) (hnot (lt_trans hq hi_lt))
      have hvi_lt : toBV S.val i < (treeToBracketVec n T).val ⟨i, hi_lt⟩ := hi_strict
      have hip : toBV S.val i + 1 < S.val.numNodes := by
        have := ((treeToBracketVec n T).prop.1 ⟨i, hi_lt⟩).2
        have := S.prop
        omega
      have hminS : ∀ q < i, toBV S.val q ≠ toBV S.val i := fun q hq hEqBV => by
        have hq_lt : q < n := lt_trans hq hi_lt
        have hTq : (treeToBracketVec n T).val ⟨q, hq_lt⟩ = toBV S.val i :=
          (hi_min q hq).symm.trans hEqBV
        have hnest := (treeToBracketVec n T).prop.2 ⟨q, hq_lt⟩ ⟨i, hi_lt⟩ (le_of_lt hq)
          (hTq.symm ▸ (toBV_bounds S.val i (S.prop.symm ▸ hi_lt)).1)
        omega
      obtain ⟨S'val, hstep, hS'size, hS'bv⟩ :=
        exists_rotStep_at_eq S.val i (S.prop.symm ▸ hi_lt) hip hminS
      let S' : TamariTreeOfSize n := ⟨S'val, hS'size.trans S.prop⟩
      have hS'le : treeToBracketVec n S' ≤ treeToBracketVec n T := fun j => by
        dsimp only [treeToBracketVec, S']
        rw [hS'bv j.val (S.prop.symm ▸ j.isLt)]
        split_ifs with hj
        · rw [show j = ⟨i, hi_lt⟩ from Fin.ext hj]
          have hp_lt : toBV S.val i + 1 < n := by have := S.prop; omega
          have hbi := (toBV_bounds S.val i (S.prop.symm ▸ hi_lt)).1
          exact (hle ⟨toBV S.val i + 1, hp_lt⟩).trans
            ((treeToBracketVec n T).prop.2 ⟨i, hi_lt⟩ ⟨toBV S.val i + 1, hp_lt⟩
              (Fin.mk_le_mk.mpr (by omega)) (by dsimp only [Fin.val_mk]; omega))
        · exact hle j
      have hd_lt :
          (∑ j : Fin n, ((treeToBracketVec n T).val j - (treeToBracketVec n S').val j)) < d := by
        rw [← hd]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨i, hi_lt⟩, Finset.mem_univ _, ?_⟩
        · have hge := toBV_le_of_rotStep hstep j.val (S.prop.symm ▸ j.isLt)
          dsimp only [treeToBracketVec, S']
          omega
        · dsimp only [treeToBracketVec, S'] at hi_strict ⊢
          rw [hS'bv i (S.prop.symm ▸ hi_lt)]
          simp only [↓reduceIte]
          have := (toBV_bounds S.val (toBV S.val i + 1) hip).1
          omega
      exact Relation.ReflTransGen.head hstep (ih _ hd_lt S' T hS'le rfl)

private theorem tamariLe_iff_treeToBracketVec_le {n : ℕ} (S T : TamariTreeOfSize n) :
    TamariLe S.val T.val ↔ treeToBracketVec n S ≤ treeToBracketVec n T := by
  constructor
  · intro h i
    exact (toBV_le_of_tamariLe h).2 i.val (by rw [S.prop]; exact i.isLt)
  · intro h
    exact tamariLe_of_treeToBracketVec_le _ S T h rfl

private theorem leftCombTree_numNodes (n : ℕ) : (leftCombTree n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [leftCombTree, BinaryTree.numNodes, ih, add_zero]

private theorem rightCombTree_numNodes (n : ℕ) : (rightCombTree n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rightCombTree, BinaryTree.numNodes, ih, zero_add]

private theorem toBV_leftCombTree (n : ℕ) : ∀ k < n, toBV (leftCombTree n) k = k := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    unfold leftCombTree
    rcases lt_trichotomy k (leftCombTree m).numNodes with h1 | h2 | h3
    · rw [toBV_node_lt h1]
      rw [leftCombTree_numNodes] at h1
      exact ih k h1
    · rw [h2, toBV_node_eq, leftCombTree_numNodes]
      rfl
    · rw [leftCombTree_numNodes] at h3
      omega

private theorem toBV_rightCombTree (n : ℕ) : ∀ k < n, toBV (rightCombTree n) k = n - 1 := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    unfold rightCombTree
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h0 : (0 : ℕ) = (BinaryTree.nil : BinaryTree Unit).numNodes := rfl
      rw [h0, toBV_node_eq, rightCombTree_numNodes]
      simp only [BinaryTree.numNodes]
      omega
    · rw [toBV_node_gt hpos]
      have hsub : k - (BinaryTree.nil : BinaryTree Unit).numNodes - 1 = k - 1 := by
        simp only [BinaryTree.numNodes]; omega
      rw [hsub, ih (k - 1) (by omega)]
      simp only [BinaryTree.numNodes]
      omega

/-- D. Tamari's finite bounded lattice structure on `TamariTreeOfSize n` (1951/1962). -/
@[no_expose] instance instLatticeTamariTreeOfSize (n : ℕ) : Lattice (TamariTreeOfSize n) where
  le S T := TamariLe S.val T.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h1 h2 := Relation.ReflTransGen.trans h1 h2
  le_antisymm S T h1 h2 := (treeBracketEquiv n).injective
    (le_antisymm ((tamariLe_iff_treeToBracketVec_le S T).mp h1)
      ((tamariLe_iff_treeToBracketVec_le T S).mp h2))
  sup S T := bracketVecToTree n (treeToBracketVec n S ⊔ treeToBracketVec n T)
  le_sup_left S T := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact le_sup_left)
  le_sup_right S T := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact le_sup_right)
  sup_le S T U hSU hTU := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact sup_le ((tamariLe_iff_treeToBracketVec_le S U).mp hSU)
      ((tamariLe_iff_treeToBracketVec_le T U).mp hTU))
  inf S T := bracketVecToTree n (treeToBracketVec n S ⊓ treeToBracketVec n T)
  inf_le_left S T := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact inf_le_left)
  inf_le_right S T := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact inf_le_right)
  le_inf U S T hUS hUT := (tamariLe_iff_treeToBracketVec_le _ _).mpr (by
    rw [treeToBracketVec_bracketVecToTree]
    exact le_inf ((tamariLe_iff_treeToBracketVec_le U S).mp hUS)
      ((tamariLe_iff_treeToBracketVec_le U T).mp hUT))

/-- Bounded-order structure on `TamariTreeOfSize n` (`⊥ = leftCombTree n`,
`⊤ = rightCombTree n`). -/
@[no_expose] instance instBoundedOrderTamariTreeOfSize (n : ℕ) :
    BoundedOrder (TamariTreeOfSize n) where
  bot := ⟨leftCombTree n, leftCombTree_numNodes n⟩
  bot_le S := (tamariLe_iff_treeToBracketVec_le _ _).mpr fun i => by
    dsimp only [treeToBracketVec]
    rw [toBV_leftCombTree n i.val i.isLt]
    exact ((treeToBracketVec n S).prop.1 i).1
  top := ⟨rightCombTree n, rightCombTree_numNodes n⟩
  le_top S := (tamariLe_iff_treeToBracketVec_le _ _).mpr fun i => by
    dsimp only [treeToBracketVec]
    rw [toBV_rightCombTree n i.val i.isLt]
    exact Nat.le_sub_one_of_lt ((treeToBracketVec n S).prop.1 i).2

/-- S. Huang and D. Tamari's computable order isomorphism `TamariTreeOfSize n ≃o TamariBracketVec n`
(1972). -/
def huangTamariOrderIso (n : ℕ) : TamariTreeOfSize n ≃o TamariBracketVec n where
  toEquiv := treeBracketEquiv n
  map_rel_iff' {S T} := (tamariLe_iff_treeToBracketVec_le S T).symm

/-- Order characterization on `TamariTreeOfSize n`: `S ≤ T` iff `TamariLe S.val T.val`. -/
theorem tamariTreeOfSize_le_iff {n : ℕ} (S T : TamariTreeOfSize n) :
    S ≤ T ↔ TamariLe S.val T.val :=
  Iff.rfl

/-- Evaluation of `huangTamariOrderIso n` agrees with `treeToBracketVec n`. -/
theorem huangTamariOrderIso_apply {n : ℕ} (S : TamariTreeOfSize n) :
    huangTamariOrderIso n S = treeToBracketVec n S := by
  rfl

/-- Inverse evaluation of `(huangTamariOrderIso n).symm` agrees with `bracketVecToTree n`. -/
theorem huangTamariOrderIso_symm_apply {n : ℕ} (v : TamariBracketVec n) :
    (huangTamariOrderIso n).symm v = bracketVecToTree n v := by
  rfl

/-- Meet in the Tamari lattice corresponds to coordinatewise `min` on bracket vectors. -/
theorem treeToBracketVec_inf {n : ℕ} (S T : TamariTreeOfSize n) (i : Fin n) :
    (treeToBracketVec n (S ⊓ T)).val i =
      min ((treeToBracketVec n S).val i) ((treeToBracketVec n T).val i) := by
  rw [show S ⊓ T = bracketVecToTree n (treeToBracketVec n S ⊓ treeToBracketVec n T) from rfl,
    treeToBracketVec_bracketVecToTree]
  rfl

/-- The bottom element of `TamariTreeOfSize n` is the left comb tree `leftCombTree n`. -/
theorem bot_tamariTreeOfSize_val (n : ℕ) : (⊥ : TamariTreeOfSize n).val = leftCombTree n := by
  rfl

/-- The top element of `TamariTreeOfSize n` is the right comb tree `rightCombTree n`. -/
theorem top_tamariTreeOfSize_val (n : ℕ) : (⊤ : TamariTreeOfSize n).val = rightCombTree n := by
  rfl

/-! #### Mirror duality -/

private theorem tamariRotStep_mirror {S T : BinaryTree Unit} (h : TamariRotStep S T) :
    TamariRotStep (tamariMirror T) (tamariMirror S) := by
  induction h with
  | rotRoot A B C =>
    simp only [tamariMirror]
    exact TamariRotStep.rotRoot (tamariMirror C) (tamariMirror B) (tamariMirror A)
  | rotLeft R _ ih =>
    simp only [tamariMirror]
    exact TamariRotStep.rotRight (tamariMirror R) ih
  | rotRight L _ ih =>
    simp only [tamariMirror]
    exact TamariRotStep.rotLeft (tamariMirror L) ih

private theorem tamariLe_mirror_imp {S T : BinaryTree Unit} (h : TamariLe S T) :
    TamariLe (tamariMirror T) (tamariMirror S) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail B C _ hstep ih =>
    exact Relation.ReflTransGen.head (tamariRotStep_mirror hstep) ih

/-- Mirror reflection reverses Tamari's right-rotation order on `BinaryTree Unit`. -/
theorem tamariLe_mirror_iff (S T : BinaryTree Unit) :
    TamariLe S T ↔ TamariLe (tamariMirror T) (tamariMirror S) := by
  refine ⟨tamariLe_mirror_imp, fun h => ?_⟩
  have h2 := tamariLe_mirror_imp h
  rw [tamariMirror_involutive S, tamariMirror_involutive T] at h2
  exact h2

/-- Mirror reflection order anti-automorphism `TamariTreeOfSize n ≃o (TamariTreeOfSize n)ᵒᵈ`. -/
def tamariMirrorOrderIso (n : ℕ) : TamariTreeOfSize n ≃o (TamariTreeOfSize n)ᵒᵈ where
  toFun X := OrderDual.toDual ⟨tamariMirror X.val, (tamariMirror_numNodes X.val).trans X.prop⟩
  invFun Y := ⟨tamariMirror (OrderDual.ofDual Y).val,
    (tamariMirror_numNodes (OrderDual.ofDual Y).val).trans (OrderDual.ofDual Y).prop⟩
  left_inv X := Subtype.ext (tamariMirror_involutive X.val)
  right_inv Y := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (tamariMirror_involutive (OrderDual.ofDual Y).val)
  map_rel_iff' {S T} := (tamariLe_mirror_iff S.val T.val).symm

/-- Underlying tree of `tamariMirrorOrderIso n X` is `tamariMirror X.val`. -/
theorem tamariMirrorOrderIso_apply {n : ℕ} (X : TamariTreeOfSize n) :
    (OrderDual.ofDual (tamariMirrorOrderIso n X)).val = tamariMirror X.val := by
  rfl

/-! #### Hasse cover edges (`CovBy`) and Stasheff's `(n - 1)`-regularity -/

private theorem tamariRotStep_ne {S T : BinaryTree Unit} (h : TamariRotStep S T) : S ≠ T := by
  intro hEq
  subst hEq
  obtain ⟨i, hi, hip, hspec⟩ := toBV_rotStep_spec h
  have h1 := hspec i hi
  simp only [↓reduceIte] at h1
  have hb := (toBV_bounds S (toBV S i + 1) hip).1
  omega

private def rotOutList : BinaryTree Unit → List (BinaryTree Unit)
  | .nil => []
  | .node () L R =>
    (match L with
      | .nil => []
      | .node () A B => [.node () A (.node () B R)]) ++
    (rotOutList L).map (fun L' => .node () L' R) ++
    (rotOutList R).map (fun R' => .node () L R')

private theorem mem_rotOutList_iff (S T : BinaryTree Unit) :
    T ∈ rotOutList S ↔ TamariRotStep S T := by
  induction S generalizing T with
  | nil =>
    simp only [rotOutList, List.not_mem_nil, false_iff]
    intro h
    cases h
  | node u L R ihL ihR =>
    cases u
    simp only [rotOutList, List.mem_append, List.mem_map]
    constructor
    · rintro ((hroot | ⟨L', hL', rfl⟩) | ⟨R', hR', rfl⟩)
      · cases L with
        | nil => simp only [List.not_mem_nil] at hroot
        | node v A B =>
          cases v
          simp only [List.mem_singleton] at hroot
          rw [hroot]
          exact TamariRotStep.rotRoot A B R
      · exact TamariRotStep.rotLeft R ((ihL L').mp hL')
      · exact TamariRotStep.rotRight L ((ihR R').mp hR')
    · intro h
      cases h with
      | rotRoot A B C =>
        left; left
        exact List.mem_singleton_self _
      | rotLeft _ hL =>
        left; right
        exact ⟨_, (ihL _).mpr hL, rfl⟩
      | rotRight _ hR =>
        right
        exact ⟨_, (ihR _).mpr hR, rfl⟩

private theorem rotOutList_nodup (S : BinaryTree Unit) : (rotOutList S).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | node u L R ihL ihR =>
    cases u
    unfold rotOutList
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ihL.map fun _ _ h => by injection h, ?_⟩,
      ihR.map fun _ _ h => by injection h, ?_⟩
    · cases L with
      | nil => exact List.nodup_nil
      | node v A B => cases v; exact List.nodup_singleton _
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hy
      obtain ⟨L', hL', hEq⟩ := hy
      cases L with
      | nil => simp only [List.not_mem_nil] at hx
      | node v A B =>
        cases v
        simp only [List.mem_singleton] at hx
        rw [hx] at hEq
        have hAL' : A = L' := (BinaryTree.node.inj hEq).2.1.symm
        have hsz := tamariRotStep_size ((mem_rotOutList_iff _ _).mp hL')
        rw [← hAL'] at hsz
        simp only [BinaryTree.numNodes] at hsz
        omega
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hy
      obtain ⟨R', hR', hEq⟩ := hy
      rw [List.mem_append] at hx
      rcases hx with hroot | hleft
      · cases L with
        | nil => simp only [List.not_mem_nil] at hroot
        | node v A B =>
          cases v
          simp only [List.mem_singleton] at hroot
          rw [hroot] at hEq
          have hL : BinaryTree.node () A B = A := (BinaryTree.node.inj hEq).2.1
          have hsz := congrArg BinaryTree.numNodes hL
          simp only [BinaryTree.numNodes] at hsz
          omega
      · rw [List.mem_map] at hleft
        obtain ⟨L', hL', hEq2⟩ := hleft
        rw [← hEq2] at hEq
        have hR : R' = R := (BinaryTree.node.inj hEq).2.2
        exact tamariRotStep_ne ((mem_rotOutList_iff _ _).mp hR') hR.symm

private theorem rotOutList_length_add_mirror (T : BinaryTree Unit) :
    (rotOutList T).length + (rotOutList (tamariMirror T)).length = T.numNodes - 1 := by
  induction T with
  | nil => rfl
  | node u L R ihL ihR =>
    cases u
    simp only [tamariMirror, rotOutList, List.length_append, List.length_map, BinaryTree.numNodes]
    cases L with
    | nil =>
      cases R with
      | nil =>
        simp only [tamariMirror, rotOutList, List.length_nil, BinaryTree.numNodes]
      | node v R1 R2 =>
        cases v
        simp only [tamariMirror, rotOutList, List.length_nil, List.length_singleton,
          BinaryTree.numNodes] at ihR ⊢
        omega
    | node v L1 L2 =>
      cases v
      cases R with
      | nil =>
        simp only [tamariMirror, rotOutList, List.length_nil, List.length_singleton,
          BinaryTree.numNodes] at ihL ⊢
        omega
      | node w R1 R2 =>
        cases w
        simp only [tamariMirror, rotOutList, List.length_singleton, BinaryTree.numNodes]
          at ihL ihR ⊢
        omega

/-- Computable outgoing single-right-rotation neighbors of `T` in `TamariTreeOfSize n`. -/
def tamariOutNeighbors {n : ℕ} (T : TamariTreeOfSize n) : Finset (TamariTreeOfSize n) :=
  ⟨Multiset.ofList ((rotOutList T.val).attach.map fun x =>
    (⟨x.val, (tamariRotStep_size ((mem_rotOutList_iff T.val x.val).mp x.prop)).symm.trans T.prop⟩ :
      TamariTreeOfSize n)),
    by
      rw [Multiset.coe_nodup]
      refine (List.nodup_attach.mpr (rotOutList_nodup T.val)).map ?_
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : TamariTreeOfSize n => z.val) hxy)⟩

/-- Membership in `tamariOutNeighbors S` characterizes single right rotations from `S`. -/
theorem mem_tamariOutNeighbors_iff {n : ℕ} (S T : TamariTreeOfSize n) :
    T ∈ tamariOutNeighbors S ↔ TamariRotStep S.val T.val := by
  refine (List.mem_map (b := T)).trans ⟨?_, ?_⟩
  · rintro ⟨x, _, hEq⟩
    have hval : x.val = T.val := congrArg (fun z : TamariTreeOfSize n => z.val) hEq
    rw [← hval]
    exact (mem_rotOutList_iff S.val x.val).mp x.prop
  · intro h
    refine ⟨⟨T.val, (mem_rotOutList_iff S.val T.val).mpr h⟩, List.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

private theorem card_tamariOutNeighbors {n : ℕ} (T : TamariTreeOfSize n) :
    (tamariOutNeighbors T).card = (rotOutList T.val).length :=
  (List.length_map _).trans List.length_attach

/-- Computable incoming single-right-rotation neighbors of `T` in `TamariTreeOfSize n`. -/
def tamariInNeighbors {n : ℕ} (T : TamariTreeOfSize n) : Finset (TamariTreeOfSize n) :=
  (tamariOutNeighbors (OrderDual.ofDual (tamariMirrorOrderIso n T))).map
    ⟨fun X => OrderDual.ofDual (tamariMirrorOrderIso n X), fun X Y h => by
      have h1 := congrArg (fun Z : TamariTreeOfSize n =>
        OrderDual.ofDual (tamariMirrorOrderIso n Z)) h
      have hX : OrderDual.ofDual (tamariMirrorOrderIso n
          (OrderDual.ofDual (tamariMirrorOrderIso n X))) = X :=
        Subtype.ext (tamariMirror_involutive X.val)
      have hY : OrderDual.ofDual (tamariMirrorOrderIso n
          (OrderDual.ofDual (tamariMirrorOrderIso n Y))) = Y :=
        Subtype.ext (tamariMirror_involutive Y.val)
      rw [hX, hY] at h1
      exact h1⟩

/-- Membership in `tamariInNeighbors T` characterizes single right rotations into `T`. -/
theorem mem_tamariInNeighbors_iff {n : ℕ} (S T : TamariTreeOfSize n) :
    S ∈ tamariInNeighbors T ↔ TamariRotStep S.val T.val := by
  unfold tamariInNeighbors
  rw [Finset.mem_map]
  constructor
  · rintro ⟨X, hX, hEq⟩
    rw [mem_tamariOutNeighbors_iff] at hX
    have hmir := tamariRotStep_mirror hX
    have hT : tamariMirror (OrderDual.ofDual (tamariMirrorOrderIso n T)).val = T.val :=
      tamariMirror_involutive T.val
    have hS : tamariMirror X.val = S.val := congrArg Subtype.val hEq
    rw [hS, hT] at hmir
    exact hmir
  · intro h
    refine ⟨OrderDual.ofDual (tamariMirrorOrderIso n S), ?_, ?_⟩
    · rw [mem_tamariOutNeighbors_iff]
      exact tamariRotStep_mirror h
    · exact Subtype.ext (tamariMirror_involutive S.val)

private theorem card_tamariInNeighbors {n : ℕ} (T : TamariTreeOfSize n) :
    (tamariInNeighbors T).card = (rotOutList (tamariMirror T.val)).length := by
  unfold tamariInNeighbors
  rw [Finset.card_map, card_tamariOutNeighbors]
  rfl

/-- Computable set of directed Hasse cover edges in `TamariTreeOfSize n`. -/
def tamariCoverEdges (n : ℕ) : Finset (TamariTreeOfSize n × TamariTreeOfSize n) :=
  Finset.univ.biUnion fun S =>
    (tamariOutNeighbors S).map ⟨fun T => (S, T), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Membership in `tamariCoverEdges n` characterizes single right-rotation edges. -/
theorem mem_tamariCoverEdges_iff {n : ℕ} (S T : TamariTreeOfSize n) :
    (S, T) ∈ tamariCoverEdges n ↔ TamariRotStep S.val T.val := by
  unfold tamariCoverEdges
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨S', T', hT', hEq⟩
    have hS : S' = S := (Prod.mk.inj hEq).1
    have hT : T' = T := (Prod.mk.inj hEq).2
    rw [← hS, ← hT]
    exact (mem_tamariOutNeighbors_iff S' T').mp hT'
  · intro h
    exact ⟨S, T, (mem_tamariOutNeighbors_iff S T).mpr h, rfl⟩

/-- Exact Hasse cover characterization: single right rotations coincide with Mathlib's covering
relation `S ⋖ T` (`CovBy`) in `TamariTreeOfSize n`. -/
theorem tamariRotStep_iff_covBy {n : ℕ} (S T : TamariTreeOfSize n) :
    TamariRotStep S.val T.val ↔ S ⋖ T := by
  constructor
  · intro hstep
    refine ⟨lt_of_le_of_ne (Relation.ReflTransGen.single hstep)
      fun h => tamariRotStep_ne hstep (congrArg Subtype.val h), fun U hSU hUT => ?_⟩
    obtain ⟨i, hi, hip, hspec⟩ := toBV_rotStep_spec hstep
    have hi_lt : i < n := S.prop ▸ hi
    have hS_le_U := (tamariLe_iff_treeToBracketVec_le S U).mp hSU.le
    have hU_le_T := (tamariLe_iff_treeToBracketVec_le U T).mp hUT.le
    have hT_off : ∀ j : Fin n, j.val ≠ i →
        (treeToBracketVec n T).val j = (treeToBracketVec n S).val j := fun j hj => by
      dsimp only [treeToBracketVec]
      rw [hspec j.val (S.prop.symm ▸ j.isLt)]
      simp only [hj, ↓reduceIte]
    have hU_eq_off : ∀ j : Fin n, j.val ≠ i →
        (treeToBracketVec n U).val j = (treeToBracketVec n S).val j :=
      fun j hj => le_antisymm (hT_off j hj ▸ hU_le_T j) (hS_le_U j)
    have hU_strict :
        (treeToBracketVec n S).val ⟨i, hi_lt⟩ < (treeToBracketVec n U).val ⟨i, hi_lt⟩ := by
      by_contra! hnot
      have hUi_eq := le_antisymm hnot (hS_le_U ⟨i, hi_lt⟩)
      exact hSU.ne' <| (treeBracketEquiv n).injective <| Subtype.ext <| funext fun j =>
        if hj : j.val = i then (Fin.ext hj : j = ⟨i, hi_lt⟩) ▸ hUi_eq else hU_eq_off j hj
    have hp_lt : toBV S.val i + 1 < n := by have := S.prop; omega
    have hbi := (toBV_bounds S.val i hi).1
    have hUp := hU_eq_off ⟨toBV S.val i + 1, hp_lt⟩ (by dsimp only; omega)
    have hnest := (treeToBracketVec n U).prop.2 ⟨i, hi_lt⟩ ⟨toBV S.val i + 1, hp_lt⟩
      (Fin.mk_le_mk.mpr (by omega)) hU_strict
    rw [hUp] at hnest
    have hTi : (treeToBracketVec n T).val ⟨i, hi_lt⟩ = toBV S.val (toBV S.val i + 1) := by
      dsimp only [treeToBracketVec]
      rw [hspec i hi]
      simp only [↓reduceIte]
    exact hUT.ne <| (treeBracketEquiv n).injective <| Subtype.ext <| funext fun j =>
      if hj : j.val = i then
        (Fin.ext hj : j = ⟨i, hi_lt⟩) ▸ hTi.symm ▸ le_antisymm (hTi ▸ hU_le_T ⟨i, hi_lt⟩) hnest
      else (hU_eq_off j hj).trans (hT_off j hj).symm
  · rintro ⟨hST, hcov⟩
    rcases Relation.ReflTransGen.cases_tail hST.le with hEq | ⟨U, hSU, hUT_step⟩
    · exact absurd (Subtype.ext hEq.symm) hST.ne
    · let U' : TamariTreeOfSize n := ⟨U, (tamariRotStep_size hUT_step).trans T.prop⟩
      by_cases hEq : S = U'
      · exact hEq ▸ hUT_step
      · exact (hcov (lt_of_le_of_ne hSU hEq) (lt_of_le_of_ne (Relation.ReflTransGen.single hUT_step)
          fun h => tamariRotStep_ne hUT_step (congrArg Subtype.val h))).elim

/-- J. D. Stasheff's (1963) `(n - 1)`-regularity of the
associahedron 1-skeleton: every `n`-node tree has `outDeg + inDeg = n - 1` (including `n = 0`,
where `0 + 0 = 0`). -/
theorem card_tamariOutNeighbors_add_inNeighbors {n : ℕ} (T : TamariTreeOfSize n) :
    (tamariOutNeighbors T).card + (tamariInNeighbors T).card = n - 1 := by
  rw [card_tamariOutNeighbors, card_tamariInNeighbors, rotOutList_length_add_mirror, T.prop]

/-- Handshaking edge count of Stasheff's associahedron 1-skeleton:
`2 * (tamariCoverEdges n).card = (n - 1) * catalan n`. -/
theorem two_mul_card_tamariCoverEdges (n : ℕ) :
    2 * (tamariCoverEdges n).card = (n - 1) * catalan n := by
  have hcard_out :
      (tamariCoverEdges n).card = ∑ S : TamariTreeOfSize n, (tamariOutNeighbors S).card := by
    rw [tamariCoverEdges, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun S _ => Finset.card_map _
    · refine fun S₁ _ S₂ _ hne => Finset.disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he1
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp he2
      exact hne (Prod.mk.inj hEq).1.symm
  have hcover_eq_in : tamariCoverEdges n =
      Finset.univ.biUnion fun T : TamariTreeOfSize n =>
        (tamariInNeighbors T).map ⟨fun S => (S, T), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨S, T⟩
    simp only [mem_tamariCoverEdges_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map]
    refine ⟨fun h => ⟨T, S, (mem_tamariInNeighbors_iff S T).mpr h, rfl⟩, ?_⟩
    rintro ⟨T', S', hS', hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact (mem_tamariInNeighbors_iff S' T').mp hS'
  have hcard_in :
      (tamariCoverEdges n).card = ∑ T : TamariTreeOfSize n, (tamariInNeighbors T).card := by
    rw [hcover_eq_in, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun T _ => Finset.card_map _
    · refine fun T₁ _ T₂ _ hne => Finset.disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he1
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp he2
      exact hne (Prod.mk.inj hEq).2.symm
  calc 2 * (tamariCoverEdges n).card
      = (tamariCoverEdges n).card + (tamariCoverEdges n).card := Nat.two_mul _
    _ = ∑ T : TamariTreeOfSize n, ((tamariOutNeighbors T).card + (tamariInNeighbors T).card) := by
        rw [Finset.sum_add_distrib, ← hcard_out, ← hcard_in]
    _ = ∑ _T : TamariTreeOfSize n, (n - 1) :=
        Finset.sum_congr rfl fun T _ => card_tamariOutNeighbors_add_inNeighbors T
    _ = (n - 1) * Fintype.card (TamariTreeOfSize n) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, mul_comm]
    _ = (n - 1) * catalan n := by rw [card_tamariTreeOfSize]

/-! #### Sharp pentagon `N_5` dichotomy (`IsModularLattice` and distributivity) -/

private theorem tamariBracketVec_linear_of_le_two {n : ℕ} (hn : n ≤ 2)
    (u v : TamariBracketVec n) : u ≤ v ∨ v ≤ u := by
  by_cases h0 : 0 < n
  · have hcoord : ∀ a b : TamariBracketVec n, a.val ⟨0, h0⟩ ≤ b.val ⟨0, h0⟩ → a ≤ b :=
      fun a b hab i => by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · exact (Fin.ext hi0 : i = ⟨0, h0⟩) ▸ hab
        · have := a.prop.1 i; have := b.prop.1 i; have := i.isLt; omega
    exact (le_total (u.val ⟨0, h0⟩) (v.val ⟨0, h0⟩)).imp (hcoord u v) (hcoord v u)
  · exact Or.inl fun i => by have := i.isLt; omega

private theorem tamari_distributive_of_le_two {n : ℕ} (hn : n ≤ 2)
    (x y z : TamariTreeOfSize n) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rcases (tamariBracketVec_linear_of_le_two hn (treeToBracketVec n y) (treeToBracketVec n z)).imp
      (tamariLe_iff_treeToBracketVec_le y z).mpr (tamariLe_iff_treeToBracketVec_le z y).mpr with
    hyz | hzy
  · rw [sup_eq_right.mpr hyz, sup_eq_right.mpr (inf_le_inf_left x hyz)]
  · rw [sup_eq_left.mpr hzy, sup_eq_left.mpr (inf_le_inf_left x hzy)]

private theorem tamari_not_modular_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsModularLattice (TamariTreeOfSize n) := by
  intro hmod
  let mkBV (a b c : ℕ) (hvalid : IsTamariBracketVec n
      (fun i : Fin n => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
        else i.val)) : TamariBracketVec n := ⟨_, hvalid⟩
  let bx : TamariBracketVec n := mkBV 1 1 2
    ⟨fun i => by dsimp only; have := i.isLt; split_ifs <;> omega,
      fun i j hij hji => by
        dsimp only at hji ⊢; have := i.isLt; have := j.isLt; split_ifs at hji ⊢ <;> omega⟩
  let by_ : TamariBracketVec n := mkBV 2 1 2
    ⟨fun i => by dsimp only; have := i.isLt; split_ifs <;> omega,
      fun i j hij hji => by
        dsimp only at hji ⊢; have := i.isLt; have := j.isLt; split_ifs at hji ⊢ <;> omega⟩
  let bz : TamariBracketVec n := mkBV 0 2 2
    ⟨fun i => by dsimp only; have := i.isLt; split_ifs <;> omega,
      fun i j hij hji => by
        dsimp only at hji ⊢; have := i.isLt; have := j.isLt; split_ifs at hji ⊢ <;> omega⟩
  have hxy : bx ≤ by_ := fun i => by dsimp only [bx, by_, mkBV]; split_ifs <;> omega
  have hzy_le_x : by_ ⊓ bz ≤ bx := fun i => by
    have hmin : (by_ ⊓ bz).val i = min (by_.val i) (bz.val i) := rfl
    rw [hmin]
    dsimp only [bx, by_, bz, mkBV]
    split_ifs <;> omega
  have hy_le_xz : by_ ≤ bx ⊔ bz := by
    have hx0 : 1 ≤ (bx ⊔ bz).val ⟨0, by omega⟩ := le_sup_left (a := bx) (b := bz) ⟨0, by omega⟩
    have hz1 : 2 ≤ (bx ⊔ bz).val ⟨1, by omega⟩ := le_sup_right (a := bx) (b := bz) ⟨1, by omega⟩
    have h0_ge2 : 2 ≤ (bx ⊔ bz).val ⟨0, by omega⟩ :=
      hz1.trans ((bx ⊔ bz).prop.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)) hx0)
    intro i
    by_cases hi0 : i.val = 0
    · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ h0_ge2
    · exact (show by_.val i ≤ bx.val i by dsimp only [bx, by_, mkBV]; split_ifs <;> omega).trans
        (le_sup_left (a := bx) (b := bz) i)
  let e := (huangTamariOrderIso n).symm
  have hEq_t : e bx = e by_ := eq_of_le_of_inf_le_of_le_sup (e.monotone hxy)
    (by rw [← map_inf]; exact e.monotone hzy_le_x) (by rw [← map_sup]; exact e.monotone hy_le_xz)
  have h0 := congrArg (fun v : TamariBracketVec n => v.val ⟨0, by omega⟩) (e.injective hEq_t)
  dsimp only [bx, by_, mkBV] at h0
  simp only [↓reduceIte] at h0
  omega

/-- Sharp pentagon `N_5` dichotomy: `TamariTreeOfSize n` is modular (`IsModularLattice`) iff
distributive iff `n ≤ 2`. -/
theorem tamari_modular_and_distributive_iff (n : ℕ) :
    (IsModularLattice (TamariTreeOfSize n) ↔ n ≤ 2) ∧
      ((∀ x y z : TamariTreeOfSize n, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔ n ≤ 2) := by
  have hdist_imp_mod :
      (∀ x y z : TamariTreeOfSize n, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) →
      IsModularLattice (TamariTreeOfSize n) := fun hdist =>
    ⟨fun y z hxz => le_of_eq <| by
      rw [inf_comm ( _ ⊔ y) z, hdist z _ y, inf_comm z _, inf_comm z y, inf_eq_left.mpr hxz]⟩
  refine ⟨⟨fun hmod => ?_, fun hn => hdist_imp_mod (tamari_distributive_of_le_two hn)⟩,
    ⟨fun hdist => ?_, tamari_distributive_of_le_two⟩⟩
  · by_contra hgt
    exact tamari_not_modular_of_three_le (by omega) hmod
  · by_contra hgt
    exact tamari_not_modular_of_three_le (by omega) (hdist_imp_mod hdist)

/-! ### 2. Teo–Sethuraman (1998) quantile/median stable matchings & Gale–Shapley roommates -/

private theorem powersetCard_univ_nonempty (k : ℕ) (j : Fin (k + 1)) :
    (Finset.powersetCard (k + 1 - j.val) (Finset.univ : Finset (Fin (k + 1)))).Nonempty := by
  have hle : k + 1 - j.val ≤ (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩

private theorem mem_powersetCard_nonempty {k : ℕ} {j : Fin (k + 1)} {S : Finset (Fin (k + 1))}
    (hS : S ∈ Finset.powersetCard (k + 1 - j.val) (Finset.univ : Finset (Fin (k + 1)))) :
    S.Nonempty := by
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hj := j.isLt
  exact Finset.card_pos.mp (by omega)

/-- C.-P. Teo and J. Sethuraman's computable `j`-th quantile / median stable matching (1998)
on this repository's canonical incomplete-list stable-matching
lattice `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.Stable I`. -/
def stableQuantile {m n k : ℕ} (I : IncompleteInstance m n)
    (M : Fin (k + 1) → I.Stable) (j : Fin (k + 1)) : I.Stable :=
  let F := Finset.powersetCard (k + 1 - j.val) (Finset.univ : Finset (Fin (k + 1)))
  F.attach.inf' (Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty k j))
    fun S => S.val.sup' (mem_powersetCard_nonempty S.prop) M

private theorem eq_apply_tuple_sort_of_card_bounds {k : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin (k + 1) → α) (j : Fin (k + 1)) (x : α)
    (hle : j.val + 1 ≤ (Finset.univ.filter fun i : Fin (k + 1) => f i ≤ x).card)
    (hge : k + 1 - j.val ≤ (Finset.univ.filter fun i : Fin (k + 1) => x ≤ f i).card) :
    x = f (Tuple.sort f j) := by
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hcard_perm : ∀ (P : α → Prop) [DecidablePred P],
      (Finset.univ.filter fun i : Fin (k + 1) => P (f i)).card =
        (Finset.univ.filter fun t : Fin (k + 1) => P ((f ∘ σ) t)).card := by
    intro P _
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] at hi ⊢
      exact hi
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht
      exact ⟨σ t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht,
        σ.symm_apply_apply t⟩
  have h1 : f (σ j) ≤ x := by
    rw [hcard_perm (· ≤ x)] at hle
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone hmono).mp (by omega)
  have h2 : x ≤ f (σ j) := by
    by_contra hlt
    push Not at hlt
    have hlt_card : j.val < (Finset.univ.filter fun t : Fin (k + 1) => (f ∘ σ) t < x).card :=
      (Tuple.lt_card_lt_iff_apply_lt_of_monotone hmono).mpr hlt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun t => (f ∘ σ) t < x)
    have hnot : (Finset.univ.filter fun t : Fin (k + 1) => ¬ (f ∘ σ) t < x) =
        Finset.univ.filter fun t : Fin (k + 1) => x ≤ (f ∘ σ) t := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
    rw [hcard_perm (x ≤ ·)] at hge
    have hj := j.isLt
    omega
  exact le_antisymm h2 h1

private theorem max_min_powersetCard_bounds {k : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin (k + 1) → α) (j : Fin (k + 1)) :
    let F := Finset.powersetCard (k + 1 - j.val) (Finset.univ : Finset (Fin (k + 1)))
    let x := F.attach.sup' (Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty k j))
      fun S => S.val.inf' (mem_powersetCard_nonempty S.prop) f
    j.val + 1 ≤ (Finset.univ.filter fun i : Fin (k + 1) => f i ≤ x).card ∧
      k + 1 - j.val ≤ (Finset.univ.filter fun i : Fin (k + 1) => x ≤ f i).card := by
  intro F x
  have hFne : F.attach.Nonempty := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty k j)
  constructor
  · have hlt_card : (Finset.univ.filter fun i : Fin (k + 1) => x < f i).card < k + 1 - j.val := by
      by_contra hge
      push Not at hge
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
      have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hle_x : S.inf' (mem_powersetCard_nonempty hSF) f ≤ x :=
        Finset.le_sup' (fun T : {U // U ∈ F} => T.val.inf' (mem_powersetCard_nonempty T.prop) f)
          (Finset.mem_attach F ⟨S, hSF⟩)
      obtain ⟨i₀, hi₀S, hi₀eq⟩ :=
        Finset.exists_mem_eq_inf' (mem_powersetCard_nonempty hSF) f
      have hi₀_gt : x < f i₀ := by
        have hm := hSsub hi₀S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      rw [← hi₀eq] at hi₀_gt
      exact not_lt_of_ge hle_x hi₀_gt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun i => f i ≤ x)
    have hnot : (Finset.univ.filter fun i : Fin (k + 1) => ¬ f i ≤ x) =
        Finset.univ.filter fun i : Fin (k + 1) => x < f i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
    have hj := j.isLt
    omega
  · obtain ⟨S₀, _, hS₀eq⟩ := Finset.exists_mem_eq_sup' hFne
      (fun T : {U // U ∈ F} => T.val.inf' (mem_powersetCard_nonempty T.prop) f)
    have hsub : S₀.val ⊆ Finset.univ.filter fun i : Fin (k + 1) => x ≤ f i := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
      exact hS₀eq ▸ Finset.inf'_le f hi
    exact (Finset.mem_powersetCard.mp S₀.prop).2 ▸ Finset.card_le_card hsub

/-- Teo–Sethuraman generalized median stable matching theorem (1998; exact locator not verified
offline) on arbitrary unequal-size incomplete markets `IncompleteInstance m n`: every proposer gets
its exact `j`-th best partner and every receiver gets its exact `(k - j)`-th best partner among
`M 0, …, M k`. -/
theorem stableQuantile_rank_spec {m n k : ℕ} (I : IncompleteInstance m n)
    (M : Fin (k + 1) → I.Stable) (j : Fin (k + 1)) :
    (∀ p : Fin m,
      let f : Fin (k + 1) → ℕ := fun i => I.propRank p ((M i).val p)
      I.propRank p ((stableQuantile I M j).val p) = f (Tuple.sort f j)) ∧
    (∀ r : Fin n,
      let g : Fin (k + 1) → ℕ := fun i => I.recvRank r ((M i).val.symm r)
      I.recvRank r ((stableQuantile I M j).val.symm r) =
        g (Tuple.sort g ⟨k - j.val, Nat.lt_succ_of_le (Nat.sub_le k j.val)⟩)) := by
  let F := Finset.powersetCard (k + 1 - j.val) (Finset.univ : Finset (Fin (k + 1)))
  have hFne : F.attach.Nonempty := Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty k j)
  have hmap : ∀ {L : Type} [Lattice L] (h : I.Stable → L),
      (∀ a b, h (a ⊓ b) = h a ⊓ h b) → (∀ a b, h (a ⊔ b) = h a ⊔ h b) →
      h (stableQuantile I M j) =
        F.attach.inf' hFne fun S => S.val.sup' (mem_powersetCard_nonempty S.prop) (h ∘ M) := by
    intro L _ h hinf hsup
    unfold stableQuantile
    rw [Finset.apply_inf'_eq_inf'_comp hFne h hinf]
    exact Finset.inf'_congr hFne rfl fun S _ =>
      Finset.apply_sup'_eq_sup'_comp (mem_powersetCard_nonempty S.prop) h hsup
  constructor
  · intro p
    dsimp only
    let f : Fin (k + 1) → ℕ := fun i => I.propRank p ((M i).val p)
    let φ : I.Stable → ℕᵒᵈ := fun μ => OrderDual.toDual (I.propRank p (μ.val p))
    have hval_dual := hmap φ
      (fun a b => by
        have h : φ a ⊓ φ b =
            OrderDual.toDual (max (I.propRank p (a.val p)) (I.propRank p (b.val p))) := rfl
        rw [h]
        dsimp only [φ]
        rw [IncompleteInstance.Stable.coe_inf, IncompleteInstance.propRank_propMeet])
      (fun a b => by
        have h : φ a ⊔ φ b =
            OrderDual.toDual (min (I.propRank p (a.val p)) (I.propRank p (b.val p))) := rfl
        rw [h]
        dsimp only [φ]
        rw [IncompleteInstance.Stable.coe_sup, IncompleteInstance.propRank_propJoin])
    have hval : I.propRank p ((stableQuantile I M j).val p) =
        F.attach.sup' hFne fun S => S.val.inf' (mem_powersetCard_nonempty S.prop) f := by
      have hof : I.propRank p ((stableQuantile I M j).val p) =
          OrderDual.ofDual (F.attach.inf' hFne fun S =>
            S.val.sup' (mem_powersetCard_nonempty S.prop) (φ ∘ M)) :=
        congrArg OrderDual.ofDual hval_dual
      rw [hof, Finset.ofDual_inf']
      exact Finset.sup'_congr hFne rfl fun S _ =>
        Finset.ofDual_sup' (mem_powersetCard_nonempty S.prop) (φ ∘ M)
    rw [hval]
    obtain ⟨hb1, hb2⟩ := max_min_powersetCard_bounds f j
    exact eq_apply_tuple_sort_of_card_bounds f j _ hb1 hb2
  · intro r
    dsimp only
    let g : Fin (k + 1) → ℕ := fun i => I.recvRank r ((M i).val.symm r)
    let ψ : I.Stable → ℕ := fun μ => I.recvRank r (μ.val.symm r)
    have hval : I.recvRank r ((stableQuantile I M j).val.symm r) =
        F.attach.inf' hFne fun S => S.val.sup' (mem_powersetCard_nonempty S.prop) g :=
      hmap ψ
        (fun a b => by
          dsimp only [ψ]
          rw [IncompleteInstance.Stable.coe_inf, IncompleteInstance.recvRank_propMeet])
        (fun a b => by
          dsimp only [ψ]
          rw [IncompleteInstance.Stable.coe_sup, IncompleteInstance.recvRank_propJoin])
    rw [hval]
    let gDual : Fin (k + 1) → ℕᵒᵈ := fun i => OrderDual.toDual (g i)
    obtain ⟨hb1, hb2⟩ := max_min_powersetCard_bounds gDual j
    have hdual_eq : OrderDual.ofDual
        (F.attach.sup' hFne fun S => S.val.inf' (mem_powersetCard_nonempty S.prop) gDual) =
        F.attach.inf' hFne fun S => S.val.sup' (mem_powersetCard_nonempty S.prop) g := by
      rw [Finset.ofDual_sup']
      exact Finset.inf'_congr hFne rfl fun S _ =>
        Finset.ofDual_inf' (mem_powersetCard_nonempty S.prop) gDual
    let j' : Fin (k + 1) := ⟨k - j.val, Nat.lt_succ_of_le (Nat.sub_le k j.val)⟩
    have hj := j.isLt
    have hj1 : j'.val + 1 = k + 1 - j.val := by dsimp only [j']; omega
    have hj2 : k + 1 - j'.val = j.val + 1 := by dsimp only [j']; omega
    refine eq_apply_tuple_sort_of_card_bounds g j' _
      (hj1.symm ▸ hdual_eq ▸ hb2) (hj2.symm ▸ hdual_eq ▸ hb1)

/-! #### Gale–Shapley Stable Roommates dichotomy (`Fin 4` vs `Fin 2`) -/

/-- Strict preference profile for the non-bipartite Stable Roommates problem on `Fin n` (each agent
ranks all `n` agents with itself ranked strictly last). -/
@[ext] structure RoommatesPref (n : ℕ) where
  /-- Strict ranking of all `n` agents by each agent (`0` is most preferred). -/
  rank : Fin n → (Fin n ≃ Fin n)
  /-- Every agent ranks itself strictly last (rank `n - 1`). -/
  rank_self : ∀ a : Fin n, (rank a a).val + 1 = n

/-- Decidable equality on `RoommatesPref n`. -/
instance instDecidableEqRoommatesPref (n : ℕ) : DecidableEq (RoommatesPref n) := fun R₁ R₂ =>
  decidable_of_iff (∀ a b : Fin n, R₁.rank a b = R₂.rank a b)
    ⟨fun h => RoommatesPref.ext (funext fun a => Equiv.ext (h a)),
      fun h => by rw [h]; exact fun _ _ => rfl⟩

/-- Stable roommates matching on `Fin n`: a fixed-point-free involution with no blocking pair. -/
@[expose] def IsStableRoommates {n : ℕ} (R : RoommatesPref n) (μ : Fin n → Fin n) : Prop :=
  (∀ a : Fin n, μ (μ a) = a ∧ μ a ≠ a) ∧
    ∀ a b : Fin n, a ≠ b → ¬ (R.rank a b < R.rank a (μ a) ∧ R.rank b a < R.rank b (μ b))

private def fin4Equiv (f g : Fin 4 → Fin 4) (h1 : Function.LeftInverse g f)
    (h2 : Function.RightInverse g f) : Fin 4 ≃ Fin 4 :=
  ⟨f, g, h1, h2⟩

/-- Explicit `Fin 4` roommates profile of D. Gale and L. S. Shapley (1962; exact locator not
verified offline): `0: 1 > 2 > 3`, `1: 2 > 0 > 3`, `2: 0 > 1 > 3`, `3: 0 > 1 > 2`. -/
def galeShapleyRoommatesFour : RoommatesPref 4 where
  rank := ![
    fin4Equiv ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    fin4Equiv ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    fin4Equiv ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    fin4Equiv ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)]
  rank_self := by decide

/-- D. Gale and L. S. Shapley's non-bipartite Stable Roommates dichotomy (1962; exact locator not
verified offline): `Fin 4` admits a profile with zero stable matchings, whereas every
`RoommatesPref 2` has a unique stable matching. -/
theorem galeShapley_roommates_counterexample :
    (∀ μ : Fin 4 → Fin 4, ¬ IsStableRoommates galeShapleyRoommatesFour μ) ∧
      ∀ R : RoommatesPref 2, ∃! μ : Fin 2 → Fin 2, IsStableRoommates R μ := by
  constructor
  · intro μ ⟨hinv, hnb⟩
    have hinv_pair : ∀ (a b c : Fin 4), a ≠ 3 → b ≠ 3 → c ≠ 3 → a ≠ b → a ≠ c → b ≠ c →
        μ 3 = a → μ a = 3 ∧ μ b = c ∧ μ c = b := fun a b c ha3 hb3 hc3 hab hac hbc h3a => by
      have ha : μ a = 3 := h3a ▸ (hinv 3).1
      have hmb : μ b = c := by
        have hall : ∀ x : Fin 4, x = 3 ∨ x = a ∨ x = b ∨ x = c := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide
        rcases hall (μ b) with h | h | h | h
        · exact (hab.symm (by have := congrArg μ h; rwa [(hinv b).1, h3a] at this)).elim
        · exact (hb3 (by have := congrArg μ h; rwa [(hinv b).1, ha] at this)).elim
        · exact ((hinv b).2 h).elim
        · exact h
      exact ⟨ha, hmb, hmb ▸ (hinv b).1⟩
    generalize hμ3 : μ 3 = x3
    fin_cases x3
    · obtain ⟨h0, _, h2⟩ := hinv_pair 0 1 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hμ3
      exact hnb 0 2 (by decide) (by rw [h0, h2]; decide)
    · obtain ⟨h1, h0, _⟩ := hinv_pair 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hμ3
      exact hnb 1 0 (by decide) (by rw [h1, h0]; decide)
    · obtain ⟨h2, _, h1⟩ := hinv_pair 2 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hμ3
      exact hnb 2 1 (by decide) (by rw [h2, h1]; decide)
    · exact (hinv 3).2 hμ3
  · intro R
    refine ⟨![1, 0], ⟨by decide, fun a b hab ⟨ha, _⟩ => ?_⟩, fun μ ⟨hinv, _⟩ => funext fun a => ?_⟩
    · fin_cases a <;> fin_cases b <;> first | exact hab rfl | exact lt_irrefl _ ha
    · fin_cases a
      · dsimp only
        generalize hμ0 : μ 0 = x0
        fin_cases x0
        · exact absurd hμ0 (hinv 0).2
        · exact hμ0
      · dsimp only
        generalize hμ1 : μ 1 = x1
        fin_cases x1
        · exact hμ1
        · exact absurd hμ1 (hinv 1).2

end Cslib.Combinatorics.TamariLatticeAndStableRoommates
