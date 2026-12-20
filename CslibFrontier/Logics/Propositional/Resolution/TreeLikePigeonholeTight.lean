/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Pigeonhole.Functional
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikePigeonhole
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `2 ^ Θ(n log n)` tree-like resolution bounds for `PHP^m_n` and `FPHP^m_n`

This module completes the tree-like resolution characterization of the weak pigeonhole principle
`PHP^m_n` (`Cslib.Logic.PL.CNF.pigeonhole m n`) and the functional pigeonhole principle `FPHP^m_n`
(`Cslib.Logic.PL.CNF.functionalPigeonhole m n`) for all `m > n`
[DantchevRiis2001][BeyersdorffGalesiLauria2010]:

1. **Matching `O((n + 1)!) = 2 ^ O(n log n)` DPLL and tree-like resolution upper bounds**
   (`Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_factorial_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pow_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_pigeonhole`): placing the first `n + 1`
   pigeons one by one into unoccupied holes yields an explicit DPLL search tree finding a falsified
   clause of `PHP^m_n` (and hence also of `FPHP^m_n`) with at most `3 * (n + 1)! ≤ 3 * (n + 1) ^ n`
   leaves, which converts via `Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation` into a
   tree-like resolution refutation of at most `6 * (n + 1)! ≤ 6 * (n + 1) ^ n` (and hence at most
   `2 ^ (n * ⌈log₂(n + 1)⌉ + 3)`) nodes, uniformly in `m > n`.
2. **Exact size-preserving tree-like and DPLL reduction from `FPHP^m_n` to `PHP^m_n`**
   (`Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole_of_functional`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pigeonhole_of_functional`,
   `Cslib.Logic.PL.CNF.minTreeSize_functionalPigeonhole_eq`): dynamically pruning second-hole
   queries along each root-to-leaf path converts any DPLL tree (or tree-like resolution refutation)
   of `FPHP^m_n` into one for `PHP^m_n` with no more leaves and no more nodes, proving that
   `minTreeSize (functionalPigeonhole m n) = minTreeSize (pigeonhole m n)` for all `m, n`.
   Consequently, all `2 ^ Ω(n log n)` lower bounds of `TreeLikePigeonhole` transfer directly to
   `FPHP^m_n` (`Cslib.Logic.PL.CNF.Derivation.pow_le_leafCount_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_le_size_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_half_le_size_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.pow_lt_two_mul_leafCount_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_half_le_leafCount_relabel_functionalPigeonhole`).
3. **Two-sided `2 ^ Θ(n log n)` bounds and exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotics**
   (`Cslib.Logic.PL.CNF.pigeonhole_treelike_two_pow_bounds`,
   `Cslib.Logic.PL.CNF.functionalPigeonhole_treelike_two_pow_bounds`,
   `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_pigeonhole`,
   `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_functionalPigeonhole`): for any family
   `m : ℕ → ℕ` with `∀ n, n < m n`, the minimum tree-like resolution refutation size
   `Cslib.Logic.PL.CNF.minTreeSize` of both `PHP^{m(n)}_n` and `FPHP^{m(n)}_n` satisfies
   `log₂ (minTreeSize) / (n * log₂ n) → 1` as `n → ∞`.

## Main definitions

* `Cslib.Logic.PL.CNF.minTreeSize`: minimum number of nodes (`ℕ∞`) in a tree-like resolution
  refutation of a CNF formula (`⊤` if no refutation exists).

## Main results

* `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_factorial_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pow_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_pigeonhole`: `O((n + 1)!)` and
  `2 ^ O(n log n)` DPLL and tree-like upper bounds for `PHP^m_n`, `m > n`.
* `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole_of_functional`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pigeonhole_of_functional`,
  `Cslib.Logic.PL.CNF.minTreeSize_functionalPigeonhole_eq`: exact size-preserving elimination of
  functionality clauses from tree-like resolution refutations and DPLL trees.
* `Cslib.Logic.PL.CNF.Derivation.pow_le_leafCount_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.pow_half_le_size_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_functionalPigeonhole`: matching lower and
  upper bounds for `FPHP^m_n`, `m > n`.
* `Cslib.Logic.PL.CNF.pigeonhole_treelike_two_pow_bounds`,
  `Cslib.Logic.PL.CNF.functionalPigeonhole_treelike_two_pow_bounds`: explicit two-sided
  `2 ^ Θ(n log n)` sandwiches.
* `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_pigeonhole`,
  `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_functionalPigeonhole`: sharp
  `2 ^ ((1 + o(1)) n log₂ n)` asymptotics uniformly in `m > n`.

## References

* [S. Dantchev, S. Riis, *Tree resolution proofs of the weak pigeon-hole
  principle*][DantchevRiis2001]
* [O. Beyersdorff, N. Galesi, M. Lauria, *A lower bound for the pigeonhole principle in tree-like
  Resolution by asymmetric Prover–Delayer games*][BeyersdorffGalesiLauria2010]
* [S. R. Buss, J. Nordström, *Proof complexity and SAT solving*][BussNordstrom2021]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

open Cslib

/-! ### Matching `O((n + 1)!) = 2 ^ O(n log n)` upper bound for `PHP^m_n` -/

section UpperBound

variable {m n : ℕ}

/-- Given previously placed `(pigeon, hole)` pairs `occ` and a continuation `sub j` for each
unoccupied hole `j`, query `(i, j)` across `js` to place pigeon `i = ⟨k, _⟩`:
if `j` is already occupied by some `p ∈ occ`, answer `true` immediately falsifies
`holeClause p.1 i j`; if `j` is unoccupied, answer `true` continues with `sub j`; if all holes
in `js` answer `false`, conclude with `pigeonClause n i`. -/
private def placePigeon (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))) :
    List (Fin n) → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | [] => .leaf (pigeonClause n ⟨k, by omega⟩)
  | j :: js =>
      match occ.find? (fun p => p.2 == j) with
      | some p =>
          .node (⟨k, by omega⟩, j) (placePigeon hnm k hk occ sub js)
            (.leaf (holeClause p.1 ⟨k, by omega⟩ j))
      | none =>
          .node (⟨k, by omega⟩, j) (placePigeon hnm k hk occ sub js) (sub j)

/-- Recursive DPLL search tree placing pigeons `n - rem, …, n` one by one into unoccupied holes,
where `occ` records the `n - rem` previously placed `(pigeon, hole)` pairs. -/
private def dpllPigeonholeAux (hnm : n < m) :
    (rem : ℕ) → rem ≤ n → List (Fin m × Fin n) →
      DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | 0, _, occ =>
      placePigeon hnm n le_rfl occ (fun _ => .leaf (pigeonClause n ⟨n, hnm⟩)) (List.finRange n)
  | rem + 1, hrem, occ =>
      let k := n - (rem + 1)
      let i : Fin m := ⟨k, by omega⟩
      placePigeon hnm k (by omega) occ
        (fun j => dpllPigeonholeAux hnm rem (by omega) ((i, j) :: occ))
        (List.finRange n)

/-- Exact leaf count recurrence of `dpllPigeonholeAux` with `rem` remaining unoccupied holes. -/
private def dpllLeaves (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | rem + 1 => (n - rem) + (rem + 1) * dpllLeaves n rem

/-- Number of ordered partial arrangements `∑_{j=0}^r r! / j!`. -/
private def arrCount : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + (r + 1) * arrCount r

private theorem dpllLeaves_le_mul_arrCount (n : ℕ) :
    ∀ r, r ≤ n → dpllLeaves n r ≤ (n + 1) * arrCount r
  | 0, _ => by simp [dpllLeaves, arrCount]
  | r + 1, hr => by
    have ih := dpllLeaves_le_mul_arrCount n r (by omega)
    have hnr : n - r ≤ n + 1 := by omega
    simp only [dpllLeaves, arrCount]
    nlinarith

private theorem arrCount_add_one_le_three_mul_factorial :
    ∀ r : ℕ, arrCount r + 1 ≤ 3 * r.factorial
  | 0 | 1 => by decide
  | r + 2 => by
    have ih := arrCount_add_one_le_three_mul_factorial (r + 1)
    rw [arrCount, Nat.factorial_succ]
    nlinarith

private theorem dpllLeaves_self_le_three_mul_factorial (n : ℕ) :
    dpllLeaves n n ≤ 3 * (n + 1).factorial := by
  have := dpllLeaves_le_mul_arrCount n n le_rfl
  have := arrCount_add_one_le_three_mul_factorial n
  rw [Nat.factorial_succ]
  nlinarith

private theorem factorial_succ_le_pow (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) n))

private theorem leafCount_placePigeon (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (L : ℕ) (hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd → (sub j).leafCount = L) :
    ∀ js : List (Fin n),
      (placePigeon hnm k hk occ sub js).leafCount =
        1 + js.countP (fun j => decide (j ∈ occ.map Prod.snd)) +
          js.countP (fun j => decide (j ∉ occ.map Prod.snd)) * L
  | [] => by simp [placePigeon, DecisionTree.leafCount]
  | j :: js => by
    have ih := leafCount_placePigeon hnm k hk occ sub L hsub js
    unfold placePigeon
    cases hfind : occ.find? (fun p => p.2 == j) with
    | some p =>
      have hjmem : j ∈ occ.map Prod.snd :=
        List.mem_map.2 ⟨p, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
      simp only [DecisionTree.leafCount, ih, List.countP_cons, hjmem, decide_true,
        not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
      omega
    | none =>
      have hjnot : j ∉ occ.map Prod.snd := fun hmem => by
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
        simpa [hpeq] using List.find?_eq_none.1 hfind p hp
      simp only [DecisionTree.leafCount, ih, hsub j hjnot, List.countP_cons, hjnot, decide_false,
        not_false_eq_true, decide_true, Bool.false_eq_true, ite_true, ite_false, add_zero]
      ring

private theorem countP_finRange_mem_of_nodup {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup) :
    (List.finRange n).countP (fun j => decide (j ∈ l)) = l.length ∧
    (List.finRange n).countP (fun j => decide (j ∉ l)) = n - l.length := by
  have hsum := List.length_eq_countP_add_countP (p := fun j : Fin n => decide (j ∈ l))
    (l := List.finRange n)
  have hmem : (List.finRange n).countP (fun j => decide (j ∈ l)) = l.length := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
      ← List.toFinset_card_of_nodup hnodup]
    refine congrArg Finset.card ?_
    ext
    simp
  simp only [List.length_finRange, decide_eq_true_eq] at hsum
  exact ⟨hmem, by omega⟩

private theorem leafCount_dpllPigeonholeAux (hnm : n < m) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (occ : List (Fin m × Fin n)),
      occ.length = n - rem → (occ.map Prod.snd).Nodup →
      (dpllPigeonholeAux hnm rem hrem occ).leafCount = dpllLeaves n rem
  | 0, hrem, occ, hlen, hnodup => by
    unfold dpllPigeonholeAux
    have hcnt := countP_finRange_mem_of_nodup hnodup
    rw [leafCount_placePigeon hnm n le_rfl occ _ 1 (fun _ _ => rfl), hcnt.1, hcnt.2]
    simp only [dpllLeaves, List.length_map, hlen, Nat.sub_zero, Nat.sub_self, zero_mul, add_zero]
    omega
  | rem + 1, hrem, occ, hlen, hnodup => by
    unfold dpllPigeonholeAux
    have hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd →
        (dpllPigeonholeAux hnm rem (by omega) ((⟨n - (rem + 1), by omega⟩, j) :: occ)).leafCount =
          dpllLeaves n rem := fun j hj =>
      leafCount_dpllPigeonholeAux hnm rem (by omega) _ (by
        simp only [List.length_cons, hlen]
        omega)
        (by simp [List.nodup_cons, hj, hnodup])
    have hcnt := countP_finRange_mem_of_nodup hnodup
    rw [leafCount_placePigeon hnm _ _ occ _ (dpllLeaves n rem) hsub, hcnt.1, hcnt.2]
    simp only [dpllLeaves, List.length_map, hlen]
    rw [show 1 + (n - (rem + 1)) = n - rem by omega, show n - (n - (rem + 1)) = rem + 1 by omega]

private theorem eval_placePigeon_spec (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (hocc_lt : ∀ p ∈ occ, p.1.val < k)
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (σ : Fin m × Fin n → Bool) (hσ : ∀ p ∈ occ, σ p = true)
    (hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd → σ (⟨k, by omega⟩, j) = true →
      (sub j).eval σ ∈ pigeonhole m n ∧ ((sub j).eval σ).eval σ = false) :
    ∀ js : List (Fin n),
      (∀ j : Fin n, j ∉ js → σ (⟨k, by omega⟩, j) = false) →
      (placePigeon hnm k hk occ sub js).eval σ ∈ pigeonhole m n ∧
        ((placePigeon hnm k hk occ sub js).eval σ).eval σ = false
  | [], hfalse =>
    ⟨mem_pigeonhole.2 (Or.inl ⟨⟨k, by omega⟩, rfl⟩),
      Bool.eq_false_iff.2 fun h => by
        obtain ⟨j, hj⟩ := (eval_pigeonClause σ ⟨k, by omega⟩).1 h
        exact Bool.noConfusion (hj.symm.trans (hfalse j List.not_mem_nil))⟩
  | j :: js, hfalse => by
    unfold placePigeon
    cases hval : σ (⟨k, by omega⟩, j) with
    | false =>
      have hrec := eval_placePigeon_spec hnm k hk occ hocc_lt sub σ hσ hsub js
        fun j' hj' => by grind
      cases occ.find? (fun p => p.2 == j) <;> simpa [DecisionTree.eval_node, hval] using hrec
    | true =>
      cases hfind : occ.find? (fun p => p.2 == j) with
      | some p =>
        have hp_mem : p ∈ occ := List.mem_of_find?_eq_some hfind
        have hp_snd : p.2 = j := by simpa using List.find?_some hfind
        have hp_true : σ (p.1, j) = true := hp_snd ▸ hσ p hp_mem
        simp only [DecisionTree.eval_node, hval, Bool.cond_true, DecisionTree.eval_leaf]
        exact ⟨mem_pigeonhole.2 (Or.inr ⟨p.1, ⟨k, by omega⟩, j, hocc_lt p hp_mem, rfl⟩),
          by simp [Bool.eq_false_iff, hp_true, hval]⟩
      | none =>
        have hjnot : j ∉ occ.map Prod.snd := fun hmem => by
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
          simpa [hpeq] using List.find?_eq_none.1 hfind p hp
        simpa [DecisionTree.eval_node, hval] using hsub j hjnot hval

private theorem eval_dpllPigeonholeAux_spec (hnm : n < m) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (occ : List (Fin m × Fin n)),
      occ.length = n - rem → (occ.map Prod.snd).Nodup →
      (∀ p ∈ occ, p.1.val < n - rem) →
      ∀ σ : Fin m × Fin n → Bool, (∀ p ∈ occ, σ p = true) →
        (dpllPigeonholeAux hnm rem hrem occ).eval σ ∈ pigeonhole m n ∧
          ((dpllPigeonholeAux hnm rem hrem occ).eval σ).eval σ = false
  | 0, hrem, occ, hlen, hnodup, hlt, σ, hσ => by
    unfold dpllPigeonholeAux
    refine eval_placePigeon_spec hnm n le_rfl occ hlt _ σ hσ (fun j hjnot _ => ?_)
      (List.finRange n) (fun j hj => absurd (List.mem_finRange j) hj)
    have huniv : (occ.map Prod.snd).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hnodup]
      simp [hlen])
    exact absurd (List.mem_toFinset.1 (huniv ▸ Finset.mem_univ j)) hjnot
  | rem + 1, hrem, occ, hlen, hnodup, hlt, σ, hσ => by
    unfold dpllPigeonholeAux
    refine eval_placePigeon_spec hnm (n - (rem + 1)) (by omega) occ hlt _ σ hσ
      (fun j hjnot hjtrue => ?_) (List.finRange n) (fun j hj => absurd (List.mem_finRange j) hj)
    exact eval_dpllPigeonholeAux_spec hnm rem (by omega) ((⟨n - (rem + 1), by omega⟩, j) :: occ)
      (by
        simp only [List.length_cons, hlen]
        omega)
      (by simp [List.nodup_cons, hjnot, hnodup])
      (fun p hp => by grind) σ (fun p hp => by grind)

/-- **DPLL search-tree upper bound for `PHP^m_n`** [DantchevRiis2001]: for every `m > n`, there is
a DPLL search tree finding a falsified clause of `PHP^m_n` with at most `3 * (n + 1)!` leaves,
independent of `m`. -/
theorem exists_findsFalsifiedClause_pigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (pigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1).factorial := by
  refine ⟨dpllPigeonholeAux hnm n le_rfl [], fun σ => ?_, ?_⟩
  · exact eval_dpllPigeonholeAux_spec hnm n le_rfl [] (by simp) (by simp) (by simp) σ (by simp)
  · rw [leafCount_dpllPigeonholeAux hnm n le_rfl [] (by simp) (by simp)]
    exact dpllLeaves_self_le_three_mul_factorial n

/-- **DPLL `3 * (n + 1) ^ n` upper bound for `PHP^m_n`**: for every `m > n`, there is a DPLL search
tree finding a falsified clause of `PHP^m_n` with at most `3 * (n + 1) ^ n` leaves. -/
theorem exists_findsFalsifiedClause_pow_pigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (pigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1) ^ n := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  exact ⟨T, hT, hle.trans (Nat.mul_le_mul_left 3 (factorial_succ_le_pow n))⟩

/-- **Tree-like resolution `6 * (n + 1)!` upper bound for `PHP^m_n`** [DantchevRiis2001]: for every
`m > n`, there is a tree-like resolution refutation of `PHP^m_n` with at most `6 * (n + 1)!` nodes
(and at most `3 * (n + 1)!` leaves), independent of `m`. -/
theorem Derivation.exists_size_le_factorial_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [],
      d.size + 1 ≤ 6 * (n + 1).factorial ∧ d.toDecisionTree.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  obtain ⟨d, hd⟩ := hT.exists_derivation
  have h2 := d.two_mul_leafCount_toDecisionTree
  exact ⟨d, by omega, by omega⟩

/-- **Tree-like resolution `6 * (n + 1) ^ n` upper bound for `PHP^m_n`**: for every `m > n`, there
is a tree-like resolution refutation of `PHP^m_n` with at most `6 * (n + 1) ^ n` nodes. -/
theorem Derivation.exists_size_le_pow_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [], d.size ≤ 6 * (n + 1) ^ n := by
  obtain ⟨d, hd, -⟩ := Derivation.exists_size_le_factorial_pigeonhole hnm
  have := Nat.mul_le_mul_left 6 (factorial_succ_le_pow n)
  exact ⟨d, by omega⟩

/-- **Explicit `2 ^ O(n log n)` tree-like resolution upper bound for `PHP^m_n`**
[DantchevRiis2001]: for every `m > n`, `PHP^m_n` admits a tree-like resolution refutation with at
most `2 ^ (n * Nat.clog 2 (n + 1) + 3)` nodes. -/
theorem Derivation.exists_size_le_two_pow_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [], d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
  refine ⟨d, hd.trans ?_⟩
  have hclog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
  calc 6 * (n + 1) ^ n ≤ 8 * (2 ^ Nat.clog 2 (n + 1)) ^ n := by
        gcongr
        decide
    _ = 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by
        rw [← pow_mul, Nat.mul_comm, pow_add]
        ring

end UpperBound

private def Derivation.liftSubset {V : Type*} [DecidableEq V] {φ ψ : CNF V}
    (hsub : ∀ c ∈ φ, c ∈ ψ) : {c : Clause V} → φ.Derivation c → ψ.Derivation c
  | _, .mem hc => .mem (hsub _ hc)
  | _, .resolvent v d₁ d₂ hv₁ hv₂ =>
      .resolvent v (d₁.liftSubset hsub) (d₂.liftSubset hsub) hv₁ hv₂

private theorem Derivation.size_liftSubset {V : Type*} [DecidableEq V] {φ ψ : CNF V}
    (hsub : ∀ c ∈ φ, c ∈ ψ) :
    {c : Clause V} → (d : φ.Derivation c) → (d.liftSubset hsub).size = d.size
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [liftSubset, size_resolvent, size_liftSubset hsub d₁, size_liftSubset hsub d₂]

/-! ### Functional pigeonhole principle `FPHP^m_n`: exact reduction to `PHP^m_n` and bounds -/

section FunctionalPigeonholeBounds

variable {m n : ℕ}

/-- Dynamically prune queries to a pigeon `i` once it has already been assigned a hole `j₀` along
the current root-to-node path: if `matched i = some j₀`, force `(i, j₀)` to `true` and every
`(i, j)` with `j ≠ j₀` to `false` without querying. -/
private def pruneFunc (matched : Fin m → Option (Fin n)) :
    DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)) →
      DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | .leaf c => .leaf c
  | .node (i, j) t₀ t₁ =>
      match matched i with
      | some j₀ => if j = j₀ then pruneFunc matched t₁ else pruneFunc matched t₀
      | none =>
          .node (i, j) (pruneFunc matched t₀) (pruneFunc (Function.update matched i (some j)) t₁)

private theorem leafCount_pruneFunc_le (matched : Fin m → Option (Fin n)) :
    ∀ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      (pruneFunc matched T).leafCount ≤ T.leafCount
  | .leaf _ => le_rfl
  | .node (i, j) t₀ t₁ => by
    unfold pruneFunc
    cases matched i with
    | some j₀ =>
      dsimp only
      split_ifs
      · exact (leafCount_pruneFunc_le matched t₁).trans (Nat.le_add_left _ _)
      · exact (leafCount_pruneFunc_le matched t₀).trans (Nat.le_add_right _ _)
    | none =>
      exact Nat.add_le_add (leafCount_pruneFunc_le matched t₀)
        (leafCount_pruneFunc_le (Function.update matched i (some j)) t₁)

private theorem eval_pruneFunc_spec :
    ∀ (T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
      (matched : Fin m → Option (Fin n)) (σ : Fin m × Fin n → Bool),
      (∀ i j, matched i = some j → σ (i, j) = true) →
      ∃ matched' : Fin m → Option (Fin n),
        (∀ i j, matched i = some j → matched' i = some j) ∧
        (∀ i j, matched' i = some j → σ (i, j) = true) ∧
        ∀ σ' : Fin m × Fin n → Bool,
          (∀ i j, σ' (i, j) = true → σ (i, j) = true) →
          (∀ i j₀, matched' i = some j₀ → ∀ j, σ' (i, j) = decide (j = j₀)) →
          T.eval σ' = (pruneFunc matched T).eval σ
  | .leaf c, matched, _, hσ => ⟨matched, fun _ _ h => h, hσ, fun _ _ _ => rfl⟩
  | .node (i, j) t₀ t₁, matched, σ, hσ => by
    unfold pruneFunc
    cases hmi : matched i with
    | some j₀ =>
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₁ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = true := by simpa using hmatch i j (hmono i j hmi) j
        simpa [DecisionTree.eval_node, hσ'] using heval σ' hle hmatch
      · obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₀ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = false := by simp [hmatch i j₀ (hmono i j₀ hmi) j, hjj₀]
        simpa [DecisionTree.eval_node, hjj₀, hσ'] using heval σ' hle hmatch
    | none =>
      cases hval : σ (i, j) with
      | false =>
        obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₀ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = false := by grind
        simpa [DecisionTree.eval_node, hval, hσ'] using heval σ' hle hmatch
      | true =>
        obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₁
          (Function.update matched i (some j)) σ (by grind [Function.update_apply])
        refine ⟨matched', by grind [Function.update_apply], hfaith, fun σ' hle hmatch => ?_⟩
        have hmi' : matched' i = some j := hmono i j (Function.update_self i (some j) matched)
        have hσ' : σ' (i, j) = true := by simpa using hmatch i j hmi' j
        simpa [DecisionTree.eval_node, hval, hσ'] using heval σ' hle hmatch

/-- **Exact leaf-preserving DPLL reduction from `FPHP^m_n` to `PHP^m_n`**: any DPLL search tree
finding a falsified clause of `FPHP^m_n` converts into one for `PHP^m_n` with no more leaves. -/
theorem exists_findsFalsifiedClause_pigeonhole_of_functional
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    ∃ T' : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T'.FindsFalsifiedClause (pigeonhole m n) ∧ T'.leafCount ≤ T.leafCount := by
  refine ⟨pruneFunc (fun _ => none) T, fun σ => ?_, leafCount_pruneFunc_le _ T⟩
  obtain ⟨matched', -, hfaith, heval⟩ :=
    eval_pruneFunc_spec T (fun _ => none) σ (fun _ _ h => by cases h)
  classical
  let pick : Fin m → Option (Fin n) := fun i =>
    (matched' i).orElse fun _ =>
      if h : ∃ j₁, σ (i, j₁) = true then some (Classical.choose h) else none
  let σ' : Fin m × Fin n → Bool := fun p => decide (some p.2 = pick p.1)
  have hle : ∀ i j, σ' (i, j) = true → σ (i, j) = true := fun i j h => by
    have hp : pick i = some j := (of_decide_eq_true h).symm
    dsimp only [pick] at hp
    cases hm : matched' i with
    | some j₀ =>
      simp only [hm, Option.orElse_some, Option.some.injEq] at hp
      exact hp ▸ hfaith i j₀ hm
    | none =>
      simp only [hm, Option.orElse_none] at hp
      split_ifs at hp with hex
      exact Option.some.inj hp ▸ Classical.choose_spec hex
  have hmatch : ∀ i j₀, matched' i = some j₀ → ∀ j, σ' (i, j) = decide (j = j₀) :=
    fun i j₀ hm j => by simp [σ', pick, hm]
  have hfunc : ∀ i j j', σ' (i, j) = true → σ' (i, j') = true → j = j' := fun i j j' hj hj' =>
    Option.some.inj ((of_decide_eq_true hj).trans (of_decide_eq_true hj').symm)
  have hfalse : ∀ i, (∀ j, σ' (i, j) = false) → ∀ j, σ (i, j) = false := fun i h0 j => by
    by_contra h
    cases hm : matched' i with
    | some j₀ => simpa [σ', pick, hm] using h0 j₀
    | none =>
      have hex : ∃ j₁, σ (i, j₁) = true := ⟨j, Bool.eq_true_of_not_eq_false h⟩
      simpa [σ', pick, hm, hex] using h0 (Classical.choose hex)
  obtain ⟨hmem, hev⟩ := hT σ'
  rw [heval σ' hle hmatch] at hmem hev
  rcases mem_functionalPigeonhole.1 hmem with ⟨i, hc⟩ | ⟨i, j, j', hjj', hc⟩ |
      ⟨i, i', j, hii', hc⟩
  · refine ⟨hc ▸ mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩), ?_⟩
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_pigeonClause, not_exists] at hev ⊢
    exact fun j => by simp [hfalse i (fun j' => Bool.eq_false_iff.2 (hev j')) j]
  · change _ = funcClause i j j' at hc
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_funcClause, not_or, not_not] at hev
    exact absurd (hfunc i j j' hev.1 hev.2) hjj'.ne
  · refine ⟨hc ▸ mem_pigeonhole.2 (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_holeClause, not_or, not_not] at hev ⊢
    exact ⟨hle i j hev.1, hle i' j hev.2⟩

/-- **Exact size-preserving tree-like resolution reduction from `FPHP^m_n` to `PHP^m_n`**:
eliminating functionality clauses never increases tree-like resolution size or leaf count. -/
theorem Derivation.exists_size_le_pigeonhole_of_functional
    (d : (functionalPigeonhole m n).Derivation []) :
    ∃ d' : (pigeonhole m n).Derivation [],
      d'.size ≤ d.size ∧ d'.toDecisionTree.leafCount ≤ d.toDecisionTree.leafCount := by
  obtain ⟨T', hT', hleaf⟩ :=
    exists_findsFalsifiedClause_pigeonhole_of_functional d.findsFalsifiedClause_toDecisionTree
  obtain ⟨d', hd'⟩ := hT'.exists_derivation
  have h1 := d.two_mul_leafCount_toDecisionTree
  have h2 := d'.two_mul_leafCount_toDecisionTree
  exact ⟨d', by omega, by omega⟩

namespace Derivation

/-- **Leaves of tree-like refutations of `FPHP^m_n`** [BeyersdorffGalesiLauria2010, Theorem 2]:
for `m > n` and every `h`, every tree-like resolution refutation of `functionalPigeonhole m n` has
at least `(n + 1 - h) ^ h` leaves. -/
theorem pow_le_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) :
    (n + 1 - h) ^ h ≤ d.toDecisionTree.leafCount := by
  obtain ⟨d', -, hleaf⟩ := exists_size_le_pigeonhole_of_functional d
  exact (d'.pow_le_leafCount_pigeonhole h hnm).trans hleaf

/-- **Tree-like resolution lower bound for `FPHP^m_n`**: for `m > n` and every `h`, every tree-like
resolution refutation of `functionalPigeonhole m n` has at least `(n + 1 - h) ^ h` nodes. -/
theorem pow_le_size_functionalPigeonhole (h : ℕ) (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) : (n + 1 - h) ^ h ≤ d.size :=
  (pow_le_leafCount_functionalPigeonhole h hnm d).trans d.leafCount_toDecisionTree_le_size

/-- **Tree-like resolution needs `2 ^ Ω(n log n)` nodes for `FPHP^m_n`**: for `m > n`, every
tree-like resolution refutation of `functionalPigeonhole m n` has at least `(n / 2 + 1) ^ (n / 2)`
nodes. -/
theorem pow_half_le_size_functionalPigeonhole (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) : (n / 2 + 1) ^ (n / 2) ≤ d.size :=
  (Nat.pow_le_pow_left (by omega) _).trans (pow_le_size_functionalPigeonhole (n / 2) hnm d)

/-- **Relabelled functional pigeonhole formulas**: for `m > n` and an injective map `f`, every
tree-like refutation of `(functionalPigeonhole m n).relabel f` has at least `(n / 2 + 1) ^ (n / 2)`
leaves. -/
theorem pow_half_le_leafCount_relabel_functionalPigeonhole {W : Type*} [DecidableEq W]
    {f : Fin m × Fin n → W} (hf : Function.Injective f) (hnm : n < m)
    (d : ((functionalPigeonhole m n).relabel f).Derivation []) :
    (n / 2 + 1) ^ (n / 2) ≤ d.toDecisionTree.leafCount := by
  obtain ⟨d', hs⟩ := exists_size_eq_of_relabel hf d
  have h₁ := d.two_mul_leafCount_toDecisionTree
  have h₂ := d'.two_mul_leafCount_toDecisionTree
  have hle := (Nat.pow_le_pow_left (by omega : n / 2 + 1 ≤ n + 1 - n / 2) (n / 2)).trans
    (d'.pow_le_leafCount_functionalPigeonhole (n / 2) hnm)
  omega

end Derivation

/-- **DPLL search-tree lower bound for `FPHP^m_n`**: for `m > n` and every `h`, every decision tree
finding a falsified clause of `functionalPigeonhole m n` has at least `(n + 1 - h) ^ h` leaves. -/
theorem pow_le_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    (n + 1 - h) ^ h ≤ T.leafCount := by
  obtain ⟨d, hd⟩ := hT.exists_derivation_leafCount_le
  exact (d.pow_le_leafCount_functionalPigeonhole h hnm).trans hd

/-- **DPLL search-tree lower bound for `FPHP^m_n` (`< 2 * leafCount` form)**. -/
theorem pow_lt_two_mul_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    (n + 1 - h) ^ h < 2 * T.leafCount := by
  obtain ⟨d, hd⟩ := hT.exists_derivation
  have := d.pow_le_size_functionalPigeonhole h hnm
  omega

/-- **DPLL search-tree lower bound for relabelled `FPHP^m_n`**. -/
theorem pow_half_le_leafCount_relabel_functionalPigeonhole {W : Type*} {f : Fin m × Fin n → W}
    (hf : Function.Injective f) (hnm : n < m) {T : DecisionTree W (Clause W)}
    (hT : T.FindsFalsifiedClause ((functionalPigeonhole m n).relabel f)) :
    (n / 2 + 1) ^ (n / 2) ≤ T.leafCount := by
  classical
  obtain ⟨d, hd⟩ := hT.exists_derivation_leafCount_le
  exact (d.pow_half_le_leafCount_relabel_functionalPigeonhole hf hnm).trans hd

/-- **DPLL `3 * (n + 1)!` upper bound for `FPHP^m_n`**: inherited directly from `PHP^m_n`. -/
theorem exists_findsFalsifiedClause_functionalPigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (functionalPigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  exact ⟨T, fun σ => ⟨mem_functionalPigeonhole_of_mem_pigeonhole (hT σ).1, (hT σ).2⟩, hle⟩

/-- **Tree-like resolution `6 * (n + 1)!` upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_factorial_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [],
      d.size + 1 ≤ 6 * (n + 1).factorial ∧ d.toDecisionTree.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨d, hd, hleaf⟩ := Derivation.exists_size_le_factorial_pigeonhole hnm
  let d' := d.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc
  have hsz : d'.size = d.size := Derivation.size_liftSubset _ d
  have h1 := d.two_mul_leafCount_toDecisionTree
  have h2 := d'.two_mul_leafCount_toDecisionTree
  exact ⟨d', by omega, by omega⟩

/-- **Tree-like resolution `6 * (n + 1) ^ n` upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_pow_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [], d.size ≤ 6 * (n + 1) ^ n := by
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
  exact ⟨d.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc, by
    simpa only [Derivation.size_liftSubset] using hd⟩

/-- **Explicit `2 ^ O(n log n)` tree-like resolution upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_two_pow_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [],
      d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_two_pow_pigeonhole hnm
  exact ⟨d.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc, by
    simpa only [Derivation.size_liftSubset] using hd⟩

end FunctionalPigeonholeBounds

/-! ### Explicit `2 ^ Θ(n log n)` sandwiches and sharp `2 ^ ((1 + o(1)) n log₂ n)` asymptotics -/

section TightAsymptotics

/-- The minimum number of nodes in a tree-like resolution refutation of `φ` (`⊤` if `φ` has no
refutation). -/
noncomputable def minTreeSize {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ∞ :=
  ⨅ d : φ.Derivation [], (d.size : ℕ∞)

theorem minTreeSize_le_size {V : Type*} [DecidableEq V] {φ : CNF V} (d : φ.Derivation []) :
    minTreeSize φ ≤ d.size :=
  iInf_le (fun d : φ.Derivation [] => (d.size : ℕ∞)) d

theorem le_minTreeSize_of_forall {V : Type*} [DecidableEq V] {φ : CNF V} {b : ℕ∞}
    (hb : ∀ d : φ.Derivation [], b ≤ d.size) :
    b ≤ minTreeSize φ :=
  le_iInf hb

theorem minTreeSize_ne_top_iff {V : Type*} [DecidableEq V] {φ : CNF V} :
    minTreeSize φ ≠ ⊤ ↔ Nonempty (φ.Derivation []) :=
  ENat.iInf_natCast_ne_top

theorem exists_derivation_size_eq_minTreeSize {V : Type*} [DecidableEq V] {φ : CNF V}
    (hne : Nonempty (φ.Derivation [])) : ∃ d : φ.Derivation [], (d.size : ℕ∞) = minTreeSize φ :=
  ENat.exists_eq_iInf (fun d : φ.Derivation [] => (d.size : ℕ∞))

/-- `minTreeSize φ = ⊤` if and only if `φ` is satisfiable. -/
theorem minTreeSize_eq_top_iff_satisfiable {V : Type*} [DecidableEq V] {φ : CNF V} :
    minTreeSize φ = ⊤ ↔ φ.Satisfiable := by
  rw [← not_ne_iff, minTreeSize_ne_top_iff, ← derives_iff_nonempty_derivation,
    derives_nil_iff_not_satisfiable, not_not]

/-- **Functionality clauses do not reduce tree-like resolution size**: for all `m, n : ℕ`, the
minimum tree-like resolution refutation size (`ℕ∞`) of `FPHP^m_n` equals that of `PHP^m_n`
exactly (both `⊤` when `m ≤ n`). -/
theorem minTreeSize_functionalPigeonhole_eq (m n : ℕ) :
    minTreeSize (functionalPigeonhole m n) = minTreeSize (pigeonhole m n) :=
  le_antisymm
    (le_minTreeSize_of_forall fun d =>
      (minTreeSize_le_size (d.liftSubset fun _ hc =>
        mem_functionalPigeonhole_of_mem_pigeonhole hc)).trans_eq
        (congrArg Nat.cast (Derivation.size_liftSubset ..)))
    (le_minTreeSize_of_forall fun d =>
      let ⟨d', hsz, _⟩ := Derivation.exists_size_le_pigeonhole_of_functional d
      (minTreeSize_le_size d').trans (ENat.natCast_le_natCast.mpr hsz))

private theorem two_pow_half_mul_log_le_pow_half (n : ℕ) :
    2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ (n / 2 + 1) ^ (n / 2) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

/-- **Two-sided `2 ^ Θ(n log n)` tree-like resolution bounds for `PHP^m_n`** [DantchevRiis2001]
[BeyersdorffGalesiLauria2010]: for every `m > n`, every tree-like refutation has at least
`2 ^ ((n / 2) * ⌊log₂(n / 2 + 1)⌋)` nodes and some tree-like refutation has at most
`2 ^ (n * ⌈log₂(n + 1)⌉ + 3)` nodes. -/
theorem pigeonhole_treelike_two_pow_bounds {m n : ℕ} (hnm : n < m) :
    (∀ d : (pigeonhole m n).Derivation [], 2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ d.size) ∧
    (∃ d : (pigeonhole m n).Derivation [], d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3)) :=
  ⟨fun d => (two_pow_half_mul_log_le_pow_half n).trans (d.pow_half_le_size_pigeonhole hnm),
    Derivation.exists_size_le_two_pow_pigeonhole hnm⟩

/-- **Two-sided `2 ^ Θ(n log n)` tree-like resolution bounds for `FPHP^m_n`**. -/
theorem functionalPigeonhole_treelike_two_pow_bounds {m n : ℕ} (hnm : n < m) :
    (∀ d : (functionalPigeonhole m n).Derivation [],
      2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ d.size) ∧
    (∃ d : (functionalPigeonhole m n).Derivation [],
      d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3)) :=
  ⟨fun d =>
      (two_pow_half_mul_log_le_pow_half n).trans (d.pow_half_le_size_functionalPigeonhole hnm),
    Derivation.exists_size_le_two_pow_functionalPigeonhole hnm⟩

private theorem eventually_logb_two_gt (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M < Real.logb 2 (n : ℝ) :=
  ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop M

private theorem eventually_logb_lower_aux {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ h : ℕ, h ≤ n ∧
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          Real.logb 2 (((n + 1 - h) ^ h : ℕ) : ℝ) := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨K, hKlt⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε' / 2)
  let K' : ℕ := K + 1
  have hK'_real_pos : (0 : ℝ) < (K' : ℝ) := by positivity
  have hinv : (1 : ℝ) / (K' : ℝ) < ε' / 2 := by simpa [K'] using hKlt
  filter_upwards [eventually_logb_two_gt (max 1 (Real.logb 2 (K' : ℝ) / (ε' / 2))),
    Filter.eventually_ge_atTop 2] with n hlogn hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hlogn)
  have hlogK_le : Real.logb 2 (K' : ℝ) ≤ (ε' / 2) * Real.logb 2 (n : ℝ) :=
    ((div_lt_iff₀' (by positivity : (0 : ℝ) < ε' / 2)).1
      (lt_of_le_of_lt (le_max_right _ _) hlogn)).le
  set q : ℕ := n / K'
  set h : ℕ := n - q
  have hqn : q ≤ n := Nat.div_le_self n K'
  refine ⟨h, Nat.sub_le n q, ?_⟩
  have hbase_real : (n : ℝ) / (K' : ℝ) ≤ ((n + 1 - h : ℕ) : ℝ) := by
    rw [Nat.sub_add_comm (Nat.sub_le n q), Nat.sub_sub_self hqn, div_le_iff₀ hK'_real_pos]
    exact_mod_cast (Nat.mul_comm K' (q + 1) ▸ Nat.lt_mul_div_succ n (Nat.succ_pos K)).le
  have hh_real : (1 - ε' / 2) * (n : ℝ) ≤ (h : ℝ) := by
    have hq_real : (q : ℝ) ≤ (n : ℝ) / (K' : ℝ) :=
      (le_div_iff₀ hK'_real_pos).2 (by exact_mod_cast Nat.div_mul_le_self n K')
    have hmul : (n : ℝ) / (K' : ℝ) ≤ (ε' / 2) * (n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hinv.le hn_pos.le
    rw [Nat.cast_sub hqn]
    linarith
  have hlog_base : (1 - ε' / 2) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n + 1 - h : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((n + 1 - h : ℕ) : ℝ) := (div_pos hn_pos hK'_real_pos).trans_le hbase_real
    real_log [Real.logb, hlogK_le, hbase_real]
  rw [Nat.cast_pow, Real.logb_pow]
  calc (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ))
      ≤ ((1 - ε' / 2) * (1 - ε' / 2)) * ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = ((1 - ε' / 2) * (n : ℝ)) * ((1 - ε' / 2) * Real.logb 2 (n : ℝ)) := by ring
    _ ≤ (h : ℝ) * Real.logb 2 ((n + 1 - h : ℕ) : ℝ) := by
        gcongr
        nlinarith

private theorem eventually_logb_upper_aux {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((6 * (n + 1) ^ n : ℕ) : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  filter_upwards
      [eventually_logb_two_gt (max 1 (4 / ε)), Filter.eventually_ge_atTop 2] with n hlogn hn
  have h4_le : 4 ≤ ε * Real.logb 2 (n : ℝ) :=
    ((div_lt_iff₀' hε).1 (lt_of_le_of_lt (le_max_right _ _) hlogn)).le
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by cast_linarith
  have hupper : Real.logb 2 ((6 * (n + 1) ^ n : ℕ) : ℝ) ≤
      3 + (n : ℝ) + (n : ℝ) * Real.logb 2 (n : ℝ) := by
    have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    push_cast
    real_log [Real.logb, h6, hn1_le]
  have h2 : (3 : ℝ) + (n : ℝ) ≤ 4 * (n : ℝ) := by cast_linarith
  nlinarith [mul_le_mul_of_nonneg_right h4_le (Nat.cast_nonneg n)]

/-- **Sharp `2 ^ ((1 - ε) n log₂ n)` lower bound for `PHP^m_n`** (uniformly in `m > n`): for
every `ε > 0`, eventually in `n`, every tree-like resolution refutation of `PHP^m_n` (`m > n`)
satisfies `(1 - ε) * (n * log₂ n) ≤ log₂ (d.size)`. -/
theorem eventually_logb_size_ge_pigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∀ d : (pigeonhole m n).Derivation [],
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (d.size : ℝ) := by
  filter_upwards [eventually_logb_lower_aux hε] with n ⟨h, hhn, hlb⟩ m hnm d
  have hbase_pos : 0 < (n + 1 - h) ^ h := Nat.pow_pos (by omega)
  exact hlb.trans (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hbase_pos)
    (Nat.cast_le.2 (d.pow_le_size_pigeonhole h hnm)))

/-- **Sharp `2 ^ ((1 - ε) n log₂ n)` lower bound for `FPHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_logb_size_ge_functionalPigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∀ d : (functionalPigeonhole m n).Derivation [],
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (d.size : ℝ) := by
  filter_upwards [eventually_logb_size_ge_pigeonhole hε] with n hphp m hnm d
  obtain ⟨d', hle, -⟩ := Derivation.exists_size_le_pigeonhole_of_functional d
  exact (hphp m hnm d').trans (Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.2 d'.size_pos) (Nat.cast_le.2 hle))

/-- **Sharp `2 ^ ((1 + ε) n log₂ n)` upper bound for `PHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_exists_logb_size_le_pigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∃ d : (pigeonhole m n).Derivation [],
        Real.logb 2 (d.size : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  filter_upwards [eventually_logb_upper_aux hε] with n hub m hnm
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
  exact ⟨d, (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 d.size_pos)
    (Nat.cast_le.2 hd)).trans hub⟩

/-- **Sharp `2 ^ ((1 + ε) n log₂ n)` upper bound for `FPHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_exists_logb_size_le_functionalPigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∃ d : (functionalPigeonhole m n).Derivation [],
        Real.logb 2 (d.size : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  filter_upwards [eventually_exists_logb_size_le_pigeonhole hε] with n hphp m hnm
  obtain ⟨d, hd⟩ := hphp m hnm
  exact ⟨d.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc, by
    simpa only [Derivation.size_liftSubset] using hd⟩

private theorem tendsto_logb_minTreeSize_div_aux {f : ℕ → ℕ}
    (hlb : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (f n : ℝ))
    (hub : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (f n : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ))) :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [hlb (ε / 2) (half_pos hε), hub (ε / 2) (half_pos hε),
    Filter.eventually_ge_atTop 2] with n h1 h2 hn
  have hden_pos : 0 < (n : ℝ) * Real.logb 2 (n : ℝ) :=
    mul_pos (by positivity) (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n)))
  have hge := (le_div_iff₀ hden_pos).2 h1
  have hle := (div_le_iff₀ hden_pos).2 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotic tree-like resolution size of `PHP^m_n`**
[DantchevRiis2001][BeyersdorffGalesiLauria2010]: for any pigeon-count family `m : ℕ → ℕ` with
`∀ n, n < m n`, `log₂ ((minTreeSize (pigeonhole (m n) n)).toNat) / (n * log₂ n) → 1` as `n → ∞`
(where `minTreeSize (pigeonhole (m n) n)` is finite by `minTreeSize_ne_top_iff`). -/
theorem tendsto_logb_minTreeSize_div_pigeonhole {m : ℕ → ℕ} (hm : ∀ n, n < m n) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 ((minTreeSize (pigeonhole (m n) n)).toNat : ℝ) /
          ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  refine tendsto_logb_minTreeSize_div_aux (fun ε hε => ?_) (fun ε hε => ?_)
  · filter_upwards [eventually_logb_size_ge_pigeonhole hε] with n hlb
    obtain ⟨d₀, -⟩ := Derivation.exists_size_le_pow_pigeonhole (hm n)
    obtain ⟨d, hd⟩ := exists_derivation_size_eq_minTreeSize ⟨d₀⟩
    rw [← hd, ENat.toNat_natCast]
    exact hlb (m n) (hm n) d
  · filter_upwards [eventually_exists_logb_size_le_pigeonhole hε] with n hub
    obtain ⟨d, hd⟩ := hub (m n) (hm n)
    obtain ⟨d_min, hd_min⟩ := exists_derivation_size_eq_minTreeSize ⟨d⟩
    have hpos : 0 < (minTreeSize (pigeonhole (m n) n)).toNat := by
      rw [← hd_min, ENat.toNat_natCast]
      exact d_min.size_pos
    exact (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hpos)
      (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast (minTreeSize_le_size d)))).trans hd

/-- **Exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotic tree-like resolution size of `FPHP^m_n`**
[DantchevRiis2001][BeyersdorffGalesiLauria2010]: for any pigeon-count family `m : ℕ → ℕ` with
`∀ n, n < m n`,
`log₂ ((minTreeSize (functionalPigeonhole (m n) n)).toNat) / (n * log₂ n) → 1` as `n → ∞`
(where `minTreeSize (functionalPigeonhole (m n) n)` is finite by `minTreeSize_ne_top_iff`). -/
theorem tendsto_logb_minTreeSize_div_functionalPigeonhole {m : ℕ → ℕ} (hm : ∀ n, n < m n) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 ((minTreeSize (functionalPigeonhole (m n) n)).toNat : ℝ) /
          ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  simpa only [minTreeSize_functionalPigeonhole_eq] using tendsto_logb_minTreeSize_div_pigeonhole hm

end TightAsymptotics

end CNF

end Cslib.Logic.PL
