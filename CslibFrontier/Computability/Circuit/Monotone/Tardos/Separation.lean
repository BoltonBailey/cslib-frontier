/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import CslibFrontier.Computability.Circuit.Monotone.Tardos.Invariant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.MatrixPower
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# É. Tardos's exponential separation between monotone circuits and `P`

This module completes the polynomial-time Turing-machine implementation and monotone circuit
lower-bound bridge on top of
`CslibFrontier/Computability/Circuit/Monotone/Tardos/Invariant.lean`, proving É. Tardos's
exponential separation between `P` and monotone circuits [Tardos1988, pp. 141–142].

1. **Integer Frank–Wolfe decider (`tardosCoreDecider`):** given an `n × n` adjacency table for a
   simple graph `G` on `Fin n` and a threshold `k`, the solver tracks integer numerators `A_t`
   representing `X_t = (1 / (n * roundDenom n * triWeight t)) • A_t` across `fwSteps n`
   triangular-weighted Frank–Wolfe steps. Each step computes the `n` columns of
   `B_t ^ (2 ^ powerSteps n)` via `Cslib.IntTable.powerColumn` (since
   `2 ^ powerSteps n ≤ 384 * n ^ 7 + 1` is polynomially bounded in `n`), rounds via
   `roundIntMatrix`, and updates `A_{t+1} = A_t + (n * (t + 2)) • Q_t`. Every intermediate entry
   stays bounded by `n * roundDenom n * triWeight t`, keeping the iterate encoding size `O(n ^ 3)`
   and placing the decider in native multi-tape polynomial time. Adding Tardos's edge-count bonus
   `e₂(G) / (4 * n ^ 2)` turns the `< 1 / (2 * n ^ 2)` Frank–Wolfe approximation into a strictly
   monotone clique–coloring separator.
2. **Monotone language in `P \ mP/poly` (`tardosLang`):** at input lengths `m = n.choose 2`
   (`n ≥ 2`), `tardosLang` interprets a bit string `w : List Bool` as a simple graph on `Fin n`
   via the computable triangular edge indexing `j * (j - 1) / 2 + i` (`0 ≤ i < j < n`) and runs
   `tardosCoreDecider` at threshold `k = n.sqrt + 1`; at all other lengths it rejects. Every slice
   is monotone (`monotone_slice_tardosLang`), `tardosLang ∈ P encBits` (`tardosLang_mem_P`), and
   rewiring any monotone circuit for `tardosLang.slice (n.choose 2)` via `Circuit.mapInputs` into
   `Cslib.Circuits.Monotone.two_pow_lt_size_of_separates_sqrt` forces more than
   `2 ^ (n.sqrt.sqrt / 2)` gates for every `2 ^ 40 ≤ n` (`two_pow_lt_size_tardosLang`), hence
   `tardosLang ∉ MonotonePPoly` (`tardosLang_notMem_MonotonePPoly`).
3. **Graph-instance form (`tardos_monotone_clique_coloring_in_P`):** applying the same integer
   Frank–Wolfe decider to `Cslib.Complexity.CliqueInstance` yields a monotone language in
   `Cslib.Complexity.P Cslib.Complexity.encCliqueInstance` separating `k`-cliques from
   `(k - 1)`-colorable graphs.

## Main definitions

* `Cslib.Circuits.Monotone.Tardos.triEdgeIdx`: computable triangular edge index
  `j * (j - 1) / 2 + i` for unordered vertex pairs `i ≠ j`.
* `Cslib.Circuits.Monotone.Tardos.wordGraph`: simple graph on `Fin n` decoded from a bit string
  via `triEdgeIdx`.
* `Cslib.Circuits.Monotone.Tardos.tardosLang`: explicit monotone language over `Bool` separating
  `P encBits` from `MonotonePPoly` with `2 ^ (n.sqrt.sqrt / 2)` monotone circuit lower bounds.

## Main results

* `Cslib.Circuits.Monotone.Tardos.monotone_slice_tardosLang`: every length slice of `tardosLang`
  is monotone.
* `Cslib.Circuits.Monotone.Tardos.tardosLang_mem_P`: `(tardosLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Monotone.Tardos.tardosLang_of_isNClique`,
  `Cslib.Circuits.Monotone.Tardos.tardosLang_notMem_of_colorable`: clique–coloring separation of
  `tardosLang` on `n.choose 2`-bit words.
* `Cslib.Circuits.Monotone.Tardos.two_pow_lt_size_tardosLang`: exponential lower bound
  `2 ^ (n.sqrt.sqrt / 2) < C.size` for every monotone circuit computing
  `tardosLang.slice (n.choose 2)` (`2 ^ 40 ≤ n`).
* `Cslib.Circuits.Monotone.Tardos.tardosLang_notMem_MonotonePPoly`,
  `Cslib.Circuits.Monotone.Tardos.exists_monotone_in_P_exponential_size`: É. Tardos's exponential
  separation of monotone languages in `P` from monotone circuits (`MonotonePPoly`).
* `Cslib.Circuits.Monotone.Tardos.tardos_monotone_clique_coloring_in_P`: monotone polynomial-time
  clique–coloring separator in `Cslib.Complexity.P Cslib.Complexity.encCliqueInstance`.

## References

* [É. Tardos, *The Gap Between Monotone and Non-Monotone Circuit Complexity is Exponential*,
  Combinatorica 8(1), 1988, pp. 141–142][Tardos1988]
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*,
  Combinatorica 7(1), 1987, pp. 1–22][AlonBoppana1987]
-/

public section

namespace Cslib.Circuits.Monotone.Tardos

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone
open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix

/-! ### 1. Executable integer Frank–Wolfe solver -/

/-- Common positive denominator `n * roundDenom n * triWeight t` of the `t`-th Frank–Wolfe
integer numerator matrix. -/
private def fwDenom (n t : ℕ) : ℕ :=
  n * roundDenom n * triWeight t

private theorem fwDenom_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 0 < fwDenom n t :=
  Nat.mul_pos (Nat.mul_pos hn (roundDenom_pos hn)) (triWeight_pos t)

/-- Initial Frank–Wolfe integer numerator matrix `roundDenom n • I`, representing `(1 / n) • I`. -/
private def initTable (n : ℕ) : List (List ℤ) :=
  tabulateTable n n fun i j => if i = j then (roundDenom n : ℤ) else 0

/-- Scaled shifted gradient matrix `fwDenom n t • (penalizedGrad G X_t + shiftCoeff n • I)`. -/
private def shiftedGradTable (n : ℕ) (adj : List (List ℤ)) (t : ℕ) (A : List (List ℤ)) :
    List (List ℤ) :=
  let D : ℤ := (fwDenom n t : ℤ)
  tabulateTable n n fun i j =>
    if i = j then D * (1 + (shiftCoeff n : ℤ))
    else if rowEntry adj i j = 1 then D
    else D - 2 * (penaltyCoeff n : ℤ) * rowEntry A i j

/-- All `n` columns of `B ^ (2 ^ powerSteps n)`, computed via `Cslib.IntTable.powerColumn`. -/
private def powerCols (n : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun j => IntTable.powerColumn B (2 ^ powerSteps n) j

/-- Pre-slack integer rounding table matching `roundBaseInt P` when `cols` stores the columns of
`P`. -/
private def roundBaseTable (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  let trP : ℤ := ((List.range n).map fun i => rowEntry cols i i).sum
  tabulateTable n n fun i j =>
    ((roundScale n : ℤ) * rowEntry cols j i) / trP + if i = j then (n : ℤ) else 0

/-- Executable table version of `roundIntMatrix`, reading `P i j` as `rowEntry cols j i`. -/
private def roundTable (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  let base := roundBaseTable n cols
  let trBase : ℤ := ((List.range n).map fun i => rowEntry base i i).sum
  let slack : ℤ := (roundDenom n : ℤ) - trBase
  tabulateTable n n fun i j =>
    rowEntry base i j + if i = 0 ∧ j = 0 then slack else 0

/-- One triangular-weighted integer Frank–Wolfe step `(t, A_t) ↦ (t + 1, A_{t+1})`. -/
private def fwStep (par : ℕ × List (List ℤ)) (st : ℕ × List (List ℤ)) : ℕ × List (List ℤ) :=
  let n := par.1
  let adj := par.2
  let t := st.1
  let A := st.2
  let Q := roundTable n (powerCols n (shiftedGradTable n adj t A))
  let w : ℤ := ((n * (t + 2) : ℕ) : ℤ)
  (t + 1, tabulateTable n n fun i j => rowEntry A i j + w * rowEntry Q i j)

/-- Final integer numerator table after `fwSteps n` Frank–Wolfe iterations. -/
private def fwFinalTable (n : ℕ) (adj : List (List ℤ)) : List (List ℤ) :=
  ((fwStep (n, adj))^[fwSteps n] (0, initTable n)).2

/-- Sum of all entries in the top-left `n × n` block of an integer table. -/
private def tableSum (n : ℕ) (A : List (List ℤ)) : ℤ :=
  ((List.range n).map fun i => ((List.range n).map fun j => rowEntry A i j).sum).sum

/-- Sum of squared off-diagonal non-edge entries of `A` relative to a `0/1` adjacency table. -/
private def nonEdgeSqSum (n : ℕ) (adj A : List (List ℤ)) : ℤ :=
  ((List.range n).map fun i =>
    ((List.range n).map fun j =>
      if i = j then 0
      else if rowEntry adj i j = 0 then rowEntry A i j * rowEntry A i j
      else 0).sum).sum

/-- Core monotone clique–coloring decider on an `n × n` `0/1` adjacency table `adj` and threshold
`k`: runs `fwSteps n` integer Frank–Wolfe steps, adds Tardos's edge-count bonus `e₂(G) / (4 n²)`,
and compares against `k - 1 / 2` in exact integer arithmetic. -/
private def tardosCoreDecider (n k : ℕ) (adj : List (List ℤ)) : Bool :=
  if k = 0 then true
  else if n < k then false
  else
    let A := fwFinalTable n adj
    let D : ℤ := (fwDenom n (fwSteps n) : ℤ)
    let sumAll := tableSum n A
    let sumNonEdgeSq := nonEdgeSqSum n adj A
    let e2 := tableSum n adj
    let lhs : ℤ :=
      4 * (n : ℤ) ^ 2 * (D * sumAll - (penaltyCoeff n : ℤ) * sumNonEdgeSq) + e2 * D ^ 2
    let rhs : ℤ := (2 * (k : ℤ) - 1) * (2 * (n : ℤ) ^ 2 * D ^ 2)
    decide (rhs ≤ lhs)

/-! ### 2. Exact correspondence with `Tardos.Invariant` -/

/-- A `0/1` table `adj` represents a simple graph `G` on `Fin n`. -/
private def RepresentsGraph (n : ℕ) (adj : List (List ℤ)) (G : SimpleGraph (Fin n)) : Prop :=
  IsTableShape n n adj ∧
    ∀ i j : Fin n,
      (G.Adj i j → rowEntry adj i.val j.val = 1) ∧
      (¬ G.Adj i j → rowEntry adj i.val j.val = 0)

/-- Extract the `Fin n × Fin n` integer matrix stored in a row table. -/
private def matOfTable (n : ℕ) (A : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => rowEntry A i.val j.val

/-- Real spectraplex matrix `(1 / fwDenom n t) • matOfTable n A`. -/
private noncomputable def realMat (n t : ℕ) (A : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (fwDenom n t : ℝ)) • (matOfTable n A).map (Int.cast : ℤ → ℝ)

private theorem matOfTable_shiftedGrad {n t : ℕ} (G : SimpleGraph (Fin n))
    {adj A : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    (matOfTable n (shiftedGradTable n adj t A)).map (Int.cast : ℤ → ℝ) =
      (fwDenom n t : ℝ) •
        (penalizedGrad G (realMat n t A) +
          (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext i j
  simp only [Matrix.map_apply, matOfTable, Matrix.of_apply, shiftedGradTable,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [penalizedGrad_apply_diag]
  · simp only [Fin.val_ne_of_ne hij, hij, ↓reduceIte, mul_zero, add_zero]
    by_cases he : G.Adj i j
    · simp [(hadj.2 i j).1 he, penalizedGrad_apply_adj G _ he]
    · simp only [(hadj.2 i j).2 he, zero_ne_one, ↓reduceIte,
        penalizedGrad_apply_nonEdge G _ hij he, realMat, Matrix.smul_apply, Matrix.map_apply,
        matOfTable, Matrix.of_apply, smul_eq_mul]
      push_cast
      field_simp [(Nat.cast_pos.mpr (fwDenom_pos (Nat.pos_of_ne_zero fun h =>
        Fin.elim0 (h ▸ i)) t)).ne']

private theorem roundTable_spec {n : ℕ} (hn : 1 ≤ n) {B : List (List ℤ)}
    (hB : IsTableShape n n B) :
    matOfTable n (roundTable n (powerCols n B)) =
      roundIntMatrix hn (matOfTable n B ^ (2 ^ powerSteps n)) := by
  set P : Matrix (Fin n) (Fin n) ℤ := matOfTable n B ^ (2 ^ powerSteps n)
  have hcol (i j : Fin n) : rowEntry (powerCols n B) j.val i.val = P i j := by
    simp only [powerCols, rowEntry, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    rw [show B = List.ofFn fun r : Fin n => List.ofFn (matOfTable n B r) from
        (congrArg RowTable.rows (RowTable.ofMatrix_toMatrix (T := ⟨n, n, B⟩) hB)).symm,
      IntTable.powerColumn_ofFn (matOfTable n B) (2 ^ powerSteps n) j]
    simp [P]
  have htrP : ((List.range n).map fun i => rowEntry (powerCols n B) i i).sum = P.trace :=
    (List.sum_map_range n _).trans (Finset.sum_congr rfl fun i _ => hcol i i)
  have hbase (i j : Fin n) :
      rowEntry (roundBaseTable n (powerCols n B)) i.val j.val = roundBaseInt P i j := by
    simp only [roundBaseTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, roundBaseInt,
      Matrix.of_apply, htrP, hcol i j, Fin.ext_iff]
  have htrBase :
      ((List.range n).map fun i => rowEntry (roundBaseTable n (powerCols n B)) i i).sum =
        (roundBaseInt P).trace :=
    (List.sum_map_range n _).trans (Finset.sum_congr rfl fun i _ => hbase i i)
  ext i j
  simp only [matOfTable, Matrix.of_apply, roundTable, roundIntMatrix,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, hbase i j, htrBase, Fin.ext_iff]

/-- One-step correspondence between `fwStep` and `rounded_power_lmo_gap` in `Tardos/Invariant`. -/
private theorem fwStep_spec {n t : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj A : List (List ℤ)} (hadj : RepresentsGraph n adj G)
    (hspec : IsSpectraplex (realMat n t A)) :
    let st' := fwStep (n, adj) (t, A)
    let Q := roundTable n (powerCols n (shiftedGradTable n adj t A))
    ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      IsSpectraplex Y ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G (realMat n t A)) Z -
          matInner (penalizedGrad G (realMat n t A)) Y ≤ 1 / (4 * (n : ℝ) ^ 2)) ∧
      (∀ i < n, ∀ j < n, |rowEntry Q i j| ≤ (roundDenom n : ℤ)) ∧
      realMat n (t + 1) st'.2 =
        ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • realMat n t A +
          (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y := by
  let B := shiftedGradTable n adj t A
  set P : Matrix (Fin n) (Fin n) ℤ := matOfTable n B ^ (2 ^ powerSteps n)
  obtain ⟨_, hY_spec, hgap, hQ_bound⟩ := rounded_power_lmo_gap hn G hspec
    (pow_pos (Nat.cast_pos.mpr (fwDenom_pos hn t)) _)
    (by
      rw [show P.map (Int.cast : ℤ → ℝ) =
          ((matOfTable n B).map (Int.cast : ℤ → ℝ)) ^ (2 ^ powerSteps n) from
        map_pow (RingHom.mapMatrix (Int.castRingHom ℝ)) (matOfTable n B) (2 ^ powerSteps n),
        matOfTable_shiftedGrad G hadj, smul_pow])
  have hQentry (i j : Fin n) :
      rowEntry (roundTable n (powerCols n B)) i.val j.val = roundIntMatrix hn P i j :=
    congrFun (congrFun (roundTable_spec hn (isTableShape_tabulateTable n n _)) i) j
  refine ⟨(1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map Int.cast, hY_spec, hgap,
    fun i hi j hj => hQentry ⟨i, hi⟩ ⟨j, hj⟩ ▸ hQ_bound ⟨i, hi⟩ ⟨j, hj⟩, ?_⟩
  ext i j
  simp only [realMat, fwStep, matOfTable, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.of_apply, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, smul_eq_mul,
    fwDenom, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [hQentry i j]
  field_simp [(Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr (roundDenom_pos hn)).ne',
    (Nat.cast_pos.mpr (triWeight_pos t)).ne', (Nat.cast_pos.mpr (triWeight_pos (t + 1))).ne']

private theorem realMat_initTable {n : ℕ} (hn : 1 ≤ n) :
    realMat n 0 (initTable n) = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [realMat, matOfTable, initTable, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.one_apply, smul_eq_mul, Fin.ext_iff,
    fwDenom, triWeight]
  split_ifs
  · push_cast
    field_simp [(Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr (roundDenom_pos hn)).ne']
  · simp

/-- Inductive invariant on the `t`-th iterate `(fwStep (n, adj))^[t] (0, initTable n)`:
index tracking, shape, spectraplex membership, and entry bound `≤ fwDenom n t`. -/
private theorem fwIter_invariant {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) (t : ℕ) :
    let st := (fwStep (n, adj))^[t] (0, initTable n)
    st.1 = t ∧ IsTableShape n n st.2 ∧ IsSpectraplex (realMat n t st.2) ∧
      (∀ i < n, ∀ j < n, |rowEntry st.2 i j| ≤ (fwDenom n t : ℤ)) := by
  induction t with
  | zero =>
    refine ⟨rfl, isTableShape_tabulateTable n n _,
      realMat_initTable hn ▸ isSpectraplex_inv_smul_one hn, fun i hi j hj => ?_⟩
    simp only [Function.iterate_zero, id_eq, initTable, rowEntry_tabulateTable_of_lt _ hi hj,
      fwDenom, triWeight]
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by simpa using Nat.le_mul_of_pos_left (roundDenom n) hn :
        roundDenom n ≤ n * roundDenom n * 1)
    · simp only [abs_zero]
      exact Nat.cast_nonneg _
  | succ t ih =>
    rcases ih with ⟨ht1, _, hspec, hbound⟩
    set st := (fwStep (n, adj))^[t] (0, initTable n)
    have hsucc : (fwStep (n, adj))^[t + 1] (0, initTable n) = fwStep (n, adj) (t, st.2) :=
      (Function.iterate_succ_apply' _ t _).trans (congrArg (fwStep (n, adj)) (Prod.ext ht1 rfl))
    obtain ⟨Y, hY_spec, _, hQ_bound, hnext_mat⟩ := fwStep_spec hn G hadj hspec
    have hS1_pos : (0 : ℝ) < triWeight (t + 1) := Nat.cast_pos.mpr (triWeight_pos (t + 1))
    have hS1_eq : (triWeight (t + 1) : ℝ) = (triWeight t : ℝ) + ((t + 2 : ℕ) : ℝ) := by
      exact_mod_cast triWeight_succ t
    refine ⟨by simp [hsucc, fwStep], by simp [hsucc, fwStep, isTableShape_tabulateTable], ?_,
      fun i hi j hj => ?_⟩
    · rw [hsucc, hnext_mat, show (triWeight t : ℝ) / (triWeight (t + 1) : ℝ) =
        1 - ((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ) by
      field_simp [hS1_pos.ne']
      linarith]
      exact isSpectraplex_convex_comb hspec hY_spec (by positivity)
        ((div_le_one hS1_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (triWeight t)]))
    · rw [hsucc]
      simp only [fwStep, rowEntry_tabulateTable_of_lt _ hi hj]
      have hD_succ : (fwDenom n (t + 1) : ℤ) =
          (fwDenom n t : ℤ) + ((n * (t + 2) : ℕ) : ℤ) * (roundDenom n : ℤ) := by
        simp only [fwDenom, triWeight_succ]
        push_cast
        ring
      have htri := abs_add_le (rowEntry st.2 i j) (((n * (t + 2) : ℕ) : ℤ) *
        rowEntry (roundTable n (powerCols n (shiftedGradTable n adj t st.2))) i j)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (n * (t + 2)))] at htri
      linarith [hbound i hi j hj,
        mul_le_mul_of_nonneg_left (hQ_bound i hi j hj) (Nat.cast_nonneg (α := ℤ) (n * (t + 2)))]

/-- Frank–Wolfe convergence for `fwFinalTable`: the final real iterate `X_T` lies in the
spectraplex and satisfies
`penalizedTheta G - 1 / (2 * n ^ 2) < penalizedObj G X_T ≤ penalizedTheta G`. -/
private theorem fwFinalTable_spec {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    let X := realMat n (fwSteps n) (fwFinalTable n adj)
    IsSpectraplex X ∧
      penalizedTheta G - 1 / (2 * (n : ℝ) ^ 2) < penalizedObj G X ∧
      penalizedObj G X ≤ penalizedTheta G := by
  obtain ⟨hXT_spec, hgap⟩ := frankWolfe_gap_lt hn G
    (fun t => realMat n t ((fwStep (n, adj))^[t] (0, initTable n)).2) (realMat_initTable hn)
    fun t _ => by
      obtain ⟨ht1, _, hspec, _⟩ := fwIter_invariant hn G hadj t
      obtain ⟨Y, hY_spec, hgap, _, hnext_mat⟩ := fwStep_spec hn G hadj hspec
      have hst : (fwStep (n, adj))^[t] (0, initTable n) =
          (t, ((fwStep (n, adj))^[t] (0, initTable n)).2) := Prod.ext ht1 rfl
      exact ⟨Y, hY_spec, hgap, by
        rw [Function.iterate_succ_apply', hst]
        exact hnext_mat⟩
  exact ⟨hXT_spec, by simpa only [fwFinalTable] using sub_lt_comm.mp hgap,
    penalizedObj_le_penalizedTheta G hXT_spec⟩

/-! ### 3. Monotonicity and clique–coloring separation of `tardosCoreDecider` -/

/-- Exact real value of Tardos's regularized score: `penalizedObj G X_T + e₂(G) / (4 * n ^ 2)`. -/
private noncomputable def tardosScore {n : ℕ} (G : SimpleGraph (Fin n)) (adj : List (List ℤ)) :
    ℝ :=
  open scoped Classical in
  penalizedObj G (realMat n (fwSteps n) (fwFinalTable n adj)) +
    ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) / (4 * (n : ℝ) ^ 2)

private theorem tardosCoreDecider_eq_true_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    tardosCoreDecider n k adj = true ↔ (k : ℝ) - 1 / 2 ≤ tardosScore G adj := by
  classical
  have hn : 1 ≤ n := hk1.trans hkn
  set A := fwFinalTable n adj
  set D : ℤ := (fwDenom n (fwSteps n) : ℤ)
  have hDpos : (0 : ℝ) < (D : ℝ) :=
    Int.cast_pos.mpr (Int.natCast_pos.mpr (fwDenom_pos hn (fwSteps n)))
  have hnonEdge : (nonEdgeSqSum n adj A : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ ¬ G.Adj i j then (rowEntry A i.val j.val : ℝ) ^ 2 else 0 := by
    simp only [nonEdgeSqSum, List.sum_map_range, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases he : G.Adj i j <;> simp [hij, Fin.val_ne_of_ne hij, he, (hadj.2 i j).1,
        (hadj.2 i j).2, sq]
  have he2 : (tableSum n adj : ℝ) =
      ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) := by
    simp only [tableSum, List.sum_map_range, Int.cast_sum, Finset.card_filter,
      Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : G.Adj i j <;> simp [he, (hadj.2 i j).1, (hadj.2 i j).2]
  have hobj : penalizedObj G (realMat n (fwSteps n) A) =
      (tableSum n A : ℝ) / (D : ℝ) -
        (penaltyCoeff n : ℝ) * (nonEdgeSqSum n adj A : ℝ) / (D : ℝ) ^ 2 := by
    rw [penalizedObj_eq G, hnonEdge]
    simp only [tableSum, List.sum_map_range, Int.cast_sum, realMat, matOfTable, Matrix.smul_apply,
      Matrix.map_apply, Matrix.of_apply, smul_eq_mul, mul_pow, inv_pow,
      show (fwDenom n (fwSteps n) : ℝ) = (D : ℝ) by simp [D], ← mul_ite_zero, ← Finset.mul_sum,
      div_eq_inv_mul]
    ring
  simp only [tardosCoreDecider, show k ≠ 0 by omega, show ¬ n < k by omega, ↓reduceIte,
    decide_eq_true_eq]
  rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 by positivity),
    show (4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) * ((k : ℝ) - 1 / 2) =
      (2 * (k : ℝ) - 1) * (2 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) by ring,
    show (4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) * tardosScore G adj =
      4 * (n : ℝ) ^ 2 * ((D : ℝ) * (tableSum n A : ℝ) -
        (penaltyCoeff n : ℝ) * (nonEdgeSqSum n adj A : ℝ)) +
        (tableSum n adj : ℝ) * (D : ℝ) ^ 2 by
      dsimp only [tardosScore]
      rw [hobj, ← he2]
      field_simp [(Nat.cast_pos.mpr hn).ne', hDpos.ne']]
  dsimp only [A, D]
  exact_mod_cast Iff.rfl

private theorem tardosCoreDecider_mono {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {adj₁ adj₂ : List (List ℤ)}
    (h₁ : RepresentsGraph n adj₁ G₁) (h₂ : RepresentsGraph n adj₂ G₂)
    (hle : G₁ ≤ G₂) (hacc : tardosCoreDecider n k adj₁ = true) :
    tardosCoreDecider n k adj₂ = true := by
  classical
  by_cases hk0 : k = 0
  · simp [tardosCoreDecider, hk0]
  by_cases hkn : n < k
  · simp [tardosCoreDecider, hk0, hkn] at hacc
  by_cases hEq : G₁ = G₂
  · subst hEq
    rwa [← eq_of_isTableShape_of_rowEntry_eq h₁.1 h₂.1 fun i hi j hj => by
      by_cases he : G₁.Adj ⟨i, hi⟩ ⟨j, hj⟩
      · rw [(h₁.2 ⟨i, hi⟩ ⟨j, hj⟩).1 he, (h₂.2 ⟨i, hi⟩ ⟨j, hj⟩).1 he]
      · rw [(h₁.2 ⟨i, hi⟩ ⟨j, hj⟩).2 he, (h₂.2 ⟨i, hi⟩ ⟨j, hj⟩).2 he]]
  · have hn : 1 ≤ n := by omega
    rw [tardosCoreDecider_eq_true_iff (by omega) (by omega) G₁ h₁] at hacc
    rw [tardosCoreDecider_eq_true_iff (by omega) (by omega) G₂ h₂]
    obtain ⟨_, _, hobj1_le⟩ := fwFinalTable_spec hn G₁ h₁
    obtain ⟨_, hobj2_gt, _⟩ := fwFinalTable_spec hn G₂ h₂
    obtain ⟨u, v, huv2, huv1⟩ : ∃ u v : Fin n, G₂.Adj u v ∧ ¬ G₁.Adj u v := by
      by_contra hall
      push Not at hall
      exact hEq (le_antisymm hle hall)
    set E₁ := Finset.univ.filter fun p : Fin n × Fin n => G₁.Adj p.1 p.2
    set E₂ := Finset.univ.filter fun p : Fin n × Fin n => G₂.Adj p.1 p.2
    have hE_diff : E₁.card + 2 ≤ E₂.card := by
      have hsub : E₁ ⊆ E₂ := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hp).2⟩
      have h1 : 2 ≤ (E₂ \ E₁).card :=
        (Finset.card_pair (a := (u, v)) (b := (v, u)) fun h => huv2.ne (Prod.mk.inj h).1) ▸
          Finset.card_le_card (by
            simp [E₁, E₂, Finset.insert_subset_iff, huv2, huv2.symm, huv1, mt G₁.adj_symm])
      finset_card
    have hbonus : (E₁.card : ℝ) / (4 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) ≤
        (E₂.card : ℝ) / (4 * (n : ℝ) ^ 2) :=
      (show (E₁.card : ℝ) / (4 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) =
          ((E₁.card : ℝ) + 2) / (4 * (n : ℝ) ^ 2) by
        field_simp [(Nat.cast_pos.mpr hn).ne']
        ring) ▸
        div_le_div_of_nonneg_right (by exact_mod_cast hE_diff) (by positivity)
    dsimp only [tardosScore] at hacc ⊢
    linarith [penalizedTheta_mono hle]

private theorem tardosCoreDecider_of_isNClique {n k : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G)
    {S : Finset (Fin n)} (hS : G.IsNClique k S) :
    tardosCoreDecider n k adj = true := by
  classical
  by_cases hk0 : k = 0
  · simp [tardosCoreDecider, hk0]
  have hkn : k ≤ n := hS.card_eq ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hn : 1 ≤ n := by omega
  rw [tardosCoreDecider_eq_true_iff (by omega) hkn G hadj]
  obtain ⟨_, hobj_gt, _⟩ := fwFinalTable_spec hn G hadj
  have h12 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by cast_nlinarith)
  dsimp only [tardosScore]
  linarith [clique_le_penalizedTheta ⟨S, hS⟩,
    show (0 : ℝ) ≤ ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) /
      (4 * (n : ℝ) ^ 2) by positivity]

private theorem tardosCoreDecider_eq_false_of_colorable {n k : ℕ} (hk1 : 1 ≤ k)
    {G : SimpleGraph (Fin n)} {adj : List (List ℤ)}
    (hadj : RepresentsGraph n adj G) (hcol : G.Colorable (k - 1)) :
    tardosCoreDecider n k adj = false := by
  classical
  by_cases hkn : n < k
  · simp [tardosCoreDecider, show k ≠ 0 by omega, hkn]
  have hn : 1 ≤ n := by omega
  rw [Bool.eq_false_iff]
  intro hacc
  rw [tardosCoreDecider_eq_true_iff hk1 (by omega) G hadj] at hacc
  obtain ⟨_, _, hobj_le⟩ := fwFinalTable_spec hn G hadj
  have hE_le : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤ n ^ 2 :=
    (Finset.card_filter_le _ _).trans_eq (by simp [sq])
  have hbonus_le :
      ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) /
        (4 * (n : ℝ) ^ 2) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by cast_linarith)
  dsimp only [tardosScore] at hacc
  linarith [show penalizedTheta G ≤ (k : ℝ) - 1 + 1 / 16 by
    simpa [Nat.cast_sub hk1] using penalizedTheta_le_colorable hcol]

/-! ### 4. Native multi-tape `PolyTime` certificates for `tardosCoreDecider` -/

private theorem two_pow_powerSteps_le (n : ℕ) : 2 ^ powerSteps n ≤ 384 * n ^ 7 + 1 := by
  unfold powerSteps
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hm : 1 < 192 * n ^ 7 := by
      have := Nat.one_le_pow 7 n hn
      omega
    have hlt := Nat.pow_pred_clog_lt_self 2 hm
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 (192 * n ^ 7) = 2 * 2 ^ (Nat.clog 2 (192 * n ^ 7) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.clog_pos (by decide) hm)]
    rw [hpow]
    omega

@[fun_prop]
private theorem computableInPolyTime_two_pow_powerSteps {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => 2 ^ powerSteps (n x)) encIn encUnary := by
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn
  exact ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.binary_clog_two.comp
      (by polytime : ComputableInPolyTime (fun x => 192 * (n x) ^ 7) encIn encNat)))
    (by polytime) fun x => two_pow_powerSteps_le (n x)

@[fun_prop]
private theorem computableInPolyTime_fwDenom_int {α : Type} {encIn : α ↪ List Bool}
    {n t : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => (fwDenom (n x) (t x) : ℤ)) encIn encIntBin := by
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn
  have htB := ComputableInPolyTime.unary_to_binary.comp ht
  exact ComputableInPolyTime.intBin_natCast.comp
    (by polytime [fwDenom, roundDenom, roundScale, triWeight])

@[fun_prop]
private theorem computableInPolyTime_shiftedGradTable {α : Type} {encIn : α ↪ List Bool}
    {n t : α → ℕ} {adj A : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hadj : ComputableInPolyTime adj encIn encIntTable)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => shiftedGradTable (n x) (adj x) (t x) (A x))
      encIn encIntTable := by
  refine computableInPolyTime_tabulateTable hn hn ?_
  have hnB := ComputableInPolyTime.unary_to_binary.comp
    (hn.comp (encTableIndex_ctx_polyTime encIn .id'))
  have := ComputableInPolyTime.intBin_natCast.comp
    (by polytime [shiftCoeff] :
      ComputableInPolyTime (fun q : TableIndex α => shiftCoeff (n q.ctx)) _ encNat)
  have := ComputableInPolyTime.intBin_natCast.comp
    (by polytime [penaltyCoeff] :
      ComputableInPolyTime (fun q : TableIndex α => penaltyCoeff (n q.ctx)) _ encNat)
  polytime

@[fun_prop]
private theorem computableInPolyTime_powerCols {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hB : ComputableInPolyTime B encIn encIntTable) :
    ComputableInPolyTime (fun x => powerCols (n x) (B x)) encIn encIntTable :=
  ComputableInPolyTime.mapWithInput (by polytime) <|
    IntTable.computableInPolyTime_powerColumn (hB.comp (by polytime))
      (computableInPolyTime_two_pow_powerSteps (hn.comp (by polytime))) (by polytime)

@[fun_prop]
private theorem computableInPolyTime_roundBaseTable {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {cols : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encIntTable) :
    ComputableInPolyTime (fun x => roundBaseTable (n x) (cols x)) encIn encIntTable := by
  have htrP : ComputableInPolyTime
      (fun x => ((List.range (n x)).map fun i => rowEntry (cols x) i i).sum) encIn encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  refine computableInPolyTime_tabulateTable hn hn ?_
  have hnB := ComputableInPolyTime.unary_to_binary.comp
    (hn.comp (encTableIndex_ctx_polyTime encIn .id'))
  have := ComputableInPolyTime.intBin_natCast.comp
    (by polytime [roundScale] :
      ComputableInPolyTime (fun q : TableIndex α => roundScale (n q.ctx)) _ encNat)
  have := htrP.comp (encTableIndex_ctx_polyTime encIn .id')
  polytime

@[fun_prop]
private theorem computableInPolyTime_roundDenom_int {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => (roundDenom (n x) : ℤ)) encIn encIntBin := by
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn
  exact ComputableInPolyTime.intBin_natCast.comp (by polytime [roundDenom, roundScale])

@[fun_prop]
private theorem computableInPolyTime_roundTable {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {cols : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encIntTable) :
    ComputableInPolyTime (fun x => roundTable (n x) (cols x)) encIn encIntTable := by
  have hbase := computableInPolyTime_roundBaseTable hn hcols
  have htrBase : ComputableInPolyTime
      (fun x => ((List.range (n x)).map fun i => rowEntry (roundBaseTable (n x) (cols x)) i i).sum)
      encIn encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  refine computableInPolyTime_tabulateTable hn hn ?_
  have := htrBase.comp (encTableIndex_ctx_polyTime encIn .id')
  have := hbase.comp (encTableIndex_ctx_polyTime encIn .id')
  polytime

private theorem computableInPolyTime_fwStep :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × (ℕ × List (List ℤ)) => fwStep p.1 p.2)
      (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable))
      (encProd encUnary encIntTable) := by
  unfold fwStep
  refine (by polytime :
      ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × (ℕ × List (List ℤ)) => p.2.1 + 1)
        _ encUnary).prod
    (computableInPolyTime_tabulateTable (by polytime) (by polytime) ?_)
  have hw : ComputableInPolyTime
      (fun q : TableIndex ((ℕ × List (List ℤ)) × (ℕ × List (List ℤ))) =>
        ((q.ctx.1.1 * (q.ctx.2.1 + 2) : ℕ) : ℤ))
      (encTableIndex (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable)))
      encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (by polytime)
  polytime

private theorem length_encIntTable_le {n B : ℕ} {A : List (List ℤ)}
    (hshape : IsTableShape n n A) (hbound : ∀ i < n, ∀ j < n, (rowEntry A i j).natAbs.size ≤ B) :
    (encIntTable A).length ≤ n * (2 * (n * (2 * (B + 1) + 1)) + 1) := by
  refine length_encList_le (encList encIntBin) A (b := n * (2 * (B + 1) + 1)) (fun row hrow => ?_)
    |>.trans (by rw [hshape.1])
  refine length_encList_le encIntBin row (b := B + 1) (fun z hz => ?_)
    |>.trans (by rw [hshape.2 row hrow])
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
  rw [length_encIntBin]
  exact Nat.add_le_add_right (hbound i (hshape.1 ▸ hi) j (hshape.2 row hrow ▸ hj)) 1

@[fun_prop]
private theorem computableInPolyTime_tableSum {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {A : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => tableSum (n x) (A x)) encIn encIntBin :=
  ComputableInPolyTime.intBin_sum.comp <| ComputableInPolyTime.mapWithInput (by polytime) <|
    ComputableInPolyTime.intBin_sum.comp <|
      ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

@[fun_prop]
private theorem computableInPolyTime_nonEdgeSqSum {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {adj A : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hadj : ComputableInPolyTime adj encIn encIntTable)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => nonEdgeSqSum (n x) (adj x) (A x)) encIn encIntBin :=
  ComputableInPolyTime.intBin_sum.comp <| ComputableInPolyTime.mapWithInput (by polytime) <|
    ComputableInPolyTime.intBin_sum.comp <|
      ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

private theorem size_fwDenom_le (n t : ℕ) (ht : t ≤ fwSteps n) :
    (fwDenom n t).size ≤ 24 * n + 41 := by
  refine Nat.size_le.mpr ?_
  have hnp (k : ℕ) : n ^ k ≤ 2 ^ (k * n) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (by rw [← pow_mul, mul_comm])
  have h1 : roundDenom n ≤ 2 ^ (9 * n + 9) := by
    have h9 := hnp 9
    have h2 : n ^ 2 ≤ 2 ^ (9 * n) := (hnp 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [roundDenom, roundScale, pow_add]
    omega
  have h2 : triWeight t ≤ 2 ^ (12 * n + 20) := by
    have h6 := hnp 6
    have ht2 : t + 2 ≤ 2 ^ (6 * n + 10) := by
      have : 1 ≤ 2 ^ (6 * n) := Nat.one_le_two_pow
      simp only [fwSteps, pow_add] at ht ⊢
      omega
    exact ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul (by omega : t + 1 ≤ t + 2) le_rfl)).trans <|
      (Nat.mul_le_mul ht2 ht2).trans_eq
        (by rw [← pow_add, show 6 * n + 10 + (6 * n + 10) = 12 * n + 20 by omega])
  exact ((Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le h1) h2).trans_eq
    (by rw [← pow_add, ← pow_add])).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Uniform `PolyTime` certificate for `tardosCoreDecider` whenever every input's adjacency table
represents a simple graph on `Fin (n x)`. -/
private theorem computableInPolyTime_tardosCoreDecider {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} {adj : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (hadj : ComputableInPolyTime adj encIn encIntTable)
    (hrep : ∀ x, 1 ≤ n x → ∃ G : SimpleGraph (Fin (n x)), RepresentsGraph (n x) (adj x) G) :
    ComputableInPolyTime (fun x => tardosCoreDecider (n x) (k x) (adj x)) encIn encBool := by
  have hfw : ComputableInPolyTime (fun x => fwFinalTable (n x) (adj x)) encIn encIntTable :=
    (ComputableInPolyTime.snd encUnary encIntTable).comp <|
      ComputableInPolyTime.iterateWith (encPar := encProd encUnary encIntTable)
        (encState := encProd encUnary encIntTable)
        (hn.prod hadj) (by polytime [fwSteps])
        ((ComputableInPolyTime.const 0).prod
          (computableInPolyTime_tabulateTable hn hn (by polytime)))
        computableInPolyTime_fwStep
        (bound := fun x =>
          2 * (fwSteps (n x) + 1) + 2 * (n x * (2 * (n x * (2 * (24 * n x + 42) + 1)) + 1)) + 2)
        (by unfold fwSteps; growth_poly [hn.polyBounded]) fun x i hi => by
          rcases Nat.eq_zero_or_pos (n x) with hn0 | hn1
          · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (by simpa [fwSteps, hn0] using hi)
            simp [initTable, tabulateTable, encProd, encList, fwSteps, hn0]
          · obtain ⟨G, hG⟩ := hrep x hn1
            obtain ⟨ht1, hshape, _, hbound⟩ := fwIter_invariant hn1 G hG i
            have htab_le := length_encIntTable_le hshape fun r hr c hc =>
              (Nat.size_le_size (Int.ofNat_le.mp (Int.natCast_natAbs _ ▸ hbound r hr c hc))).trans
                (size_fwDenom_le (n x) i hi)
            rw [show 24 * n x + 41 + 1 = 24 * n x + 42 by omega] at htab_le
            rw [length_encProd, show (encUnary _).length = _ from List.length_replicate, ht1]
            omega
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn
  have hD := computableInPolyTime_fwDenom_int hn
    (by polytime [fwSteps] : ComputableInPolyTime (fun x => fwSteps (n x)) encIn encUnary)
  have hpen := ComputableInPolyTime.intBin_natCast.comp
    (by polytime [penaltyCoeff] : ComputableInPolyTime (fun x => penaltyCoeff (n x)) encIn encNat)
  have hnZ := ComputableInPolyTime.intBin_natCast_unary.comp hn
  have hkZ := ComputableInPolyTime.intBin_natCast.comp hk
  polytime [tardosCoreDecider]

/-! ### 5. Explicit monotone language in `P encBits \ MonotonePPoly` -/

/-- Computable triangular edge index for an unordered pair of distinct vertices:
`j * (j - 1) / 2 + i` when `i < j`, symmetric in `(i, j)`. -/
@[expose] def triEdgeIdx (i j : ℕ) : ℕ :=
  if i < j then j * (j - 1) / 2 + i
  else if j < i then i * (i - 1) / 2 + j
  else 0

private theorem triEdgeIdx_comm (i j : ℕ) : triEdgeIdx i j = triEdgeIdx j i := by
  unfold triEdgeIdx
  split_ifs <;> omega

private theorem tri_lt_of_lt {a b d : ℕ} (hab : a < b) (hbd : b < d) :
    b * (b - 1) / 2 + a < d * (d - 1) / 2 := by
  have he1 := (Nat.even_mul_pred_self b).two_dvd
  have he2 := (Nat.even_mul_pred_self d).two_dvd
  have h1 : b * (b - 1) + 2 * a < b * (b + 1) := by
    cases b with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have h2 : b * (b + 1) ≤ d * (d - 1) := mul_comm d (d - 1) ▸ Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem triEdgeIdx_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    triEdgeIdx i j < n.choose 2 := by
  rw [Nat.choose_two_right]
  unfold triEdgeIdx
  split_ifs with h1 h2
  · exact tri_lt_of_lt h1 hj
  · exact tri_lt_of_lt h2 hi
  · omega

private theorem triEdgeIdx_injective {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : triEdgeIdx i₁ j₁ = triEdgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [triEdgeIdx, h1, h2, ↓reduceIte] at heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd heq (lt_of_lt_of_le (tri_lt_of_lt h1 hlt) (Nat.le_add_right _ _)).ne
  · omega
  · exact absurd heq.symm (lt_of_lt_of_le (tri_lt_of_lt h2 hgt) (Nat.le_add_right _ _)).ne

/-- Bijection between unordered distinct vertex pairs `Edge n` and `Fin (n.choose 2)` via
`triEdgeIdx`. -/
private noncomputable def triEdgeEquiv (n : ℕ) : Edge n ≃ Fin (n.choose 2) :=
  Equiv.ofBijective
    (fun e =>
      ⟨e.val.lift ⟨fun u v => triEdgeIdx u.val v.val, fun u v => triEdgeIdx_comm u.val v.val⟩, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | mk u v =>
          have hne : u.val ≠ v.val := fun h => he (by simp [Fin.ext h])
          exact triEdgeIdx_lt u.isLt v.isLt hne⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun e₁ e₂ heq => by
          rcases e₁ with ⟨e₁, he₁⟩
          rcases e₂ with ⟨e₂, he₂⟩
          induction e₁ using Sym2.ind with
          | mk u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | mk u₂ v₂ =>
              have hval : triEdgeIdx u₁.val v₁.val = triEdgeIdx u₂.val v₂.val :=
                congrArg Fin.val heq
              have hne1 : u₁.val ≠ v₁.val := fun h => he₁ (by simp [Fin.ext h])
              have hne2 : u₂.val ≠ v₂.val := fun h => he₂ (by simp [Fin.ext h])
              rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
                rcases lt_or_gt_of_ne hne2 with h2 | h2
              · obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv])
              · rw [triEdgeIdx_comm u₂.val v₂.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv, Sym2.eq_swap])
              · rw [triEdgeIdx_comm u₁.val v₁.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv, Sym2.eq_swap])
              · rw [triEdgeIdx_comm u₁.val v₁.val, triEdgeIdx_comm u₂.val v₂.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv]),
        by rw [Fintype.card_fin]; exact edgeCount_eq_choose n⟩)

private theorem triEdgeEquiv_edge {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (triEdgeEquiv n (edge h)).val = triEdgeIdx u.val v.val := rfl

/-- Recover `n` from `m = n.choose 2`: `(2 * n.choose 2).sqrt + 1 = n` for every `n ≥ 1`. -/
private theorem sqrt_two_mul_choose_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n.choose 2).sqrt + 1 = n := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => omega
  | succ m =>
    have hsq : ((m + 1) * m).sqrt = m :=
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith)))
        (Nat.le_sqrt.mpr (by nlinarith))
    simp only [Nat.add_sub_cancel]
    exact congrArg (· + 1) hsq

/-- Executable `n × n` `0/1` adjacency table decoded from an edge bit word `w : List Bool` via
`triEdgeIdx`. -/
private def wordAdjTable (n : ℕ) (w : List Bool) : List (List ℤ) :=
  tabulateTable n n fun i j =>
    if decide (i ≠ j) && w.getD (triEdgeIdx i j) false then 1 else 0

/-- Simple graph on `Fin n` decoded from an edge bit word `w : List Bool` via `triEdgeIdx`. -/
@[expose] def wordGraph (n : ℕ) (w : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ w.getD (triEdgeIdx u.val v.val) false = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [triEdgeIdx_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private theorem representsGraph_wordAdjTable (n : ℕ) (w : List Bool) :
    RepresentsGraph n (wordAdjTable n w) (wordGraph n w) := by
  refine ⟨isTableShape_tabulateTable n n _, fun i j => ?_⟩
  simp only [wordAdjTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, wordGraph,
    Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff, List.getD_eq_getElem?_getD]
  constructor <;> intro h <;> simp [h]

/-- Executable polynomial-time decider for `tardosLang`. -/
private def tardosLangDecider (w : List Bool) : Bool :=
  let m := w.length
  let n := (2 * m).sqrt + 1
  if decide (2 ≤ n) && decide (n * (n - 1) / 2 = m) then
    tardosCoreDecider n (n.sqrt + 1) (wordAdjTable n w)
  else
    false

/-- **Tardos's explicit monotone language in `P \ mP/poly`** [Tardos1988]: on bit strings of
length `m = n.choose 2` (`n ≥ 2`), interprets the input as a simple graph on `Fin n` via
`triEdgeIdx` and runs the polynomial-time integer Frank–Wolfe clique–coloring separator at
threshold `k = n.sqrt + 1`; rejects all other lengths. -/
def tardosLang : Language Bool :=
  {w | tardosLangDecider w = true}

private theorem mem_tardosLang_iff_of_length {n : ℕ} (hn : 2 ≤ n) {w : List Bool}
    (hw : w.length = n.choose 2) :
    w ∈ tardosLang ↔ tardosCoreDecider n (n.sqrt + 1) (wordAdjTable n w) = true := by
  change tardosLangDecider w = true ↔ _
  simp only [tardosLangDecider, hw, sqrt_two_mul_choose_two_add_one (show 1 ≤ n by omega), hn,
    ← Nat.choose_two_right, decide_true, Bool.and_self, ↓reduceIte]

/-- Every length slice of `tardosLang` is a monotone Boolean function. -/
theorem monotone_slice_tardosLang (m : ℕ) : Monotone (tardosLang.slice m) := fun x y hxy => by
  cases hx : tardosLang.slice m x
  · exact Bool.false_le _
  · rw [Language.slice_eq_true_iff] at hx
    suffices List.ofFn y ∈ tardosLang from Language.slice_eq_true_iff.mpr this ▸ le_rfl
    change tardosLangDecider (List.ofFn x) = true at hx
    change tardosLangDecider (List.ofFn y) = true
    simp only [tardosLangDecider, List.length_ofFn] at hx ⊢
    split_ifs at hx ⊢ with hc
    refine tardosCoreDecider_mono (representsGraph_wordAdjTable _ _)
      (representsGraph_wordAdjTable _ _) (fun u v ⟨hne, hbit⟩ => ⟨hne, ?_⟩) hx
    have hidx : triEdgeIdx u.val v.val < m :=
      (triEdgeIdx_lt u.isLt v.isLt (Fin.val_ne_of_ne hne)).trans_eq
        (Nat.choose_two_right _ ▸ (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
      Option.getD_some] at hbit ⊢
    exact hxy ⟨triEdgeIdx u.val v.val, hidx⟩ hbit

/-- **Clique acceptance for `tardosLang`**: if the graph decoded from an `n.choose 2`-bit word `w`
contains an `(n.sqrt + 1)`-clique, then `w ∈ tardosLang`. -/
theorem tardosLang_of_isNClique {n : ℕ} {w : List Bool} (hw : w.length = n.choose 2)
    {S : Finset (Fin n)} (hS : (wordGraph n w).IsNClique (n.sqrt + 1) S) :
    w ∈ tardosLang := by
  have hcard : n.sqrt + 1 ≤ n := hS.card_eq ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hn : 2 ≤ n := by
    rcases n with _ | _ | n <;> simp_all
  rw [mem_tardosLang_iff_of_length hn hw]
  exact tardosCoreDecider_of_isNClique (representsGraph_wordAdjTable n w) hS

/-- **Coloring rejection for `tardosLang`**: if the graph decoded from an `n.choose 2`-bit word `w`
is `n.sqrt`-colorable, then `w ∉ tardosLang`. -/
theorem tardosLang_notMem_of_colorable {n : ℕ} {w : List Bool}
    (hw : w.length = n.choose 2) (hcol : (wordGraph n w).Colorable n.sqrt) :
    w ∉ tardosLang := by
  by_cases hn : 2 ≤ n
  · rw [mem_tardosLang_iff_of_length hn hw,
      tardosCoreDecider_eq_false_of_colorable (k := n.sqrt + 1) (by omega)
        (representsGraph_wordAdjTable n w) (by simpa using hcol)]
    decide
  · have hlen : w.length = 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simpa using hw
    change tardosLangDecider w ≠ true
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp [tardosLangDecider]

@[fun_prop]
private theorem computableInPolyTime_triEdgeIdx {α : Type} {encIn : α ↪ List Bool}
    {i j : α → ℕ} (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => triEdgeIdx (i x) (j x)) encIn encUnary := by
  unfold triEdgeIdx
  have hhalf (a b : α → ℕ) (ha : ComputableInPolyTime a encIn encUnary)
      (hb : ComputableInPolyTime b encIn encUnary) :
      ComputableInPolyTime (fun x => b x * (b x - 1) / 2 + a x) encIn encUnary := by
    have haB := ComputableInPolyTime.unary_to_binary.comp ha
    have hbB := ComputableInPolyTime.unary_to_binary.comp hb
    exact ComputableInPolyTime.binary_to_unary_bounded (by polytime) (by polytime :
        ComputableInPolyTime (fun x => b x * b x + a x) encIn encUnary)
      fun x => Nat.add_le_add_right
        ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
  have h1 := hhalf i j hi hj
  have h2 := hhalf j i hj hi
  polytime

/-- **`tardosLang ∈ P encBits`**: the monotone language `tardosLang` is decided in native
multi-tape polynomial time. -/
theorem tardosLang_mem_P : (tardosLang : Set (List Bool)) ∈ P encBits := by
  refine ⟨tardosLangDecider, ?_, fun _ => Iff.rfl⟩
  have hmU := ComputableInPolyTime.length_bits
  have hmB := ComputableInPolyTime.unary_to_binary.comp hmU
  have hnB : ComputableInPolyTime (fun w : List Bool => (2 * w.length).sqrt + 1)
      encBits encNat := by
    have := ComputableInPolyTime.binary_sqrt.comp
      (by polytime : ComputableInPolyTime (fun w : List Bool => 2 * w.length) encBits encNat)
    polytime
  have hnU := ComputableInPolyTime.binary_to_unary_bounded hnB
    (by polytime : ComputableInPolyTime (fun w : List Bool => 2 * w.length + 1) encBits encUnary)
    fun w => Nat.add_le_add_right (Nat.sqrt_le_self _) 1
  have hkB : ComputableInPolyTime (fun w : List Bool => ((2 * w.length).sqrt + 1).sqrt + 1)
      encBits encNat := by
    have := ComputableInPolyTime.binary_sqrt.comp hnB
    polytime
  have hadj : ComputableInPolyTime
      (fun w : List Bool => wordAdjTable ((2 * w.length).sqrt + 1) w) encBits encIntTable := by
    refine computableInPolyTime_tabulateTable hnU hnU ?_
    have hidx := computableInPolyTime_triEdgeIdx
      (encTableIndex_row_polyTime encBits .id') (encTableIndex_col_polyTime encBits .id')
    have := ComputableInPolyTime.bitsGetDWithInput
      (encTableIndex_ctx_polyTime encBits .id') hidx false
    polytime
  have hcore := computableInPolyTime_tardosCoreDecider hnU hkB hadj fun w _ =>
    ⟨wordGraph _ w, representsGraph_wordAdjTable _ w⟩
  exact ((by polytime : ComputableInPolyTime (fun w : List Bool =>
    decide (2 ≤ (2 * w.length).sqrt + 1) &&
      decide (((2 * w.length).sqrt + 1) * (((2 * w.length).sqrt + 1) - 1) / 2 = w.length))
    encBits encBool).ite' hcore (ComputableInPolyTime.const false)).of_enc_eq fun _ => rfl

/-- **Exponential monotone circuit lower bound for `tardosLang`** [Tardos1988], [AlonBoppana1987]:
for every `n ≥ 2 ^ 40`, every fan-in-two monotone circuit computing `tardosLang.slice (n.choose 2)`
has strictly more than `2 ^ (n.sqrt.sqrt / 2)` gates. -/
theorem two_pow_lt_size_tardosLang {n : ℕ} (hn : 2 ^ 40 ≤ n)
    {C : Circuit signature (n.choose 2) 1}
    (hC : C.Computes interpretation (single (tardosLang.slice (n.choose 2)))) :
    2 ^ (n.sqrt.sqrt / 2) < C.size := by
  let π : Fin (n.choose 2) → Fin (edgeCount n) := fun i => edgeEquiv n ((triEdgeEquiv n).symm i)
  have hgraph_eq (x : Fin (edgeCount n) → Bool) : wordGraph n (List.ofFn (x ∘ π)) = graph x := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [wordGraph]
    · rw [graph_adj huv]
      have hlt := triEdgeIdx_lt u.isLt v.isLt (Fin.val_ne_of_ne huv)
      have hπ : π ⟨triEdgeIdx u.val v.val, hlt⟩ = edgeEquiv n (edge huv) :=
        congrArg (edgeEquiv n) <| (triEdgeEquiv n).injective <| by
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (triEdgeEquiv_edge huv).symm
      simp only [wordGraph, huv, ne_eq, not_false_eq_true, true_and, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, Function.comp_apply, hπ]
  have heval (x : Fin (edgeCount n) → Bool) :
      (C.mapInputs π).eval interpretation x 0 = tardosLang.slice (n.choose 2) (x ∘ π) := by
    simpa only [Circuit.eval_mapInputs, single] using congrFun (hC (x ∘ π)) 0
  refine two_pow_lt_size_of_separates_sqrt (C := C.mapInputs π) hn (Nat.lt_succ_self _) (by omega)
    ⟨fun x hcl => ?_, fun x hcol => ?_⟩
  · obtain ⟨S, hS⟩ := clique_eq_true_iff.mp hcl
    dsimp only
    rw [heval, Language.slice_eq_true_iff]
    exact tardosLang_of_isNClique List.length_ofFn (hgraph_eq x ▸ hS)
  · dsimp only
    rw [heval, Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
    exact tardosLang_notMem_of_colorable List.length_ofFn (hgraph_eq x ▸ hcol)

/-- **`tardosLang ∉ MonotonePPoly`** [Tardos1988]: no polynomial-size family of fan-in-two
monotone circuits decides `tardosLang`. -/
theorem tardosLang_notMem_MonotonePPoly : tardosLang ∉ MonotonePPoly := by
  rintro ⟨s, ⟨d, hd⟩, hC⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hd
  let r : ℕ := max 10 (max M (32 * d + 10))
  let n : ℕ := 2 ^ (4 * r)
  have hn40 : 2 ^ 40 ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_sqrt (k : ℕ) : (2 ^ (2 * k)).sqrt = 2 ^ k := by
    rw [show 2 ^ (2 * k) = 2 ^ k * 2 ^ k by rw [← pow_add, two_mul], Nat.sqrt_eq]
  have hhalf : n.sqrt.sqrt / 2 = 2 ^ (r - 1) := by
    rw [show n.sqrt = 2 ^ (2 * r) by
        simpa only [n, show 4 * r = 2 * (2 * r) by omega] using hpow_sqrt (2 * r),
      hpow_sqrt r, show 2 ^ r = 2 ^ (r - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      Nat.mul_div_cancel _ (by decide)]
  obtain ⟨C, hCc, hCs⟩ := hC (n.choose 2)
  have hlb : 2 ^ (2 ^ (r - 1)) < C.size := by
    simpa only [hhalf] using two_pow_lt_size_tardosLang hn40 hCc
  have hM_le : M ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have h4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 40) hn40
    have h2 : 2 * n ≤ n * (n - 1) := by nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    have := (Nat.lt_two_pow_self (n := r)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 4 * r))
    omega
  have hch : n.choose 2 ≤ 2 ^ (8 * r) := by
    rw [Nat.choose_two_right]
    exact ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))).trans_eq <| by
      dsimp only [n]
      rw [← pow_add, show 4 * r + 4 * r = 8 * r by omega]
  have hub : C.size ≤ 2 ^ (8 * d * r) :=
    (hCs.trans (hM _ hM_le)).trans <| (Nat.pow_le_pow_left hch d).trans_eq
      (by rw [← pow_mul, show 8 * r * d = 8 * d * r by ring])
  have hexp_lt : 2 ^ (r - 1) < 8 * d * r :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlb.trans_le hub)
  have hk_pow : ((r - 1) / 2 + 1) ^ 2 ≤ 2 ^ (r - 1) :=
    ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := (r - 1) / 2)) 2).trans_eq
      (by rw [← pow_mul, mul_comm])).trans (Nat.pow_le_pow_right (by decide) (by omega))
  nlinarith [show r ≤ 2 * ((r - 1) / 2 + 1) by omega, show 32 * d + 10 ≤ r by omega]

/-- **É. Tardos's exponential separation between monotone circuits and `P`**
[Tardos1988, pp. 141–142]: there exists a language `L : Language Bool` whose every length slice is
monotone, which lies in `P encBits`, whose slice at every input length `N = n.choose 2`
(`n ≥ 2 ^ 40`) requires more than `2 ^ (n.sqrt.sqrt / 2)` (`= 2 ^ Ω(N ^ (1 / 8))`) fan-in-two
monotone gates, and which consequently does not lie in `MonotonePPoly`. -/
theorem exists_monotone_in_P_exponential_size :
    ∃ L : Language Bool,
      (∀ m : ℕ, Monotone (L.slice m)) ∧
      (L : Set (List Bool)) ∈ P encBits ∧
      (∀ n : ℕ, 2 ^ 40 ≤ n → ∀ C : Circuit signature (n.choose 2) 1,
        C.Computes interpretation (single (L.slice (n.choose 2))) →
        2 ^ (n.sqrt.sqrt / 2) < C.size) ∧
      L ∉ MonotonePPoly :=
  ⟨tardosLang, monotone_slice_tardosLang, tardosLang_mem_P,
    fun _ hn _ hC => two_pow_lt_size_tardosLang hn hC, tardosLang_notMem_MonotonePPoly⟩

/-! ### 6. Clique-instance monotone polynomial-time separator -/

/-- Simple graph on `Fin G.distinctVertices.length` induced by `G.toSimpleGraph`. -/
private def finGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  SimpleGraph.comap (fun i => G.distinctVertices.getD i.val 0) G.toSimpleGraph

/-- Executable `0/1` adjacency table for a `Cslib.Complexity.Graph` on its deduplicated vertices. -/
private def graphAdjTable (G : Graph) : List (List ℤ) :=
  let V := G.distinctVertices
  let n := V.length
  tabulateTable n n fun i j =>
    if decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0) then 1 else 0

private theorem representsGraph_graphAdjTable (G : Graph) :
    RepresentsGraph G.distinctVertices.length (graphAdjTable G) (finGraph G) := by
  refine ⟨isTableShape_tabulateTable _ _ _, fun i j => ?_⟩
  have hiff : (decide (i.val ≠ j.val) &&
      G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0)) = true ↔
      (finGraph G).Adj i j := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, finGraph,
      SimpleGraph.comap_adj]
    exact ⟨And.right,
      fun h => ⟨fun heq => h.ne (congrArg (fun t => G.distinctVertices.getD t 0) heq), h⟩⟩
  simp only [graphAdjTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
  exact ⟨fun h => by rw [hiff.mpr h]; rfl,
    fun h => by rw [Bool.eq_false_iff.mpr (mt hiff.mp h)]; rfl⟩

private def cliqueInstanceDecider (x : CliqueInstance) : Bool :=
  tardosCoreDecider x.graph.distinctVertices.length x.m (graphAdjTable x.graph)

/-- **Tardos's Theorem (1988) in `CliqueInstance` form** [Tardos1988, pp. 141–142]: there exists
a decision problem `T ⊆ CliqueInstance` in `Cslib.Complexity.P encCliqueInstance` that is monotone
under edge addition on any fixed declared vertex list, accepts every `(G, k) ∈ Clique`, and
rejects every `(G, k)` (`k ≥ 1`) whose induced graph is `(k - 1)`-colorable. -/
theorem tardos_monotone_clique_coloring_in_P :
    ∃ T : Set CliqueInstance,
      T ∈ P encCliqueInstance ∧
      (∀ G₁ G₂ : Graph, ∀ k : ℕ,
        G₁.vertices = G₂.vertices →
        (∀ u ∈ G₁.vertices, ∀ v ∈ G₁.vertices,
          G₁.toSimpleGraph.Adj u v → G₂.toSimpleGraph.Adj u v) →
        (⟨G₁, k⟩ : CliqueInstance) ∈ T →
        (⟨G₂, k⟩ : CliqueInstance) ∈ T) ∧
      (∀ G : Graph, ∀ k : ℕ,
        (⟨G, k⟩ : CliqueInstance) ∈ Clique →
        (⟨G, k⟩ : CliqueInstance) ∈ T) ∧
      (∀ G : Graph, ∀ k : ℕ, 1 ≤ k →
        G.induced.Colorable (k - 1) →
        (⟨G, k⟩ : CliqueInstance) ∉ T) := by
  refine ⟨{x | cliqueInstanceDecider x = true}, ⟨cliqueInstanceDecider, ?_, fun _ => Iff.rfl⟩,
    ?_, ?_, ?_⟩
  · unfold cliqueInstanceDecider
    have hV := Graph.computableInPolyTime_distinctVertices.comp
      (by polytime : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph)
    have hn := (ComputableInPolyTime.length_list encNat).comp hV
    have hadj : ComputableInPolyTime (fun x : CliqueInstance => graphAdjTable x.graph)
        encCliqueInstance encIntTable := by
      refine computableInPolyTime_tabulateTable hn hn ?_
      have hV' := hV.comp (encTableIndex_ctx_polyTime encCliqueInstance .id')
      have := Graph.computableInPolyTime_adjBool_comp
        (encCliqueInstance_graph_polyTime (encTableIndex_ctx_polyTime encCliqueInstance .id'))
        (ComputableInPolyTime.listGetDWithInput hV'
          (encTableIndex_row_polyTime encCliqueInstance .id') 0)
        (ComputableInPolyTime.listGetDWithInput hV'
          (encTableIndex_col_polyTime encCliqueInstance .id') 0)
      polytime
    exact computableInPolyTime_tardosCoreDecider hn (by polytime) hadj fun x _ =>
      ⟨finGraph x.graph, representsGraph_graphAdjTable x.graph⟩
  · intro G₁ G₂ k hV hE hacc
    have hdist : G₁.distinctVertices = G₂.distinctVertices := by
      simp only [Graph.distinctVertices, hV]
    have hN : G₁.distinctVertices.length = G₂.distinctVertices.length := congrArg List.length hdist
    change tardosCoreDecider G₂.distinctVertices.length k (graphAdjTable G₂) = true
    rw [← hN]
    refine tardosCoreDecider_mono (G₂ := (finGraph G₂).comap (Fin.cast hN))
      (representsGraph_graphAdjTable G₁)
      ⟨hN ▸ (representsGraph_graphAdjTable G₂).1, fun i j => by
        simpa only [SimpleGraph.comap_adj, Fin.val_cast] using
          (representsGraph_graphAdjTable G₂).2 (Fin.cast hN i) (Fin.cast hN j)⟩
      (fun i j hij => by
        simpa only [SimpleGraph.comap_adj, finGraph, Fin.val_cast, hdist] using
          hE _ (show G₁.distinctVertices.getD i.val 0 ∈ G₁.vertices from
              Graph.vertexEquiv_apply G₁ i ▸ (G₁.vertexEquiv i).property)
            _ (show G₁.distinctVertices.getD j.val 0 ∈ G₁.vertices from
              Graph.vertexEquiv_apply G₁ j ▸ (G₁.vertexEquiv j).property) hij)
      hacc
  · rintro G k ⟨S, hS⟩
    refine tardosCoreDecider_of_isNClique (representsGraph_graphAdjTable G)
      (S := S.map G.vertexEquiv.symm.toEmbedding)
      ⟨fun _ ha _ hb hab => ?_, by rw [Finset.card_map, hS.card_eq]⟩
    rcases Finset.mem_map.mp ha, Finset.mem_map.mp hb with ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    simpa only [finGraph, SimpleGraph.comap_adj, Equiv.coe_toEmbedding, ← Graph.vertexEquiv_apply,
      Equiv.apply_symm_apply] using
      (by simpa only [Graph.induced, SimpleGraph.induce_adj] using
        hS.isClique hu hv fun h => hab (by rw [h]))
  · intro G k hk1 ⟨C⟩
    change ¬ tardosCoreDecider G.distinctVertices.length k (graphAdjTable G) = true
    rw [tardosCoreDecider_eq_false_of_colorable hk1 (representsGraph_graphAdjTable G)
      ⟨SimpleGraph.Coloring.mk (fun i => C (G.vertexEquiv i)) fun {i j} hij =>
        C.valid (by simpa only [Graph.induced, finGraph, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype, Graph.vertexEquiv_apply] using hij)⟩]
    decide

end Cslib.Circuits.Monotone.Tardos
