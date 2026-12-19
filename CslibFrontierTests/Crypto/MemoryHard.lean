/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO
import Mathlib.Tactic.NormNum

/-!
# Memory-hard functions and DAG parallel pebbling tests
-/

set_option linter.privateModule false

/-!
## Checked witnesses and concrete parameter regimes

Concrete `decide`-checked parallel pebbling steps and sequences on small DAGs (4-vertex path,
4-vertex diamond, and complete DAG `K_4^→`), together with concrete parameter instantiations and a
nonzero-query/nonzero-state witness proving that the Alwen–Serbinenko `pROM` upper bound is
strictly below `1 / 500` (and in particular strictly below `1`) in the intended regime.
-/

namespace CslibFrontierTests.Crypto.MemoryHard

open Cslib.Pebbling Cslib.Probability Cslib.Crypto Cslib.Crypto.MemoryHard

/-! ### Decidable small-DAG parallel pebbling checks -/

/-- Four-vertex directed path `0 → 1 → 2 → 3`. -/
private def path4 : Digraph (Fin 4) where
  Adj u v := u.val + 1 = v.val

private instance : DecidableRel path4.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val + 1 = v.val))

/-- Four-vertex diamond DAG `0 → 1, 0 → 2, 1 → 3, 2 → 3`. -/
private def diamondDAG : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

private instance : DecidableRel diamondDAG.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)))

/-- Decidable instance for `ParallelPebbleStep` on finite decidable digraphs. -/
private instance instDecidableParallelPebbleStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (C D : Finset V) :
    Decidable (ParallelPebbleStep G C D) :=
  inferInstanceAs (Decidable (∀ v ∈ D, v ∈ C ∨ ∀ u, G.Adj u v → u ∈ C))

/-- Decidable instance for `IsValidParallelPebbling` on finite decidable digraphs. -/
private instance instDecidableIsValidParallelPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (P : ParallelPebbleSeq V) :
    Decidable (IsValidParallelPebbling G P) :=
  decidable_of_iff
    (∀ t : Fin P.length, ParallelPebbleStep G (pebbleConfig P t.val) (pebbleConfig P (t.val + 1)))
    ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.val t.isLt⟩

/-- Decidable instance for `ValidParallelPebbling` on finite decidable digraphs. -/
private instance instDecidableValidParallelPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) (P : ParallelPebbleSeq V) :
    Decidable (ValidParallelPebbling G T P) :=
  inferInstanceAs (Decidable (IsValidParallelPebbling G P ∧ T ⊆ finalConfig P))

-- Path DAG: valid pebbling of `{3}` with CMC 4, and invalid step skipping vertex `1`.
private def path4Seq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {1}, {2}, {3}]

example : ValidParallelPebbling path4 {3} path4Seq := by decide

example : pebblingCMC path4Seq = 4 := by decide

example : ¬ ParallelPebbleStep path4 {0} {2} := by decide

-- Diamond DAG: parallel step `{0} → {1, 2}` succeeds, skipping predecessors fails.
private def diamondSeq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {1, 2}, {3}]

example : ParallelPebbleStep diamondDAG {0} {1, 2} := by decide

example : ¬ ParallelPebbleStep diamondDAG {0} {3} := by decide

example : ¬ ParallelPebbleStep diamondDAG {1} {3} := by decide

example : ValidParallelPebbling diamondDAG {3} diamondSeq := by decide

example : pebblingCMC diamondSeq = 4 := by decide

-- Complete DAG `K_4^→`: valid pebbling of `{3}` with CMC 7, dropping `0` early fails.
private def complete4Seq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {0, 1}, {0, 1, 2}, {3}]

example : ValidParallelPebbling (completeDAG 4) {3} complete4Seq := by decide

example : pebblingCMC complete4Seq = 7 := by decide

example : ¬ ParallelPebbleStep (completeDAG 4) {1, 2} {3} := by decide

example : ¬ ParallelPebbleStep (completeDAG 4) ∅ {1} := by decide

/-- A 1-vertex self-loop digraph is infeasible for `{()}`, returning `⊤` rather than junk `0`. -/
private def selfLoop : Digraph Unit where
  Adj _ _ := True

example : graphCMC selfLoop {()} = ⊤ := by
  rw [graphCMC_eq_top_iff]
  rintro P ⟨hvalid, hfin⟩
  have hnever : ∀ k ≤ P.length, () ∉ pebbleConfig P k := fun k => by
    induction k with
    | zero => intro _; exact Finset.notMem_empty ()
    | succ k ih =>
      intro hk hmem
      have hnot := ih (by omega)
      exact hnot ((hvalid k (by omega)).pred_mem_of_notMem hmem hnot trivial)
  exact hnever P.length le_rfl (hfin (Finset.mem_singleton_self ()))

/-! ### Concrete `pROM` parameter regime with error bound strictly below `1` -/

/-- Joint satisfiability and nontrivial concrete regime on `K_4^→`: with `w = 32`, `q = 8`,
`b = 10`, `h = 11`, `r = 11`, any deterministic `pROM` adversary making at most `8` queries over
at most `4` rounds with cumulative state at most `33` succeeds with probability strictly less than
`1 / 500` (and in particular strictly less than `1`). -/
private theorem complete4_prom_bound
    (A : ParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32)
    (hR : A.rounds ≤ 4) (hq : A.IsQueryBounded 8) (hst : A.cumulativeState ≤ 33) :
    Pr[evalGame (completeOrderedDAG 4) {Fin.last 3} 32 A] < 1 / 500 := by
  have hdr : IsDepthRobust (completeOrderedDAG 4).toDigraph 1 3 := by
    rw [completeOrderedDAG_toDigraph]
    exact isDepthRobust_completeDAG (by decide)
  have hreach : ReachesTarget (completeOrderedDAG 4).toDigraph {Fin.last 3} := by
    rw [completeOrderedDAG_toDigraph]
    exact reachesTarget_completeDAG_last 3
  have hb : Fintype.card (Fin 4) * (8 + 1) ^ 2 ≤ 2 ^ 10 := by decide
  have hw : 11 + 11 + 10 ≤ 32 := by decide
  have hst' : A.cumulativeState < 11 * ((1 + 1) * 3) := by omega
  have hle := prom_evalGame_prob_le_of_depthRobust A hdr hreach hq hb hw (by decide) hst'
  have hnum : (2 * A.rounds * 11 : ℝ) ≤ (2 * 4 * 11 : ℝ) := by
    have hR' : (A.rounds : ℝ) ≤ 4 := by exact_mod_cast hR
    linarith
  have hden :
      ((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11 ≤
        ((11 * ((1 + 1) * 3) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ 11 := by
    gcongr
  have hstep1 :
      (2 * A.rounds * 11 : ℝ) /
          (((11 * ((1 + 1) * 3) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ 11) ≤
        (2 * 4 * 11 : ℝ) /
          (((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) := by
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hbound :
      (2 * 4 * 11 : ℝ) / (((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) +
        ((4 * (8 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32 < 1 / 500 := by
    norm_num
  rw [hcard] at hle
  simp only [Nat.cast_ofNat] at hle
  linarith

/-- Concrete 2-round `pROM` adversary on `K_4^→` with nonzero cumulative state (`32 ≤ 33` bits,
storing the first half of the source label across two rounds) and nonzero query count (`2 ≤ 8`
queries), discharging joint satisfiability of `complete4_prom_bound`. -/
private def lowStateAdversary :
    ParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32 where
  rounds := 2
  stateBits := fun _ => 16
  queries := fun _ _ => [⟨0, fun _ _ => false⟩]
  next := fun _ _ answers =>
    match answers with
    | lbl :: _ => fun k => lbl ⟨k.val, by omega⟩
    | [] => fun _ => false
  output := fun st _ k =>
    if hk : k.val < 16 then st ⟨k.val, hk⟩ else false

example : lowStateAdversary.cumulativeState = 32 := by decide

example (H : Oracle (completeOrderedDAG 4) 32) : lowStateAdversary.totalQueries H = 2 := by
  simp only [ParallelROAdversary.totalQueries, ParallelROAdversary.queryBatch, lowStateAdversary,
    List.length_singleton, Finset.sum_const, smul_eq_mul, mul_one]
  decide

example : Pr[evalGame (completeOrderedDAG 4) {Fin.last 3} 32 lowStateAdversary] < 1 / 500 :=
  complete4_prom_bound lowStateAdversary (by decide)
    (fun H => by
      simp only [ParallelROAdversary.totalQueries, ParallelROAdversary.queryBatch,
        lowStateAdversary, List.length_singleton, Finset.sum_const, smul_eq_mul, mul_one]
      decide)
    (by decide)

-- Randomized adversary concrete regime bound with 4-bit private coins (`Fin 16`).
example (A : RandomizedParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32 (Fin 16))
    (hR : ∀ u, (A.fix u).rounds ≤ 4)
    (hS : ∀ u, (A.fix u).cumulativeState ≤ 33)
    (hq : ∀ u, (A.fix u).IsQueryBounded 8) :
    Pr[randomizedEvalGame (completeOrderedDAG 4) {Fin.last 3} 32 A] < 1 / 500 := by
  have hcmc : ((6 : ℕ) : ℕ∞) ≤ graphCMC (completeOrderedDAG 4).toDigraph {Fin.last 3} := by
    rw [completeOrderedDAG_toDigraph]
    have hdr : IsDepthRobust (completeDAG 4) 1 3 := isDepthRobust_completeDAG (by decide)
    simpa using graphCMC_ge_of_depthRobust hdr (reachesTarget_completeDAG_last 3)
  have hle := randomized_prom_evalGame_prob_le A hcmc hR hS hq
    (by decide : Fintype.card (Fin 4) * (8 + 1) ^ 2 ≤ 2 ^ 10)
    (by decide : 11 + 11 + 10 ≤ 32) (by decide) (by decide : 33 < 11 * 6)
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hbound :
      (2 * 4 * 11 : ℝ) / (((11 * 6 - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) +
        ((4 * (8 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32 < 1 / 500 := by
    norm_num
  rw [hcard] at hle
  simp only [Nat.cast_ofNat] at hle
  linarith

end CslibFrontierTests.Crypto.MemoryHard
