/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.NodeLayout
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.ChildPass
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.MaskOps
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.ParentPass
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.WeightScan
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bottom-up node-processing loop (`processNodesProg`)

This module certifies `processNodesProg`, which visits all nonroot decomposition nodes
`numNodes, numNodes - 1, …, 1` in reverse index order, allocates the `2 ^ |LP|`-word scratch
array `best`, runs `childPassProg` and `parentPassProg`, preserves `NodeLayout`, maintains the
telescoping entry bound `prefixMaxSum tblList k ≤ (numNodes - k) * maxBagLen * maxWeight`, and
agrees pointwise with `tablesInst`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ProcessNodesArgs`: register arguments for
  `processNodesProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg`: reverse-index bottom-up DP loop.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg_spec`: layout preservation,
  telescoping table-entry bound, pointwise agreement with `tablesInst`, and cost bound.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg_realizes`: exact-basis Word-RAM
  realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Register arguments for `processNodesProg`. -/
structure ProcessNodesArgs where
  /-- Number of graph vertices `m`. -/
  numVerts : ℕ
  /-- Base memory address of the `m × m` adjacency matrix. -/
  adjPtr : ℕ
  /-- Base memory address of the `m`-word weight array. -/
  wtPtr : ℕ
  /-- Base memory address of the `(numNodes + 1)`-word parent array. -/
  parPtr : ℕ
  /-- Base memory address of the `4 * (numNodes + 1)`-word node descriptor block. -/
  descBase : ℕ
  /-- Number `n` of nonroot nodes (`1 .. n`). -/
  numNodes : ℕ

/-- Tuple equivalence encoding `ProcessNodesArgs` into Word-RAM registers. -/
@[expose] def ProcessNodesArgs.equiv :
    ProcessNodesArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.numVerts, a.adjPtr), a.wtPtr), a.parPtr), a.descBase), a.numNodes)
  invFun := fun (((((nv, ap), wp), pp), db), nn) => ⟨nv, ap, wp, pp, db, nn⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ProcessNodesArgs := .ofEquiv ProcessNodesArgs.equiv

private def processNodeStep (q : ProcessNodesArgs × ℕ) : Memory.Prog ℕ := do
  let a := q.1
  let curNode := q.2
  let p ← Memory.read (a.parPtr + curNode)
  let dJ := a.descBase + 4 * curNode
  let bagBPtr ← Memory.read dJ
  let bagBLen ← Memory.read (dJ + 1)
  let tblBPtr ← Memory.read (dJ + 2)
  let tblBLen ← Memory.read (dJ + 3)
  let dP := a.descBase + 4 * p
  let bagPPtr ← Memory.read dP
  let bagPLen ← Memory.read (dP + 1)
  let tblPPtr ← Memory.read (dP + 2)
  let tblPLen ← Memory.read (dP + 3)
  let bestPtr ← Memory.alloc tblPLen
  let _ ← childPassProg
    ⟨a.numVerts, a.adjPtr, a.wtPtr, bagBPtr, bagBLen, tblBPtr, tblBLen,
      bagPPtr, bagPLen, bestPtr⟩
  let _ ← parentPassProg
    ⟨bagBPtr, bagBLen, bagPPtr, bagPLen, tblPPtr, tblPLen, bestPtr⟩
  pure (curNode - 1)

/-- Process all `args.numNodes` nonroot nodes `n, n - 1, …, 1` bottom-up. -/
def processNodesProg (args : ProcessNodesArgs) : Memory.Prog Unit := do
  let _ ← iterate processNodeStep args args.numNodes args.numNodes
  pure ()

private theorem cp_cost_poly_le {bj bp M : ℕ} (hj : bj ≤ M) (hp : bp ≤ M) :
    bj * (2 * bj + 1) + bp * (bj + 1) + bj * (bp + 2) + 3 ≤ 4 * M ^ 2 + 4 * M + 3 := by
  nlinarith

private theorem pp_cost_poly_le {bj bp M : ℕ} (hj : bj ≤ M) (hp : bp ≤ M) :
    bp * (bj + 1) + 3 ≤ M ^ 2 + M + 3 := by
  nlinarith

private theorem step_pow_sum_le {P t : ℕ} (ht : t ≤ P) (M : ℕ) :
    P * (4 * M ^ 2 + 4 * M + 3) + P * (M ^ 2 + M + 3) + t ≤ P * (5 * M ^ 2 + 5 * M + 7) := by
  nlinarith

private abbrev ChildPassPre (w : ℕ) (args : ChildPassArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧
  ∃ m adjL wtL LB LP tblB initL cap,
    adjL.length = m * m ∧ wtL.length = m ∧ args.numVerts = m ∧
    HoldsIn args.adjPtr adjL s ∧ args.adjPtr + adjL.length ≤ args.bestPtr ∧
    HoldsIn args.wtPtr wtL s ∧ args.wtPtr + wtL.length ≤ args.bestPtr ∧
    HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
    args.bagBPtr + args.bagBLen ≤ args.bestPtr ∧ (∀ u ∈ LB, u < m) ∧
    HoldsIn args.tblBPtr tblB s ∧ tblB.length = args.tblBLen ∧
    args.tblBPtr + args.tblBLen ≤ args.bestPtr ∧
    HoldsIn args.bagPPtr LP s ∧ LP.length = args.bagPLen ∧
    args.bagPPtr + args.bagPLen ≤ args.bestPtr ∧
    HoldsIn args.bestPtr initL s ∧ initL.length = 2 ^ args.bagPLen ∧
    args.bagBLen * wtL.foldl max 0 + tblB.foldl max 0 ≤ cap ∧
    Fits w (args.adjPtr + m * m) ∧ Fits w (args.wtPtr + m) ∧
    Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.tblBPtr + args.tblBLen) ∧
    Fits w (args.bagPPtr + args.bagPLen) ∧ Fits w (2 ^ args.bagPLen) ∧
    Fits w (args.bestPtr + 2 ^ args.bagPLen) ∧ Fits w cap

private abbrev ParentPassPre (w : ℕ) (args : ParentPassArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧
  ∃ LB LP oldL bestL capO capB,
    HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
    args.bagBPtr + args.bagBLen ≤ args.tblPPtr ∧
    HoldsIn args.bagPPtr LP s ∧ LP.length = args.bagPLen ∧
    args.bagPPtr + args.bagPLen ≤ args.tblPPtr ∧
    HoldsIn args.tblPPtr oldL s ∧ oldL.length = args.tblPLen ∧
    args.tblPLen = 2 ^ args.bagPLen ∧
    args.tblPPtr + args.tblPLen ≤ args.bestPtr ∧
    HoldsIn args.bestPtr bestL s ∧ bestL.length = 2 ^ args.bagPLen ∧
    oldL.foldl max 0 ≤ capO ∧ bestL.foldl max 0 ≤ capB ∧
    Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.bagPPtr + args.bagPLen) ∧
    Fits w (args.tblPPtr + args.tblPLen) ∧ Fits w (2 ^ args.bagPLen) ∧
    Fits w (args.bestPtr + 2 ^ args.bagPLen) ∧ Fits w (capO + capB)

private theorem processNodeStep_full {w : ℕ} (inst : MWISInstance) (descBase : ℕ)
    {a : ProcessNodesArgs}
    (ha : a = ⟨inst.numVerts, 3 + inst.numVerts, 3,
      3 + inst.numVerts + inst.numVerts * inst.numVerts, descBase, inst.numNodes⟩)
    {k : ℕ} (hk : k + 1 ≤ inst.numNodes)
    {tblList : Fin (inst.numNodes + 1) → List ℕ} {t : Memory.State}
    (hlay : NodeLayout inst descBase tblList t)
    (hpfx : prefixMaxSum tblList (k + 1) ≤
      (inst.numNodes - (k + 1)) * (inst.maxBagLen * inst.maxWeight))
    (hfit_fr : Fits w (t.frontier + 2 ^ inst.maxBagLen))
    (hfit_val : Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight)) :
    let jFin : Fin (inst.numNodes + 1) := ⟨k + 1, by omega⟩
    let pFin := inst.parFin jFin
    let bestL := childPassList inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
      (tblList jFin) (List.replicate (2 ^ (inst.bagAt pFin).length) 0)
      (2 ^ (inst.bagAt jFin).length)
    let newTblP := parentPassPrefix (inst.bagAt jFin) (inst.bagAt pFin)
      (tblList pFin) bestL (2 ^ (inst.bagAt pFin).length)
    let tblList' := Function.update tblList pFin newTblP
    let t' := (Memory.spec 0).clientState t (processNodeStep (a, k + 1))
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (processNodeStep (a, k + 1))) ∧
    (Memory.spec 0).clientResult t (processNodeStep (a, k + 1)) = k ∧
    t'.frontier ≤ t.frontier + 2 ^ inst.maxBagLen ∧
    NodeLayout inst descBase tblList' t' ∧
    prefixMaxSum tblList' k ≤ (inst.numNodes - k) * (inst.maxBagLen * inst.maxWeight) ∧
    memoryCost (processNodeStep (a, k + 1)) t ≤
      10 + 2 ^ inst.maxBagLen * (5 * inst.maxBagLen ^ 2 + 5 * inst.maxBagLen + 7) ∧
    (Fits w 4 →
      let dJ := a.descBase + 4 * (k + 1)
      let p := t.mem (a.parPtr + (k + 1))
      let dP := a.descBase + 4 * p
      let t_alloc : Memory.State :=
        { mem := clear t.mem t.frontier (t.mem (dP + 3))
          frontier := t.frontier + t.mem (dP + 3) }
      let cpA : ChildPassArgs :=
        ⟨a.numVerts, a.adjPtr, a.wtPtr,
          t.mem dJ, t.mem (dJ + 1), t.mem (dJ + 2), t.mem (dJ + 3),
          t.mem dP, t.mem (dP + 1), t.frontier⟩
      let t_cp := (Memory.spec 0).clientState t_alloc (childPassProg cpA)
      let ppA : ParentPassArgs :=
        ⟨t.mem dJ, t.mem (dJ + 1), t.mem dP, t.mem (dP + 1),
          t.mem (dP + 2), t.mem (dP + 3), t.frontier⟩
      Fits w (a.parPtr + (k + 1)) ∧
      (Fits w dJ ∧ Fits w 4) ∧ (Fits w (dJ + 1) ∧ Fits w 4) ∧
      (Fits w (dJ + 2) ∧ Fits w 4) ∧ (Fits w (dJ + 3) ∧ Fits w 4) ∧
      (Fits w dP ∧ Fits w 4) ∧ (Fits w (dP + 1) ∧ Fits w 4) ∧
      (Fits w (dP + 2) ∧ Fits w 4) ∧ (Fits w (dP + 3) ∧ Fits w 4) ∧
      ChildPassPre w cpA t_alloc ∧
      ParentPassPre w ppA t_cp ∧
      1 ≤ k + 1) := by
  subst ha
  let a : ProcessNodesArgs := ⟨inst.numVerts, 3 + inst.numVerts, 3,
    3 + inst.numVerts + inst.numVerts * inst.numVerts, descBase, inst.numNodes⟩
  let m := inst.numVerts
  let n := inst.numNodes
  let M := inst.maxBagLen
  let W := inst.maxWeight
  let B := M * W
  let jFin : Fin (inst.numNodes + 1) := ⟨k + 1, by omega⟩
  have hj_val : jFin.val = k + 1 := rfl
  let pFin := inst.parFin jFin
  have hp_idx : k + 1 < inst.parents.length := by rw [inst.parents_len]; omega
  have hp_lt : pFin.val < k + 1 := by
    dsimp only [pFin, MWISInstance.parFin, jFin]
    rw [dite_eq_left (by omega)]
    exact inst.parents_lt ⟨k + 1, hp_idx⟩ (by omega)
  have hp_read :
      t.mem (3 + inst.numVerts + inst.numVerts * inst.numVerts + (k + 1)) = pFin.val := by
    dsimp only [pFin, MWISInstance.parFin, jFin]
    rw [dite_eq_left (by omega), hlay.par_holds.get (k + 1) hp_idx]; rfl
  obtain ⟨hj_len_m, hj_pow_m, hj_blo, hj_bag⟩ := hlay.bags_holds jFin
  rw [hj_val] at hj_len_m hj_pow_m hj_blo
  obtain ⟨hj_tlen, hj_tlo, hj_tbl⟩ := hlay.tbl_holds jFin
  obtain ⟨hp_len_m, hp_pow_m, hp_blo, hp_bag⟩ := hlay.bags_holds pFin
  obtain ⟨hp_tlen, hp_tlo, hp_tbl⟩ := hlay.tbl_holds pFin
  have hj_len_le : (inst.bagAt jFin).length ≤ M := inst.bagAt_length_le jFin
  have hp_len_le : (inst.bagAt pFin).length ≤ M := inst.bagAt_length_le pFin
  have hj_pow_le : 2 ^ (inst.bagAt jFin).length ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide) hj_len_le
  have hp_pow_le : 2 ^ (inst.bagAt pFin).length ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide) hp_len_le
  let tblPLen := 2 ^ (inst.bagAt pFin).length
  let bestPtr := t.frontier
  let t_a := (Memory.spec 0).clientState t (Memory.alloc tblPLen)
  have hp_a : PreservesBelow t.frontier t t_a := preservesBelow_alloc t tblPLen
  have hlay_a : NodeLayout inst descBase tblList t_a := hlay.mono_frontier hp_a
  have hbest_init : HoldsIn bestPtr (List.replicate tblPLen 0) t_a := holdsIn_alloc_zero t tblPLen
  have hv_alloc : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (Memory.alloc tblPLen)) :=
    validHistory_alloc (hfit_fr.of_le (by dsimp only [tblPLen, M] at hp_pow_le ⊢; omega))
  let capB := B + (tblList jFin).foldl max 0
  let capO := (tblList pFin).foldl max 0
  have hsum_caps_le : capO + capB ≤ (n + 1) * M * W := by
    have h1 := prefixMaxSum_succ tblList hk
    have h2 : capO ≤ prefixMaxSum tblList k := foldl_max_le_prefixMaxSum tblList pFin (by omega)
    calc capO + capB
        ≤ prefixMaxSum tblList (k + 1) + B := by
          dsimp only [capO, capB, jFin] at h1 h2 ⊢
          omega
      _ ≤ (n - (k + 1)) * B + B := Nat.add_le_add_right hpfx B
      _ = (n - (k + 1) + 1) * B := by rw [Nat.succ_mul]
      _ ≤ (n + 1) * B := Nat.mul_le_mul_right B (by dsimp only [n]; omega)
      _ = (n + 1) * M * W := (Nat.mul_assoc (n + 1) M W).symm
  have hfit_capB : Fits w capB := hfit_val.of_le (by dsimp only [n, M, W] at hsum_caps_le; omega)
  have hfit_sum : Fits w (capO + capB) := hfit_val.of_le hsum_caps_le
  have hcand_le (mask : ℕ) (_ : mask < 2 ^ (inst.bagAt jFin).length) :
      forgetWeight inst.wt (inst.bagAt pFin) (inst.bagAt jFin) mask +
        (tblList jFin).getD mask 0 ≤ capB := by
    have hfw : forgetWeight inst.wt (inst.bagAt pFin) (inst.bagAt jFin) mask ≤ B :=
      (forgetWeight_le_foldl_max inst.weights (inst.bagAt pFin) (inst.bagAt jFin) mask
        (inst.weights_len ▸ inst.bagAt_mem_lt jFin)).trans (Nat.mul_le_mul_right W hj_len_le)
    have hfc : (tblList jFin).getD mask 0 ≤ (tblList jFin).foldl max 0 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : (tblList jFin)[mask]? with
      | none => exact Nat.zero_le _
      | some v => exact List.mem_le_foldl_max (List.mem_of_getElem? hget)
    dsimp only [capB]; omega
  let cpArgs : ChildPassArgs :=
    ⟨m, 3 + m, 3, t.mem (descBase + 4 * jFin.val), (inst.bagAt jFin).length,
      t.mem (descBase + 4 * jFin.val + 2), 2 ^ (inst.bagAt jFin).length,
      t.mem (descBase + 4 * pFin.val), (inst.bagAt pFin).length, bestPtr⟩
  obtain ⟨hv_cp, hfr_cp, hp_cp, hbest_cp, hc_cp⟩ :=
    childPassProg_spec (w := w) cpArgs (inst := inst)
      (LB := inst.bagAt jFin) (LP := inst.bagAt pFin) (tblB := tblList jFin)
    (initL := List.replicate tblPLen 0) (cap := capB) (s := t_a)
    hlay_a.adj_holds hlay.adj_holds.1 hlay_a.wt_holds hlay.wt_holds.1 rfl
    (hj_bag.mono_frontier hp_a) rfl (hj_blo.trans (le_trans (by omega) hlay.desc_hi))
    (inst.bagAt_mem_lt jFin) (hj_tbl.mono_frontier hp_a) hj_tlen
    (by simpa only [hj_tlen] using hj_tbl.1)
    (hp_bag.mono_frontier hp_a) rfl (hp_blo.trans (le_trans (by omega) hlay.desc_hi))
    hbest_init List.length_replicate
    (fun _ hx => List.eq_of_mem_replicate hx ▸ Nat.zero_le _) hcand_le hfit_capB
  let t_c := (Memory.spec 0).clientState t_a (childPassProg cpArgs)
  have hlay_c : NodeLayout inst descBase tblList t_c :=
    hlay.mono_frontier (hp_a.trans hp_cp)
  let bestL := childPassList inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
    (tblList jFin) (List.replicate tblPLen 0) (2 ^ (inst.bagAt jFin).length)
  have hbestL_le : ∀ x ∈ bestL, x ≤ capB :=
    mem_childPassList_le (fun _ hx => List.eq_of_mem_replicate hx ▸ Nat.zero_le _) hcand_le
  have hbestL_len : bestL.length = tblPLen := by
    rw [length_childPassList, List.length_replicate]
  have hp_mem_c (off : ℕ) (hoff : off < 4) :
      t_c.mem (descBase + 4 * pFin.val + off) = t.mem (descBase + 4 * pFin.val + off) :=
    (hp_a.trans hp_cp).2.2 _ (by have := hlay.desc_hi; have := pFin.isLt; omega)
  let ppArgs : ParentPassArgs :=
    ⟨t.mem (descBase + 4 * jFin.val), (inst.bagAt jFin).length,
      t.mem (descBase + 4 * pFin.val), (inst.bagAt pFin).length,
      t.mem (descBase + 4 * pFin.val + 2), tblPLen, bestPtr⟩
  obtain ⟨hv_pp, hfr_pp, hout_pp, hpfx_pp, hc_pp⟩ := parentPassProg_spec (w := w) ppArgs
    (LB := inst.bagAt jFin) (LP := inst.bagAt pFin) (oldL := tblList pFin) (bestL := bestL)
    (capO := capO) (capB := capB) (s := t_c)
    (hj_bag.mono_frontier (hp_a.trans hp_cp)) rfl
    (hj_blo.trans (le_trans (by omega) hp_tlo))
    (hp_bag.mono_frontier (hp_a.trans hp_cp)) rfl
    (hp_blo.trans (le_trans (by omega) hp_tlo))
    (hp_tbl.mono_frontier (hp_a.trans hp_cp)) hp_tlen rfl
    (by simpa only [hp_tlen] using hp_tbl.1)
    hbest_cp hbestL_len (fun _ hx => List.mem_le_foldl_max hx) hbestL_le hfit_sum
  let t_p := (Memory.spec 0).clientState t_c (parentPassProg ppArgs)
  have hlay_p : NodeLayout inst descBase
      (Function.update tblList pFin
        (parentPassPrefix (inst.bagAt jFin) (inst.bagAt pFin) (tblList pFin) bestL tblPLen))
      t_p :=
    hlay_c.update_table pFin _ (by rw [length_parentPassPrefix, hp_tlen]) hfr_pp
      (by simpa only [hp_mem_c 2 (by decide)] using hout_pp)
      (by simpa only [hp_mem_c 2 (by decide)] using hpfx_pp)
  have hpfx_next : prefixMaxSum
      (Function.update tblList pFin
        (parentPassPrefix (inst.bagAt jFin) (inst.bagAt pFin) (tblList pFin) bestL tblPLen))
      k ≤ (n - k) * B := by
    have hnewP_max : (parentPassPrefix (inst.bagAt jFin) (inst.bagAt pFin) (tblList pFin)
        bestL tblPLen).foldl max 0 ≤
          (tblList pFin).foldl max 0 + B + (tblList jFin).foldl max 0 :=
      (List.foldl_max_le (Nat.zero_le _) (mem_parentPassPrefix_le
        (fun _ hx => List.mem_le_foldl_max (a := 0) hx) hbestL_le)).trans
        (by dsimp only [capB]; omega)
    calc prefixMaxSum _ k
        ≤ (n - (k + 1) + 1) * B := by
          rw [Nat.succ_mul]
          exact (prefixMaxSum_update_le tblList hk pFin hp_lt _ hnewP_max).trans
            (Nat.add_le_add_right hpfx B)
      _ = (n - k) * B := by rw [show n - (k + 1) + 1 = n - k by omega]
  have hpar_lt_fr : a.parPtr + (k + 1) < t.frontier := by
    have h := hlay.par_holds.1
    rw [inst.parents_len] at h
    dsimp only [a]; omega
  have hdJ_lt (off : ℕ) (hoff : off < 4) : descBase + 4 * (k + 1) + off < t.frontier := by
    have := hlay.desc_hi; omega
  have hdP_lt (off : ℕ) (hoff : off < 4) : descBase + 4 * pFin.val + off < t.frontier := by
    have := hlay.desc_hi
    have := pFin.isLt
    omega
  have hcp : Memory.FramedTriple w ⟨clear t.mem t.frontier tblPLen, t.frontier + tblPLen⟩
      (childPassProg cpArgs) (memoryCost (childPassProg cpArgs) t_a) Set.univ fun r t' =>
        r = (Memory.spec 0).clientResult t_a (childPassProg cpArgs) ∧ t' = t_c :=
    Memory.FramedTriple.univ_of_realization hv_cp le_rfl rfl rfl
  have hpp := Memory.FramedTriple.univ_of_realization hv_pp le_rfl rfl rfl
  have hfit_alloc : Fits w (t.frontier + 2 ^ (inst.bagAt pFin).length) :=
    hfit_fr.of_le (by dsimp only [M] at hp_pow_le ⊢; omega)
  have hc_cp_M : memoryCost (childPassProg cpArgs) t_a ≤ 2 ^ M * (4 * M ^ 2 + 4 * M + 3) :=
    hc_cp.trans (Nat.mul_le_mul hj_pow_le (cp_cost_poly_le hj_len_le hp_len_le))
  have hc_pp_M : memoryCost (parentPassProg ppArgs) t_c ≤ 2 ^ M * (M ^ 2 + M + 3) :=
    hc_pp.trans (Nat.mul_le_mul hp_pow_le (pp_cost_poly_le hj_len_le hp_len_le))
  have hsum_pow := step_pow_sum_le hp_pow_le M
  have hft : Memory.FramedTriple w t (processNodeStep (a, k + 1))
      (2 ^ M * (5 * M ^ 2 + 5 * M + 7) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) Set.univ
      fun r t' => r = k ∧ t' = t_p := by
    unfold processNodeStep
    dsimp only
    apply Memory.FramedTriple.read_bind hpar_lt_fr
    rw [hp_read]
    apply Memory.FramedTriple.read_bind (by simpa only [Nat.add_zero] using hdJ_lt 0 (by decide))
    apply Memory.FramedTriple.read_bind (hdJ_lt 1 (by decide))
    apply Memory.FramedTriple.read_bind (hdJ_lt 2 (by decide))
    apply Memory.FramedTriple.read_bind (hdJ_lt 3 (by decide))
    apply Memory.FramedTriple.read_bind (by simpa only [Nat.add_zero] using hdP_lt 0 (by decide))
    apply Memory.FramedTriple.read_bind (hdP_lt 1 (by decide))
    apply Memory.FramedTriple.read_bind (hdP_lt 2 (by decide))
    apply Memory.FramedTriple.read_bind (hdP_lt 3 (by decide))
    rw [hj_len_m, hj_pow_m, hp_len_m, hp_pow_m]
    framed_triple
  obtain ⟨hv_step, hc_step, -, hres, hst_eq⟩ := framedTriple_iff_realization.mp hft
  refine ⟨hv_step, hres, ?_,
    by rw [hst_eq]; exact hlay_p, hpfx_next, hc_step.trans (by dsimp only [M]; omega),
    fun h4 => ?_⟩
  · rw [hst_eq, hfr_pp, hfr_cp]
    exact Nat.add_le_add_left hp_pow_le _
  · have h2 : Fits w 2 := h4.of_le (by decide)
    have hfit_tfr : Fits w t.frontier := hfit_fr.of_le (Nat.le_add_right _ _)
    dsimp only [a]
    rw [hp_read, hj_len_m, hj_pow_m, hp_len_m, hp_pow_m]
    have hdJ_f (off : ℕ) (h : off < 4) : Fits w (descBase + 4 * (k + 1) + off) ∧ Fits w 4 :=
      ⟨hfit_tfr.of_le (hdJ_lt off h).le, h4⟩
    have hdP_f (off : ℕ) (h : off < 4) : Fits w (descBase + 4 * pFin.val + off) ∧ Fits w 4 :=
      ⟨hfit_tfr.of_le (hdP_lt off h).le, h4⟩
    have hcp_safe : ChildPassPre w cpArgs t_a :=
      ⟨h2, inst.numVerts, inst.adjMatrix, inst.weights,
        inst.bagAt jFin, inst.bagAt pFin, tblList jFin, List.replicate tblPLen 0, capB,
        inst.adjMatrix_len, inst.weights_len, rfl,
        hlay_a.adj_holds, hlay.adj_holds.1,
        hlay_a.wt_holds, hlay.wt_holds.1,
        hj_bag.mono_frontier hp_a, rfl, hj_blo.trans (le_trans (by omega) hlay.desc_hi),
        inst.bagAt_mem_lt jFin, hj_tbl.mono_frontier hp_a, hj_tlen,
        by simpa only [hj_tlen] using hj_tbl.1,
        hp_bag.mono_frontier hp_a, rfl, hp_blo.trans (le_trans (by omega) hlay.desc_hi),
        hbest_init, List.length_replicate,
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hj_len_le) _,
        hfit_tfr.of_le (inst.adjMatrix_len ▸ hlay.adj_holds.1),
        hfit_tfr.of_le (inst.weights_len ▸ hlay.wt_holds.1),
        hfit_tfr.of_le hj_bag.1,
        hfit_tfr.of_le (by simpa only [hj_tlen] using hj_tbl.1),
        hfit_tfr.of_le hp_bag.1,
        hfit_fr.of_le (le_trans hp_pow_le (Nat.le_add_left _ _)),
        hfit_fr.of_le (Nat.add_le_add_left hp_pow_le _), hfit_capB⟩
    have hpp_safe : ParentPassPre w ppArgs t_c :=
      ⟨h2, inst.bagAt jFin, inst.bagAt pFin, tblList pFin, bestL, capO, capB,
        hj_bag.mono_frontier (hp_a.trans hp_cp), rfl,
        hj_blo.trans (le_trans (by omega) hp_tlo),
        hp_bag.mono_frontier (hp_a.trans hp_cp), rfl,
        hp_blo.trans (le_trans (by omega) hp_tlo),
        hp_tbl.mono_frontier (hp_a.trans hp_cp), hp_tlen, rfl,
        by simpa only [hp_tlen] using hp_tbl.1,
        hbest_cp, hbestL_len, le_rfl, List.foldl_max_le (Nat.zero_le _) hbestL_le,
        hfit_tfr.of_le hj_bag.1,
        hfit_tfr.of_le hp_bag.1,
        hfit_tfr.of_le (by simpa only [hp_tlen] using hp_tbl.1),
        hfit_fr.of_le (le_trans hp_pow_le (Nat.le_add_left _ _)),
        hfit_fr.of_le (Nat.add_le_add_left hp_pow_le _),
        hfit_sum⟩
    exact ⟨hfit_tfr.of_le (by dsimp only [a] at hpar_lt_fr; omega),
      by simpa only [Nat.add_zero] using hdJ_f 0 (by decide), hdJ_f 1 (by decide),
      hdJ_f 2 (by decide), hdJ_f 3 (by decide),
      by simpa only [Nat.add_zero] using hdP_f 0 (by decide), hdP_f 1 (by decide),
      hdP_f 2 (by decide), hdP_f 3 (by decide), hcp_safe, hpp_safe, by omega⟩

/-- Layout preservation, telescoping table-entry bound, agreement with `tablesInst`, and cost bound
for `processNodesProg`. -/
theorem processNodesProg_spec {w : ℕ} (inst : MWISInstance) (descBase : ℕ)
    {s₁ : Memory.State}
    (hlay₁ : NodeLayout inst descBase
      (fun i => List.replicate (2 ^ (inst.bagAt i).length) 0) s₁)
    (hfit_peak : Fits w (s₁.frontier + inst.numNodes * 2 ^ inst.maxBagLen))
    (hfit_val : Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight)) :
    let m := inst.numVerts
    let n := inst.numNodes
    let M := inst.maxBagLen
    let args : ProcessNodesArgs := ⟨m, 3 + m, 3, 3 + m + m * m, descBase, n⟩
    let s₂ := (Memory.spec 0).clientState s₁ (processNodesProg args)
    (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (processNodesProg args)) ∧
    s₂.frontier ≤ s₁.frontier + n * 2 ^ M ∧
    (∃ tblFinal : Fin (n + 1) → List ℕ,
      NodeLayout inst descBase tblFinal s₂ ∧
      prefixMaxSum tblFinal 0 ≤ n * (M * inst.maxWeight) ∧
      (∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
        (tblFinal i).getD s 0 =
          (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt n)[i].getD s 0)) ∧
    memoryCost (processNodesProg args) s₁ ≤
      n * (10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7)) := by
  let m := inst.numVerts
  let n := inst.numNodes
  let M := inst.maxBagLen
  let B := M * inst.maxWeight
  let args : ProcessNodesArgs := ⟨m, 3 + m, 3, 3 + m + m * m, descBase, n⟩
  let Qf (t : Memory.State) : Prop := t.frontier ≤ s₁.frontier + n * 2 ^ M ∧
    ∃ tblFinal : Fin (n + 1) → List ℕ,
      NodeLayout inst descBase tblFinal t ∧ prefixMaxSum tblFinal 0 ≤ n * B ∧
      (∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
        (tblFinal i).getD s 0 =
          (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt n)[i].getD s 0)
  obtain ⟨-, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s₁) (body := processNodeStep)
    (c := 10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7)) (S := Set.univ) (safe := fun _ _ _ => True)
    (d := args) (n := n) (a₀ := n) (Q := fun _ t => Qf t)
    (fun j cur t => cur = n - j ∧ t.frontier ≤ s₁.frontier + j * 2 ^ M ∧
      ∃ tblList : Fin (n + 1) → List ℕ, NodeLayout inst descBase tblList t ∧
        prefixMaxSum tblList (n - j) ≤ j * B ∧
        ∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
          (tblList i).getD s 0 =
            (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt j)[i].getD s 0)
    ⟨rfl, by simp, _, hlay₁, (prefixMaxSum_replicate_zero _ _).trans_le (Nat.zero_le _),
      fun i s hs => by
        simp [tablesInst_zero, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hs]⟩
    (fun j hj cur st ⟨hcur, hfr, tblList, hlay, hpfx, hagree⟩ _ => ⟨trivial, by
      obtain ⟨k, hk_eq⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      have hk : k + 1 ≤ n := by omega
      rw [hk_eq] at hcur hpfx
      subst hcur
      obtain rfl : j = n - (k + 1) := by omega
      have hfr_sub : st.frontier + 2 ^ M ≤ s₁.frontier + (n - (k + 1) + 1) * 2 ^ M :=
        (Nat.add_le_add_right hfr _).trans_eq (by rw [Nat.add_assoc, ← Nat.succ_mul])
      have hfit_fr : Fits w (st.frontier + 2 ^ M) := hfit_peak.of_le
        (hfr_sub.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
      obtain ⟨hv_step, hres_step, hfr_step, hlay_next, hpfx_next, hc_step, _⟩ :=
        processNodeStep_full (w := w) inst descBase rfl hk hlay hpfx hfit_fr hfit_val
      let jFin : Fin (n + 1) := ⟨k + 1, by omega⟩
      let pFin := inst.parFin jFin
      let bestL := childPassList inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
        (tblList jFin) (List.replicate (2 ^ (inst.bagAt pFin).length) 0)
        (2 ^ (inst.bagAt jFin).length)
      let newTblP := parentPassPrefix (inst.bagAt jFin) (inst.bagAt pFin)
        (tblList pFin) bestL (2 ^ (inst.bagAt pFin).length)
      let tblList' := Function.update tblList pFin newTblP
      have hagree_next (i : Fin (n + 1)) (s : ℕ) (hs : s < 2 ^ (inst.bagAt i).length) :
          (tblList' i).getD s 0 = (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt
            (n - (k + 1) + 1))[i].getD s 0 := by
        have hj_ofNat : Fin.ofNat (n + 1) (n - (n - (k + 1))) = jFin := Fin.ext <| by
          rw [Fin.val_ofNat, show n - (n - (k + 1)) = k + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [tablesInst_succ]
        simp only [hj_ofNat]
        dsimp only [tblList']
        rcases eq_or_ne i pFin with rfl | hip
        · have hs_lt_old : s < (tblList pFin).length := (hlay.tbl_holds pFin).1.symm ▸ hs
          have hold_eq : (tblList pFin)[s] =
              (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt
                (n - (k + 1)))[pFin].getD s 0 := by
            rw [← hagree pFin s hs, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hs_lt_old, Option.getD_some]
          rw [Function.update_self, Fin.getElem_fin, Vector.getElem_set_self,
            getD_parentPass_raw _ _ _ _ hs,
            getD_parentPassPrefix _ _ _ _ hs_lt_old hs, hold_eq,
            getD_childPassList_eq inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
              (tblList jFin) _ (2 ^ (inst.bagAt jFin).length) (hagree jFin) _
              (restrictMask_lt_two_pow _ _ s)]
        · rw [Function.update_of_ne hip, Fin.getElem_fin,
            Vector.getElem_set_ne _ _ fun h => hip (Fin.ext h).symm]
          exact hagree i s hs
      refine (Memory.FramedTriple.univ_of_realization hv_step hc_step rfl rfl).mono le_rfl
        fun r t' ⟨hr, ht⟩ => ?_
      subst hr ht
      refine ⟨by rw [hres_step]; omega, hfr_step.trans hfr_sub, tblList', hlay_next, ?_,
        hagree_next⟩
      rw [show n - (n - (k + 1) + 1) = k by omega, show n - (k + 1) + 1 = n - k by omega]
      exact hpfx_next⟩)
    fun _ t ⟨_, hfr, tblList, hlay, hpfx, hagree⟩ _ =>
      ⟨hfr, tblList, hlay, by rw [Nat.sub_self] at hpfx; exact hpfx, hagree⟩
  have hft : Memory.FramedTriple w s₁ (processNodesProg args)
      (n * (10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7))) Set.univ fun _ t => Qf t :=
    Memory.FramedTriple.mono (Memory.FramedTriple.call (c₂ := 0) hloop subset_rfl
      fun _ _ h _ => Memory.FramedTriple.pure h) (by rw [Nat.add_zero, Nat.mul_comm _ n])
      fun _ _ => id
  obtain ⟨hv, hc, -, hfr, hfin⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hfr, hfin, hc⟩

/-- Exact-basis Word-RAM realization certificate for `processNodesProg`. -/
theorem processNodesProg_realizes :
    Realizes .exact processNodesProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 4 ∧
        ∃ (inst : MWISInstance) (tblList : Fin (inst.numNodes + 1) → List ℕ),
          args.numVerts = inst.numVerts ∧
          args.adjPtr = 3 + inst.numVerts ∧
          args.wtPtr = 3 ∧
          args.parPtr = 3 + inst.numVerts + inst.numVerts * inst.numVerts ∧
          args.numNodes = inst.numNodes ∧
          NodeLayout inst args.descBase tblList s ∧
          prefixMaxSum tblList inst.numNodes = 0 ∧
          Fits w (s.frontier + inst.numNodes * 2 ^ inst.maxBagLen) ∧
          Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight))
      (fun _ _ => 0) := by
  unfold processNodesProg
  realize [childPassProg_realizes, parentPassProg_realizes]
  obtain ⟨h4, inst, tblInit, hnv, hadjP, hwtP, hparP, hnn, hlay₀, hpfx₀, hfit_peak, hfit_val⟩ := h
  rcases d with ⟨_, _, _, _, descBase, _⟩
  dsimp only at hnv hadjP hwtP hparP hnn
  subst hnv hadjP hwtP hparP hnn
  let M := inst.maxBagLen
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (curNode : ℕ) (t : Memory.State) =>
      j ≤ inst.numNodes ∧ curNode = j ∧
      t.frontier ≤ s.frontier + (inst.numNodes - j) * 2 ^ M ∧
      ∃ tblList : Fin (inst.numNodes + 1) → List ℕ,
        NodeLayout inst descBase tblList t ∧
        prefixMaxSum tblList j ≤ (inst.numNodes - j) * (M * inst.maxWeight))
    (fun j curNode t ⟨hj_le, hcur_eq, hfr_t, tblList, hlay_t, hpfx_t⟩ => ?_)
    ⟨le_rfl, rfl, Nat.le_add_right _ _, tblInit, hlay₀, hpfx₀.le.trans (Nat.zero_le _)⟩
  subst hcur_eq
  have hfr_sub : t.frontier + 2 ^ M ≤ s.frontier + (inst.numNodes - j) * 2 ^ M := by
    calc t.frontier + 2 ^ M
        ≤ (s.frontier + (inst.numNodes - (j + 1)) * 2 ^ M) + 2 ^ M := Nat.add_le_add_right hfr_t _
      _ = s.frontier + (inst.numNodes - (j + 1) + 1) * 2 ^ M := by
          rw [Nat.add_assoc, ← Nat.succ_mul]
      _ = s.frontier + (inst.numNodes - j) * 2 ^ M := by
          rw [show inst.numNodes - (j + 1) + 1 = inst.numNodes - j by omega]
  have hfit_fr : Fits w (t.frontier + 2 ^ M) := hfit_peak.of_le
    (hfr_sub.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
  obtain ⟨_, hres_s, hfr_s, hlay_s, hpfx_s, _, hsafe_fn⟩ :=
    processNodeStep_full (w := w) inst descBase rfl hj_le hlay_t hpfx_t hfit_fr hfit_val
  exact ⟨hsafe_fn h4, Nat.le_of_succ_le hj_le, hres_s, hfr_s.trans hfr_sub, _, hlay_s, hpfx_s⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
