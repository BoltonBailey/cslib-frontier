/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Internal
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Hopcroft–Karp iterative DFS frame and single-step transitions

Pure accumulator/potential lemmas for `hkDfs` and `hkDfsRoots`, augmenting-path copy helper
`copyAugCode` (loop body `copyAugBody`), stack-frame invariant `DfsFrame`, and single-step
symbolic-execution theorems (`exec_dfsStep_pop`, `exec_dfsStep_skip`, `exec_dfsStep_accept`,
`exec_dfsStep_push`) for the explicit-stack depth-first search loop `dfsLoop` ([HopcroftKarp1973];
[CLRS2009], Problem 26-6).

The loop's code (`dfsLoop`, `dfsStepBody`, `copyAugCode`, `copyAugBody`) is exposed, so that callers
in other modules can decide which registers it writes (`Cslib.WordRAM.Code.Preserves`) and use
`wram_call … framed` and `Cslib.WordRAM.ExecWithin.regs_eq`.

## Main definitions

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.VisCovers`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.dfsPot`: pure visited-coverage and DFS potential.
* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.dfsStepBody`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.dfsLoop`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.DfsFrame`: explicit-stack DFS loop and frame.

## Main results

* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.hkDfs_pure_props`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.hkDfsRoots_nodup_snd`: pure invariants of `hkDfs`.
* `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_dfsStep_pop`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_dfsStep_skip`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_dfsStep_accept`,
  `Cslib.Algorithms.WordRAM.HopcroftKarp.Internal.exec_dfsStep_push`: single-step transitions of
  `dfsStepBody`.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.HopcroftKarp.Internal

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.HopcroftKarp.Reg

/-! ## Pure DFS accumulator, coverage, and potential lemmas -/

private theorem hkDfsLevel_acc {m r : ℕ} (G : Fin m × Fin r → Bool)
    (mate : Vector (Option (Fin m)) r) (dist : Vector (Option ℕ) m)
    (accept : Bool) (i : ℕ)
    (next : Fin m → Vector Bool r → List (Fin m × Fin r) →
      Vector Bool r × Option (List (Fin m × Fin r)))
    (hnext : ∀ w₀ vis₀ acc₀, next w₀ vis₀ acc₀ =
      ((next w₀ vis₀ []).1, (next w₀ vis₀ []).2.map (· ++ acc₀)))
    (u : Fin m) (vs : List (Fin r)) (vis : Vector Bool r) (acc₀ : List (Fin m × Fin r)) :
    hkDfsLevel G mate dist accept i next u vs vis acc₀ =
      ((hkDfsLevel G mate dist accept i next u vs vis []).1,
        (hkDfsLevel G mate dist accept i next u vs vis []).2.map (· ++ acc₀)) := by
  induction vs generalizing vis with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [hkDfsLevel]
    split
    · cases vget mate v with
      | none => dsimp only; split <;> simp [ih]
      | some w₀ =>
        dsimp only
        split
        · rw [hnext w₀ (vset vis v true) acc₀]
          cases (next w₀ (vset vis v true) []).2 <;> simp [ih]
        · exact ih vis
    · exact ih vis

theorem hkDfs_acc {m r : ℕ} (G : Fin m × Fin r → Bool) (adj : Fin m → List (Fin r))
    (mate : Vector (Option (Fin m)) r) (dist : Vector (Option ℕ) m) :
    ∀ (f i : ℕ) (u : Fin m) (vis : Vector Bool r) (acc₀ : List (Fin m × Fin r)),
      hkDfs G adj mate dist f i u vis acc₀ =
        ((hkDfs G adj mate dist f i u vis []).1,
          (hkDfs G adj mate dist f i u vis []).2.map (· ++ acc₀))
  | 0, i, u, vis, acc₀ =>
    hkDfsLevel_acc G mate dist true i (fun _ vis _ => (vis, none)) (fun _ _ _ => rfl)
      u (adj u) vis acc₀
  | f + 1, i, u, vis, acc₀ =>
    hkDfsLevel_acc G mate dist false i (hkDfs G adj mate dist f (i + 1))
      (hkDfs_acc G adj mate dist f (i + 1)) u (adj u) vis acc₀

/-- Remaining-depth continuation supplied to `hkDfsLevel` for the recursive `hkDfs` call. -/
@[expose] def dfsNext {m r : ℕ} (G : Fin m × Fin r → Bool) (adj : Fin m → List (Fin r))
    (mate : Vector (Option (Fin m)) r) (dist : Vector (Option ℕ) m) :
    ℕ → ℕ → Fin m → Vector Bool r → List (Fin m × Fin r) →
      Vector Bool r × Option (List (Fin m × Fin r))
  | 0, _, _, vis, _ => (vis, none)
  | f + 1, i, w₀, vis, acc₀ => hkDfs G adj mate dist f (i + 1) w₀ vis acc₀

theorem hkDfs_eq_dfsLevel {m r : ℕ} (G : Fin m × Fin r → Bool)
    (adj : Fin m → List (Fin r)) (mate : Vector (Option (Fin m)) r)
    (dist : Vector (Option ℕ) m) (f i : ℕ) (u : Fin m) (vis : Vector Bool r)
    (acc₀ : List (Fin m × Fin r)) :
    hkDfs G adj mate dist f i u vis acc₀ =
      hkDfsLevel G mate dist (decide (f = 0)) i
        (dfsNext G adj mate dist f i) u (adj u) vis acc₀ := by
  cases f <;> rfl

/-- `ps` has pairwise distinct right endpoints, each marked `true` in `vis`. -/
@[expose] def VisCovers {m r : ℕ} (vis : Vector Bool r) (ps : List (Fin m × Fin r)) : Prop :=
  (ps.map Prod.snd).Nodup ∧ ∀ e ∈ ps, vget vis e.2 = true

theorem VisCovers.mono {m r : ℕ} {vis vis' : Vector Bool r} {ps : List (Fin m × Fin r)}
    (h : VisCovers vis ps) (hle : ∀ x, vget vis x = true → vget vis' x = true) :
    VisCovers vis' ps :=
  ⟨h.1, fun e he => hle e.2 (h.2 e he)⟩

theorem VisCovers.snoc {m r : ℕ} {vis : Vector Bool r} {ps : List (Fin m × Fin r)}
    (h : VisCovers vis ps) (u : Fin m) {v : Fin r} (hv : vget vis v = false) :
    VisCovers (vset vis v true) (ps ++ [(u, v)]) := by
  have hv_not : v ∉ ps.map Prod.snd := fun hm =>
    let ⟨e, he, heq⟩ := List.mem_map.mp hm
    Bool.false_ne_true (hv.symm.trans (heq ▸ h.2 e he))
  refine ⟨by simpa [List.concat_eq_append] using h.1.concat hv_not, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · rw [vget_vset_ne _ _ fun (heq : v = e.2) => hv_not (heq ▸ List.mem_map_of_mem he)]
    exact h.2 e he
  · exact (List.mem_singleton.mp he) ▸ vget_vset_self vis v true

theorem VisCovers.length_le {m r : ℕ} {vis : Vector Bool r} {ps : List (Fin m × Fin r)}
    (h : VisCovers vis ps) : ps.length ≤ r := by
  simpa using h.1.length_le_card

/-- Per-vertex instruction-potential weight assigned to an unvisited right vertex `v`. -/
@[expose] def dfsVertWeight (inst : SparseInstance) (mate : Vector (Option (Fin inst.m)) inst.r)
    (v : Fin inst.r) : ℕ :=
  38 * hkDfsCost inst.adj mate v + 14

/-- Remaining DFS work potential summed over unvisited (`false`) entries of `vis`. -/
@[expose] def dfsPot (inst : SparseInstance) (mate : Vector (Option (Fin inst.m)) inst.r)
    (vis : Vector Bool inst.r) : ℕ :=
  vecPotential (fun b : Bool => b = false) (dfsVertWeight inst mate) vis

theorem dfsPot_vset_true {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {vis : Vector Bool inst.r} {v : Fin inst.r}
    (hv : vget vis v = false) :
    dfsPot inst mate (vset vis v true) + dfsVertWeight inst mate v = dfsPot inst mate vis :=
  vecPotential_vset_add hv (by simp)

theorem dfsPot_replicate_le {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r}
    (hM : IsMatching inst.graph (mateMatching mate)) :
    dfsPot inst mate (Vector.replicate inst.r false) ≤ 38 * inst.numEdges + 14 * inst.r := by
  have hcost := vecPotential_replicate_le (adj := inst.adj) hM
  have h14 : (∑ _ ∈ Finset.univ.filter
      (fun v : Fin inst.r => vget (Vector.replicate inst.r false) v = false), 14) ≤ 14 * inst.r :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by simp [Nat.mul_comm])
  simp only [dfsPot, vecPotential, dfsVertWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    at hcost ⊢
  change _ ≤ 38 * bipAdjSteps inst.adj + 14 * inst.r; omega

theorem hkDfsLevel_pure_props {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    (f d : ℕ)
    (hnext : ∀ (w₀ : Fin inst.m) (vis₀ : Vector Bool inst.r)
        (ps : List (Fin inst.m × Fin inst.r)),
      VisCovers vis₀ ps →
      (∀ x, vget vis₀ x = true →
        vget (dfsNext inst.graph inst.adj mate dist f d w₀ vis₀ []).1 x = true) ∧
      dfsPot inst mate (dfsNext inst.graph inst.adj mate dist f d w₀ vis₀ []).1 ≤
        dfsPot inst mate vis₀ ∧
      match (dfsNext inst.graph inst.adj mate dist f d w₀ vis₀ []).2 with
      | some qw =>
        VisCovers (dfsNext inst.graph inst.adj mate dist f d w₀ vis₀ []).1 (ps ++ qw) ∧
          qw.length = f
      | none =>
        VisCovers (dfsNext inst.graph inst.adj mate dist f d w₀ vis₀ []).1 ps)
    (u : Fin inst.m) (vs : List (Fin inst.r)) (vis : Vector Bool inst.r)
    (ps : List (Fin inst.m × Fin inst.r)) (hcovers : VisCovers vis ps) :
    (∀ x, vget vis x = true →
      vget (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
        (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).1 x = true) ∧
      dfsPot inst mate (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
        (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).1 ≤ dfsPot inst mate vis ∧
      match (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
          (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).2 with
      | some q =>
        VisCovers (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
          (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).1 (ps ++ q) ∧
          q.length = f + 1
      | none =>
        VisCovers (hkDfsLevel inst.graph mate dist (decide (f = 0)) d
          (dfsNext inst.graph inst.adj mate dist f d) u vs vis []).1 ps := by
  induction vs generalizing vis ps with
  | nil => exact ⟨fun _ h => h, le_refl _, hcovers⟩
  | cons v vs ih =>
    dsimp only [hkDfsLevel]
    split
    · next hc =>
      have hpot_v := dfsPot_vset_true (inst := inst) (mate := mate) hc.2
      have hvset (x : Fin inst.r) (hx : vget vis x = true) : vget (vset vis v true) x = true :=
        (eq_or_ne x v).elim (fun h => h ▸ vget_vset_self vis x true)
          fun hne => by rwa [vget_vset_ne _ _ hne.symm]
      cases vget mate v with
      | none =>
        dsimp only
        split
        · next ha =>
          obtain rfl : f = 0 := of_decide_eq_true ha
          exact ⟨hvset, by dsimp only; omega, hcovers.snoc u hc.2, rfl⟩
        · exact ih vis ps hcovers
      | some w₀ =>
        dsimp only
        split
        · obtain ⟨hmono_w, hpot_w, hres_w⟩ :=
            hnext w₀ (vset vis v true) (ps ++ [(u, v)]) (hcovers.snoc u hc.2)
          cases hrw : (dfsNext inst.graph inst.adj mate dist f d w₀ (vset vis v true) []).2 with
          | some qw =>
            simp only [hrw] at hres_w ⊢
            exact ⟨fun x hx => hmono_w x (hvset x hx), by omega,
              by simpa [List.append_assoc] using hres_w.1, by simp [hres_w.2]⟩
          | none =>
            simp only [hrw] at hres_w ⊢
            obtain ⟨hm2, hp2, hr2⟩ := ih _ ps (hcovers.mono fun x hx => hmono_w x (hvset x hx))
            exact ⟨fun x hx => hm2 x (hmono_w x (hvset x hx)), by omega, hr2⟩
        · exact ih vis ps hcovers
    · exact ih vis ps hcovers

theorem hkDfs_pure_props {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m} :
    ∀ (f d : ℕ) (u : Fin inst.m) (vis : Vector Bool inst.r)
      (ps : List (Fin inst.m × Fin inst.r)),
      VisCovers vis ps →
      (∀ x, vget vis x = true →
        vget (hkDfs inst.graph inst.adj mate dist f d u vis []).1 x = true) ∧
        dfsPot inst mate (hkDfs inst.graph inst.adj mate dist f d u vis []).1 ≤
          dfsPot inst mate vis ∧
        match (hkDfs inst.graph inst.adj mate dist f d u vis []).2 with
        | some q =>
          VisCovers (hkDfs inst.graph inst.adj mate dist f d u vis []).1 (ps ++ q) ∧
            q.length = f + 1
        | none =>
          VisCovers (hkDfs inst.graph inst.adj mate dist f d u vis []).1 ps
  | 0, d, u, vis, ps, hcovers =>
    hkDfs_eq_dfsLevel .. ▸ hkDfsLevel_pure_props 0 d
      (fun _ _ _ hc => ⟨fun _ h => h, le_refl _, hc⟩) u (inst.adj u) vis ps hcovers
  | f + 1, d, u, vis, ps, hcovers =>
    hkDfs_eq_dfsLevel .. ▸ hkDfsLevel_pure_props (f + 1) d (hkDfs_pure_props f (d + 1))
      u (inst.adj u) vis ps hcovers

theorem hkDfsRoots_nodup_snd {inst : SparseInstance}
    (mate : Vector (Option (Fin inst.m)) inst.r) (dist : Vector (Option ℕ) inst.m) (k : ℕ) :
    ∀ (us : List (Fin inst.m)) (vis : Vector Bool inst.r)
      (acc₀ : List (Fin inst.m × Fin inst.r)),
      VisCovers vis acc₀ →
      ((hkDfsRoots inst.graph inst.adj mate dist k us vis acc₀).map Prod.snd).Nodup
  | [], _, _, hc => hc.1
  | u :: us, vis, acc₀, hc => by
    simp only [hkDfsRoots]
    split_ifs with hd
    · rw [hkDfs_acc]
      obtain ⟨_, _, hres⟩ := hkDfs_pure_props (inst := inst) (mate := mate) (dist := dist)
        k 0 u vis acc₀ hc
      cases hr : (hkDfs inst.graph inst.adj mate dist k 0 u vis []).2 with
      | none => exact hkDfsRoots_nodup_snd mate dist k us _ acc₀ (by simpa only [hr] using hres)
      | some q =>
        rw [hr] at hres
        exact hkDfsRoots_nodup_snd mate dist k us _ (q ++ acc₀)
          ⟨(List.perm_append_comm.map Prod.snd).nodup_iff.mpr hres.1.1,
            fun e he => hres.1.2 e (List.perm_append_comm.subset he)⟩
    · exact hkDfsRoots_nodup_snd mate dist k us vis acc₀ hc

/-! ## DFS memory predicates and `copyAugCode` -/

/-- In-memory DFS visited-flag table `vis[0..r)` starting at `bVis`. -/
@[expose] def VisMem (inst : SparseInstance) (bOff : ℕ) (vis : Vector Bool inst.r)
    (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin inst.r,
    mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v.val) =
      if vget vis v = true then 1 else 0

theorem VisMem.of_outside {inst : SparseInstance} {bOff : ℕ}
    {vis : Vector Bool inst.r} {mem mem' : ℕ → ℕ}
    (h : VisMem inst bOff vis mem)
    (hf : ∀ a, bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
        a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m → mem' a = mem a) :
    VisMem inst bOff vis mem' :=
  fun v => (hf _ ⟨by omega, by have := v.isLt; omega⟩).trans (h v)

theorem VisMem.vset_true {inst : SparseInstance} {bOff : ℕ}
    {vis : Vector Bool inst.r} {mem mem' : ℕ → ℕ}
    (h : VisMem inst bOff vis mem) (v : Fin inst.r)
    (hself : mem' (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v.val) = 1)
    (hother : ∀ v₀ : Fin inst.r, v₀ ≠ v →
      mem' (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v₀.val) =
        mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v₀.val)) :
    VisMem inst bOff (vset vis v true) mem' := by
  intro v₀
  rcases eq_or_ne v₀ v with rfl | hne
  · simpa using hself
  · rw [hother v₀ hne, vget_vset_ne _ _ hne.symm]
    exact h v₀

private theorem VisMem.mem_eq_zero {inst : SparseInstance} {bOff : ℕ}
    {vis : Vector Bool inst.r} {mem : ℕ → ℕ} (h : VisMem inst bOff vis mem) {v : Fin inst.r}
    (hvv : vget vis v = false) :
    mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v.val) = 0 := by
  rw [h v, ite_eq_right (by simp [hvv])]

/-- In-memory phase rematch pairs `augU[0..ps.length)` and `augV[0..ps.length)`. -/
@[expose] def AugMem (inst : SparseInstance) (bOff : ℕ) (ps : List (Fin inst.m × Fin inst.r))
    (mem : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < ps.length) →
    mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6 + i) = (ps[i]'hi).1.val ∧
    mem (bOff + inst.m + 1 + inst.numEdges + 3 * inst.r + 6 * inst.m + 6 + i) = (ps[i]'hi).2.val

theorem AugMem.of_outside {inst : SparseInstance} {bOff : ℕ}
    {ps : List (Fin inst.m × Fin inst.r)} {mem mem' : ℕ → ℕ}
    (h : AugMem inst bOff ps mem) (hlen : ps.length ≤ inst.r)
    (hf : ∀ a, bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6 ≤ a ∧
        a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6 → mem' a = mem a) :
    AugMem inst bOff ps mem' :=
  fun i hi =>
    ⟨(hf _ ⟨by omega, by omega⟩).trans (h i hi).1, (hf _ ⟨by omega, by omega⟩).trans (h i hi).2⟩

/-- One step of `copyAugCode`: append stack pair `idx` to the collected augmenting pairs. -/
@[expose] def copyAugBody : Code .standard 34 := ram[
  addr ← bStackUReg + idx; val ← *addr;
  addr ← bAugUReg + augLen; *addr ← val;
  addr ← bStackVReg + idx; val ← *addr;
  addr ← bAugVReg + augLen; *addr ← val;
  augLen ← augLen + one;
  idx ← idx + one ]

/-- Append the stack pairs `0, …, rk` (the augmenting path just found) to the collected pairs. -/
@[expose] def copyAugCode : Code .standard 34 :=
  .seq (ram[ limit ← rk + one; idx ← #0 ])
    (.loop (.lt idx limit) copyAugBody)

private theorem copyAugBody_preserves : ∀ i : Fin 34, i.val < 26 → copyAugBody.Preserves i := by
  decide +kernel

private theorem exec_copyAugCode {w bOff k : ℕ} {inst : SparseInstance}
    (augPairs stackPairs : List (Fin inst.m × Fin inst.r))
    (x : Data 34) (hb : BaseRegs inst bOff x)
    (hrk : x.regs rk = k)
    (haugLen : x.regs augLen = augPairs.length)
    (hact : x.regs active = 1)
    (hlen_st : stackPairs.length = k + 1)
    (hk_le : k ≤ inst.m + 1)
    (haug_fit : augPairs.length + (k + 1) ≤ inst.r)
    (haugM : AugMem inst bOff augPairs x.mem)
    (hstackM : ∀ i : ℕ, (hi : i < k + 1) →
      x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
        (stackPairs[i]'(by omega)).1.val ∧
      x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
        (stackPairs[i]'(by omega)).2.val)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y, ExecWithin w copyAugCode x y (12 * (k + 1) + 4) ∧
      (∀ i : Fin 34, i.val < 26 → y.regs i = x.regs i) ∧
      y.regs active = 1 ∧
      y.regs augLen = (augPairs ++ stackPairs).length ∧
      AugMem inst bOff (augPairs ++ stackPairs) y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6 ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        y.mem a = x.mem a) := by
  wram_exec * [copyAugCode]
  let P (t : ℕ) (y : Data 34) : Prop :=
    y.regs augLen = augPairs.length + t ∧
      AugMem inst bOff (augPairs ++ stackPairs.take t) y.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6 ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        y.mem a = x.mem a)
  wram_loop_count P limit (k + 1) cost 10 [haugLen, haugM, List.take_zero, List.append_nil]
  · intro t hlt v m hidx ⟨hal_y, haug_y, hf_y⟩
    have hlt_st : t < stackPairs.length := by omega
    have hsu : m (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + t) =
        (stackPairs[t]'hlt_st).1.val := (hf_y _ (by omega)).trans (hstackM t hlt).1
    have hsv : m (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + t) =
        (stackPairs[t]'hlt_st).2.val := (hf_y _ (by omega)).trans (hstackM t hlt).2
    wram_exec * [copyAugBody, hidx, hal_y, hsu, hsv]
    have htake_eq : augPairs ++ stackPairs.take (t + 1) =
        (augPairs ++ stackPairs.take t) ++ [stackPairs[t]'hlt_st] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_st, Option.toList_some,
        ← List.append_assoc]
    have hlen_old : (augPairs ++ stackPairs.take t).length = augPairs.length + t := by
      rw [List.length_append, List.length_take_of_le (by omega)]
    exact ⟨by wram_simp [hidx], by wram_simp [hal_y, Nat.add_assoc], fun i hi =>
      (lt_or_eq_of_le (Nat.lt_succ_iff.mp (by
          rwa [htake_eq, List.length_append, List.length_singleton, hlen_old] at hi))).elim
        (fun hlt_i => by
          simpa only [htake_eq, List.getElem_append_left (hlen_old.symm ▸ hlt_i)] using
            show _ ∧ _ by
              wram_simp
              exact haug_y i (hlen_old.symm ▸ hlt_i))
        fun heq => by
          subst heq
          simp only [htake_eq, List.getElem_append_right (le_of_eq hlen_old), hlen_old,
            Nat.sub_self, List.getElem_singleton]
          wram_simp,
      fun a ha => by wram_simp [hf_y a ha]⟩
  · intro v m _ ⟨hal', haug', hf'⟩
    rw [List.take_of_length_le (by omega)] at haug'
    exact ⟨by omega,
      fun i hi => by
        rw [Data.havoc_regs_of_preserves (copyAugBody_preserves i hi)]
        wram_simp,
      by wram_simp [hact], hal'.trans (by rw [List.length_append, hlen_st]), haug', hf'⟩

/-! ## Explicit-stack DFS step and frame invariant -/

/-- Single explicit-stack DFS loop body advancing or backtracking one stack frame. -/
@[expose] def dfsStepBody : Code .standard 34 := ram[
  addr ← bStackUReg + rd; idx ← *addr;
  addr ← bOffReg + idx; addr ← addr + one; limit ← *addr;
  addr ← bStackPosReg + rd; val2 ← *addr;
  if val2 < limit then [
    tmp ← val2 + one;
    addr ← bStackPosReg + rd; *addr ← tmp;
    addr ← bEdgesReg + val2; val ← *addr;
    addr ← bVisReg + val; tmp ← *addr;
    if tmp = zero then [
      addr ← bColMateReg + val; val2 ← *addr;
      if val2 = rm then [
        if rd = rk then [
          addr ← bVisReg + val; *addr ← one;
          addr ← bStackVReg + rd; *addr ← val;
          ⟪copyAugCode⟫;
          active ← zero
        ] else [ tmp ← zero ]
      ] else [
        if rd < rk then [
          addr ← bDistReg + val2; tmp ← *addr;
          idx ← rd + two;
          if tmp = idx then [
            addr ← bVisReg + val; *addr ← one;
            addr ← bStackVReg + rd; *addr ← val;
            rd ← rd + one;
            addr ← bStackUReg + rd; *addr ← val2;
            addr ← bOffReg + val2; tmp ← *addr;
            addr ← bStackPosReg + rd; *addr ← tmp
          ] else [ tmp ← zero ]
        ] else [ tmp ← zero ]
      ]
    ] else [ tmp ← zero ]
  ] else [
    if rd = zero then [ active ← zero ] else [ rd ← rd - one ]
  ] ]

/-- Explicit-stack DFS iteration loop running `dfsStepBody` while `active = 1`. -/
@[expose] def dfsLoop : Code .standard 34 :=
  .loop (.eq active one) dfsStepBody

/-- Bundled state invariant at stack depth `d` during `dfsLoop`. -/
structure DfsFrame (inst : SparseInstance) (bOff k : ℕ)
    (mate : Vector (Option (Fin inst.m)) inst.r) (dist : Vector (Option ℕ) inst.m)
    (augPairs : List (Fin inst.m × Fin inst.r)) (d : ℕ)
    (path : List (Fin inst.m × Fin inst.r)) (u : Fin inst.m) (pre : List (Fin inst.r))
    (vis : Vector Bool inst.r) (x : Data 34) : Prop where
  hplen : path.length = d
  hcovers : VisCovers vis (augPairs ++ path)
  hb : BaseRegs inst bOff x
  hcsr : CSRMem inst bOff x.mem
  hmate : MateMem inst bOff mate x.mem
  hdM : DistMem inst bOff dist x.mem
  hvisM : VisMem inst bOff vis x.mem
  haugM : AugMem inst bOff augPairs x.mem
  hstack : ∀ i : ℕ, (hi : i < d) →
    x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
      (path[i]'(by omega)).1.val ∧
    x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
      (path[i]'(by omega)).2.val
  hsu : x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + d) = u.val
  hsp : x.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 5 * inst.m + 4 + d) =
    inst.offset u.val + pre.length
  hrk : x.regs rk = k
  hrd : x.regs rd = d
  hal : x.regs augLen = augPairs.length
  hact : x.regs active = 1

/-- Address `a` lies outside `vis` and the active DFS stack frames above depth `d`. -/
@[expose] def DfsSubtreeOutside (inst : SparseInstance) (bOff d a : ℕ) : Prop :=
  ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
      a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m) ∧
    ¬(bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + (d + 1) ≤ a ∧
      a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2) ∧
    ¬(bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + d ≤ a ∧
      a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 5 * inst.m + 4) ∧
    ¬(bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 5 * inst.m + 4 + d ≤ a ∧
      a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6)

private theorem stack_snoc {inst : SparseInstance} {bOff d : ℕ}
    {path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m} {v : Fin inst.r}
    {mem mem' : ℕ → ℕ} (hplen : path.length = d)
    (hstack : ∀ i : ℕ, (hi : i < d) →
      mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
        (path[i]'(by omega)).1.val ∧
      mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
        (path[i]'(by omega)).2.val)
    (hsu : mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + d) = u.val)
    (hkeep_u : ∀ i ≤ d,
      mem' (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
        mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i))
    (hkeep_v : ∀ i < d,
      mem' (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
        mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i))
    (hset_v :
      mem' (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + d) = v.val) :
    ∀ i : ℕ, (hi : i < d + 1) →
      mem' (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
        ((path ++ [(u, v)])[i]'(by simp [hplen]; omega)).1.val ∧
      mem' (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
        ((path ++ [(u, v)])[i]'(by simp [hplen]; omega)).2.val := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [List.getElem_append_left (by omega), hkeep_u i hlt.le, hkeep_v i hlt]
    exact hstack i hlt
  · rw [List.getElem_append_right (by omega), hkeep_u _ le_rfl, hsu, hset_v]
    simp [hplen]

private theorem DfsFrame.of_step {bOff k d d' : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path path' : List (Fin inst.m × Fin inst.r)} {u u' : Fin inst.m}
    {pre pre' : List (Fin inst.r)} {vis vis' : Vector Bool inst.r} {x y : Data 34}
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hr : ∀ i : Fin 34, i.val < 25 → y.regs i = x.regs i)
    (hout : ∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
        a < bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 6 * inst.m + 6) → y.mem a = x.mem a)
    (hplen : path'.length = d') (hcovers : VisCovers vis' (augPairs ++ path'))
    (hvisM : VisMem inst bOff vis' y.mem)
    (hstack : ∀ i : ℕ, (hi : i < d') →
      y.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + i) =
        (path'[i]'(by omega)).1.val ∧
      y.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 4 * inst.m + 2 + i) =
        (path'[i]'(by omega)).2.val)
    (hsu : y.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 3 * inst.m + d') = u'.val)
    (hsp : y.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 5 * inst.m + 4 + d') =
      inst.offset u'.val + pre'.length)
    (hrd : y.regs rd = d') (hal : y.regs augLen = augPairs.length) (hact : y.regs active = 1) :
    DfsFrame inst bOff k mate dist augPairs d' path' u' pre' vis' y :=
  ⟨hplen, hcovers, hfr.hb.of_eq fun i hi => hr i (by omega),
    hfr.hcsr.of_outside fun _ _ => hout _ (by omega),
    hfr.hmate.of_outside fun _ _ => hout _ (by omega),
    hfr.hdM.of_outside fun _ _ => hout _ (by omega), hvisM,
    hfr.haugM.of_outside
      ((List.sublist_append_left augPairs path).length_le.trans hfr.hcovers.length_le)
      fun _ _ => hout _ (by omega),
    hstack, hsu, hsp, (hr rk (by decide)).trans hfr.hrk, hrd, hal, hact⟩

theorem exec_dfsStep_pop {w bOff k d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m} {pre : List (Fin inst.r)}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hd_le : d ≤ k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ y, ExecWithin w dfsStepBody x y 12 ∧
      (∀ i : Fin 34, i.val < 25 → y.regs i = x.regs i) ∧
      y.regs augLen = augPairs.length ∧
      (if d = 0 then y.regs active = 0 else y.regs active = 1 ∧ y.regs rd = d - 1) ∧
      y.mem = x.mem := by
  have hb := hfr.hb
  have hu_lt := u.isLt
  have hoff_succ : inst.offset (u.val + 1) = inst.offset u.val + (inst.adj u).length :=
    inst.offset_succ hu_lt
  have hoff_u1 : x.mem (bOff + u.val + 1) = inst.offset (u.val + 1) := by
    simpa [Nat.add_assoc] using hfr.hcsr.hoff hu_lt
  have hnl : ¬inst.offset u.val + pre.length < inst.offset (u.val + 1) := by rw [← hsplit]; omega
  wram_exec * [dfsStepBody, hnl]
  · exact ⟨fun i hi => by wram_simp, by wram_simp [hfr.hal], by simp [hc], rfl⟩
  · exact ⟨fun i hi => by wram_simp, by wram_simp [hfr.hal],
      by rw [ite_eq_right hc]; exact ⟨by wram_simp [hfr.hact], by wram_simp⟩, rfl⟩

private theorem DfsFrame.edge_facts {bOff k d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r} {vis : Vector Bool inst.r} {x : Data 34}
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x) :
    u.val < inst.m ∧ v.val < inst.r ∧
      inst.offset (u.val + 1) = inst.offset u.val + (inst.adj u).length ∧
      inst.offset u.val + pre.length < inst.numEdges ∧
      inst.offset u.val + pre.length < inst.offset (u.val + 1) ∧
      x.mem (bOff + inst.m + 1 + (inst.offset u.val + pre.length)) = v.val ∧
      x.mem (bOff + u.val + 1) = inst.offset (u.val + 1) ∧
      x.mem (bOff + inst.m + 1 + inst.numEdges + v.val) = encodeOptFin (vget mate v) := by
  have hpre_lt : pre.length < (inst.adj u).length := by
    rw [hsplit, List.length_append, List.length_cons]
    omega
  have hoff_succ : inst.offset (u.val + 1) = inst.offset u.val + (inst.adj u).length :=
    inst.offset_succ u.isLt
  exact ⟨u.isLt, v.isLt, hoff_succ, inst.offset_add_lt_numEdges u hpre_lt, by omega,
    by
      rw [hfr.hcsr.hedge u hpre_lt]
      simp [hsplit],
    by simpa [Nat.add_assoc] using hfr.hcsr.hoff u.isLt, hfr.hmate v⟩

theorem exec_dfsStep_skip {w bOff k d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hd_le : d ≤ k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hcond : vget vis v = true ∨
      (vget vis v = false ∧ vget mate v = none ∧ d ≠ k) ∨
      (vget vis v = false ∧ ∃ w₀, vget mate v = some w₀ ∧
        ¬(d < k ∧ vget dist w₀ = some (d + 1))))
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ x₁, ExecWithin w dfsStepBody x x₁ 27 ∧
      (∀ i : Fin 34, i.val < 25 → x₁.regs i = x.regs i) ∧
      DfsFrame inst bOff k mate dist augPairs d path u (pre ++ [v]) vis x₁ ∧
      (∀ a, DfsSubtreeOutside inst bOff d a → x₁.mem a = x.mem a) ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        x₁.mem a = x.mem a) := by
  have hb := hfr.hb
  obtain ⟨hu_lt, hv_lt, hoff_succ, hed_lt, hlt_lim, hedge_v, hoff_u1, hmate_v⟩ :=
    hfr.edge_facts hsplit
  rcases hcond with hvv_t | ⟨hvv_f, hmv, hd_ne⟩ | ⟨hvv_f, w₀, hmv, hnot⟩
  case' inl =>
    have hvis_v : x.mem (bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m + v.val) = 1 :=
      (hfr.hvisM v).trans (ite_eq_left hvv_t)
    wram_exec * [dfsStepBody, hlt_lim]
  case' inr.inl =>
    have hvis_v := hfr.hvisM.mem_eq_zero hvv_f
    wram_exec * [dfsStepBody, hlt_lim,
      show encodeOptFin (vget mate v) = inst.m by simp [hmv, encodeOptFin], hd_ne]
  case' inr.inr =>
    have hvis_v := hfr.hvisM.mem_eq_zero hvv_f
    have hw_lt := w₀.isLt
    have henc_m : encodeOptFin (vget mate v) = w₀.val := by simp [hmv, encodeOptFin]
    have hw_ne : w₀.val ≠ inst.m := ne_of_lt hw_lt
    by_cases hd_lt : d < k
    case' pos =>
      have hdist_w := hfr.hdM w₀
      have henc_ne : encodeDist (vget dist w₀) ≠ d + 2 := by
        cases h : vget dist w₀ with
        | none => simp [encodeDist]
        | some j =>
          exact fun heq =>
            hnot ⟨hd_lt, h.trans (congrArg some (by simp only [encodeDist] at heq; omega))⟩
      wram_exec * [dfsStepBody, hlt_lim, henc_m, hw_ne, hd_lt, henc_ne]
    case' neg =>
      wram_exec * [dfsStepBody, hlt_lim, henc_m, hw_ne, hd_lt]
  all_goals exact ⟨fun i hi => by wram_simp,
    hfr.of_step (fun i hi => by wram_simp) (fun _ _ => by wram_simp) hfr.hplen hfr.hcovers
      (hfr.hvisM.of_outside fun _ _ => by wram_simp)
      (fun i hi => ⟨by wram_simp [(hfr.hstack i hi).1], by wram_simp [(hfr.hstack i hi).2]⟩)
      (by wram_simp [hfr.hsu]) (by wram_simp; simp [Nat.add_assoc])
      (by wram_simp [hfr.hrd]) (by wram_simp [hfr.hal]) (by wram_simp [hfr.hact]),
    fun _ ha => by simp only [DfsSubtreeOutside] at ha; wram_simp,
    fun _ _ => by wram_simp⟩

theorem exec_dfsStep_accept {w bOff k : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs k path u pre vis x)
    (hvv : vget vis v = false) (hmv : vget mate v = none)
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ z, ExecWithin w dfsLoop x z (12 * (k + 1) + 33) ∧
      (∀ i : Fin 34, i.val < 25 → z.regs i = x.regs i) ∧
      z.regs augLen = (augPairs ++ (path ++ [(u, v)])).length ∧
      VisMem inst bOff (vset vis v true) z.mem ∧
      AugMem inst bOff (augPairs ++ (path ++ [(u, v)])) z.mem ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        z.mem a = x.mem a) := by
  have hb := hfr.hb
  obtain ⟨hu_lt, hv_lt, hoff_succ, hed_lt, hlt_lim, hedge_v, hoff_u1, hmate_v⟩ :=
    hfr.edge_facts hsplit
  have hvis_v := hfr.hvisM.mem_eq_zero hvv
  have hplen := hfr.hplen
  have haug_fit : augPairs.length + (k + 1) ≤ inst.r := by
    have := (hfr.hcovers.snoc u hvv).length_le
    simp only [List.length_append, List.length_singleton, hplen] at this; omega
  refine WP.exists_execWithin (WP.loop_iter (by rw [Cond.holds_eq, hfr.hact, hb.hone]) ?_)
  wram_exec * [dfsStepBody, hlt_lim,
    show encodeOptFin (vget mate v) = inst.m by simp [hmv, encodeOptFin]]
  wram_call (exec_copyAugCode augPairs (path ++ [(u, v)]) _
    (hb.of_eq fun i hi => by wram_simp) (by wram_simp [hfr.hrk]) (by wram_simp [hfr.hal])
    (by wram_simp [hfr.hact]) (by simp [hplen]) hk_le haug_fit
    (hfr.haugM.of_outside (by omega) fun a ha => by wram_simp)
    (stack_snoc hplen hfr.hstack hfr.hsu (fun _ _ => by wram_simp) (fun _ _ => by wram_simp)
      (by wram_simp)) hfit) framed with v_cp m_cp ⟨hr_cp, hact_cp, hal_cp, haug_cp, hf_cp⟩
  wram_exec *
  refine WP.loop_exit (by wram_simp [Cond.holds_eq, hb.hone]) ?_
  simp only [Data.set_mem, Data.havoc_mem]
  refine ⟨by omega, fun i hi => by wram_simp [hr_cp i (by omega)],
    by wram_simp [hal_cp], hfr.hvisM.vset_true v
      (by rw [hf_cp _ (by omega)]; wram_simp) fun v₀ hne => by
        have := v₀.isLt
        have := Fin.val_ne_of_ne hne
        rw [hf_cp _ (by omega)]; wram_simp,
    haug_cp, fun a ha => by rw [hf_cp a (by omega)]; wram_simp⟩

theorem exec_dfsStep_push {w bOff k d : ℕ} {inst : SparseInstance}
    {mate : Vector (Option (Fin inst.m)) inst.r} {dist : Vector (Option ℕ) inst.m}
    {augPairs path : List (Fin inst.m × Fin inst.r)} {u w₀ : Fin inst.m}
    {pre vs : List (Fin inst.r)} {v : Fin inst.r}
    {vis : Vector Bool inst.r} {x : Data 34}
    (hd_lt_k : d < k) (hk_le : k ≤ inst.m + 1)
    (hsplit : inst.adj u = pre ++ v :: vs)
    (hfr : DfsFrame inst bOff k mate dist augPairs d path u pre vis x)
    (hvv : vget vis v = false) (hmv : vget mate v = some w₀)
    (hdw : vget dist w₀ = some (d + 1))
    (hfit : Fits w (bOff + 7 * inst.m + 5 * inst.r + inst.numEdges + 8)) :
    ∃ x_push, ExecWithin w dfsStepBody x x_push 36 ∧
      (∀ i : Fin 34, i.val < 25 → x_push.regs i = x.regs i) ∧
      DfsFrame inst bOff k mate dist augPairs (d + 1) (path ++ [(u, v)]) w₀ []
        (vset vis v true) x_push ∧
      x_push.mem (bOff + inst.m + 1 + inst.numEdges + 2 * inst.r + 5 * inst.m + 4 + d) =
        inst.offset u.val + (pre ++ [v]).length ∧
      (∀ a, DfsSubtreeOutside inst bOff d a → x_push.mem a = x.mem a) ∧
      (∀ a, ¬(bOff + inst.m + 1 + inst.numEdges + inst.r + 3 * inst.m ≤ a ∧
          a < bOff + inst.m + 1 + inst.numEdges + 4 * inst.r + 6 * inst.m + 6) →
        x_push.mem a = x.mem a) := by
  have hb := hfr.hb
  have hw_lt := w₀.isLt
  obtain ⟨hu_lt, hv_lt, hoff_succ, hed_lt, hlt_lim, hedge_v, hoff_u1, hmate_v⟩ :=
    hfr.edge_facts hsplit
  have hvis_v := hfr.hvisM.mem_eq_zero hvv
  have hdist_w := hfr.hdM w₀
  have hoff_w : x.mem (bOff + w₀.val) = inst.offset w₀.val := hfr.hcsr.hoff (le_of_lt hw_lt)
  have hplen := hfr.hplen
  wram_exec * [dfsStepBody, hd_lt_k, hlt_lim,
    show encodeOptFin (vget mate v) = w₀.val by simp [hmv, encodeOptFin], ne_of_lt hw_lt,
    show encodeDist (vget dist w₀) = d + 2 by simp [hdw, encodeDist]]
  refine ⟨fun i hi => by wram_simp,
    hfr.of_step (fun i hi => by wram_simp) (fun a ha => by wram_simp) (by simp [hplen])
      (by simpa [List.append_assoc] using hfr.hcovers.snoc u hvv)
      (hfr.hvisM.vset_true v (by wram_simp) fun v₀ hne => by
        have := v₀.isLt
        have := Fin.val_ne_of_ne hne
        wram_simp)
      (stack_snoc hplen hfr.hstack hfr.hsu (fun _ _ => by wram_simp) (fun _ _ => by wram_simp)
        (by wram_simp))
      (by wram_simp) (by wram_simp [List.length_nil]) (by wram_simp) (by wram_simp [hfr.hal])
      (by wram_simp [hfr.hact]),
    by wram_simp; simp [Nat.add_assoc],
    fun a ha => by simp only [DfsSubtreeOutside] at ha; wram_simp,
    fun a ha => by wram_simp⟩

end Cslib.Algorithms.WordRAM.HopcroftKarp.Internal
