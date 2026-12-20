/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Notify
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Even–Shiloach Decremental SSSP: Orphan-Repair Loop and Decremental Edge Updates

This module verifies the Even–Shiloach orphan-repair loop (`esRepairLoopCode`), the shared
post-weakening check (`esMaybeRepairCode`), and the online decremental updates
(`esDeleteEdgeCode`, `esIncreaseWeightCode`) [EvenShiloach1981].

## Main results

* `Cslib.DataStructure.DynamicGraph.esDeleteEdgeCode_exec`: tombstones an active edge handle and
  repairs all affected shortest-path distances in `O(log n)` amortized Word-RAM instructions.
* `Cslib.DataStructure.DynamicGraph.esIncreaseWeightCode_exec`: increases an active edge weight
  and repairs all affected shortest-path distances in `O(log n)` amortized Word-RAM instructions.

## Implementation notes

* When a popped vertex `x₀` exhausts its incoming adjacency scan (`esT3 = 0`), `esRepairInc`
  increments `dist[x₀]` by `1` and resets `inCur[x₀] := inHead[x₀]`. The potential lemma
  `esPot_incDist` shows this releases `esVertCredit n + esOutCredit n * (outLists x₀).length`,
  funding both the optional priority-queue re-insertion and the entire `esNotifyOutCode` pass.
* Both `deleteEdge` and `increaseWeight` share `esActWtUpdate_maybeRepair` and
  `esMaybeRepairCode_exec`, differing only in which single edge-array slot (`active` vs `weight`)
  is overwritten before testing whether the destination's incoming cursor pointed to `eid`.

## References

* [Y. Shiloach and S. Even, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.WordRAM
open scoped Cslib.WordRAM

attribute [local wram_arith] FibonacciHeap.space esOutCredit esQueueCredit

/-! ### Repair-Branch Proofs, Orphan Loop, and Decremental Edge Updates -/

private theorem esQueueValid_update {n capD : ℕ} {source v₀ : Fin n} {dist dist' : Fin n → ℕ}
    {qS : IndexedMinPQ.State n} {val : Option ℕ}
    (hq : ∀ v k, qS v = some k → v ≠ source ∧ k = dist v ∧ k ≤ capD)
    (hd : ∀ v, v ≠ v₀ → dist' v = dist v)
    (hval : ∀ k, val = some k → v₀ ≠ source ∧ k = dist' v₀ ∧ k ≤ capD) :
    ESQueueValid source capD dist' (Function.update qS v₀ val) :=
  have hall : ∀ v k, Function.update qS v₀ val v = some k →
      v ≠ source ∧ k = dist' v ∧ k ≤ capD := fun v k hqv => by
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self] at hqv
      exact hval k hqv
    · simp only [Function.update_of_ne hv] at hqv
      have ⟨h1, h2, h3⟩ := hq v k hqv
      exact ⟨h1, h2.trans (hd v hv).symm, h3⟩
  ⟨fun v k h => (hall v k h).1, fun v k h => (hall v k h).2.1, fun v k h => (hall v k h).2.2⟩

private theorem esRepairInc_cur_split {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS qS₅ : IndexedMinPQ.State n} {z z₃ z₄ z₅ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₂_mem : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hG5 : ESGraphInv n mCap WMax base s loaded inLists outLists z₅)
    (hm5 : ∀ a, base + (9 * n + 1) ≤ a → z₅.mem a = z₄.mem a)
    (hc5 : esInCurOf n base z₅ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hx05 : x₀ = s.source ∨ qS₅ x₀ ≠ none ∨
      Function.update (esDistOf n base z) x₀ (d₀ + 1) x₀ = capD + 1)
    (hqo5 : ∀ v, v ≠ x₀ → qS₅ v = Function.update qS x₀ none v) :
    ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
      inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z₅) (esInCurOf n base z₅ v) suf ∧
      (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
        Function.update (esDistOf n base z) x₀ (d₀ + 1) v <
          Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.src + arc.weight) ∧
      (v ≠ s.source → qS₅ v = none → Function.update (esDistOf n base z) x₀ (d₀ + 1) v ≤ capD →
        ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
          (Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.src + arc.weight =
            Function.update (esDistOf n base z) x₀ (d₀ + 1) v ∨
           (e ∈ outLists x₀ ∧ arc.src = x₀ ∧
            Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.src + arc.weight =
              Function.update (esDistOf n base z) x₀ (d₀ + 1) v + 1))) := by
  intro v
  have hx₀_lt := x₀.isLt
  have hmem3 (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a ≠ base + (11 * n + 1) + x₀.val) :
      z₃.mem a = z.mem a := (hz₂_mem a h1).resolve_right h2
  have hinn5 : esInNextOf n mCap base z₅ = esInNextOf n mCap base z :=
    memSlice_eq fun a h1 _ =>
      (hm5 a (by omega)).trans
        ((hz₄_mem a (by omega) (by omega)).trans (hmem3 a (by omega) (by omega)))
  by_cases hv : v = x₀
  · subst hv
    have hih_eq : esInHeadOf n base z₃ v = esInHeadOf n base z₅ v :=
      ((hm5 _ (by omega)).trans (hz₄_mem _ (by omega) (by omega))).symm
    exact ⟨[], inLists v, rfl, by
        rw [hc5, Function.update_self, hih_eq]
        exact hG5.in_ind v,
      by simp, fun hvs hq hle => by rcases hx05 with h1 | h2 | h3 <;> simp_all⟩
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hzR.cur_split v
    have hne := Fin.val_ne_of_ne hv
    have hcv : esInCurOf n base z₅ v = esInCurOf n base z v := by
      rw [hc5, Function.update_of_ne hv]
      exact hmem3 _ (by omega) (by omega)
    refine ⟨pre, suf, hsp, hinn5.symm ▸ hcv.symm ▸ hind,
      fun e he arc hopt => ?_, fun hvs hqv hle => ?_⟩
    · have ho := hpre e he arc hopt
      simp only [Function.update_of_ne hv]
      by_cases hsr : arc.src = x₀
      · simp only [hsr, Function.update_self] at ho ⊢
        omega
      · simpa [hsr] using ho
    · have hq0 : qS v = none := by
        have := hqo5 v hv
        simp_all
      simp only [Function.update_of_ne hv] at hle ⊢
      obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs hq0 hle
      refine ⟨e, rest, arc, hsuf, hopt, ?_⟩
      by_cases hsr : arc.src = x₀
      · right
        have hm := hzG.edges_match e
        rw [hopt] at hm
        refine ⟨(hzG.out_mem x₀ e).mpr ⟨hm.left, hm.right.right.left.trans (congrArg Fin.val hsr)⟩,
          hsr, ?_⟩
        simp only [hsr, Function.update_self] at htight ⊢
        omega
      · exact Or.inl (by simpa [hsr] using htight)

private theorem esRepairInc_notify_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS qS₅ : IndexedMinPQ.State n} {z z₃ z₄ z₅ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₂_mem : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hz₄_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₄)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1))
    (hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight)
    (hb5 : z₅.Bounded w) (hbr5 : ESBaseRegs n mCap capD source base z₅)
    (hl5 : z₅.regs esLocked = 1) (ht05 : z₅.regs esT0 = x₀.val)
    (hfib5 : FibonacciHeap.FibInv n capD w base qS₅ (z₅.comap fFib))
    (hm5 : ∀ a, base + (9 * n + 1) ≤ a → z₅.mem a = z₄.mem a)
    (hq5 : ESQueueValid s.source capD (Function.update (esDistOf n base z) x₀ (d₀ + 1)) qS₅)
    (hx05 : x₀ = s.source ∨ qS₅ x₀ ≠ none ∨
      Function.update (esDistOf n base z) x₀ (d₀ + 1) x₀ = capD + 1)
    (hqo5 : ∀ v, v ≠ x₀ → qS₅ v = Function.update qS x₀ none v)
    (hmod5 : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₄.mem z₅.mem) :
    ∃ z₆ qS₆ t₆, ExecWithin w esNotifyOutCode z₅ z₆ t₆ ∧
      z₆.Bounded w ∧ ESBaseRegs n mCap capD source base z₆ ∧ z₆.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS₆ (z₆.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z₆ ∧
      ESRepairInv n mCap capD base s inLists qS₆ z₆ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₃.mem z₆.mem ∧
      t₆ + evenShiloachPotential n mCap capD base z₆ ≤
        evenShiloachPotential n mCap capD base z₅ + esOutCredit n * (outLists x₀).length + 6 := by
  let dist_new : Fin n → ℕ := Function.update (esDistOf n base z) x₀ (d₀ + 1)
  have hx₀_lt := x₀.isLt
  obtain ⟨htri_new, hout_str⟩ := esRepairInc_tri_out hd0_eq hzG hzR hpre_all
  have hG5 : ESGraphInv n mCap WMax base s loaded inLists outLists z₅ := esGraph_of_fib hm5 hz₄_G
  have hd5 : esDistOf n base z₅ = dist_new := (funext fun v => hm5 _ (by omega)).trans hz₄_dist
  have hc5 : esInCurOf n base z₅ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) :=
    (funext fun v => hm5 _ (by omega)).trans hz₄_cur
  have hcs5 := esRepairInc_cur_split hd0_eq hzG hzR hz₂_mem hz₄_mem hG5 hm5 hc5 hx05 hqo5
  obtain ⟨z₆, qS₆, t₆, hnot_ex, ⟨hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩⟩ :=
    esNotifyOutCode_exec hSpace hVal hsrc_s hb5 hbr5 hl5 ht05 hfib5 hG5 hd5
      (by simp [dist_new, Function.update_of_ne (Ne.symm hx0_ne_src), hzR.dist_source])
      (fun v => by
        by_cases hv : v = x₀
        · subst hv
          simp [dist_new]
          omega
        · simp only [dist_new, Function.update_of_ne hv]
          exact hzR.dist_le v)
      htri_new hout_str hq5 hx05 hcs5
  have hmod34 : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₃.mem z₄.mem :=
    fun a ha => hz₄_mem a
      (by
        simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
        omega)
      (by
        simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
        omega)
  exact ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6,
    esModifies_trans hmod34 (esModifies_trans hmod5 hmod6), hpot6⟩

private theorem esRepairInc_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) []) :
    ∃ z₄ t₄, ExecWithin w esRepairInc z₃ z₄ t₄ ∧ t₄ ≤ 8 ∧ z₄.Bounded w ∧
      ESBaseRegs n mCap capD source base z₄ ∧ z₄.regs esLocked = 1 ∧
      z₄.regs esT0 = x₀.val ∧ z₄.regs esT2 = d₀ + 1 ∧ z₄.regs esT7 = capD + 1 ∧
      FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₄.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z₄ ∧
      (∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
        z₄.mem a = z₃.mem a) ∧
      esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1) ∧
      esInCurOf n base z₄ = Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) ∧
      evenShiloachPotential n mCap capD base z₄ + esVertCredit n +
        esOutCredit n * (outLists x₀).length ≤
      evenShiloachPotential n mCap capD base z₃ := by
  have hx₀_lt := x₀.isLt
  have hwp : WP w esRepairInc z₃ fun z₄ t₄ => t₄ ≤ 8 ∧ z₄.Bounded w ∧
      ESBaseRegs n mCap capD source base z₄ ∧ z₄.regs esLocked = 1 ∧
      z₄.regs esT0 = x₀.val ∧ z₄.regs esT2 = d₀ + 1 ∧ z₄.regs esT7 = capD + 1 ∧
      (∀ j : Fin FibonacciHeap.rFib, z₄.regs (fFib j) = z₃.regs (fFib j)) ∧
      (∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
        z₄.mem a = z₃.mem a) ∧
      esDistOf n base z₄ x₀ = d₀ + 1 ∧
      esInCurOf n base z₄ x₀ = esInHeadOf n base z₃ x₀ := by
    refine WP.bounded hz₃_bnd ?_
    wram_exec * [esRepairInc]
    · intro hby
      exact ⟨le_rfl, hby, esBaseRegs_of_eq hz₃_br (fun i _ _ => by wram_simp),
        by regs_frame, by regs_frame, by wram_simp, by wram_simp,
        fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib],
        fun a h1 h2 => by wram_simp, by wram_simp [esDistOf], by wram_simp [esInCurOf, esInHeadOf]⟩
  obtain ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7,
    hz₄_fib_r, hz₄_mem, hz₄_dx, hz₄_cx⟩ := hwp
  have hz₄_fib := fibInv_of_es_mem_regs (x := z₃) hz₄_bnd (fun j _ => hz₄_fib_r j)
    (fun a ha => by
      simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
      exact hz₄_mem a (by omega) (by omega)) hz₃_fib
  have hz₄_G := esGraph_of_non_dist_cur (fun a _ h2 => hz₄_mem a
    (by omega) (by rcases h2 with h2 | h2 <;> omega)) hz₃_G
  have hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1) :=
    funext fun v => by
      by_cases hv : v = x₀
      · subst hv
        simpa using hz₄_dx
      · have := Fin.val_ne_of_ne hv
        have := v.isLt
        simpa [Function.update_of_ne hv, esDistOf] using
          (hz₄_mem _ (by omega) (by omega)).trans (congrFun hdist3 v)
  have hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) :=
    funext fun v => by
      by_cases hv : v = x₀
      · subst hv
        simpa using hz₄_cx
      · have := Fin.val_ne_of_ne hv
        have := v.isLt
        simpa [Function.update_of_ne hv, esInCurOf] using
          hz₄_mem _ (by omega) (by omega)
  exact ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7, hz₄_fib, hz₄_G,
    hz₄_mem, hz₄_dist, hz₄_cur, esPot_incDist hd0_le hz₃_l1 hz₄_l hz₃_fib hz₄_fib hz₄_fib_r hz₃_G
      hz₄_G hz₄_mem (by rw [hdist3, ← hd0_eq]) hz₄_dx (hdist3.symm ▸ hz₄_dist) hz₄_cur hind_nil⟩

private theorem esRepairBranch_inc_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (ht30 : z₃.regs esT3 = 0)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) [])
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) :
    WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  refine WP.bounded hz₃_bnd ?_
  wram_exec * [esRepairBranch, ht30]
  · obtain ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7,
      hz₄_fib, hz₄_G, hz₄_mem, hz₄_dist, hz₄_cur, hz₄_pot⟩ :=
      esRepairInc_step hSpace hVal hd0_eq hd0_le hz₃_bnd hz₃_br hz₃_l1 hz₃_t0 hz₃_t2_eq hz₃_fib
        hz₃_G hdist3 hind_nil
    refine WP.of_execWithin hinc_ex ?_
    wram_exec *
    -- Case 1: `d₀ + 1 ≤ capD`; re-insert `x₀` into the priority queue before notifying neighbors.
    · obtain ⟨z₅, t₅, hi_ex, hb5, hbr5, hr5, hfib5, hdom5, hm5, hmod5, hpot5⟩ :=
        esCallInsert_step hSpace hKfib esT0 esT2 (by decide) (by decide) x₀ (d₀ + 1)
          hz₄_bnd hz₄_br hz₄_t0 hz₄_t2 hz₄_fib (by simp) (by omega)
      refine WP.of_execWithin hi_ex ?_
      have hl5 : z₅.regs esLocked = 1 := (hr5 esLocked (by decide)).trans hz₄_l
      have hpd5 := esPot_fib_delta (mCap := mCap) hz₄_l hl5 hz₄_fib hfib5 hm5
      obtain ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
        esRepairInc_notify_step hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_mem_z
          hz₄_G hz₄_mem hz₄_dist hz₄_cur hpre_all hb5 hbr5 hl5
          ((hr5 esT0 (by decide)).trans hz₄_t0) hfib5 hm5
          (by
            rw [Function.update_idem]
            exact esQueueValid_update hzR.q_spec (fun v hv => Function.update_of_ne hv _ _)
              fun k hk => ⟨hx0_ne_src, by simp [Option.some.inj hk], by
                rw [← Option.some.inj hk]
                omega⟩)
          (Or.inr (Or.inl (by simp))) (fun v hv => Function.update_of_ne hv _ _) hmod5
      refine WP.of_execWithin hnot_ex fun _ =>
        ⟨qS₆, ⟨hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, ?_⟩⟩
      rw [hdom5, Nat.mul_add, Nat.mul_one] at hpd5
      unfold esVertCredit at hz₄_pot
      omega
    -- Case 2: `d₀ + 1 = capD + 1`; vertex hit cap, skip re-insertion and notify neighbors.
    · refine WP.name fun z₅ hz₅ => ?_
      subst hz₅
      have hb5 : (z₄.set esT1 0).Bounded w := by
        wram_bounded
        exact hVal.of_le (by omega)
      obtain ⟨hbr5, hl5, hfib5⟩ := esState_of_step hb5 hz₄_br hz₄_l hz₄_fib
        (fun _ _ _ => by wram_simp) (by regs_frame)
        (fun j => set_regs_fFib (by decide) j) (fun _ _ => rfl)
      have hp5 := esPot_of_mem_eq (n := n) (mCap := mCap) (capD := capD) (base := base) (x := z₄)
        (y := z₄.set esT1 0) (by regs_frame) (fun j _ => set_regs_fFib (by decide) j)
        (fun _ _ => rfl)
      obtain ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
        esRepairInc_notify_step hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_mem_z
          hz₄_G hz₄_mem hz₄_dist hz₄_cur hpre_all hb5 hbr5 hl5 (by regs_frame)
          hfib5 (fun _ _ => rfl)
          (esQueueValid_update hzR.q_spec (fun v hv => Function.update_of_ne hv _ _)
            fun _ h => nomatch h)
          (Or.inr (Or.inr (by simp [show d₀ + 1 = capD + 1 by omega])))
          (fun _ _ => rfl) (Modifies.refl _ _)
      refine WP.of_execWithin hnot_ex fun _ =>
        ⟨qS₆, ⟨hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, ?_⟩⟩
      unfold esVertCredit at hz₄_pot
      omega

private theorem esRepairBranch_found_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n}
    {pre' suf' : List (Fin mCap)}
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (ht30 : z₃.regs esT3 ≠ 0)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hsp' : inLists x₀ = pre' ++ suf')
    (hind' : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) suf')
    (hpre' : ∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z₃ x₀ < esDistOf n base z₃ arc.src + arc.weight)
    (ht3_ne : ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
      esDistOf n base z₃ arc.src + arc.weight ≤ esDistOf n base z₃ x₀) :
    WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  let qS₁ := Function.update qS x₀ none
  have hmem3 (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a ≠ base + (11 * n + 1) + x₀.val) :
      z₃.mem a = z.mem a := (hz₃_mem_z a h1).resolve_right h2
  refine WP.bounded hz₃_bnd ?_
  wram_exec * [esRepairBranch, ht30]
  · intro hby
    have hpe := evenShiloachPotential_supported (n := n) (mCap := mCap) (capD := capD)
      (base := base) (x := z₃) (x' := z₃.set esT1 0)
      (fun i hi => esSet_regs_of_gt (by decide) hi) (fun _ _ => rfl)
    refine ⟨qS₁, ⟨hby, esBaseRegs_of_eq hz₃_br (fun i _ _ => by wram_simp), by regs_frame,
      fibInv_of_es_mem_regs (x := z₃) hby (fun j _ => set_regs_fFib (by decide) j)
        (fun _ _ => rfl) hz₃_fib,
      esGraph_of_fib (x := z₃) (fun _ _ => rfl) hz₃_G, ?_, Modifies.refl _ _, by omega⟩⟩
    have hq1 : ESQueueValid s.source capD (esDistOf n base z₃) qS₁ :=
      esQueueValid_update hzR.q_spec (fun v _ => congrFun hdist3 v) fun _ h => by cases h
    refine ⟨hdist3 ▸ hzR.dist_source, fun v => hdist3 ▸ hzR.dist_le v,
      fun e arc hopt => hdist3 ▸ hzR.tri e arc hopt,
      fun v k hqv => ⟨hq1.ne_source v k hqv, hq1.key_eq v k hqv, hq1.key_le v k hqv⟩, fun v => ?_⟩
    by_cases hv : v = x₀
    · subst hv
      refine ⟨pre', suf', hsp', hind', hpre', fun _ _ _ => ?_⟩
      obtain ⟨e, rest, arc, hsuf, hopt, hle⟩ := ht3_ne
      have hm := hzG.edges_match e
      rw [hopt] at hm
      have he_in : e ∈ inLists v := by
        rw [hsp', hsuf]
        simp
      have hdst : arc.dst = v :=
        Fin.ext (hm.right.right.right.left.symm.trans ((hzG.in_mem v e).mp he_in).right)
      have htri := hzR.tri e arc hopt
      rw [hdst, ← hdist3] at htri
      exact ⟨e, rest, arc, hsuf, hopt, by
        change esDistOf n base z₃ arc.src + arc.weight = esDistOf n base z₃ v
        omega⟩
    · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hzR.cur_split v
      have hne : v.val ≠ x₀.val := Fin.val_ne_of_ne hv
      have hcv : esInCurOf n base z₃ v = esInCurOf n base z v := hmem3 _ (by omega) (by omega)
      have hnv : esInNextOf n mCap base z₃ = esInNextOf n mCap base z :=
        memSlice_eq fun a h1 _ => hmem3 a (by omega) (by omega)
      refine ⟨pre, suf, hsp, by
          change IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ v) suf
          rw [hnv, hcv]
          exact hind,
        fun e he arc hopt => hdist3 ▸ hpre e he arc hopt, fun hvs hq1v hle => ?_⟩
      simp only [qS₁, Function.update_of_ne hv] at hq1v
      change esDistOf n base z₃ v ≤ capD at hle
      rw [hdist3] at hle
      obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs hq1v hle
      exact ⟨e, rest, arc, hsuf, hopt, hdist3 ▸ htight⟩

private theorem esRepairBranch_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    {pre' suf' : List (Fin mCap)}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1)
    (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hsp' : inLists x₀ = pre' ++ suf')
    (hind' : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) suf')
    (hpre' : ∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z₃ x₀ < esDistOf n base z₃ arc.src + arc.weight)
    (ht3_0 : z₃.regs esT3 = 0 → suf' = [])
    (ht3_ne : z₃.regs esT3 ≠ 0 → ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
      esDistOf n base z₃ arc.src + arc.weight ≤ esDistOf n base z₃ x₀) :
    ∃ z₆ qS₆ t_br, ExecWithin w esRepairBranch z₃ z₆ t_br ∧
      ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  have hx₀_lt := x₀.isLt
  have hdist3 : esDistOf n base z₃ = esDistOf n base z :=
    memSlice_eq fun a h1 h2 => (hz₃_mem_z a h1).resolve_right (by omega)
  have hwp_br : WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
    by_cases ht30 : z₃.regs esT3 = 0
    · have hsuf_nil : suf' = [] := ht3_0 ht30
      have hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
          esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight := by
        have heq : pre' = inLists x₀ := by simpa [hsuf_nil] using hsp'.symm
        intro e he arc hopt
        simpa [hdist3] using hpre' e (heq.symm ▸ he) arc hopt
      exact esRepairBranch_inc_exec hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR
        hz₃_bnd hz₃_br hz₃_l1 hz₃_t0 hz₃_t2_eq ht30 hz₃_fib hz₃_G hz₃_mem_z hdist3
        (hsuf_nil ▸ hind') hpre_all
    · exact esRepairBranch_found_exec hzG hzR hz₃_bnd hz₃_br hz₃_l1 ht30 hz₃_fib hz₃_G
        hz₃_mem_z hdist3 hsp' hind' hpre' (ht3_ne ht30)
  obtain ⟨z₆, t_br, he_br, qS₆, rest⟩ := hwp_br
  exact ⟨z₆, qS₆, t_br, he_br, rest⟩

/-! ### Main Orphan-Repair Loop (`esRepairLoopCode`) -/

private theorem esRepairBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {x z : Data rES}
    (hsrc_s : s.source = source)
    (hzb : z.Bounded w) (hzbr : ESBaseRegs n mCap capD source base z)
    (hzlock : z.regs esLocked = 1)
    (hzfib : FibonacciHeap.FibInv n capD w base qS (z.comap fFib))
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hdom_ne : IndexedMinPQ.dom qS ≠ ∅)
    (hzmod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem) :
    ∃ y' T' qS₆, ExecWithin w esRepairBody z y' T' ∧
      y'.Bounded w ∧ ESBaseRegs n mCap capD source base y' ∧ y'.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS₆ (y'.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists y' ∧
      ESRepairInv n mCap capD base s inLists qS₆ y' ∧
      (y'.regs esT7 = 0 ↔ IndexedMinPQ.dom qS₆ ≠ ∅) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y'.mem ∧
      T' + 2 + evenShiloachPotential n mCap capD base y' ≤
        evenShiloachPotential n mCap capD base z := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  -- Phase 1: pop minimum-distance orphaned vertex `(x₀, d₀)` from `FibonacciHeap`.
  obtain ⟨z₂, t_ext, x₀, d₀, hext_ex, _, hqS_x0, hz₂_bnd, hz₂_br, hz₂_t0, hz₂_t2, hz₂_regs,
    hz₂_fib, hdom_ext, hz₂_mem, hz₂_mod, hext_pot⟩ :=
    esCallExtractMin_step hSpace hKfib hzb hzbr hzfib hdom_ne
  obtain ⟨hx0_ne_src, hd0_eq, hd0_le⟩ := hzR.q_spec x₀ d₀ hqS_x0
  have hz₂_lock : z₂.regs esLocked = 1 :=
    (hz₂_regs esLocked (by decide) (by decide) (by decide)).trans hzlock
  have hz₂_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₂ :=
    esGraph_of_fib hz₂_mem hzG
  have hpz₂ := esPot_fib_delta (mCap := mCap) hzlock hz₂_lock hzfib hz₂_fib hz₂_mem
  have hdist2 : esDistOf n base z₂ = esDistOf n base z := funext fun v => hz₂_mem _ (by omega)
  -- Phase 2: scan `inCur[x₀]` for a replacement tight parent.
  obtain ⟨pre₀, suf₀, hsp₀, hind₀, hpre₀, _⟩ := hzR.cur_split x₀
  have hind2 : IndList (esInNextOf n mCap base z₂) (esInCurOf n base z₂ x₀) suf₀ := by
    rw [esInNextOf_eq_of_mem (fun a ha => hz₂_mem a (by omega)),
      esInCurOf_eq_of_mem (fun a ha => hz₂_mem a (by omega))]
    exact hind₀
  obtain ⟨z₃, t_sc, pre', suf', hsc_ex, hz₃_bnd, hz₃_br, hz₃_lock, hz₃_t0, hz₃_t2, hz₃_t3,
    hz₃_fib_r, hz₃_mem, hsp', hind', _, hsc_pot, hpre', ht3_0, ht3_ne⟩ :=
    esScanInCurCode_exec hVal x₀ hz₂_bnd hz₂_br hz₂_G
      (fun v => hdist2 ▸ hzR.dist_le v) hz₂_t0 (by rw [hz₂_t2, hdist2, hd0_eq]) hsp₀
      hind2 (fun e he arc hopt => hdist2 ▸ hpre₀ e he arc hopt)
  have hz₃_l1 : z₃.regs esLocked = 1 := hz₃_lock.trans hz₂_lock
  have hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib) :=
    fibInv_of_es_mem_regs (x := z₂) hz₃_bnd (fun j _ => hz₃_fib_r j)
      (fun a ha => hz₃_mem a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
        omega)) hz₂_fib
  have hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃ :=
    esGraph_of_non_dist_cur (fun a _ h2 => hz₃_mem a (by
      have := x₀.isLt
      rcases h2 with h2 | h2 <;> omega)) hz₂_G
  have hpot3 : t_sc + evenShiloachPotential n mCap capD base z₃ ≤
      28 + evenShiloachPotential n mCap capD base z₂ := by
    have hupd := esPot_inCur_update (mCap := mCap) (capD := capD) x₀ hz₂_lock hz₃_l1 hz₃_fib_r
      hz₃_mem
    rw [hind2.walkList_mCap, hind'.walkList_mCap] at hupd
    omega
  have hz₃_mod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z₃.mem :=
    esModifies_trans hzmod (esModifies_trans hz₂_mod (fun a ha => hz₃_mem a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      have := x₀.isLt
      omega)))
  -- Phase 3: either increment `dist[x₀]` and notify neighbors, or finish with the found parent,
  -- then refresh the loop emptiness flag in `esT7`.
  obtain ⟨z₆, qS₆, t_br, hbr_ex, ⟨hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩⟩ :=
    esRepairBranch_exec hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_bnd hz₃_br
      hz₃_l1 hz₃_t0 (hz₃_t2.trans (by rw [hdist2, ← hd0_eq])) hz₃_fib hz₃_G
      (fun a ha => by
        by_cases hne : a = base + (11 * n + 1) + x₀.val
        · exact Or.inr hne
        · exact Or.inl ((hz₃_mem a hne).trans (hz₂_mem a ha)))
      hsp' hind' hpre' ht3_0 ht3_ne
  obtain ⟨z₇, t₇, h7_ex, hb7, hbr7, hr7, hfib7, ht7, hm7, hmod7, hpot7⟩ :=
    esCallIsEmpty_step hSpace hKfib hb6 hbr6 hfib6
  have hl7 : z₇.regs esLocked = 1 := (hr7 esLocked (by decide) (by decide)).trans hl6
  have hp7 := esPot_fib_delta (mCap := mCap) hl6 hl7 hfib6 hfib7 hm7
  have hbody_ex : ExecWithin w esRepairBody z z₇ (t_ext + t_sc + t_br + t₇) :=
    (execWithin_append hext_ex (hsc_ex.seq (hbr_ex.seq h7_ex))).mono (by omega)
  refine ⟨z₇, _, qS₆, hbody_ex, hb7, hbr7, hl7, hfib7, esGraph_of_fib hm7 hG6,
    esRepairInv_of_mem_eq (fun a ha => hm7 a (by rcases ha with h | h | h <;> omega)) hR6,
    ht7, esModifies_trans hz₃_mod (esModifies_trans hmod6 hmod7), ?_⟩
  rw [← hdom_ext, Nat.mul_add, Nat.mul_one] at hpz₂
  unfold esQueueCredit at hpz₂
  omega

/-- Compact `esRepairLoopCode` proof via `ExecWithin.loop_potential_retain` and the shared
`FibonacciHeap` step helpers. -/
private theorem esRepairLoopCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {qState : IndexedMinPQ.State n} {x : Data rES}
    (hsrc_s : s.source = source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : ESRepairInv n mCap capD base s inLists qState x) :
    ∃ y t, ExecWithin w esRepairLoopCode x y t ∧
      y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (y.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists y ∧
      ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        evenShiloachPotential n mCap capD base x + 22 := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  obtain ⟨x₁, t₁, hx₁_ex, hx₁_bnd, hx₁_br, hx₁_regs, hx₁_fib, hx₁_t7, hx₁_mem, hx₁_mod, hx₁_pot⟩ :=
    esCallIsEmpty_step hSpace hKfib hb hbr hfib
  have hx₁_lock : x₁.regs esLocked = 1 := (hx₁_regs esLocked (by decide) (by decide)).trans hlock
  have hpx₁ := esPot_fib_delta (mCap := mCap) hlock hx₁_lock hfib hx₁_fib hx₁_mem
  let I (z : Data rES) : Prop := ∃ qS : IndexedMinPQ.State n,
      z.Bounded w ∧ ESBaseRegs n mCap capD source base z ∧ z.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS (z.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z ∧
      ESRepairInv n mCap capD base s inLists qS z ∧ (z.regs esT7 = 0 ↔ IndexedMinPQ.dom qS ≠ ∅) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem
  have hbody : ∀ z, I z → (Cond.eq esT7 esZeroP).Holds z →
      ∃ y' T', ExecWithin w esRepairBody z y' T' ∧ I y' ∧
        T' + 2 + evenShiloachPotential n mCap capD base y' ≤
          evenShiloachPotential n mCap capD base z := by
    intro z ⟨qS, hzb, hzbr, hzlock, hzfib, hzG, hzR, hzt7, hzmod⟩ hc
    have hdom_ne : IndexedMinPQ.dom qS ≠ ∅ :=
      hzt7.mp (by simpa [Cond.holds_eq, hzbr.regs_zeroP] using hc)
    obtain ⟨y', T', qS₆, hex, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      esRepairBody_step hSpace hVal hsrc_s hzb hzbr hzlock hzfib hzG hzR hdom_ne hzmod
    exact ⟨y', T', hex, ⟨qS₆, h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
  obtain ⟨y, T_loop, hloop_ex, ⟨qFin, hy_bnd, hy_br, hy_lock, hy_fib, hy_G, hy_R, hy_t7, hy_mod⟩,
    hexit, hpot_loop⟩ := ExecWithin.loop_potential_retain I (evenShiloachPotential n mCap capD base)
      hbody ⟨qState, hx₁_bnd, hx₁_br, hx₁_lock, hx₁_fib, esGraph_of_fib hx₁_mem hG,
        esRepairInv_of_mem_eq (fun a ha => hx₁_mem a (by rcases ha with h | h | h <;> omega)) hR,
        hx₁_t7, hx₁_mod⟩
  have hdom0 : IndexedMinPQ.dom qFin = ∅ := by
    by_contra hne
    exact hexit (by simp [Cond.holds_eq, hy_t7.mpr hne, hy_br.regs_zeroP])
  obtain rfl : qFin = IndexedMinPQ.empty n :=
    funext fun v => IndexedMinPQ.notMem_dom_iff.mp (hdom0 ▸ Finset.notMem_empty v)
  exact ⟨y, t₁ + T_loop, execWithin_append hx₁_ex hloop_ex, hy_bnd, hy_br, hy_lock, hy_fib,
    hy_G, hy_R, hy_mod, by omega⟩

/-! ### Edge Weakening, `deleteEdge`, and `increaseWeight` -/

private theorem ESRepairInv.weakenEdge_tri {n mCap capD base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {inLists : Fin n → List (Fin mCap)} {x : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n}
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    (∀ e arc, s'.edges e = some arc →
      esDistOf n base x arc.dst ≤ esDistOf n base x arc.src + arc.weight) ∧
    (∀ v e, (∀ arc, s.edges e = some arc →
        esDistOf n base x v < esDistOf n base x arc.src + arc.weight) →
      ∀ arc', s'.edges e = some arc' →
        esDistOf n base x v < esDistOf n base x arc'.src + arc'.weight) := by
  refine ⟨fun e arc hopt => ?_, fun v e hpre arc' hopt' => ?_⟩
  · by_cases he : e = eid
    · subst he
      obtain ⟨hs, hd, hlt⟩ := he_weak arc hopt
      have := hR_old.tri e arc₀ he_old
      rw [hs, hd]
      omega
    · exact hR_old.tri e arc (he_other e he ▸ hopt)
  · by_cases he : e = eid
    · subst he
      obtain ⟨hs, _, hlt⟩ := he_weak arc' hopt'
      have := hpre arc₀ he_old
      rw [hs]
      omega
    · exact hpre arc' (he_other e he ▸ hopt')

private theorem ESRepairInv.weakenEdge_advance {n mCap capD WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {qS : IndexedMinPQ.State n}
    {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_eq : s'.source = s.source)
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀)
    (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hzm : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc₀.dst.val →
      z.mem a = x.mem a)
    (hzc : esInCurOf n base z arc₀.dst = esInNextOf n mCap base x eid)
    (hqs : ESQueueValid s'.source capD (esDistOf n base x) qS)
    (hv0q : arc₀.dst ≠ s'.source → esDistOf n base x arc₀.dst ≤ capD → qS arc₀.dst ≠ none) :
    ESRepairInv n mCap capD base s' inLists qS z := by
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  obtain ⟨htri_s', hpre_s'⟩ := hR_old.weakenEdge_tri he_old he_other he_weak
  have hd : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hzm a h1 (by omega)
  have hin : esInNextOf n mCap base z = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 _ => hzm a (by omega) (by omega)
  refine ⟨hd.symm ▸ hsrc_eq.symm ▸ hR_old.dist_source,
    fun v => hd ▸ hR_old.dist_le v, fun e arc h => hd ▸ htri_s' e arc h,
    fun v k h => ⟨hqs.ne_source v k h, hd ▸ hqs.key_eq v k h, hqs.key_le v k h⟩, fun v => ?_⟩
  by_cases hv : v = v₀
  · subst hv
    refine ⟨pre₀ ++ [eid], rest₀, by simp [v₀, hsp₀, hsuf₀_eq], hin.symm ▸ hzc.symm ▸ hind_rest₀,
      fun e he arc' hopt' => ?_, fun hvs hq hle => absurd hq (hv0q hvs (hd ▸ hle))⟩
    rw [hd]
    rcases List.mem_append.mp he with h1 | h2
    · exact hpre_s' v₀ e (hpre₀ e h1) arc' hopt'
    · rcases List.mem_singleton.mp h2 with rfl
      obtain ⟨hs, _, hlt⟩ := he_weak arc' hopt'
      have := hR_old.tri _ arc₀ he_old
      rw [hs]
      dsimp only [v₀]
      omega
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR_old.cur_split v
    have hne := Fin.val_ne_of_ne hv
    have hcur_v : esInCurOf n base z v = esInCurOf n base x v := hzm _ (by omega) (by omega)
    refine ⟨pre, suf, hsp, hin.symm ▸ hcur_v.symm ▸ hind,
      fun e he arc' hopt' => hd ▸ hpre_s' v e (hpre e he) arc' hopt', fun hvs _ hle => ?_⟩
    rw [hd] at hle ⊢
    obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar (hsrc_eq ▸ hvs) rfl hle
    have he_ne : e ≠ eid := fun h => hv (Fin.ext
      (((hG.in_mem v e).mp (by simp [hsp, hsuf])).right.symm.trans (h ▸ he_dst)))
    exact ⟨e, rest, arc, hsuf, (he_other e he_ne).symm ▸ hopt, htight⟩

private theorem ESRepairInv.weakenEdge_keep {n mCap capD WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n}
    (hsrc_eq : s'.source = s.source)
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hcur : esInCurOf n base x arc₀.dst ≠ eid.val + 1) :
    ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) x := by
  obtain ⟨htri_s', hpre_s'⟩ := hR_old.weakenEdge_tri he_old he_other he_weak
  refine ⟨hsrc_eq.symm ▸ hR_old.dist_source, hR_old.dist_le, htri_s',
    fun _ _ h => by simp [IndexedMinPQ.empty] at h, fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR_old.cur_split v
  refine ⟨pre, suf, hsp, hind, fun e he arc' hopt' => hpre_s' v e (hpre e he) arc' hopt',
    fun hvs _ hle => ?_⟩
  obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar (hsrc_eq ▸ hvs) rfl hle
  have he_ne : e ≠ eid := fun h => by
    subst h
    have hv0 : v = arc₀.dst :=
      Fin.ext (((hG.in_mem v e).mp (by simp [hsp, hsuf])).right.symm.trans he_dst)
    subst hv0
    exact hcur (hsuf ▸ hind).cons_inv.1
  exact ⟨e, rest, arc, hsuf, (he_other e he_ne).symm ▸ hopt, htight⟩

private theorem esMaybeRepair_enqueue_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z₁ : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hvsrc : arc₀.dst ≠ s'.source)
    (hdv_cap : esDistOf n base x arc₀.dst < capD + 1)
    (hbr : ESBaseRegs n mCap capD source base x) (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀) (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind₀ : IndList (esInNextOf n mCap base x) (esInCurOf n base x arc₀.dst) suf₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hb1 : z₁.Bounded w) (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = x.regs i)
    (hl1_eq : z₁.regs esLocked = x.regs esLocked)
    (hfr_eq : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = x.regs (fFib j))
    (hm_eq : ∀ a, a ≠ base + (11 * n + 1) + arc₀.dst.val → z₁.mem a = x.mem a)
    (hcur1 : esInCurOf n base z₁ arc₀.dst = esInNextOf n mCap base x eid)
    (ht0_1 : z₁.regs esT0 = arc₀.dst.val) (ht2_1 : z₁.regs esT2 = esDistOf n base x arc₀.dst) :
    ∃ z₂ t_i y t_r,
      ExecWithin w (FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2) z₁ z₂ t_i ∧
      ExecWithin w esRepairLoopCode z₂ y t_r ∧
      ESInv n mCap capD WMax w base source s' y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t_r + t_i + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 160 + evenShiloachPotential n mCap capD base x := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  have hdv_cap' : esDistOf n base x v₀ < capD + 1 := hdv_cap
  obtain ⟨hbr1, hl1, hfib1, hdrop⟩ := esAdvInCur_step v₀ hb1 hbr hlock hfib hbr_eq hl1_eq hfr_eq
    hm_eq (hsuf₀_eq ▸ hind₀) hind_rest₀ hcur1
  obtain ⟨z₂, t_i, hi_ex, hb2, hbr2, hr2, hfib2, hdom2, hm2, hmod2, hpot2⟩ :=
    esCallInsert_step hSpace hKfib esT0 esT2 (by decide) (by decide) v₀
      (esDistOf n base x v₀) hb1 hbr1 ht0_1 ht2_1 hfib1 rfl (by omega)
  have hl2 : z₂.regs esLocked = 1 := (hr2 esLocked (by decide)).trans hl1
  have hpd2 := esPot_fib_delta (mCap := mCap) hl1 hl2 hfib1 hfib2 hm2
  have hG2 : ESGraphInv n mCap WMax base s' loaded inLists outLists z₂ :=
    esGraph_of_non_dist_cur (fun a h1 h2 => (hm2 a (by omega)).trans
      (hm_eq a (by rcases h2 with h2 | h2 <;> omega))) hG
  have hq2 : ESQueueValid s'.source capD (esDistOf n base x)
      (Function.update (IndexedMinPQ.empty n) v₀ (some (esDistOf n base x v₀))) :=
    esQueueValid_update (fun _ _ h => by simp [IndexedMinPQ.empty] at h) (fun _ _ => rfl)
      fun k hk => ⟨hvsrc, (Option.some.inj hk).symm, by
        rw [← Option.some.inj hk]
        omega⟩
  have hR2 := hR_old.weakenEdge_advance
    (qS := Function.update (IndexedMinPQ.empty n) v₀ (some (esDistOf n base x v₀)))
    hsrc_eq hG he_old he_dst he_other he_weak hsp₀ hsuf₀_eq
    hind_rest₀ hpre₀ (fun a h1 h2 => (hm2 a h1).trans (hm_eq a h2))
    ((hm2 _ (by omega)).trans hcur1) hq2 (fun _ _ => by simp [v₀])
  obtain ⟨y, t_r, hr_ex, hy_bnd, hy_br, hy_lock, hy_fib, hy_G, hy_R, hy_mod, hy_pot⟩ :=
    esRepairLoopCode_exec hSpace hVal hsrc_s' hb2 hbr2 hl2 hfib2 hG2 hR2
  refine ⟨z₂, t_i, y, t_r, hi_ex, hr_ex,
    ⟨hy_bnd, hsrc_s', hD_s', hy_br, hy_fib, by simp [hy_lock, hlock_s'],
      loaded, inLists, outLists, hy_G, fun h => by simp [hlock_s'] at h, fun _ => hy_R⟩,
    fun a ha => (hy_mod a ha).trans ((hmod2 a ha).trans (hm_eq a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega))),
    ?_⟩
  rw [hdom2, IndexedMinPQ.dom_empty, Finset.card_empty] at hpd2
  omega

private theorem esMaybeRepair_advDone {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀) (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind₀ : IndList (esInNextOf n mCap base x) (esInCurOf n base x arc₀.dst) suf₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hby : y.Bounded w) (hbry : ESBaseRegs n mCap capD source base y) (hlky : y.regs esLocked = 1)
    (hfry : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmy : ∀ a, a ≠ base + (11 * n + 1) + arc₀.dst.val → y.mem a = x.mem a)
    (hcur_y : esInCurOf n base y arc₀.dst = esInNextOf n mCap base x eid)
    (hnoq : arc₀.dst ≠ s'.source → esDistOf n base x arc₀.dst ≤ capD → False) :
    ESInv n mCap capD WMax w base source s' y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      evenShiloachPotential n mCap capD base y + esInCredit ≤
        evenShiloachPotential n mCap capD base x := by
  have hv₀_lt := arc₀.dst.isLt
  have hdrop := esPot_adv_inCur (capD := capD) hby arc₀.dst hlock hlky hfry hmy
    (hsuf₀_eq ▸ hind₀) hind_rest₀ hcur_y
  have hqEmpty : ESQueueValid s'.source capD (esDistOf n base x) (IndexedMinPQ.empty n) :=
    ⟨fun _ _ h => by simp [IndexedMinPQ.empty] at h,
     fun _ _ h => by simp [IndexedMinPQ.empty] at h,
     fun _ _ h => by simp [IndexedMinPQ.empty] at h⟩
  exact ⟨⟨hby, hsrc_s', hD_s', hbry,
    fibInv_of_es_mem_regs (x := x) hby (fun j _ => hfry j)
      (fun a ha => hmy a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
        omega)) hfib,
    by simp [hlky, hlock_s'], loaded, inLists, outLists,
    esGraph_of_non_dist_cur (fun a _ h2 => hmy a (by rcases h2 with h2 | h2 <;> omega)) hG,
    fun h => by simp [hlock_s'] at h,
    fun _ => hR_old.weakenEdge_advance hsrc_eq hG he_old he_dst he_other he_weak hsp₀ hsuf₀_eq
      hind_rest₀ hpre₀ (fun a _ hne => hmy a hne) hcur_y hqEmpty (fun h1 h2 => (hnoq h1 h2).elim)⟩,
    fun a ha => hmy a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega), hdrop.le⟩

private theorem esMaybeRepairCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES} (eid : Fin mCap)
    (arc₀ : WeightedArc n)
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (harg0 : x.regs esArg0 = eid.val)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    ∃ y t, ExecWithin w esMaybeRepairCode x y t ∧ ESInv n mCap capD WMax w base source s' y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 200 + evenShiloachPotential n mCap capD base x := by
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  have he_lt := eid.isLt
  have hdst_mem : x.mem (base + (13 * n + 1) + mCap + eid.val) = v₀.val := he_dst
  refine WP.bounded hb ?_
  by_cases hcur : esInCurOf n base x v₀ = eid.val + 1
  -- Case 1: `eid` was the active cursor parent of `v₀`; advance cursor and repair if needed.
  · obtain ⟨pre₀, suf₀, hsp₀, hind₀, hpre₀, _⟩ := hR_old.cur_split v₀
    obtain ⟨rest₀, hsuf₀_eq, hind_rest₀⟩ := hind₀.cons_of_head_eq_succ hcur
    have hcur_mem : x.mem (base + (11 * n + 1) + v₀.val) = eid.val + 1 := hcur
    have hsrc_v : source.val = s'.source.val := by rw [hsrc_s']
    by_cases hvsrc : v₀ = s'.source
    · have hvsrc_v : v₀.val = source.val := by rw [hvsrc, hsrc_s']
      have hcur_src : x.mem (base + (11 * n + 1) + source.val) = eid.val + 1 := hvsrc_v ▸ hcur_mem
      wram_exec * [esMaybeRepairCode, hdst_mem, hcur_mem, hcur_src, hvsrc_v]
      · intro hby
        obtain ⟨hI, hM, hP⟩ := esMaybeRepair_advDone hsrc_s' hD_s' hlock_s' hsrc_eq hlock hfib hG
          hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀ hind_rest₀ hpre₀ hby
          (esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp)) (by regs_frame)
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp [hvsrc_v]) (by wram_simp [esInCurOf, esInNextOf])
          (fun h _ => h hvsrc)
        exact ⟨hI, hM, by omega⟩
    · have hvsrc_v : v₀.val ≠ source.val := fun h => hvsrc (Fin.ext (h.trans hsrc_v))
      by_cases hdv_cap : esDistOf n base x v₀ < capD + 1
      · wram_exec * [esMaybeRepairCode, hdst_mem, hcur_mem, hvsrc_v,
          show x.mem (base + (9 * n + 1) + v₀.val) < capD + 1 from hdv_cap]
        · refine WP.name fun z₁ hz₁ => ?_
          have hb1 : z₁.Bounded w := by
            subst hz₁
            wram_bounded <;> wram_omega
          subst hz₁
          obtain ⟨z₂, t_i, y, t_r, hi_ex, hr_ex, hI, hM, hP⟩ :=
            esMaybeRepair_enqueue_step hSpace hVal hsrc_s' hD_s' hlock_s' hsrc_eq hvsrc hdv_cap
              hbr hlock hfib hG hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀
              hind_rest₀ hpre₀ hb1 (fun i _ _ => by wram_simp) (by regs_frame)
              (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
              (fun a ha => by wram_simp) (by wram_simp [esInCurOf, esInNextOf])
              (by wram_simp [v₀]) (by wram_simp [v₀, esDistOf])
          exact WP.of_execWithin hi_ex (WP.of_execWithin hr_ex fun _ => ⟨hI, hM, by omega⟩)
      · wram_exec * [esMaybeRepairCode, hdst_mem, hcur_mem, hvsrc_v,
          show ¬x.mem (base + (9 * n + 1) + v₀.val) < capD + 1 from hdv_cap]
        · intro hby
          obtain ⟨hI, hM, hP⟩ := esMaybeRepair_advDone hsrc_s' hD_s' hlock_s' hsrc_eq hlock hfib hG
            hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀ hind_rest₀ hpre₀ hby
            (esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp)) (by regs_frame)
            (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
            (fun a ha => by wram_simp) (by wram_simp [esInCurOf, esInNextOf])
            (fun _ hle => by
              dsimp only [v₀] at hdv_cap
              omega)
          exact ⟨hI, hM, by omega⟩
  -- Case 2: `eid` was not `v₀`'s active cursor parent; repair is a no-op.
  · wram_exec * [esMaybeRepairCode, hdst_mem,
      show x.mem (base + (11 * n + 1) + v₀.val) ≠ eid.val + 1 from hcur]
    · intro hby
      have hpe := esPot_of_mem_eq (n := n) (mCap := mCap) (capD := capD) (base := base) (x := x)
        (y := ((((((x.set esT1 (base + (13 * n + 1) + mCap + eid.val)).set esT0 v₀.val).set
          esT1 (base + (11 * n + 1) + v₀.val)).set
          esT2 (x.mem (base + (11 * n + 1) + v₀.val))).set
          esT3 (eid.val + 1)).set esT1 0))
        (by regs_frame) (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl)
      exact ⟨⟨hby, hsrc_s', hD_s', esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        fibInv_of_es_mem_regs (x := x) hby
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfib,
        by wram_simp [hlock, hlock_s'], loaded, inLists, outLists,
        esGraph_of_fib (x := x) (fun _ _ => rfl) hG, fun h => by simp [hlock_s'] at h,
        fun _ => esRepairInv_of_mem_eq (x := x) (fun _ _ => rfl)
          (hR_old.weakenEdge_keep hsrc_eq hG he_old he_dst he_other he_weak hcur)⟩,
        Modifies.refl _ _, by
          unfold esQueueCredit
          omega⟩

private theorem esRepairInv_of_act_wt {n mCap capD base : ℕ} {s : DecrementalSSSPState n mCap}
    {inLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
      x₁.mem a = x.mem a) (hR0 : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x) :
    ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x₁ :=
  esRepairInv_of_mem_eq (fun a ha => hm a (by rcases ha with h | h | h <;> omega)) hR0

private theorem esPot_of_act_wt {n mCap capD base : ℕ} {x x₁ : Data rES}
    (hl : x₁.regs esLocked = x.regs esLocked)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, x₁.regs (fFib j) = x.regs (fFib j))
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
      x₁.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base x₁ = evenShiloachPotential n mCap capD base x :=
  esPot_of_mem_eq hl (fun j _ => hfr j) fun a ha => hm a (by rcases ha with h | h <;> omega)

private theorem esGraph_of_act_wt {n mCap WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
      x₁.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hB : ∀ e ∈ loaded, esSrcOf n mCap base x₁ e < n ∧ esDstOf n mCap base x₁ e < n ∧
      0 < esWtOf n mCap base x₁ e ∧ esWtOf n mCap base x₁ e ≤ WMax)
    (hE : ∀ e : Fin mCap, match s'.edges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base x₁ e = 1 ∧
        esSrcOf n mCap base x₁ e = arc.src.val ∧ esDstOf n mCap base x₁ e = arc.dst.val ∧
        esWtOf n mCap base x₁ e = arc.weight
      | none => esActOf n mCap base x₁ e = 0) :
    ESGraphInv n mCap WMax base s' loaded inLists outLists x₁ :=
  esGraph_of_views
    (memSlice_eq fun a _ _ => hm a (Or.inl (by omega)))
    (memSlice_eq fun a _ _ => hm a (Or.inl (by omega)))
    (memSlice_eq fun a _ _ => hm a (Or.inl (by omega)))
    (memSlice_eq fun a _ _ => hm a (Or.inl (by omega)))
    (memSlice_eq fun a _ _ => hm a (Or.inr (by omega)))
    (memSlice_eq fun a _ _ => hm a (Or.inr (by omega))) hG hB hE

private theorem esActWtUpdate_maybeRepair {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (eid : Fin mCap) (arc₀ : WeightedArc n) (newEdges : Fin mCap → Option (WeightedArc n))
    (addr val : ℕ) (haddr_lo : base + (13 * n + 1) + 2 * mCap ≤ addr)
    (haddr_hi : addr < base + (13 * n + 1) + 4 * mCap) (hval_fit : Fits w val)
    (hb : x.Bounded w) (hsrc_s : s.source = source) (hD_s : s.capD = capD)
    (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hlock_x : x.regs esLocked = if s.locked then 1 else 0)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : s.locked = true → ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (hlock_s : s.locked = true) (harg0 : x.regs esArg0 = eid.val) (he_old : s.edges eid = some arc₀)
    (hB : ∀ e ∈ loaded,
      let x₁ := (x.set esT1 addr).write addr val
      esSrcOf n mCap base x₁ e < n ∧ esDstOf n mCap base x₁ e < n ∧
        0 < esWtOf n mCap base x₁ e ∧ esWtOf n mCap base x₁ e ≤ WMax)
    (hE : ∀ e : Fin mCap,
      let x₁ := (x.set esT1 addr).write addr val
      match newEdges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base x₁ e = 1 ∧
        esSrcOf n mCap base x₁ e = arc.src.val ∧ esDstOf n mCap base x₁ e = arc.dst.val ∧
        esWtOf n mCap base x₁ e = arc.weight
      | none => esActOf n mCap base x₁ e = 0)
    (he_other : ∀ e, e ≠ eid → newEdges e = s.edges e)
    (he_weak : ∀ arc', newEdges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    ∃ y t, ExecWithin w esMaybeRepairCode ((x.set esT1 addr).write addr val) y t ∧
      ESInv n mCap capD WMax w base source { s with edges := newEdges } y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 200 + evenShiloachPotential n mCap capD base x := by
  have hlock1 : x.regs esLocked = 1 := by simpa [hlock_s] using hlock_x
  let x₁ := (x.set esT1 addr).write addr val
  have hbx₁ : x₁.Bounded w := by
    dsimp only [x₁]
    wram_bounded
    wram_omega
  have hm_o (a : ℕ) (hne : a ≠ addr) : x₁.mem a = x.mem a := by wram_simp [x₁]
  have hm_aw (a : ℕ) (h : a < base + (13 * n + 1) + 2 * mCap ∨
      base + (13 * n + 1) + 4 * mCap ≤ a) : x₁.mem a = x.mem a :=
    hm_o a (by rcases h with h | h <;> omega)
  have hfib_r (j : Fin FibonacciHeap.rFib) : x₁.regs (fFib j) = x.regs (fFib j) := by
    simp (disch := decide) only [x₁, set_regs_fFib, write_regs_fFib]
  have hfib₁ := fibInv_of_es_mem_regs (x := x) hbx₁ (fun j _ => hfib_r j)
    (fun a ha => hm_o a (by
      simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
      omega)) hfib
  have hpx₁ := esPot_of_act_wt (capD := capD) (by regs_frame) hfib_r hm_aw
  have hm_e := hG.edges_match eid
  rw [he_old] at hm_e
  have heid_lt := eid.isLt
  obtain ⟨y, t_r, hr_ex, hy_inv, hy_mod, hy_pot⟩ :=
    esMaybeRepairCode_exec hSpace hVal (s := s) (s' := { s with edges := newEdges }) eid arc₀
      hsrc_s hD_s hlock_s rfl hbx₁ (esBaseRegs_of_eq hbr fun _ _ _ => by wram_simp [x₁])
      (by wram_simp [x₁, hlock1]) (by wram_simp [x₁, harg0]) hfib₁
      (esGraph_of_act_wt hm_aw hG hB hE)
      (esRepairInv_of_act_wt hm_aw (hR hlock_s)) he_old
      ((hm_o _ (by omega)).trans hm_e.right.right.right.left) he_other he_weak
  exact ⟨y, t_r, hr_ex, hy_inv, fun a ha => (hy_mod a ha).trans (hm_o a (by
    simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
    omega)), by omega⟩

/-- `esDeleteEdgeCode` tombstones edge `eid` and runs `esMaybeRepairCode` in `O(log n)` amortized
Word-RAM instructions. -/
theorem esDeleteEdgeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.deleteEdge eid)) (harg0 : x.regs esArg0 = eid.val) :
    ∃ y t, ExecWithin w esDeleteEdgeCode x y t ∧
      ESInv n mCap capD WMax w base source { s with edges := Function.update s.edges eid none } y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 220 + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, _, hR⟩ := hinv
  obtain ⟨hlock_s, hsome⟩ := hval
  obtain ⟨arc₀, he_old⟩ := Option.isSome_iff_exists.mp hsome
  have he_lt := eid.isLt
  refine WP.bounded hb ?_
  wram_exec * [esDeleteEdgeCode]
  · have hm_o (a : ℕ) (hne : a ≠ base + (13 * n + 1) + 3 * mCap + eid.val) :
        ((x.set esT1 (base + (13 * n + 1) + 3 * mCap + eid.val)).write
          (base + (13 * n + 1) + 3 * mCap + eid.val) 0).mem a = x.mem a := by wram_simp
    obtain ⟨y, t_r, hr_ex, hy_inv, hy_mod, hy_pot⟩ :=
      esActWtUpdate_maybeRepair hSpace hVal eid arc₀ (Function.update s.edges eid none)
        (base + (13 * n + 1) + 3 * mCap + eid.val) 0 (by omega) (by omega) (by wram_omega)
        hb hsrc_s hD_s hbr hfib hlock_x hG hR hlock_s harg0 he_old
        (fun e he => by
          have := e.isLt
          have hlb := hG.loaded_bounds e he
          exact ⟨(hm_o _ (by omega)).trans_lt hlb.left,
            (hm_o _ (by omega)).trans_lt hlb.right.left,
            by
              rw [esWtOf, hm_o _ (by omega)]
              exact hlb.right.right.left,
            (hm_o _ (by omega)).trans_le hlb.right.right.right⟩)
        (fun e => by
          by_cases he : e = eid
          · subst he
            simp only [Function.update_self, esActOf]
            wram_simp
          · have := e.isLt
            have := Fin.val_ne_of_ne he
            simp only [Function.update_of_ne he]
            have hm := hG.edges_match e
            cases hopt : s.edges e with
            | none =>
              rw [hopt] at hm
              exact (hm_o _ (by omega)).trans hm
            | some arc =>
              rw [hopt] at hm
              exact ⟨hm.left, (hm_o _ (by omega)).trans hm.right.left,
                (hm_o _ (by omega)).trans hm.right.right.left,
                (hm_o _ (by omega)).trans hm.right.right.right.left,
                (hm_o _ (by omega)).trans hm.right.right.right.right⟩)
        (fun e he => Function.update_of_ne he none s.edges) (fun _ h => by simp at h)
    exact WP.of_execWithin hr_ex fun _ => ⟨hy_inv, hy_mod, by omega⟩

/-- `esIncreaseWeightCode` overwrites `weight[eid]` with `newW` and runs `esMaybeRepairCode` in
`O(log n)` amortized Word-RAM instructions. -/
theorem esIncreaseWeightCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap) (newW : ℕ)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.increaseWeight eid newW))
    (harg0 : x.regs esArg0 = eid.val) (harg1 : x.regs esArg1 = newW) :
    ∃ y t, ExecWithin w esIncreaseWeightCode x y t ∧
      ESInv n mCap capD WMax w base source (decrementalStep s (.increaseWeight eid newW)).fst y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 220 + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, _, hR⟩ := hinv
  obtain ⟨hlock_s, hmatch⟩ := hval
  cases he_old : s.edges eid with
  | none => simp [he_old] at hmatch
  | some arc₀ =>
    simp only [he_old] at hmatch
    obtain ⟨hwt_pos, hwt_lt, hwt_le⟩ := hmatch
    have hm_e := hG.edges_match eid
    rw [he_old] at hm_e
    have he_lt := eid.isLt
    let newEdges := Function.update s.edges eid (some { arc₀ with weight := newW })
    have hstep_eq : (decrementalStep s (.increaseWeight eid newW)).fst =
        { s with edges := newEdges } := by simp [decrementalStep, he_old, newEdges]
    rw [hstep_eq]
    refine WP.bounded hb ?_
    wram_exec * [esIncreaseWeightCode]
    · have hm_o (a : ℕ) (hne : a ≠ base + (13 * n + 1) + 2 * mCap + eid.val) :
          ((x.set esT1 (base + (13 * n + 1) + 2 * mCap + eid.val)).write
            (base + (13 * n + 1) + 2 * mCap + eid.val) newW).mem a = x.mem a := by wram_simp
      obtain ⟨y, t_r, hr_ex, hy_inv, hy_mod, hy_pot⟩ :=
        esActWtUpdate_maybeRepair hSpace hVal eid arc₀ newEdges
          (base + (13 * n + 1) + 2 * mCap + eid.val) newW (by omega) (by omega)
          (hVal.of_le (by omega)) hb hsrc_s hD_s hbr hfib hlock_x hG hR hlock_s harg0 he_old
          (fun e he => by
            have := e.isLt
            have hb0 := hG.loaded_bounds e he
            by_cases hee : e = eid
            · subst hee
              exact ⟨(hm_o _ (by omega)).trans_lt hb0.left,
                (hm_o _ (by omega)).trans_lt hb0.right.left,
                by
                  wram_simp [esWtOf]
                  omega,
                by wram_simp [esWtOf, hwt_le]⟩
            · have := Fin.val_ne_of_ne hee
              exact ⟨(hm_o _ (by omega)).trans_lt hb0.left,
                (hm_o _ (by omega)).trans_lt hb0.right.left,
                by
                  rw [esWtOf, hm_o _ (by omega)]
                  exact hb0.right.right.left,
                (hm_o _ (by omega)).trans_le hb0.right.right.right⟩)
          (fun e => by
            have := e.isLt
            by_cases hee : e = eid
            · subst hee
              simp only [newEdges, Function.update_self]
              exact ⟨hm_e.left, (hm_o _ (by omega)).trans hm_e.right.left,
                (hm_o _ (by omega)).trans hm_e.right.right.left,
                (hm_o _ (by omega)).trans hm_e.right.right.right.left, by wram_simp [esWtOf]⟩
            · have := Fin.val_ne_of_ne hee
              simp only [newEdges, Function.update_of_ne hee]
              have hm := hG.edges_match e
              cases hopt : s.edges e with
              | none =>
                rw [hopt] at hm
                exact (hm_o _ (by omega)).trans hm
              | some arc =>
                rw [hopt] at hm
                exact ⟨hm.left, (hm_o _ (by omega)).trans hm.right.left,
                  (hm_o _ (by omega)).trans hm.right.right.left,
                  (hm_o _ (by omega)).trans hm.right.right.right.left,
                  (hm_o _ (by omega)).trans hm.right.right.right.right⟩)
          (fun e he => Function.update_of_ne he _ s.edges)
          (fun arc' h => by
            obtain rfl : { arc₀ with weight := newW } = arc' :=
              Option.some.inj (by simpa [newEdges] using h)
            exact ⟨rfl, rfl, hwt_lt⟩)
      exact WP.of_execWithin hr_ex fun _ => ⟨hy_inv, hy_mod, by omega⟩

end Cslib.DataStructure.DynamicGraph
