/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.InitAndScan
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Even–Shiloach Decremental SSSP: Priority-Queue Helpers and Outgoing Notification Loop

This module proves reusable register/potential framing helpers, `FibonacciHeap` inline call
specifications (`esCallIsEmpty_step`, `esCallInsert_step`,
`esCallExtractMin_step`), and the outgoing-adjacency notification loop `esNotifyOutCode_exec`
for Even–Shiloach decremental shortest paths [EvenShiloach1981].

## Main definitions

* `Cslib.DataStructure.DynamicGraph.ESRepairStepPost`: `Prop`-valued postcondition structure
  bundling the invariants, memory framing, and amortized potential bound of a repair step.

## Main results

* `Cslib.DataStructure.DynamicGraph.esAdvInCur_step`, `esPot_fib_delta`: potential accounting for
  single incoming-cursor advances and embedded `FibonacciHeap` operations.
* `Cslib.DataStructure.DynamicGraph.esCallIsEmpty_step`,
  `esCallInsert_step`, `esCallExtractMin_step`: inline call specifications for the embedded
  `FibonacciHeap`.
* `Cslib.DataStructure.DynamicGraph.esNotifyOutCode_exec`: verifies that scanning `outLists x₀`
  after incrementing `dist[x₀]` advances invalidated neighbor cursors and enqueues newly orphaned
  vertices in amortized time `esOutCredit n * (outLists x₀).length + 6`.

## Implementation notes

* `ESRepairStepPost` is a documented `Prop`-valued structure shared between outgoing notification
  and the main orphan-repair loop, avoiding repeated 8-conjunct postcondition tuples.
* All embedded `FibonacciHeap` calls preserve registers `42..79` outside their copied output
  registers and modify only `[base, base + 9 * n + 1)`.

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

/-! ### Reusable Framing, Potential Delta, and `FibonacciHeap` Step Helpers -/

theorem esGraph_of_non_dist_cur {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (10 * n + 1) ≤ a →
      (a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a) → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y :=
  esGraph_of_mem_eq (fun a h1 h2 _ => hmem a h1 h2) hG

theorem esPot_inCur_update {n mCap capD base : ℕ} {x y : Data rES} (v₀ : Fin n)
    (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y +
      esInCredit * (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v₀)).length =
    evenShiloachPotential n mCap capD base x +
      esInCredit * (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v₀)).length := by
  have hsz : (y.comap fFib).regs FibonacciHeap.szReg = (x.comap fFib).regs FibonacciHeap.szReg :=
    hfib_r _
  have hpf := FibonacciHeap.potential_supported (x := x.comap fFib) (x' := y.comap fFib)
    fun j _ => hfib_r j
  have hd : esDistOf n base y = esDistOf n base x := memSlice_eq fun a _ _ => hmem a (by omega)
  have hih : esInHeadOf n base y = esInHeadOf n base x := memSlice_eq fun a _ _ => hmem a (by omega)
  have hoh : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a _ _ => hmem a (by omega)
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a _ _ => hmem a (by omega)
  have hon : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a _ _ => hmem a (by omega)
  have hsum := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => 2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
      (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)
    (fun v => 2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
      (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base y v)).length)
    (Finset.mem_univ v₀) (fun v _ hv => by
      have := Fin.val_ne_of_ne hv
      rw [show esInCurOf n base y v = esInCurOf n base x v from hmem _ (by omega)])
  have hmul := congrArg (esInCredit * ·) hsum
  simp only [Nat.mul_add] at hmul
  simp only [evenShiloachPotential, hx_lock, hy_lock, one_ne_zero, ↓reduceIte]
  rw [hsz, hpf, hd, hih, hoh, hin, hon]
  omega

theorem esPot_adv_inCur {n mCap capD w base : ℕ} {x y : Data rES}
    (_hb : y.Bounded w) (v₀ : Fin n) {e : Fin mCap} {rest : List (Fin mCap)}
    (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a)
    (hind_old : IndList (esInNextOf n mCap base x) (esInCurOf n base x v₀) (e :: rest))
    (hind_new : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x e) rest)
    (hcur_new : esInCurOf n base y v₀ = esInNextOf n mCap base x e) :
    evenShiloachPotential n mCap capD base y + esInCredit =
      evenShiloachPotential n mCap capD base x := by
  have hupd := esPot_inCur_update (mCap := mCap) (capD := capD) v₀ hx_lock hy_lock hfib_r hmem
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    funext fun e' => hmem _ (by
      have := e'.isLt
      omega)
  rw [hind_old.walkList_mCap, hin, hcur_new, hind_new.walkList_mCap] at hupd
  simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hupd
  omega

theorem esAdvInCur_step {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x y : Data rES} (v₀ : Fin n) {e : Fin mCap}
    {rest : List (Fin mCap)}
    (hb : y.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i)
    (hlock_eq : y.regs esLocked = x.regs esLocked)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a)
    (hind_old : IndList (esInNextOf n mCap base x) (esInCurOf n base x v₀) (e :: rest))
    (hind_new : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x e) rest)
    (hcur_new : esInCurOf n base y v₀ = esInNextOf n mCap base x e) :
    ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧
      evenShiloachPotential n mCap capD base y + esInCredit =
        evenShiloachPotential n mCap capD base x := by
  have hl1 := hlock_eq.trans hlock
  refine ⟨esBaseRegs_of_eq hbr hbr_eq, hl1, fibInv_of_es_mem_regs hb (fun j _ => hfib_r j)
    (fun a ha => hmem a (by
      simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
      omega)) hfib,
    esPot_adv_inCur (capD := capD) hb v₀ hlock hl1 hfib_r hmem hind_old hind_new hcur_new⟩

private theorem esBounded_of_fib {n capD w base : ℕ} {qS : IndexedMinPQ.State n}
    {x y : Data rES} (hb : x.Bounded w)
    (hy_fib : FibonacciHeap.FibInv n capD w base qS (y.comap fFib))
    (hy_regs : ∀ j ∉ Set.range fFib, y.regs j = x.regs j) : y.Bounded w :=
  ⟨fun i => by
    by_cases hi : i ∈ Set.range fFib
    · obtain ⟨j, rfl⟩ := hi
      exact hy_fib.left.left j
    · rw [hy_regs i hi]
      exact hb.left i, hy_fib.left.right⟩

theorem esState_of_step {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x y : Data rES}
    (hb : y.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i)
    (hlock_eq : y.regs esLocked = x.regs esLocked)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem_fib : ∀ a, a < base + (9 * n + 1) → y.mem a = x.mem a) :
    ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS (y.comap fFib) :=
  ⟨esBaseRegs_of_eq hbr hbr_eq, hlock_eq.trans hlock,
    fibInv_of_es_mem_regs hb (fun j _ => hfib_r j)
      (fun a ha => hmem_fib a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
        omega)) hfib⟩

theorem esPot_fib_delta {n mCap capD w base : ℕ} {qS₁ qS₂ : IndexedMinPQ.State n}
    {x y : Data rES} (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib1 : FibonacciHeap.FibInv n capD w base qS₁ (x.comap fFib))
    (hfib2 : FibonacciHeap.FibInv n capD w base qS₂ (y.comap fFib))
    (hmem : ∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y + FibonacciHeap.potential (x.comap fFib) +
      esQueueCredit n * (IndexedMinPQ.dom qS₁).card =
    evenShiloachPotential n mCap capD base x + FibonacciHeap.potential (y.comap fFib) +
      esQueueCredit n * (IndexedMinPQ.dom qS₂).card := by
  obtain ⟨_, _, _, _, _, _, hsz1, _, _, _, _⟩ := hfib1.right.right
  obtain ⟨_, _, _, _, _, _, hsz2, _, _, _, _⟩ := hfib2.right.right
  dsimp only [FibonacciHeap.RawState.ofData] at hsz1 hsz2
  have hd : esDistOf n base y = esDistOf n base x := funext fun v => hmem _ (by omega)
  have hih : esInHeadOf n base y = esInHeadOf n base x := funext fun v => hmem _ (by omega)
  have hic : esInCurOf n base y = esInCurOf n base x := funext fun v => hmem _ (by omega)
  have hoh : esOutHeadOf n base y = esOutHeadOf n base x := funext fun v => hmem _ (by omega)
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    funext fun e => hmem _ (by omega)
  have hon : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    funext fun e => hmem _ (by omega)
  simp only [evenShiloachPotential, hx_lock, hy_lock, one_ne_zero, ↓reduceIte]
  rw [hsz1, hsz2, hd, hih, hic, hoh, hin, hon]
  omega

theorem esCallIsEmpty_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) :
    ∃ y t, ExecWithin w (ram_exact[
      ⟪FibonacciHeap.code.callIsEmpty fFib esZeroP⟫; esT7 ← fibOutFlag]) x y t ∧
      y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
      (∀ i : Fin rES, 42 ≤ i.val → i ≠ esT7 → y.regs i = x.regs i) ∧
      FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧
      (y.regs esT7 = 0 ↔ IndexedMinPQ.dom qS ≠ ∅) ∧
      (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + FibonacciHeap.potential (y.comap fFib) ≤ 16 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) := by wram_omega
  obtain ⟨z, t₀, he, hne, hz_fib, hz_mod, hz_regs, hz_pot⟩ := FibonacciHeap.code.callIsEmpty_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) rfl rfl fFib_injective
    (zeroReg_c := esZeroP) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) hfib hbr.regs_zeroP
  have hz_bnd := esBounded_of_fib hb hz_fib hz_regs
  let y := z.set esT7 (z.regs fibOutFlag)
  have hcopy : ExecWithin w (ram_exact[esT7 ← fibOutFlag] : Code .exact rES) z y 1 :=
    (Exec.op (by simp [Op.eval, y])).within
  have hy_bnd : y.Bounded w := by
    dsimp only [y]
    wram_bounded
  have hy_regs (i : Fin rES) (h42 : 42 ≤ i.val) (hne7 : i ≠ esT7) : y.regs i = x.regs i :=
    (Data.set_regs_of_ne hne7 _).trans (hz_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj)
  have hpf : FibonacciHeap.potential (y.comap fFib) = FibonacciHeap.potential (z.comap fFib) :=
    FibonacciHeap.potential_supported fun j _ => set_regs_fFib (by decide) j
  simp only [FibonacciHeap.charge, FibonacciHeap.tEmpty] at hz_pot
  exact ⟨y, t₀ + 1, he.seq hcopy, hy_bnd,
    esBaseRegs_of_eq hbr fun i h1 h2 => hy_regs i h1 (fun h => absurd (h ▸ h2) (by decide)),
    hy_regs, fibInv_of_es_mem_regs (x := z) hy_bnd (fun j _ => set_regs_fFib (by decide) j)
      (fun _ _ => rfl) hz_fib,
    by
      change z.regs (fFib FibonacciHeap.code.outFlag) = 0 ↔ _
      exact hne,
    fun a ha => esMem_eq_of_fib hz_mod ha, esModifies_fib hz_mod, by omega⟩

private theorem esCallGetKey_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES} (vReg : Fin rES) (hv42 : 42 ≤ vReg.val)
    (v : Fin n) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hv_reg : x.regs vReg = v.val) (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) :
    ∃ y t, ExecWithin w (FibonacciHeap.code.callGetKey fFib esZeroP esOneP vReg) x y t ∧
      y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
      (∀ i : Fin rES, 42 ≤ i.val → y.regs i = x.regs i) ∧
      FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧
      (y.regs fibOutFlag = 0 ↔ qS v = none) ∧
      (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + FibonacciHeap.potential (y.comap fFib) ≤ 20 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) := by wram_omega
  obtain ⟨y, t, he, hdec, hy_fib, hy_mod, hy_regs, hy_pot⟩ := FibonacciHeap.code.callGetKey_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) (FibonacciHeap.space_lower n) hSfib
    rfl rfl fFib_injective (zeroReg_c := esZeroP) (oneReg_c := esOneP) (vReg_c := vReg)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j hv42 hj) v hfib hbr.regs_zeroP hbr.regs_oneP hv_reg
  have hy_bnd := esBounded_of_fib hb hy_fib hy_regs
  have hiff : y.regs fibOutFlag = 0 ↔ qS v = none := by
    simp only [PQCode.decode, FibonacciHeap.code, Data.comap, Function.comp_apply] at hdec
    by_cases h0 : y.regs (fFib FibonacciHeap.outFlag) = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hdec
      exact ⟨fun _ => hdec.symm, fun _ => h0⟩
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hdec
      exact ⟨fun h => absurd h h0, fun h => by simp [h] at hdec⟩
  simp only [FibonacciHeap.charge, FibonacciHeap.tGet] at hy_pot
  exact ⟨y, t, he, hy_bnd, esBaseRegs_of_not_range_fFib hbr hy_regs,
    fun i h42 => hy_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj, hy_fib, hiff,
    fun a ha => esMem_eq_of_fib hy_mod ha, esModifies_fib hy_mod, by omega⟩

theorem esCallInsert_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES} (vReg kReg : Fin rES)
    (hv42 : 42 ≤ vReg.val) (hk42 : 42 ≤ kReg.val) (v : Fin n) (k : ℕ)
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hv_reg : x.regs vReg = v.val) (hk_reg : x.regs kReg = k)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hnone : qS v = none) (hk : k ≤ capD) :
    ∃ y t, ExecWithin w (FibonacciHeap.code.callInsert fFib esZeroP esOneP vReg kReg) x y t ∧
      y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
      (∀ i : Fin rES, 42 ≤ i.val → y.regs i = x.regs i) ∧
      FibonacciHeap.FibInv n capD w base (Function.update qS v (some k)) (y.comap fFib) ∧
      (IndexedMinPQ.dom (Function.update qS v (some k))).card = (IndexedMinPQ.dom qS).card + 1 ∧
      (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + FibonacciHeap.potential (y.comap fFib) ≤
        135 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) := by wram_omega
  obtain ⟨y, t, he, hy_fib, hy_mod, hy_regs, hy_pot⟩ := FibonacciHeap.code.callInsert_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) (FibonacciHeap.space_lower n) hSfib
    hKfib rfl fFib_injective (zeroReg_c := esZeroP) (oneReg_c := esOneP)
    (vReg_c := vReg) (kReg_c := kReg)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j hv42 hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j hk42 hj)
    hfib ⟨hnone, hk⟩ hbr.regs_zeroP hbr.regs_oneP hv_reg hk_reg
  have hy_bnd := esBounded_of_fib hb hy_fib hy_regs
  have hdom : (IndexedMinPQ.dom (Function.update qS v (some k))).card =
      (IndexedMinPQ.dom qS).card + 1 := by
    have hnm : v ∉ IndexedMinPQ.dom qS := IndexedMinPQ.notMem_dom_iff.mpr hnone
    rw [IndexedMinPQ.dom_insert, Finset.card_insert_of_notMem hnm]
  simp only [FibonacciHeap.charge, FibonacciHeap.tIns] at hy_pot
  exact ⟨y, t, he, hy_bnd, esBaseRegs_of_not_range_fFib hbr hy_regs,
    fun i h42 => hy_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj, hy_fib, hdom,
    fun a ha => esMem_eq_of_fib hy_mod ha, esModifies_fib hy_mod, by omega⟩

theorem esCallExtractMin_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) (hne : IndexedMinPQ.dom qS ≠ ∅) :
    ∃ (y : Data rES) (t : ℕ) (x₀ : Fin n) (d₀ : ℕ), ExecWithin w (ram_exact[
      ⟪FibonacciHeap.code.callExtractMin fFib esOneP⟫; esT0 ← fibOutV; esT2 ← fibOutK]) x y t ∧
      IndexedMinPQ.findMin qS = some (x₀, d₀) ∧ qS x₀ = some d₀ ∧
      y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esT0 = x₀.val ∧ y.regs esT2 = d₀ ∧
      (∀ i : Fin rES, 42 ≤ i.val → i ≠ esT0 → i ≠ esT2 → y.regs i = x.regs i) ∧
      FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (y.comap fFib) ∧
      (IndexedMinPQ.dom (Function.update qS x₀ none)).card + 1 = (IndexedMinPQ.dom qS).card ∧
      (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + FibonacciHeap.potential (y.comap fFib) ≤
        420 * (Nat.log 2 (max n 2) + 1) + 3 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) := by wram_omega
  have hSp1 : 1 ≤ FibonacciHeap.space n := by wram_omega
  obtain ⟨z, t₀, he, hdec, hz_fib, hz_mod, hz_regs, hz_pot⟩ :=
    FibonacciHeap.code.callExtractMin_exec
      (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib)
      hSp1 hSfib rfl rfl fFib_injective (oneReg_c := esOneP) hfib hbr.regs_oneP
  cases hfm : IndexedMinPQ.findMin qS with
  | none => exact absurd (IndexedMinPQ.findMin_eq_none_iff.mp hfm) hne
  | some p =>
    obtain ⟨x₀, d₀⟩ := p
    have hstep : (indexedMinPQSpec n capD).stepFn qS .extractMin =
        (Function.update qS x₀ none, some (x₀, d₀)) := by
      simp [indexedMinPQSpec, IndexedMinPQ.step, hfm]
    rw [hstep] at hdec hz_fib
    -- Decode `(x₀, d₀)` from `fibOutV` and `fibOutK`.
    have hout : z.regs fibOutV = x₀.val ∧ z.regs fibOutK = d₀ := by
      simp only [PQCode.decode, FibonacciHeap.code, Data.comap, Function.comp_apply] at hdec
      by_cases h0 : z.regs (fFib FibonacciHeap.outFlag) = 0
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hdec
        cases hdec
      · simp only [h0, ↓reduceIte] at hdec
        by_cases hlt : z.regs (fFib FibonacciHeap.outV) < n
        · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hdec
          exact ⟨congrArg Fin.val hdec.left, hdec.right⟩
        · simp only [hlt, ↓reduceDIte] at hdec
          cases hdec
    have hz_bnd := esBounded_of_fib hb hz_fib hz_regs
    -- Copy extracted vertex and key into `esT0` and `esT2`.
    let y := (z.set esT0 x₀.val).set esT2 d₀
    have hcopy : ExecWithin w (ram_exact[esT0 ← fibOutV; esT2 ← fibOutK] : Code .exact rES)
        z y 2 := by
      refine WP.execWithin ?_
      wram_exec [hout.left, hout.right, y]
      rfl
    have hy_bnd : y.Bounded w := by
      dsimp only [y]
      wram_bounded
      · exact hout.left ▸ hz_bnd.left fibOutV
      · exact hout.right ▸ hz_bnd.left fibOutK
    have hy_regs (i : Fin rES) (h42 : 42 ≤ i.val) (hn0 : i ≠ esT0) (hn2 : i ≠ esT2) :
        y.regs i = x.regs i :=
      (Data.set_regs_of_ne hn2 _).trans <| (Data.set_regs_of_ne hn0 _).trans <|
        hz_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj
    have hdom : (IndexedMinPQ.dom (Function.update qS x₀ none)).card + 1 =
        (IndexedMinPQ.dom qS).card := by
      rw [IndexedMinPQ.dom_erase_update,
        Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hfm)]
    have hpf : FibonacciHeap.potential (y.comap fFib) = FibonacciHeap.potential (z.comap fFib) :=
      FibonacciHeap.potential_supported fun j _ => by
        simp (disch := decide) only [Data.comap, Function.comp_apply, y, set_regs_fFib]
    have hchg : FibonacciHeap.charge n qS .extractMin ≤ 420 * (Nat.log 2 (max n 2) + 1) := by
      have h1 := FibonacciHeap.charge_extractMin_le_tExt n qS
      have h2 := Nat.log_mono_right (b := 2) (le_max_left n 2)
      unfold FibonacciHeap.tExt at h1
      omega
    exact ⟨y, t₀ + 2, x₀, d₀, he.seq hcopy, rfl, IndexedMinPQ.findMin_eq_some_state hfm, hy_bnd,
      esBaseRegs_of_eq hbr fun i h1 h2 => hy_regs i h1
        (fun h => absurd (h ▸ h2) (by decide)) (fun h => absurd (h ▸ h2) (by decide)),
      by simp [y], by simp [y], hy_regs, fibInv_of_es_mem_regs (x := z) hy_bnd
        (fun j _ => by simp (disch := decide) only [y, set_regs_fFib]) (fun _ _ => rfl) hz_fib,
      hdom, fun a ha => esMem_eq_of_fib hz_mod ha, esModifies_fib hz_mod, by
        change t₀ + FibonacciHeap.potential (z.comap fFib) ≤
          1 + FibonacciHeap.charge n qS .extractMin + FibonacciHeap.potential (x.comap fFib)
          at hz_pot
        omega⟩

/-! ### Outgoing Notification Loop (`esNotifyOutCode`) -/

/-- Postcondition bundle for an orphan-repair or notification step from `x` to `y` with amortized
slack `slack`. -/
structure ESRepairStepPost (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x : Data rES) (slack : ℕ)
    (y : Data rES) (qS' : IndexedMinPQ.State n) (t : ℕ) : Prop where
  /-- Word-bounded post-state. -/
  bounded : y.Bounded w
  /-- Persistent register invariant holds in `y`. -/
  baseRegs : ESBaseRegs n mCap capD source base y
  /-- Lock register stays `1`. -/
  locked_eq : y.regs esLocked = 1
  /-- Embedded `FibonacciHeap` represents `qS'`. -/
  fibInv : FibonacciHeap.FibInv n capD w base qS' (y.comap fFib)
  /-- Graph adjacency/edge invariant holds in `y`. -/
  graphInv : ESGraphInv n mCap WMax base s loaded inLists outLists y
  /-- Orphan-repair invariant holds for `qS'` in `y`. -/
  repairInv : ESRepairInv n mCap capD base s inLists qS' y
  /-- Memory modifications stay inside `[base, base + evenShiloachSpace n mCap)`. -/
  modifies : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem
  /-- Amortized instruction + potential inequality with additive slack `slack`. -/
  pot_le : t + evenShiloachPotential n mCap capD base y ≤
    evenShiloachPotential n mCap capD base x + slack

private structure ESNotifyInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x₀ : Fin n) (dist₀ : Fin n → ℕ)
    (remOut : List (Fin mCap)) (qState : IndexedMinPQ.State n) (z : Data rES) : Prop where
  bnd : z.Bounded w
  br : ESBaseRegs n mCap capD source base z
  lock : z.regs esLocked = 1
  t0 : z.regs esT0 = x₀.val
  fib : FibonacciHeap.FibInv n capD w base qState (z.comap fFib)
  graph : ESGraphInv n mCap WMax base s loaded inLists outLists z
  dist_eq : esDistOf n base z = dist₀
  dist_source : dist₀ s.source = 0
  dist_le : ∀ v : Fin n, dist₀ v ≤ capD + 1
  tri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
    dist₀ arc.dst ≤ dist₀ arc.src + arc.weight
  out_strict : ∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
    dist₀ arc.dst < dist₀ x₀ + arc.weight
  q_valid : ESQueueValid s.source capD dist₀ qState
  x0_handled : x₀ = s.source ∨ qState x₀ ≠ none ∨ dist₀ x₀ = capD + 1
  rem_ind : IndList (esOutNextOf n mCap base z) (z.regs esT3) remOut
  rem_sub : ∀ e ∈ remOut, e ∈ outLists x₀
  cur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
    inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z) (esInCurOf n base z v) suf ∧
    (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
      dist₀ v < dist₀ arc.src + arc.weight) ∧
    (v ≠ s.source → qState v = none → dist₀ v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
        (dist₀ arc.src + arc.weight = dist₀ v ∨
         (e ∈ remOut ∧ arc.src = x₀ ∧ dist₀ arc.src + arc.weight = dist₀ v + 1)))

private theorem esNotifyInv_to_repairInv {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {qState : IndexedMinPQ.State n} {z : Data rES}
    (h : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ [] qState
      z) : ESRepairInv n mCap capD base s inLists qState z := by
  refine ⟨h.dist_eq ▸ h.dist_source, fun v => h.dist_eq ▸ h.dist_le v,
    fun e arc hopt => h.dist_eq ▸ h.tri e arc hopt,
    fun v k hq => ⟨h.q_valid.ne_source v k hq, h.dist_eq ▸ h.q_valid.key_eq v k hq,
      h.q_valid.key_le v k hq⟩,
    fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := h.cur_split v
  refine ⟨pre, suf, hsp, hind, fun e he arc hopt => h.dist_eq ▸ hpre e he arc hopt,
    fun hvs hq hle => ?_⟩
  rw [h.dist_eq] at hle ⊢
  obtain ⟨e, rest, arc, hsuf, hopt, hdisj⟩ := hpar hvs hq hle
  rcases hdisj with htight | ⟨hm, _⟩
  · exact ⟨e, rest, arc, hsuf, hopt, htight⟩
  · cases hm

private theorem ESNotifyInv.skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {t₁ : ℕ} (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (ht₁ : t₁ ≤ 20) (hb1 : z₁.Bounded w) (hm1 : z₁.mem = z.mem)
    (hbr1 : ESBaseRegs n mCap capD source base z₁) (hl1 : z₁.regs esLocked = 1)
    (ht01 : z₁.regs esT0 = x₀.val) (ht31 : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfib1 : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j))
    (hno : ∀ v : Fin n, v ≠ s.source → qS v = none → dist₀ v ≤ capD →
      ∀ arc, s.edges e = some arc → esInCurOf n base z v = e.val + 1 → False) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hp1 := esPot_of_mem_eq (n := n) (mCap := mCap) (capD := capD) (base := base)
    (hl1.trans hN.lock.symm) (fun j _ => hfib1 j) (fun a _ => congrFun hm1 a)
  refine ⟨qS, ⟨hb1, hbr1, hl1, ht01, fibInv_of_es_mem_regs (x := z) hb1
      (fun j _ => hfib1 j) (fun a _ => congrFun hm1 a) hN.fib,
    esGraph_of_fib (fun a _ => congrFun hm1 a) hN.graph,
    (funext fun v => congrFun hm1 _).trans hN.dist_eq,
    hN.dist_source, hN.dist_le, hN.tri, hN.out_strict, hN.q_valid, hN.x0_handled,
    by
      rw [esOutNextOf_eq_of_mem (fun a _ => congrFun hm1 a), ht31]
      exact hind_rest,
    fun e' he' => hN.rem_sub e' (List.mem_cons_of_mem e he'), fun v => ?_⟩,
    hm1 ▸ Modifies.refl _ _, by
      rw [hp1]
      wram_omega⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hN.cur_split v
  refine ⟨pre, suf, hsp, by
      rw [esInNextOf_eq_of_mem (fun a _ => congrFun hm1 a),
        esInCurOf_eq_of_mem (fun a _ => congrFun hm1 a)]
      exact hind,
    hpre, fun hvs hq hle => ?_⟩
  obtain ⟨e', rest', arc', hsuf, hopt', hdisj⟩ := hpar hvs hq hle
  refine ⟨e', rest', arc', hsuf, hopt', hdisj.imp id fun ⟨hm', hsrc', hpl⟩ => ?_⟩
  rcases List.mem_cons.mp hm' with rfl | hr'
  · rw [hsuf] at hind
    have hce : esInCurOf n base z v = e'.val + 1 := by
      generalize hcv : esInCurOf n base z v = cv at hind
      cases hind
      rfl
    exact absurd hce (hno v hvs hq hle arc' hopt')
  · exact ⟨hr', hsrc', hpl⟩

private theorem ESNotifyInv.advanceCur {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS qS₁ : IndexedMinPQ.State n} {z z₁ : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hb1 : z₁.Bounded w) (hbr1 : ESBaseRegs n mCap capD source base z₁)
    (hl1 : z₁.regs esLocked = 1) (ht01 : z₁.regs esT0 = x₀.val)
    (ht31 : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfib1 : FibonacciHeap.FibInv n capD w base qS₁ (z₁.comap fFib))
    (hm1 : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc.dst.val → z₁.mem a = z.mem a)
    (hc1 : esInCurOf n base z₁ arc.dst = esInNextOf n mCap base z e)
    (hq1 : ESQueueValid s.source capD dist₀ qS₁)
    (hmono : ∀ v, qS v ≠ none → qS₁ v ≠ none)
    (hyq : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS₁ arc.dst ≠ none) :
    ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      restOut qS₁ z₁ := by
  have hy_lt := arc.dst.isLt
  have hinn1 : esInNextOf n mCap base z₁ = esInNextOf n mCap base z :=
    memSlice_eq fun a h1 _ => hm1 a (by omega) (by omega)
  have houtn1 : esOutNextOf n mCap base z₁ = esOutNextOf n mCap base z :=
    memSlice_eq fun a h1 _ => hm1 a (by omega) (by omega)
  have hdist1 : esDistOf n base z₁ = dist₀ :=
    (memSlice_eq fun a h1 h2 => hm1 a h1 (by omega)).trans hN.dist_eq
  refine ⟨hb1, hbr1, hl1, ht01, hfib1, esGraph_of_non_dist_cur
      (fun a h1 h2 => hm1 a (by omega) (by rcases h2 with h2 | h2 <;> omega)) hN.graph,
    hdist1, hN.dist_source, hN.dist_le, hN.tri, hN.out_strict, hq1,
    hN.x0_handled.imp id (fun h => h.imp (hmono x₀) id),
    houtn1.symm ▸ ht31.symm ▸ hind_rest,
    fun e' he' => hN.rem_sub e' (List.mem_cons_of_mem e he'), fun v => ?_⟩
  by_cases hvy : v = arc.dst
  · subst hvy
    refine ⟨pre_y ++ [e], rest_y, by simp [hsp_y], hinn1.symm ▸ hc1.symm ▸ hind_rest_y,
      fun e' he' arc' hopt' => ?_, fun hvs hq hle => absurd hq (hyq hvs hle)⟩
    rcases List.mem_append.mp he' with h1 | h2
    · exact hpre_y e' h1 arc' hopt'
    · simp only [List.mem_singleton] at h2
      subst e'
      rw [hopt, Option.some.injEq] at hopt'
      subst hopt'
      have hsrc_x0 : arc.src = x₀ :=
        Fin.ext (hsrc_e.symm.trans ((hN.graph.out_mem x₀ e).mp he_out).right)
      rw [hsrc_x0]
      exact hN.out_strict e he_out arc hopt
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hN.cur_split v
    have hne_v : v.val ≠ arc.dst.val := fun h => hvy (Fin.ext h)
    have hcur_v : esInCurOf n base z₁ v = esInCurOf n base z v := hm1 _ (by omega) (by omega)
    refine ⟨pre, suf, hsp, by
        rw [hinn1, hcur_v]
        exact hind,
      hpre, fun hvs hq1v hle => ?_⟩
    have hq0 : qS v = none := by
      cases hqv : qS v with
      | none => rfl
      | some _ => exact absurd hq1v (hmono v (by simp [hqv]))
    obtain ⟨e', rest', arc', hsuf, hopt', hdisj⟩ := hpar hvs hq0 hle
    refine ⟨e', rest', arc', hsuf, hopt', hdisj.imp id fun ⟨hm', hsrc', hpl⟩ => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hr'
    · have he'_in : e' ∈ inLists v := by
        rw [hsp, hsuf]
        simp
      exact absurd (Fin.ext (((hN.graph.in_mem v e').mp he'_in).right.symm.trans hdst_e)) hvy
    · exact ⟨hr', hsrc', hpl⟩

private theorem esNotifyBody_finish {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS qS₁ : IndexedMinPQ.State n}
    {z z_m : Data rES} {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)} {t_m t_g : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hbm : z_m.Bounded w) (hbrm : ESBaseRegs n mCap capD source base z_m)
    (hlm : z_m.regs esLocked = 1)
    (hm_t0 : z_m.regs esT0 = x₀.val) (hm_t4 : z_m.regs esT4 = e.val)
    (hm_outn : z_m.mem (base + (13 * n + 1) + 5 * mCap + e.val) = esOutNextOf n mCap base z e)
    (hfibm : FibonacciHeap.FibInv n capD w base qS₁ (z_m.comap fFib))
    (hmm : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc.dst.val →
      z_m.mem a = z.mem a)
    (hmcur : esInCurOf n base z_m arc.dst = esInNextOf n mCap base z e)
    (hqs1 : ESQueueValid s.source capD dist₀ qS₁)
    (hmono : ∀ v, qS v ≠ none → qS₁ v ≠ none)
    (hne : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS₁ arc.dst ≠ none)
    (hmodm : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z_m.mem)
    (hpm : t_m + t_g + 28 + evenShiloachPotential n mCap capD base z_m ≤
      evenShiloachPotential n mCap capD base z + esOutCredit n) :
    ∃ z₁ t_f, ExecWithin w (ram_exact[ esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]) z_m z₁ t_f ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t_f + t_m + t_g + 26 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  refine WP.bounded hbm ?_
  wram_exec * [hm_outn]
  · intro hby
    have hpe := esPot_of_mem_eq (n := n) (mCap := mCap) (capD := capD) (base := base)
      (x := z_m) (y := ((z_m.set esT1 (base + (13 * n + 1) + 5 * mCap + e.val)).set
        esT3 (esOutNextOf n mCap base z e)))
      (by regs_frame) (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl)
    exact ⟨hN.advanceCur he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hby
        (esBaseRegs_of_eq hbrm (fun i _ _ => by wram_simp)) (by regs_frame)
        (by regs_frame) (by wram_simp)
        (fibInv_of_es_mem_regs (x := z_m) hby
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfibm)
        hmm hmcur hqs1 hmono hne,
      hmodm, by omega⟩

private theorem esNotifyBody_skipInsert {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x₀ : Fin n} {e : Fin mCap} {z_g : Data rES}
    (hbg : z_g.Bounded w) (hbrg : ESBaseRegs n mCap capD source base z_g)
    (hlg : z_g.regs esLocked = 1) (ht0 : z_g.regs esT0 = x₀.val) (ht4 : z_g.regs esT4 = e.val)
    (hfibg : FibonacciHeap.FibInv n capD w base qS (z_g.comap fFib))
    (hfne : z_g.regs fibOutFlag ≠ 0) :
    ∃ z_m t_m, ExecWithin w (ram_exact[ esT7 ← fibOutFlag;
      if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
      else [ esT1 ← esZeroP ] ]) z_g z_m t_m ∧ t_m ≤ 4 ∧ z_m.Bounded w ∧ z_m.mem = z_g.mem ∧
      ESBaseRegs n mCap capD source base z_m ∧ z_m.regs esLocked = 1 ∧
      z_m.regs esT0 = x₀.val ∧ z_m.regs esT4 = e.val ∧
      FibonacciHeap.FibInv n capD w base qS (z_m.comap fFib) ∧
      evenShiloachPotential n mCap capD base z_m = evenShiloachPotential n mCap capD base z_g := by
  refine WP.bounded hbg ?_
  wram_exec * [hfne]
  · intro hby
    exact ⟨by omega, hby, rfl, esBaseRegs_of_eq hbrg (fun i _ _ => by wram_simp),
      by regs_frame, by regs_frame, by regs_frame,
      fibInv_of_es_mem_regs (x := z_g) hby
        (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfibg,
      evenShiloachPotential_supported
        (fun i hi => by simp (disch := first | decide | exact hi) only [esSet_regs_of_gt])
        (fun _ _ => rfl)⟩

private theorem esNotifyBody_enqueue {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z_a : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hysrc : arc.dst ≠ s.source) (hdy_cap : dist₀ arc.dst < capD + 1)
    (hba : z_a.Bounded w) (hbr_a : ESBaseRegs n mCap capD source base z_a)
    (hl_a : z_a.regs esLocked = 1)
    (hfib_a : FibonacciHeap.FibInv n capD w base qS (z_a.comap fFib))
    (hdrop : evenShiloachPotential n mCap capD base z_a + esInCredit =
      evenShiloachPotential n mCap capD base z)
    (ha_t0 : z_a.regs esT0 = x₀.val) (ha_t4 : z_a.regs esT4 = e.val)
    (ha_t5 : z_a.regs esT5 = arc.dst.val) (ha_t6 : z_a.regs esT6 = dist₀ arc.dst)
    (ha_cur : esInCurOf n base z_a arc.dst = esInNextOf n mCap base z e)
    (ha_mem : ∀ a, a ≠ base + (11 * n + 1) + arc.dst.val → z_a.mem a = z.mem a) :
    ∃ z_g t_g z_m t_m z₁ t_f qS₁,
      ExecWithin w (FibonacciHeap.code.callGetKey fFib esZeroP esOneP esT5) z_a z_g t_g ∧
      ExecWithin w (ram_exact[
        esT7 ← fibOutFlag;
        if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
        else [ esT1 ← esZeroP ] ]) z_g z_m t_m ∧
      ExecWithin w (ram_exact[ esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]) z_m z₁ t_f ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t_f + t_m + t_g + 26 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  have he_lt := e.isLt
  have hy_lt := arc.dst.isLt
  -- Check whether `arc.dst` is already present in the priority queue via `callGetKey`.
  obtain ⟨z_g, t_g, hg_ex, hbg, hbrg, hrg, hfibg, hflag_iff, hmg, hmodg, hpotg⟩ :=
    esCallGetKey_step hSpace hKfib esT5 (by decide) arc.dst hba hbr_a ha_t5 hfib_a
  have hlg : z_g.regs esLocked = 1 := (hrg esLocked (by decide)).trans hl_a
  have hpg_d := esPot_fib_delta (mCap := mCap) hl_a hlg hfib_a hfibg hmg
  have hg_outn : z_g.mem (base + (13 * n + 1) + 5 * mCap + e.val) = esOutNextOf n mCap base z e :=
    (hmg _ (by omega)).trans (ha_mem _ (by omega))
  have hmod_za : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z_a.mem :=
    fun a ha => ha_mem a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega)
  cases hqy : qS arc.dst with
  -- Case 1: `arc.dst` not yet queued; insert `(arc.dst, dist₀ arc.dst)` and advance `esT3`.
  | none =>
    have hf0 : z_g.regs fibOutFlag = 0 := hflag_iff.mpr hqy
    have hbg2 : (z_g.set esT7 0).Bounded w := by
      wram_bounded
      exact hVal.of_le (by omega)
    have hbrg2 : ESBaseRegs n mCap capD source base (z_g.set esT7 0) :=
      esBaseRegs_of_eq hbrg (fun i _ _ => by wram_simp)
    have hfibg2 : FibonacciHeap.FibInv n capD w base qS ((z_g.set esT7 0).comap fFib) :=
      fibInv_of_es_mem_regs (x := z_g) hbg2 (fun j _ => set_regs_fFib (by decide) j)
        (fun _ _ => rfl) hfibg
    obtain ⟨z_i, t_i, hi_ex, hbi, hbri, hri, hfibi, hdomi, hmi, hmodi, hpoti⟩ :=
      esCallInsert_step hSpace hKfib esT5 esT6 (by decide) (by decide) arc.dst (dist₀ arc.dst)
        hbg2 hbrg2 (by wram_simp [(hrg esT5 (by decide)).trans ha_t5])
        (by wram_simp [(hrg esT6 (by decide)).trans ha_t6]) hfibg2 hqy (by omega)
    have hli : z_i.regs esLocked = 1 := (hri esLocked (by decide)).trans (by wram_simp [hlg])
    have hpi_d := esPot_fib_delta (mCap := mCap) hlg hli hfibg hfibi hmi
    have hpf2 : FibonacciHeap.potential ((z_g.set esT7 0).comap fFib) =
        FibonacciHeap.potential (z_g.comap fFib) :=
      FibonacciHeap.potential_supported fun j _ => set_regs_fFib (by decide) j
    have hm_ex : ExecWithin w (ram_exact[ esT7 ← fibOutFlag;
        if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
        else [ esT1 ← esZeroP ] ]) z_g z_i (t_i + 2) := by
      have hcopy : ExecWithin w (Code.op (B := .exact) (Op.copy esT7 fibOutFlag)) z_g
          (z_g.set esT7 0) 1 := ⟨1, le_rfl, hf0 ▸ Exec.op (B := .exact) (by simp [Op.eval_copy])⟩
      exact (hcopy.seq (ExecWithin.branch_pos
        (by simp [Cond.holds_eq, hbrg2.regs_zeroP]) hi_ex)).mono (by omega)
    obtain ⟨z₁, t_f, hf_ex, hN₁, hmod₁, hp₁⟩ := esNotifyBody_finish (t_m := t_i + 2) (t_g := t_g)
      hSpace hN he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hbi hbri hli
      ((hri esT0 (by decide)).trans (by wram_simp [(hrg esT0 (by decide)).trans ha_t0]))
      ((hri esT4 (by decide)).trans (by wram_simp [(hrg esT4 (by decide)).trans ha_t4]))
      ((hmi _ (by omega)).trans hg_outn) hfibi
      (fun a h1 h2 => (hmi a h1).trans ((hmg a h1).trans (ha_mem a h2)))
      ((hmi _ (by omega)).trans ((hmg _ (by omega)).trans ha_cur))
      (by
        have hq := hN.q_valid
        have hle : dist₀ arc.dst ≤ capD := by omega
        have hall : ∀ v k, Function.update qS arc.dst (some (dist₀ arc.dst)) v = some k →
            v ≠ s.source ∧ k = dist₀ v ∧ k ≤ capD := fun v k hqv => by
          by_cases hv : v = arc.dst
          · subst hv
            simp only [Function.update_self, Option.some.injEq] at hqv
            exact ⟨hysrc, hqv.symm, hqv ▸ hle⟩
          · simp only [Function.update_of_ne hv] at hqv
            exact ⟨hq.ne_source v k hqv, hq.key_eq v k hqv, hq.key_le v k hqv⟩
        exact ⟨fun v k h => (hall v k h).1, fun v k h => (hall v k h).2.1,
          fun v k h => (hall v k h).2.2⟩)
      (fun v hv => by
        by_cases hv' : v = arc.dst
        · subst hv'
          simp [Function.update_self]
        · simpa [Function.update_of_ne hv'] using hv)
      (fun _ _ => by simp [Function.update_self])
      (esModifies_trans hmod_za (esModifies_trans hmodg hmodi))
      (by
        rw [hdomi, Nat.mul_add, Nat.mul_one] at hpi_d
        unfold esOutCredit
        omega)
    exact ⟨z_g, t_g, z_i, t_i + 2, z₁, t_f, _, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩
  -- Case 2: `arc.dst` already queued; skip insertion and advance `esT3`.
  | some ky =>
    have hfne : z_g.regs fibOutFlag ≠ 0 := fun h0 => by
      rw [hflag_iff.mp h0] at hqy
      cases hqy
    obtain ⟨z_m, t_m, hm_ex, htm, hbm, hmm, hbrm, hlm, hm_t0, hm_t4, hfibm, hpm⟩ :=
      esNotifyBody_skipInsert hbg hbrg hlg ((hrg esT0 (by decide)).trans ha_t0)
        ((hrg esT4 (by decide)).trans ha_t4) hfibg hfne
    obtain ⟨z₁, t_f, hf_ex, hN₁, hmod₁, hp₁⟩ := esNotifyBody_finish (t_m := t_m) (t_g := t_g)
      hSpace hN he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hbm hbrm hlm hm_t0
      hm_t4 (hmm.symm ▸ hg_outn) hfibm
      (fun a h1 h2 => (congrFun hmm a).trans ((hmg a h1).trans (ha_mem a h2)))
      ((congrFun hmm _).trans ((hmg _ (by omega)).trans ha_cur))
      hN.q_valid (fun _ h => h) (fun _ _ => by simp [hqy])
      (hmm.symm ▸ esModifies_trans hmod_za hmodg)
      (by
        rw [hpm]
        unfold esOutCredit esQueueCredit
        omega)
    exact ⟨z_g, t_g, z_m, t_m, z₁, t_f, qS, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩

private theorem esNotifyBody_advNoQ {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)} {t₁ : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y' : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_y : IndList (esInNextOf n mCap base z) (esInCurOf n base z arc.dst) (e :: rest_y))
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (ht₁ : t₁ ≤ 30) (hby : z₁.Bounded w)
    (hbr_e : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = z.regs i)
    (hl_e : z₁.regs esLocked = z.regs esLocked) (ht0_e : z₁.regs esT0 = x₀.val)
    (ht3_e : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j))
    (hm_e : ∀ a, a ≠ base + (11 * n + 1) + arc.dst.val → z₁.mem a = z.mem a)
    (hc_e : esInCurOf n base z₁ arc.dst = esInNextOf n mCap base z e)
    (hnoq : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS arc.dst ≠ none) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀
        dist₀ restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hy_lt := arc.dst.isLt
  obtain ⟨hbr1, hl1, hfib1⟩ := esState_of_step hby hN.br hN.lock hN.fib hbr_e hl_e
    hfr (fun a ha => hm_e a (by omega))
  have hdrop := esPot_adv_inCur (capD := capD) hby arc.dst hN.lock hl1 hfr hm_e hind_y
    hind_rest_y hc_e
  exact ⟨qS, hN.advanceCur he_out hind_rest hopt hsrc_e hdst_e hsp_y' hind_rest_y hpre_y
    hby hbr1 hl1 ht0_e ht3_e hfib1 (fun a _ ha => hm_e a ha) hc_e hN.q_valid
    (fun _ h => h) hnoq,
    fun a ha => hm_e a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega),
    by
      unfold esOutCredit esQueueCredit
      omega⟩

private theorem esNotifyBody_advance_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z : Data rES}
    {arc : WeightedArc n}
    (hsrc_s : s.source = source)
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (ht3v : z.regs esT3 = e.val + 1) (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hact1 : esActOf n mCap base z e = 1) (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hyx0 : arc.dst ≠ x₀) (hcur_eq : esInCurOf n base z arc.dst = e.val + 1) :
    WP w esNotifyBody z fun z₁ T₁ =>
      ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
          restOut qS₁ z₁ ∧
        Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
        T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
          evenShiloachPotential n mCap capD base z + esOutCredit n := by
  let yv := arc.dst
  have he_lt := e.isLt
  have hy_lt := yv.isLt
  have hyx0_v : yv.val ≠ x₀.val := Fin.val_ne_of_ne hyx0
  have hact1' : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := hact1
  have hdst_e' : z.mem (base + (13 * n + 1) + mCap + e.val) = yv.val := hdst_e
  obtain ⟨pre_y, suf_y, hsp_y, hind_y, hpre_y, _⟩ := hN.cur_split yv
  obtain ⟨rest_y, hsuf_y_eq, hind_rest_y⟩ := hind_y.cons_of_head_eq_succ hcur_eq
  have hsp_y' : inLists yv = pre_y ++ e :: rest_y := hsuf_y_eq ▸ hsp_y
  have hcur_mem : z.mem (base + (11 * n + 1) + yv.val) = e.val + 1 := hcur_eq
  have hdy_eq : z.mem (base + (9 * n + 1) + yv.val) = dist₀ yv := congrFun hN.dist_eq yv
  have hsrc_v : source.val = s.source.val := by rw [hsrc_s]
  refine WP.bounded hN.bnd ?_
  by_cases hysrc : yv = s.source
  -- Branch 1: `arc.dst = s.source`; advance cursor without enqueuing.
  · have hysrc_v : yv.val = source.val := by rw [hysrc, hsrc_s]
    have hcur_src : z.mem (base + (11 * n + 1) + source.val) = e.val + 1 := hysrc_v ▸ hcur_mem
    wram_exec * [esNotifyBody, ht3v, hact1', hdst_e', hyx0_v, hcur_mem, hcur_src, hysrc_v]
    · intro hby
      exact esNotifyBody_advNoQ hN he_out hind_rest hopt hsrc_e hdst_e hsp_y' (hsuf_y_eq ▸ hind_y)
        hind_rest_y hpre_y (by omega) hby (fun i _ _ => by wram_simp) (by regs_frame)
        (by regs_frame) (by wram_simp [esOutNextOf])
        (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
        (fun a ha => by wram_simp [hysrc_v]) (by wram_simp [esInCurOf, esInNextOf])
        (fun h _ => absurd hysrc h)
  · have hysrc_v : yv.val ≠ source.val := fun h => hysrc (Fin.ext (h.trans hsrc_v))
    by_cases hdy_cap : dist₀ yv < capD + 1
    -- Branch 2: `arc.dst` is non-source with `dist ≤ capD`; advance cursor and enqueue if absent.
    · wram_exec * [esNotifyBody, ht3v, hact1', hdst_e', hyx0_v, hcur_mem, hysrc_v, hdy_eq, hdy_cap]
      · refine WP.name fun z_a hz_a => ?_
        have hba : z_a.Bounded w := by
          subst hz_a
          have := hN.bnd
          wram_bounded <;> wram_omega
        subst hz_a
        obtain ⟨hbr_a, hl_a, hfib_a, hdrop⟩ := esAdvInCur_step yv hba hN.br hN.lock hN.fib
          (fun i _ _ => by wram_simp) (by regs_frame)
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp) (hsuf_y_eq ▸ hind_y) hind_rest_y
          (by wram_simp [esInCurOf, esInNextOf])
        obtain ⟨z_g, t_g, z_m, t_m, z₁, t_f, qS₁, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩ :=
          esNotifyBody_enqueue hSpace hVal hN he_out hind_rest hopt hsrc_e hdst_e
            hsp_y' hind_rest_y hpre_y hysrc hdy_cap hba hbr_a hl_a hfib_a hdrop
            (by regs_frame) (by regs_frame) (by wram_simp [yv]) (by wram_simp [yv, hdy_eq])
            (by wram_simp [esInCurOf, esInNextOf]) (fun a ha => by wram_simp)
        exact WP.of_execWithin hg_ex (WP.of_execWithin hm_ex (WP.of_execWithin hf_ex fun _ =>
          ⟨qS₁, hN₁, hmod₁, by omega⟩))
    -- Branch 3: `dist[arc.dst] = capD + 1`; advance cursor without enqueuing.
    · wram_exec * [esNotifyBody, ht3v, hact1', hdst_e', hyx0_v, hcur_mem, hysrc_v, hdy_eq, hdy_cap]
      · intro hby
        exact esNotifyBody_advNoQ hN he_out hind_rest hopt hsrc_e hdst_e hsp_y' (hsuf_y_eq ▸ hind_y)
          hind_rest_y hpre_y (by omega) hby (fun i _ _ => by wram_simp) (by regs_frame)
          (by regs_frame) (by wram_simp [esOutNextOf])
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp) (by wram_simp [esInCurOf, esInNextOf])
          (fun _ hle => absurd (Nat.lt_succ_of_le hle) hdy_cap)

private theorem esNotifyBody_skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {t : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hby : z₁.Bounded w)
    (hno : ∀ v, v ≠ s.source → qS v = none → dist₀ v ≤ capD →
      ∀ arc, s.edges e = some arc → esInCurOf n base z v = e.val + 1 → False)
    (ht : t ≤ 20 := by omega) (hm : z₁.mem = z.mem := by rfl)
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = z.regs i := by
      exact fun i _ _ => by wram_simp)
    (hl_eq : z₁.regs esLocked = 1 := by wram_simp [hN.lock])
    (ht0_eq : z₁.regs esT0 = x₀.val := by wram_simp [hN.t0])
    (ht3_eq : z₁.regs esT3 = esOutNextOf n mCap base z e := by wram_simp [esOutNextOf])
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j) := by
      exact fun j => by simp (disch := decide) only [set_regs_fFib]) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n :=
  hN.skip hind_rest ht hby hm (esBaseRegs_of_eq hN.br hbr_eq) hl_eq ht0_eq ht3_eq hfib_r hno

private theorem esNotifyBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z : Data rES}
    (hsrc_s : s.source = source)
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z) :
    ∃ z₁ qS₁ T₁, ExecWithin w esNotifyBody z z₁ T₁ ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hri := hN.rem_ind
  generalize ht3v : z.regs esT3 = t3v at hri
  cases hri with
  | cons _ hind_rest =>
    have he_out : e ∈ outLists x₀ := hN.rem_sub e (List.mem_cons_self ..)
    have he_lt := e.isLt
    have hx₀_lt := x₀.isLt
    have hm_e := hN.graph.edges_match e
    suffices hwp : WP w esNotifyBody z fun z₁ T₁ =>
        ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
            restOut qS₁ z₁ ∧
          Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
          T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
            evenShiloachPotential n mCap capD base z + esOutCredit n by
      obtain ⟨z₁, T₁, he₁, qS₁, hN₁, hm₁, hp₁⟩ := hwp
      exact ⟨z₁, qS₁, T₁, he₁, hN₁, hm₁, hp₁⟩
    cases hopt : s.edges e with
    | none =>
      rw [hopt] at hm_e
      refine WP.bounded hN.bnd ?_
      wram_exec * [esNotifyBody, ht3v,
        show z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 0 from hm_e]
      · exact fun hby => esNotifyBody_skip hN hind_rest hby (fun _ _ _ _ _ h' _ => by
          rw [hopt] at h'
          cases h')
    | some arc =>
      rw [hopt] at hm_e
      obtain ⟨_, hact1, hsrc_e, hdst_e, _⟩ := hm_e
      let yv := arc.dst
      have hy_lt := yv.isLt
      have hact1' : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := hact1
      have hdst_e' : z.mem (base + (13 * n + 1) + mCap + e.val) = yv.val := hdst_e
      have hcur_is_yv : ∀ v, esInCurOf n base z v = e.val + 1 → v = yv := fun v hcur => by
        obtain ⟨pre, suf, hsp, hind, _, _⟩ := hN.cur_split v
        obtain ⟨_, hsuf, _⟩ := hind.cons_of_head_eq_succ hcur
        have hmem_v : e ∈ inLists v := by
          rw [hsp, hsuf]
          simp
        exact Fin.ext (((hN.graph.in_mem v e).mp hmem_v).right.symm.trans hdst_e)
      by_cases hyx0 : yv = x₀
      · refine WP.bounded hN.bnd ?_
        wram_exec * [esNotifyBody, ht3v, hact1', hdst_e', hyx0]
        · exact fun hby => esNotifyBody_skip hN hind_rest hby (fun v hvs hq hle _ _ hcur => by
            have hv_eq : v = x₀ := (hcur_is_yv v hcur).trans hyx0
            subst hv_eq
            rcases hN.x0_handled with h1 | h2 | h3
            · exact hvs h1
            · exact h2 hq
            · omega)
      · by_cases hcur_eq : esInCurOf n base z yv = e.val + 1
        · exact esNotifyBody_advance_step hSpace hVal hsrc_s hN ht3v he_out hind_rest hopt
            hact1 hsrc_e hdst_e hyx0 hcur_eq
        · have hyx0_v : yv.val ≠ x₀.val := Fin.val_ne_of_ne hyx0
          refine WP.bounded hN.bnd ?_
          wram_exec * [esNotifyBody, ht3v, hact1', hdst_e', hyx0_v,
            show z.mem (base + (11 * n + 1) + yv.val) ≠ e.val + 1 from hcur_eq]
          · exact fun hby => esNotifyBody_skip hN hind_rest hby
              (fun v _ _ _ _ _ hcur => hcur_eq (hcur_is_yv v hcur ▸ hcur))

/-- `esNotifyOutCode` scans all outgoing edges of `x₀` after a unit distance increase, advancing
invalidated neighbor cursors and enqueuing newly orphaned destinations in amortized time
`esOutCredit n * (outLists x₀).length + 6`. -/
theorem esNotifyOutCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {qState : IndexedMinPQ.State n} {x : Data rES}
    (hsrc_s : s.source = source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (ht0 : x.regs esT0 = x₀.val)
    (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_eq : esDistOf n base x = dist₀) (hdist_src : dist₀ s.source = 0)
    (hdist_le : ∀ v : Fin n, dist₀ v ≤ capD + 1)
    (htri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
      dist₀ arc.dst ≤ dist₀ arc.src + arc.weight)
    (hout_strict : ∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      dist₀ arc.dst < dist₀ x₀ + arc.weight)
    (hq_valid : ESQueueValid s.source capD dist₀ qState)
    (hx0_h : x₀ = s.source ∨ qState x₀ ≠ none ∨ dist₀ x₀ = capD + 1)
    (hcur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
      inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base x) (esInCurOf n base x v) suf ∧
      (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
        dist₀ v < dist₀ arc.src + arc.weight) ∧ (v ≠ s.source → qState v = none → dist₀ v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧ (dist₀ arc.src + arc.weight = dist₀ v ∨
      (e ∈ outLists x₀ ∧ arc.src = x₀ ∧ dist₀ arc.src + arc.weight = dist₀ v + 1)))) :
    ∃ y qState' t, ExecWithin w esNotifyOutCode x y t ∧
      ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists x
        (esOutCredit n * (outLists x₀).length + 6) y qState' t := by
  have hx₀_lt := x₀.isLt
  -- Induct over the remaining outgoing edge list `remOut`.
  have hloop_aux : ∀ (remOut : List (Fin mCap)) (qS : IndexedMinPQ.State n) (z : Data rES),
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ remOut qS z →
      ∃ z' qS' T', ExecWithin w (.loop (.lt esZeroP esT3) esNotifyBody) z z' T' ∧
        ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ [] qS' z' ∧
        Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z'.mem ∧
        T' + evenShiloachPotential n mCap capD base z' ≤
          evenShiloachPotential n mCap capD base z + esOutCredit n * remOut.length + 2 := by
    intro remOut
    induction remOut with
    | nil =>
      intro qS z hN
      have hri := hN.rem_ind
      generalize ht3v : z.regs esT3 = t3v at hri
      have h0 : t3v = 0 := by
        cases hri
        rfl
      exact ⟨z, qS, 2, .loop_exit (by simp [Cond.holds_lt, hN.br.regs_zeroP, ht3v, h0]),
        hN, Modifies.refl _ _, by omega⟩
    | cons e restOut ih =>
      intro qS z hN
      have hri := hN.rem_ind
      generalize ht3v : z.regs esT3 = t3v at hri
      have hc : (Cond.lt esZeroP esT3).Holds z := by
        cases hri
        simp only [Cond.holds_lt, hN.br.regs_zeroP, ht3v]
        omega
      obtain ⟨z₁, qS₁, T₁, hb_ex, hN₁, hm₁, hp₁⟩ := esNotifyBody_step hSpace hVal hsrc_s hN
      obtain ⟨z', qS', T₂, hr_ex, hN', hm₂, hp₂⟩ := ih qS₁ z₁ hN₁
      refine ⟨z', qS', T₁ + T₂ + 2, .loop_iter hc hb_ex hr_ex, hN', esModifies_trans hm₁ hm₂, ?_⟩
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at *
      omega
  -- Load `outHead[x₀]` into `esT3` and execute the notification loop.
  suffices hwp_init : WP w esNotifyOutCode x fun y t =>
      ∃ qState', ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists x
        (esOutCredit n * (outLists x₀).length + 6) y qState' t by
    obtain ⟨y, t, he, qS', hy⟩ := hwp_init
    exact ⟨y, qS', t, he, hy⟩
  refine WP.bounded hb ?_
  wram_exec * [esNotifyOutCode]
  · refine WP.name fun x₁ hx₁ => ?_
    have hbx₁ : x₁.Bounded w := by
      subst hx₁
      wram_bounded
      wram_omega
    subst hx₁
    have hx₁_N : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        (outLists x₀) qState _ :=
      ⟨hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp), by regs_frame, by regs_frame,
        fibInv_of_es_mem_regs (x := x) hbx₁
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfib,
        esGraph_of_fib (x := x) (fun _ _ => rfl) hG, hdist_eq, hdist_src, hdist_le, htri,
        hout_strict, hq_valid, hx0_h, by
          wram_simp [esOutHeadOf]
          exact hG.out_ind x₀,
        fun _ h => h, hcur_split⟩
    obtain ⟨y, qS', T_l, hl_ex, hNy, hmod, hpot_l⟩ := hloop_aux (outLists x₀) qState _ hx₁_N
    have hpx₁ := esPot_of_mem_eq (n := n) (mCap := mCap) (capD := capD) (base := base) (x := x)
      (y := (x.set esT1 (base + (12 * n + 1) + x₀.val)).set esT3
        (x.mem (base + (12 * n + 1) + x₀.val)))
      (by regs_frame) (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl)
    exact WP.of_execWithin hl_ex fun _ =>
      ⟨qS', ⟨hNy.bnd, hNy.br, hNy.lock, hNy.fib, hNy.graph, esNotifyInv_to_repairInv hNy,
        hmod, by omega⟩⟩

/-! ### Distance-Increment Potential Accounting and Triangle Maintenance -/

theorem esPot_incDist {n mCap capD WMax w base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)}
    {qS₁ : IndexedMinPQ.State n} {z₃ z₄ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_le : d₀ ≤ capD)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₄_l : z₄.regs esLocked = 1)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base qS₁ (z₃.comap fFib))
    (hz₄_fib : FibonacciHeap.FibInv n capD w base qS₁ (z₄.comap fFib))
    (hz₄_fib_r : ∀ j : Fin FibonacciHeap.rFib, z₄.regs (fFib j) = z₃.regs (fFib j))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₄_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₄)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hdx3 : esDistOf n base z₃ x₀ = d₀) (hdx4 : esDistOf n base z₄ x₀ = d₀ + 1)
    (hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z₃) x₀ (d₀ + 1))
    (hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) []) :
    evenShiloachPotential n mCap capD base z₄ + esVertCredit n +
      esOutCredit n * (outLists x₀).length ≤ evenShiloachPotential n mCap capD base z₃ := by
  have hx₀_lt := x₀.isLt
  have h1 := esPotential_eq_locked hz₄_l hz₄_fib hz₄_G.in_ind hz₄_G.out_ind
  have h2 := esPotential_eq_locked hz₃_l1 hz₃_fib hz₃_G.in_ind hz₃_G.out_ind
  have hpf : FibonacciHeap.potential (z₄.comap fFib) = FibonacciHeap.potential (z₃.comap fFib) :=
    FibonacciHeap.potential_supported fun j _ => hz₄_fib_r j
  have hn43 : esInNextOf n mCap base z₄ = esInNextOf n mCap base z₃ :=
    memSlice_eq fun a h1 _ => hz₄_mem a (by omega) (by omega)
  have hvert := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => capD + 1 - esDistOf n base z₃ v) (fun v => capD + 1 - esDistOf n base z₄ v)
    (Finset.mem_univ x₀) (fun v _ hv => by
      rw [hz₄_dist]
      simp [hv])
  have hout := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => (outLists v).length * (capD + 1 - esDistOf n base z₃ v))
    (fun v => (outLists v).length * (capD + 1 - esDistOf n base z₄ v))
    (Finset.mem_univ x₀) (fun v _ hv => by
      rw [hz₄_dist]
      simp [hv])
  have hin := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => 2 * (inLists v).length * (capD + 1 - esDistOf n base z₃ v) +
      (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ v)).length)
    (fun v => 2 * (inLists v).length * (capD + 1 - esDistOf n base z₄ v) +
      (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ v)).length)
    (Finset.mem_univ x₀) (fun v _ hv => by
      rw [hz₄_dist, hz₄_cur]
      simp [hv])
  have hw0 : (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ x₀)).length = 0 := by
    rw [hind_nil.walkList_mCap]
    rfl
  have hwn : (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ x₀)).length =
      (inLists x₀).length := by
    rw [hz₄_cur, Function.update_self, (hz₃_G.in_ind x₀).walkList_mCap]
  rw [hdx3, hdx4] at hvert hout hin
  rw [hw0, hwn] at hin
  have hsub : capD + 1 - d₀ = (capD + 1 - (d₀ + 1)) + 1 := by omega
  have hvo : (∑ v : Fin n, (capD + 1 - esDistOf n base z₄ v)) + 1 =
      ∑ v : Fin n, (capD + 1 - esDistOf n base z₃ v) := by omega
  have hoo : (∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base z₄ v)) +
      (outLists x₀).length =
      ∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base z₃ v) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hout
    omega
  have hio : ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base z₄ v) +
        (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ v)).length) ≤
      ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base z₃ v) +
        (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ v)).length) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hin
    omega
  rw [h1, h2, hpf, hn43, ← hvo, ← hoo, Nat.mul_add, Nat.mul_one, Nat.mul_add]
  stride_omega

theorem esRepairInc_tri_out {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) :
    (∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
      Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.dst ≤
        Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.src + arc.weight) ∧
    (∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      Function.update (esDistOf n base z) x₀ (d₀ + 1) arc.dst <
        Function.update (esDistOf n base z) x₀ (d₀ + 1) x₀ + arc.weight) := by
  refine ⟨fun e arc hopt => ?_, fun e he arc hopt => ?_⟩
  · have hto := hzR.tri e arc hopt
    by_cases hd : arc.dst = x₀
    · have hm := hzG.edges_match e
      rw [hopt] at hm
      have hs := hpre_all e ((hzG.in_mem x₀ e).mpr ⟨hm.left, by rw [hm.right.right.right.left, hd]⟩)
        arc hopt
      by_cases hsr : arc.src = x₀ <;> simp [hd, hsr]
      omega
    · by_cases hsr : arc.src = x₀ <;> simp [hd, hsr] at hto ⊢ <;> omega
  · have hm := hzG.edges_match e
    rw [hopt] at hm
    have hsx : arc.src = x₀ :=
      Fin.ext (hm.right.right.left.symm.trans ((hzG.out_mem x₀ e).mp he).right)
    have hwp : 0 < arc.weight := by
      have := (hzG.loaded_bounds e hm.left).right.right.left
      omega
    have hto := hzR.tri e arc hopt
    rw [hsx] at hto
    by_cases hd : arc.dst = x₀
    · simp only [hd, Function.update_self]
      omega
    · simp only [Function.update_of_ne hd, Function.update_self]
      omega

end Cslib.DataStructure.DynamicGraph
