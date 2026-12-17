/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Program
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FinCases

/-!
# Even–Shiloach Decremental SSSP: Framing, Initialization, Loading, and Cursor Scan

This module verifies the framing invariants, calling-convention helpers, fresh initialization,
`O(1)` `loadEdge`, and the incoming-cursor scan loop `esScanInCurCode` for the Even–Shiloach
Word-RAM implementation [EvenShiloach1981].

## Main results

* `Cslib.DataStructure.DynamicGraph.esInv_supported`, `evenShiloachPotential_supported`:
  register and memory framing for `StateTransitionImpl`.
* `Cslib.DataStructure.DynamicGraph.esAllocSpan_exec`, `esInitSetup_exec`: arena allocation and
  zeroed-memory initialization.
* `Cslib.DataStructure.DynamicGraph.esLoadEdgeCode_exec`: `19`-step edge loading.
* `Cslib.DataStructure.DynamicGraph.esScanInCurCode_exec`: incoming-cursor scan advancing past
  tombstoned and strictly non-tight edges in amortized `O(1)` time per cursor advance.

## Implementation notes

* `esScanInCurCode` scans monotonically from `inCur[x₀]` using the potential
  `esInCredit * suffix.length` so every discarded incoming edge pays for its own scan iteration
  without revisiting the prefix.
* All pure framing lemmas (`esGraph_of_mem_eq`, `esRepairInv_of_mem_eq`, `esPot_of_mem_eq`,
  `esBaseRegs_of_eq`, `fibInv_of_es_mem_regs`) are reused across the notification, repair, and
  finalization modules.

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

/-! ### Framing and Memory-Preservation Lemmas -/

private theorem esOwns_fib {n mCap base a : ℕ}
    (ha : a ∈ (Block.mk base (FibonacciHeap.space n)).footprint) :
    a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint := by
  simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space, evenShiloachSpace] at ha ⊢
  omega

theorem esModifies_fib {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk base (FibonacciHeap.space n)).footprint m₁ m₂) :
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint m₁ m₂ :=
  fun a ha => h a (fun hf => ha (esOwns_fib hf))

theorem esMem_eq_of_fib {n base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk base (FibonacciHeap.space n)).footprint m₁ m₂)
    {a : ℕ} (ha : base + (9 * n + 1) ≤ a) : m₂ a = m₁ a :=
  h a (by
    simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space]
    omega)

theorem esGraph_of_views {n mCap WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (h1 : esInHeadOf n base y = esInHeadOf n base x)
    (h2 : esOutHeadOf n base y = esOutHeadOf n base x)
    (h3 : esSrcOf n mCap base y = esSrcOf n mCap base x)
    (h4 : esDstOf n mCap base y = esDstOf n mCap base x)
    (h7 : esInNextOf n mCap base y = esInNextOf n mCap base x)
    (h8 : esOutNextOf n mCap base y = esOutNextOf n mCap base x)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hB : ∀ e ∈ loaded, esSrcOf n mCap base y e < n ∧ esDstOf n mCap base y e < n ∧
      0 < esWtOf n mCap base y e ∧ esWtOf n mCap base y e ≤ WMax)
    (hE : ∀ e : Fin mCap, match s'.edges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base y e = 1 ∧
        esSrcOf n mCap base y e = arc.src.val ∧ esDstOf n mCap base y e = arc.dst.val ∧
        esWtOf n mCap base y e = arc.weight
      | none => esActOf n mCap base y e = 0) :
    ESGraphInv n mCap WMax base s' loaded inLists outLists y :=
  ⟨fun v => h7 ▸ h1 ▸ hG.in_ind v, fun v => h8 ▸ h2 ▸ hG.out_ind v,
   fun v e => h4 ▸ hG.in_mem v e, fun v e => h3 ▸ hG.out_mem v e, hB, hE⟩

theorem esGraph_of_mem_eq {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (10 * n + 1) ≤ a →
      (a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a) →
      a < base + evenShiloachSpace n mCap → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y := by
  have hm (a : ℕ) (h1 : base + (10 * n + 1) ≤ a)
      (h2 : a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a)
      (h3 : a < base + (13 * n + 1) + 6 * mCap) : y.mem a = x.mem a :=
    hmem a h1 h2 (by wram_omega)
  have h1 : esInHeadOf n base y = esInHeadOf n base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inl (by omega)) (by omega)
  have h2 : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h3 : esSrcOf n mCap base y = esSrcOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h4 : esDstOf n mCap base y = esDstOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h5 : esWtOf n mCap base y = esWtOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h6 : esActOf n mCap base y = esActOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h7 : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h8 : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  exact esGraph_of_views h1 h2 h3 h4 h7 h8 hG
    (fun e he => by
      rw [h3, h4, h5]
      exact hG.loaded_bounds e he)
    (fun e => by
      rw [h6, h3, h4, h5]
      exact hG.edges_match e)

theorem esGraph_of_fib {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y :=
  esGraph_of_mem_eq (fun a h1 _ _ => hmem a (by omega)) hG

theorem esRepairInv_of_mem_eq {n mCap capD base : ℕ} {s : DecrementalSSSPState n mCap}
    {inLists : Fin n → List (Fin mCap)} {qS : IndexedMinPQ.State n} {x y : Data rES}
    (hmem : ∀ a, ((base + (9 * n + 1) ≤ a ∧ a < base + (10 * n + 1)) ∨
      (base + (11 * n + 1) ≤ a ∧ a < base + (12 * n + 1)) ∨
      (base + (13 * n + 1) + 4 * mCap ≤ a ∧ a < base + (13 * n + 1) + 5 * mCap)) →
      y.mem a = x.mem a)
    (hR : ESRepairInv n mCap capD base s inLists qS x) :
    ESRepairInv n mCap capD base s inLists qS y := by
  have hd : esDistOf n base y = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨h1, by omega⟩)
  have hc : esInCurOf n base y = esInCurOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr (Or.inl ⟨h1, by omega⟩))
  have hn : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr (Or.inr ⟨h1, by omega⟩))
  refine ⟨hd ▸ hR.dist_source, fun v => hd ▸ hR.dist_le v, fun e arc h => hd ▸ hR.tri e arc h,
    fun v k h => hd ▸ hR.q_spec v k h, fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR.cur_split v
  refine ⟨pre, suf, hsp, hn ▸ hc ▸ hind, fun e he arc h => hd ▸ hpre e he arc h, fun h1 h2 h3 => ?_⟩
  rw [hd] at h3 ⊢
  exact hpar h1 h2 h3

theorem esPot_of_mem_eq {n mCap capD base : ℕ} {x y : Data rES}
    (hl : y.regs esLocked = x.regs esLocked)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
      y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, ((base + (9 * n + 1) ≤ a ∧ a < base + (13 * n + 1)) ∨
      (base + (13 * n + 1) + 4 * mCap ≤ a ∧ a < base + (13 * n + 1) + 6 * mCap)) →
      y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y = evenShiloachPotential n mCap capD base x := by
  have h1 : esDistOf n base y = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h2 : esInHeadOf n base y = esInHeadOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h3 : esInCurOf n base y = esInCurOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h4 : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h5 : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr ⟨by omega, by omega⟩)
  have h6 : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr ⟨by omega, by omega⟩)
  have hsz : (y.comap fFib).regs FibonacciHeap.szReg = (x.comap fFib).regs FibonacciHeap.szReg :=
    hfr FibonacciHeap.szReg (by decide)
  have hpf := FibonacciHeap.potential_supported (x := x.comap fFib) (x' := y.comap fFib) hfr
  simp only [evenShiloachPotential, hl, hsz, hpf, h1, h2, h3, h4, h5, h6]

private theorem esFibReg_of_inputReg {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i) :
    ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
      x'.regs (fFib j) = x.regs (fFib j) := fun j hj => by
  simp only [FibonacciHeap.inputReg, decide_eq_false_iff_not, not_le] at hj
  refine hreg (fFib j) ?_
  simp only [esInputReg, decide_eq_false_iff_not, fFib, Fin.val_castLE]
  omega

theorem esBaseRegs_of_eq {n mCap capD : ℕ} {source : Fin n} {base : ℕ}
    {x y : Data rES} (h : ESBaseRegs n mCap capD source base x)
    (hreg : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i) :
    ESBaseRegs n mCap capD source base y where
  regs_n := (hreg esN (by decide) (by decide)).trans h.regs_n
  regs_mCap := (hreg esMCap (by decide) (by decide)).trans h.regs_mCap
  regs_capD := (hreg esCapD (by decide) (by decide)).trans h.regs_capD
  regs_src := (hreg esSrc (by decide) (by decide)).trans h.regs_src
  regs_base := (hreg esBase (by decide) (by decide)).trans h.regs_base
  regs_frontier := (hreg esFrontier (by decide) (by decide)).trans h.regs_frontier
  regs_zeroP := (hreg esZeroP (by decide) (by decide)).trans h.regs_zeroP
  regs_oneP := (hreg esOneP (by decide) (by decide)).trans h.regs_oneP
  regs_distBase := (hreg esDistBase (by decide) (by decide)).trans h.regs_distBase
  regs_inHeadBase := (hreg esInHeadBase (by decide) (by decide)).trans h.regs_inHeadBase
  regs_inCurBase := (hreg esInCurBase (by decide) (by decide)).trans h.regs_inCurBase
  regs_outHeadBase := (hreg esOutHeadBase (by decide) (by decide)).trans h.regs_outHeadBase
  regs_srcBase := (hreg esSrcBase (by decide) (by decide)).trans h.regs_srcBase
  regs_dstBase := (hreg esDstBase (by decide) (by decide)).trans h.regs_dstBase
  regs_wtBase := (hreg esWtBase (by decide) (by decide)).trans h.regs_wtBase
  regs_actBase := (hreg esActBase (by decide) (by decide)).trans h.regs_actBase
  regs_inNextBase := (hreg esInNextBase (by decide) (by decide)).trans h.regs_inNextBase
  regs_outNextBase := (hreg esOutNextBase (by decide) (by decide)).trans h.regs_outNextBase

theorem esBaseRegs_of_not_range_fFib {n mCap capD : ℕ} {source : Fin n} {base : ℕ}
    {x y : Data rES} (h : ESBaseRegs n mCap capD source base x)
    (hreg : ∀ j ∉ Set.range fFib, y.regs j = x.regs j) :
    ESBaseRegs n mCap capD source base y :=
  esBaseRegs_of_eq h fun i hi1 _ => hreg i fun ⟨j, hj⟩ => by
    have hval : j.val = i.val := congrArg Fin.val hj
    have hjlt : j.val < 42 := j.isLt
    omega

theorem fibInv_of_es_mem_regs {n capD w base : ℕ} {qState : IndexedMinPQ.State n}
    {x y : Data rES} (hb : y.Bounded w)
    (hreg : ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
      y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a ∈ (Block.mk base (FibonacciHeap.space n)).footprint, y.mem a = x.mem a)
    (hF : FibonacciHeap.FibInv n capD w base qState (x.comap fFib)) :
    FibonacciHeap.FibInv n capD w base qState (y.comap fFib) :=
  FibonacciHeap.FibInv.supported (x := x.comap fFib) (x' := y.comap fFib)
    (fun j hj => hreg j hj) hmem (hb.comap fFib) hF

theorem esInv_supported {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : ESInv n mCap capD WMax w base source s x) :
    ESInv n mCap capD WMax w base source s x' := by
  obtain ⟨_, hsrc, hD, hbr, hfib, hlock, loaded, inLists, outLists, hG, hU, hR⟩ := h
  have hm (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a < base + evenShiloachSpace n mCap) :
      x'.mem a = x.mem a :=
    hmem a (by
      simp only [Block.mem_footprint, Block.Owns]
      omega)
  have hfib_r := esFibReg_of_inputReg hreg
  refine ⟨hb', hsrc, hD,
    esBaseRegs_of_eq hbr (fun i hi1 hi2 => hreg i (by
      simp only [esInputReg, decide_eq_false_iff_not]
      omega)),
    fibInv_of_es_mem_regs hb' hfib_r (fun a ha => hmem a (esOwns_fib ha)) hfib,
    (hreg esLocked (by decide)).trans hlock, loaded, inLists, outLists,
    esGraph_of_mem_eq (fun a h1 _ h2 => hm a (by omega) h2) hG,
    fun hlf => ⟨(hU hlf).left, (FibonacciHeap.potential_supported hfib_r).trans (hU hlf).right⟩,
    fun hlt => esRepairInv_of_mem_eq (fun a ha => hm a (by rcases ha with h | h | h <;> omega)
      (by
        unfold evenShiloachSpace
        rcases ha with h | h | h <;> omega)) (hR hlt)⟩

theorem evenShiloachPotential_supported {n mCap capD base : ℕ} {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x'.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base x' = evenShiloachPotential n mCap capD base x :=
  esPot_of_mem_eq (hreg esLocked (by decide)) (esFibReg_of_inputReg hreg) fun a ha =>
    hmem a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace]
      rcases ha with h | h <;> omega)

/-! ### Calling Convention, Initialization, `queryDist`, and `loadEdge` -/

theorem esArguments_fit {n mCap capD WMax w : ℕ}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} (o : DecrementalSSSPOp n mCap)
    (hv : decrementalValid WMax s o) (i : Fin rES) : Fits w (evenShiloachEncode o i) := by
  cases o with
  | queryDist v =>
    have := v.isLt
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | loadEdge eid u v wt =>
    have := eid.isLt
    have := u.isLt
    have := v.isLt
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
    split_ifs <;> exact hVal.of_le (by omega)
  | finalize =>
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | deleteEdge eid =>
    have := eid.isLt
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | increaseWeight eid w' =>
    have := eid.isLt
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
    cases hopt : s.edges eid with
    | none => simp [hopt] at hv
    | some arc =>
      simp only [hopt] at hv
      split_ifs <;> exact hVal.of_le (by omega)

theorem esEncode_matches {n mCap : ℕ} (o : DecrementalSSSPOp n mCap) (regs : Fin rES → ℕ) :
    evenShiloachArgMatch o (fun i => if esInputReg i then evenShiloachEncode o i else regs i) := by
  cases o <;> simp [evenShiloachArgMatch, evenShiloachEncode, esInputReg]

theorem esIncCur_eval {w : ℕ} {x : Data rES}
    (h1 : x.regs esO = 1) (hfit : Fits w (x.regs esCur + 1)) :
    (Op.exactBin .add esCur esCur esO).eval w x = some (x.set esCur (x.regs esCur + 1)) := by
  simp [Op.eval_exactBin, BinOp.evalExact, Data.put, h1, hfit]

theorem fFib_ne_of_ge (j : Fin FibonacciHeap.rFib) {r : Fin rES} (hr : 42 ≤ r.val) :
    fFib j ≠ r := fun h => by
  have hval : j.val = r.val := by simpa [fFib] using congrArg Fin.val h
  have hjlt : j.val < 42 := j.isLt
  omega

theorem set_regs_fFib {x : Data rES} {r : Fin rES} {v : ℕ}
    (hr : 42 ≤ r.val) (j : Fin FibonacciHeap.rFib) : (x.set r v).regs (fFib j) = x.regs (fFib j) :=
  Data.set_regs_of_ne (fFib_ne_of_ge j hr) v

theorem write_regs_fFib {x : Data rES} {a v : ℕ} (j : Fin FibonacciHeap.rFib) :
    (x.write a v).regs (fFib j) = x.regs (fFib j) := rfl

theorem esAllocSpan_exec {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) {x : Data rES}
    (hfr : x.regs esFrontier = base)
    (hpar : ∀ j : Fin 4, x.regs ((![esN, esMCap, esCapD, esSrc] : Fin 4 → Fin rES) j) =
      ![n, mCap, capD, source.val] j) :
    ∃ x₁, ExecWithin w esAllocSpan x x₁ 22 ∧ x₁.mem = x.mem ∧
      x₁.regs esBase = base ∧ x₁.regs esFrontier = base + evenShiloachSpace n mCap ∧
      (∀ j : Fin 4, x₁.regs ((![esN, esMCap, esCapD, esSrc] : Fin 4 → Fin rES) j) =
        ![n, mCap, capD, source.val] j) := by
  have hn : x.regs esN = n := by simpa using hpar 0
  have hm : x.regs esMCap = mCap := by simpa using hpar 1
  have hD : x.regs esCapD = capD := by simpa using hpar 2
  have hs : x.regs esSrc = source.val := by simpa using hpar 3
  have hfit : ∀ k ≤ base + evenShiloachSpace n mCap, Fits w k := fun _ hk => hSpace.of_le hk
  wram_exec [esAllocSpan, hfr, hn, hm]
  · refine ⟨rfl, by wram_simp, ?_, fun j => ?_⟩
    · wram_simp [evenShiloachSpace]
      omega
    · fin_cases j <;> first | exact hn | exact hm | exact hD | exact hs

theorem esInitSetup_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8)) {x₁ : Data rES}
    (hb : x₁.Bounded w) (hba : x₁.regs esBase = base)
    (hfr : x₁.regs esFrontier = base + evenShiloachSpace n mCap)
    (hpar : ∀ j : Fin 4, x₁.regs ((![esN, esMCap, esCapD, esSrc] : Fin 4 → Fin rES) j) =
      ![n, mCap, capD, source.val] j)
    (hz : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w esInitSetup x₁ y 45 ∧ y.regs esFrontier = base + evenShiloachSpace n mCap ∧
      ESInv n mCap capD WMax w base source (DecrementalSSSPState.empty n mCap capD source) y ∧
      evenShiloachPotential n mCap capD base y ≤ 0 ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x₁.mem y.mem := by
  have hn : x₁.regs esN = n := by simpa using hpar 0
  have hm : x₁.regs esMCap = mCap := by simpa using hpar 1
  have hD : x₁.regs esCapD = capD := by simpa using hpar 2
  have hs : x₁.regs esSrc = source.val := by simpa using hpar 3
  have hSfib : Fits w (base + FibonacciHeap.space n) := by wram_omega
  have hKfib : Fits w capD := hVal.of_le (by omega)
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [esInitSetup, hn, hba]
  -- Initialize the embedded `FibonacciHeap` inside `[base, base + 9 * n + 1)`.
  · have hfib_bnd : ((((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
        fibFrontier base).comap fFib).Bounded w := by
      refine ⟨fun j => ?_, hb.right⟩
      dsimp only [Data.comap, Function.comp_apply]
      by_cases h1 : fFib j = fibFrontier
      · rw [h1, Data.set_regs_self]
        exact hSpace.of_le (by omega)
      · rw [Data.set_regs_of_ne h1]
        by_cases h2 : fFib j = fibN
        · rw [h2, Data.set_regs_self]
          exact hVal.of_le (by omega)
        · rw [Data.set_regs_of_ne h2, Data.set_regs_of_ne (fFib_ne_of_ge j (by decide)),
            Data.set_regs_of_ne (fFib_ne_of_ge j (by decide)),
            Data.set_regs_of_ne (fFib_ne_of_ge j (by decide))]
          exact hb.left (fFib j)
    obtain ⟨x₃, hfib_exec, hfib_fr, hfib_rep, hfib_pot, hfib_mod, hfib_regs⟩ :=
      (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib).initFresh_rename fFib_injective
        hfib_bnd (by wram_simp [fibFrontier, fFib])
        (fun j => by
          fin_cases j
          simp only [FibonacciHeap.code, Fin.zero_eta, Matrix.cons_val_zero, fibN, fibFrontier]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_self])
        (fun a ha => hz a (esOwns_fib ha))
    -- Compute persistent array base registers and assemble the initial `ESInv`.
    refine WP.of_execWithin hfib_exec ?_
    have hr_es (i : Fin rES) (hi : 42 ≤ i.val) :
        x₃.regs i = (((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
          fibFrontier base).regs i :=
      hfib_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j hi hj
    have hfib_fr' : x₃.regs fibFrontier = base + (9 * n + 1) := hfib_fr
    have hx₃_n : x₃.regs esN = n := (hr_es esN (by decide)).trans (by wram_simp [hn])
    have hx₃_m : x₃.regs esMCap = mCap := (hr_es esMCap (by decide)).trans (by wram_simp [hm])
    have hx₃_D : x₃.regs esCapD = capD := (hr_es esCapD (by decide)).trans (by wram_simp [hD])
    have hx₃_src : x₃.regs esSrc = source.val := (hr_es esSrc (by decide)).trans (by wram_simp [hs])
    have hx₃_base : x₃.regs esBase = base := (hr_es esBase (by decide)).trans (by wram_simp [hba])
    have hx₃_fr : x₃.regs esFrontier = base + evenShiloachSpace n mCap :=
      (hr_es esFrontier (by decide)).trans (by wram_simp [hfr])
    have hx₃_z : x₃.regs esZeroP = 0 := (hr_es esZeroP (by decide)).trans (by wram_simp)
    have hx₃_o : x₃.regs esOneP = 1 := (hr_es esOneP (by decide)).trans (by wram_simp)
    have hx₃_l : x₃.regs esLocked = 0 := (hr_es esLocked (by decide)).trans (by wram_simp)
    wram_exec [hfib_fr', hx₃_n, hx₃_m]
    · intro hby
      have hy_mem_es (a : ℕ) (h1 : base + (9 * n + 1) ≤ a)
          (h2 : a < base + evenShiloachSpace n mCap) : x₃.mem a = 0 := by
        rw [esMem_eq_of_fib hfib_mod h1]
        exact hz a (by
          simp only [Block.mem_footprint, Block.Owns]
          omega)
      refine ⟨by simp [SubroutineBase.initTime],
        by wram_simp [hx₃_fr], ?_, ?_, esModifies_fib hfib_mod⟩
      · refine ⟨hby, rfl, rfl, ?_, ?_, ?_, ∅, (fun _ => []), (fun _ => []), ?_,
          fun _ => ⟨by simp, (FibonacciHeap.potential_supported fun j _ => by
            simp (disch := decide) only [Data.comap, Function.comp_apply, set_regs_fFib]).trans
            (Nat.le_zero.mp hfib_pot)⟩,
          by simp [DecrementalSSSPState.empty]⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals wram_simp [hx₃_n, hx₃_m, hx₃_D, hx₃_src, hx₃_base, hx₃_fr, hx₃_z, hx₃_o]
          all_goals omega
        · exact fibInv_of_es_mem_regs (x := x₃) hby
            (fun j _ => by simp (disch := decide) only [set_regs_fFib])
            (fun _ _ => rfl) hfib_rep
        · wram_simp [hx₃_l, DecrementalSSSPState.empty]
          rfl
        · refine ⟨?_, ?_, by simp, by simp, by simp, ?_⟩
          · intro v
            have hv := v.isLt
            simp only [esInHeadOf, Data.set_mem]
            rw [hy_mem_es _ (by omega) (by wram_omega)]
            exact .nil
          · intro v
            have hv := v.isLt
            simp only [esOutHeadOf, Data.set_mem]
            rw [hy_mem_es _ (by omega) (by wram_omega)]
            exact .nil
          · intro e
            have he := e.isLt
            simp only [DecrementalSSSPState.empty, esActOf, Data.set_mem]
            exact hy_mem_es _ (by omega) (by wram_omega)
      · simp only [evenShiloachPotential]
        wram_simp [hx₃_l]

private theorem ESGraphInv.loadEdge {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    {eid : Fin mCap} {u v : Fin n} {wt : ℕ}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hfresh : eid ∉ loaded) (hwt_pos : 0 < wt) (hwt_le : wt ≤ WMax)
    (hsrc_upd : esSrcOf n mCap base y = Function.update (esSrcOf n mCap base x) eid u.val)
    (hdst_upd : esDstOf n mCap base y = Function.update (esDstOf n mCap base x) eid v.val)
    (hwt_upd : esWtOf n mCap base y = Function.update (esWtOf n mCap base x) eid wt)
    (hact_upd : esActOf n mCap base y = Function.update (esActOf n mCap base x) eid 1)
    (hinh_upd : esInHeadOf n base y = Function.update (esInHeadOf n base x) v (eid.val + 1))
    (hinn_upd : esInNextOf n mCap base y =
      Function.update (esInNextOf n mCap base x) eid (esInHeadOf n base x v))
    (houth_upd : esOutHeadOf n base y = Function.update (esOutHeadOf n base x) u (eid.val + 1))
    (houtn_upd : esOutNextOf n mCap base y =
      Function.update (esOutNextOf n mCap base x) eid (esOutHeadOf n base x u)) :
    ESGraphInv n mCap WMax base
      { s with edges := Function.update s.edges eid (some ⟨u, v, wt⟩) } (insert eid loaded)
      (Function.update inLists v (eid :: inLists v))
      (Function.update outLists u (eid :: outLists u)) y := by
  have he_not_in : eid ∉ inLists v := fun hm => hfresh ((hG.in_mem v eid).mp hm).left
  have he_not_out : eid ∉ outLists u := fun hm => hfresh ((hG.out_mem u eid).mp hm).left
  have hmem_upd : ∀ {lists : Fin n → List (Fin mCap)} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      ∀ z e, e ∈ Function.update lists w₀ (eid :: lists w₀) z ↔
        e ∈ insert eid loaded ∧ Function.update endp eid w₀.val e = z.val := by
    intro lists endp w₀ hmem z e
    by_cases hzw : z = w₀
    · subst hzw
      simp only [Function.update_self, List.mem_cons, Finset.mem_insert]
      by_cases hee : e = eid
      · subst hee
        simp [Function.update_self]
      · simp only [hee, false_or, Function.update_of_ne hee, hmem z e]
    · simp only [Function.update_of_ne hzw, Finset.mem_insert]
      by_cases hee : e = eid
      · subst e
        simp only [Function.update_self, true_or, true_and]
        exact ⟨fun h => absurd ((hmem z eid).mp h).left hfresh,
          fun h => absurd (Fin.ext h.symm) hzw⟩
      · simp only [hee, false_or, Function.update_of_ne hee, hmem z e]
  have hind_upd : ∀ {lists : Fin n → List (Fin mCap)} {hd hd' : Fin n → ℕ}
      {nxt nxt' : Fin mCap → ℕ} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z, IndList nxt (hd z) (lists z)) →
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      hd' = Function.update hd w₀ (eid.val + 1) →
      nxt' = Function.update nxt eid (hd w₀) →
      eid ∉ lists w₀ →
      ∀ z, IndList nxt' (hd' z) (Function.update lists w₀ (eid :: lists w₀) z) := by
    intro lists hd hd' nxt nxt' endp w₀ hind hmem hhd hnxt hne z
    rw [hnxt, hhd]
    by_cases hzw : z = w₀
    · subst hzw
      simp only [Function.update_self]
      exact (hind z).prepend hne
    · simp only [Function.update_of_ne hzw]
      refine (hind z).congr_next fun e' he' => ?_
      have hne' : e' ≠ eid := fun h => hfresh (h ▸ ((hmem z e').mp he').left)
      exact Function.update_of_ne hne' _ _
  refine ⟨hind_upd hG.in_ind hG.in_mem hinh_upd hinn_upd he_not_in,
    hind_upd hG.out_ind hG.out_mem houth_upd houtn_upd he_not_out, ?_, ?_, ?_, ?_⟩
  · rw [hdst_upd]
    exact hmem_upd hG.in_mem
  · rw [hsrc_upd]
    exact hmem_upd hG.out_mem
  · intro e he
    rw [hsrc_upd, hdst_upd, hwt_upd]
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [Function.update_self, u.isLt, v.isLt, hwt_pos, hwt_le]
    · have hne : e ≠ eid := fun h => hfresh (h ▸ he')
      simp only [Function.update_of_ne hne]
      exact hG.loaded_bounds e he'
  · intro e
    rw [hact_upd, hsrc_upd, hdst_upd, hwt_upd]
    by_cases hee : e = eid
    · subst hee
      simp [Function.update_self]
    · simp only [Function.update_of_ne hee]
      have hm := hG.edges_match e
      cases hopt : s.edges e with
      | none => simpa [hopt] using hm
      | some arc =>
        simp only [hopt] at hm ⊢
        exact ⟨Finset.mem_insert_of_mem hm.left, hm.right⟩

/-- `esLoadEdgeCode` appends edge `(eid, u, v, wt)` to `inAdj[v]` and `outAdj[u]` in `19`
instructions while `locked = false` (`ΔΦ = 0`). -/
theorem esLoadEdgeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap) (u v : Fin n) (wt : ℕ)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.loadEdge eid u v wt))
    (h0 : x.regs esArg0 = eid.val) (h1 : x.regs esArg1 = u.val)
    (h2 : x.regs esArg2 = v.val) (h3 : x.regs esArg3 = wt) :
    ∃ y, ExecWithin w esLoadEdgeCode x y 19 ∧ ESInv n mCap capD WMax w base source
      { s with edges := Function.update s.edges eid (some ⟨u, v, wt⟩) } y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      evenShiloachPotential n mCap capD base y = 0 := by
  obtain ⟨hlock_s, hnone, hwt_pos, hwt_le⟩ := hval
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, hU, _⟩ := hinv
  have hSpace : Fits w (base + evenShiloachSpace n mCap) := hbr.regs_frontier ▸ hb.left esFrontier
  have he_not_loaded : eid ∉ loaded := fun hmem => by
    have := (hU hlock_s).left eid hmem
    simp [Option.isNone_iff_eq_none.mp hnone] at this
  have he_lt := eid.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  -- Execute the 19-instruction load sequence and discharge `ESInv` on the post-state.
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [esLoadEdgeCode, hbr.regs_srcBase, hbr.regs_dstBase, hbr.regs_wtBase, hbr.regs_actBase,
    hbr.regs_inHeadBase, hbr.regs_inNextBase, hbr.regs_outHeadBase, hbr.regs_outNextBase,
    hbr.regs_oneP, h0, h1, h2, h3]
  · intro hy_bnd
    refine ⟨le_rfl, ⟨hy_bnd, hsrc_s, hD_s,
      esBaseRegs_of_eq hbr (fun i hi1 hi2 => by wram_simp),
      fibInv_of_es_mem_regs (x := x) hy_bnd
        (fun j _ => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
        (fun a ha => by
          simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
          wram_simp) hfib,
      (by wram_simp : _ = x.regs esLocked).trans hlock_x, insert eid loaded,
      Function.update inLists v (eid :: inLists v), Function.update outLists u (eid :: outLists u),
      ?_, fun _ => ⟨fun e he => ?_,
        (FibonacciHeap.potential_supported fun j _ => by
          dsimp only [Data.comap, Function.comp_apply]
          simp (disch := decide) only [set_regs_fFib, write_regs_fFib]).trans (hU hlock_s).right⟩,
      fun h => by simp [hlock_s] at h⟩,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
        wram_simp,
      by
        unfold evenShiloachPotential
        wram_simp [hlock_x, hlock_s]
        simp⟩
    -- Verify each updated edge/head array view for `ESGraphInv.loadEdge`.
    · refine hG.loadEdge he_not_loaded hwt_pos hwt_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
      | (funext e
         simp only [esSrcOf, esDstOf, esWtOf, esActOf, esInNextOf, esOutNextOf,
           esInHeadOf, esOutHeadOf]
         by_cases h : e = eid
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := e.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
      | (funext z
         simp only [esInHeadOf]
         by_cases h : z = v
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := z.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
      | (funext z
         simp only [esOutHeadOf]
         by_cases h : z = u
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := z.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
    · rcases Finset.mem_insert.mp he with rfl | he'
      · simp [Function.update_self]
      · have hne : e ≠ eid := fun h => he_not_loaded (h ▸ he')
        simp only [Function.update_of_ne hne]
        exact (hU hlock_s).left e he'

/-! ### Incoming-Cursor Scan Loop (`esScanInCurCode`) and Locked Potential -/

theorem finset_sum_update_eq {α : Type*} (s : Finset α) (f g : α → ℕ)
    {a : α} (ha : a ∈ s) (heq : ∀ b ∈ s, b ≠ a → g b = f b) :
    (∑ b ∈ s, g b) + f a = (∑ b ∈ s, f b) + g a := by
  classical
  rw [← Finset.add_sum_erase s g ha, ← Finset.add_sum_erase s f ha]
  have hrest : ∑ b ∈ s.erase a, g b = ∑ b ∈ s.erase a, f b :=
    Finset.sum_congr rfl fun b hb => heq b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  rw [hrest]
  omega

private structure ESScanInv (n mCap capD w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (inLists : Fin n → List (Fin mCap))
    (x : Data rES) (x₀ : Fin n) (suf₀ : List (Fin mCap)) (z : Data rES) : Prop where
  bnd : z.Bounded w
  br : ESBaseRegs n mCap capD source base z
  lock : z.regs esLocked = x.regs esLocked
  t0 : z.regs esT0 = x₀.val
  t2 : z.regs esT2 = esDistOf n base x x₀
  t3 : z.regs esT3 = esInCurOf n base z x₀
  fib_r : ∀ j : Fin FibonacciHeap.rFib, z.regs (fFib j) = x.regs (fFib j)
  mem_ne : ∀ a, a ≠ base + (11 * n + 1) + x₀.val → z.mem a = x.mem a
  split : ∃ pre' suf', inLists x₀ = pre' ++ suf' ∧
    IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) suf' ∧
    suf'.length ≤ suf₀.length ∧
    (∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) ∧
    (z.regs esT7 = 0 → (z.regs esT3 = 0 ∧ suf' = []) ∨
      (z.regs esT3 ≠ 0 ∧ ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
        esDistOf n base z arc.src + arc.weight ≤ esDistOf n base z x₀)) ∧
    (z.regs esT7 ≠ 0 → 0 < z.regs esT3)

private def esScanPot (n mCap base : ℕ) (x₀ : Fin n) (z : Data rES) : ℕ :=
  esInCredit * (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
    if 0 < z.regs esT7 then 21 else 0

private theorem esScanInv_advance {n mCap capD w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {inLists : Fin n → List (Fin mCap)}
    {x z y' : Data rES} {x₀ : Fin n} {suf₀ pre' rest : List (Fin mCap)} {e : Fin mCap}
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (ht7_pos : 0 < z.regs esT7)
    (hsp' : inLists x₀ = pre' ++ e :: rest)
    (hne_e : e ∉ rest)
    (hind_rest : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest)
    (hcur_eq : z.regs esT3 = e.val + 1) (hlen' : (e :: rest).length ≤ suf₀.length)
    (hpre' : ∀ e' ∈ pre', ∀ arc : WeightedArc n, s.edges e' = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight)
    (hy'_bnd : y'.Bounded w) (hy'_br : ESBaseRegs n mCap capD source base y')
    (hy'_lock : y'.regs esLocked = x.regs esLocked)
    (hy'_t0 : y'.regs esT0 = x₀.val) (hy'_t2 : y'.regs esT2 = esDistOf n base x x₀)
    (hy'_t3 : y'.regs esT3 = esInNextOf n mCap base z e)
    (hy'_t7 : y'.regs esT7 = if 0 < esInNextOf n mCap base z e then 1 else 0)
    (hy'_fib : ∀ j : Fin FibonacciHeap.rFib, y'.regs (fFib j) = x.regs (fFib j))
    (hy'_mem : ∀ a, a ≠ base + (11 * n + 1) + x₀.val → y'.mem a = x.mem a)
    (hy'_cur : esInCurOf n base y' x₀ = esInNextOf n mCap base z e)
    (he_strict : ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight) :
    ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have hdist_z : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
  have hinn_y : esInNextOf n mCap base y' = esInNextOf n mCap base z :=
    memSlice_eq fun a ha1 _ => (hy'_mem a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hdist_y : esDistOf n base y' = esDistOf n base z :=
    memSlice_eq fun a _ ha2 => (hy'_mem a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hind_y : IndList (esInNextOf n mCap base y') (esInCurOf n base y' x₀) rest := by
    rw [hinn_y, hy'_cur]
    exact hind_rest
  have hwalk_z : (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length =
      rest.length + 1 := by
    have hcons : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) := by
      rw [← hI.t3, hcur_eq]
      exact .cons hne_e hind_rest
    rw [hcons.walkList_mCap]
    simp
  have hrest_le : rest.length ≤ suf₀.length := by
    simp only [List.length_cons] at hlen'
    omega
  refine ⟨⟨hy'_bnd, hy'_br, hy'_lock, hy'_t0, hy'_t2, hy'_t3.trans hy'_cur.symm, hy'_fib, hy'_mem,
    pre' ++ [e], rest, by simp [hsp'], hind_y, hrest_le,
    fun e' he' arc' hopt' => by
      rw [hdist_y]
      rcases List.mem_append.mp he' with h1 | h2
      · exact hpre' e' h1 arc' hopt'
      · simp only [List.mem_singleton] at h2
        subst h2
        rw [hdist_z]
        exact he_strict arc' hopt',
    fun h7 => by
      have hnxt0 : esInNextOf n mCap base z e = 0 := by
        rw [hy'_t7] at h7
        split_ifs at h7
        omega
      rw [hnxt0] at hind_rest
      cases hind_rest
      exact Or.inl ⟨hy'_t3.trans hnxt0, rfl⟩,
    fun h7 => by
      rw [hy'_t7] at h7
      rw [hy'_t3]
      split_ifs at h7 <;> omega⟩, ?_⟩
  simp only [esScanPot, hwalk_z, hind_y.walkList_mCap, esInCredit]
  split_ifs <;> omega

private theorem esScanBody_some_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {x₀ : Fin n} {suf₀ pre' rest : List (Fin mCap)} {e : Fin mCap} {arc : WeightedArc n}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (ht7_pos : 0 < z.regs esT7) (hsp' : inLists x₀ = pre' ++ e :: rest)
    (hne_e : e ∉ rest)
    (hind_rest : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest)
    (hcv : esInCurOf n base z x₀ = e.val + 1)
    (hlen' : (e :: rest).length ≤ suf₀.length)
    (hpre' : ∀ e' ∈ pre', ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      esDistOf n base z x₀ < esDistOf n base z arc'.src + arc'.weight)
    (hopt : s.edges e = some arc) :
    ∃ y' T', ExecWithin w esScanBody z y' T' ∧
      ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      T' + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have he_lt := e.isLt
  have hcur_eq : z.regs esT3 = e.val + 1 := hI.t3.trans hcv
  have hdist_z : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
  have hact_z : esActOf n mCap base z = esActOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hI.mem_ne a (by omega)
  have he_in : e ∈ inLists x₀ := by
    rw [hsp']
    simp
  have he_loaded : e ∈ loaded := ((hG.in_mem x₀ e).mp he_in).left
  obtain ⟨_, _, _, hwt_le⟩ := hG.loaded_bounds e he_loaded
  have hm_e := hG.edges_match e
  rw [hopt] at hm_e
  obtain ⟨_, hact1_x, hsrc_eq_x, _, hwt_eq_x⟩ := hm_e
  have hact1 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := by
    change esActOf n mCap base z e = 1
    rw [hact_z]
    exact hact1_x
  have hsrc_e : z.mem (base + (13 * n + 1) + e.val) = arc.src.val :=
    (hI.mem_ne _ (by omega)).trans hsrc_eq_x
  have hwt_e : z.mem (base + (13 * n + 1) + 2 * mCap + e.val) = arc.weight :=
    (hI.mem_ne _ (by omega)).trans hwt_eq_x
  have hdu_eq : z.mem (base + (9 * n + 1) + arc.src.val) = esDistOf n base x arc.src :=
    congrFun hdist_z arc.src
  have hdu_le : esDistOf n base x arc.src ≤ capD + 1 := hdist_le arc.src
  have hsrc_lt := arc.src.isLt
  by_cases hlt_cand : esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight
  -- Branch 1: active edge is strictly non-tight; advance `inCur[x₀]`.
  · suffices hwp : ∃ y', ExecWithin w esScanBody z y' 21 ∧
        ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
        21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
      obtain ⟨y', h1, h2, h3⟩ := hwp
      exact ⟨y', 21, h1, h2, h3⟩
    refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
    wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
      hI.br.regs_srcBase, hI.br.regs_distBase, hI.br.regs_wtBase, hI.br.regs_inNextBase,
      hI.br.regs_inCurBase, hcur_eq, hI.t0, hI.t2, hact1, hsrc_e, hwt_e, hdu_eq]
    all_goals
      intro hby
      refine ⟨by omega, esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre'
        hby (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp))
        (by wram_simp [hI.lock]) (by wram_simp [hI.t0]) (by wram_simp [hI.t2])
        (by wram_simp [esInNextOf]) (by wram_simp [esInNextOf, hc])
        (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
        (fun a ha => by wram_simp [hI.mem_ne a ha])
        (by
          simp only [esInCurOf, esInNextOf]
          wram_simp)
        (fun a ha => by
          rw [hopt, Option.some.injEq] at ha
          subst ha
          exact hlt_cand)⟩
  -- Branch 2: active edge is tight; stop scanning (`esT7 ← 0`) while keeping cursor on `e`.
  · suffices hwp : ∃ y', ExecWithin w esScanBody z y' 18 ∧
        ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
        18 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
      obtain ⟨y', h1, h2, h3⟩ := hwp
      exact ⟨y', 18, h1, h2, h3⟩
    refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
    wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
      hI.br.regs_srcBase, hI.br.regs_distBase, hI.br.regs_wtBase, hcur_eq, hI.t2,
      hact1, hsrc_e, hwt_e, hdu_eq]
    · intro hby
      have hind_z : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) :=
        hcv ▸ .cons hne_e hind_rest
      refine ⟨by omega, ⟨hby, esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp),
        by wram_simp [hI.lock], by wram_simp [hI.t0], by wram_simp [hI.t2],
        by wram_simp [hI.t3, esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib, hI.fib_r],
        hI.mem_ne, pre', e :: rest, hsp', hind_z, hlen', hpre',
        fun _ => Or.inr ⟨by
            wram_simp [hcur_eq]
            omega,
          e, rest, arc, rfl, hopt, by
            change esDistOf n base z arc.src + arc.weight ≤ esDistOf n base z x₀
            rw [hdist_z]
            omega⟩,
        fun h7 => by
          wram_simp at h7
          exact absurd rfl h7⟩, ?_⟩
      simp only [esScanPot, esInCurOf, Data.set_mem, Data.set_regs_self]
      have hwz := hind_z.walkList_mCap
      change 18 + 2 + (esInCredit *
        (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
        (if 0 < 0 then 21 else 0)) ≤ esInCredit *
        (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
        (if 0 < z.regs esT7 then 21 else 0)
      rw [hwz]
      split_ifs <;> omega

private theorem esScanBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {x₀ : Fin n} {suf₀ : List (Fin mCap)}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (hc : (Cond.lt esZeroP esT7).Holds z) :
    ∃ y' T', ExecWithin w esScanBody z y' T' ∧
      ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      T' + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have ht7_pos : 0 < z.regs esT7 := by
    simp only [Cond.holds_lt, hI.br.regs_zeroP] at hc
    exact hc
  obtain ⟨pre', suf', hsp', hind', hlen', hpre', _, hpos'⟩ := hI.split
  have ht3_pos : 0 < z.regs esT3 := hpos' (by omega)
  have hact_z : esActOf n mCap base z = esActOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hI.mem_ne a (by omega)
  cases hsuf_cases : suf' with
  | nil =>
    rw [hsuf_cases] at hind'
    generalize hcv : esInCurOf n base z x₀ = cv at hind'
    cases hind'
    have := hI.t3
    omega
  | cons e rest =>
    rw [hsuf_cases] at hind' hsp' hlen'
    generalize hcv : esInCurOf n base z x₀ = cv at hind'
    cases hind' with
    | cons hne_e hind_rest =>
      have hcur_eq : z.regs esT3 = e.val + 1 := hI.t3.trans hcv
      have he_lt := e.isLt
      cases hopt : s.edges e with
      | none =>
        have hm_e := hG.edges_match e
        rw [hopt] at hm_e
        have hact0 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 0 := by
          change esActOf n mCap base z e = 0
          rw [hact_z]
          exact hm_e
        suffices hwp : ∃ y', ExecWithin w esScanBody z y' 21 ∧
            ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
            21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
          obtain ⟨y', h1, h2, h3⟩ := hwp
          exact ⟨y', 21, h1, h2, h3⟩
        refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
        wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
          hI.br.regs_inNextBase, hI.br.regs_inCurBase, hcur_eq, hI.t0, hact0]
        all_goals
          intro hby
          refine ⟨by omega, esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre'
            hby (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp))
            (by wram_simp [hI.lock]) (by wram_simp [hI.t0]) (by wram_simp [hI.t2])
            (by wram_simp [esInNextOf]) (by wram_simp [esInNextOf, hc])
            (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
            (fun a ha => by wram_simp [hI.mem_ne a ha])
            (by
              simp only [esInCurOf, esInNextOf]
              wram_simp)
            (fun _ h => by
              rw [hopt] at h
              cases h)⟩
      | some arc =>
        exact esScanBody_some_step hSpace hVal hG hdist_le hI ht7_pos hsp' hne_e hind_rest hcv
          hlen' hpre' hopt

/-- `esScanInCurCode` advances `inCur[x₀]` past all tombstoned or strictly non-tight edges until
either the cursor reaches `0` (empty suffix) or stops at an active tight parent, in
`≤ 28 + esInCredit * (suf.length - suf'.length)` instructions. -/
theorem esScanInCurCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {x : Data rES} (x₀ : Fin n) {pre suf : List (Fin mCap)}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (ht0 : x.regs esT0 = x₀.val) (ht2 : x.regs esT2 = esDistOf n base x x₀)
    (hsplit : inLists x₀ = pre ++ suf)
    (hsuf_ind : IndList (esInNextOf n mCap base x) (esInCurOf n base x x₀) suf)
    (hpre : ∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight) :
    ∃ y t pre' suf', ExecWithin w esScanInCurCode x y t ∧ y.Bounded w ∧
      ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = x.regs esLocked ∧
      y.regs esT0 = x₀.val ∧ y.regs esT2 = esDistOf n base x x₀ ∧
      y.regs esT3 = esInCurOf n base y x₀ ∧
      (∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j)) ∧
      (∀ a, a ≠ base + (11 * n + 1) + x₀.val → y.mem a = x.mem a) ∧ inLists x₀ = pre' ++ suf' ∧
      IndList (esInNextOf n mCap base y) (esInCurOf n base y x₀) suf' ∧ suf'.length ≤ suf.length ∧
      t + esInCredit * suf'.length ≤ 28 + esInCredit * suf.length ∧
      (∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
        esDistOf n base y x₀ < esDistOf n base y arc.src + arc.weight) ∧
      (y.regs esT3 = 0 → suf' = []) ∧
      (y.regs esT3 ≠ 0 → ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
        esDistOf n base y arc.src + arc.weight ≤ esDistOf n base y x₀) := by
  have hSpace : Fits w (base + evenShiloachSpace n mCap) := hbr.regs_frontier ▸ hb.left esFrontier
  have hx₀_lt := x₀.isLt
  -- Establish the loop invariant after loading `inCur[x₀]` into `esT3` and setting `esT7`.
  have hinit : ∃ x₁, ExecWithin w (ram_exact[ esT1 ← esInCurBase + esT0; esT3 ← *esT1;
      if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ]]) x x₁ 5 ∧
      x₁.mem = x.mem ∧ ESScanInv n mCap capD w base source s inLists x x₀ suf x₁ := by
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec [hbr.regs_inCurBase, hbr.regs_zeroP, hbr.regs_oneP, ht0]
    · intro hbx₁
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by wram_simp, by wram_simp [ht0], by wram_simp [ht2], by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun h7 => by wram_simp at h7,
        fun _ => by
          wram_simp
          omega⟩
    · intro hbx₁
      have hcur0 : esInCurOf n base x x₀ = 0 := by
        change x.mem (base + (11 * n + 1) + x₀.val) = 0
        omega
      have hsuf0 : suf = [] := by
        rw [hcur0] at hsuf_ind
        cases hsuf_ind
        rfl
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by wram_simp, by wram_simp [ht0], by wram_simp [ht2], by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun _ => Or.inl ⟨by
            wram_simp
            exact hcur0,
          hsuf0⟩,
        fun h7 => by
          wram_simp at h7
          exact absurd rfl h7⟩
  -- Run the scan loop via `ExecWithin.loop_potential_retain` and unpack exit conditions.
  obtain ⟨x₁, hx₁_exec, hx₁_mem, hI_x₁⟩ := hinit
  obtain ⟨y, T_loop, hloop_exec, hIy, hexit, hpot_loop⟩ := ExecWithin.loop_potential_retain
    (ESScanInv n mCap capD w base source s inLists x x₀ suf) (esScanPot n mCap base x₀)
    (fun z hI hc => esScanBody_step hSpace hVal hG hdist_le hI hc) hI_x₁
  obtain ⟨pre', suf', hsp', hind', hlen', hpre', hexit_spec, _⟩ := hIy.split
  have ht7_zero : y.regs esT7 = 0 := by
    simp only [Cond.holds_lt, hIy.br.regs_zeroP, not_lt, Nat.le_zero] at hexit
    exact hexit
  have hΦ_y : esScanPot n mCap base x₀ y = esInCredit * suf'.length := by
    simp only [esScanPot, ht7_zero, lt_irrefl, ↓reduceIte, Nat.add_zero, hind'.walkList_mCap]
  have hΦ_x₁ : esScanPot n mCap base x₀ x₁ ≤ esInCredit * suf.length + 21 := by
    simp only [esScanPot]
    have hmem_eq : ∀ a, x₁.mem a = x.mem a := fun a => congrFun hx₁_mem a
    have h1 : IndList (esInNextOf n mCap base x₁) (esInCurOf n base x₁ x₀) suf := by
      rw [esInNextOf_eq_of_mem (fun a _ => hmem_eq a),
        esInCurOf_eq_of_mem (fun a _ => hmem_eq a)]
      exact hsuf_ind
    rw [h1.walkList_mCap]
    split_ifs <;> omega
  have hspec := hexit_spec ht7_zero
  refine ⟨y, 5 + T_loop, pre', suf', execWithin_append hx₁_exec hloop_exec,
    hIy.bnd, hIy.br, hIy.lock, hIy.t0, hIy.t2, hIy.t3, hIy.fib_r, hIy.mem_ne, hsp', hind', hlen',
    by omega, hpre', fun h0 => hspec.elim (fun h => h.right) (fun h => absurd h0 h.left),
    fun hne => hspec.elim (fun h => absurd h.left hne) (fun h => h.right)⟩

theorem esPotential_eq_locked {n mCap capD w base : ℕ} {qState : IndexedMinPQ.State n}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES} (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hin : ∀ v : Fin n, IndList (esInNextOf n mCap base x) (esInHeadOf n base x v) (inLists v))
    (hout : ∀ v : Fin n,
      IndList (esOutNextOf n mCap base x) (esOutHeadOf n base x v) (outLists v)) :
    evenShiloachPotential n mCap capD base x = FibonacciHeap.potential (x.comap fFib) +
      esQueueCredit n * (IndexedMinPQ.dom qState).card +
      esVertCredit n * (∑ v : Fin n, (capD + 1 - esDistOf n base x v)) +
      esOutCredit n * (∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base x v)) +
      esInCredit * (∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base x v) +
        (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)) := by
  have hsz : (x.comap fFib).regs FibonacciHeap.szReg = (IndexedMinPQ.dom qState).card := by
    obtain ⟨_, _, _, _, _, _, hsz, _, _, _, _⟩ := hfib.right.right
    exact hsz
  simp only [evenShiloachPotential, hlock, one_ne_zero, ↓reduceIte, hsz]
  congr 1
  · congr 1
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [(hout v).walkList_mCap]
  · congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [(hin v).walkList_mCap]

end Cslib.DataStructure.DynamicGraph
