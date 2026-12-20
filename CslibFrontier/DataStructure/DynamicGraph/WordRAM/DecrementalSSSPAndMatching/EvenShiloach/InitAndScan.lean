/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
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
  have hhi (off k : ℕ) (h1 : base + (12 * n + 1) ≤ off)
      (h2 : off + k ≤ base + (13 * n + 1) + 6 * mCap) :
      (fun i : Fin k => y.mem (off + i.val)) = fun i : Fin k => x.mem (off + i.val) :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h3 : esSrcOf n mCap base y = esSrcOf n mCap base x := hhi _ _ (by omega) (by omega)
  have h4 : esDstOf n mCap base y = esDstOf n mCap base x := hhi _ _ (by omega) (by omega)
  have h5 : esWtOf n mCap base y = esWtOf n mCap base x := hhi _ _ (by omega) (by omega)
  have h6 : esActOf n mCap base y = esActOf n mCap base x := hhi _ _ (by omega) (by omega)
  exact esGraph_of_views
    (memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inl (by omega)) (by omega))
    (hhi _ _ (by omega) (by omega)) h3 h4 (hhi _ _ (by omega) (by omega))
    (hhi _ _ (by omega) (by omega)) hG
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
  have hlo (off : ℕ) (h1 : base + (9 * n + 1) ≤ off) (h2 : off + n ≤ base + (13 * n + 1)) :
      (fun v : Fin n => y.mem (off + v.val)) = fun v : Fin n => x.mem (off + v.val) :=
    memSlice_eq fun a ha1 ha2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have hhi (off : ℕ) (h1 : base + (13 * n + 1) + 4 * mCap ≤ off)
      (h2 : off + mCap ≤ base + (13 * n + 1) + 6 * mCap) :
      (fun e : Fin mCap => y.mem (off + e.val)) = fun e : Fin mCap => x.mem (off + e.val) :=
    memSlice_eq fun a ha1 ha2 => hmem a (Or.inr ⟨by omega, by omega⟩)
  have hsz : (y.comap fFib).regs FibonacciHeap.szReg = (x.comap fFib).regs FibonacciHeap.szReg :=
    hfr FibonacciHeap.szReg (by decide)
  have hpf := FibonacciHeap.potential_supported (x := x.comap fFib) (x' := y.comap fFib) hfr
  have hd : esDistOf n base y = esDistOf n base x := hlo _ (by omega) (by omega)
  have hih : esInHeadOf n base y = esInHeadOf n base x := hlo _ (by omega) (by omega)
  have hic : esInCurOf n base y = esInCurOf n base x := hlo _ (by omega) (by omega)
  have hoh : esOutHeadOf n base y = esOutHeadOf n base x := hlo _ (by omega) (by omega)
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x := hhi _ (by omega) (by omega)
  have hon : esOutNextOf n mCap base y = esOutNextOf n mCap base x := hhi _ (by omega) (by omega)
  simp only [evenShiloachPotential, hl, hsz, hpf, hd, hih, hic, hoh, hin, hon]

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
    ESBaseRegs n mCap capD source base y := by
  cases h
  constructor <;> exact (hreg _ (by decide) (by decide)).trans ‹_›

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
  | increaseWeight eid w' =>
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
    cases hopt : s.edges eid with
    | none => simp [hopt] at hv
    | some arc =>
      simp only [hopt] at hv
      split_ifs <;> exact hVal.of_le (by omega)
  | _ =>
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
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
  wram_exec * [esInitSetup]
  · have hfib_bnd : ((((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
        fibFrontier base).comap fFib).Bounded w :=
      (by wram_bounded <;> wram_omega : Data.Bounded w _).comap fFib
    obtain ⟨x₃, hfib_exec, hfib_fr, hfib_rep, hfib_pot, hfib_mod, hfib_regs⟩ :=
      (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib).initFresh_rename fFib_injective
        hfib_bnd (by regs_frame)
        (fun j => by
          fin_cases j
          change ((((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
            fibFrontier base).regs fibN) = n
          regs_frame)
        (fun a ha => hz a (esOwns_fib ha))
    refine WP.of_execWithin hfib_exec ?_
    have hr_es (i : Fin rES) (hi : 42 ≤ i.val) :
        x₃.regs i = (((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
          fibFrontier base).regs i :=
      hfib_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j hi hj
    have hfib_fr' : x₃.regs fibFrontier = base + (9 * n + 1) := hfib_fr
    wram_exec *
    · intro hby
      have hy_mem_es (a : ℕ) (h1 : base + (9 * n + 1) ≤ a)
          (h2 : a < base + evenShiloachSpace n mCap) : x₃.mem a = 0 := by
        rw [esMem_eq_of_fib hfib_mod h1]
        exact hz a (by
          simp only [Block.mem_footprint, Block.Owns]
          omega)
      refine ⟨by simp [SubroutineBase.initTime], by regs_frame, ?_,
        by
          unfold evenShiloachPotential
          wram_simp [hr_es esLocked (by decide)],
        esModifies_fib hfib_mod⟩
      refine ⟨hby, rfl, rfl, ?_,
        fibInv_of_es_mem_regs (x := x₃) hby
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfib_rep,
        by
          simp only [DecrementalSSSPState.empty, Bool.false_eq_true, ↓reduceIte]
          regs_frame,
        ∅, (fun _ => []), (fun _ => []), ?_,
        fun _ => ⟨by simp, (FibonacciHeap.potential_supported fun j _ => by
          simp (disch := decide) only [Data.comap, Function.comp_apply, set_regs_fFib]).trans
          (Nat.le_zero.mp hfib_pot)⟩,
        by simp [DecrementalSSSPState.empty]⟩
      · constructor
        all_goals wram_simp *
        all_goals omega
      · refine ⟨?_, ?_, by simp, by simp, by simp, ?_⟩
        · intro v
          simp only [esInHeadOf, Data.set_mem]
          rw [hy_mem_es _ (by omega) (by wram_omega)]
          exact .nil
        · intro v
          simp only [esOutHeadOf, Data.set_mem]
          rw [hy_mem_es _ (by omega) (by wram_omega)]
          exact .nil
        · intro e
          simp only [DecrementalSSSPState.empty, esActOf, Data.set_mem]
          exact hy_mem_es _ (by omega) (by wram_omega)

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
  have hmem_upd : ∀ {lists : Fin n → List (Fin mCap)} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      ∀ z e, e ∈ Function.update lists w₀ (eid :: lists w₀) z ↔
        e ∈ insert eid loaded ∧ Function.update endp eid w₀.val e = z.val := by
    intro lists endp w₀ hmem z e
    by_cases hzw : z = w₀ <;> by_cases hee : e = eid <;> subst_vars
    · simp
    · simp [hee, hmem]
    · simp only [Function.update_of_ne hzw, Function.update_self, Finset.mem_insert, true_or,
        true_and]
      exact ⟨fun h => absurd ((hmem z e).mp h).left hfresh, fun h => absurd (Fin.ext h.symm) hzw⟩
    · simp [Function.update_of_ne hzw, hee, hmem]
  have hind_upd : ∀ {lists : Fin n → List (Fin mCap)} {hd hd' : Fin n → ℕ}
      {nxt nxt' : Fin mCap → ℕ} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z, IndList nxt (hd z) (lists z)) →
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      hd' = Function.update hd w₀ (eid.val + 1) →
      nxt' = Function.update nxt eid (hd w₀) →
      ∀ z, IndList nxt' (hd' z) (Function.update lists w₀ (eid :: lists w₀) z) := by
    intro lists hd hd' nxt nxt' endp w₀ hind hmem hhd hnxt z
    rw [hnxt, hhd]
    by_cases hzw : z = w₀
    · subst hzw
      simpa using (hind z).prepend (fun hm => hfresh ((hmem z eid).mp hm).left)
    · simp only [Function.update_of_ne hzw]
      exact (hind z).congr_next fun e' he' =>
        Function.update_of_ne (fun h => hfresh (by
          rw [← h]
          exact ((hmem z e').mp he').left)) _ _
  refine ⟨hind_upd hG.in_ind hG.in_mem hinh_upd hinn_upd,
    hind_upd hG.out_ind hG.out_mem houth_upd houtn_upd,
    hdst_upd ▸ hmem_upd hG.in_mem, hsrc_upd ▸ hmem_upd hG.out_mem, ?_, ?_⟩
  · intro e he
    rw [hsrc_upd, hdst_upd, hwt_upd]
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [u.isLt, v.isLt, hwt_pos, hwt_le]
    · have hne : e ≠ eid := fun h => hfresh (h ▸ he')
      simp only [Function.update_of_ne hne]
      exact hG.loaded_bounds e he'
  · intro e
    rw [hact_upd, hsrc_upd, hdst_upd, hwt_upd]
    by_cases hee : e = eid
    · subst hee
      simp
    · simp only [Function.update_of_ne hee]
      have hm := hG.edges_match e
      cases hopt : s.edges e <;> simp only [hopt] at hm ⊢
      · exact hm
      · exact ⟨Finset.mem_insert_of_mem hm.left, hm.right⟩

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
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec * [esLoadEdgeCode]
  · intro hy_bnd
    refine ⟨le_rfl, ⟨hy_bnd, hsrc_s, hD_s,
      esBaseRegs_of_eq hbr (fun i hi1 hi2 => by wram_simp),
      fibInv_of_es_mem_regs (x := x) hy_bnd
        (fun j _ => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
        (fun a ha => by
          simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
          wram_simp) hfib,
      by regs_frame, insert eid loaded,
      Function.update inLists v (eid :: inLists v), Function.update outLists u (eid :: outLists u),
      ?_, fun _ => ⟨fun e he => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp
          · have hne : e ≠ eid := fun h => he_not_loaded (h ▸ he')
            simpa [Function.update_of_ne hne] using (hU hlock_s).left e he',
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
    refine hG.loadEdge he_not_loaded hwt_pos hwt_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      exact Function.eq_update_iff.mpr ⟨by
        wram_simp [esSrcOf, esDstOf, esWtOf, esActOf, esInHeadOf, esInNextOf, esOutHeadOf,
          esOutNextOf], fun i hi => by
        have := Fin.val_ne_of_ne hi
        wram_simp [esSrcOf, esDstOf, esWtOf, esActOf, esInHeadOf, esInNextOf, esOutHeadOf,
          esOutNextOf]⟩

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
    {x z y : Data rES} {x₀ : Fin n} {suf₀ pre' rest : List (Fin mCap)} {e : Fin mCap} {t : ℕ}
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (ht7_pos : 0 < z.regs esT7) (hsp' : inLists x₀ = pre' ++ e :: rest) (hne_e : e ∉ rest)
    (hind_rest : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest)
    (hcur_eq : z.regs esT3 = e.val + 1) (hlen' : (e :: rest).length ≤ suf₀.length)
    (hpre' : ∀ e' ∈ pre', ∀ arc : WeightedArc n, s.edges e' = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight)
    (ht : t ≤ 28) (hby : y.Bounded w) (hbr : ESBaseRegs n mCap capD source base y)
    (hlock : y.regs esLocked = x.regs esLocked) (ht0 : y.regs esT0 = x₀.val)
    (ht2 : y.regs esT2 = esDistOf n base x x₀) (ht3 : y.regs esT3 = esInNextOf n mCap base z e)
    (hfib : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem_y : ∀ a, a ≠ base + (11 * n + 1) + x₀.val → y.mem a = x.mem a)
    (hcur_y : esInCurOf n base y x₀ = esInNextOf n mCap base z e)
    (ht7_iff : y.regs esT7 = if 0 < esInNextOf n mCap base z e then 1 else 0)
    (he_strict : ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight) :
    ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y ∧
      t + 2 + esScanPot n mCap base x₀ y ≤ esScanPot n mCap base x₀ z := by
  have hdist_z : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
  have hinn_y : esInNextOf n mCap base y = esInNextOf n mCap base z :=
    memSlice_eq fun a ha1 _ => (hmem_y a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hdist_y : esDistOf n base y = esDistOf n base z :=
    memSlice_eq fun a _ ha2 => (hmem_y a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hind_y : IndList (esInNextOf n mCap base y) (esInCurOf n base y x₀) rest := by
    rw [hinn_y, hcur_y]
    exact hind_rest
  have hwalk_z : (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length =
      rest.length + 1 := by
    have hcons : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) :=
      hI.t3.symm.trans hcur_eq ▸ .cons hne_e hind_rest
    simp [hcons.walkList_mCap]
  refine ⟨⟨hby, hbr, hlock, ht0, ht2, ht3.trans hcur_y.symm, hfib, hmem_y, pre' ++ [e], rest,
    by simp [hsp'], hind_y,
    by
      simp only [List.length_cons] at hlen'
      omega,
    fun e' he' arc' hopt' => by
      rw [hdist_y]
      rcases List.mem_append.mp he' with h1 | h2
      · exact hpre' e' h1 arc' hopt'
      · rw [List.mem_singleton.mp h2] at hopt'
        rw [hdist_z]
        exact he_strict arc' hopt',
    fun h7 => by
      have hnxt0 : esInNextOf n mCap base z e = 0 := by
        rw [ht7_iff] at h7
        split_ifs at h7
        omega
      rw [hnxt0] at hind_rest
      cases hind_rest
      exact Or.inl ⟨ht3.trans hnxt0, rfl⟩,
    fun h7 => by
      rw [ht7_iff] at h7
      rw [ht3]
      split_ifs at h7 <;> omega⟩, ?_⟩
  simp only [esScanPot, hwalk_z, hind_y.walkList_mCap, esInCredit, ht7_iff]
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
  have ht7_pos : 0 < z.regs esT7 := by simpa [Cond.holds_lt, hI.br.regs_zeroP] using hc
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
    have ⟨hcv, hne_e, hind_rest⟩ := hind'.cons_inv
    have hcur_eq : z.regs esT3 = e.val + 1 := hI.t3.trans hcv
    have hm_e := hG.edges_match e
    suffices hwp : WP w esScanBody z fun y' T' =>
        ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
        T' + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
      obtain ⟨y', T', h1, h2, h3⟩ := hwp
      exact ⟨y', T', h1, h2, h3⟩
    refine WP.bounded hI.bnd ?_
    cases hopt : s.edges e with
    | none =>
      rw [hopt] at hm_e
      have hact0 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 0 :=
        (congrFun hact_z e).trans hm_e
      wram_exec * [esScanBody, hcur_eq, hact0]
      all_goals
        intro hby
        exact esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre' (by omega) hby
          (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp)) (by regs_frame) (by regs_frame)
          (by regs_frame) (by wram_simp [esInNextOf])
          (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
          (fun a ha => by wram_simp [hI.mem_ne a ha])
          (by wram_simp [esInCurOf, esInNextOf])
          (by wram_simp [esInNextOf, *])
          (fun _ h => by simp [hopt] at h)
    | some arc =>
      rw [hopt] at hm_e
      obtain ⟨he_loaded, hact1_x, hsrc_eq_x, _, hwt_eq_x⟩ := hm_e
      obtain ⟨_, _, _, hwt_le⟩ := hG.loaded_bounds e he_loaded
      have hdist_z : esDistOf n base z = esDistOf n base x :=
        memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
      have hact1 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 :=
        (congrFun hact_z e).trans hact1_x
      have hsrc_e : z.mem (base + (13 * n + 1) + e.val) = arc.src.val :=
        (hI.mem_ne _ (by omega)).trans hsrc_eq_x
      have hwt_e : z.mem (base + (13 * n + 1) + 2 * mCap + e.val) = arc.weight :=
        (hI.mem_ne _ (by omega)).trans hwt_eq_x
      have hdu_eq : z.mem (base + (9 * n + 1) + arc.src.val) = esDistOf n base x arc.src :=
        congrFun hdist_z arc.src
      have hdu_le := hdist_le arc.src
      by_cases hlt_cand : esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight
      · wram_exec * [esScanBody, hcur_eq, hact1, hsrc_e, hwt_e, hdu_eq, hlt_cand]
        all_goals
          intro hby
          exact esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre' (by omega) hby
            (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp)) (by regs_frame) (by regs_frame)
            (by regs_frame) (by wram_simp [esInNextOf])
            (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
            (fun a ha => by wram_simp [hI.mem_ne a ha])
            (by wram_simp [esInCurOf, esInNextOf])
            (by wram_simp [esInNextOf, *])
            (fun a ha => by
              rw [hopt, Option.some.injEq] at ha
              subst ha
              exact hlt_cand)
      · wram_exec * [esScanBody, hcur_eq, hact1, hsrc_e, hwt_e, hdu_eq, hlt_cand]
        · intro hby
          have hind_z : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) :=
            hcv ▸ .cons hne_e hind_rest
          refine ⟨⟨hby, esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp),
            by regs_frame, by regs_frame, by regs_frame, by wram_simp [hI.t3, esInCurOf],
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
              omega⟩, ?_⟩
          unfold esScanPot esInNextOf esInCurOf
          wram_simp
          split_ifs
          omega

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
  have hinit : ∃ x₁, ExecWithin w (ram_exact[ esT1 ← esInCurBase + esT0; esT3 ← *esT1;
      if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ]]) x x₁ 5 ∧
      x₁.mem = x.mem ∧ ESScanInv n mCap capD w base source s inLists x x₀ suf x₁ := by
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec *
    · intro hbx₁
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by regs_frame, by regs_frame, by regs_frame, by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun h7 => by
          wram_simp at h7,
        fun _ => by
          wram_simp
          omega⟩
    · intro hbx₁
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by regs_frame, by regs_frame, by regs_frame, by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun _ => by
          have hcur0 : esInCurOf n base x x₀ = 0 := by
            change x.mem (base + (11 * n + 1) + x₀.val) = 0
            omega
          rw [hcur0] at hsuf_ind
          cases hsuf_ind
          exact Or.inl ⟨by
            wram_simp
            exact hcur0, rfl⟩,
        fun h7 => by
          wram_simp at h7
          exact absurd rfl h7⟩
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
    have h1 : IndList (esInNextOf n mCap base x₁) (esInCurOf n base x₁ x₀) suf := by
      rw [esInNextOf_eq_of_mem (fun a _ => congrFun hx₁_mem a),
        esInCurOf_eq_of_mem (fun a _ => congrFun hx₁_mem a)]
      exact hsuf_ind
    simp only [esScanPot, h1.walkList_mCap]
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
