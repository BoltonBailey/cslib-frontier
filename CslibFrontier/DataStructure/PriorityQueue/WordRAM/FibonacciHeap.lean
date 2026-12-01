/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.BasicOps
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.Cut
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.Consolidate
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.Decode
import CslibFrontier.Tactic.WramOmega

/-!
# Static-array Word-RAM Fibonacci heap

This file assembles the standalone static-array Word-RAM Fibonacci heap
[Fredman and Tarjan][FredmanTarjan1987] [Cormen et al., Chapter 19][CLRS2009] over
`Cslib.WordRAM.Basis.exact` (and lifted to `Basis.standard`) for both:

* the fixed-vertex priority queue `Cslib.DataStructure.PriorityQueue.indexedMinPQSpec` (used by
  graph
  algorithms such as Dijkstra's algorithm), in `9 * n + 1` words at `[base, base + 9 * n + 1)`; and
* the relational key–value priority queue with handles
  `Cslib.DataStructure.PriorityQueue.minPQSpec` (where
  `insert u v` allocates and returns a handle `h : Fin n_max`), in `11 * n_max + 1` words at
  `[base, base + 11 * n_max + 1)` under the `FibonacciHeap.MinPQ` namespace (`MinPQ.impl`,
  `MinPQ.dynamicProgram`, `MinPQ.certificate`, `MinPQ.amortized`).

Over capacity `n` (`n_max`) with concrete integer potential
`potential x = 80 * (numRoots + 2 * numMarked)` (`initPotential = 0`,
[Fredman and Tarjan][FredmanTarjan1987], Section 2, p. 604 (the potential defined before Theorem 1);
[Cormen et al.][CLRS2009], Section 19.1, eq. (19.1)):

* `initFresh` initializes an empty heap on zeroed memory in `O(1)` instructions;
* `initClear` initializes an empty heap on arbitrary dirty `w`-bit memory in `O(n + 1)`
  instructions;
* `isEmpty` and `getKey` / `get` run in `O(1)` worst-case time;
* `insert` and `decreaseKey` (with cascading cuts) run in `O(1)` amortized time;
* `extractMin` (with degree-table consolidation) runs in `O(log |s| + 1)` amortized time where
  `|s|` is the current number of stored elements (`(IndexedMinPQ.dom s).card` or `MinPQ.size s`).

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.impl`: `StateTransitionImpl` certificate
  over `Basis.exact` for `indexedMinPQSpec`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.pkg`, `pkgStd`: `PQPackage` bundles over
  `Basis.exact` and `Basis.standard` for plug-and-play graph algorithms (such as Dijkstra).
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.impl`,
  `MinPQ.dynamicProgram`, `MinPQ.certificate`, `MinPQ.run_client_exact_fresh`,
  `MinPQ.run_client_exact_reusable`: `StateTransitionImpl` and flat-program implementations of the
  key–value Fibonacci heap with handles (`Cslib.DataStructure.PriorityQueue.minPQSpec`).

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.amortized`, `run_client_amortized`:
  standalone `Amortized` certificate and adaptive-client bound over `Basis.standard`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.run_ops_exact_fresh`,
  `run_ops_exact_reusable`: standalone end-to-end `Basis.exact` flat-program execution theorems
  (instantiating `PQCode.run_ops_exact`) bounding initialization by `t_init + 1 ≤ 421`
  (`code.initFreshProg` on zeroed memory) or `t_init + 1 ≤ 421 * (n + 1)` (`code.initClearProg` on
  arbitrary memory) and total operation instructions for `m_q` queries, `m_ins` insertions,
  `m_dec` key decreases, and `m_ext` minimum extractions by
  `t_ops ≤ 421 * (m_q + m_ins + m_dec + m_ext * (Nat.log 2 n + 1))`.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987], Section 2, Lemma 1, Corollary 1, and Theorem 1 (p. 604).
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 19.1, eq. (19.1), and Sections 19.2–19.4.
-/

@[expose] public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue

/-! ## Unified dispatcher -/

/-- Unified dispatcher `dispatchCode` implements all five `IndexedMinPQ` operations within
`charge n s o` amortized instructions over `Basis.exact`. -/
theorem dispatchCode_exec {n K_max w base : ℕ} {s : IndexedMinPQ.State n} {x : Data rFib}
    (o : IndexedMinPQ.Op n) (hinv : FibInv n K_max w base s x)
    (hval : (indexedMinPQSpec n K_max).valid s o) (harg : code.argMatch o x.regs) :
    ∃ y m, Exec w dispatchCode x y m ∧
      code.decode (n := n) (K_max := K_max) o y.regs =
        some ((indexedMinPQSpec n K_max).stepFn s o).2 ∧
      FibInv n K_max w base ((indexedMinPQSpec n K_max).stepFn s o).1 y ∧
      Modifies (Block.mk base (space n)).footprint x.mem y.mem ∧
      m + potential y ≤ charge n s o + potential x := by
  have hcond (r : Fin rFib) : (Cond.eq r zeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hinv.2.1.regs_zeroP]
  cases o with
  | isEmpty =>
    obtain ⟨ht2, ht1, ht0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hinv_y, hmod, hpot⟩ := isEmptyCode_exec hinv
    refine ⟨y, m + 1 + 1 + 1,
      Exec.branch_pos ((hcond tag2).2 ht2)
        (Exec.branch_pos ((hcond tag1).2 ht1) (Exec.branch_pos ((hcond tag0).2 ht0) he)),
      hdec, hinv_y, hmod, ?_⟩
    simp only [charge, tEmpty]
    omega
  | getKey v =>
    obtain ⟨ht2, ht1, ht0, hv_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hinv_y, hmod, hpot⟩ := getKeyCode_exec v hinv hv_reg
    refine ⟨y, m + 2 + 1 + 1,
      Exec.branch_pos ((hcond tag2).2 ht2)
        (Exec.branch_pos ((hcond tag1).2 ht1) (Exec.branch_neg (mt (hcond tag0).1 ht0) he)),
      hdec, hinv_y, hmod, ?_⟩
    simp only [charge, tGet]
    omega
  | insert v k =>
    obtain ⟨ht2, ht1, ht0, hv_reg, hk_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      insertCode_exec v k hinv hval hv_reg hk_reg
    refine ⟨y, m + 1 + 2 + 1,
      Exec.branch_pos ((hcond tag2).2 ht2)
        (Exec.branch_neg (mt (hcond tag1).1 ht1) (Exec.branch_pos ((hcond tag0).2 ht0) he)),
      rfl, hinv_y, hmod, ?_⟩
    simp only [charge, tIns]
    omega
  | decreaseKey v k =>
    obtain ⟨ht2, ht1, ht0, hv_reg, hk_reg⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      decreaseKeyCode_exec v k hinv hval hv_reg hk_reg
    refine ⟨y, m + 2 + 2 + 1,
      Exec.branch_pos ((hcond tag2).2 ht2)
        (Exec.branch_neg (mt (hcond tag1).1 ht1) (Exec.branch_neg (mt (hcond tag0).1 ht0) he)),
      rfl, hinv_y, hmod, ?_⟩
    simp only [charge, tDec]
    omega
  | extractMin =>
    obtain ⟨y, t, ⟨m, hm, he⟩, hdec, hinv_y, hmod, hpot⟩ := extractMinCode_exec hinv
    refine ⟨y, m + 2, Exec.branch_neg (mt (hcond tag2).1 harg) he, hdec, hinv_y, hmod, ?_⟩
    simp only [charge, tExt]
    omega

/-! ## `WordRAM.StateTransitionImpl` certificate and `PQPackage` bundles -/

/-- Unified standalone and inline-subroutine specification/resource certificate for `FibonacciHeap`
over `Basis.exact`. -/
abbrev impl {n K_max w base : ℕ} (hS : Fits w (base + space n)) (hK : Fits w K_max) :
    WordRAM.StateTransitionImpl code.toSubroutineCode (indexedMinPQSpec n K_max) w base ![n]
      (IndexedMinPQ.empty n) :=
  WordRAM.StateTransitionImpl.ofFn
    (space := space n)
    (spanTime := 12)
    (setupTime := 14)
    (initPotential := 0)
    (charge := charge n)
    (rep := FibInv n K_max w base)
    (potential := potential)
    (encode := code.encode)
    (argMatch := code.argMatch)
    (decode := code.decode)
    (bounded := fun h => h.1)
    (arguments_fit := fun o hv i _ => code.arguments_fit (space_lower n) hS hK o hv i)
    (encode_matches := code.encode_matches)
    (rep_supported := FibInv.supported)
    (potential_supported := fun hreg _ _ => potential_supported hreg)
    (clear_nodup := by decide)
    (params_not_clear := by decide)
    (incCur_eval := incCur_eval)
    (span_exec := allocSpan_exec hS)
    (setup_exec := initSetup_exec)
    (step_exec := dispatchCode_exec)

/-- Parametric `PQPackage .exact rFib` bundle for plug-and-play graph algorithms over
`Basis.exact`. -/
def pkg : PQPackage .exact rFib where
  code := code
  space := space
  space_lower := space_lower
  initTime := tInit
  emptyTime := tEmpty
  getTime := tGet
  insertTime := tIns
  decreaseTime := tDec
  extractTime := tExt
  cert hS hK := impl hS hK
  rep_unique _ _ := fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => h₁.unique h₂
  cert_space _ _ := rfl
  cert_initTime _ _ := le_rfl
  cert_initPotential _ _ := rfl
  cert_argMatch _ _ := rfl
  cert_decode _ _ := rfl
  charge_isEmpty _ _ _ := le_rfl
  charge_getKey _ _ _ _ := le_rfl
  charge_insert _ _ _ _ _ := le_rfl
  charge_decreaseKey _ _ _ _ _ := le_rfl
  charge_extractMin _ _ s := charge_extractMin_le_tExt _ s

/-- Parametric `PQPackage .standard rFib` bundle lifted to `Basis.standard`. -/
abbrev pkgStd : PQPackage .standard rFib := pkg.toStandard

/-! ## Standalone `Basis.standard` `DynamicProgram` and `Amortized` implementations -/

/-- Native conversion normalizes the presence flag and copies lookup keys to the canonical
payload slot. Its eight-instruction allowance is charged on every standalone call. -/
def resultRecoding {n K_max w base : ℕ} (hS : Fits w (base + space n)) (hK : Fits w K_max) :
    NativeResultRecoding (indexedMinPQSpec n K_max).Result .standard rFib w
      (impl hS hK).toStandard.decode (impl hS hK).toStandard.rep
      (impl hS hK).toStandard.potential :=
  code.toStandard.nativeResultRecoding (impl hS hK).toStandard zeroP
    (hS.of_le (by unfold space; lia)) (fun ⟨_, hregs, _⟩ => hregs.regs_zeroP)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl

/-- The source body preserves the opcode bits consumed by native result conversion. -/
theorem resultRecoding_ready {n K_max w base : ℕ}
    (hS : Fits w (base + space n)) (hK : Fits w K_max)
    {s x o y m} (_hr : (impl hS hK).toStandard.rep s x)
    (_hv : (indexedMinPQSpec n K_max).valid s o)
    (harg : (impl hS hK).toStandard.argMatch o x.regs)
    (he : Exec w code.toStandard.code x y m) : (resultRecoding hS hK).ready o y := by
  change code.argMatch o x.regs at harg
  have h2 : y.regs tag2 = x.regs tag2 := he.regs_eq (by decide)
  have h1 : y.regs tag1 = x.regs tag1 := he.regs_eq (by decide)
  have h0 : y.regs tag0 = x.regs tag0 := he.regs_eq (by decide)
  change code.toStandard.nativeResultReady o y
  cases o <;>
    simp_all only [PQCode.nativeResultReady, PQCode.argMatch, PQCode.toStandard,
      PQCode.mapSimulates, code] <;> tauto

/-- Standalone `DynamicProgram` implementation of `FibonacciHeap` over `Basis.standard`. -/
def dynamicProgram {n K_max w base : ℕ} (hS : Fits w (base + space n)) (hK : Fits w K_max) :
    DynamicProgram (indexedMinPQSpec n K_max) rFib :=
  (impl (n := n) (K_max := K_max) hS hK).toStandard.toDynamicProgram (resultRecoding hS hK)

/-- Standalone `DynamicCertificate` for `FibonacciHeap` over `Basis.standard`. -/
def certificate {n K_max w base : ℕ} (hS : Fits w (base + space n)) (hK : Fits w K_max) :
    DynamicCertificate (dynamicProgram hS hK) w :=
  (impl hS hK).toStandard.toCertificate (resultRecoding hS hK) (resultRecoding_ready hS hK)

/-- Standalone `Amortized` certificate for `FibonacciHeap` over `Basis.standard`, charging
eight conversion instructions and one trailing `halt` per operation. -/
theorem amortized {n K_max w base : ℕ} (hS : Fits w (base + space n)) (hK : Fits w K_max) :
    Amortized (certificate hS hK).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ x => potential x)
      (fun s o => charge n s o + 9) :=
  (impl hS hK).toStandard.toAmortized (resultRecoding hS hK) (resultRecoding_ready hS hK)

/-- Adaptive-client amortized execution bound for any admissible `IndexedMinPQ` client `p` over
`Basis.standard`. -/
theorem run_client_amortized {n K_max w base : ℕ} (hS : Fits w (base + space n))
    (hK : Fits w K_max) {α : Type*} (p : (indexedMinPQSpec n K_max).Client α)
    {s : IndexedMinPQ.State n} {x : Data rFib} (hr : FibInv n K_max w base s x)
    (hv : (indexedMinPQSpec n K_max).ValidHistory s
      ((indexedMinPQSpec n K_max).runClient s p).2.2) :
    ∃ y traces,
      Executes ((dynamicProgram hS hK).ExecOp w) p x
        ((indexedMinPQSpec n K_max).runClient s p).1 y traces ∧
      FibInv n K_max w base ((indexedMinPQSpec n K_max).runClient s p).2.1 y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces + potential y ≤
        (indexedMinPQSpec n K_max).totalCost (fun s o => charge n s o + 9) s
          ((indexedMinPQSpec n K_max).runClient s p).2.2 + potential x :=
  (impl hS hK).toStandard.run_client_amortized
    (resultRecoding hS hK) (resultRecoding_ready hS hK) p hr hv

/-! ## Standalone end-to-end `Basis.exact` flat-program operation-sequence theorems -/

private theorem totalCost_bound (n K_max : ℕ) (ops : List (IndexedMinPQ.Op n)) :
    (indexedMinPQSpec n K_max).totalCost (fun st o => charge n st o + 1)
      (IndexedMinPQ.empty n) ops ≤
    421 * (IndexedMinPQ.numQueries ops + IndexedMinPQ.numInserts ops +
      IndexedMinPQ.numDecreaseKeys ops +
      IndexedMinPQ.numExtractMins ops * (Nat.log 2 n + 1)) := by
  have h := IndexedMinPQ.totalCost_le (K_max := K_max) (fun st o => charge n st o + 1)
    (cQ := 421) (cI := 421) (cD := 421) (cE := 421 * (Nat.log 2 n + 1))
    (fun _ => by simp [charge, tEmpty])
    (fun _ _ => by simp [charge, tGet])
    (fun _ _ _ => by simp [charge, tIns])
    (fun _ _ _ => by simp [charge, tDec])
    (fun s => by have := charge_extractMin_le_tExt n s; simp only [tExt] at this; omega)
    (IndexedMinPQ.empty n) ops
  refine h.trans (le_of_eq ?_)
  rw [Nat.mul_assoc 421, Nat.mul_comm (Nat.log 2 n + 1)]
  simp only [Nat.mul_add]

/-- Standalone `Basis.exact` operation-sequence theorem with `O(1)` fresh initialization on zeroed
`[base, base + 9 * n + 1)`. -/
theorem run_ops_exact_fresh {n K_max w base : ℕ} (hS : Fits w (base + space n))
    (hK : Fits w K_max) {mem₀ : ℕ → ℕ} (hmem : ∀ a, Fits w (mem₀ a))
    (hzero : ∀ a ∈ (Block.mk base (space n)).footprint, mem₀ a = 0)
    (ops : List (IndexedMinPQ.Op n))
    (hv : (indexedMinPQSpec n K_max).ValidHistory (IndexedMinPQ.empty n) ops) :
    ∃ pc₀ x₀ t_init z t_ops,
      Runs w code.initFreshProg ⟨0, ⟨code.initRegs n base, mem₀⟩⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w code.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base (space n)).footprint mem₀ x₀.mem ∧
      code.RunsOps (K_max := K_max) (space n) w base (IndexedMinPQ.empty n) x₀ ops z t_ops ∧
      t_init + 1 ≤ 421 ∧
      t_ops ≤
        421 * (IndexedMinPQ.numQueries ops + IndexedMinPQ.numInserts ops +
          IndexedMinPQ.numDecreaseKeys ops +
          IndexedMinPQ.numExtractMins ops * (Nat.log 2 n + 1)) := by
  obtain ⟨pc₀, x₀, t_init, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, _, ht_init, ht_ops⟩ :=
    PQCode.run_ops_exact (impl (K_max := K_max) hS hK) (space_lower n) hS hK rfl rfl hmem
      (fun hx hfr hpar => (impl (K_max := K_max) hS hK).initFresh_exec hx hfr hpar hzero) ops hv
  exact ⟨pc₀, x₀, t_init, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops,
    by change t_init ≤ 26 at ht_init; omega,
    (Nat.le_add_right t_ops (potential z)).trans
      ((Nat.add_zero _ ▸ ht_ops).trans (totalCost_bound n K_max ops))⟩

/-- Standalone `Basis.exact` operation-sequence theorem with `O(n)` reusable initialization on
arbitrary `w`-bounded memory `mem₀`. -/
theorem run_ops_exact_reusable {n K_max w base : ℕ} (hS : Fits w (base + space n))
    (hK : Fits w K_max) {mem₀ : ℕ → ℕ} (hmem : ∀ a, Fits w (mem₀ a))
    (ops : List (IndexedMinPQ.Op n))
    (hv : (indexedMinPQSpec n K_max).ValidHistory (IndexedMinPQ.empty n) ops) :
    ∃ pc₀ x₀ t_init z t_ops,
      Runs w code.initClearProg ⟨0, ⟨code.initRegs n base, mem₀⟩⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w code.initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk base (space n)).footprint mem₀ x₀.mem ∧
      code.RunsOps (K_max := K_max) (space n) w base (IndexedMinPQ.empty n) x₀ ops z t_ops ∧
      t_init + 1 ≤ 421 * (n + 1) ∧
      t_ops ≤
        421 * (IndexedMinPQ.numQueries ops + IndexedMinPQ.numInserts ops +
          IndexedMinPQ.numDecreaseKeys ops +
          IndexedMinPQ.numExtractMins ops * (Nat.log 2 n + 1)) := by
  obtain ⟨pc₀, x₀, t_init, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops, _, ht_init, ht_ops⟩ :=
    PQCode.run_ops_exact (impl (K_max := K_max) hS hK) (space_lower n) hS hK rfl rfl hmem
      (impl (K_max := K_max) hS hK).initClear_exec ops hv
  exact ⟨pc₀, x₀, t_init, z, t_ops, hruns₀, hhalt₀, hmod₀, hruns_ops,
    by change t_init ≤ 26 + 4 * (9 * n + 1) + 6 at ht_init; omega,
    (Nat.le_add_right t_ops (potential z)).trans
      ((Nat.add_zero _ ▸ ht_ops).trans (totalCost_bound n K_max ops))⟩

end Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap
