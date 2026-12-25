/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowAdvice
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowWriter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceGates
import CslibFrontier.Tactic.CircuitBound

/-!
# Size bounds for the window record of a lane and the window tables

The local verifier writes the window record `FreeWindowParams` of each lane with
`WriteFreeWindow.code`, and reads the advice rows of a window from the two static tables
`windowGateTable` and `windowArgTable`. Its cost and its word size are bounded through linear
bounds on these objects, which this file proves.

The record of a lane is a shared prefix, four numbers, four advice lists and the query words.
When every number has at most `B` bits, its encoding and the steps of `WriteFreeWindow.code` are
linear in the lengths of the lists, with coefficients linear in `B`. The bounds are attained when
every number has exactly `B` bits and the lists have exactly the given lengths.

A row of a window table holds the weights of the two half-sorters at one level of the sorter of
the advice checker, counted in gates or in argument slots. A composition or a parallel node of the
augmented DAG weighs as much as its two parts together, so a row weighs at most the sorter. The
sorter and the event circuitry of the public clock lie side by side below the root, so a row and
the event circuitry together weigh at most the root. In gates, the root has the gates of
`augmentedGraphCircuit`; its argument slots and its outputs together are the consumers of that
circuit.

## Main results

* `eFreeWindowParamsBin_length_le`: the length of the window record.
* `writeFreeWindow_ticks_le`: the steps of `WriteFreeWindow.code`.
* `freeWindowConstPrefix_length_le`: the length of the prefix shared by all lanes.
* `windowTables_bounds`: the event circuitry of the public clock, alone or with a row of a
  window table, has at most as many gates as `augmentedGraphCircuit`, and with the outputs of
  the root at most as many argument slots as the circuit has consumers.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Encoding (encList encNat encNat_apply length_delimit)
open Turing.MultiTapeTM (encUnary_apply length_encList_le_mul)
open Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.Circuits.Boolean.DagNode (aritySumStep sizeStep)
open Cslib.Circuits.Boolean.Dag (cache_arity cache_size compChild? sortTraceChildren
  sortTraceChildren_path sortTraceTable)

/-! ### The window record of a lane -/

/-- **The window record.** If the shared prefix has at most `prefLen` bits, the four advice
lists have at most `m` entries in all, there are at most `qLen` query words, and every number of
the record outside the prefix has at most `B` bits, then the record has at most
`prefLen + 8 * B + 8 + (4 * B + 2) * m + (2 * B + 1) * qLen` bits. -/
theorem eFreeWindowParamsBin_length_le (win : FreeWindowParams) {prefLen B m qLen : ℕ}
    (hPref : (freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow win.adviceLen
      win.R win.sz win.wc).length ≤ prefLen)
    (hFirst : win.first.bits.length ≤ B) (hCount : win.count.bits.length ≤ B)
    (hBaseL : win.baseL.bits.length ≤ B) (hBaseG : win.baseG.bits.length ≤ B)
    (hLen : (win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG).length ≤ m)
    (hBits : ∀ v ∈ win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG, v.bits.length ≤ B)
    (hQ : win.querySlice.length ≤ qLen) (hQb : ∀ v ∈ win.querySlice, v.bits.length ≤ B) :
    (eFreeWindowParamsBin win).length ≤
      prefLen + 8 * B + 8 + (4 * B + 2) * m + (2 * B + 1) * qLen := by
  simp only [List.mem_append, or_imp, forall_and] at hBits
  obtain ⟨⟨⟨hAL, hVL⟩, hAG⟩, hVG⟩ := hBits
  have := length_encList_le_mul encNat le_rfl hAL
  have := length_encList_le_mul encNat le_rfl hVL
  have := length_encList_le_mul encNat le_rfl hAG
  have := length_encList_le_mul encNat le_rfl hVG
  have := length_encList_le_mul encNat hQ hQb
  simp only [List.length_append] at hLen
  rw [eFreeWindowParamsBin_eq]
  simp only [List.length_append, length_delimit, encNat_apply]
  nlinarith

/-- **The steps of the record writer.** Under the bounds of `eFreeWindowParamsBin_length_le`
on the lists and the bit lengths of the record, `WriteFreeWindow.code` runs in at most
`68 * dSub1 + 7 * prefLen + 32 * B + (12 * B + 11) * m + (8 * B + 12) * qLen + 443` steps for
`dSub1` table rows and a shared prefix of `prefLen` bits. -/
theorem writeFreeWindow_ticks_le (dSub1 prefLen : ℕ) (win : FreeWindowParams) {B m qLen : ℕ}
    (hFirst : win.first.bits.length ≤ B) (hCount : win.count.bits.length ≤ B)
    (hBaseL : win.baseL.bits.length ≤ B) (hBaseG : win.baseG.bits.length ≤ B)
    (hLen : (win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG).length ≤ m)
    (hBits : ∀ v ∈ win.addrsL ++ win.valsL ++ win.addrsG ++ win.valsG, v.bits.length ≤ B)
    (hQ : win.querySlice.length ≤ qLen) (hQb : ∀ v ∈ win.querySlice, v.bits.length ≤ B) :
    WriteFreeWindow.ticks dSub1 prefLen win ≤
      68 * dSub1 + 7 * prefLen + 32 * B + (12 * B + 11) * m + (8 * B + 12) * qLen + 443 := by
  have hA := (Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun v hv =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 12 (hBits v hv)) 11).trans
      (Nat.mul_le_mul_right _ hLen)
  have hQs := (Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun v hv =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 8 (hQb v hv)) 12).trans
      (Nat.mul_le_mul_right _ hQ)
  unfold WriteFreeWindow.ticks
  nlinarith

/-- **The shared prefix.** If `n`, `t`, `pc`, `adviceLen`, `R`, `sz` and the observed words of the
initial registers have at most `B` bits, then the prefix shared by all lanes has at most
`2 * w + 2 * wc + 12 * B + 9 + origStartRow.length * (4 * B + 2)` bits. -/
theorem freeWindowConstPrefix_length_le (w n t pc : ℕ) (origStartRow : List ℕ)
    (adviceLen R sz wc B : ℕ)
    (hn : n.bits.length ≤ B) (ht : t.bits.length ≤ B) (hpc : pc.bits.length ≤ B)
    (hAdv : adviceLen.bits.length ≤ B) (hR : R.bits.length ≤ B) (hSz : sz.bits.length ≤ B)
    (hRow : ∀ x ∈ origStartRow, x.bits.length ≤ B) :
    (freeWindowConstPrefix w n t pc origStartRow adviceLen R sz wc).length ≤
      2 * w + 2 * wc + 12 * B + 9 + origStartRow.length * (4 * B + 2) := by
  have hL := length_encList_le_mul encNat le_rfl hRow
  simp only [freeWindowConstPrefix, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate, encNat_apply]
  nlinarith only [hn, ht, hpc, hAdv, hR, hSz, hL]

/-! ### The window tables -/

/-- If every composition and every parallel node of `D` weighs at least as much as its two parts
under `f`, then each row of the table of `f` below `node` weighs at most `f node`. -/
private theorem sortTraceTable_sum_le {W S F : Type*} {D : Cslib.Circuits.Boolean.Dag W S F}
    {f : ℕ → ℕ}
    (hComp : ∀ {node : ℕ} {s a b}, D.nodes[node]? = some (.comp s a b) → f a + f b ≤ f node)
    (hPar : ∀ {node : ℕ} {s₁ s₂ l r}, D.nodes[node]? = some (.parallel s₁ s₂ l r) →
      f l + f r ≤ f node) :
    ∀ d node, ∀ q ∈ sortTraceTable D f d node, q.1 + q.2 ≤ f node
  | 0, _, _, hq | 1, _, _, hq => by simp [sortTraceTable] at hq
  | d + 2, node, q, hq => by
    cases hch : sortTraceChildren D node with
    | none => simp [sortTraceTable, hch] at hq
    | some lr =>
      obtain ⟨l, r⟩ := lr
      have hSum : f l + f r ≤ f node := by
        obtain ⟨i, j, k, hi, hj, hk, s₁, s₂, h⟩ := sortTraceChildren_path hch
        have step {a b : ℕ} (h : compChild? D Prod.snd a = some b) : f b ≤ f a := by
          unfold compChild? at h
          split at h
          · cases h
            exact (Nat.le_add_left ..).trans (hComp ‹_›)
          · cases h
        exact (hPar h).trans ((step hk).trans ((step hj).trans (step hi)))
      simp only [sortTraceTable, hch, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hSum
      · exact (sortTraceTable_sum_le hComp hPar (d + 1) l q hq).trans
          ((Nat.le_add_right ..).trans hSum)

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (dst : Fin 23)

/-- **The window tables.** On the empty slice of `augmentedDagSlice` for `advice`, node
`augmentedDagAdviceSubIdx t p - 3`, the event circuitry of the public clock, has at most as many
gates as `augmentedGraphCircuit`, and so has it together with the two entries of any row of
`windowGateTable`. Its argument slots, alone or with the two entries of any row of
`windowArgTable`, together with the outputs of the root are at most the consumers of the circuit,
which are the argument slots and the outputs of the root. -/
theorem windowTables_bounds (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits r (w + 1) n t) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit
    let orig := augmentedDagAdviceSubIdx t p - 3
    D0.cache.size orig ≤ C.size ∧
      D0.cache.arity orig + D0.cache.outputCount D0.root ≤ (PairSweep.orderedConsumers C).length ∧
      (∀ q ∈ windowGateTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
        D0.cache.size orig + (q.1 + q.2) ≤ C.size) ∧
      (∀ q ∈ windowArgTable emit addr sel cmp family alu w n t p s.pc dst advice.length,
        D0.cache.arity orig + (q.1 + q.2) + D0.cache.outputCount D0.root ≤
          (PairSweep.orderedConsumers C).length) := by
  intro D0 C orig
  obtain ⟨hSize, hArity⟩ := augmentedDagSlice_cache_root emit addr sel cmp family alu w n t p dst
    s advice hfit 0 [] []
  have hD := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 [] []).1.1
  obtain ⟨st, hst, -⟩ := augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p
    s.pc dst advice.length 0 [] []
  obtain ⟨hgo, hko⟩ := augmentedDagSlice_clock_trace emit addr sel cmp family alu w n t p s.pc dst
    hfit advice.length 0 [] [] st hst
  have hSt (f : ℕ → ℕ) (hComp : ∀ {node : ℕ} {s a b}, D0.nodes[node]? = some (.comp s a b) →
      f a + f b ≤ f node)
      (hPar : ∀ {node : ℕ} {s₁ s₂ l r}, D0.nodes[node]? = some (.parallel s₁ s₂ l r) →
        f l + f r ≤ f node) :
      ∀ q ∈ sortTraceTable D0 f (Nat.clog 2 (advice.length + t))
        ((sortTraceOfAtc D0 (augmentedDagAdviceSubIdx t p + 12 + 39 *
          Nat.clog 2 (advice.length + t))).getD 0), q.1 + q.2 ≤ f st := by
    rw [hst, Option.getD_some]
    exact sortTraceTable_sum_le hComp hPar _ st
  have hG := hSt D0.cache.size
    (fun h => by simp only [cache_size, D0.size_of_getElem? h fun _ => hD.lt h, sizeStep]; omega)
    (fun h => by simp only [cache_size, D0.size_of_getElem? h fun _ => hD.lt h, sizeStep]; omega)
  have hA := hSt D0.cache.arity
    (fun h => by
      simp only [cache_arity, D0.aritySum_of_getElem? h fun _ => hD.lt h, aritySumStep]; omega)
    (fun h => by
      simp only [cache_arity, D0.aritySum_of_getElem? h fun _ => hD.lt h, aritySumStep]; omega)
  dsimp only [D0, C, orig] at *
  exact ⟨by omega, by omega, fun q hq => by have := hG q hq; omega,
    fun q hq => by have := hA q hq; omega⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
