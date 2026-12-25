/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowAdvice
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagDescent
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateRun
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceGates
import CslibFrontier.Foundations.Data.List.FixedWidth

/-!
# The template literals of the augmented free input

`AugmentedFreeInput` evaluates one cell of the free input `freeDiagramInput` of
`augmentedFreeDiagram` from the window record of a lane. This file shows that band 5 of the
evaluator, the template literals of the checker and processor rows, gives `freeDiagramInput` at
every cell of the window.

A processor row holds the processor template. A checker row holds the checker header and then one
record of twelve cells per vertex: a one, the eight bits of the truth table `Kind.mask` of the
vertex's `circuitKind`, and its input and output pins where the exterior spec pins them. The truth
table of a gate is read from the gate-description oracle `augSliceGateDesc` on the gate slice of
the record; `augSliceGateDesc_eq_slice` shows that on that slice the oracle answers as on the DAG
of the whole advice, by `augmentedDagSlice_gateDesc_eq`. The gates that a window of `count`
literals reads lie in the `count + 1` gates from `vertBound` of its first literal, which is the
slice `windowGateRange` that the record holds.

## Main results

* `DagPolyTime.augSliceGateDesc_eq_slice`: on the gate slice of a window of gates, the sliced
  oracle returns the gate description of the DAG of the whole advice.
* `evalAugBand5_eq`: on the cells of the window in the literal band, `evalAugBand5` is
  `freeDiagramInput` of `augmentedFreeDiagram`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits.Boolean Jobs PublicCount

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- On any slice, `augSliceGateDesc` is `Dag.gateDesc` at the root of `augmentedDagSlice`: the
budgets of the bounded query suffice. -/
private theorem augSliceGateDesc_eq_gateDesc (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) (g : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    augSliceGateDesc emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals g =
      D.gateDesc D.cache D.nodes.length D.root g := by
  intro D
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p pc dst hfit adviceLen
    base addrs vals).1
  have hAll := buildAugmentedGraphRaw_allPreNodesOk hV.1 hV.2.1 (Dag.cache_valid _) rfl
  dsimp only [D, augSliceGateDesc]
  rw [gateDescBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) hV.2.2.1 (hAll _ hV.2.2.1).1]

/-- **The gate oracle on a gate slice.** Let the writer fit and `2 ≤ adviceLen + t`, as
`augmentedDagSlice_gateDesc_eq` needs. For a window `[gLo, gLo + cnt)` of gates of the root,
take the advice rows `adviceGateSliceRange` on the empty slice. Then at every gate `g` of the
window, `augSliceGateDesc` on those rows of `addrsFull` and `valsFull` is `Dag.gateDesc` at the
root of `augmentedDagSlice` on the whole lists. -/
theorem augSliceGateDesc_eq_slice (hfit : WriterFits r (w + 1) n t) (adviceLen : ℕ)
    (hlen : 2 ≤ adviceLen + t) (addrsFull valsFull : List ℕ) {gLo cnt g : ℕ} (hg₁ : gLo ≤ g)
    (hg₂ : g < gLo + cnt) :
    let D₀ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let range := adviceGateSliceRange D₀ D₀.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
      addrsFull valsFull
    augSliceGateDesc emit addr sel cmp family alu w n t p pc dst adviceLen range.1
        ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2) g =
      D.gateDesc D.cache D.nodes.length D.root g := by
  intro D₀ range D
  rw [augSliceGateDesc_eq_gateDesc emit addr sel cmp family alu w n t p pc dst hfit]
  exact (augmentedDagSlice_gateDesc_eq emit addr sel cmp family alu w n t p pc dst hfit adviceLen
    hlen addrsFull valsFull hg₁ hg₂ :)

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.PublicWiring RegisterTrace.Compiler.DagPolyTime
open RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.RowAdjacency
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Circuits.Arithmetic.ParseTable.NativeLocalJob (vertBound FreeWindowParams windowGateRange)

/-! ### The literal vertex bound -/

section VertBound

/-- `vertBound` grows by at most one per address. -/
private theorem vertBound_succ_le (litBase n headLen a : ℕ) (hh : 2 * (headLen + 1) ≤ n) :
    vertBound litBase n headLen a ≤ vertBound litBase n headLen (a + 1) ∧
      vertBound litBase n headLen (a + 1) ≤ vertBound litBase n headLen a + 1 := by
  unfold vertBound
  dsimp only
  by_cases ha : a < litBase
  · rw [show a + 1 - litBase = a - litBase by omega]
    exact ⟨le_rfl, Nat.le_succ _⟩
  rw [show a + 1 - litBase = a - litBase + 1 by omega]
  have hn : 0 < n := by omega
  generalize a - litBase = rel
  have sum := Nat.mod_add_div rel n
  by_cases same : rel % n + 1 < n
  · obtain ⟨div, mod⟩ : (rel + 1) / n = rel / n ∧ (rel + 1) % n = rel % n + 1 :=
      (Nat.div_mod_unique hn).mpr ⟨by omega, same⟩
    rw [div, mod]
    omega
  · have rem := Nat.mod_lt rel hn
    obtain ⟨div, mod⟩ : (rel + 1) / n = rel / n + 1 ∧ (rel + 1) % n = 0 :=
      (Nat.div_mod_unique hn).mpr ⟨by rw [Nat.mul_succ]; omega, hn⟩
    rw [div, mod, Nat.succ_mul]
    omega

/-- The literal cell `litBase + row * n + col` lies in row `row` and column `col`. -/
private theorem cell_div_mod (litBase n row col : ℕ) (hcol : col < n) :
    (litBase + row * n + col - litBase) / n = row ∧
      (litBase + row * n + col - litBase) % n = col :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by rw [Nat.mul_comm n row]; omega, hcol⟩

/-- At the literal cell `(row, col)` of a vertex record, `vertBound` is the vertex index. -/
private theorem vertBound_at_cell (litBase n headLen row col : ℕ)
    (hcol : col < n) (hloc : (col - headLen) / 12 < n / 24) :
    vertBound litBase n headLen (litBase + row * n + col) =
      row * (n / 24) + (col - headLen) / 12 := by
  unfold vertBound
  dsimp only
  obtain ⟨div, mod⟩ := cell_div_mod litBase n row col hcol
  rw [div, mod, Nat.min_eq_right hloc.le]

/-- The vertex bound of a cell `a` of the window `[first, first + count)` lies in the `count`
vertices from the vertex bound of `first`. -/
private theorem vertBound_mem_window (litBase n headLen first count a : ℕ)
    (hh : 2 * (headLen + 1) ≤ n)
    (hlo : first ≤ a) (hhi : a < first + count) :
    vertBound litBase n headLen first ≤ vertBound litBase n headLen a ∧
      vertBound litBase n headLen a < vertBound litBase n headLen first + count := by
  have hmono : Monotone (vertBound litBase n headLen) :=
    monotone_nat_of_le_succ fun i => (vertBound_succ_le litBase n headLen i hh).1
  have hadd : ∀ j, vertBound litBase n headLen (first + j) ≤
      vertBound litBase n headLen first + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      exact (vertBound_succ_le litBase n headLen (first + j) hh).2.trans (Nat.succ_le_succ ih)
  have := hadd (a - first)
  rw [Nat.add_sub_of_le hlo] at this
  exact ⟨hmono hlo, by omega⟩

end VertBound

/-! ### The literals of a checker row -/

section CheckerRow

/-- A slot word is its header, then its body, read with blank pins; the terminator and the
padding read as the out-of-range default `false`. -/
private theorem slotLiteral_getD {α : Type*} (header : List Bool) (body : List (Bool ⊕ α))
    (pad col : ℕ) :
    (((header.map Sum.inl ++ body ++ Sum.inl false :: List.replicate pad (Sum.inl false)).map
      (Sum.elim id fun _ => false))[col]?).getD false =
    if col < header.length then header.getD col false
    else ((body.map (Sum.elim id fun _ => false))[col - header.length]?).getD false := by
  have hhead : (header.map (Sum.inl : Bool → Bool ⊕ α)).map (Sum.elim id fun _ => false) =
      header := by simp [Function.comp_def]
  simp only [List.map_append, hhead, Sum.elim_inl, id_eq, List.map_replicate, List.append_assoc,
    ← List.replicate_succ, List.getElem?_append, List.length_map, List.getElem?_replicate,
    List.getD_eq_getElem?_getD]
  split_ifs with h₁ h₂ <;> try rfl
  · rw [List.getElem?_eq_none (by simpa using h₂)]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h₂)]

/-- Cell `f` of a vertex record of kind `k`, read with blank pins. -/
private theorem recordSlots_getElem? {α : Type*} (k : Kind) (q : Fin 3 → α) (f : ℕ)
    (hf : f < 12) :
    ((recordSlots k q).map (Sum.elim id fun _ => false))[f]? =
      some (if f = 0 then true else if f ≤ 8 then k.mask.testBit (f - 1) else false) := by
  simp only [recordSlots, List.map_cons, List.map_append, List.map_ofFn, Sum.elim_inl, id_eq,
    Function.comp_def, Sum.elim_inr]
  cases f with
  | zero => simp
  | succ f' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getElem?_cons_succ]
    by_cases h8 : f' + 1 ≤ 8
    · rw [ite_eq_left h8, List.getElem?_append_left (by simp; omega), List.getElem?_ofFn,
        dite_eq_left (by omega)]
      congr 1
      simpa using (Kind.mask_pin k ⟨f', by omega⟩).symm
    · rw [ite_eq_right h8, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        List.getElem?_ofFn, dite_eq_left (by omega)]

/-- Cell `off` of the records of `vs`, read with blank pins. -/
private theorem flatMap_recordSlots_getElem? {α : Type*} (vs : List (Kind × (Fin 3 → α)))
    (off : ℕ) :
    ((vs.flatMap fun v => recordSlots v.1 v.2).map (Sum.elim id fun _ => false))[off]? =
      if h : off / 12 < vs.length then
        some (if off % 12 = 0 then true
          else if off % 12 ≤ 8 then (vs[off / 12]'h).1.mask.testBit (off % 12 - 1) else false)
      else none := by
  rw [List.getElem?_map, Cslib.ForMathlib.List.getElem?_flatMap_of_forall_length_eq _ _ (m := 12)
    (fun _ _ => by simp [recordSlots])]
  split
  · rw [← List.getElem?_map]
    exact recordSlots_getElem? _ _ _ (Nat.mod_lt _ (by decide))
  · rfl

/-- A cell of a checker word, read with blank pins: the header, then the vertex records. -/
private theorem checkerSlots_literal_getElem? {α : Type*} (checker : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) (col : ℕ) :
    (((checkerSlots checker n vs).map (Sum.elim id fun _ => false))[col]?).getD false =
      let headLen := (delimit (eDesc checker)).length
      if col < headLen then (delimit (eDesc checker)).getD col false
      else
        let off := col - headLen
        if h : off / 12 < vs.length then
          if off % 12 = 0 then true
          else if off % 12 ≤ 8 then (vs[off / 12]'h).1.mask.testBit (off % 12 - 1)
          else false
        else false := by
  unfold checkerSlots
  dsimp only
  rw [slotLiteral_getD, flatMap_recordSlots_getElem?]
  split
  · rfl
  · split <;> rfl

/-- The truth table of a vertex of `C` by its position: inputs, gates, outputs, then links. The
input count and the wire count are given as `A = a` and `Wc = a + C.size + o`, in whatever form
the caller has them. -/
private theorem circuitKind_mask {a o : ℕ} (C : Circuit signature a o) (A Wc : ℕ) (hA : a = A)
    (hW : a + C.size + o = Wc) (v : Fin (checkerVertexCount C)) :
    (circuitKind C v).mask =
      if h₁ : v.val < A then Kind.copyOutput.mask
      else if h₂ : v.val < A + C.size then
        (Kind.gate (C.program.lines ⟨v.val - A, by omega⟩).op).mask
      else if v.val < Wc then Kind.copyBoundary.mask
      else Kind.junction.mask := by
  subst hA hW
  unfold circuitKind
  split_ifs <;> rfl

/-- The literal of a checker row of `C` at column `col`: the header, then for each vertex a one
and its truth table. -/
private theorem checkerLiteral_eq {a o : ℕ} (C : Circuit signature a o) (checker : Desc)
    (n row col : ℕ) (hrow : row < checkerWordCount C n) :
    checkerLiteral C checker n (row, col) =
      let headLen := (delimit (eDesc checker)).length
      if col < headLen then (delimit (eDesc checker)).getD col false
      else
        let off := col - headLen
        let v := row * (n / 24) + off / 12
        if h : off / 12 < n / 24 ∧ v < checkerVertexCount C then
          if off % 12 = 0 then true
          else if off % 12 ≤ 8 then (circuitKind C ⟨v, h.2⟩).mask.testBit (off % 12 - 1)
          else false
        else false := by
  unfold checkerLiteral checkerWords
  set recs := checkerRecords C
  have hrow' : row < (vertexBatches n recs).length := by
    rwa [vertexBatches_length, checkerRecords_length]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hrow',
    vertexBatches_getElem, Nat.mul_comm (n / 24) row]
  simp only [Option.map_some, Option.bind_some, checkerSlots_literal_getElem?]
  by_cases h1 : col < (delimit (eDesc checker)).length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set off := col - (delimit (eDesc checker)).length
    have hvalid : off / 12 < ((recs.drop (row * (n / 24))).take (n / 24)).length ↔
        off / 12 < n / 24 ∧ row * (n / 24) + off / 12 < checkerVertexCount C := by
      rw [List.length_take, List.length_drop, Nat.lt_min, Nat.lt_sub_iff_add_lt',
        checkerRecords_length]
    split
    next h =>
      rw [dite_eq_left (hvalid.mp h), List.getElem_take, List.getElem_drop]
      simp only [recs, checkerRecords, List.getElem_ofFn]
    next h => rw [dite_eq_right (mt hvalid.mpr h)]

end CheckerRow

/-! ### The pins of a checker row -/

section Pins

variable {a o R n : ℕ} (C : Circuit signature a o) (checker : Desc)

/-- A slot `q` is the cell `field` of the record of vertex `idx` exactly when the record
coordinates of `s` name that vertex and field. -/
private theorem slot_eq_iff_record (hcap : 0 < n / 24) (q s : LinkerWords.Slot R n)
    (idx field : ℕ) (hf : field < 12) (hr : q.1.val = idx / (n / 24))
    (hc : q.2.val = (delimit (eDesc checker)).length + 12 * (idx % (n / 24)) + field) :
    q = s ↔ (delimit (eDesc checker)).length ≤ s.2.val ∧
      (s.2.val - (delimit (eDesc checker)).length) / 12 < n / 24 ∧
      (s.2.val - (delimit (eDesc checker)).length) % 12 = field ∧
      s.1.val * (n / 24) + (s.2.val - (delimit (eDesc checker)).length) / 12 = idx := by
  set headLen := (delimit (eDesc checker)).length
  set cap := n / 24
  constructor
  · rintro rfl
    obtain ⟨hq, hrm⟩ : (q.2.val - headLen) / 12 = idx % cap ∧ (q.2.val - headLen) % 12 = field :=
      (Nat.div_mod_unique (by decide : 0 < 12)).mpr ⟨by omega, hf⟩
    refine ⟨by omega, hq.trans_lt (Nat.mod_lt idx hcap), hrm, ?_⟩
    rw [hr, hq, Nat.div_add_mod']
  · rintro ⟨hh, hl, hfe, hv⟩
    obtain ⟨hq, hrm⟩ : idx / cap = s.1.val ∧ idx % cap = (s.2.val - headLen) / 12 :=
      (Nat.div_mod_unique hcap).mpr ⟨by rw [← hv]; ac_rfl, hl⟩
    refine Prod.ext (Fin.ext (hr.trans hq)) (Fin.ext ?_)
    rw [hc, hrm, ← hfe, Nat.add_assoc, Nat.div_add_mod]
    exact Nat.add_sub_of_le hh

/-- The pin of a checker cell `s`: the input pin of the record field 9 of an input vertex, the
output pin of the record field 10 of an output vertex, and none elsewhere. -/
private theorem rectanglePin_eq (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R)
    (s : LinkerWords.Slot R n) :
    rectanglePin spec hn hh hR s =
      let headLen := (delimit (eDesc checker)).length
      let off := s.2.val - headLen
      let v := s.1.val * (n / 24) + off / 12
      if s.2.val < headLen then none
      else if h₁ : off / 12 < n / 24 ∧ off % 12 = 9 ∧ v < a then spec.input ⟨v, h₁.2.2⟩
      else if h₂ : off / 12 < n / 24 ∧ off % 12 = 10 ∧ a + C.size ≤ v ∧ v < a + C.size + o then
        spec.output ⟨v - (a + C.size), by omega⟩
      else none := by
  unfold rectanglePin
  dsimp only
  have hcap : 0 < n / 24 := by omega
  set input := rectangleInputCell C checker n R hn hh hR
  set output := rectangleOutputCell C checker n R hn hh hR
  have hin (i : Fin a) := slot_eq_iff_record checker hcap (input i) s i.val 9 (by decide) rfl rfl
  have hout (j : Fin o) := slot_eq_iff_record checker hcap (output j) s (a + C.size + j.val) 10
    (by decide) rfl rfl
  by_cases hIn : s ∈ Set.range input
  · obtain ⟨i, hi⟩ := hIn
    obtain ⟨hh', hl, hf, hv⟩ := (hin i).mp hi
    rw [ite_eq_right hh'.not_gt, dite_eq_left ⟨hl, hf, hv ▸ i.isLt⟩]
    conv_lhs => rw [← hi]
    rw [spec.pin_input _ input.injective]
    exact congrArg spec.input (Fin.ext hv.symm)
  by_cases hOut : s ∈ Set.range output
  · obtain ⟨j, hj⟩ := hOut
    obtain ⟨hh', hl, hf, hv⟩ := (hout j).mp hj
    rw [ite_eq_right hh'.not_gt, dite_eq_right (by omega),
      dite_eq_left ⟨hl, hf, by omega, by omega⟩]
    conv_lhs => rw [← hj]
    rw [spec.pin_output output.injective j fun i => rectangleInputCell_ne_outputCell hn hh hR i j]
    exact congrArg spec.output (Fin.ext (by dsimp only; omega))
  rw [spec.pin_of_not_mem _ hIn hOut]
  split_ifs with h h₁ h₂ <;> try rfl
  · exact (hIn ⟨⟨_, h₁.2.2⟩, (hin _).mpr ⟨le_of_not_gt h, h₁.1, h₁.2.1, rfl⟩⟩).elim
  · exact (hOut ⟨⟨_, (Nat.sub_lt_iff_lt_add' h₂.2.2.1).mpr h₂.2.2.2⟩,
      (hout _).mpr ⟨le_of_not_gt h, h₂.1, h₂.2.1, (Nat.add_sub_of_le h₂.2.2.1).symm⟩⟩).elim

/-- The literal of the cell `(row, col)` of a checker row of the pinned rectangle diagram: the
header, then for each vertex `v` a one, its truth table, its input pin and its output pin. The
input count and the wire count are given as `A = a` and `Wc = a + C.size + o`, and the pins of
`spec` as `pinIn` and `pinOut`. -/
private theorem pinnedLiteral_checkerRow {processor : Desc} {src count : ℕ}
    (spec : ExteriorSpec a o) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (pins : Fin (count * (n / 8)) → Fin o)
    (hpin : Function.Injective pins) (hcap : checkerWordCount C n + count ≤ R) (A Wc : ℕ)
    (hA : a = A) (hW : a + C.size + o = Wc) (pinIn pinOut : ℕ → Option Bool)
    (hIn : ∀ i : Fin a, spec.input i = pinIn i.val)
    (hOut : ∀ j : Fin o, spec.output j = pinOut j.val) (row col : ℕ)
    (hrow : row < checkerWordCount C n) (hcol : col < n) :
    ((pinnedDiagram (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap)
      (rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap))).literal
        (⟨row, by omega⟩, ⟨col, hcol⟩)).toNat =
      let headLen := (delimit (eDesc checker)).length
      if col < headLen then ((delimit (eDesc checker)).getD col false).toNat
      else
        let off := col - headLen
        let v := row * (n / 24) + off / 12
        if h : off / 12 < n / 24 ∧ v < checkerVertexCount C then
          if off % 12 = 0 then 1
          else if off % 12 ≤ 8 then ((circuitKind C ⟨v, h.2⟩).mask.testBit (off % 12 - 1)).toNat
          else if off % 12 = 9 then
            if v < A then ((pinIn v).getD false).toNat else 0
          else if off % 12 = 10 then
            if A + C.size ≤ v ∧ v < Wc then
              ((pinOut (v - (A + C.size))).getD false).toNat
            else 0
          else 0
        else 0 := by
  subst hA hW
  rw [pinnedDiagram_literal, rectanglePin_eq C checker spec]
  change (Option.getD _ (rectangleLiteral C checker processor (checkerWordCount C n)
    (⟨row, _⟩, ⟨col, hcol⟩))).toNat = _
  rw [rectangleLiteral, ite_eq_left hrow, checkerLiteral_eq C checker n row col hrow]
  dsimp only
  by_cases hH : col < (delimit (eDesc checker)).length
  · simp only [hH, ↓reduceIte, Option.getD_none]
  simp only [hH, ↓reduceIte]
  have hV : checkerVertexCount C = a + C.size + o + (orderedConsumers C).length := rfl
  split_ifs <;> first | rfl | omega | rw [hIn] | rw [hOut]

end Pins

/-! ### Band 5 -/

section Band5

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
  (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)

/-- The pinned rectangle diagram leaves the processor rows at their template literals. -/
private theorem pinnedDiagram_literal_processorRow {a o : ℕ} {C : Circuit signature a o}
    {checker processor : Desc} {src R count : ℕ} (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (pins : Fin (count * (n / 8)) → Fin o)
    (hpin : Function.Injective pins) (hcap : checkerWordCount C n + count ≤ R)
    (c : LinkerWords.Slot R n) (hc : checkerWordCount C n ≤ c.1.val) :
    (pinnedDiagram (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap)
      (rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap))).literal c =
      (((processorSlots processor n).map (Sum.elim id fun _ => false))[c.2.val]?).getD false := by
  have hpinNone : rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap) c = none := by
    apply ExteriorSpec.pin_of_not_mem
    · rintro ⟨x, hx⟩
      rw [← hx] at hc
      exact hc.not_gt (checkerBoundary C checker n (by omega) hh (.inl x)).1.isLt
    · rintro ⟨x, hx⟩
      rw [← hx] at hc
      exact hc.not_gt (checkerBoundary C checker n (by omega) hh (.inr x)).1.isLt
  rw [pinnedDiagram_literal, hpinNone, Option.getD_none]
  exact ite_eq_right (Nat.not_lt.mpr hc)

/-- The literal cell `(row, col)` of the free input of `augmentedFreeDiagram`: the processor
template in a processor row, and in a checker row the header, then for each vertex a one, its
truth table and its input and output pins, as `augmentedInputPin` and `augmentedOutputPin` give
them. -/
private theorem freeDiagramInput_literal (hfit : WriterFits r (w + 1) n t) (ht : 1 ≤ t)
    (checker processor : Desc) (src R : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit) n + processorCount (w + 1) n t ≤ R)
    {sz : ℕ} (ν : Param (n * 2) sz n →₀ ℕ) (origStartRow : List ℕ)
    (hstart : ∀ c : Fin (r + 2), origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (row col : ℕ) (hrow : row < R) (hcol : col < n) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let A := augmentedInputWidth r (w + 1) n t s.pc
    let headLen := (delimit (eDesc checker)).length
    freeDiagramInput (2 * n - 1) (augmentedFreeDiagram emit addr sel cmp family alu w n t p s
        adviceV dst ht hfit checker processor src R hn hh hp hcap) ν
        (R * (2 * n - 1) * 6 + row * n + col) =
      if checkerWordCount C n ≤ row then
        (processorRowLiteral (delimit (eDesc processor)) n col).toNat
      else if col < headLen then ((delimit (eDesc checker)).getD col false).toNat
      else
        let off := col - headLen
        let v := row * (n / 24) + off / 12
        if h : off / 12 < n / 24 ∧ v < checkerVertexCount C then
          if off % 12 = 0 then 1
          else if off % 12 ≤ 8 then ((circuitKind C ⟨v, h.2⟩).mask.testBit (off % 12 - 1)).toNat
          else if off % 12 = 9 then
            if v < A then ((augmentedInputPin r (w + 1) n t s.pc origStartRow v).getD false).toNat
            else 0
          else if off % 12 = 10 then
            if A + C.size ≤ v ∧ v < (consumerLayout C 0).wireCount then
              ((augmentedOutputPin r (w + 1) n t (v - (A + C.size))).getD false).toNat
            else 0
          else 0
        else 0 := by
  intro C A headLen
  rw [freeDiagramInput, diagramImage.wire (2 * n - 1) _ _ ν (augmentedFreeDiagram emit addr sel cmp
    family alu w n t p s adviceV dst ht hfit checker processor src R hn hh hp hcap).endpoint_tape_le
    ⟨row, hrow⟩ ⟨col, hcol⟩]
  dsimp only [augmentedFreeDiagram]
  by_cases hProc : checkerWordCount C n ≤ row
  · rw [ite_eq_left hProc, pinnedDiagram_literal_processorRow n _ hn hh hp _ _ hcap _ hProc]
    exact congrArg Bool.toNat (processorRowLiteral_eq processor n col).symm
  rw [ite_eq_right hProc]
  exact pinnedLiteral_checkerRow C checker _ hn hh hp _ _ hcap A (consumerLayout C 0).wireCount
    rfl rfl _ _ (fun i => (augmentedInputPin_eq w n t s origStartRow hstart i).symm)
    (fun j => (augmentedOutputPin_eq w n t s j).symm) row col (lt_of_not_ge hProc) hcol

/-- On the gate slice `windowGateRange` of a window, the gate oracle is `Dag.gateDesc` at the root
of the DAG of the whole advice, at every gate that the window reads. Without advice the slice is
the whole (empty) advice from row zero. With advice, `1 ≤ t` gives the bound
`2 ≤ adviceV.length + t` of gate locality. -/
private theorem augSliceGateDesc_window_dag (hfit : WriterFits r (w + 1) n t) (ht : 1 ≤ t)
    (litBase rowLen headLen first count g : ℕ)
    (hg₁ : vertBound litBase rowLen headLen first - augmentedInputWidth r (w + 1) n t s.pc ≤ g)
    (hg₂ : g < vertBound litBase rowLen headLen first - augmentedInputWidth r (w + 1) n t s.pc +
      (count + 1)) :
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length
      litBase rowLen headLen first count
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst adviceV.length 0
      (adviceV.map (·.1.val)) (adviceV.map (·.2.val))
    augSliceGateDesc emit addr sel cmp family alu w n t p s.pc dst adviceV.length rG.1
        (((adviceV.map (·.1.val)).drop rG.1).take rG.2)
        (((adviceV.map (·.2.val)).drop rG.1).take rG.2) g =
      D.gateDesc D.cache D.nodes.length D.root g := by
  intro rG D
  by_cases hnil : adviceV = []
  · have hbase : rG.1 = 0 := by
      dsimp only [rG, windowGateRange, adviceGateSliceRange, adviceSliceRange]
      rw [hnil, List.length_nil, Nat.zero_min]
    rw [hbase]
    simp only [D, hnil, List.map_nil, List.drop_nil, List.take_nil]
    exact augSliceGateDesc_eq_gateDesc emit addr sel cmp family alu w n t p s.pc dst hfit _ 0
      [] [] g
  · have := List.length_pos_of_ne_nil hnil
    exact augSliceGateDesc_eq_slice emit addr sel cmp family alu w n t p s.pc dst hfit
      adviceV.length (by omega) _ _ hg₁ hg₂

/-- The gate that band 5 reads for vertex `v` of the window `[first, first + count)`, from the
gate slice `windowGateRange` of the window, is gate `v - A` of `augmentedGraphCircuit`, where
`A` is the input count. -/
private theorem augSliceGateDesc_window (hfit : WriterFits r (w + 1) n t) (ht : 1 ≤ t)
    (litBase rowLen headLen first count v : ℕ)
    (hv₁ : vertBound litBase rowLen headLen first ≤ v)
    (hv₂ : v < vertBound litBase rowLen headLen first + count)
    (hg : v - augmentedInputWidth r (w + 1) n t s.pc <
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit).size) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let g := v - augmentedInputWidth r (w + 1) n t s.pc
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length
      litBase rowLen headLen first count
    augSliceGateDesc emit addr sel cmp family alu w n t p s.pc dst adviceV.length rG.1
        (((adviceV.map (·.1.val)).drop rG.1).take rG.2)
        (((adviceV.map (·.2.val)).drop rG.1).take rG.2) g =
      some ((C.program.lines ⟨g, hg⟩).op,
        List.ofFn fun j => ((C.program.lines ⟨g, hg⟩).wires j).toNat) := by
  intro C g rG
  rw [augSliceGateDesc_window_dag emit addr sel cmp family alu w n t p s adviceV dst hfit ht
    litBase rowLen headLen first count g (by omega) (by omega)]
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    adviceV.length 0 (adviceV.map (·.1.val)) (adviceV.map (·.2.val))).1
  have hcode := (augmentedDag_realizes emit addr sel cmp family alu w n t p s adviceV dst hfit).code
  dsimp only [augmentedDag] at hcode
  rw [Dag.gateDesc_eq hV.1 (Dag.cache_valid _) _ _ hV.2.2.1, hcode]
  simp only [Circuit.code, Program.code_eq_ofFn_lines, Line.code, List.getElem?_ofFn,
    dite_eq_left (show g < (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit).size from hg)]
  rfl

/-- **Band 5 of the free input.** Let the writer fit and `1 ≤ t`, and let `x` be any window
record whose initial registers `x.origStartRow` are those of `s`. Set its program fields to `w`,
`n`, `t`, `s.pc` and `adviceV.length` and its gate slice to the rows `windowGateRange` of the
window `[first, first + count)` of `adviceV`. Then at every cell `a` of the window in the literal
band `[R * (2 * n - 1) * 6, R * (2 * n - 1) * 6 + R * n)`, band 5 of the evaluator on that record,
with the input, gate, wire and vertex counts and the checker row count of `augmentedGraphCircuit`,
is `freeDiagramInput` of `augmentedFreeDiagram`. -/
theorem evalAugBand5_eq (hfit : WriterFits r (w + 1) n t) (ht : 1 ≤ t)
    (checker processor : Desc) (src R : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst hfit) n + processorCount (w + 1) n t ≤ R)
    {sz : ℕ} (ν : Param (n * 2) sz n →₀ ℕ) (x : FreeWindowParams)
    (hstart : ∀ c : Fin (r + 2),
      x.origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (first count a : ℕ) (hlo : first ≤ a) (hhi : a < first + count)
    (hlit₁ : R * (2 * n - 1) * 6 ≤ a) (hlit₂ : a < R * (2 * n - 1) * 6 + R * n) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst ht hfit
      checker processor src R hn hh hp hcap
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length
      (R * (2 * n - 1) * 6) n (delimit (eDesc checker)).length first count
    let y : FreeWindowParams := { x with
      w := w, n := n, t := t, pc := s.pc, adviceLen := adviceV.length, baseG := rG.1,
      addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
      valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2 }
    evalAugBand5 emit addr sel cmp family alu p dst (delimit (eDesc checker))
        (delimit (eDesc processor)) y (augmentedInputWidth r (w + 1) n t s.pc) C.size
        (consumerLayout C 0).wireCount (checkerVertexCount C) (checkerWordCount C n)
        (R * (2 * n - 1) * 6) a =
      freeDiagramInput (2 * n - 1) F ν a := by
  intro C F rG y
  set litBase := R * (2 * n - 1) * 6
  set headLen := (delimit (eDesc checker)).length
  have hwin := vertBound_mem_window litBase n headLen first count a hh hlo hhi
  obtain ⟨row, col, hrow, hcol, rfl⟩ : ∃ row col, row < R ∧ col < n ∧
      a = litBase + row * n + col :=
    ⟨(a - litBase) / n, (a - litBase) % n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega),
      Nat.mod_lt _ (by omega), by rw [Nat.add_assoc, Nat.div_add_mod']; omega⟩
  obtain ⟨hdiv, hmod⟩ := cell_div_mod litBase n row col hcol
  rw [freeDiagramInput_literal emit addr sel cmp family alu w n t p s adviceV dst hfit ht checker
    processor src R hn hh hp hcap ν x.origStartRow hstart row col hrow hcol]
  unfold evalAugBand5
  dsimp only [y]
  rw [hdiv, hmod]
  by_cases hProc : checkerWordCount C n ≤ row
  · rw [ite_eq_left hProc, ite_eq_left hProc]
  rw [ite_eq_right hProc, ite_eq_right hProc]
  by_cases hH : col < headLen
  · rw [ite_eq_left hH, ite_eq_left hH]
  rw [ite_eq_right hH, ite_eq_right hH]
  by_cases hOk : (col - headLen) / 12 < n / 24 ∧
      row * (n / 24) + (col - headLen) / 12 < checkerVertexCount C
  · rw [ite_eq_left hOk, dite_eq_left hOk]
    by_cases hf8 : (col - headLen) % 12 ≠ 0 ∧ (col - headLen) % 12 ≤ 8
    · rw [ite_eq_right hf8.1, ite_eq_right hf8.1, ite_eq_left hf8.2, ite_eq_left hf8.2,
        circuitKind_mask C (augmentedInputWidth r (w + 1) n t s.pc) (consumerLayout C 0).wireCount
          rfl rfl]
      rw [vertBound_at_cell litBase n headLen row col hcol hOk.1] at hwin
      split_ifs with h₁ h₂
      · rfl
      · rw [augSliceGateDesc_window emit addr sel cmp family alu w n t p s adviceV dst hfit ht
          litBase n headLen first count _ hwin.1 hwin.2 (Nat.sub_lt_left_of_lt_add (by omega) h₂)]
      · rfl
      · rfl
    · by_cases hf0 : (col - headLen) % 12 = 0
      · rw [ite_eq_left hf0, ite_eq_left hf0]
      rw [ite_eq_right hf0, ite_eq_right hf0,
        ite_eq_right (show ¬(col - headLen) % 12 ≤ 8 by omega),
        ite_eq_right (show ¬(col - headLen) % 12 ≤ 8 by omega)]
  · rw [ite_eq_right hOk, dite_eq_right hOk]

end Band5

end Cslib.WordRAM.Probe.NativeTraceCheck

end
