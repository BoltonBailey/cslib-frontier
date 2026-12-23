/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Sorting
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode

/-!
# Preserving raw sorter programs when projecting away trace outputs

The traced bitonic circuits save the comparison decisions before the record wires.
Selecting the record outputs leaves the gates unchanged (`payload_code`). For positive
record width, `merge_code_succ` and `sort_code_succ` describe the exact serialized
programs of the ordinary circuits, including the order of their output wires.
The width-zero constructors use identity wiring instead.
`bitonicSortTraceCircuit.code_append_halves_eq_parallel` shows that the two halves of an array,
joined by `append`, have the code of a parallel composition, which `payload_halves` uses.
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

/-- Two circuits on the halves of an array of `n + n` records, joined by `append`, have the code
of their parallel composition: the half selections `bitonicMergeCircuit.firstHalf` and
`bitonicMergeCircuit.secondHalf` read the same wires as the input split of `Circuit.parallel`. -/
theorem code_append_halves_eq_parallel {m p n r : ℕ}
    (left : Circuit signature (n * r) m) (right : Circuit signature (n * r) p) :
    ((left.comp (Circuit.wiring signature (bitonicMergeCircuit.firstHalf n r))).append
      (right.comp (Circuit.wiring signature (bitonicMergeCircuit.secondHalf n r)))).code =
      (left.parallel right).code := by
  have hL : (Circuit.wiring signature (bitonicMergeCircuit.firstHalf n r)).code =
      ([], List.range (n * r)) := by
    rw [Circuit.code_wiring_eq_map (g := id) (bitonicMergeCircuit.firstHalf_val n r), List.map_id]
  have hR : (Circuit.wiring signature (bitonicMergeCircuit.secondHalf n r)).code =
      ([], (List.range (n * r)).map (n * r + ·)) :=
    Circuit.code_wiring_eq_map (g := (n * r + ·)) (bitonicMergeCircuit.secondHalf_val n r)
  rw [Circuit.code_append, Circuit.code_comp, Circuit.code_comp, hL, hR, ← parallelCode_code]
  simp only [Circuit.appendCode, Circuit.compCode, parallelCode, List.nil_append,
    List.map_map, Function.comp_def, Nat.add_mul]

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit

namespace Cslib.Circuits.Boolean.BatcherSchedule

open Circuits Circuits.Boolean bitonicSortTraceCircuit

private abbrev RawCode := List (Circuits.Boolean.Op × List ℕ) × List ℕ

/-- Keep all serialized gates and designate just the payload part of the traced outputs. -/
def payload {n a t r : ℕ} (c : Circuit signature n (a * 2 + t * r)) :
    Circuit signature n (t * r) :=
  ⟨c.program, c.outputs ∘ Fin.natAdd (a * 2)⟩

/-- Projecting the designated payload wires preserves the exact raw gate tape. -/
theorem payload_code {n a t r : ℕ} (c : Circuit signature n (a * 2 + t * r)) :
    (payload c).code = (c.code.1, c.code.2.drop (a * 2)) := by
  have h : (fun j => (c.outputs j).toNat) =
      Fin.append (fun j => (c.outputs (Fin.castAdd (t * r) j)).toNat)
        (fun j => (c.outputs (Fin.natAdd (a * 2) j)).toNat) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  change (c.code.1, List.ofFn (fun j => (c.outputs (Fin.natAdd (a * 2) j)).toNat)) = _
  congr 1
  change _ = (List.ofFn (fun j => (c.outputs j).toNat)).drop (a * 2)
  rw [h, List.ofFn_fin_append]
  simp

/-- Selecting just the record wires by composition yields the payload code. -/
theorem wiring_payload_code {n a t r : ℕ} (c : Circuit signature n (a * 2 + t * r)) :
    ((Circuit.wiring signature (Fin.natAdd (a * 2))).comp c).code = (payload c).code := by
  have hgate : ((Circuit.wiring signature (Fin.natAdd (a * 2))).comp c).code.1 = c.code.1 := by
    simp [Circuit.code_comp, Circuit.compCode, Circuit.code_wiring]
  have hc : ((Circuit.wiring signature (Fin.natAdd (a * 2))).comp c).code.1 =
      (payload c).code.1 := hgate
  apply Prod.ext hc
  change (List.ofFn (fun j =>
    (((Circuit.wiring signature (Fin.natAdd (a * 2))).comp c).outputs j).toNat)) =
      List.ofFn (fun j => (c.outputs (Fin.natAdd (a * 2) j)).toNat)
  congr 1
  funext j
  simp [Program.appendedWire, Function.comp_def]

private def recordWire {n a t r : ℕ} (c : Circuit signature n (a * 2 + t * r))
    (i : Fin t) (j : Fin r) : ℕ :=
  (c.outputs (Fin.natAdd (a * 2) (finProdFinEquiv (i, j)))).toNat

private theorem recordWire_collect {n a b t u r : ℕ}
    (left : Circuit signature n (a * 2 + t * r))
    (right : Circuit signature n (b * 2 + u * r)) :
    recordWire (collect left right) =
      Fin.append (recordWire left)
        (fun i j => Circuit.shiftCodeWire n left.size (recordWire right i j)) := by
  funext i j
  cases i using Fin.addCases
  all_goals
    simp [recordWire, collect, collectWiring, layout, Circuit.append, Function.comp_def,
      Program.appendedWire_toNat, Circuit.appendWireCode_input,
      -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem payloadWire_eq {n a m r : ℕ}
    (c : Circuit signature n (a * 2 + m * r)) (i : ℕ) :
    Circuit.compCodeWire n c.code (a * 2 + i) = Circuit.compCodeWire n (payload c).code i := by
  rw [payload_code]
  have hfull : c.code.2.length = a * 2 + m * r := by simp [Circuit.code]
  have hsub : (c.code.2.drop (a * 2)).length = m * r := by
    rw [List.length_drop, hfull, Nat.add_sub_cancel_left]
  unfold Circuit.compCodeWire
  change (if a * 2 + i < c.code.2.length then c.code.2.getD (a * 2 + i) 0
      else n + c.code.1.length + (a * 2 + i - c.code.2.length)) =
    if i < (c.code.2.drop (a * 2)).length then (c.code.2.drop (a * 2)).getD i 0
      else n + c.code.1.length + (i - (c.code.2.drop (a * 2)).length)
  rw [hfull, hsub]
  by_cases hi : i < m * r
  · rw [ite_eq_left (by omega : a * 2 + i < a * 2 + m * r), ite_eq_left hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · rw [ite_eq_right (by omega : ¬ a * 2 + i < a * 2 + m * r), ite_eq_right hi]
    omega

private theorem liftedCode {a n o : ℕ} (c : Circuit signature n o) :
    ((Circuit.id signature a).parallel c).code =
      (c.code.1.map (fun g => (g.1, g.2.map (a + ·))),
        List.range a ++ c.code.2.map (a + ·)) := by
  rw [← Circuits.Boolean.parallelCode_code]
  unfold Circuits.Boolean.parallelCode
  have hi : (Circuit.id signature a).code = ([], List.range a) := by
    simp [Circuit.id]
  have hleft : Circuit.compCode (a + n) (Circuit.id signature a).code
      (([], List.range a) : RawCode) = ([], List.range a) := by
    have he : ∀ i ∈ List.range a,
        Circuit.compCodeWire (a + n) (([], List.range a) : RawCode) i = i := by
      intro i hi
      simp [Circuit.compCodeWire, List.getD_eq_getElem?_getD, List.mem_range.mp hi]
    rw [hi, Circuit.compCode]
    simp only [List.map_nil, List.nil_append, Prod.mk.injEq, true_and]
    exact (List.map_congr_left (g := id) he).trans (List.map_id _)
  have hright (i : ℕ) :
      Circuit.compCodeWire (a + n) (([], (List.range n).map (a + ·)) : RawCode) i =
        a + i := by
    rw [Circuit.compCodeWire_range_map]
    split <;> omega
  have hzero : Circuit.shiftCodeWire (a + n) 0 = id := by
    funext i
    by_cases hi : i < a + n <;> simp [Circuit.shiftCodeWire, hi]
  change Circuit.appendCode (a + n)
    (Circuit.compCode (a + n) (Circuit.id signature a).code ([], List.range a))
    (Circuit.compCode (a + n) c.code ([], (List.range n).map (a + ·))) = _
  rw [hleft, Circuit.compCode]
  simp [Circuit.appendCode, hright, hzero]

/-- The gate code of a traced chain is the ordinary composition of its payload circuits.
The saved controls add only output wiring. -/
private theorem payload_chain_gates {n a b t u r : ℕ}
    (first : Circuit signature n (a * 2 + t * r))
    (second : Circuit signature (t * r) (b * 2 + u * r)) :
    (payload (chain first second)).code.1 =
      ((payload second).comp (payload first)).code.1 := by
  simp only [payload_code, chain, Circuit.code_comp, Circuit.code_wiring, Circuit.compCode,
    liftedCode, List.map_nil, List.append_nil, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro op _
  congr 1
  apply List.map_congr_left
  intro j _
  simpa only [payload_code] using payloadWire_eq first j

private theorem recordWire_chain {n a b t u r : ℕ}
    (first : Circuit signature n (a * 2 + t * r))
    (second : Circuit signature (t * r) (b * 2 + u * r))
    (i : Fin u) (j : Fin r) :
    recordWire (chain first second) i j =
      ((((Circuit.id signature (a * 2)).parallel second).comp first).outputs
        (Fin.natAdd (a * 2) (Fin.natAdd (b * 2) (finProdFinEquiv (i, j))))).toNat := by
  simp [recordWire, chain, chainWiring, layout, Function.comp_def,
    -finProdFinEquiv_symm_apply, -Fin.natAdd_eq_addNat]

private theorem liftedOutput {a n o : ℕ} (c : Circuit signature n o) (i : Fin o) :
    (((Circuit.id signature a).parallel c).outputs (Fin.natAdd a i)).toNat =
      a + (c.outputs i).toNat := by
  have h := congrArg (fun raw : RawCode => raw.2[a + i.val]?) (liftedCode (a := a) c)
  change ((Circuit.id signature a).parallel c).code.2[a + i.val]? =
    (List.range a ++ c.code.2.map (a + ·))[a + i.val]? at h
  rw [List.getElem?_append_right (by simp), List.length_range, Nat.add_sub_cancel_left,
    List.getElem?_map] at h
  have hn : a + i.val < a + o := by have := i.isLt; omega
  simp only [Circuit.code, List.getElem?_ofFn, i.isLt, hn, ↓reduceDIte, Option.map_some] at h
  exact Option.some.inj h

/-- Erasing the controls from a traced chain gives the same raw code as composing its two
ordinary payload circuits. This preserves the native compiler's actual wire order. -/
theorem payload_chain {n a b t u r : ℕ}
    (first : Circuit signature n (a * 2 + t * r))
    (second : Circuit signature (t * r) (b * 2 + u * r)) :
    (payload (chain first second)).code = ((payload second).comp (payload first)).code := by
  apply Prod.ext (payload_chain_gates first second)
  change List.ofFn (fun j => ((payload (chain first second)).outputs j).toNat) =
    List.ofFn (fun j => (((payload second).comp (payload first)).outputs j).toNat)
  congr 1
  funext j
  obtain ⟨⟨i, bit⟩, rfl⟩ := finProdFinEquiv.surjective j
  change recordWire (chain first second) i bit = _
  rw [recordWire_chain]
  let raised := (Circuit.id signature (a * 2)).parallel second
  let output := Fin.natAdd (b * 2) (finProdFinEquiv (i, bit))
  change ((raised.comp first).outputs (Fin.natAdd (a * 2) output)).toNat = _
  have h₁ :
      ((raised.comp first).outputs (Fin.natAdd (a * 2) output)).toNat =
        Circuit.compCodeWire n first.code ((raised.outputs (Fin.natAdd (a * 2) output)).toNat) :=
    (Program.appendedWire_toNat first.outputs _).trans (Circuit.compCodeWire_code first _).symm
  have h₂ : (raised.outputs (Fin.natAdd (a * 2) output)).toNat =
      a * 2 + (second.outputs output).toNat := liftedOutput second output
  rw [h₁, h₂, payloadWire_eq first]
  exact (Circuit.compCodeWire_code (payload first) _).trans
    (Program.appendedWire_toNat (payload first).outputs _).symm

/-- Collecting traced branches and keeping their payloads preserves their ordinary append code. -/
theorem payload_collect {n a b t u r : ℕ}
    (left : Circuit signature n (a * 2 + t * r))
    (right : Circuit signature n (b * 2 + u * r)) :
    (payload (collect left right)).code = ((payload left).append (payload right)).code := by
  have hg : (payload (collect left right)).code.1 =
      ((payload left).append (payload right)).code.1 := by
    simp [payload_code, collect, Circuit.code_comp, Circuit.code_wiring,
      Circuit.compCode, Circuit.code_append, Circuit.appendCode]
  apply Prod.ext hg
  apply List.ext_getElem (by simp [Circuit.code, Nat.add_mul])
  intro i hi hj
  have hv : i < (t + u) * r := by simpa [Circuit.code] using hi
  let q : Fin ((t + u) * r) := ⟨i, hv⟩
  obtain ⟨⟨row, bit⟩, hq⟩ := finProdFinEquiv.surjective q
  have hidx : bit.val + r * row.val = i := by
    simpa only [finProdFinEquiv_apply_val] using congrArg Fin.val hq
  have hout := congrFun (congrFun (recordWire_collect left right) row) bit
  have ho : ((payload (collect left right)).code.2)[i] =
      recordWire (collect left right) row bit := by
    simp only [Circuit.code, List.getElem_ofFn]
    change ((payload (collect left right)).outputs q).toNat = _
    rw [← hq]
    rfl
  rw [ho, hout]
  have hl : (payload left).code.2.length = t * r := by simp [Circuit.code]
  change _ = ((payload left).append (payload right)).code.2[i]
  cases row using Fin.addCases with
  | left row =>
    let j : Fin (t * r) := finProdFinEquiv (row, bit)
    have hs : i = j.val := by
      simpa only [j, finProdFinEquiv_apply_val, Fin.val_castAdd] using hidx.symm
    have hlt : i < (payload left).code.2.length := by rw [hl, hs]; exact j.isLt
    have he : ((payload left).append (payload right)).code.2[i]? =
        some (recordWire left row bit) := by
      rw [Circuit.code_append, Circuit.appendCode, List.getElem?_append_left hlt, hs]
      simp only [Circuit.code, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
      rfl
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
    rw [Fin.append_left, he]
  | right row =>
    let j : Fin (u * r) := finProdFinEquiv (row, bit)
    have hs : i = t * r + j.val := by
      rw [Fin.val_natAdd] at hidx
      simp only [j, finProdFinEquiv_apply_val]
      rw [← hidx]
      ring
    have hge : (payload left).code.2.length ≤ i := by rw [hl, hs]; omega
    have hg' : (payload left).code.1.length = left.size := Program.length_code left.program
    have he : ((payload left).append (payload right)).code.2[i]? =
        some (Circuit.shiftCodeWire n left.size (recordWire right row bit)) := by
      rw [Circuit.code_append, Circuit.appendCode, List.getElem?_append_right hge,
        hl, hg', hs, Nat.add_sub_cancel_left, List.getElem?_map]
      simp only [Circuit.code, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some]
      rfl
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
    rw [Fin.append_right, he]

private theorem payload_comp {n m a t r : ℕ} (before : Circuit signature n m)
    (after : Circuit signature m (a * 2 + t * r)) :
    (payload (after.comp before)).code = ((payload after).comp before).code := by
  rw [payload_code, Circuit.code_comp, Circuit.code_comp, payload_code]
  simp only [Circuit.compCode, ← List.map_drop]

/-- The recursive two-half constructor retains exactly the ordinary disjoint-input code. -/
theorem payload_halves {a b t r : ℕ} (left : Circuit signature (t * r) (a * 2 + t * r))
    (right : Circuit signature (t * r) (b * 2 + t * r)) :
    (payload (halves left right)).code = ((payload left).parallel (payload right)).code := by
  unfold halves
  rw [payload_collect, Circuit.code_append, payload_comp, payload_comp, ← Circuit.code_append]
  exact code_append_halves_eq_parallel (payload left) (payload right)

private theorem merge_payload_code {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (up : Bool) (hr : r ≠ 0) :
    (bitonicMergeCircuit key d up).code =
      (payload (bitonicMergeTraceCircuit key d up)).code := by
  rw [bitonicMergeCircuit, ite_eq_right hr]
  exact wiring_payload_code _

/-- A positive-width ordinary sort keeps the payload outputs of its traced version. -/
theorem sort_payload_code {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (up : Bool) (hr : r ≠ 0) :
    (bitonicSortCircuit key d up).code =
      (payload (bitonicSortTraceCircuit key d up)).code := by
  rw [bitonicSortCircuit, ite_eq_right hr]
  exact wiring_payload_code _

private theorem layer_payload_code {k r : ℕ} (key : Fin k → Fin r) (n : ℕ)
    (up : Bool) (hr : r ≠ 0) :
    (bitonicLayerCircuit key n up).code = (payload (layer key n up)).code := by
  rw [bitonicLayerCircuit, ite_eq_right hr]
  exact wiring_payload_code _

/-- The actual merge code is a local comparison layer followed by the two recursive
disjoint input halves, with exact gate and output wire order. -/
theorem merge_code_succ {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (up : Bool) (hr : r ≠ 0) :
    (bitonicMergeCircuit key (d + 1) up).code =
      Circuit.compCode (BitonicSort.arity (d + 1) * r)
        ((bitonicMergeCircuit key d up).parallel (bitonicMergeCircuit key d up)).code
        (bitonicLayerCircuit key (BitonicSort.arity d) up).code := by
  rw [merge_payload_code key (d + 1) up hr]
  dsimp only [bitonicMergeTraceCircuit, BitonicSort.arity, BitonicSort.mergeTraceSize]
  rw [payload_chain, Circuit.code_comp, payload_halves, ← layer_payload_code key _ up hr,
    ← Circuits.Boolean.parallelCode_code, ← Circuits.Boolean.parallelCode_code,
    ← merge_payload_code key d up hr]

/-- The actual sorter code is the exact two recursive half sorts followed by their merge. -/
theorem sort_code_succ {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (up : Bool) (hr : r ≠ 0) :
    (bitonicSortCircuit key (d + 1) up).code =
      Circuit.compCode (BitonicSort.arity (d + 1) * r) (bitonicMergeCircuit key (d + 1) up).code
        ((bitonicSortCircuit key d true).parallel (bitonicSortCircuit key d false)).code := by
  rw [sort_payload_code key (d + 1) up hr]
  have hch : (payload (bitonicSortTraceCircuit key (d + 1) up)).code =
      Circuit.compCode (BitonicSort.arity (d + 1) * r)
        (payload (bitonicMergeTraceCircuit key (d + 1) up)).code
        (payload (halves (bitonicSortTraceCircuit key d true)
          (bitonicSortTraceCircuit key d false))).code :=
    (payload_chain _ (bitonicMergeTraceCircuit key (d + 1) up)).trans (Circuit.code_comp _ _)
  rw [hch, payload_halves, ← merge_payload_code key (d + 1) up hr,
    ← Circuits.Boolean.parallelCode_code, ← Circuits.Boolean.parallelCode_code,
    ← sort_payload_code key d true hr, ← sort_payload_code key d false hr]

private theorem base_payload (r : ℕ) :
    (payload (a := 0) (t := 1) (r := r)
      (Circuit.wiring signature (Fin.addCases Fin.elim0 id :
        Fin (0 * 2 + 1 * r) → Fin (1 * r)))).code = ([], List.range r) := by
  have h (i : Fin (0 * 2 + 1 * r)) :
      ((Fin.addCases Fin.elim0 id : Fin (0 * 2 + 1 * r) → Fin (1 * r)) i).val = id i.val := by
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    simp only [Fin.addCases_right, id_eq, Fin.val_natAdd, Nat.zero_mul, Nat.zero_add]
  rw [payload_code, Circuit.code_wiring_eq_map (σ := signature) h]
  simp

/-- A depth-zero merge has only its original record's wires. -/
theorem merge_code_zero {k r : ℕ} (key : Fin k → Fin r) (up : Bool) (hr : r ≠ 0) :
    (bitonicMergeCircuit key 0 up).code = ([], List.range r) := by
  rw [merge_payload_code key 0 up hr]
  exact base_payload r

/-- A depth-zero sort has only its original record's wires. -/
theorem sort_code_zero {k r : ℕ} (key : Fin k → Fin r) (up : Bool) (hr : r ≠ 0) :
    (bitonicSortCircuit key 0 up).code = ([], List.range r) := by
  rw [sort_payload_code key 0 up hr]
  exact base_payload r

end Cslib.Circuits.Boolean.BatcherSchedule
