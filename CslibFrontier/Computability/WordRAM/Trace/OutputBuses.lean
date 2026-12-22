/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicSelector
public import CslibFrontier.Computability.WordRAM.Trace.RowPacking
import CslibFrontier.Computability.Circuit.Boolean.SliceExpansion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Physical output buses for public row comparisons

A comparison can copy a zero-extended field of the packed predecessor, successor,
slot or action words, or read a static numeral. Fields wider than `k` keep their low `k` bits.
The entire array costs two constant gates.
The polynomial-time generator computes the remaining variable and constant wire references.

## Main results

* `allInputs_uniform` constructs the wiring in polynomial time from the unary dimensions.
* `block_allInputs` identifies the thirteen inputs at each comparison.
* `size_comparisonBank` and `comparisonBank_correct` give the gate count and the
  physical output at each column.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.OutputBuses

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring
open Turing.MultiTapeTM ComputableInPolyTime

open Circuits.Boolean.SliceExpansion

private def copy (pos len : ℕ) : Slice := ⟨pos, len, 0⟩
private def lit (v : ℕ) : Slice := ⟨0, 0, v⟩

private theorem copy_value (j d : ℕ) (xs : List Bool) :
    (copy j d).value xs = ofBits ((xs.drop j).take d) := by
  cases d <;> simp [Slice.value, copy, ← ofBits_eq_lsbValue, ofBits]

local notation:max "window " xs:arg j:arg d:arg => ofBits (List.take d (List.drop j xs))

private theorem window_left {xs ys : List Bool} {j d : ℕ} (h : j + d ≤ xs.length) :
    window (xs ++ ys) j d = window xs j d := by
  simp only [List.drop_append_of_le_length (show j ≤ xs.length by omega),
    List.take_append_of_le_length (show d ≤ (xs.drop j).length by simp; omega)]

private theorem window_right {n : ℕ} (x : BitString n) (ys : List Bool) (j d : ℕ) :
    window (List.ofFn x ++ ys) (n + j) d = window ys j d := by
  rw [← List.drop_drop, List.drop_left' List.length_ofFn]

private theorem window_block {n d : ℕ} (x : BitString (n * d)) (ys : List Bool) (i : Fin n) :
    window (List.ofFn x ++ ys) (i.val * d) d =
      (BitString.equivFin d (BitString.block x i)).val := by
  rw [window_left]
  · change ofBits (BitString.listBlock d _ i.val) = _
    rw [BitString.listBlock_ofFn, ofBits_ofFn]
  · simpa only [List.length_ofFn, ← Nat.succ_mul] using Nat.mul_le_mul_right d i.isLt

private theorem window_row {r k : ℕ} (y : Row r k) (ys : List Bool) (i : Fin (r + 2)) :
    window (List.ofFn (packedRow y) ++ ys) (i.val * k) k = (y (columnAt i)).val := by
  rw [window_block, block_packedRow, Equiv.apply_symm_apply]

/-- Width of the action tag and its three operands. -/
abbrev packetWidth (w : ℕ) := 4 + ((w + 1) + ((w + 1) + (w + 1)))
/-- Width of the combined action packet and arithmetic output. -/
abbrev actionWidth (r w : ℕ) := packetWidth w + (r * w + 1)
/-- Width of a packed guessed state. -/
abbrev rowWidth (r k : ℕ) := (r + 2) * k
/-- Width of the two state rows and the input slot. -/
abbrev auxWidth (r w k : ℕ) := rowWidth r k + (rowWidth r k + (w + 1))

/-- Raw inputs of one comparison bank, in shared-action, previous-row, next-row and slot order. -/
@[expose] def comparisonRow {r w k : ℕ} (out : BitString (actionWidth r w))
    (y z : Row r k) (x : Slot w) :
    BitString (actionWidth r w + auxWidth r w k) :=
  Fin.append out (Fin.append (packedRow y) (Fin.append (packedRow z)
    (Fin.append ((BitString.equivFin w).symm x.2) (fun _ => x.1))))

/-- Physical fields supplied to the thirteen-word selector for one numbered column. -/
private def field (r w k lane f : ℕ) : Slice :=
  let a := actionWidth r w
  let D := rowWidth r k
  if f = 0 then copy 0 4
  else if f = 1 then copy 4 (w + 1)
  else if f = 2 then copy (4 + (w + 1)) (w + 1)
  else if f = 3 then copy (4 + ((w + 1) + (w + 1))) (w + 1)
  else if f = 4 then lit lane
  else if f = 5 then copy (a + k) k
  else if f = 6 then if lane < 2 then lit 0 else copy (a + lane * k) k
  else if f = 7 then if lane < 2 then lit 0 else copy (packetWidth w + (lane - 2) * w) w
  else if f = 8 then copy (packetWidth w + r * w) 1
  else if f = 9 then copy (a + (D + lane * k)) k
  else if f = 10 then copy (a + 0) k
  else if f = 11 then copy (a + (D + (D + 0))) w
  else copy (a + (D + (D + w))) 1

private theorem window_action {r w : ℕ} (out : BitString (actionWidth r w))
    (tail : List Bool) (s : Registers r) :
    let bits := List.ofFn out ++ tail
    let run := tap s out
    window bits 0 4 = run.action.mode ∧ window bits 4 (w + 1) = run.action.a ∧
    window bits (4 + (w + 1)) (w + 1) = run.action.b ∧
    window bits (4 + ((w + 1) + (w + 1))) (w + 1) = run.action.c ∧
    (∀ i : Fin r, window bits (packetWidth w + i.val * w) w = run.arithmetic i) ∧
    window bits (packetWidth w + r * w) 1 = run.fault.toNat := by
  let ar := fun i : Fin (r * w + 1) => out (Fin.natAdd _ i)
  dsimp only
  rw [List.ofFn_add, List.append_assoc, List.ofFn_succ' ar, List.concat_eq_append,
    List.append_assoc]
  let ctrl := fun i : Fin (packetWidth w) => out (Fin.castAdd _ i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [window_left (by rw [List.length_ofFn]; unfold packetWidth; omega)]
    rfl
  · rw [window_left (by rw [List.length_ofFn]; unfold packetWidth; omega)]
    rfl
  · rw [window_left (by rw [List.length_ofFn]; unfold packetWidth; omega)]
    simp only [tap, PublicControl.unpack, List.drop_drop]
    rfl
  · rw [window_left (by rw [List.length_ofFn]; unfold packetWidth; omega)]
    change ofBits _ = ofBits ((((List.ofFn ctrl).drop 4).drop (w + 1)).drop (w + 1))
    rw [List.drop_drop, List.drop_drop, Nat.add_assoc]
    congr 1
    apply List.take_of_length_le
    simp only [List.length_drop, List.length_ofFn, packetWidth]
    omega
  · intro i
    rw [window_right, window_block]
    rfl
  · rw [window_right, List.drop_left' List.length_ofFn]
    change ofBits [ar (Fin.last _)] = (ar (Fin.last _)).toNat
    rw [ofBits_eq_lsbValue, BitString.lsbValue_singleton]

/-- Every one of the thirteen physical word fields selects the semantic comparator argument,
including register lane zero padding and the slot claim at word width zero. -/
private theorem field_value {r w k : ℕ} (out : BitString (actionWidth r w)) (y z : Row r k)
    (x : Slot w) (i : Fin (r + 2)) (f : Fin 13) :
    (field r w k i.val f.val).value (List.ofFn (comparisonRow out y z x)) =
      selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val f := by
  simp only [comparisonRow, List.ofFn_fin_append, List.ofFn_const, List.replicate_one]
  let rows := List.ofFn (packedRow y) ++ (List.ofFn (packedRow z) ++
    (List.ofFn ((BitString.equivFin w).symm x.2) ++ [x.1]))
  obtain ⟨h0, h1, h2, h3, har, hfault⟩ := window_action out rows (candidate y)
  fin_cases f
  all_goals try rw [show field r w k _ _ = copy _ _ from rfl, copy_value]
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · rw [window_right]
    change _ = (y Column.value).val
    simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul, columnAt,
      Fin.cases_succ, Fin.cases_zero] using
      window_row y (List.ofFn (packedRow z) ++ _) (0 : Fin (r + 1)).succ
  · change (if i.val < 2 then lit 0 else copy (actionWidth r w + i.val * k) k).value _ =
      (columnAt i).readReg (candidate y).regs
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun b => ?_) j) i
    simp only [Fin.val_succ, ite_eq_right (show ¬ b.val + 1 + 1 < 2 by omega), copy_value,
      window_right]
    exact window_row y _ b.succ.succ
  · change (if i.val < 2 then lit 0 else copy (packetWidth w + (i.val - 2) * w) w).value _ =
      (columnAt i).readReg (tap (candidate y) out).arithmetic
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun b => ?_) j) i
    simpa [columnAt, Column.readReg, copy_value, rows] using har b
  · exact hfault
  · rw [window_right, window_right, window_row]
    rfl
  · rw [window_right]
    change _ = (y Column.status).val
    simpa only [Fin.val_zero, Nat.zero_mul, columnAt, Fin.cases_zero] using
      window_row y (List.ofFn (packedRow z) ++ _) (0 : Fin (r + 2))
  · rw [window_right, window_right, window_right]
    change _ = x.2.val
    simp [ofBits_ofFn]
  · rw [window_right, window_right, window_right, List.drop_left' List.length_ofFn]
    change ofBits [x.1] = x.1.toNat
    rw [ofBits_eq_lsbValue, BitString.lsbValue_singleton]

private theorem fields_uniform {α : Type} {enc : α ↪ List Bool} {r w k lane f : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime lane enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (proj : Slice → ℕ)
    (hc : ∀ (a b : α → ℕ), ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime b enc encUnary → ComputableInPolyTime (fun x => proj (copy (a x) (b x)))
        enc encUnary)
    (hl : ∀ (a : α → ℕ), ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime (fun x => proj (lit (a x))) enc encUnary) :
    ComputableInPolyTime (fun x => proj (field (r x) (w x) (k x) (lane x) (f x))) enc encUnary := by
  unfold field
  simp only [apply_ite proj, actionWidth, packetWidth, rowWidth]
  repeat' apply ite_decide (by fun_prop)
  all_goals first | apply hc <;> fun_prop | apply hl; fun_prop

/-- A single pair of constant gates supplies every column's wiring in a row. -/
def allInputs (r w k : ℕ) :
    Circuit signature (actionWidth r w + auxWidth r w k)
      ((r + 2) * (13 * k)) :=
  (Circuit.wiring signature (Fin.cast (Nat.mul_assoc (r + 2) 13 k).symm)).comp
    (expand _ ((r + 2) * 13) k (fun u => field r w k (u / 13) (u % 13)))

/-- Generate every comparison input wire for every column using the three unary widths. -/
theorem allInputs_uniform {α : Type} {enc : α ↪ List Bool} {r w k : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => (allInputs (r x) (w x) (k x)).code) enc encCode := by
  let m (x : α) := (r x + 2) * (13 * k x)
  have hn : ComputableInPolyTime (fun x => actionWidth (r x) (w x) +
      auxWidth (r x) (w x) (k x)) enc encUnary := by
    unfold actionWidth packetWidth auxWidth rowWidth
    fun_prop
  have hm : ComputableInPolyTime m enc encUnary := by unfold m; fun_prop
  have hh : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encUnary := snd _ _
  have hf := unary_mod' hh (const 13)
  have hi := unary_div' hh (const 13)
  have hp := fst enc encUnary
  unfold allInputs
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn)
  · apply Circuit.computableInPolyTime_code_wiring hm
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  · apply expand_uniform hn (by fun_prop) hk
    · exact fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf Slice.offset
        (fun _ _ ha _ => ha) (fun _ _ => const 0)
    · exact fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf Slice.width
        (fun _ _ _ hb => hb) (fun _ _ => const 0)
    · exact unary_to_binary.comp (fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf
        Slice.literal (fun _ _ _ _ => const 0) (fun _ ha => ha))

/-- The physical thirteen-word inputs for every column are correct simultaneously. -/
theorem block_allInputs {r w k : ℕ} (out : BitString (actionWidth r w)) (y z : Row r k)
    (x : Slot w) (i : Fin (r + 2)) :
    BitString.block ((allInputs r w k).eval interpretation (comparisonRow out y z x)) i =
      buses k (selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val) := by
  funext u
  obtain ⟨⟨f, b⟩, rfl⟩ := finProdFinEquiv.surjective u
  have he : Fin.cast (Nat.mul_assoc (r + 2) 13 k).symm
      (finProdFinEquiv (i, finProdFinEquiv (f, b))) =
        finProdFinEquiv (finProdFinEquiv (i, f), b) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    ring
  simp only [allInputs, Circuit.eval_comp, Circuit.eval_wiring, BitString.block_apply,
    Function.comp_apply, he, eval_expand, finProdFinEquiv_val_div, finProdFinEquiv_val_mod,
    field_value]
  change _ = BitString.block (buses k _) f b
  rw [buses, BitString.block_blocksEquiv_symm]
  simp [word, BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow, b.isLt]

/-- All terminal selectors and all adjacency checks of one submitted clock row. -/
@[expose] def comparisonBank (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k : ℕ) :
    Circuit signature (actionWidth r w + auxWidth r w k) ((r + 2) * 1) :=
  ((comparison sel cmp r k).replicate (r + 2)).comp (allInputs r w k)

/-- All wiring across the columns costs two additional gates per row. -/
theorem size_comparisonBank (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k : ℕ) :
    (comparisonBank sel cmp r w k).size = 2 + (r + 2) * (comparison sel cmp r k).size := by
  simp [comparisonBank, allInputs, size_expand]

/-- Every comparison sees the encoded clock inputs. Only the slot load claim
needs an explicit fit bound. The action circuit may return arbitrary bits
on inactive rows. -/
theorem comparisonBank_correct (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w k : ℕ}
    (p : List (Instruction .exact r)) (out : BitString (actionWidth r w))
    (y z : Row r k) (x : Slot w) (i : Fin (r + 2))
    (hq : Fits k x.2.val)
    (ha : (y .status).val = 0 → tap (candidate y) out = signals family alu w p (candidate y) x) :
    let u := clockSignals family alu w p (readRow y) x
    let c := columnAt i
    BitString.block
        ((comparisonBank sel cmp r w k).eval interpretation (comparisonRow out y z x)) i =
      (cmp.circuitry r k).eval interpretation
        (encode k (input u.action u.current u.arithmetic u.fault c (z c).val)) := by
  intro u c
  let v := selectorInputs y x (tap (candidate y) out) c (z c).val
  have hv := normalize_clock family alu p y x (tap (candidate y) out) ha c (z c).val
  simp only [comparisonBank, Circuit.eval_comp, Circuit.eval_replicate, block_blockMap,
    block_allInputs, comparison]
  by_cases hk : k = 0
  · subst k
    apply congrArg ((cmp.circuitry r 0).eval interpretation)
    exact funext fun i => Fin.elim0 i
  have hb := (fits_one hk).of_le (Bool.toNat_le x.1)
  rw [select_correct sel k v (y .status).isLt hq hb, hv]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.OutputBuses
