/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Broadcast
public import CslibFrontier.Computability.Circuit.Boolean.WireExpr
import Mathlib.Tactic.Ring

/-!
# Arithmetic wire expressions for broadcast and value routing

`broadcastCircuit` runs one prefix scan per value bit over a shared block of links, and then
replaces the value field of each record by the scan outputs. `routeValuesCircuit` finally keeps
only the value field of each record. Each of these three wirings is described by a wire
expression of size `O(width)` or `O(1)`, independently of the number of records, so a circuit
DAG can store it as a single node.

## Main definitions

* `DagBroadcast.scansWireExpr`: the input wiring of `broadcastCircuit.scans`.
* `DagBroadcast.broadcastOutputExpr`: the output wiring `broadcastCircuit.outputWire`.
* `DagBroadcast.answerWiringExpr`: the value selection of `routeValuesCircuit`.

## Main results

* `DagBroadcast.eval_scansWireExpr`, `DagBroadcast.eval_broadcastOutputExpr` and
  `DagBroadcast.eval_answerWiringExpr` identify each expression with its typed wire map.
* `DagBroadcast.injOn_eval_broadcastOutputExpr`: the output wiring sends distinct outputs to
  distinct wires.
* `DagBroadcast.strictMono_answerWiringExpr`: the value selection preserves wire order.
-/

public section

namespace Cslib.Circuits.Boolean.DagBroadcast

open WireExpr

/-! ### Prefix scans -/

/-- The input wiring of `broadcastCircuit.scans count width`, for the last `rem` value bits.
Each bit splits its block of `2 * count` scan inputs into its sources and the shared links. -/
@[expose] def scansWireExpr (count width : ℕ) : ℕ → WireExpr
  | 0 => idE
  | rem + 1 =>
    let bit := width - (rem + 1)
    cond 0 (2 * count)
      (cond 0 count (shiftE (bit * count)) (shiftE (width * count)))
      (scansWireExpr count width rem)

/-- Every piece of `scansWireExpr` is a shift of slope one, so it is non-degenerate. -/
theorem nondeg_scansWireExpr (count width rem : ℕ) : (scansWireExpr count width rem).Nondeg := by
  induction rem with
  | zero => simp [scansWireExpr, Nondeg]
  | succ rem ih => simp [scansWireExpr, Nondeg, ih]

/-- `scansWireExpr count width rem` has fanout at most `2 * rem + 1`: each remaining bit
contributes two more branches. -/
theorem fanout_scansWireExpr (count width : ℕ) :
    ∀ rem, (scansWireExpr count width rem).fanout ≤ 2 * rem + 1
  | 0 => by simp [scansWireExpr, fanout]
  | rem + 1 => by
    simp only [scansWireExpr, fanout]
    have ih := fanout_scansWireExpr count width rem
    omega

private theorem eval_scansWireExpr_aux (count width : ℕ) :
    ∀ rem ≤ width, ∀ bit off, bit < rem → off < 2 * count →
      (scansWireExpr count width rem).eval (bit * (2 * count) + off) =
        if off < count then (width - rem + bit) * count + off
        else width * count + (off - count)
  | 0, _, _, _, hbit, _ => absurd hbit (Nat.not_lt_zero _)
  | rem + 1, hle, 0, off, _, hoff => by
    simp only [scansWireExpr, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [eval_cond_zero_of_lt hoff]
    by_cases hc : off < count
    · rw [ite_eq_left hc, eval_cond_zero_of_lt hc]; simp only [eval_affine]; omega
    · rw [ite_eq_right hc, show off = count + (off - count) by omega, eval_cond_zero_add]
      simp only [eval_affine]; omega
  | rem + 1, hle, bit + 1, off, hbit, hoff => by
    simp only [scansWireExpr]
    rw [show (bit + 1) * (2 * count) + off = 2 * count + (bit * (2 * count) + off) by ring,
      eval_cond_zero_add,
      eval_scansWireExpr_aux count width rem (by omega) bit off (by omega) hoff,
      show width - rem + bit = width - (rem + 1) + (bit + 1) by omega]

/-- `scansWireExpr count width width` describes the input wiring of
`broadcastCircuit.scans count width`: input `(bit, inl record)` reads the source wire of `bit`
at `record`, and input `(bit, inr link)` reads the shared link wire `link`. -/
theorem eval_scansWireExpr (count width : ℕ) (i : Fin (width * (count + count))) :
    (scansWireExpr count width width).eval i.val =
      ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
        ((fun p : Fin width × (Fin count ⊕ Fin count) =>
            p.2.elim (fun r => Sum.inl (p.1, r)) Sum.inr)
          ((((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv).symm i))).val := by
  let e := ((Equiv.refl (Fin width)).prodCongr (finSumFinEquiv (m := count) (n := count))).trans
    finProdFinEquiv
  obtain ⟨⟨b, f⟩, rfl⟩ := e.surjective i
  rw [show (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv).symm (e (b, f)) =
      (b, f) from e.symm_apply_apply (b, f)]
  have step (off : ℕ) (hoff : off < 2 * count) :
      (scansWireExpr count width width).eval (off + (count + count) * b.val) =
        if off < count then b.val * count + off else width * count + (off - count) := by
    rw [show off + (count + count) * b.val = b.val * (2 * count) + off by ring,
      eval_scansWireExpr_aux count width width le_rfl b.val off b.isLt hoff,
      Nat.sub_self, Nat.zero_add]
  cases f <;>
    simp (disch := omega) only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, finProdFinEquiv_apply_val, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, step, ite_eq_left, ite_eq_right,
      Nat.add_sub_cancel_left]
  ring

/-! ### Broadcast output -/

/-- The output wiring `broadcastCircuit.outputWire count headerWidth width`: every header wire
keeps its place and every value wire reads the scan output of its bit and record. -/
@[expose] def broadcastOutputExpr (count headerWidth width : ℕ) : WireExpr :=
  if count = 0 then idE
  else
    let R := headerWidth + width
    cond R headerWidth idE (digits R (affine 1 (count * R)) (affine count 0))

/-- `broadcastOutputExpr` is non-degenerate. -/
theorem nondeg_broadcastOutputExpr (count headerWidth width : ℕ) :
    (broadcastOutputExpr count headerWidth width).Nondeg := by
  unfold broadcastOutputExpr
  split_ifs <;> simp [Nondeg, Nat.pos_iff_ne_zero, *]

/-- `broadcastOutputExpr` has fanout at most the record width plus two. -/
theorem fanout_broadcastOutputExpr (count headerWidth width : ℕ) :
    (broadcastOutputExpr count headerWidth width).fanout ≤ headerWidth + width + 2 := by
  unfold broadcastOutputExpr
  split_ifs
  · simp [fanout]
  · simp only [fanout]; split_ifs <;> omega

/-- `broadcastOutputExpr` describes the output wiring `broadcastCircuit.outputWire`. -/
theorem eval_broadcastOutputExpr (count headerWidth width : ℕ)
    (i : Fin (count * (headerWidth + width))) :
    (broadcastOutputExpr count headerWidth width).eval i.val =
      (broadcastCircuit.outputWire count headerWidth width i).val := by
  have hc : count ≠ 0 := by intro h; have := i.isLt; simp [h] at this
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [broadcastOutputExpr, ite_eq_right hc, broadcastCircuit.outputWire,
    Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) b
  · simp [eval_cond_of_lt bit.isLt]
  · simp (disch := omega) only [Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val,
      eval_cond_add, eval_digits_add_mul, eval_affine]
    ring

/-- `broadcastOutputExpr` sends distinct outputs to distinct wires: every header wire keeps its
place and every value wire reads the scan output of its own bit and record. -/
theorem injOn_eval_broadcastOutputExpr (count headerWidth width : ℕ) :
    Set.InjOn (broadcastOutputExpr count headerWidth width).eval
      (Set.Iio (count * (headerWidth + width))) := by
  refine injOn_eval_of_wiring (eval_broadcastOutputExpr count headerWidth width) ?_
  -- Read a header wire back in place, and a scan output back at its record and value bit.
  let undo : Fin (count * (headerWidth + width) + width * count) →
      Fin (count * (headerWidth + width)) :=
    Fin.addCases id fun i =>
      let br := finProdFinEquiv.symm i
      finProdFinEquiv (br.2, Fin.natAdd headerWidth br.1)
  refine Function.LeftInverse.injective (g := undo) fun i => ?_
  obtain ⟨⟨row, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) bit <;>
    simp only [undo, broadcastCircuit.outputWire, Equiv.symm_apply_apply, id_eq,
      Fin.addCases_left, Fin.addCases_right]

/-! ### Value selection -/

/-- The value selection of `routeValuesCircuit` (its `answerWiring`, in
`Circuit.Boolean.RoutingValues`): output `(record, bit)` reads wire `(record, h + bit)`, bit `bit`
of the value field after the header of width `h`. -/
@[expose] def answerWiringExpr (h width : ℕ) : WireExpr :=
  if width = 0 then idE else digits width (affine (h + width) h) idE

/-- `answerWiringExpr` is non-degenerate. -/
theorem nondeg_answerWiringExpr (h width : ℕ) : (answerWiringExpr h width).Nondeg := by
  unfold answerWiringExpr
  split_ifs <;> simp [Nondeg, Nat.pos_iff_ne_zero, *]

/-- `answerWiringExpr` has fanout at most the value width plus one. -/
theorem fanout_answerWiringExpr (h width : ℕ) : (answerWiringExpr h width).fanout ≤ width + 1 := by
  unfold answerWiringExpr
  split_ifs
  · simp [fanout]
  · simp only [fanout]; split_ifs; omega

/-- `answerWiringExpr h width` describes the value selection of `routeValuesCircuit` on `n`
records: output `(record, bit)` reads wire `(record, h + bit)`. -/
theorem eval_answerWiringExpr (n h width : ℕ) (i : Fin (n * width)) :
    (answerWiringExpr h width).eval i.val =
      (let jb := finProdFinEquiv.symm i; finProdFinEquiv (jb.1, Fin.natAdd h jb.2)).val := by
  have hw : width ≠ 0 := by intro h0; have := i.isLt; simp [h0] at this
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [answerWiringExpr, ite_eq_right hw, Equiv.symm_apply_apply,
    finProdFinEquiv_apply_val, Fin.val_natAdd]
  rw [eval_digits_add_mul b.isLt]
  simp only [eval_affine]
  ring

/-- Skipping the fixed-width header of each record preserves the order of the value wires. -/
theorem strictMono_answerWiringExpr (h width : ℕ) : StrictMono (answerWiringExpr h width).eval := by
  intro a b hab
  by_cases hw : width = 0
  · simpa only [answerWiringExpr, hw, ↓reduceIte, eval, one_mul, Nat.add_zero] using hab
  have hd : h * (a / width) ≤ h * (b / width) := Nat.mul_le_mul_left h (Nat.div_le_div_right hab.le)
  have ha := Nat.mod_add_div a width
  have hb := Nat.mod_add_div b width
  simp only [answerWiringExpr, ite_eq_right hw, eval, Nat.add_mul, one_mul]
  omega

end Cslib.Circuits.Boolean.DagBroadcast
