/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExpr
public import CslibFrontier.Computability.WordRAM.Trace.EventClock
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import Mathlib.Tactic.Ring

/-!
# Arithmetic descriptions of the fetch and emitter nodes

Besides the clock and checker wirings, a circuit DAG for the augmented public circuit stores
one more substitution and one more wiring as single expressions of constant size:

* `compactLookup` reads the program slots at every program counter in one batch lookup, which
  starts with the substitution `batchOrCircuit.substitution`. It lays out the request rows, one
  source row per program counter with the opcode and operand bits of its slot, and the padding
  rows.
  `DagWires.compactLookupSubstExpr` describes it from the four columns `DagWires.programColumn`
  of the program table, read by `SubstExpr.advLsb` nodes.
* `EventOutput.emitterPins` reads the status and packet of a comparison row:
  `DagWires.emitterPinsExpr`.

## Main definitions

* `DagWires.programColumn`: a column of the padded program table.
* `DagWires.compactLookupSubstExpr`: a substitution expression.
* `DagWires.emitterPinsExpr`: a wire expression.

## Main results

* `DagWires.eval_compactLookupSubstExpr`: the substitution of `compactLookup`.
* `DagWires.exists_compactLookupSubstExpr_eval_eq_inr`: every pair of rows of
  `DagWires.compactLookupSubstExpr` outputs both constants.
* `DagWires.eval_emitterPinsExpr`: the wire map `EventOutput.emitterPins`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr Jobs OutputBuses EventOutput
open BitonicSort (arity)

/-! ### Instruction fetch -/

/-- Column `f` of the program table read by `compactLookup`: one entry for each of the
`2 ^ pcBits p.length` program counters, where a counter past the end reads `fields none`. -/
@[expose] def programColumn {r : ℕ} (p : List (Instruction .exact r)) (f : Uniform.Record → ℕ) :
    List ℕ :=
  (List.range (2 ^ pcBits p.length)).map fun s => f (fields p[s]?)

/-- The substitution at the start of `compactLookup`, for `pcBits progLen` key bits and the
program-table columns `opcodes`, `argsA`, `argsB` and `argsC`, which `SubstExpr.advLsb` nodes
read. Each row has the key bits, a tag bit and `5 + (w + (w + w))` value bits. The first
`ticks` rows are request rows, which read their key from the input. Source row `s` has key `s`,
tag bit zero and the bits of entry `s` of the columns as its value. The padding rows have a zero
key and value and tag bit one. `eval_compactLookupSubstExpr` identifies it when the columns are
`programColumn p f` and `progLen = p.length`. -/
@[expose] def compactLookupSubstExpr (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) : SubstExpr :=
  let k := pcBits progLen
  let v := 5 + (w + (w + w))
  let R := k + 1 + v
  let sources := 2 ^ k
  let queryKey : SubstExpr :=
    if k = 0 then .const false else .inp (digits R (affine k 0) idE)
  let queryRow : SubstExpr :=
    .cond R k queryKey (.cond R 1 (.const true) (.const false))
  let sourceVal : SubstExpr :=
    .cond R 5 (.advLsb 0 opcodes (divE R) (modE R))
      (.cond R w (.advLsb 0 argsA (divE R) (modE R))
        (.cond R w (.advLsb 0 argsB (divE R) (modE R))
          (.advLsb 0 argsC (divE R) (modE R))))
  let sourceRow : SubstExpr :=
    .cond R k (.bitLsb (divE R) (modE R)) (.cond R 1 (.const false) sourceVal)
  let padRow : SubstExpr :=
    .cond R k (.const false) (.cond R 1 (.const true) (.const false))
  .cond 0 (ticks * R) queryRow (.cond 0 (sources * R) sourceRow padRow)

/-- `compactLookupSubstExpr` is non-degenerate. -/
theorem nondeg_compactLookupSubstExpr (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    (compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).Nondeg := by
  unfold compactLookupSubstExpr
  dsimp only
  by_cases hk : pcBits progLen = 0
  · simp [hk, SubstExpr.Nondeg]
  · simp [hk, SubstExpr.Nondeg, Nondeg]; omega

/-- `compactLookupSubstExpr` has fanout at most the row width. -/
theorem fanout_compactLookupSubstExpr (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    (compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).fanout ≤
      pcBits progLen + 1 + (5 + (w + (w + w))) := by
  unfold compactLookupSubstExpr; dsimp only
  by_cases hk : pcBits progLen = 0 <;> simp [hk, SubstExpr.fanout, fanout]

/-- Every pair of rows `2 * q` and `2 * q + 1` of `compactLookupSubstExpr` outputs both
constants: `false` at a source row's tag bit or the first value bit of a request or padding row,
and `true` at a request or padding row's tag bit or a set key bit of a nonzero source row. -/
theorem exists_compactLookupSubstExpr_eval_eq_inr (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) (b : Bool) (q : ℕ) :
    let R := pcBits progLen + 1 + (5 + (w + (w + w)))
    ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧
      (compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).eval u = .inr b := by
  intro R
  set k := pcBits progLen
  have before {row stop col : ℕ} (hr : row < stop) (hc : col < R) : col + R * row < stop * R :=
    (Nat.add_comm _ _).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt hr hc)
  have skip (start row col : ℕ) (h : start ≤ row) :
      col + R * row = start * R + (col + R * (row - start)) := by
    rw [Nat.mul_sub, Nat.mul_comm start]; have := Nat.mul_le_mul_left R h; omega
  suffices ∃ row col, 2 * q ≤ row ∧ row < 2 * q + 2 ∧ col < R ∧
      (compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).eval
        (col + R * row) = .inr b by
    obtain ⟨row, col, hlo, hhi, hc, he⟩ := this
    exact ⟨col + R * row, (Nat.mul_le_mul_right R hlo).trans
      ((Nat.mul_comm row R).trans_le (Nat.le_add_left _ _)), before hhi hc, he⟩
  have evalPad (e : SubstExpr) (r : ℕ) :
      (SubstExpr.cond R k e (.cond R 1 (.const true) (.const false))).eval (k + 1 + R * r) =
        .inr false := by
    rw [SubstExpr.eval_cond_add (by omega), show 1 + R * r = 1 + 0 + R * r from rfl,
      SubstExpr.eval_cond_add (by omega)]
    rfl
  have evalTag (e : SubstExpr) (r : ℕ) :
      (SubstExpr.cond R k e (.cond R 1 (.const true) (.const false))).eval (k + 0 + R * r) =
        .inr true := by
    rw [SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  unfold compactLookupSubstExpr; dsimp only
  cases b with
  | false =>
    by_cases hq : 2 * q < ticks
    · refine ⟨2 * q, k + 1, le_rfl, by omega, by omega, ?_⟩
      rw [SubstExpr.eval_cond_zero_of_lt (before hq (by omega)), evalPad]
    by_cases hs : 2 * q < ticks + 2 ^ k
    · refine ⟨2 * q, k + 0, le_rfl, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_zero_of_lt (before (stop := 2 ^ k) (by omega) (by omega)),
        SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
      rfl
    · refine ⟨2 * q, k + 1, le_rfl, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        skip (2 ^ k) _ _ (by omega), SubstExpr.eval_cond_zero_add, evalPad]
  | true =>
    by_cases hq : 2 * q < ticks
    · refine ⟨2 * q, k + 0, le_rfl, by omega, by omega, ?_⟩
      rw [SubstExpr.eval_cond_zero_of_lt (before hq (by omega)), evalTag]
    by_cases hp : ticks + 2 ^ k ≤ 2 * q + 1
    · refine ⟨2 * q + 1, k + 0, by omega, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        skip (2 ^ k) _ _ (by omega), SubstExpr.eval_cond_zero_add, evalTag]
    · obtain ⟨bit, htest⟩ := Nat.exists_testBit_of_ne_zero (x := 2 * q + 1 - ticks) (by omega)
      have hbitLt : bit < k := (Nat.pow_lt_pow_iff_right (by decide)).1
        ((Nat.ge_two_pow_of_testBit htest).trans_lt (by omega))
      refine ⟨2 * q + 1, bit, by omega, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_zero_of_lt (before (stop := 2 ^ k) (by omega) (by omega)),
        SubstExpr.eval_cond_of_lt hbitLt, SubstExpr.eval_bitLsb,
        eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
      simp only [eval_affine, one_mul, zero_mul, Nat.add_zero, Nat.zero_add, htest]

/-- Row template shared by the three kinds of rows: `k` key bits, a tag bit `b` and `v` value
bits, at row `j` of width `R = k + 1 + v`. -/
private theorem eval_lookupRow {k v j : ℕ} (key value : SubstExpr) (b : Bool) {α : Type}
    (kf : Fin k → α ⊕ Bool) (vf : Fin v → α ⊕ Bool) {g : α → ℕ} (c : Fin (k + 1 + v))
    (hk : ∀ kb : Fin k, key.eval (kb.val + (k + 1 + v) * j) = (kf kb).map g id)
    (hv : ∀ vb : Fin v, value.eval (vb.val + (k + 1 + v) * j) = (vf vb).map g id) :
    (SubstExpr.cond (k + 1 + v) k key (.cond (k + 1 + v) 1 (.const b) value)).eval
        (c.val + (k + 1 + v) * j) =
      (Fin.append (Fin.snoc kf (.inr b)) vf c).map g id := by
  refine Fin.addCases (fun hd => ?_) (fun vb => ?_) c
  · refine Fin.lastCases ?_ (fun kb => ?_) hd
    · simp only [Fin.val_castAdd, Fin.val_last, Fin.append_left, Fin.snoc_last, Sum.map_inr,
        id_eq]
      rw [show k + (k + 1 + v) * j = k + 0 + (k + 1 + v) * j from rfl,
        SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
      rfl
    · simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.append_left, Fin.snoc_castSucc]
      rw [SubstExpr.eval_cond_of_lt kb.isLt, hk kb]
  · simp only [Fin.val_natAdd, Fin.append_right]
    rw [Nat.add_assoc k 1 vb.val, SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_add (by omega), hv vb]

/-- The value bits of source row `src`, in a row of width `R`: the opcode and operand bits of
program slot `src`. -/
private theorem eval_sourceVal {r R : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (src : Fin (2 ^ pcBits p.length)) {j : ℕ} (hj : j < 5 + (w + (w + w)))
    (hR : 5 + (w + (w + w)) ≤ R) :
    (SubstExpr.cond R 5 (.advLsb 0 (programColumn p (·.opcode)) (divE R) (modE R))
        (.cond R w (.advLsb 0 (programColumn p (·.first)) (divE R) (modE R))
          (.cond R w (.advLsb 0 (programColumn p (·.second)) (divE R) (modE R))
            (.advLsb 0 (programColumn p (·.third)) (divE R) (modE R))))).eval (j + R * src.val) =
      .inr (instructionBit w (fields p[src.val]?) j) := by
  have field (f : Uniform.Record → ℕ) {j : ℕ} (hj : j < R) :
      (SubstExpr.advLsb 0 (programColumn p f) (divE R) (modE R)).eval (j + R * src.val) =
        .inr ((f (fields p[src.val]?)).testBit j) := by
    simp [SubstExpr.eval_advLsb, programColumn, eval_digits_add_mul hj,
      List.getD_eq_getElem?_getD, src.isLt]
  have step {m j : ℕ} {e₁ e₂ : SubstExpr} {b₁ b₂ : Bool}
      (h₁ : j < m → e₁.eval (j + R * src.val) = .inr b₁)
      (h₂ : ¬ j < m → e₂.eval (j - m + R * src.val) = .inr b₂) (hj : j < R) :
      (SubstExpr.cond R m e₁ e₂).eval (j + R * src.val) = .inr (if j < m then b₁ else b₂) := by
    by_cases hlt : j < m
    · rw [ite_eq_left hlt, SubstExpr.eval_cond_of_lt hlt, h₁ hlt]
    · rw [ite_eq_right hlt, show j + R * src.val = m + (j - m) + R * src.val by omega,
        SubstExpr.eval_cond_add (by omega), h₂ hlt]
  exact step (fun _ => field _ (by omega)) (fun _ =>
    step (fun _ => field _ (by omega)) (fun _ =>
      step (fun _ => field _ (by omega)) (fun _ => field _ (by omega)) (by omega))
      (by omega)) (by omega)

/-- `compactLookupSubstExpr` with the columns of the program table describes the substitution
of `compactLookup w ticks p`, in the form `compactLookup_eq_bits` gives it. -/
theorem eval_compactLookupSubstExpr {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (i : Fin (arity (batchLookupCircuit.depth ticks (pcBits p.length)) *
      (pcBits p.length + 1 + (5 + (w + (w + w)))))) :
    (compactLookupSubstExpr w ticks p.length (programColumn p (·.opcode))
        (programColumn p (·.first)) (programColumn p (·.second)) (programColumn p (·.third))).eval
        i.val =
      (batchOrCircuit.substitution
        (fun s : Fin (2 ^ pcBits p.length) =>
          Sum.inr ∘ (BitString.equivFin _).symm s)
        (fun s => Sum.inr ∘
          (fun a (b : Fin (5 + (w + (w + w)))) =>
            instructionBit w (fields p[(BitString.equivFin _ a).val]?) b.val)
            ((BitString.equivFin _).symm s))
        (fun req b => Sum.inl (finProdFinEquiv (req, b)))
        (batchLookupCircuit.add_padding_eq_arity ticks (pcBits p.length))
        i).map Fin.val id := by
  have hpad := batchLookupCircuit.add_padding_eq_arity ticks (pcBits p.length)
  obtain ⟨⟨row, col⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨row', rfl⟩ := (finCongr hpad).surjective row
  simp only [batchOrCircuit.substitution, Equiv.symm_apply_apply, finProdFinEquiv_apply_val,
    finCongr_apply, Fin.val_cast, Fin.cast_cast, Fin.cast_refl, id_eq]
  unfold compactLookupSubstExpr
  dsimp only
  let k := pcBits p.length
  let R := k + 1 + (5 + (w + (w + w)))
  have inside {count : ℕ} (j : Fin count) : col.val + R * j.val < count * R :=
    (Nat.add_mul_lt_mul_of_lt_of_lt col.isLt j.isLt).trans_eq (Nat.mul_comm ..)
  refine Fin.addCases (fun req => ?_) (Fin.addCases (fun src => ?_) (fun pd => ?_)) row'
  · simp only [Fin.val_castAdd, batchOrCircuit.rows, Fin.append_left]
    rw [SubstExpr.eval_cond_zero_of_lt (inside req)]
    refine eval_lookupRow _ _ true _ _ col (fun kb => ?_) (fun _ => rfl)
    simp only [Sum.map_inl, finProdFinEquiv_apply_val]
    rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt kb.isLt)), SubstExpr.eval_inp,
      eval_digits_add_mul (by omega : kb.val < R)]
    simp only [eval_affine, Sum.inl.injEq]
    ring
  · simp only [Fin.val_natAdd, Fin.val_castAdd, batchOrCircuit.rows, Fin.append_right,
      Fin.append_left]
    rw [show col.val + R * (ticks + src.val) = ticks * R + (col.val + R * src.val) by ring,
      SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_of_lt (inside src)]
    refine eval_lookupRow _ _ false _ _ col (fun kb => ?_) (fun vb => ?_)
    · simp only [Function.comp_apply, Sum.map_inr, id_eq, SubstExpr.eval_bitLsb]
      rw [eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
      simp [BitString.equivFin_symm_apply]
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.map_inr, id_eq]
      exact eval_sourceVal w p src vb.isLt (by omega)
  · simp only [Fin.val_natAdd, batchOrCircuit.rows, Fin.append_right, Function.comp_apply,
      Sum.map_inr, id_eq]
    rw [show col.val + R * (ticks + (2 ^ k + pd.val)) =
          ticks * R + (2 ^ k * R + (col.val + R * pd.val)) by ring,
      SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]
    refine (eval_lookupRow _ _ true (α := ℕ) (fun _ => .inr false) (fun _ => .inr false)
      (g := id) col (fun _ => rfl) (fun _ => rfl)).trans ?_
    exact Fin.addCases (Fin.lastCases (by simp) fun _ => by simp) (fun _ => by simp) col

/-! ### Event emitter -/

/-- The wire map `EventOutput.emitterPins r w k`: output `i < k`, a status wire, reads input
`actionWidth r w + i`, and output `k + j`, a packet wire, reads input `j`. -/
@[expose] def emitterPinsExpr (r w k : ℕ) : WireExpr :=
  cond 0 k (shiftE (actionWidth r w)) idE

/-- `emitterPinsExpr` is non-degenerate. -/
theorem nondeg_emitterPinsExpr (r w k : ℕ) : (emitterPinsExpr r w k).Nondeg := by
  simp [emitterPinsExpr, Nondeg]

/-- `emitterPinsExpr` has fanout two. -/
theorem fanout_emitterPinsExpr (r w k : ℕ) : (emitterPinsExpr r w k).fanout = 2 := by
  simp [emitterPinsExpr, fanout]

/-- `emitterPinsExpr r w k` describes the wire map `EventOutput.emitterPins r w k`. -/
theorem eval_emitterPinsExpr (r w k : ℕ) (i : Fin (k + packetWidth w)) :
    (emitterPinsExpr r w k).eval i.val = (emitterPins r w k i).val := by
  rw [emitterPins_val, emitterPinsExpr]
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, eval_cond_zero_of_lt hi, eval_affine]
    omega
  · rw [ite_eq_right hi, show i.val = k + (i.val - k) by omega, eval_cond_zero_add, eval_affine]
    omega

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires
