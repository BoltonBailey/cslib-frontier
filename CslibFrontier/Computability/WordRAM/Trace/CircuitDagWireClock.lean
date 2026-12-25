/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagWireSort
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterGraph
public import CslibFrontier.Computability.WordRAM.Trace.WriterCommandMemory

/-!
# Arithmetic descriptions of the clock and checker wirings

The clocks and memory checkers of the augmented public circuit are glued by wirings and
two-constant substitutions that interleave per-tick blocks. A circuit DAG stores each of them
as a wire or substitution expression of constant size, independent of the number of ticks:

* `Circuit.rowPins` (used by `PublicClock.join`) interleaves two block streams: `rowPinsExpr`;
* `PublicBuses.prefixPins` and `PublicBuses.headerPins` keep the first wires: `idE`;
* `PublicBuses.regPins` reads the low words of the register columns: `regPinsExpr`;
* `EventOutput.probePins` reads the probe bits of each event row: `probePinsExpr`;
* `EventOutput.writerInputs` feeds the writer's checker its command sources, probes and final
  read claims: `writerInputsExpr`, with the command sources
  `PublicCount.writerSourceIndex` described by `writerSourceExpr`;
* the substitutions `Jobs.readTracePins` (final reads at consecutive addresses) and
  `Jobs.commandPins` (command writes at the source addresses) build each row with
  `Jobs.claimRowPins` from a constant tag, the address bits `BitString.highBits` and a claimed
  input: `readTraceExpr`, `commandExpr`.

Each expression evaluates to the wire map it describes, so a DAG node storing it realizes the
corresponding typed circuit. The fanout and non-degeneracy lemmas bound the expressions for the
structural preimage bounds of wire expressions.

## Main definitions

* `DagWires.rowPinsExpr`, `DagWires.regPinsExpr`, `DagWires.probePinsExpr`,
  `DagWires.writerSourceExpr`, `DagWires.writerInputsExpr`: wire expressions.
* `DagWires.readTraceExpr`, `DagWires.commandExpr`: substitution expressions.

## Main results

* `Dag.realizes_rowPins`, `Dag.realizes_prefixPins`, `Dag.realizes_headerPins`,
  `Dag.realizes_regPins`, `Dag.realizes_probePins`: the wiring nodes.
* `DagWires.eval_readTraceExpr`, `DagWires.eval_commandExpr`: the checker substitutions.
* `DagWires.exists_readTraceExpr_eval_eq_inr`, `DagWires.exists_commandExpr_eval_eq_inr`: every
  two consecutive read rows, and every command row with a clear address bit, output both
  constants in their tag and address columns.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr EventOutput PublicBuses PublicCount

/-- `Circuit.rowPins q n ticks`: block `p` is the `p`-th block of width `q`, then of width `n`. -/
def rowPinsExpr (q n ticks : ℕ) : WireExpr :=
  cond (q + n) q (digits (q + n) (affine q 0) idE) (digits (q + n) (affine n (ticks * q)) idE)

/-- `regPins r w k`: bit `i` of register `j` is bit `i` of column `j + 2` of a row. -/
def regPinsExpr (w k : ℕ) : WireExpr := digits w (affine k (2 * k)) idE

/-- `probePins checks t w`: the probe bits of event row `p` after the `checks` outputs. -/
def probePinsExpr (checks w : ℕ) : WireExpr :=
  digits (probeWidth w) (affine (outputWidth w) checks) idE

/-- The command sources `writerSourceIndex r w t`: three designated outputs per tick. -/
def writerSourceExpr (r w t : ℕ) : WireExpr :=
  digits 3 (affine (outputWidth w) (t * ((r + 2) * 1) + probeWidth w)) idE

/-- `writerInputs d o c u w n source`, given a description `src` of `source`. -/
def writerInputsExpr (d o c u w : ℕ) (src : WireExpr) : WireExpr :=
  cond 0 d src (cond 0 (u * probeWidth (w + 1))
    (digits (probeWidth (w + 1)) (affine (outputWidth (w + 1)) (o + c)) idE)
    (shiftE (o + (c + u * outputWidth (w + 1)))))

/-- `readTracePins addr` for final read addresses `addr i = base + i`: the writer's probe rows,
then one read row per final read with tag `false`, the address bits and the claimed bit. -/
def readTraceExpr (a w u base : ℕ) : SubstExpr :=
  let R := (a + (w + 1)) + 1
  .cond 0 (u * R) (.inp idE)
    (.cond R 1 (.const false)
      (.cond R a (.bit (digits R (affine 1 base) (affine 0 0)) (a - 1) (modE R))
        (.cond R w (.const false) (.inp (digits R (affine 1 (u * R)) (affine 0 0))))))

/-- `commandPins src` for command sources described by `src`: one write row per command with
tag `true`, the source address bits and the command bit, then the writer's probe rows and the
final read claims. -/
def commandExpr (a w d u : ℕ) (src : WireExpr) : SubstExpr :=
  let R := (a + (w + 1)) + 1
  .cond 0 ((d + u) * R)
    (.cond 0 (d * R)
      (.cond R 1 (.const true)
        (.cond R a (.bit (comp src (divE R)) (a - 1) (modE R))
          (.cond R w (.const false) (.inp (divE R)))))
      (.inp (shiftE d)))
    (.inp (shiftE (d + u * R)))

private theorem eval_rowPinsExpr (q n ticks : ℕ) (j : Fin (ticks * (q + n))) :
    (rowPinsExpr q n ticks).eval j = (Circuit.rowPins q n ticks j).val := by
  obtain ⟨⟨p, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Circuit.rowPins, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, rowPinsExpr]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) b <;>
    simp (disch := omega) only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, finProdFinEquiv_apply_val, eval_cond_of_lt, eval_cond_add,
      eval_digits_add_mul, eval_affine] <;>
    ring

private theorem eval_regPinsExpr {r w k : ℕ} (h : w ≤ k) (u : Fin (r * w)) :
    (regPinsExpr w k).eval u = (regPins r w k h u).val := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective u
  simp only [regPins, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, regPinsExpr,
    Fin.val_succ, Fin.val_castLE]
  rw [eval_digits_add_mul i.isLt]
  simp only [eval_affine]
  ring

private theorem eval_probePinsExpr (checks t w : ℕ) (i : Fin (t * probeWidth w)) :
    (probePinsExpr checks w).eval i = (probePins checks t w i).val := by
  rw [probePins_val, probePinsExpr, eval_digits]
  simp only [eval_affine]
  ring

/-- `writerSourceExpr` describes the command sources `writerSourceIndex`. -/
theorem eval_writerSourceExpr (r w t : ℕ) (i : Fin (t * 3)) :
    (writerSourceExpr r w t).eval i = (writerSourceIndex r w t i).val := by
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [writerSourceIndex, Equiv.symm_apply_apply, physicalCommandIndex_val,
    finProdFinEquiv_apply_val, writerSourceExpr]
  rw [eval_digits_add_mul s.isLt]
  simp only [eval_affine]
  ring

/-- `writerInputsExpr` describes `writerInputs` whenever `src` describes the command sources. -/
theorem eval_writerInputsExpr {d o c u w n : ℕ} (source : Fin d → Fin o) {src : WireExpr}
    (hsrc : ∀ i : Fin d, src.eval i = (source i).val) (j : Fin (d + (u * probeWidth (w + 1) + n))) :
    (writerInputsExpr d o c u w src).eval j = (writerInputs d o c u w n source j).val := by
  simp only [writerInputsExpr, writerInputs]
  refine Fin.addCases (fun i => ?_) (fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j) j
  all_goals
    simp (disch := omega) only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, eval_cond_zero_of_lt, eval_cond_zero_add, hsrc, probePins_val, eval_digits,
      eval_affine]
  all_goals ring

/-! #### Fanout and non-degeneracy of the wiring expressions -/

/-- `rowPinsExpr` has fanout at most twice the block width, plus two. -/
theorem fanout_rowPinsExpr (q n ticks : ℕ) :
    (rowPinsExpr q n ticks).fanout ≤ 2 * (q + n) + 2 := by
  simp only [rowPinsExpr, WireExpr.fanout]
  split_ifs <;> omega

/-- `rowPinsExpr` is non-degenerate when both block widths are positive. -/
theorem nondeg_rowPinsExpr {q n : ℕ} (ticks : ℕ) (hq : 0 < q) (hn : 0 < n) :
    (rowPinsExpr q n ticks).Nondeg := by
  simp [rowPinsExpr, Nondeg, *]

/-- `regPinsExpr w k` has fanout at most `w + 1`. -/
theorem fanout_regPinsExpr (w k : ℕ) : (regPinsExpr w k).fanout ≤ w + 1 := by
  simp only [regPinsExpr, WireExpr.fanout]
  split_ifs <;> omega

/-- `regPinsExpr w k` is non-degenerate when the column width is positive. -/
theorem nondeg_regPinsExpr {w k : ℕ} (hk : 0 < k) : (regPinsExpr w k).Nondeg := by
  simp [regPinsExpr, Nondeg, *]

/-- `probePinsExpr checks w` has fanout the probe width. -/
theorem fanout_probePinsExpr (checks w : ℕ) :
    (probePinsExpr checks w).fanout = probeWidth w := by
  simp [probePinsExpr, WireExpr.fanout, probeWidth]

/-- `probePinsExpr` is non-degenerate. -/
theorem nondeg_probePinsExpr (checks w : ℕ) : (probePinsExpr checks w).Nondeg := by
  simp [probePinsExpr, Nondeg]

/-- `writerSourceExpr` is non-degenerate. -/
theorem nondeg_writerSourceExpr (r w t : ℕ) : (writerSourceExpr r w t).Nondeg := by
  simp [writerSourceExpr, Nondeg]

/-- With the physical command sources, `writerInputsExpr` has fanout the probe width plus four. -/
theorem fanout_writerInputsExpr (d o c u w : ℕ) (r t : ℕ) :
    (writerInputsExpr d o c u w (writerSourceExpr r (w + 1) t)).fanout =
      4 + probeWidth (w + 1) := by
  simp [writerInputsExpr, writerSourceExpr, WireExpr.fanout, probeWidth]
  omega

/-- `writerInputsExpr` is non-degenerate when its source description is. -/
theorem nondeg_writerInputsExpr (d o c u w : ℕ) {src : WireExpr} (hs : src.Nondeg) :
    (writerInputsExpr d o c u w src).Nondeg := by
  simp [writerInputsExpr, Nondeg, hs]

/-- `readTraceExpr` has fanout at most one more than the row width. -/
theorem fanout_readTraceExpr (a w u base : ℕ) :
    (readTraceExpr a w u base).fanout ≤ 1 + ((a + (w + 1)) + 1) := by
  simp [readTraceExpr, SubstExpr.fanout, WireExpr.fanout]

/-- `readTraceExpr` is non-degenerate. -/
theorem nondeg_readTraceExpr (a w u base : ℕ) : (readTraceExpr a w u base).Nondeg := by
  simp [readTraceExpr, SubstExpr.Nondeg, Nondeg]

/-- `commandExpr` has fanout at most two more than the row width. -/
theorem fanout_commandExpr (a w d u : ℕ) (src : WireExpr) :
    (commandExpr a w d u src).fanout ≤ 2 + ((a + (w + 1)) + 1) := by
  simp only [commandExpr, SubstExpr.fanout, WireExpr.fanout]
  split_ifs <;> omega

/-- `commandExpr` is non-degenerate. -/
theorem nondeg_commandExpr (a w d u : ℕ) (src : WireExpr) : (commandExpr a w d u src).Nondeg := by
  simp [commandExpr, SubstExpr.Nondeg, Nondeg]

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires

namespace Cslib.Circuits.Boolean.Dag

open WireExpr Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open DagWires EventOutput PublicBuses

variable {S F : Type*} [DagSubstMap S] [DagCodeFamily F] {D : Dag WireExpr S F} {i : ℕ}

/-- The interleaving `Circuit.rowPins`, used by `PublicClock.join`. -/
theorem realizes_rowPins {q n ticks : ℕ}
    (h : D.nodes[i]? = some (.wire (ticks * q + ticks * n) (ticks * (q + n))
      (rowPinsExpr q n ticks))) :
    D.Realizes i (Circuit.wiring signature (Circuit.rowPins q n ticks)) :=
  realizes_wiring _ h fun j => eval_rowPinsExpr q n ticks j

/-- The predecessor rows of `PublicBuses.shiftRows` keep their wire numbers. -/
theorem realizes_prefixPins {Dw t : ℕ}
    (h : D.nodes[i]? = some (.wire (Dw + t * Dw) (t * Dw) idE)) :
    D.Realizes i (Circuit.wiring signature (prefixPins Dw t)) :=
  realizes_wiring_shift (b := 0) _ (fun _ => by simp [prefixPins]) h

/-- The header columns of `PublicBuses.prepare` keep their wire numbers. -/
theorem realizes_headerPins {r k : ℕ}
    (h : D.nodes[i]? = some (.wire ((r + 2) * k) (2 * k) idE)) :
    D.Realizes i (Circuit.wiring signature (headerPins r k)) :=
  realizes_wiring_shift (b := 0) _ (fun _ => by simp [headerPins]) h

/-- The register words of `PublicBuses.prepare`. -/
theorem realizes_regPins {r w k : ℕ} (hw : w ≤ k)
    (h : D.nodes[i]? = some (.wire ((r + 2) * k) (r * w) (regPinsExpr w k))) :
    D.Realizes i (Circuit.wiring signature (regPins r w k hw)) :=
  realizes_wiring _ h fun u => eval_regPinsExpr hw u

/-- The probe bits read by `EventOutput.checkMemory`. -/
theorem realizes_probePins {checks t w : ℕ}
    (h : D.nodes[i]? = some (.wire (checks + t * outputWidth w) (t * probeWidth w)
      (probePinsExpr checks w))) :
    D.Realizes i (Circuit.wiring signature (probePins checks t w)) :=
  realizes_wiring _ h fun j => eval_probePinsExpr checks t w j

end Cslib.Circuits.Boolean.Dag

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr Jobs

-- Read and command rows are both `claimRowPins` rows. Only their tag, address source
-- and the location of the claimed input differ.
private theorem eval_claimRow {a w inputs : ℕ} (tag : Bool) (addr : Fin (2 ^ a))
    (claim : Fin inputs) (row : ℕ) (src : WireExpr) (offset : ℕ)
    (k : Fin ((a + (w + 1)) + 1))
    (haddr : ∀ s : Fin a, src.eval (s.val + ((a + (w + 1)) + 1) * row) = addr.val)
    (hclaim : row + offset = claim.val) :
    let R := (a + (w + 1)) + 1
    (SubstExpr.cond R 1 (.const tag)
      (.cond R a (.bit src (a - 1) (modE R))
        (.cond R w (.const false) (.inp (digits R (affine 1 offset) (affine 0 0)))))).eval
        (k.val + R * row) =
      (claimRowPins (w := w) tag addr claim k).map Fin.val id := by
  intro R
  unfold claimRowPins
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Fin.val_zero, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  rw [Fin.val_succ, Nat.add_comm k.val 1, SubstExpr.eval_cond_add (by omega), Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_bit, haddr, eval_digits_add_mul (by omega)]
    simp [eval_affine, BitString.highBits_apply_testBit addr.isLt, Fin.val_rev,
      Nat.sub_sub, Nat.add_comm]
  rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right]
  by_cases hs : s = Fin.last w
  · subst s
    rw [Fin.val_last, show w + R * row = w + 0 + R * row by rfl,
      SubstExpr.eval_cond_add (by omega), ite_eq_left rfl, SubstExpr.eval_inp,
      eval_digits_add_mul (by omega)]
    simp [eval_affine, hclaim]
  · have hw : s.val < w := by simpa using Fin.val_lt_last hs
    rw [SubstExpr.eval_cond_of_lt hw, ite_eq_right hs]
    rfl

/-- `readTraceExpr a w u base` describes the final reads' substitution `readTracePins addr` for
consecutive read addresses `addr i = base + i`. -/
theorem eval_readTraceExpr {a w u n base : ℕ} (addr : Fin n → Fin (2 ^ a))
    (haddr : ∀ i, (addr i).val = base + i) (j : Fin ((u + n) * ((a + (w + 1)) + 1))) :
    (readTraceExpr a w u base).eval j =
      (readTracePins (w := w) (u := u) addr j).map Fin.val id := by
  obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [readTracePins, BitString.blocksEquiv_symm_apply,
    Equiv.symm_apply_apply, finProdFinEquiv_apply_val, readTraceExpr]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · simp only [Fin.append_left, Fin.val_castAdd]
    rw [SubstExpr.eval_cond_zero_of_lt
      ((Nat.add_mul_lt_mul_of_lt_of_lt k.isLt p.isLt).trans_eq (Nat.mul_comm ..))]
    simp
  rw [Fin.append_right, Fin.val_natAdd, show (k : ℕ) + (a + (w + 1) + 1) * (u + p) =
    u * (a + (w + 1) + 1) + (k + (a + (w + 1) + 1) * p) by ring, SubstExpr.eval_cond_zero_add]
  refine eval_claimRow false (addr p) (Fin.natAdd _ p) p _ _ k ?_ ?_
  · intro s
    rw [eval_digits_add_mul (by omega), haddr]
    simp [eval_affine, Nat.add_comm]
  · simp [Nat.add_comm]

/-- `commandExpr a w d u srcE` describes the command writes' substitution `commandPins src` when
`srcE` evaluates to the command sources `src`, such as `writerSourceIndex` (described by
`writerSourceExpr`). -/
theorem eval_commandExpr {a w d u n : ℕ} (src : Fin d → Fin (2 ^ a)) {srcE : WireExpr}
    (hsrc : ∀ i : Fin d, srcE.eval i = (src i).val)
    (j : Fin ((d + u) * ((a + (w + 1)) + 1) + n)) :
    (commandExpr a w d u srcE).eval j =
      (commandPins (w := w) (u := u) (n := n) src j).map Fin.val id := by
  simp only [commandPins, commandExpr]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  swap
  · rw [Fin.addCases_right, Fin.val_natAdd, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, Fin.val_natAdd, Sum.inl.injEq]
    ring
  rw [Fin.addCases_left, Fin.val_castAdd, SubstExpr.eval_cond_zero_of_lt j.isLt]
  obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  swap
  · rw [Fin.append_right, Fin.val_natAdd, show (k : ℕ) + (a + (w + 1) + 1) * (d + p) =
      d * (a + (w + 1) + 1) + (k + (a + (w + 1) + 1) * p) by ring, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, Fin.val_natAdd, Fin.val_castAdd,
      finProdFinEquiv_apply_val, Sum.inl.injEq]
    ring
  rw [Fin.append_left, Fin.val_castAdd, SubstExpr.eval_cond_zero_of_lt
    ((Nat.add_mul_lt_mul_of_lt_of_lt k.isLt p.isLt).trans_eq (Nat.mul_comm ..))]
  refine eval_claimRow true (src p) (Fin.castAdd _ p) p _ 0 k ?_ rfl
  intro s
  rw [eval_comp, eval_digits_add_mul (by omega)]
  simpa [eval_affine] using hsrc p

/-- Read row `j` of `readTraceExpr a w u base` has the address `base + j`. If `1 ≤ a`, then each
constant `b` is output in the tag or address columns of read row `j` or `j + 1`: `false` as the
tag of row `j`, and `true` as the lowest address bit of whichever of `base + j` and `base + j + 1`
is odd. -/
theorem exists_readTraceExpr_eval_eq_inr {a w u base : ℕ} (ha : 1 ≤ a) (j : ℕ) (b : Bool) :
    ∃ i < 2, ∃ col < 1 + a,
      (readTraceExpr a w u base).eval (col + ((a + (w + 1)) + 1) * (u + (j + i))) = .inr b := by
  set R := (a + (w + 1)) + 1
  have skip (col i : ℕ) : col + R * (u + (j + i)) = u * R + (col + R * (j + i)) := by ring
  unfold readTraceExpr; dsimp only
  cases b with
  | false =>
    refine ⟨0, by omega, 0, by omega, ?_⟩
    rw [skip, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  | true =>
    obtain ⟨i, hi, hodd⟩ : ∃ i < 2, (base + (j + i)) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (base + j) with h | h
      exacts [⟨1, by omega, by omega⟩, ⟨0, by omega, by omega⟩]
    refine ⟨i, hi, 1 + (a - 1), by omega, ?_⟩
    rw [skip, SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_of_lt (by omega), SubstExpr.eval_bit,
      eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, Nat.add_comm _ base, Nat.testBit_zero, hodd]

/-- Command row `j < d` of `commandExpr a w d u src` has the source address `src.eval j`. If that
address is below `2 ^ a - 1`, so that one of its `a` low bits is clear, the row outputs each
constant `b` in its tag or address columns: `true` as its tag, `false` as a clear address bit. -/
theorem exists_commandExpr_eval_eq_inr {a w d u j : ℕ} {src : WireExpr} (hj : j < d)
    (hsrc : src.eval j < 2 ^ a - 1) (b : Bool) :
    ∃ col < 1 + a, (commandExpr a w d u src).eval (col + ((a + (w + 1)) + 1) * j) = .inr b := by
  set R := (a + (w + 1)) + 1
  have hlt {col : ℕ} (hc : col < R) : col + R * j < d * R :=
    (Nat.add_comm _ _).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt hj hc)
  have hlt' {col : ℕ} (hc : col < R) : col + R * j < (d + u) * R :=
    (hlt hc).trans_le (Nat.mul_le_mul_right R (Nat.le_add_right d u))
  unfold commandExpr; dsimp only
  cases b with
  | true =>
    refine ⟨0, by omega, ?_⟩
    rw [SubstExpr.eval_cond_zero_of_lt (hlt' (by omega)),
      SubstExpr.eval_cond_zero_of_lt (hlt (by omega)), SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  | false =>
    obtain ⟨bit, hbit, htest⟩ : ∃ bit < a, (src.eval j).testBit bit = false := by
      by_contra! h
      have hpow : 2 ^ a - 1 < 2 ^ a := Nat.sub_one_lt (Nat.two_pow_pos a).ne'
      refine hsrc.ne (Nat.eq_of_testBit_eq fun i => ?_)
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hi : i < a
      · simpa [hi] using h i hi
      · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hi)
        simp [hi, Nat.testBit_lt_two_pow ((hsrc.trans hpow).trans_le hle)]
    refine ⟨1 + (a - 1 - bit), by omega, ?_⟩
    rw [SubstExpr.eval_cond_zero_of_lt (hlt' (by omega)),
      SubstExpr.eval_cond_zero_of_lt (hlt (by omega)), SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_of_lt (by omega), SubstExpr.eval_bit, eval_comp,
      eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, show a - 1 - (a - 1 - bit) = bit by omega, htest]

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires
