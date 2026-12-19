/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.Circuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit

/-!
# Exact `SPCircuit` Embedding into `JetAnalyticCircuit`

This module embeds every unbounded fan-in arithmetic circuit `SPCircuit K N` as a division-free,
oracle-free, origin-well-formed `JetAnalyticCircuit K (Fin N)` of size `N + C.size`
(`JetAnalyticCircuit.ofSPCircuit`) computing `truncateTotalDegree D C.polynomial` at every
truncation degree `D` (`JetAnalyticCircuit.evalJet_ofSPCircuit`).
-/

public section

namespace Cslib.Circuits.Arithmetic.JetAnalyticCircuit

open MvPolynomial

universe u

variable {K : Type u}

private def spWireToFin {N g : ℕ} : Wire N g → Fin (N + g)
  | .input i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N g)⟩
  | .gate j => ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩

private def spFinToWire {N g : ℕ} (idx : Fin (N + g)) : Wire N g :=
  if h : idx.val < N then .input ⟨idx.val, h⟩
  else .gate ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩

private theorem spLine_wire_lt {N g : ℕ} {p : Program (sigmaPiSignature K) N g} {k : Fin g}
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) {r : Fin g} (hr : wires j = .gate r) :
    r < k := by
  have h : ∀ (l : Line (sigmaPiSignature K) N g), p.lines k = l →
      ∀ (j : Fin l.op.arity), l.wires j = .gate r → r < k := by
    rintro l rfl j hj
    exact p.lt_of_lines_wires_eq_gate k j r hj
  exact h ⟨op, wires⟩ hl j hr

private def spLineWireToFin {N g : ℕ} (p : Program (sigmaPiSignature K) N g) (k : Fin g)
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) : Fin (N + k.val) :=
  match hr : wires j with
  | .input i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N k.val)⟩
  | .gate r => ⟨N + r.val, Nat.add_lt_add_left (spLine_wire_lt hl j hr) N⟩

private def spGateAt [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) (idx : Fin (N + C.size)) :
    JetAnalyticGate K (Fin N) idx.val :=
  if h : idx.val < N then
    .var ⟨idx.val, h⟩
  else
    let k : Fin C.size := ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
    let castW (w : Fin (N + k.val)) : Fin idx.val :=
      ⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.add_sub_of_le (Nat.le_of_not_lt h))⟩
    match hl : C.program.lines k with
    | ⟨.const a, _⟩ => .const a
    | ⟨.add m c, _⟩ =>
        .sum 0 ((List.finRange m).map fun j => (castW (spLineWireToFin C.program k hl j), c j))
    | ⟨.mul m, _⟩ =>
        .prod 1 ((List.finRange m).map fun j => castW (spLineWireToFin C.program k hl j))

/-- Embed an unbounded fan-in arithmetic circuit `SPCircuit K N` as a division-free and
oracle-free `JetAnalyticCircuit K (Fin N)` with `N + C.size` nodes. -/
def ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) : JetAnalyticCircuit K (Fin N) where
  numNodes := N + C.size
  gates := spGateAt C
  output := spWireToFin (C.outputs 0)

/-- `ofSPCircuit C` has `N + C.size` nodes. -/
@[simp] theorem numNodes_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).numNodes = N + C.size := by rfl

/-- `ofSPCircuit C` has size `N + C.size`. -/
theorem size_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).size = N + C.size := by
  rw [size_eq, numNodes_ofSPCircuit]

private theorem spGateAt_flags [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (idx : Fin (N + C.size)) :
    (spGateAt C idx).isRegDiv = false ∧ (spGateAt C idx).isAnalyticOracle = false := by
  unfold spGateAt
  split_ifs
  · simp
  · dsimp only
    split <;> simp

/-- `ofSPCircuit C` is division-free. -/
theorem isDivFree_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).IsDivFree := by
  rw [isDivFree_iff]
  exact fun idx => (spGateAt_flags C idx).1

/-- `ofSPCircuit C` is oracle-free. -/
theorem isOracleFree_ofSPCircuit [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).IsOracleFree := by
  rw [isOracleFree_iff]
  exact fun idx => (spGateAt_flags C idx).2

/-- `ofSPCircuit C` is origin-well-formed at every truncation degree `D`. -/
theorem isOriginWellFormed_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N) :
    (ofSPCircuit C).IsOriginWellFormed D :=
  isOriginWellFormed_of_isDivFree_of_isOracleFree D
    (isDivFree_ofSPCircuit C) (isOracleFree_ofSPCircuit C)

private theorem spLineWireToFin_val {N g : ℕ} (p : Program (sigmaPiSignature K) N g) (k : Fin g)
    {op : SigmaPiOp K} {wires : Fin op.arity → Wire N g}
    (hl : p.lines k = ⟨op, wires⟩) (j : Fin op.arity) :
    (spLineWireToFin p k hl j).val = (spWireToFin (wires j)).val := by
  unfold spLineWireToFin
  split <;> rename_i hr <;> dsimp only <;> rw [hr] <;> rfl

private theorem spFinToWire_spWireToFin {N g : ℕ} (w : Wire N g) :
    spFinToWire (spWireToFin w) = w := by
  cases w with
  | input i => simp [spFinToWire, spWireToFin]
  | gate k =>
    have hnot : ¬ N + k.val < N := Nat.not_lt.mpr (Nat.le_add_right N k.val)
    simp [spFinToWire, spWireToFin, hnot]

private theorem spLineWireToFin_lt {N g : ℕ} {p : Program (sigmaPiSignature K) N g}
    {idx : Fin (N + g)} (h : ¬ idx.val < N) {op : SigmaPiOp K}
    {wires : Fin op.arity → Wire N g}
    (hl : p.lines ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩ =
      ⟨op, wires⟩) (j : Fin op.arity) :
    (spLineWireToFin p _ hl j).val < idx.val :=
  Nat.lt_of_lt_of_eq (spLineWireToFin p _ hl j).isLt (Nat.add_sub_of_le (Nat.le_of_not_lt h))

private theorem evalJetNode_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N)
    (idx : Fin (ofSPCircuit C).numNodes) :
    (ofSPCircuit C).evalJetNode D idx =
      truncateTotalDegree D
        (C.program.trace (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin N))) X
          (spFinToWire (idx.cast (numNodes_ofSPCircuit C)))) := by
  let trace := C.program.trace (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin N))) X
  induction idx using (measure (Fin.val : Fin (ofSPCircuit C).numNodes → ℕ)).wf.induction with
  | h idx ih =>
    rw [evalJetNode_eq]
    change (spGateAt C (idx.cast (numNodes_ofSPCircuit C))).evalJet D _ = _
    by_cases h : idx.val < N
    · simp [spGateAt, spFinToWire, h, Program.trace_input]
    · simp only [spGateAt, spFinToWire, Fin.val_cast, h, ↓reduceDIte]
      set k : Fin C.size := ⟨idx.val - N, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩
      have harg {op : SigmaPiOp K} {wires : Fin op.arity → Wire N C.size}
          (hl : C.program.lines k = ⟨op, wires⟩) (j : Fin op.arity) :
          (ofSPCircuit C).evalJetNode D
            ⟨(spLineWireToFin C.program k hl j).val,
              Nat.lt_trans (spLineWireToFin_lt (idx := idx.cast (numNodes_ofSPCircuit C)) h hl j)
                idx.isLt⟩ = truncateTotalDegree D (trace (wires j)) := by
        have hlt := spLineWireToFin_lt (idx := idx.cast (numNodes_ofSPCircuit C)) h hl j
        rw [ih _ hlt]
        have hfin : (⟨(spLineWireToFin C.program k hl j).val, Nat.lt_trans hlt idx.isLt⟩ :
            Fin (ofSPCircuit C).numNodes).cast (numNodes_ofSPCircuit C) = spWireToFin (wires j) :=
          Fin.ext (spLineWireToFin_val C.program k hl j)
        rw [hfin, spFinToWire_spWireToFin]
      split
      · rename_i a _ hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp [truncateTotalDegree_C]
      · rename_i m c wires hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp only [JetAnalyticGate.evalJet_sum, map_zero, zero_add, List.map_map,
          sigmaPiInterpretationWith_add, truncateTotalDegree_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, ← smul_eq_C_mul, truncateTotalDegree_smul]
        exact congrArg (c j • ·) (harg hl j)
      · rename_i m wires hl
        conv_rhs => rw [C.program.trace_gate, hl]
        simp only [JetAnalyticGate.evalJet_prod, map_one, one_mul, List.map_map,
          sigmaPiInterpretationWith_mul]
        conv_rhs => rw [Fin.prod_univ_def, truncateTotalDegree_list_prod, List.map_map]
        congr 2
        exact List.map_congr_left fun j _ => harg hl j

/-- Exact simulation theorem: `ofSPCircuit C` computes `truncateTotalDegree D C.polynomial` at
every truncation degree `D`. -/
theorem evalJet_ofSPCircuit [Field K] {N : ℕ} (D : ℕ) (C : SPCircuit K N) :
    (ofSPCircuit C).evalJet D = truncateTotalDegree D C.polynomial := by
  rw [evalJet_eq, evalJetNode_ofSPCircuit]
  have hout : (ofSPCircuit C).output.cast (numNodes_ofSPCircuit C) = spWireToFin (C.outputs 0) :=
    rfl
  rw [hout, spFinToWire_spWireToFin]
  rfl

end Cslib.Circuits.Arithmetic.JetAnalyticCircuit
