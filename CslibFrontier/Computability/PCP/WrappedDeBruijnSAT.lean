/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPorts
public import CslibFrontier.Computability.PCP.WrappedDeBruijnEncodedClause
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPlacement

/-!
# SAT clauses on the selected wrapped de Bruijn graph

Compile the SAT circuit's copy-chain gates and wires on the selected padded clock and require
its output wire to be true. The encoded clause list has a native polynomial-time certificate.
The gap reduction remains under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnSATClauses`: the concrete clause list determined by a CNF input.

## Main results

* `Cslib.PCP.exists_wrappedDeBruijnCNF_of_SAT`: every CNF has an equisatisfiable clause list
  at the width given by the ceiling logarithm of the port-assignment budget.
* `Cslib.PCP.satisfiable_wrappedDeBruijnSATClauses_iff`: satisfiability of the concrete
  compiled clause list is equivalent to satisfiability of the input CNF.
* `Cslib.PCP.length_wrappedDeBruijnSATClauses_le`: the clause count is linear in the
  copy-chain label budget times the layer request.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnSATClauses`: native compilation of the
  encoded clause list from an encoded SAT formula.
* `Cslib.PCP.polyBounded_wrappedDeBruijnSATRequestedVertices`: polynomial vertex budget
  for the requested graph.
* `Cslib.PCP.wrappedDeBruijnSATRequestedVertices_le`: nearly linear vertex budget in the
  number of clauses and literal occurrences.
-/

public section

namespace Cslib.PCP

open Cslib.Complexity Cslib.Logic.PL

/-- Place the circuit of a formula on the verifier's selected wrapped de Bruijn clock.
The labels use `⌈log₂ labels⌉` bits, and the request allows the full square routing segment
and the final gate layer. The resulting clauses are equisatisfiable with the original CNF.
This existential placement provides a clause bound in the circuit label budget and the
layer request. -/
theorem exists_wrappedDeBruijnCNF_of_SAT (φ : CNF ℕ) :
    let labels := 5 * (φ.vars.length + (3 * (φ.vars.length + φ.length) + 3))
    let w := Nat.clog 2 labels
    let layers := (w + 2) ^ 2 + 2
    ∃ clauses : List (WrappedDeBruijnClause (w + 1) (wrappedDeBruijnClockOrder layers)),
      clauses.length ≤ 128 * labels * layers + 8 ∧
        ((wrappedDeBruijnCNFOfClauses clauses).Satisfiable ↔ φ ∈ SAT) := by
  intro labels w layers
  have hrequest : 2 ≤ layers := Nat.le_add_left 2 _
  obtain ⟨_, _, g, _, _, horder, hlo, hhi, _⟩ := wrappedDeBruijnClockTail_spec layers
  rw [horder, max_eq_left hrequest] at hlo hhi
  have hroute : (w + 2) ^ 2 + 1 ≤ wrappedDeBruijnClockOrder layers := Nat.le_of_succ_le_succ hlo
  obtain ⟨gate, supply, output, hports⟩ := Cslib.Complexity.SAT.exists_wordGatePorts φ
  obtain ⟨clauses, hlength, hcolor⟩ := exists_wrappedDeBruijnCNF_gatePorts gate supply output hroute
  have hlabels : 1 ≤ labels := by
    dsimp only [labels]
    omega
  have hcard := (wrappedDeBruijnGatePlacement_size labels (wrappedDeBruijnClockOrder layers)).2
  rw [max_eq_left hlabels] at hcard
  have hbound : clauses.length ≤ 128 * labels * layers + 8 := calc
    clauses.length ≤ _ := hlength
    _ ≤ (8 * labels * (2 * layers) + 1) * 8 :=
      Nat.mul_le_mul_right 8 (Nat.add_le_add_right
        (hcard.trans (Nat.mul_le_mul_left (8 * labels) hhi.le)) 1)
    _ = 128 * labels * layers + 8 := by ring
  refine ⟨clauses, hbound, ?_⟩
  rw [← hports]
  constructor
  · rintro ⟨color, htrue⟩
    let val g := color ⟨wrappedDeBruijnGateWord w g, Fin.last _⟩
    obtain ⟨heqs, hout⟩ := (hcolor val).mp ⟨color, fun _ => rfl, htrue⟩
    exact ⟨val, hout, heqs⟩
  · rintro ⟨val, hout, heqs⟩
    obtain ⟨color, _, htrue⟩ := (hcolor val).mpr ⟨heqs, hout⟩
    exact ⟨color, htrue⟩

/-- The copy-chain label width for the circuit of a SAT formula. -/
@[expose] def wrappedDeBruijnSATLabelWidth (φ : CNF ℕ) : ℕ :=
  let c := SAT.toCircuit φ
  wrappedDeBruijnCopyChainWidth c.1 c.2.program.code.length

/-- Request enough layers for the full square routing segment and the final gate layer. -/
@[expose] def wrappedDeBruijnSATLayerRequest (φ : CNF ℕ) : ℕ :=
  (wrappedDeBruijnSATLabelWidth φ + 2) ^ 2 + 2

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime in
private theorem computableInPolyTime_wrappedDeBruijnSATCounts :
    ComputableInPolyTime (fun φ : CNF ℕ =>
      ((SAT.toCircuit φ).1, (SAT.toCircuit φ).2.program.code.length))
      encCNF (encProd encUnary encUnary) := by
  have hcode := (Boolean.computableInPolyTime_arity_code 1).comp SAT.computableInPolyTime_toCircuit
  exact hcode.fst'.prod ((ComputableInPolyTime.length Boolean.encGate).comp hcode.snd'.fst')

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Compute the SAT label width, excluding the two port bits, with unary output. -/
theorem computableInPolyTime_wrappedDeBruijnSATLabelWidth :
    ComputableInPolyTime wrappedDeBruijnSATLabelWidth encCNF encUnary := by
  refine (computableInPolyTime_wrappedDeBruijnCopyChainWidth.comp
    computableInPolyTime_wrappedDeBruijnSATCounts).of_enc_eq fun φ => ?_
  dsimp only [Function.comp_apply, wrappedDeBruijnSATLabelWidth]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Compute the SAT routing layer request with unary output. -/
theorem computableInPolyTime_wrappedDeBruijnSATLayerRequest :
    ComputableInPolyTime wrappedDeBruijnSATLayerRequest encCNF encUnary :=
  unary_add' ((unary_pow 2).comp
    (unary_add' computableInPolyTime_wrappedDeBruijnSATLabelWidth (const 2))) (const 2)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The wrapped graph's word count times the requested layer count is polynomially bounded
in the encoded CNF length. The word count includes both port bits. -/
theorem polyBounded_wrappedDeBruijnSATRequestedVertices :
    PolyBounded (fun φ => (encCNF φ).length) fun φ =>
      2 ^ (wrappedDeBruijnSATLabelWidth φ + 2) * max (wrappedDeBruijnSATLayerRequest φ) 2 := by
  have hwords := (computableInPolyTime_wrappedDeBruijnCopyChainCapacity.comp
    computableInPolyTime_wrappedDeBruijnSATCounts).polyBounded_length
  have hrequest := computableInPolyTime_wrappedDeBruijnSATLayerRequest.polyBounded_length
  have hbound := hwords.mul (hrequest.add (.const 2))
  simp only [encUnary_apply, List.length_replicate, Function.comp_apply] at hbound
  exact hbound.mono fun φ => Nat.mul_le_mul_left _ (max_le
    (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- The requested graph has at most a logarithmic-square factor more vertices than the
SAT input's combinatorial size, including the two port bits in each graph word. -/
theorem wrappedDeBruijnSATRequestedVertices_le (φ : CNF ℕ) :
    let size := φ.length + φ.vars.length
    2 ^ (wrappedDeBruijnSATLabelWidth φ + 2) * max (wrappedDeBruijnSATLayerRequest φ) 2 ≤
      8192 * (size + 1) * (size.size + 1) ^ 2 := by
  intro size
  let c := SAT.toCircuit φ
  let width := wrappedDeBruijnSATLabelWidth φ
  let labels := c.1 + 5 * c.2.program.code.length
  have hcount : c.2.program.code.length = 3 * (φ.vars.length + φ.length) + 3 :=
    c.2.program.length_code.trans (SAT.size_toCircuit φ)
  have hin : c.1 = φ.vars.length := rfl
  have hlabels : labels < 16 * (size + 1) := by
    dsimp only [labels, size]
    omega
  have hwidth : width ≤ size.size + 4 := by
    change labels.size ≤ size.size + 4
    rw [Nat.size_le, pow_add]
    exact hlabels.trans_le (by
      have hsize := Nat.lt_size_self size
      omega)
  have hwords : 2 ^ (width + 2) ≤ 128 * (size + 1) :=
    (wrappedDeBruijnCopyChainWidth_spec c.1 c.2.program.code.length).2.trans (by omega)
  have hdepth : max (wrappedDeBruijnSATLayerRequest φ) 2 ≤ 64 * (size.size + 1) ^ 2 := by
    change max ((width + 2) ^ 2 + 2) 2 ≤ _
    have hsquare := Nat.pow_le_pow_left (show width + 2 ≤ 6 * (size.size + 1) by omega) 2
    rw [mul_pow] at hsquare
    have hpos : 0 < (size.size + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    exact max_le (by omega) (by omega)
  exact (Nat.mul_le_mul hwords hdepth).trans_eq (by ring)

/-- Compile a CNF through its Boolean circuit and require the circuit's designated output to
be true on the selected clock's last layer. -/
def wrappedDeBruijnSATClauses (φ : CNF ℕ) :
    List (WrappedDeBruijnClause (wrappedDeBruijnSATLabelWidth φ + 1)
      (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ))) :=
  let c := SAT.toCircuit φ
  wrappedDeBruijnCopyChainClauses c.1 c.2.program.code (c.2.outputs 0).toNat
    (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ))

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime in
/-- Compile the selected-clock wrapped clauses of a SAT formula in native polynomial time,
preserving their order and serializing each anchor. -/
theorem computableInPolyTime_wrappedDeBruijnSATClauses :
    ComputableInPolyTime (fun φ => (wrappedDeBruijnSATClauses φ).map
      wrappedDeBruijnEncodedClauseOf) encCNF (encList WrappedDeBruijnEncodedClause.enc) := by
  have hcode := (Boolean.computableInPolyTime_arity_code 1).comp SAT.computableInPolyTime_toCircuit
  have hgates := hcode.snd'.fst'
  have hdepth := computableInPolyTime_wrappedDeBruijnClockOrder.comp
    computableInPolyTime_wrappedDeBruijnSATLayerRequest
  have houtput := listGetD_binary (encA := encNat) 0 hcode.snd'.snd' (const 0)
  have hquery := encWrappedDeBruijnCopyChainClauseInput_mk_polyTime
    hcode.fst' hgates houtput hdepth
  apply (computableInPolyTime_wrappedDeBruijnCopyChainEncodedClauses.comp hquery).of_enc_eq
  intro φ
  dsimp only [Function.comp_apply]
  rw [wrappedDeBruijnCopyChainEncodedClauses_eq]
  have hout : (SAT.toCircuit φ).2.code.2.getD 0 0 = ((SAT.toCircuit φ).2.outputs 0).toNat := rfl
  rw [wrappedDeBruijnSATClauses]
  simp only [hout]
  rfl

private theorem wrappedDeBruijnSATClock_bounds (φ : CNF ℕ) :
    let layers := wrappedDeBruijnSATLayerRequest φ
    layers ≤ wrappedDeBruijnClockOrder layers + 1 ∧
      wrappedDeBruijnClockOrder layers + 1 < 2 * layers := by
  intro layers
  have hmin : 2 ≤ layers := Nat.le_add_left 2 _
  obtain ⟨_, _, _, _, _, horder, hlo, hhi, _⟩ := wrappedDeBruijnClockTail_spec layers
  rw [horder, max_eq_left hmin] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The selected-clock clause list is satisfiable exactly when the input CNF is satisfiable. -/
theorem satisfiable_wrappedDeBruijnSATClauses_iff (φ : CNF ℕ) :
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnSATClauses φ)).Satisfiable ↔ φ ∈ SAT := by
  have hclock := Nat.le_of_succ_le_succ (wrappedDeBruijnSATClock_bounds φ).1
  exact (satisfiable_wrappedDeBruijnCopyChainClauses_iff (SAT.toCircuit φ).2.program
    ((SAT.toCircuit φ).2.outputs 0) hclock).trans
      (mem_CircuitSAT.symm.trans (SAT.toCircuit_mem_CircuitSAT_iff φ))

/-- The concrete clause count is at most eight per vertex plus eight for the output.
The graph has at most `8 * labels + 4` words per layer and fewer than twice the requested
number of layers. -/
theorem length_wrappedDeBruijnSATClauses_le (φ : CNF ℕ) :
    let labels := (SAT.toCircuit φ).1 + 5 * (3 * (φ.vars.length + φ.length) + 3)
    (wrappedDeBruijnSATClauses φ).length ≤
      16 * (8 * labels + 4) * wrappedDeBruijnSATLayerRequest φ + 8 := by
  intro labels
  let c := SAT.toCircuit φ
  let layers := wrappedDeBruijnSATLayerRequest φ
  let m := wrappedDeBruijnClockOrder layers
  have hsize : c.2.program.code.length = 3 * (φ.vars.length + φ.length) + 3 :=
    c.2.program.length_code.trans (SAT.size_toCircuit φ)
  have hwords : 2 ^ (wrappedDeBruijnSATLabelWidth φ + 2) ≤ 8 * labels + 4 := by
    change 2 ^ (wrappedDeBruijnCopyChainWidth c.1 c.2.program.code.length + 2) ≤
      8 * (c.1 + 5 * (3 * (φ.vars.length + φ.length) + 3)) + 4
    rw [← hsize]
    exact (wrappedDeBruijnCopyChainWidth_spec c.1 c.2.program.code.length).2
  have hclock := (wrappedDeBruijnSATClock_bounds φ).2
  calc
    (wrappedDeBruijnSATClauses φ).length ≤ _ :=
      length_wrappedDeBruijnCopyChainClauses_le c.1 c.2.program.code (c.2.outputs 0).toNat m
    _ ≤ ((8 * labels + 4) * (2 * layers) + 1) * 8 := by
      rw [WrappedDeBruijnVertex.card]
      exact Nat.mul_le_mul_right 8 (Nat.add_le_add_right
        (Nat.mul_le_mul hwords hclock.le) 1)
    _ = 16 * (8 * labels + 4) * layers + 8 := by ring

/-- With no variables, the empty conjunction accepts and a conjunction with an empty clause
rejects under the same executable construction. -/
private example :
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnSATClauses [])).Satisfiable ∧
      ¬ (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnSATClauses [[]])).Satisfiable := by
  rw [satisfiable_wrappedDeBruijnSATClauses_iff, satisfiable_wrappedDeBruijnSATClauses_iff,
    mem_SAT, mem_SAT]
  simp [CNF.Satisfiable]

end Cslib.PCP
