/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
import CslibFrontier.Tactic.StrideOmega

/-!
# Search budgets at the substitution nodes of the lookup and the advice checker

The instruction lookup `DagState.buildCompactLookup` and the sliced advice checker
`DagState.buildAdviceTraceCheckSlice` place a substitution node before a traced bitonic sorter. A
substitution can output either constant gate, so the previous argument slot search
`Dag.argPrevDesc` at the composition above it runs the predicate search `Dag.argPrevPredDesc` on
the sorter for both constant wires (`Dag.argPrevOk_comp_subst`). In both builders every comparator
leaf of the sorter reads both constants, so the search is complete there (`Dag.PredSearchComplete`)
with any positive budget. This file bounds `Dag.argPrevDesc` at the roots of the two builders.

## Main results

* `Dag.buildCompactLookup_outPreBound_argPrevOk`: from one tick on, the root of the instruction
  lookup lists at most one output for every wire, and its search costs
  `(k + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 4` steps with any positive budget, where `k`
  is the number of program-counter bits, `v` the width of a value row and `d` the sorting depth.
* `Dag.buildAdviceTraceCheckSlice_allGates_outPreBound_argPrevOk`: from depth one on, the root of
  the sliced advice checker is marked in `Dag.allGates`, lists at most one output for every wire,
  and its search costs `4 * RW * (49 * d + 79) + 2` steps with any positive budget, where `RW` is
  the width of a record row.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open BitonicSort (arity)
open WireExpr
open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open scoped DagState

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache}

/-! ### Searches through a substitution -/

-- An output selecting a constant is a hit, in the support and for the exact predicate.
private theorem subst_const_hit (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {i n m wire pos : ℕ} {ρ : SubstExpr} (hx : D.nodes[i]? = some (.subst n m ρ)) (fuel : ℕ)
    (hw : n ≤ wire) (hw' : wire < n + 2) (hp : pos < m)
    (hev : ρ.eval pos = .inr (decide (wire = n + 1))) :
    let sup := D.outSupportDesc K fuel i wire
    sup.1 ≤ pos ∧ pos < sup.2 ∧ D.evalPred K D.nodes.length [.out i none] wire pos = true := by
  have hout : (D.code i).2[pos]? = some wire := by
    rw [hD.code_eq hx]
    simp only [DagNode.eval, getElem?_map_range, hp, ↓reduceIte, SubstExpr.subst_eq_eval,
      dagSubstWire, Option.some.injEq, hev]
    by_cases h : wire = n + 1 <;> simp [h]
    omega
  obtain ⟨lo, hi⟩ := outSupportDesc_spec hD hB.toGateOutputArities hB.subst hK fuel i
    (w := wire) (o := pos) hout
  refine ⟨lo, hi, ?_⟩
  rw [evalPred_out_none, D.outDesc_eq hD hK _ _ (List.getElem?_eq_some_iff.mp hx).1, hout]
  simp [evalPred]

-- A composition after a substitution of `arity d * R` outputs whose later code `idx`, a sorter
-- root of depth `d` with rows of width `R`, is marked, and every comparator leaf of the sorter
-- reads both constants. The predicate search at `idx` then answers for both constant gates.
private theorem subst_comp_all_hits (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n idx c C B d R : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n idx c))
    (hxc : D.nodes[c]? = some (.subst n (arity d * R) ρ)) (hnd : ρ.Nondeg)
    (hAG : D.allGates.getD idx false = true) (hPre : D.OutPreBound K idx 1)
    (hc : D.ArgPrevOk K budget idx C) (hfan : ρ.fanout ≤ B) (hpos : 1 ≤ B)
    (hd : 1 ≤ d) (hbg : 1 ≤ budget) (search : D.PredSearchComplete K idx R (2 ^ (d - 1)))
    (hit : ∀ b q, q < 2 ^ (d - 1) →
      ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧ ρ.eval u = .inr b) :
    D.allGates.getD i false = true ∧ D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i (B * C + 2) := by
  refine ⟨allGates_comp_left hD hx hAG, outPreBound_comp_allGates hD hx hAG hPre,
    (argPrevOk_comp_subst hD hB hK hx hxc hnd hc hc.toInput
      fun fl wire lim hfl _ hw1 hw2 => ?_).mono ?_⟩
  · have := hD.lt hx (j := idx) (by simp [DagNode.children])
    apply search fl budget _ wire _ _ lim 0 (2 ^ (d - 1)) (by omega) (Nat.two_pow_pos _) le_rfl
    · intro q _ hq
      obtain ⟨u, hlo, hhi, hev⟩ := hit (decide (wire = n + 1)) q hq
      exact ⟨u, hlo, hhi, subst_const_hit hD hB hK hxc fl hw1 hw2
        (hhi.trans_le (Nat.mul_le_mul_right _ (BitonicSort.two_mul_add_two_le_arity hd hq))) hev⟩
    · simpa using hbg
  · stride_omega

/-! ### The instruction lookup -/

/-- **The instruction lookup.** Let `D` have its children before their parents and bounded wires,
and let the cache `K` be valid for `D`. From one tick on, if the state after
`DagState.buildCompactLookup` sits in `D`, then its root lists at most one output for every wire,
and with any positive budget its previous argument slot search costs
`(k + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 4` steps, where `k = pcBits progLen`,
`v = 5 + (w + (w + w))` and `d = batchLookupCircuit.depth ticks k`. -/
theorem buildCompactLookup_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget w ticks progLen : ℕ} {opcodes argsA argsB argsC : List ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hbg : 1 ≤ budget) (hticks : 1 ≤ ticks)
    (hIn : (st.buildCompactLookup w ticks progLen opcodes argsA argsB argsC).1.InDag D) :
    let i := (st.buildCompactLookup w ticks progLen opcodes argsA argsB argsC).2
    let k := pcBits progLen
    let v := 5 + (w + (w + w))
    let d := batchLookupCircuit.depth ticks k
    D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i ((k + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 4) := by
  dsimp only [DagState.buildCompactLookup] at hIn ⊢
  set k := pcBits progLen; set v := 5 + (w + (w + w))
  set d := batchLookupCircuit.depth ticks k
  have hd : 1 ≤ d := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by have := Nat.two_pow_pos k; omega)
  peel_pushes hIn => [h3x, h4x, h5x]
  obtain ⟨hRVpre, hRVarg⟩ := buildRouteValues_outPreBound_argPrevOk hD hB hK (budget := budget) hIn
  obtain ⟨hAGrt, hRVpred⟩ := buildRouteValues_predSearchComplete hD hB hK hd hIn
  replace hIn := ((PureBuilder.buildRouteValues ..).extends _).inDag hIn
  obtain ⟨-, hPinner, hAinner⟩ := subst_comp_all_hits hD hB hK (B := k + 1 + v) h3x
    (DagState.inDag_push_getElem? hIn)
    (DagWires.nondeg_compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC)
    hAGrt hRVpre hRVarg
    (DagWires.fanout_compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC)
    (by omega) hd hbg hRVpred fun b q _ =>
      DagWires.exists_compactLookupSubstExpr_eval_eq_inr w ticks progLen
        opcodes argsA argsB argsC b q
  have hAw := argPrevOk_wire (K := K) (budget := budget) h4x
  exact ⟨(outPreBound_comp hD h5x hPinner (outPreBound_wire_inj h4x fun _ _ _ _ h => by
      simpa using h)).mono (by simp),
    (argPrevOk_comp_outPre hD hB hK h5x hPinner hAinner hAw hAw.toInput).mono (by omega)⟩

/-! ### The advice checker -/

/-- **The sliced advice checker.** Let `D` have its children before their parents and bounded
wires, and let the cache `K` be valid for `D`. If the sorting depth
`d = Nat.clog 2 (adviceLen + n)` is at least one and the state after
`DagState.buildAdviceTraceCheckSlice` sits in `D`, then its root is marked in `Dag.allGates`,
lists at most one output for every wire, and with any positive budget its search costs
`4 * RW * (49 * d + 79) + 2` steps, where `RW` is the width of a record row. -/
theorem buildAdviceTraceCheckSlice_allGates_outPreBound_argPrevOk (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) (hK : K.Valid D) {budget a w n adviceLen base : ℕ}
    {addrs vals : List ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hbg : 1 ≤ budget) (hd : 1 ≤ Nat.clog 2 (adviceLen + n)) :
    let ((next, i), _) := st.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals
    let d := Nat.clog 2 (adviceLen + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    next.InDag D → D.allGates.getD i false = true ∧ D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i (4 * RW * (49 * d + 79) + 2) := by
  dsimp only [DagState.buildAdviceTraceCheckSlice]
  intro hIn
  peel_pushes hIn => [h3x]
  obtain ⟨hTCpre, hTCarg⟩ := buildTraceCheck_outPreBound_argPrevOk hD hB hK (budget := budget) hIn
  obtain ⟨hTCgates, hTCsearch⟩ := buildTraceCheck_predSearchComplete hD hB hK hd hIn
  have h1x := DagState.inDag_push_getElem? (((PureBuilder.buildTraceCheck ..).extends _).inDag hIn)
  refine subst_comp_all_hits hD hB hK h3x h1x
    (DagWires.nondeg_adviceSubstSliceExpr a w adviceLen n base addrs vals)
    hTCgates hTCpre hTCarg (DagWires.fanout_adviceSubstSliceExpr a w adviceLen n base addrs vals)
    (by omega) hd hbg hTCsearch fun b q _ => ?_
  obtain ⟨u, hu1, hu2, hev⟩ :=
    DagWires.exists_adviceSubstSliceExpr_eval_eq_inr (a := a) (w := w) hd b q
  exact ⟨u, hu1, hu2, hev base addrs vals⟩

end Cslib.Circuits.Boolean.Dag
