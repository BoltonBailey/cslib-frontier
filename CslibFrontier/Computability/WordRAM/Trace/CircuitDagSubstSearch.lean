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
# Search budgets at the substitution nodes of the lookup and the memory checkers

The instruction lookup `DagState.buildCompactLookup`, the sliced advice checker
`DagState.buildAdviceTraceCheckSlice` and the augmented writer's checker
`DagState.buildAugmentedWriterCheck` place substitution nodes before a traced bitonic sorter. A
substitution can output either constant gate, so the previous argument slot search
`Dag.argPrevDesc` at the composition above it runs the predicate search `Dag.argPrevPredDesc` on
the sorter for both constant wires (`Dag.argPrevOk_comp_subst`). This file shows that these
searches never answer `unknown`, through `Dag.PredSearchComplete` and
`Dag.PredSearchUnrestricted`, and bounds `Dag.argPrevDesc` at the roots of the three builders.

* In the lookup and the advice checker, every comparator leaf of the sorter reads both constants,
  so any positive budget suffices.
* The writer's checker stacks the command substitution `DagWires.commandExpr`, the final reads
  `DagWires.readTraceExpr` and the advice checker without advice. The constants of each of the
  two substitutions sit in one range of raw rows, the command rows or the read rows, and every
  two consecutive rows of that range hold both in their tag and address columns
  (`DagWires.exists_commandExpr_eval_eq_inr`, `DagWires.exists_readTraceExpr_eval_eq_inr`). The
  leaves whose two records are built from rows of that range form one interval, and the searched
  interval meets at most three other leaves before it and one after it
  (`DagWires.adviceSubstExpr_nil_inputImage_bounds`, `Dag.leafOverlapCount_le_of_mul_le`). When
  that interval is empty, as with a single read row, it meets at most four leaves in all. So a
  budget of three suffices.

## Main results

* `Dag.buildCompactLookup_outPreBound_argPrevOk`: from one tick on, the root of the instruction
  lookup lists at most one output for every wire, and its search costs
  `(k + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 4` steps with any positive budget, where `k`
  is the number of program-counter bits, `v` the width of a value row and `d` the sorting depth.
* `Dag.buildAdviceTraceCheckSlice_allGates_outPreBound_argPrevOk`: from depth one on, the root of
  the sliced advice checker is marked in `Dag.allGates`, lists at most one output for every wire,
  and its search costs `4 * RW * (49 * d + 79) + 2` steps with any positive budget, where `RW` is
  the width of a record row.
* `Dag.buildAugmentedWriterCheck_nil_allGates_outPreBound_argPrevOk`: under bounds on the
  command sources and the sorting depth, the root of the augmented writer's checker without
  advice is marked, lists at most one output for every wire, and with a budget of at least three
  its search costs `(2 + raw) * ((1 + raw) * (4 * RW * (49 * k + 79) + 2) + 2) + 2` steps, where
  `raw` is the width of a raw row.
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

-- A hit lifts through a substitution output that selects an input.
private theorem subst_input_hit (hD : D.ChildrenEarlier) (hK : K.Valid D) {i n m wire pos u : ℕ}
    {ρ : SubstExpr} (hx : D.nodes[i]? = some (.subst n m ρ)) (hp : pos < m)
    (hev : ρ.eval pos = .inl u) (hu : u < n) {steps : List PredStep} {sup : ℕ × ℕ}
    (hit : sup.1 ≤ u ∧ u < sup.2 ∧ D.evalPred K D.nodes.length steps wire u = true) :
    let image := D.childSupportImage K i sup.1 sup.2
    image.1 ≤ pos ∧ pos < image.2 ∧
      D.evalPred K D.nodes.length (.out i (some n) :: steps) wire pos = true := by
  have hout : (D.code i).2[pos]? = some u := by
    rw [hD.code_eq hx]; simp [DagNode.eval, hp, dagSubstWire, hev]
  obtain ⟨lo, hi⟩ := childSupportImage_spec hK (c := i) (lo := sup.1) (hi := sup.2)
    (o := pos) (u := u) hout (by rw [D.inputs_of_getElem? hx]; exact hu) hit.1 hit.2.1
  refine ⟨lo, hi, ?_⟩
  rw [evalPred_out_some, D.outDesc_eq hD hK _ _ (List.getElem?_eq_some_iff.mp hx).1, hout]
  simp [hu, hit.2.2]

-- At a constant gate, the support bound is the constant support of the substitution.
private theorem subst_const_support {i n m wire fuel : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hf : 0 < fuel) (hw : n ≤ wire)
    (hw' : wire < n + 2) :
    D.outSupportDesc K fuel i wire = ρ.constSupport m (decide (wire = n + 1)) := by
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rcases (show wire = n ∨ wire = n + 1 by omega) with rfl | rfl <;> simp [outSupportDesc, hx]

-- A substitution has no argument slots and is not marked, so the predicate search at a
-- composition after it goes on in the later code `idx`, on the image of the interval.
private theorem search_comp_subst (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {i idx c n m fuel budget lo hi lim wire : ℕ} {ρ : SubstExpr} {steps : List PredStep}
    (hx : D.nodes[i]? = some (.comp n idx c)) (hc : D.nodes[c]? = some (.subst n m ρ))
    (hm : 0 < m) (hf : i < fuel)
    (next : lo < hi → idx < fuel - 1 →
      let img := D.childSupportImage K c lo hi
      D.argPrevPredDesc K D.allGates D.nodes.length (fuel - 1) budget idx
        (.out c (some n) :: steps) wire img.1 img.2 lim ≠ .unknown) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget i steps wire lo hi lim ≠
      .unknown := by
  have hidx := hD.lt hx (j := idx) (by simp [DagNode.children])
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  by_cases he : lim = 0 ∨ hi ≤ lo
  · simp [argPrevPredDesc, he]
  rw [argPrevPredDesc_comp_arity_zero hx
    (by rw [hK.arity_eq, hD.code_eq hc]; simp [DagNode.eval, argWires])
    (by rw [hD.allGates_eq hc]; simp [DagNode.allGatesStep]; omega) (by omega) (by omega)]
  exact next (by omega) (by omega)

-- A composition after a substitution whose later code `idx` is marked, lists at most one output
-- for every wire and answers the predicate search for both constant gates.
private theorem subst_comp_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n m idx c C B : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n idx c))
    (hxc : D.nodes[c]? = some (.subst n m ρ)) (hnd : ρ.Nondeg)
    (hAG : D.allGates.getD idx false = true) (hPre : D.OutPreBound K idx 1)
    (hc : D.ArgPrevOk K budget idx C) (hfan : ρ.fanout ≤ B) (hpos : 1 ≤ B)
    (hPred : ∀ fuel wire lim, idx < fuel → n ≤ wire → wire < n + 2 →
      let sup := D.outSupportDesc K fuel c wire
      D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx [.out c none] wire
        sup.1 sup.2 lim ≠ .unknown) :
    D.allGates.getD i false = true ∧ D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i (B * C + 2) := by
  refine ⟨allGates_comp_left hD hx hAG, outPreBound_comp_allGates hD hx hAG hPre,
    (argPrevOk_comp_subst hD hB hK hx hxc hnd hc hc.toInput
      fun fl wire lim hfl _ => hPred fl wire lim ?_).mono ?_⟩
  · have := hD.lt hx (j := idx) (by simp [DagNode.children])
    omega
  · stride_omega

-- The case where the later code `idx` is a sorter root of depth `d` with rows of width `R`, and
-- every comparator leaf of the sorter reads both constants.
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
  refine subst_comp_invariants hD hB hK hx hxc hnd hAG hPre hc hfan hpos
    fun fl wire lim hfl hw1 hw2 => ?_
  apply search fl budget _ wire _ _ lim 0 (2 ^ (d - 1)) hfl (Nat.two_pow_pos _) le_rfl
  · intro q _ hq
    obtain ⟨u, hlo, hhi, hev⟩ := hit (decide (wire = n + 1)) q hq
    exact ⟨u, hlo, hhi, subst_const_hit hD hB hK hxc fl hw1 hw2
      (hhi.trans_le (Nat.mul_le_mul_right _ (BitonicSort.two_mul_add_two_le_arity hd hq))) hev⟩
  · simpa using hbg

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
  obtain ⟨hTCgates, hTCsearch, -⟩ := buildTraceCheck_predSearchComplete hD hB hK hd hIn
  have h1x := DagState.inDag_push_getElem? (((PureBuilder.buildTraceCheck ..).extends _).inDag hIn)
  refine subst_comp_all_hits hD hB hK h3x h1x
    (DagWires.nondeg_adviceSubstSliceExpr a w adviceLen n base addrs vals)
    hTCgates hTCpre hTCarg (DagWires.fanout_adviceSubstSliceExpr a w adviceLen n base addrs vals)
    (by omega) hd hbg hTCsearch fun b q _ => ?_
  obtain ⟨u, hu1, hu2, hev⟩ :=
    DagWires.exists_adviceSubstSliceExpr_eval_eq_inr (a := a) (w := w) hd b q
  exact ⟨u, hu1, hu2, hev base addrs vals⟩

/-! ### The read and writer checkers -/

private theorem readTraceExpr_constSupport_bounds (a w u n base : ℕ) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    let r := (DagWires.readTraceExpr a w u base).constSupport ((u + n) * raw) b
    r.2 ≤ r.1 ∨ u * raw ≤ r.1 ∧ r.2 ≤ (u + n) * raw := by
  dsimp only
  simp only [DagWires.readTraceExpr, SubstExpr.constSupport, intervalUnion, shiftInterval, le_rfl,
    ↓reduceIte]
  have := Nat.add_mul u n ((a + (w + 1)) + 1)
  by_cases h : (u + n) * ((a + (w + 1)) + 1) - u * ((a + (w + 1)) + 1) ≤ 0 <;>
    simp only [h, ↓reduceIte] <;> omega

private theorem readTraceExpr_inputImage_prefix {a w u base m lo hi : ℕ}
    (hhi : hi ≤ u * ((a + (w + 1)) + 1)) :
    let r := (DagWires.readTraceExpr a w u base).inputImage m lo hi
    r.2 ≤ r.1 ∨ r.2 ≤ hi := by
  dsimp only
  have hdig (width : ℕ) : (digits ((a + (w + 1)) + 1) (affine 1 (u * ((a + (w + 1)) + 1)))
      (affine 0 0)).inputImage width lo hi = (0, 0) := by
    simp only [WireExpr.inputImage, WireExpr.digitsAffineImage, hhi, ↓reduceIte]
    split_ifs <;> simp_all
  simp only [DagWires.readTraceExpr, SubstExpr.inputImage, hdig]
  simp only [shiftInterval, le_rfl, ↓reduceIte, intervalUnion, WireExpr.inputImage,
    Nat.one_ne_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  split_ifs <;> omega

private theorem commandExpr_constSupport_bounds (a w d u n : ℕ) (srcE : WireExpr) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    let r := (DagWires.commandExpr a w d u srcE).constSupport ((d + u) * raw + n) b
    r.2 ≤ r.1 ∨ r.2 ≤ d * raw := by
  dsimp only
  simp only [DagWires.commandExpr, SubstExpr.constSupport, shiftInterval, le_rfl, ↓reduceIte,
    intervalUnion]
  split_ifs <;> omega

-- Without advice, a leaf whose two records are built from raw rows in `[start, stop)` reads every
-- input wire of both rows, so a hit in either row is a hit at the leaf.
private theorem adviceSubstExpr_nil_leafPredHits (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {a w n start stop c wire : ℕ} {steps : List PredStep} {sup : ℕ × ℕ}
    (hd : 1 ≤ Nat.clog 2 n) (hend : stop ≤ n)
    (hsub : D.nodes[c]? = some (.subst (n * (a + w + 1))
      (arity (Nat.clog 2 n) * ((a + Nat.clog 2 n) + ((a + (w + w)) + 1)))
      (DagWires.adviceSubstExpr (a := a) (w := w) n [])))
    (hhi : sup.2 ≤ stop * (a + w + 1))
    (rows : ∀ j, start ≤ j → j + 1 < stop → ∃ i < 2, ∃ col < a + w + 1,
      sup.1 ≤ col + (a + w + 1) * (j + i) ∧ col + (a + w + 1) * (j + i) < sup.2 ∧
      D.evalPred K D.nodes.length steps wire (col + (a + w + 1) * (j + i)) = true) :
    D.LeafPredHits K ((a + Nat.clog 2 n) + ((a + (w + w)) + 1))
      (.out c (some (n * (a + w + 1))) :: steps) wire
      (D.childSupportImage K c sup.1 sup.2).1 (D.childSupportImage K c sup.1 sup.2).2
      ((2 ^ Nat.clog 2 n - n + start + 1) / 2) ((2 ^ Nat.clog 2 n - n + stop) / 2) := by
  set d := Nat.clog 2 n; set raw := a + w + 1
  set RW := (a + d) + ((a + (w + w)) + 1); set Z := 2 ^ d - n
  have h2d := mul_pow_sub_one (Nat.ne_of_gt hd) (2 : ℕ)
  have hpow : n ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
  intro q hq₁ hq₂
  obtain ⟨i, hi, col, hcol, hit⟩ := rows (2 * q - Z) (by omega) (by omega)
  set j := 2 * q - Z + i; set row := 2 * q + i
  have hrow : 2 * q ≤ row ∧ row < 2 * q + 2 := by omega
  obtain ⟨rcol, hrcol, hev⟩ :=
    DagWires.exists_adviceSubstSliceExpr_eval_eq_inl (w := w) (adviceLen := 0) (n := n) hcol j
  simp only [Nat.zero_add, Nat.add_zero] at hrcol hev
  have hadv : (DagWires.adviceSubstExpr (a := a) (w := w) n []).eval (rcol + RW * row) =
      .inl (col + raw * j) := by
    have h := hev 0 [] []
    rwa [show 2 ^ Nat.clog 2 n - n = Z from rfl, show Z + j = row by omega] at h
  have hv : rcol + RW * row < (2 * q + 2) * RW :=
    (Nat.add_comm _ _).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt hrow.2 hrcol)
  have hlo : 2 * q * RW ≤ RW * row := (Nat.mul_le_mul_right RW hrow.1).trans_eq (Nat.mul_comm ..)
  exact ⟨_, by omega, hv, subst_input_hit hD hK hsub (hv.trans_le (Nat.mul_le_mul_right _
      (BitonicSort.two_mul_add_two_le_arity hd (by omega)))) hadv
    (hit.2.1.trans_le (hhi.trans (Nat.mul_le_mul_right raw hend))) hit⟩

-- A hit in every two consecutive raw rows of a range suffices. The image overshoots the range by at
-- most five rows on the left and one on the right. So it meets at most three leaves before and one
-- after those whose two records are built from rows of the range, and at most four in all when no
-- leaf is.
private theorem search_advice_rows (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {st : DagState WireExpr SubstExpr AugFamily}
    {a w n start stop fuel budget wire lim : ℕ} {steps : List PredStep} {sup : ℕ × ℕ}
    (hIn : (st.buildAdviceTraceCheck (a := a) (w := w) n []).1.InDag D) (hd : 1 ≤ Nat.clog 2 n)
    (hRW : Nat.clog 2 n ≤ 2 * a + 3 * w + 2)
    (hbg : 3 ≤ budget) (hf : (st.buildAdviceTraceCheck (a := a) (w := w) n []).2 < fuel)
    (hend : stop ≤ n)
    (bounds : sup.1 < sup.2 → start * (a + w + 1) ≤ sup.1 ∧ sup.2 ≤ stop * (a + w + 1))
    (rows : ∀ j, start ≤ j → j + 1 < stop → ∃ i < 2, ∃ col < a + w + 1,
      sup.1 ≤ col + (a + w + 1) * (j + i) ∧ col + (a + w + 1) * (j + i) < sup.2 ∧
      D.evalPred K D.nodes.length steps wire (col + (a + w + 1) * (j + i)) = true) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget
      (st.buildAdviceTraceCheck (a := a) (w := w) n []).2 steps wire sup.1 sup.2 lim ≠
        .unknown := by
  set d := Nat.clog 2 n; set raw := a + w + 1
  set RW := (a + d) + ((a + (w + w)) + 1); set Z := 2 ^ d - n
  have h2d := mul_pow_sub_one (Nat.ne_of_gt hd) (2 : ℕ)
  have hpow : n ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
  rw [DagState.buildAdviceTraceCheck] at hIn hf ⊢
  dsimp only [DagState.buildAdviceTraceCheckSlice] at hIn hf ⊢
  rw [← DagWires.adviceSubstExpr] at hIn hf ⊢
  simp only [List.length_nil, Nat.zero_add] at hIn hf ⊢
  peel_pushes hIn => [hcomp]
  obtain ⟨-, search, unrestricted⟩ := buildTraceCheck_predSearchComplete hD hB hK hd hIn
  have hsub := DagState.inDag_push_getElem? (((PureBuilder.buildTraceCheck ..).extends _).inDag hIn)
  refine search_comp_subst hD hK hcomp hsub (Nat.mul_pos (by simp) (by omega)) hf ?_
  intro hne htc img
  by_cases hemp : img.2 ≤ img.1
  · obtain ⟨f, hf'⟩ : ∃ f, fuel - 1 = f + 1 := ⟨fuel - 2, by omega⟩
    simp [argPrevPredDesc, hemp, hf']
  obtain ⟨hlo, hhi⟩ := bounds hne
  have himg : img = (DagWires.adviceSubstExpr (a := a) (w := w) n []).inputImage
      (arity d * RW) sup.1 sup.2 := by
    dsimp only [img, childSupportImage]
    rw [hsub]
  have support := DagWires.adviceSubstExpr_nil_inputImage_bounds (a := a) (w := w)
    (n := n) (m := arity d * RW) (lo := sup.1) (hi := sup.2) (c := 5) (by omega)
    (by simpa only [← himg] using lt_of_not_ge hemp)
  rw [← himg] at support
  have hdivLo := (Nat.le_div_iff_mul_le (show 0 < raw by omega)).2 hlo
  have hdivHi : (sup.2 + raw - 1) / raw < stop + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  have count (qLo qHi : ℕ) := leafOverlapCount_le_of_mul_le (qLo := qLo) (qHi := qHi)
    ((Nat.mul_le_mul_right RW (show Z + start - 5 ≤ Z + sup.1 / raw - 5 by omega)).trans
      support.1)
    (support.2.trans (Nat.mul_le_mul_right RW
      (show Z + (sup.2 + raw - 1) / raw + 1 ≤ Z + stop + 1 by omega)))
  set first := (Z + start + 1) / 2; set last := (Z + stop) / 2
  by_cases hfl : first < last
  · refine search (fuel - 1) budget _ wire img.1 img.2 lim first last htc hfl (by omega)
      (adviceSubstExpr_nil_leafPredHits hD hK hd hend hsub hhi rows) ?_
    exact max_le (by omega)
      (max_le ((count 0 first).trans (by omega)) ((count last _).trans (by omega)))
  · exact unrestricted (fuel - 1) budget _ wire img.1 img.2 lim htc
      ((Nat.sub_le_sub_right (count 0 _) 1).trans (by omega))

-- The final reads: the substitution `DagWires.readTraceExpr` before the advice checker without
-- advice. Only its read rows carry constants, each in a tag or address column, and every two
-- consecutive read rows hold both.
private theorem buildAugmentedReadCheck_nil_allGates_outPreBound_argPrevOk
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget a w u n base : ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hbg : 3 ≤ budget) (ha : 1 ≤ a) (hd : 1 ≤ Nat.clog 2 (u + n))
    (hRW : Nat.clog 2 (u + n) ≤ 2 * a + 3 * w + 5)
    (hIn : (st.buildAugmentedReadCheck (a := a) (w := w) u n [] base).1.InDag D) :
    let i := (st.buildAugmentedReadCheck (a := a) (w := w) u n [] base).2
    let d := Nat.clog 2 (u + n)
    let raw := (a + (w + 1)) + 1
    let RW := (a + d) + ((a + ((w + 1) + (w + 1))) + 1)
    D.allGates.getD i false = true ∧ D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i ((1 + raw) * (4 * RW * (49 * d + 79) + 2) + 2) := by
  dsimp only [DagState.buildAugmentedReadCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1; set inp := u * raw + n
  peel_pushes hIn => [h3x]
  obtain ⟨hAG, hPre, hArg⟩ := buildAdviceTraceCheckSlice_allGates_outPreBound_argPrevOk hD hB hK
    (budget := budget) (a := a) (w := w + 1) (n := u + n) (adviceLen := 0) (base := 0)
    (addrs := []) (vals := []) (by omega) (by simpa using hd) hIn
  have h1x :=
    DagState.inDag_push_getElem? (((PureBuilder.buildAdviceTraceCheck ..).extends _).inDag hIn)
  refine subst_comp_invariants hD hB hK h3x h1x (DagWires.nondeg_readTraceExpr a w u base)
    hAG hPre (hArg.mono (by simp)) (DagWires.fanout_readTraceExpr a w u base) (by omega) ?_
  intro fl wire lim hfl hw1 hw2 sup
  refine search_advice_rows hD hB hK (start := u) (stop := u + n) (sup := sup) hIn
    hd (by omega) hbg hfl le_rfl (fun hne => ?_) fun j hj hj' => ?_
  · have h := readTraceExpr_constSupport_bounds a w u n base (decide (wire = inp + 1))
    dsimp only at h
    rw [← subst_const_support (K := K) (fuel := fl) h1x (by omega) hw1 hw2] at h
    exact h.resolve_left hne.not_ge
  · obtain ⟨i, hi, col, hcol, hev⟩ := DagWires.exists_readTraceExpr_eval_eq_inr (w := w) (u := u)
      (base := base) ha (j - u) (decide (wire = inp + 1))
    rw [show u + (j - u + i) = j + i by omega] at hev
    exact ⟨i, hi, col, by omega, subst_const_hit hD hB hK h1x fl hw1 hw2
      ((Nat.add_comm _ _).trans_lt
        (Nat.mul_add_lt_mul_of_lt_of_lt (show j + i < u + n by omega) (by omega))) hev⟩

/-- **The augmented writer's checker.** Let `D` have its children before their parents and
bounded wires, and let `K` be valid for `D`. Take `DagState.buildAugmentedWriterCheck` without
advice, with `d` commands, `u` other records and `n` final reads, at sorting depth
`k = Nat.clog 2 ((d + u) + n) ≥ 1`. Suppose that `1 ≤ a`, the command sources are below
`2 ^ a - 1`, and `k ≤ 2 * a + 3 * w + 5`, that is, a record row plus `2 + a` fits in five raw
rows. The final read addresses `base + j` are unconstrained. If the state
after the builder sits in `D`, then its root is marked in `Dag.allGates`, lists at most one output
for every wire, and with a budget of at least three its search costs
`(2 + raw) * ((1 + raw) * (4 * RW * (49 * k + 79) + 2) + 2) + 2` steps, where
`raw = (a + (w + 1)) + 1` is the raw row width and `RW` the record width. -/
theorem buildAugmentedWriterCheck_nil_allGates_outPreBound_argPrevOk (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) (hK : K.Valid D) {budget a w d u n base : ℕ} {srcE : WireExpr}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hbg : 3 ≤ budget) (ha : 1 ≤ a) (hk : 1 ≤ Nat.clog 2 ((d + u) + n))
    (hsrcLt : ∀ j < d, srcE.eval j < 2 ^ a - 1)
    (hRW : Nat.clog 2 ((d + u) + n) ≤ 2 * a + 3 * w + 5)
    (hIn : (st.buildAugmentedWriterCheck (a := a) (w := w) d u n [] srcE base).1.InDag D) :
    let i := (st.buildAugmentedWriterCheck (a := a) (w := w) d u n [] srcE base).2
    let k := Nat.clog 2 ((d + u) + n)
    let raw := (a + (w + 1)) + 1
    let RW := (a + k) + ((a + ((w + 1) + (w + 1))) + 1)
    D.allGates.getD i false = true ∧ D.OutPreBound K i 1 ∧
      D.ArgPrevOk K budget i
        ((2 + raw) * ((1 + raw) * (4 * RW * (49 * k + 79) + 2) + 2) + 2) := by
  dsimp only [DagState.buildAugmentedWriterCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1; set inp := d + (u * raw + n)
  set mid := (d + u) * raw + n; set mid2 := ((d + u) + n) * raw
  have hpos : 0 < (d + u) + n := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  peel_pushes hIn => [h3x]
  have hRC := buildAugmentedReadCheck_nil_allGates_outPreBound_argPrevOk hD hB hK hbg ha hk hRW hIn
  dsimp only [DagState.buildAugmentedReadCheck] at hIn
  peel_pushes hIn => [hrcx]
  have hInR := ((PureBuilder.buildAdviceTraceCheck ..).extends _).inDag hIn
  have hsubRx := DagState.inDag_push_getElem? hInR
  have h1x := DagState.inDag_push_getElem? ((DagState.push_extends ..).inDag hInR)
  refine subst_comp_invariants hD hB hK h3x h1x (DagWires.nondeg_commandExpr a w d u srcE)
    hRC.1 hRC.2.1 hRC.2.2 (DagWires.fanout_commandExpr a w d u srcE) (by omega) ?_
  intro fl wire lim hfl hw1 hw2 sup
  refine search_comp_subst hD hK hrcx hsubRx (Nat.mul_pos hpos (by omega)) hfl ?_
  intro hne hatc img
  refine search_advice_rows hD hB hK (start := 0) (stop := d) (sup := img)
    hIn hk (by omega) hbg hatc (by omega) (fun himg => ?_) fun j _ hj => ⟨0, by omega, ?_⟩
  · have h := commandExpr_constSupport_bounds a w d u n srcE (decide (wire = inp + 1))
    dsimp only at h
    rw [← subst_const_support (K := K) (fuel := fl) h1x (by omega) hw1 hw2] at h
    have hhi := h.resolve_left hne.not_ge
    have h' := readTraceExpr_inputImage_prefix (a := a) (w := w) (u := d + u)
      (base := base) (m := mid2) (lo := sup.1) (hi := sup.2)
      (hhi.trans (Nat.mul_le_mul_right raw (Nat.le_add_right d u)))
    have heq' : img = (DagWires.readTraceExpr a w (d + u) base).inputImage
        mid2 sup.1 sup.2 := by dsimp only [img, childSupportImage]; rw [hsubRx]
    dsimp only at h'; rw [← heq'] at h'
    exact ⟨by simp, (h'.resolve_left himg.not_ge).trans hhi⟩
  · simp only [Nat.add_zero]
    obtain ⟨col, hcol, hev⟩ := DagWires.exists_commandExpr_eval_eq_inr (w := w) (u := u)
      (show j < d by omega) (hsrcLt j (by omega)) (decide (wire = inp + 1))
    have hp : col + raw * j < (d + u) * raw :=
      (Nat.add_comm _ _).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    have hp₁ : col + raw * j < mid := hp.trans_le (Nat.le_add_right _ _)
    have hevR : (DagWires.readTraceExpr a w (d + u) base).eval (col + raw * j) =
        .inl (col + raw * j) := by
      unfold DagWires.readTraceExpr; dsimp only
      rw [SubstExpr.eval_cond_zero_of_lt hp]; simp
    exact ⟨col, by omega, subst_input_hit hD hK hsubRx
      (hp.trans_le (Nat.mul_le_mul_right raw (Nat.le_add_right _ _))) hevR hp₁
      (subst_const_hit hD hB hK h1x fl hw1 hw2 hp₁ hev)⟩

end Cslib.Circuits.Boolean.Dag
