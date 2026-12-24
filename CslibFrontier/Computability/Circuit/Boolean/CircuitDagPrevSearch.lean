/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BalancedPrevSearch
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredSearch
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Option
import Mathlib.Tactic.IntervalCases

/-!
# Previous consumer search on a `Dag`

The consumers of node `i` of a `Dag` are its argument slots, in reading order, followed by its
outputs: consumer `j` reads wire `(argWires (D.code i) ++ (D.code i).2)[j]?`. This file finds the
largest consumer before a cutoff `k` that reads a wire `w`, without building the code of node `i`.

`Dag.argPrevDesc` searches the argument slots. It descends into the children of node `i`,
translating `w` and the cutoff, and combines their answers. At an append, parallel or replicated
node, the wire determines the child, or the copy, that can read it, up to a fallback search for
an input wire. At a composition, a wire of the earlier part is read in the later part through the
outputs that carry it. The search lists those outputs with `Dag.outPreimagesDesc` when it can, and
otherwise hands the later part to the predicate search `Dag.argPrevPredDesc`. Balanced nodes go to
`dagBalArgPrev`, and appended families use the list of members that may read an input wire. Every
call costs one unit of a step budget, and the answer is a `PrevResult`: a hit, a certified miss,
or `unknown` when the budget or the fuel runs out. `Dag.prevConsumerWith` adds the outputs.

The steps at parallel, replicated, composed, family and balanced nodes are defined in
`CslibFrontier.Computability.Circuit.Boolean.BalancedPrevSearch`, with the searches of the
children as callbacks, and are proved sound there at the level of codes.

## Main definitions

* `dagPropagatePrev`: the argument slot of a propagation layer that reads a wire.
* `Dag.argPrevDesc`: the budgeted search for the largest argument slot before a cutoff that reads
  a wire.
* `Dag.prevConsumerWith`: the budgeted search for the largest consumer before a cutoff that reads
  a wire.

## Main results

* `listPrevIdx?_argWires_dagPropagateCode`: `dagPropagatePrev` is exact.
* `Dag.argPrevDesc_sound`: every `hit` and `miss` of `Dag.argPrevDesc` agrees with `listPrevIdx?`
  over the argument wires of node `i`, for every budget. This holds on any `Dag` whose children
  precede their parents and whose wires are bounded, with a valid cache and the `Dag.allGates`
  table, when `i < fuel` and `i ≤ outFuel`.
* `Dag.prevConsumerWith_sound`: under the same conditions, every `hit` and `miss` of
  `Dag.prevConsumerWith` agrees with `listPrevIdx?` over all consumers of node `i`.
* `Dag.prevConsumerWith_ne_unknown`: `Dag.prevConsumerWith` answers `hit` or `miss` at cutoff `k`
  when the output lookup succeeds and the argument slot search does not answer `unknown` at any
  cutoff up to `k`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- The argument slot of a propagation layer of `count` steps that reads wire `w`, if it lies
before the cutoff `k`. Step `j` reads `count + j`, `2 * count + 2 * j`, `j` and
`2 * count + 2 * j + 1`, in four consecutive slots, so every wire is read at most once. -/
def dagPropagatePrev (count w k : ℕ) : Option ℕ :=
  let cand :=
    if w < count then some (4 * w + 2)
    else if w < 2 * count then some (4 * (w - count))
    else if w < 4 * count then
      let d := w - 2 * count
      if d % 2 = 0 then some (4 * (d / 2) + 1)
      else some (4 * (d / 2) + 3)
    else none
  match cand with
  | some i => if i < min k (4 * count) then some i else none
  | none => none

/-- `dagPropagatePrev` is the last argument slot of the propagation layer that reads the wire
before the cutoff. -/
theorem listPrevIdx?_argWires_dagPropagateCode (count w k : ℕ) :
    listPrevIdx? (argWires (dagPropagateCode count)) (· == w) k = dagPropagatePrev count w k := by
  unfold dagPropagatePrev
  extract_lets d cand
  set wires := argWires (dagPropagateCode count)
  have len : wires.length = 4 * count := by
    unfold wires
    rw [argWires_dagPropagateCode, List.length_flatMap]
    simp [Nat.mul_comm]
  have unique (j : ℕ) (hj : j < wires.length) : wires[j]? = some w ↔ cand = some j := by
    rw [len] at hj
    unfold wires
    rw [argWires_dagPropagateCode]
    have hpos : j / 4 < (List.range count).length := by rw [List.length_range]; omega
    have block := List.getElem?_flatMap_mul_add (List.range count)
      (fun i => [count + i, 2 * count + 2 * i, i, 2 * count + 2 * i + 1])
      4 (fun _ _ => rfl) hpos (Nat.mod_lt j (by decide : 0 < 4))
    rw [Nat.div_add_mod', List.getElem_range] at block
    rw [block]
    have hm := Nat.mod_lt j (by decide : 0 < 4)
    interval_cases h : j % 4 <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, cand, ite_eq_iff,
        Option.some.injEq, reduceCtorEq, and_false, or_false] <;> omega
  have hit (j) : j < min k wires.length ∧ wires[j]? = some w ↔
      j < min k wires.length ∧ cand = some j :=
    and_congr_right fun hj => unique j (lt_min_iff.mp hj).2
  apply ForMathlib.Option.eq_of_exists_mem_ge_iff
  intro a
  rw [← listPrevIdx?_min_length, min_comm, exists_mem_listPrevIdx?_iff]
  simp only [beq_iff_eq, exists_eq_right, ← len, hit]
  cases cand with
  | none => simp
  | some i =>
    by_cases hi : i < min k wires.length <;> simp [hi, -lt_min_iff]

namespace Dag

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-! ### Budgeted search for the previous argument slot reading a wire -/

/-- Budgeted search for the largest argument slot `< k` of node `i` that reads wire `w`, with
recursion fuel `fuel` and step budget `rem`; it returns the answer and the remaining budget. Every
call costs one step. `AG` is the table of nodes whose outputs are all gates, `outFuel` the fuel of
the output lookups at balanced nodes and in the predicate search, and `budget` the fallback budget
of the predicate search. -/
def argPrevDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (outFuel budget : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult × ℕ
  | 0, rem, _, _, _ => (.unknown, rem)
  | _, 0, _, _, _ => (.unknown, 0)
  | fuel + 1, rem + 1, i, w, k =>
    if k = 0 then (.miss, rem)
    else match D.nodes[i]? with
    | none => (.miss, rem)
    | some (.leaf _ cd) =>
      (PrevResult.ofOption (listPrevIdx? (argWires cd) (· == w) k), rem)
    | some (.gen _ fam t) =>
      (PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t)) (· == w) k), rem)
    | some (.wire ..) | some (.subst ..) => (.miss, rem)
    | some (.propagate count) => (PrevResult.ofOption (dagPropagatePrev count w k), rem)
    | some (.append n c d) =>
      let Ac := K.arity c
      let sc := K.size c
      if n ≤ w ∧ w < n + sc then
        D.argPrevDesc K AG outFuel budget fuel rem c w (min k Ac)
      else if n + sc ≤ w then
        if k ≤ Ac then (.miss, rem)
        else
          let res := D.argPrevDesc K AG outFuel budget fuel rem d (w - sc) (k - Ac)
          (res.1.shift Ac, res.2)
      else
        if k ≤ Ac then D.argPrevDesc K AG outFuel budget fuel rem c w k
        else
          match D.argPrevDesc K AG outFuel budget fuel rem d w (k - Ac) with
          | (.hit j, rem1) => (.hit (Ac + j), rem1)
          | (.unknown, rem1) => (.unknown, rem1)
          | (.miss, rem1) => D.argPrevDesc K AG outFuel budget fuel rem1 c w Ac
    | some (.parallel n p a b) =>
      dagParallelPrev n p (K.arity a) (K.size a)
        (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r a u lim)
        (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r b u lim) rem w k
    | some (.replicate n m c) =>
      dagReplicatePrev n m (K.arity c) (K.size c)
        (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r c u lim) rem w k
    | some (.pi n m fam) => (PrevResult.ofOption (dagPiPrev n m fam w k), rem)
    | some (.comp n d c) =>
      let sup := D.outSupportDesc K fuel c w
      dagCompPrev n (K.arity c) (K.size c) (K.outputCount c)
        (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r c u lim)
        (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r d u lim)
        (D.outPreimagesDesc K AG fuel c w)
        (D.argPrevPredDesc K AG outFuel fuel budget d [.out c none] w sup.1 sup.2) rem w k
    | some (.balanced n op unit m fam) =>
      if m = 0 then D.argPrevDesc K AG outFuel budget fuel rem unit w k
      else
        let ts := if w < n then (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m) else []
        dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
          (D.outDesc K outFuel op)
          (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r op u lim)
          ts (dagBalFuel m) rem 0 m w k

/-- Soundness of `Dag.argPrevDesc` for every budget: on a `Dag` whose children precede their
parents and whose wires are bounded, with a valid cache and the `Dag.allGates` table, every `hit`
and `miss` matches `listPrevIdx?` over `argWires (D.code i)`, when `i < fuel` and
`i ≤ outFuel`. -/
theorem argPrevDesc_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (outFuel budget : ℕ) :
    ∀ fuel rem i, i < fuel → i ≤ outFuel → ∀ w k,
      (D.argPrevDesc K D.allGates outFuel budget fuel rem i w k).1.Sound
        (listPrevIdx? (argWires (D.code i)) (· == w) k)
  | 0, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ + 1, 0, _, _, _, _, _ => trivial
  | fuel + 1, rem + 1, i, hi, hfo, w, k => by
    have ih (j) (hj : j < i) (r u lim) :=
      argPrevDesc_sound hD hB hK outFuel budget fuel r j (by omega) (by omega) u lim
    by_cases hk : k = 0
    · subst hk
      simp [argPrevDesc, PrevResult.Sound]
    rcases hx : D.nodes[i]? with _ | x
    · simp only [argPrevDesc, hk, hx, ↓reduceIte, D.code_of_getElem?_eq_none hx]
      exact listPrevIdx?_eq_none_of_forall fun _ h => by simp at h
    have child (j) (hj : j ∈ x.children) := ih j (hD.lt hx hj)
    cases x <;> simp only [argPrevDesc, hk, hx, ↓reduceIte, hD.code_eq hx, DagNode.eval,
      DagNode.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at child ⊢
    case leaf | gen => exact PrevResult.sound_ofOption _
    case wire | subst => simp [argWires, PrevResult.Sound, listPrevIdx?]
    case propagate => simpa only [listPrevIdx?_argWires_dagPropagateCode] using
      PrevResult.sound_ofOption _
    case pi n m fam =>
      simpa only [listPrevIdx?_argWires_appendCodes fun t ht => (hB.pi i n m fam hx t ht).1] using
        PrevResult.sound_ofOption _
    case parallel n p a b =>
      have hBa : CodeBounded n (D.code a) := (hB.parallel i n p a b hx).1 ▸ hB.code a
      simp only [hK.arity_eq a, (hK a).1]
      exact dagParallelPrev_sound hBa.1 child.1 child.2 rem w k
    case replicate n m c =>
      have hBc : CodeBounded n (D.code c) := hB.replicate i n m c hx ▸ hB.code c
      simp only [hK.arity_eq c, (hK c).1]
      exact dagReplicatePrev_sound hBc.1 child rem w k
    case append n c d =>
      have hBc : CodeBounded n (D.code c) := (hB.append i n c d hx).1 ▸ hB.code c
      simp only [argWires_appendCode, hK.arity_eq c, (hK c).1]
      by_cases h1 : n ≤ w ∧ w < n + (D.code c).1.length
      · rw [ite_eq_left h1, listPrevIdx?_append_beq (not_mem_map_shiftCodeWire h1.1 h1.2)]
        exact child.1 rem w _
      rw [ite_eq_right h1]
      by_cases h2 : n + (D.code c).1.length ≤ w
      · rw [ite_eq_left h2]
        exact PrevResult.sound_append_right rfl (fun hw => h2.not_gt (hBc.1 w hw))
          (fun _ _ => shiftCodeWire_eq_iff_of_le h2) (child.2 rem _ _)
      rw [ite_eq_right h2]
      exact PrevResult.sound_append_fallback rfl
        (fun _ _ => shiftCodeWire_eq_iff_of_lt (show w < n by omega))
        (fun r j => child.1 r w j) (child.2 rem w _)
    case comp n d c =>
      have hc := hD.lt hx (j := c) (by simp [DagNode.children])
      have hd := hD.lt hx (j := d) (by simp [DagNode.children])
      obtain ⟨hcn, hdn⟩ := hB.comp i n d c hx
      have hBc : CodeBounded n (D.code c) := hcn ▸ hB.code c
      simp only [hK.arity_eq c, (hK c).1, (hK c).2.1]
      refine dagCompPrev_sound hBc child.2 child.1
        (outPreimagesDesc_spec hD hB hK fuel c (by omega) w) fun _ _ hw => ?_
      have test (o : ℕ) : D.evalPred K outFuel [.out c none] w o = true ↔
          (D.code c).2[o]? = some w := by
        rw [evalPred_out_none, outDesc_eq hD hK outFuel c (by omega)]
        cases (D.code c).2[o]? <;> simp [evalPred]
      have hPS := argPrevPredDesc_sound hD hB.toGateOutputArities hK outFuel fuel budget d
        (by omega) [.out c none] w (D.outSupportDesc K fuel c w).1
        (D.outSupportDesc K fuel c w).2 (k - (argWires (D.code c)).length)
        (fun o _ hit => outSupportDesc_spec hD hB.toGateOutputArities hB.subst hK
          fuel c w o ((test o).mp hit))
      rwa [listPrevIdx?_map,
        listPrevIdx?_congr
          (Q := fun u => decide (u < D.inputs d) && D.evalPred K outFuel [.out c none] w u)
          fun u _ => by
            rw [Bool.eq_iff_iff, beq_iff_eq, compCodeWire_eq_iff_of_lt hw,
              Bool.and_eq_true, decide_eq_true_eq, test, hdn]]
    case balanced n op unit m fam =>
      have hop := hD.lt hx (j := op) (by simp [DagNode.children])
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0]
        subst hm0
        simpa [balancedCode_eq_balancedFold] using child.2 rem w k
      obtain ⟨hopIn, hfamB⟩ := hB.balanced_pos hx (Nat.pos_of_ne_zero hm0)
      rw [ite_eq_right hm0, List.range_eq_range', ← dagBalancedRange, (hK op).1,
        (hK op).2.1, (hK op).2.2, length_argSlots]
      refine dagBalArgPrev_sound n fam (D.code op) (D.code unit)
        (fun o => outDesc_eq hD hK outFuel op (by omega) o)
        child.1 (hopIn ▸ hB.code op) hfamB
        (dagBalFuel m) rem 0 m w k (by omega) (by omega) (two_mul_le_two_pow_dagBalFuel m)
        fun hwn t ht hmem => by
          simp only [ite_eq_left hwn, List.mem_filter, decide_eq_true_eq]
          exact ⟨DagCodeFamilyPrev.mem_inputMembers fam n m w t hwn ht hmem, ht⟩

/-! ### Previous consumer of a wire -/

/-- Budgeted search for the largest consumer `< k` of node `i` that reads wire `w`. Consumer `j` is
argument slot `j` for `j < K.arity i`, and output `j - K.arity i` after that. The argument slots
are searched by `Dag.argPrevDesc` with fuel `D.nodes.length`, and the outputs carrying `w` are
listed by `Dag.outPreimagesDesc`; the answer is `unknown` if that lookup fails.

The step budget `rem` counts only the descent through argument slots. The output lookup is bounded
by the fuel instead, and the predicate search at a composition by its own budget `budget`. So an
output hit needs no budget: in the example at the end of this file, node `1` gives `(.hit 2, 0)`
for wire `2` and cutoff `3` at `rem = 0`. Conversely, `unknown` does not mean that the budget ran
out: the output lookup fails at a shared constant of a substitution, and the answer is then
`unknown` with the budget `rem` unspent. -/
def prevConsumerWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i w k : ℕ) : PrevResult × ℕ :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  let Oi := K.outputCount i
  if k ≤ Ai then D.argPrevDesc K AG fuel budget fuel rem i w k
  else
    let limOut := min (k - Ai) Oi
    if limOut = 0 then D.argPrevDesc K AG fuel budget fuel rem i w Ai
    else match D.outPreimagesDesc K AG fuel i w with
      | none => (.unknown, rem)
      | some os =>
        match ((os.filter fun o => decide (o < limOut)).map some).foldr max none with
        | some o => (.hit (Ai + o), rem)
        | none => D.argPrevDesc K AG fuel budget fuel rem i w Ai

/-- Soundness of `Dag.prevConsumerWith`: every `hit` and `miss` matches `listPrevIdx?` over the
consumers `argWires (D.code i) ++ (D.code i).2` of node `i`. -/
theorem prevConsumerWith_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (budget rem i w k : ℕ) :
    (D.prevConsumerWith K D.allGates budget rem i w k).1.Sound
      (listPrevIdx? (argWires (D.code i) ++ (D.code i).2) (· == w) k) := by
  have args (j : ℕ) :
      (D.argPrevDesc K D.allGates D.nodes.length budget D.nodes.length rem i w j).1.Sound
        (listPrevIdx? (argWires (D.code i)) (· == w) j) := by
    by_cases hi : i < D.nodes.length
    · exact argPrevDesc_sound hD hB hK _ budget _ rem i hi hi.le w j
    have hn := List.getElem?_eq_none (l := D.nodes) (Nat.le_of_not_gt hi)
    rw [D.code_of_getElem?_eq_none hn]
    generalize D.nodes.length = fuel
    cases fuel <;> cases rem <;> simp [argPrevDesc, hn, PrevResult.Sound, listPrevIdx?]
  unfold prevConsumerWith
  dsimp only
  rw [hK.arity_eq, (hK i).2.1, listPrevIdx?_append]
  split
  · exact args k
  split
  · next empty =>
    rw [← listPrevIdx?_min_length (D.code i).2, min_comm (D.code i).2.length, empty,
      listPrevIdx?_zero]
    exact args _
  · next nonempty =>
    have hi : i < D.nodes.length := by
      by_contra! h
      simp [D.code_of_getElem?_eq_none (List.getElem?_eq_none h)] at nonempty
    rcases hpre : D.outPreimagesDesc K D.allGates D.nodes.length i w with _ | os
    · trivial
    dsimp only
    rw [← listPrevIdx?_min_length, min_comm,
      listPrevIdx?_beq_eq_foldr_max _ (outPreimagesDesc_spec hD hB hK _ i hi w os hpre)]
    split <;> rename_i hmax <;> rw [hmax]
    · rfl
    · exact args _

/-- `Dag.prevConsumerWith` does not answer `unknown` for wire `w` and cutoff `k` when, with the
fuels and budgets it passes on, the output lookup `Dag.outPreimagesDesc` of `w` succeeds and the
argument slot search `Dag.argPrevDesc` of `w` does not answer `unknown` at any cutoff `k' ≤ k`. -/
theorem prevConsumerWith_ne_unknown {D : Dag WireExpr SubstExpr F} {K : DagCache}
    {AG : List Bool} {budget rem i w k : ℕ}
    (hout : (D.outPreimagesDesc K AG D.nodes.length i w).isSome)
    (harg : ∀ k' ≤ k,
      (D.argPrevDesc K AG D.nodes.length budget D.nodes.length rem i w k').1 ≠ .unknown) :
    (D.prevConsumerWith K AG budget rem i w k).1 ≠ .unknown := by
  obtain ⟨os, hos⟩ := Option.isSome_iff_exists.mp hout
  unfold prevConsumerWith
  dsimp only
  split_ifs with hk
  · exact harg k le_rfl
  · exact harg _ (by omega)
  rw [hos]
  dsimp only
  split
  · simp
  · exact harg _ (by omega)

-- Node `1` composes a NOT gate (node `0`) with itself, so its argument wires are `[0, 1]` and
-- its output is wire `2`. The input is last read at slot `0`, the inner gate at slot `1` through
-- the inner output, and the outer gate only by the output, which is consumer `2`. Node `2` runs
-- two copies of node `0` on inputs `0` and `1`: input `1` is read by the second copy, at slot `1`,
-- and the gate wire `3` of that copy is read by no slot.
private example :
    let D : Dag WireExpr SubstExpr F :=
      ⟨[.leaf 1 ([(.not, [0])], [1]), .comp 1 0 0, .replicate 1 2 0], 1⟩
    let K : DagCache := ⟨[1, 2, 2], [1, 1, 2], [1, 2, 2]⟩
    let search (i w k : ℕ) := (D.argPrevDesc K D.allGates 3 4 3 4 i w k).1
    search 1 0 2 = .hit 0 ∧ search 1 1 2 = .hit 1 ∧ search 1 2 2 = .miss ∧
      (D.prevConsumerWith K D.allGates 4 4 1 2 3).1 = .hit 2 ∧
      search 2 1 2 = .hit 1 ∧ search 2 3 2 = .miss := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Dag

end Cslib.Circuits.Boolean
