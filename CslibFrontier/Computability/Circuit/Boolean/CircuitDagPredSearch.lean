/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Foundations.Data.List.PrevIdxSearch

/-!
# Budgeted predicate search for previous argument slots on a `Dag`

The previous-consumer search on a `Dag` asks for the largest argument slot `< k` of node `i`
that reads a given wire. Where `Dag.outPreimagesDesc` cannot list the outputs of an earlier part
that carry the wire, for instance at a constant gate of a substitution node, the search instead
looks in the later part for every slot whose input wire is traced back to the wire. This file
provides that second search.

A search answers with a `PrevResult`: a hit, a certified miss, or `unknown` when its budget runs
out. `PrevResult.Sound` relates the answer to `listPrevIdx?` over the argument wires of the node,
so `unknown` is always sound. At a replicated node the search runs `replicatePrevSearch` over the
copies, with the search inside a copy as its callback. The predicate on input wires is
first-order data, a list of `PredStep`s evaluated by `Dag.evalPred`, so that a recursive call
into a child only extends the list: a parallel or replicated child shifts the wire, and the later
part of a composition traces it through an output of the earlier part. An interval of input
wires that contains every wire satisfying the predicate prunes the search, and
`Dag.childSupportImage` carries this interval across a composition whose earlier part is a single
wiring or substitution node.

## Main definitions

* `PredStep`, `Dag.evalPred`: first-order predicates on wires, traced through output descents.
* `Dag.childSupportImage`: an interval of outputs of a node that carry wires of a given interval.
* `Dag.argPrevPredDesc`: the budgeted search for the largest argument slot before a cutoff that
  reads an input wire satisfying a predicate.

## Main results

* `Dag.childSupportImage_spec`, `Dag.childSupportImage_evalPred`: the interval contains every
  output carrying a wire of the input interval, and every output traced to a wire satisfying a
  predicate supported in the input interval.
* `Dag.evalPred_out_of_allGates`: an output step through a node whose outputs are all gates
  reaches no input wire.
* `Dag.argPrevPredDesc_sound`: every `hit` and `miss` of the search agrees with `listPrevIdx?`
  over the argument wires of node `i`, for every fuel. This holds on any `Dag` whose children
  precede their parents and whose arities agree, with a valid cache and the `Dag.allGates` table,
  when `i ≤ outFuel` and `[lo, hi)` contains every input wire of node `i` that satisfies the
  predicate.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-! ### First-order wire-trace predicates -/

/-- One step in a first-order wire-trace predicate pushed across `parallel`, `replicate`, and `comp`
nodes without higher-order closures. -/
inductive PredStep where
  /-- Shift wire index by `off`: `u ↦ off + u`. -/
  | shift (off : ℕ)
  /-- Trace through output `u` of node `c`, optionally requiring the output wire `< limit`. -/
  | out (c : ℕ) (limit : Option ℕ)
  deriving DecidableEq

/-! ### Input wires through code wire maps -/

/-- A shifted wire is an input below `N` satisfying `P` exactly when the wire is an input below
`n` satisfying `P`, for any bound `n ≤ N ≤ n + off`. -/
private theorem shiftCodeWire_lt_and {n off N : ℕ} (P : ℕ → Bool) (h₁ : n ≤ N) (h₂ : N ≤ n + off)
    (u : ℕ) :
    (decide (shiftCodeWire n off u < N) && P (shiftCodeWire n off u)) =
      (decide (u < n) && P u) := by
  unfold shiftCodeWire
  split_ifs with hu
  · simp [hu, hu.trans_le h₁]
  · simp [hu, show ¬ u + off < N by omega]

/-- An input wire of the later part of a composition reads an input below `n` satisfying `P`
exactly when it is an output of the earlier part that is such an input. -/
private theorem compCodeWire_lt_and {Op : Type*} {n : ℕ} (c : List (Op × List ℕ) × List ℕ)
    (P : ℕ → Bool) (u : ℕ) :
    (decide (compCodeWire n c u < n) && P (compCodeWire n c u)) =
      match c.2[u]? with
      | some w => decide (w < n) && P w
      | none => false := by
  unfold compCodeWire
  by_cases hu : u < c.2.length
  · rw [ite_eq_left hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  · rw [ite_eq_right hu, List.getElem?_eq_none (by omega)]
    simp [show ¬ n + c.1.length + (u - c.2.length) < n by omega]

/-- In copy `q < m` of a replicated code, a wire reads an input below `m * n` satisfying `P`
exactly when it is an input `u < n` of the copy and `P (q * n + u)` holds. -/
private theorem replicateWire_lt_and {n s m q : ℕ} (P : ℕ → Bool) (hq : q < m) (u : ℕ) :
    (decide (replicateWire n s m q u < m * n) && P (replicateWire n s m q u)) =
      (decide (u < n) && P (q * n + u)) := by
  unfold replicateWire
  split_ifs with hu
  · have : q * n + u < m * n := by nlinarith
    simp [hu, this]
  · simp [hu, show ¬ m * n + q * s + (u - n) < m * n by omega]

/-! ### Budgeted predicate search over input-reading argument slots -/

namespace Dag

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- Evaluate one `PredStep`, tracing an output step with the descent `Dag.outDesc`. -/
def evalPredStep (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    PredStep → ℕ → Option ℕ
  | .shift off, u => some (off + u)
  | .out c lim, u =>
    (D.outDesc K outFuel c u).bind fun w =>
      match lim with
      | none => some w
      | some n => if w < n then some w else none

/-- Evaluate a first-order wire-trace predicate `(steps, target)` on wire `u`. -/
def evalPred (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    List PredStep → ℕ → ℕ → Bool
  | [], target, u => u == target
  | s :: rest, target, u =>
    match D.evalPredStep K outFuel s u with
    | some v => D.evalPred K outFuel rest target v
    | none => false

/-- A shift step moves the wire before the remaining steps. -/
@[simp] theorem evalPred_shift (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (off : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.shift off :: steps) target u =
      D.evalPred K outFuel steps target (off + u) := rfl

/-- An output step with a limit traces the wire and checks the limit. -/
theorem evalPred_out_some (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c n : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c (some n) :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => decide (w < n) && D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u with
  | none => rfl
  | some w => by_cases h : w < n <;> simp [h]

/-- An output step without a limit only traces the wire. -/
theorem evalPred_out_none (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c none :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u <;> rfl

/-- Conservative image of an input interval `[lo, hi)` through a single wiring or substitution
node, used when `argPrevPredDesc` pushes a predicate across a prefix `c` in `comp d c`. -/
def childSupportImage (D : Dag WireExpr SubstExpr F) (K : DagCache) (c lo hi : ℕ) : ℕ × ℕ :=
  match D.nodes[c]? with
  | some (.wire _ m f) => f.inputImage m lo hi
  | some (.subst _ m ρ) => ρ.inputImage m lo hi
  | _ => (0, K.outputCount c)

omit [DagCodeFamilySums F] in
/-- Every output of node `c` that carries an input wire in `[lo, hi)` lies in the image. -/
theorem childSupportImage_spec {D : Dag WireExpr SubstExpr F} {K : DagCache} (hK : K.Valid D)
    {c lo hi o u : ℕ} (hco : (D.code c).2[o]? = some u)
    (hun : u < D.inputs c) (hlo : lo ≤ u) (hhi : u < hi) :
    (D.childSupportImage K c lo hi).1 ≤ o ∧ o < (D.childSupportImage K c lo hi).2 := by
  have ho := (List.getElem?_eq_some_iff.mp hco).1
  unfold childSupportImage
  rcases hxc : D.nodes[c]? with _ | x
  · rw [(hK c).2.1]
    exact ⟨Nat.zero_le _, ho⟩
  · cases x with
    | wire n m f =>
      rw [D.code_of_getElem? hxc (by simp [DagNode.children])] at ho hco
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, WireExpr.wire_eq_eval,
        Option.some.injEq] at hco
      exact f.inputImage_spec ho (hco ▸ hlo) (hco ▸ hhi)
    | subst n m ρ =>
      rw [D.code_of_getElem? hxc (by simp [DagNode.children])] at ho hco
      rw [D.inputs_of_getElem? hxc] at hun
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, SubstExpr.subst_eq_eval,
        Option.some.injEq] at hco
      rcases hr : ρ.eval o with p | b
      · simp only [dagSubstWire, hr, Sum.elim_inl, id_eq] at hco
        exact ρ.inputImage_spec ho hr (hco ▸ hlo) (hco ▸ hhi)
      · simp only [dagSubstWire, hr, Sum.elim_inr] at hco
        simp only [DagNode.inputs] at hun
        omega
    | _ =>
      rw [(hK c).2.1]
      exact ⟨Nat.zero_le _, ho⟩

/-- If the input wires of node `c` below `n` that satisfy a predicate lie in `[lo, hi)`, the outputs
of `c` traced to such wires lie in `Dag.childSupportImage`. -/
theorem childSupportImage_evalPred {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {outFuel c n lo hi : ℕ} (hc : c < outFuel)
    (hn : n ≤ D.inputs c) {steps : List PredStep} {target : ℕ}
    (hsup : ∀ u < n, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) (o : ℕ)
    (hP : D.evalPred K outFuel (.out c (some n) :: steps) target o = true) :
    (D.childSupportImage K c lo hi).1 ≤ o ∧ o < (D.childSupportImage K c lo hi).2 := by
  rw [evalPred_out_some, outDesc_eq hD hK outFuel c hc] at hP
  rcases hco : (D.code c).2[o]? with _ | w
  · simp [hco] at hP
  rw [hco] at hP
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  have hw := hsup w hP.1 hP.2
  exact childSupportImage_spec hK hco (hP.1.trans_le hn) hw.1 hw.2

/-- A node whose outputs are all gates has no output below its input count, so an output step
through it with such a limit fails. -/
theorem evalPred_out_of_allGates [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities) {K : DagCache} (hK : K.Valid D)
    {outFuel c n : ℕ} (hc : c < outFuel) (hAG : D.allGates.getD c false = true)
    (hn : n ≤ D.inputs c) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c (some n) :: steps) target u = false := by
  rw [evalPred_out_some, outDesc_eq hD hK outFuel c hc]
  rcases hcu : (D.code c).2[u]? with _ | w
  · rfl
  · have hge := allGates_spec hD hA c hAG w (List.mem_of_getElem? hcu)
    simp [not_lt_of_ge (hn.trans hge)]

/-- Budgeted search for the largest argument slot `< k` of node `i` whose wire is an input wire
`u < D.inputs i` satisfying `D.evalPred K outFuel steps target u = true`, pruned using a
conservative support interval `[lo, hi)` and `budget` for `append`/`parallel`/`comp`/`replicate`
fallbacks. It answers `unknown` at `pi`, `balanced` and `propagate` nodes and whenever the fuel or
the fallback budget runs out. `Dag.argPrevPredDesc_sound` gives the premises under which its
other answers are exact. -/
def argPrevPredDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool) (outFuel : ℕ) :
    ℕ → ℕ → ℕ → List PredStep → ℕ → ℕ → ℕ → ℕ → PrevResult
  | 0, _, _, _, _, _, _, _ => .unknown
  | fuel + 1, budget, i, steps, target, lo, hi, k =>
    if k = 0 ∨ hi ≤ lo then .miss
    else match D.nodes[i]? with
    | none => .miss
    | some (.leaf n cd) =>
      PrevResult.ofOption (listPrevIdx? (argWires cd)
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.gen n fam t) =>
      PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t))
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.wire ..) | some (.subst ..) => .miss
    | some (.append _ c d) =>
      let Ac := K.arity c
      if k ≤ Ac then D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi k
      else
        match D.argPrevPredDesc K AG outFuel fuel budget d steps target lo hi (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.parallel n _ a b) =>
      let Aa := K.arity a
      if k ≤ Aa ∨ hi ≤ n then
        D.argPrevPredDesc K AG outFuel fuel budget a steps target lo (min hi n) (min k Aa)
      else
        match D.argPrevPredDesc K AG outFuel fuel budget b (.shift n :: steps) target
            (lo - n) (hi - n) (k - Aa) with
        | .hit j => .hit (Aa + j)
        | .unknown => .unknown
        | .miss =>
          if n ≤ lo then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' a steps target lo (min hi n) Aa
    | some (.comp n d c) =>
      let Ac := K.arity c
      if k ≤ Ac ∨ AG.getD c false then
        D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi (min k Ac)
      else
        let sup := D.childSupportImage K c lo hi
        match D.argPrevPredDesc K AG outFuel fuel budget d (.out c (some n) :: steps) target
            sup.1 sup.2 (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.replicate n m c) =>
      replicatePrevSearch n m (K.arity c) lo hi
        (fun b q lo' hi' lim' =>
          D.argPrevPredDesc K AG outFuel fuel b c (.shift (q * n) :: steps) target lo' hi' lim')
        budget k
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unknown

/-- At a composition `comp n d c` whose earlier part `c` is marked in the gate table `AG`, the
search continues in `c` only, with the cutoff clipped to the argument count of `c`. -/
theorem argPrevPredDesc_comp_allGates {D : Dag WireExpr SubstExpr F} {K : DagCache}
    {AG : List Bool} {outFuel fuel budget i n d c target lo hi lim : ℕ} {steps : List PredStep}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAG : AG.getD c false = true) :
    D.argPrevPredDesc K AG outFuel (fuel + 1) budget i steps target lo hi lim =
      if lim = 0 ∨ hi ≤ lo then .miss
      else D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi
        (min lim (K.arity c)) := by
  conv_lhs => unfold argPrevPredDesc
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp [htriv]
  · simp only [htriv, ↓reduceIte, hx, hAG, or_true]

/-- Soundness of `Dag.argPrevPredDesc` for every fuel: on a `Dag` whose children precede their
parents and whose arities agree, with a valid cache, the `Dag.allGates` table and `i ≤ outFuel`,
if `[lo, hi)` contains every input wire of node `i` satisfying the predicate, every `hit` and
`miss` matches `listPrevIdx?` over `argWires (D.code i)` for input wires satisfying `evalPred`. -/
theorem argPrevPredDesc_sound [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) (outFuel : ℕ) :
    ∀ fuel budget i, i ≤ outFuel →
      ∀ (steps : List PredStep) (target lo hi k : ℕ),
      (∀ u < D.inputs i, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) →
      (D.argPrevPredDesc K D.allGates outFuel fuel budget i steps target lo hi k).Sound
        (listPrevIdx? (argWires (D.code i))
          (fun u => decide (u < D.inputs i) && D.evalPred K outFuel steps target u) k)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, budget, i, hfo, steps, target, lo, hiB, k, hsup => by
    have ih (b j) (hj : j < i) := argPrevPredDesc_sound hD hA hK outFuel fuel b j (by omega)
    unfold argPrevPredDesc
    by_cases htriv : k = 0 ∨ hiB ≤ lo
    · rw [ite_eq_left htriv]
      rcases htriv with rfl | hle
      · exact listPrevIdx?_zero _ _
      · exact listPrevIdx?_eq_none_of_support hsup hle k
    rw [ite_eq_right htriv]
    rcases hx : D.nodes[i]? with _ | x
    · rw [D.code_of_getElem?_eq_none hx]
      exact listPrevIdx?_eq_none_of_forall fun _ h => by simp at h
    have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
    rw [hD.code_eq hx]
    rw [D.inputs_of_getElem? hx] at hsup ⊢
    -- The left child of an append or composition uses the parent's entire input range.
    have sameInputs {j : ℕ} (hj : j < i) (size : D.inputs j = x.inputs) (b k : ℕ) :
        (D.argPrevPredDesc K D.allGates outFuel fuel b j steps target lo hiB k).Sound
          (listPrevIdx? (argWires (D.code j))
            (fun u => decide (u < x.inputs) && D.evalPred K outFuel steps target u) k) := by
      rw [← size]
      exact ih b j hj steps target lo hiB k (fun u hu => hsup u (size ▸ hu))
    -- Transport the search through a wire map by checking the predicate pointwise.
    have mapInputs (j n : ℕ) (wire : ℕ → ℕ) (steps' : List PredStep)
        (agree : ∀ u, (decide (wire u < n) && D.evalPred K outFuel steps target (wire u)) =
          (decide (u < D.inputs j) && D.evalPred K outFuel steps' target u)) (lim : ℕ) :
        listPrevIdx? ((argWires (D.code j)).map wire)
          (fun u => decide (u < n) && D.evalPred K outFuel steps target u) lim =
        listPrevIdx? (argWires (D.code j))
          (fun u => decide (u < D.inputs j) && D.evalPred K outFuel steps' target u) lim := by
      rw [listPrevIdx?_map]
      exact listPrevIdx?_congr fun u _ => agree u
    cases x with
    | leaf _ _ | gen _ _ _ => exact PrevResult.sound_ofOption _
    | wire _ _ _ => simp [DagNode.eval, PrevResult.Sound, listPrevIdx?]
    | subst _ _ _ => simp [DagNode.eval, argWires, PrevResult.Sound, listPrevIdx?]
    | append n c d =>
      have hc := hlt c (by simp [DagNode.children])
      obtain ⟨hcn, hdn⟩ := hA.append i n c d hx
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_appendCode]
      have hDmap := mapInputs d n (shiftCodeWire n (D.code c).1.length) steps fun u => by
        rw [shiftCodeWire_lt_and _ le_rfl (Nat.le_add_right ..), hdn]
      refine PrevResult.sound_pred_append (hK.arity_eq c).symm id
        (fun h h' => (h'.not_ge h).elim) (fun _ => sameInputs hc hcn budget k)
        (by
          rw [hDmap, hdn]
          exact sameInputs (hlt d (by simp [DagNode.children])) hdn budget _)
        (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
    | parallel n p a b =>
      have ha := hlt a (by simp [DagNode.children])
      have hb := hlt b (by simp [DagNode.children])
      obtain ⟨han, hbp⟩ := hA.parallel i n p a b hx
      have hAa := hK.arity_eq a
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_parallelCode]
      have hAmap := mapInputs a (n + p) (shiftCodeWire n p) steps fun u => by
        rw [shiftCodeWire_lt_and _ (Nat.le_add_right ..) le_rfl, han]
      have hBmap := mapInputs b (n + p)
          (shiftCodeWire (n + p) (D.code a).1.length ∘ shiftCodeWire 0 n)
          (.shift n :: steps) fun u => by
        rw [Function.comp_apply, shiftCodeWire_lt_and _ le_rfl (Nat.le_add_right ..), hbp,
          evalPred_shift]
        simp [shiftCodeWire, Nat.add_comm u n]
      have hsupA : ∀ u < D.inputs a,
          D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < min hiB n := fun u hu hP => by
        have := hsup u (by omega) hP
        omega
      have hsupB : ∀ u < D.inputs b, D.evalPred K outFuel (.shift n :: steps) target u = true →
          lo - n ≤ u ∧ u < hiB - n := fun u hu hP => by
        have := hsup (n + u) (by omega) hP
        omega
      refine PrevResult.sound_pred_append ((List.length_map _).trans hAa.symm) Or.inl
        (fun h hk => by
          rw [hBmap]
          exact listPrevIdx?_eq_none_of_support hsupB (by omega) _)
        (fun _ => by
          rw [hAmap, ← listPrevIdx?_min_length, ← hAa, min_comm (K.arity a)]
          exact ih budget a ha steps target lo (min hiB n) _ hsupA)
        (by
          rw [hBmap]
          exact ih budget b hb (.shift n :: steps) target (lo - n) (hiB - n) _ hsupB)
        (fun _ => (hAmap _).trans (listPrevIdx?_eq_none_of_support hsupA (by omega) _))
        (fun b' => (hAmap _).symm ▸ ih b' a ha steps target lo (min hiB n) _ hsupA)
    | comp n d c =>
      have hc := hlt c (by simp [DagNode.children])
      obtain ⟨hcn, hdn⟩ := hA.comp i n d c hx
      have hAc := hK.arity_eq c
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_compCode]
      have hDmap := mapInputs d n (compCodeWire n (D.code c)) (.out c (some n) :: steps)
        fun u => (compCodeWire_lt_and _ _ u).trans <| by
          rw [hdn, evalPred_out_some, outDesc_eq hD hK outFuel c (by omega)]
          rcases hu : (D.code c).2[u]? with _ | w
          · simp
          · simp [(List.getElem?_eq_some_iff.mp hu).1]
      refine PrevResult.sound_pred_append hAc.symm Or.inl ?_
        (fun _ => by
          rw [← listPrevIdx?_min_length, ← hAc, min_comm]
          exact sameInputs hc hcn budget _)
        ?_ (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
      · -- An all-gates earlier part has no output below `n`, so the later part reads no input.
        intro h hk
        rw [hDmap]
        refine listPrevIdx?_eq_none_of_forall fun u _ => ?_
        rw [evalPred_out_of_allGates hD hA hK (by omega) (h.resolve_left hk.not_ge) hcn.ge,
          Bool.and_false]
      · rw [hDmap]
        exact ih budget d (hlt d (by simp [DagNode.children])) (.out c (some n) :: steps) target
          _ _ _ fun o _ => childSupportImage_evalPred hD hK (by omega) hcn.ge hsup o
    | replicate n m c =>
      have hcn : D.inputs c = n := hA.replicate i n m c hx
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_replicateCode]
      refine replicatePrevSearch_sound (fun q => by simp [hK.arity_eq c]) ?_
        (fun b q lim hqm _ _ => ?_) budget k
      · intro q hqm x hx hQ
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        have hQ' := (replicateWire_lt_and (D.evalPred K outFuel steps target) hqm u).symm.trans hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ'
        have := hsup _ (by nlinarith) hQ'.2
        have := Nat.add_one_mul q n
        omega
      · rw [mapInputs c (m * n) (replicateWire n (D.code c).1.length m q) (.shift (q * n) :: steps)
          fun u => by rw [replicateWire_lt_and _ hqm, hcn, evalPred_shift]]
        refine ih b c (hlt c (by simp [DagNode.children])) (.shift (q * n) :: steps) target
          _ _ lim fun u hu hP => ?_
        rw [hcn] at hu
        rw [evalPred_shift] at hP
        have hw := hsup _ (by nlinarith) hP
        split <;> omega
    | pi _ _ _ | balanced _ _ _ _ _ | propagate _ => exact trivial

-- A composition whose earlier part is a substitution: its only argument slot reads the input
-- through the substitution's output, so the predicate search finds it. For target `1` with the
-- interval `[1, 2)`, the image of the interval under the substitution is empty, and the pruned
-- search certifies a miss.
private example [DagCodeFamilyGates F] :
    let D : Dag WireExpr SubstExpr F :=
      ⟨[.subst 1 1 (.inp .idE), .leaf 1 ([(.not, [0])], [1]), .comp 1 1 0], 2⟩
    let K : DagCache := ⟨[2, 1, 3], [1, 1, 1], [0, 1, 1]⟩
    D.argPrevPredDesc K D.allGates 3 3 1 2 [] 0 0 1 1 = .hit 0 ∧
      D.argPrevPredDesc K D.allGates 3 3 1 2 [] 1 1 2 1 = .miss := by
  intro D K
  have hD : D.ChildrenEarlier := by
    rintro (_ | _ | _ | i) hi <;> simp [D, DagNode.children] at hi ⊢
    omega
  -- The substitution's output is its input wire, so it is not a gate.
  have h0 : D.allGates.getD 0 false = false := hD.allGates_eq (x := .subst 1 1 (.inp .idE)) rfl
  generalize D.allGates = AG at h0 ⊢
  rcases AG with _ | ⟨b, AG⟩
  · exact ⟨rfl, rfl⟩
  · obtain rfl : b = false := h0
    exact ⟨rfl, rfl⟩

end Dag

end Cslib.Circuits.Boolean
