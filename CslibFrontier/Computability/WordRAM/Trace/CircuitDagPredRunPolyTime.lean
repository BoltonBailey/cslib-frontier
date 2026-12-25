/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrevIdx
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCachePolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPredPolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The predicate-search machine of a circuit DAG in polynomial time

`argPrevPredBounded b` (in `CircuitDagPredRun`) looks for the last argument slot before a cutoff
of a circuit-DAG node that reads an input wire satisfying a predicate, with fallback budget `b`. It
runs a frame-stack machine whose unwinding steps call the searches at budget `b - 1`. This file
shows that, for every fixed `b`, the search is polynomial-time on the DAGs
`Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, encoded by `eAugDag`, with the
size cache `eDagCache`.

The proof is by induction on `b`. A descent step pushes at most one frame, a copy of the current
query with fields no wider than the encodings of the DAG, the cache and the query, and a hit lies
below the slot count of its query (`predRunWith_hit_lt`), so after `s` of the `2 * fuel + 1` steps
the state has encoding length polynomial in the input and in `s`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePredQuery`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eRepQuery`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePredFrame`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePredState`: encodings of the queries, frames
  and states of the machine, with fuels and nodes in unary and the other numbers in binary.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.argPrevPredBounded_polyTime`: for every fixed
  fallback budget, `argPrevPredBounded` is polynomial-time in a unary output-descent budget, node
  fuel, search fuel and node, binary target, wire interval and cutoff, and predicate steps under
  `encList ePredStep`.
-/

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_lt' binary_le' binary_add' binary_sub' binary_mul' binary_div'
  binary_min' dagCache_arity_polyTime listGetDWithInput childSupportImage_polyTime
  prevResult_shift_polyTime augFamily_memberCode_polyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Encodings -/

private enc_structure ePredPar : PredPar AugFamily where
  dag : eAugDag,
  cache : eDagCache,
  allGates : (encList encBool),
  outSteps : encUnary,
  outFuel : encUnary

/-- Encoding of `PredQuery`: the fuel and node in unary, and the other numbers in binary. -/
enc_structure ePredQuery : PredQuery where
  fuel : encUnary,
  node : encUnary,
  steps : (encList ePredStep),
  target : encNat,
  lo : encNat,
  hi : encNat,
  limit : encNat

/-- Encoding of `RepQuery`: the fuel and node in unary, and the other numbers in binary. -/
enc_structure eRepQuery : RepQuery where
  inputs : encNat,
  arity : encNat,
  lo : encNat,
  hi : encNat,
  qLo : encNat,
  fuel : encUnary,
  node : encUnary,
  steps : (encList ePredStep),
  target : encNat,
  copy : encNat

/-- Encoding of `PredFrame`: a shift in binary, and a fallback by its query. -/
enc_inductive ePredFrame : PredFrame where
  | shift : encNat
  | fallback : ePredQuery
  | repFallback : eRepQuery

attribute [nolint defsWithUnderscore] ePredFrame_toSum ePredFrame_elim

/-- Encoding of `PredState`: a query or an answer, with its frame stack. -/
enc_inductive ePredState : PredState where
  | desc : ePredQuery, (encList ePredFrame)
  | unwind : ePrevResult, (encList ePredFrame)

attribute [nolint defsWithUnderscore] ePredState_toSum ePredState_elim

/-! ### Searches with bounded hits -/

/-- A polynomial-time search whose hits lie below the slot count `limit` of its query. -/
private structure SearchBound {Q : Type} (enc : Q ↪ List Bool) (limit : Q → ℕ)
    (run : PredPar AugFamily → Q → PrevResult) : Prop where
  time : ComputableInPolyTime (fun p : PredPar AugFamily × Q => run p.1 p.2)
    (encProd ePredPar enc) ePrevResult
  hit_lt : ∀ par q j, run par q = .hit j → j < limit q

private abbrev PredBound := SearchBound ePredQuery PredQuery.limit
private abbrev RepBound := SearchBound eRepQuery fun rq => (rq.copy + 1) * rq.arity

private theorem SearchBound.comp {Q : Type} {enc : Q ↪ List Bool} {limit : Q → ℕ}
    {run : PredPar AugFamily → Q → PrevResult} (h : SearchBound enc limit run) {γ : Type}
    {encIn : γ ↪ List Bool} {par : γ → PredPar AugFamily} {q : γ → Q}
    (hpar : ComputableInPolyTime par encIn ePredPar) (hq : ComputableInPolyTime q encIn enc) :
    ComputableInPolyTime (fun x => run (par x) (q x)) encIn ePrevResult :=
  h.time.comp (hpar.prod hq)

/-! ### One step of the machine -/

private theorem codePrevPred_polyTime {par : γ → PredPar AugFamily} {q : γ → PredQuery}
    {n : γ → ℕ} {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hpar : ComputableInPolyTime par encIn ePredPar) (hq : ComputableInPolyTime q encIn ePredQuery)
    (hn : ComputableInPolyTime n encIn encNat) (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => PrevResult.ofOption
      (listPrevIdx? (argWires (cd x)) (fun u => decide (u < n x) &&
        evalPredBounded (par x).dag (par x).cache (par x).outSteps (par x).outFuel (q x).steps
          (q x).target u) (q x).limit))
      encIn ePrevResult := by
  have hp := fst encIn encNat
  refine prevResult_ofOption_polyTime (computableInPolyTime_listPrevIdx? (argWires_polyTime hcd)
    (bool_and' (binary_lt' (snd _ _) (hn.comp hp)) ?_) (by polytime))
  exact evalPredBounded_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (snd _ _)

/-- Case analysis on a computed `PredFrame` is polynomial-time when each branch is. -/
private theorem predFrame_cases_polyTime {β : Type} {encB : β ↪ List Bool} {fr : γ → PredFrame}
    {fShift : γ → ℕ → β} {fFb : γ → PredQuery → β} {fRep : γ → RepQuery → β}
    (hfr : ComputableInPolyTime fr encIn ePredFrame)
    (hShift : ComputableInPolyTime (fun p : γ × ℕ => fShift p.1 p.2) (encProd encIn encNat) encB)
    (hFb : ComputableInPolyTime (fun p : γ × PredQuery => fFb p.1 p.2)
      (encProd encIn ePredQuery) encB)
    (hRep : ComputableInPolyTime (fun p : γ × RepQuery => fRep p.1 p.2)
      (encProd encIn eRepQuery) encB) :
    ComputableInPolyTime (fun x => PredFrame.casesOn (fr x) (fShift x) (fFb x) (fRep x))
      encIn encB :=
  ((ePredFrame_elim_polyTime hShift hFb hRep).comp (id'.prod hfr)).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases fr x <;> simp [ePredFrame_elim, ePredFrame_toSum]

-- The descent step at a node `nd`, after the fuel and the empty cases.
private def predNodeStep (par : PredPar AugFamily) (q : PredQuery) (frames : List PredFrame)
    (f : ℕ) (nd : DagNode WireExpr SubstExpr AugFamily) : PredState :=
  let D := par.dag; let K := par.cache
  let steps := q.steps; let target := q.target; let lo := q.lo; let hi := q.hi; let k := q.limit
  let look (n : ℕ) (cd : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : PredState :=
    .unwind (PrevResult.ofOption (listPrevIdx? (argWires cd)
      (fun u => decide (u < n) && evalPredBounded D K par.outSteps par.outFuel steps target u)
      k)) frames
  DagNode.casesOn (motive := fun _ => PredState) nd look
    (fun n fam t => look n (DagCodeFamily.member fam t))
    (fun n d c =>
      if k ≤ K.arity c ∨ par.allGates.getD c false then
        .desc ⟨f, c, steps, target, lo, hi, min k (K.arity c)⟩ frames
      else
        let sup := D.childSupportImage K c lo hi
        let fr := if K.arity c = 0 then .shift 0
          else .fallback ⟨f, c, steps, target, lo, hi, K.arity c⟩
        if sup.2 ≤ sup.1 then
          if f = 0 then .unwind .unknown (fr :: frames) else .unwind .miss (fr :: frames)
        else .desc ⟨f, d, .out c (some n) :: steps, target, sup.1, sup.2, k - K.arity c⟩
          (fr :: frames))
    (fun _ c d =>
      if k ≤ K.arity c then .desc ⟨f, c, steps, target, lo, hi, k⟩ frames
      else
        let fr := if K.arity c = 0 then .shift 0
          else .fallback ⟨f, c, steps, target, lo, hi, K.arity c⟩
        .desc ⟨f, d, steps, target, lo, hi, k - K.arity c⟩ (fr :: frames))
    (fun n m c =>
      let Ac := K.arity c
      if Ac = 0 ∨ m = 0 ∨ n = 0 then .unwind .miss frames
      else if min m ((hi + n - 1) / n) ≤ lo / n then .unwind .miss frames
      else
        let qMax := min (min m ((hi + n - 1) / n) - 1) ((k - 1) / Ac)
        if qMax < lo / n then .unwind .miss frames
        else
          let fr := if qMax ≤ lo / n then .shift (qMax * Ac)
            else .repFallback ⟨n, Ac, lo, hi, lo / n, f, c, steps, target, qMax⟩
          .desc ⟨f, c, .shift (qMax * n) :: steps, target,
            if qMax = lo / n then lo - qMax * n else 0, min n (hi - qMax * n),
            min Ac (k - qMax * Ac)⟩ (fr :: frames))
    (fun n _ a b =>
      if k ≤ K.arity a ∨ hi ≤ n then
        .desc ⟨f, a, steps, target, lo, min hi n, min k (K.arity a)⟩ frames
      else
        let fr := if n ≤ lo then .shift (K.arity a)
          else .fallback ⟨f, a, steps, target, lo, min hi n, K.arity a⟩
        .desc ⟨f, b, .shift n :: steps, target, lo - n, hi - n, k - K.arity a⟩
          (fr :: frames)) (fun _ _ _ => .unwind .miss frames) (fun _ _ _ => .unwind .miss frames)
    (fun _ _ _ => .unwind .unknown frames) (fun _ _ _ _ _ => .unwind .unknown frames)
    fun _ => .unwind .unknown frames

private theorem predNodeStep_polyTime {par : γ → PredPar AugFamily} {q : γ → PredQuery}
    {frames : γ → List PredFrame} {f : γ → ℕ} {nd : γ → DagNode WireExpr SubstExpr AugFamily}
    (hpar : ComputableInPolyTime par encIn ePredPar) (hq : ComputableInPolyTime q encIn ePredQuery)
    (hfr : ComputableInPolyTime frames encIn (encList ePredFrame))
    (hf : ComputableInPolyTime f encIn encUnary) (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => predNodeStep (par x) (q x) (frames x) (f x) (nd x))
      encIn ePredState := by
  dsimp only [predNodeStep]
  apply augNode_cases_polyTime hnd
  case hLeaf =>
    exact ePredState_unwind_polyTime
      (codePrevPred_polyTime (by polytime) (by polytime) (by polytime) (by polytime))
      (by polytime)
  case hGen =>
    exact ePredState_unwind_polyTime
      (codePrevPred_polyTime (by polytime) (by polytime) (by polytime)
        (by simp only [DagCodeFamily.member]; polytime)) (by polytime)
  all_goals
    repeat' first
      | apply ite_decide | apply decide_or
      | apply ePredState_desc_polyTime | apply ePredState_unwind_polyTime
      | apply ePredQuery_mk_polyTime | apply cons'
    all_goals polytime

private theorem predDescStep_eq (par : PredPar AugFamily) (q : PredQuery)
    (frames : List PredFrame) : predDescStep par q frames =
      Nat.casesOn (motive := fun _ => PredState) q.fuel (.unwind .unknown frames) fun f =>
        if q.limit = 0 ∨ q.hi ≤ q.lo then .unwind .miss frames
        else par.dag.nodes[q.node]?.elim (.unwind .miss frames) (predNodeStep par q frames f) := by
  obtain ⟨_ | f, i, steps, target, lo, hi, k⟩ := q
  · rfl
  dsimp only [predDescStep]
  by_cases hb : k = 0 ∨ hi ≤ lo <;> simp only [hb, ↓reduceIte]
  cases par.dag.nodes[i]? with
  | none => rfl
  | some nd => cases nd <;> rfl

private theorem predDescStep_polyTime :
    ComputableInPolyTime (fun p : PredPar AugFamily × PredQuery × List PredFrame =>
        predDescStep p.1 p.2.1 p.2.2)
      (encProd ePredPar (encProd ePredQuery (encList ePredFrame))) ePredState := by
  simp only [predDescStep_eq]
  apply unary_casesOn (by polytime) (by polytime)
  apply ite_decide (decide_or (by polytime) (by polytime)) (by polytime)
  apply optionElimWithInput (by polytime) (by polytime)
  exact predNodeStep_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (snd _ _)

private theorem predUnwindStep_polyTime {lp : PredPar AugFamily → PredQuery → PrevResult}
    {lr : PredPar AugFamily → RepQuery → PrevResult} (hlp : PredBound lp) (hlr : RepBound lr) :
    ComputableInPolyTime (fun p : PredPar AugFamily × PrevResult × List PredFrame =>
        predUnwindStep lp lr p.1 p.2.1 p.2.2)
      (encProd ePredPar (encProd ePrevResult (encList ePredFrame))) ePredState := by
  have h : ComputableInPolyTime (fun p : PredPar AugFamily × PrevResult × List PredFrame =>
      let res := p.2.1; let frames := p.2.2.tail
      p.2.2.head?.elim (.unwind res []) fun fr =>
        PredFrame.casesOn (motive := fun _ => PredState) fr
          (fun off => .unwind (res.shift off) frames)
          (fun q => PrevResult.casesOn (motive := fun _ => PredState) res
            (fun j => .unwind (.hit (q.limit + j)) frames) (.unwind (lp p.1 q) frames)
            (.unwind .unknown frames))
          fun rq => PrevResult.casesOn (motive := fun _ => PredState) res
            (fun j => .unwind (.hit (rq.copy * rq.arity + j)) frames)
            (.unwind (lr p.1 { rq with copy := rq.copy - 1 }) frames) (.unwind .unknown frames))
      (encProd ePredPar (encProd ePrevResult (encList ePredFrame))) ePredState := by
    dsimp only
    apply optionElimWithInput (encB := ePredFrame) (by polytime) (by polytime)
    apply predFrame_cases_polyTime (snd _ _) (by polytime)
    · exact prevResult_cases_polyTime (by polytime) (by polytime)
        (ePredState_unwind_polyTime (hlp.comp (by polytime) (by polytime)) (by polytime))
        (by polytime)
    · exact prevResult_cases_polyTime (by polytime) (by polytime)
        (ePredState_unwind_polyTime (hlr.comp (by polytime) (by polytime)) (by polytime))
        (by polytime)
  refine h.of_enc_eq fun ⟨_, res, frames⟩ => congrArg ePredState ?_
  rcases frames with _ | ⟨_ | _ | _, _⟩
  · rfl
  · rfl
  all_goals cases res <;> rfl

/-! ### Size bounds along a run -/

private theorem length_ePredQuery (q : PredQuery) :
    (ePredQuery q).length = 2 * q.fuel + 2 * q.node + 2 * (encList ePredStep q.steps).length +
      2 * q.target.size + 2 * q.lo.size + 2 * q.hi.size + q.limit.size + 6 :=
  by apply le_antisymm <;> enc_len [ePredQuery_apply, length_encNat_eq_size]

private theorem length_eRepQuery (rq : RepQuery) :
    (eRepQuery rq).length = 2 * rq.inputs.size + 2 * rq.arity.size + 2 * rq.lo.size +
      2 * rq.hi.size + 2 * rq.qLo.size + 2 * rq.fuel + 2 * rq.node +
      2 * (encList ePredStep rq.steps).length + 2 * rq.target.size + rq.copy.size + 9 :=
  by apply le_antisymm <;> enc_len [eRepQuery_apply, length_encNat_eq_size]

private theorem length_ePredFrame (fr : PredFrame) : (ePredFrame fr).length = match fr with
      | .shift off => off.size + 1
      | .fallback q => (ePredQuery q).length + 2
      | .repFallback rq => (eRepQuery rq).length + 2 := by
  cases fr <;> apply le_antisymm <;>
    enc_len [ePredFrame_apply, ePredFrame_toSum, length_encNat_eq_size]

/-- Every query and frame of a state, and the answer that it passes on, has encoding length at
most `W`, and the state has at most `L` frames. -/
private def PredStateOk (L W : ℕ) : PredState → Prop
  | .desc q frs =>
    (ePredQuery q).length ≤ W ∧ frs.length ≤ L ∧ ∀ fr ∈ frs, (ePredFrame fr).length ≤ W
  | .unwind res frs =>
    (ePrevResult res).length ≤ W ∧ frs.length ≤ L ∧ ∀ fr ∈ frs, (ePredFrame fr).length ≤ W

private theorem predStateOk_unwind {L W : ℕ} {v : PrevResult} {frs : List PredFrame} (hW : 2 ≤ W)
    (hv : ∀ j, v = .hit j → j.size + 1 ≤ W) (hlen : frs.length ≤ L)
    (hfrs : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W) : PredStateOk L W (.unwind v frs) := by
  refine ⟨?_, hlen, hfrs⟩
  cases v with
  | hit j =>
    have := hv j rfl
    enc_len [ePrevResult_apply, ePrevResult_toSum, length_encNat_eq_size]
  | miss | unknown => enc_len [ePrevResult_apply, ePrevResult_toSum, encUnit_apply]

-- An unwinding step passes on a shifted hit, which is at most one bit wider than the frame or the
-- answer, or the answer of a lower-budget search, which is bounded by the slots of its query.
private theorem predUnwindStep_ok {lp : PredPar AugFamily → PredQuery → PrevResult}
    {lr : PredPar AugFamily → RepQuery → PrevResult}
    (hlp : ∀ par q j, lp par q = .hit j → j < q.limit)
    (hlr : ∀ par rq j, lr par rq = .hit j → j < (rq.copy + 1) * rq.arity)
    (par : PredPar AugFamily) {L W C : ℕ} (hC : 2 ≤ C) {res : PrevResult}
    {frs : List PredFrame} (hres : (ePrevResult res).length ≤ W) (hlen : frs.length ≤ L)
    (hfrs : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W) :
    PredStateOk (L + 1) (W + C) (predUnwindStep lp lr par res frs) := by
  rcases frs with _ | ⟨fr, tl⟩
  · exact ⟨by omega, by simp, by simp⟩
  obtain ⟨top, tail⟩ := List.forall_mem_cons.mp hfrs
  have ok (v : PrevResult) (hv : ∀ j, v = .hit j → j.size + 1 ≤ W + C) :
      PredStateOk (L + 1) (W + C) (.unwind v tl) :=
    predStateOk_unwind (by omega) hv (by simp at hlen; omega) fun fr h =>
      (tail fr h).trans (by omega)
  have shifted (off : ℕ) (hoff : off.size + 1 ≤ W) :
      PredStateOk (L + 1) (W + C) (.unwind (res.shift off) tl) := by
    refine ok _ fun j hj => ?_
    rcases res with i | _ | _ <;> cases hj
    have := Nat.size_add_le_max off i
    enc_len [ePrevResult_apply, ePrevResult_toSum, length_encNat_eq_size] at hres
  rcases fr with off | q | rq <;> rw [length_ePredFrame] at top <;> dsimp only at top
  · exact shifted off top
  · rw [length_ePredQuery] at top
    cases res with
    | hit j => exact shifted q.limit (by omega)
    | unknown => exact ok _ fun _ h => by cases h
    | miss =>
      refine ok _ fun j hj => ?_
      have := Nat.size_le_size (hlp par q j hj).le
      omega
  · rw [length_eRepQuery] at top
    have hmul := Nat.size_mul_le rq.copy rq.arity
    cases res with
    | hit j => exact shifted (rq.copy * rq.arity) (by omega)
    | unknown => exact ok _ fun _ h => by cases h
    | miss =>
      refine ok _ fun j hj => ?_
      have hlt := hlr par _ j hj
      have hle : (rq.copy - 1 + 1) * rq.arity ≤ rq.copy * rq.arity + rq.arity :=
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))).trans_eq (Nat.succ_mul ..)
      have := Nat.size_le_size (hlt.le.trans hle)
      have := Nat.size_add_le_max (rq.copy * rq.arity) rq.arity
      omega

-- A descent step at a replicated node stores the copy bound `qMax < m` and multiples of it.
private theorem predNodeStep_replicate_ok {par : PredPar AugFamily} {L W C : ℕ}
    (hC : 12 * (encList eAugNode par.dag.nodes).length + 4 * (eDagCache par.cache).length + 40 ≤ C)
    {q : PredQuery} {frs : List PredFrame} {f n m c : ℕ}
    (hN : n.size + m.size + c ≤ (encList eAugNode par.dag.nodes).length) (hf : f < q.fuel)
    (hq : (ePredQuery q).length ≤ W) (hlen : frs.length ≤ L)
    (hfrs : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W + C) :
    PredStateOk (L + 1) (W + C) (predNodeStep par q frs f (.replicate n m c)) := by
  obtain ⟨D, K, AG, os, ofuel⟩ := par
  obtain ⟨fuel, i, steps, target, lo, hi, k⟩ := q
  dsimp only at hC hN hf
  simp only [length_ePredQuery] at hq
  have := size_dagCache_arity_le K c
  dsimp only [predNodeStep]
  iterate 3
    split
    · exact predStateOk_unwind (by omega) (fun _ h => by cases h) (by omega) hfrs
  set qMax := min (min m ((hi + n - 1) / n) - 1) ((k - 1) / K.arity c) with hqMax
  have hqm : qMax < m := by omega
  have hqLo : (lo / n).size ≤ m.size := Nat.size_le_size (by omega)
  have := Nat.size_le_size (Nat.div_le_self lo n)
  have := Nat.size_mul_le qMax n
  have := Nat.size_mul_le qMax (K.arity c)
  have := Nat.size_le_size hqm.le
  have := Nat.size_le_size (Nat.min_le_left (K.arity c) (k - qMax * K.arity c))
  have := Nat.size_le_size (Nat.min_le_left n (hi - qMax * n))
  have hlo' : (if qMax = lo / n then lo - qMax * n else 0).size ≤ lo.size := by
    split_ifs <;> [exact Nat.size_le_size (Nat.sub_le _ _); simp]
  refine ⟨by enc_len [length_ePredQuery, ePredStep_apply, ePredStep_toSum, length_encNat_eq_size],
    by simp; omega, List.forall_mem_cons.mpr ⟨?_, hfrs⟩⟩
  split_ifs <;> enc_len [length_ePredFrame, length_eRepQuery, length_encNat_eq_size]

-- A descent step stores node fields, cached arities and support-image ends, each bounded by the
-- encodings of the DAG and the cache, in a query or frame that otherwise copies the current query.
private theorem predNodeStep_ok {par : PredPar AugFamily} {L W C : ℕ}
    (hC : 12 * (encList eAugNode par.dag.nodes).length + 4 * (eDagCache par.cache).length + 40 ≤ C)
    {q : PredQuery} {frs : List PredFrame} {f : ℕ} {nd : DagNode WireExpr SubstExpr AugFamily}
    (hnd : nd ∈ par.dag.nodes) (hf : f < q.fuel) (hq : (ePredQuery q).length ≤ W)
    (hlen : frs.length ≤ L) (hfrs : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W + C) :
    PredStateOk (L + 1) (W + C) (predNodeStep par q frs f nd) := by
  have hN := (payload_le_length_eAugNode nd).trans (length_le_encList_of_mem eAugNode hnd)
  cases nd with dsimp only at hN
  | replicate => exact predNodeStep_replicate_ok hC hN hf hq hlen hfrs
  | _ => ?_
  all_goals
    obtain ⟨D, K, AG, os, ofuel⟩ := par
    obtain ⟨fuel, i, steps, target, lo, hi, k⟩ := q
    dsimp only at hC hN hf
    simp only [length_ePredQuery] at hq
    dsimp only [predNodeStep]
    have hlen2 {fr : PredFrame} : (fr :: frs).length ≤ L + 1 := by simp; omega
    have hAc (c : ℕ) := size_dagCache_arity_le K c
    have fallback (c : ℕ) (hc : c ≤ (encList eAugNode D.nodes).length) :
        ∀ fr ∈ (if K.arity c = 0 then .shift 0
          else .fallback ⟨f, c, steps, target, lo, hi, K.arity c⟩) :: frs,
          (ePredFrame fr).length ≤ W + C := by
      refine List.forall_mem_cons.mpr ⟨?_, hfrs⟩
      have := hAc c
      split_ifs <;> enc_len [length_ePredFrame, length_ePredQuery, Nat.size_zero]
    have unwind {v : PrevResult} {frs' : List PredFrame} (h1 : frs'.length ≤ L + 1)
        (h2 : ∀ fr ∈ frs', (ePredFrame fr).length ≤ W + C)
        (hv : ∀ j, v = .hit j → j.size ≤ k.size) : PredStateOk (L + 1) (W + C) (.unwind v frs') :=
      predStateOk_unwind (by omega) (fun j h => (hv j h).trans_lt (by omega)) h1 h2
    try first
      | exact unwind (by omega) hfrs fun _ h => by cases h
      | exact unwind (by omega) hfrs fun j hj => by
          rcases h : listPrevIdx? _ _ k with _ | j' <;> rw [h] at hj <;> cases hj
          exact Nat.size_le_size (listPrevIdx?_eq_some_iff.mp h).1.le
  case append n c d =>
    have := Nat.size_le_size (Nat.sub_le k (K.arity c))
    split
    · exact ⟨by enc_len [length_ePredQuery], by omega, hfrs⟩
    · exact ⟨by enc_len [length_ePredQuery], hlen2, fallback c (by omega)⟩
  case parallel n p a b =>
    have := hAc a
    have := Nat.size_le_size (Nat.min_le_left hi n)
    have := Nat.size_le_size (Nat.min_le_left k (K.arity a))
    split
    · exact ⟨by enc_len [length_ePredQuery], by omega, hfrs⟩
    · have := Nat.size_le_size (Nat.sub_le lo n)
      have := Nat.size_le_size (Nat.sub_le hi n)
      have := Nat.size_le_size (Nat.sub_le k (K.arity a))
      refine ⟨by enc_len [length_ePredQuery, ePredStep_apply, ePredStep_toSum,
        length_encNat_eq_size], hlen2, List.forall_mem_cons.mpr ⟨?_, hfrs⟩⟩
      split_ifs <;> enc_len [length_ePredFrame, length_ePredQuery, Nat.size_zero]
  case comp n d c =>
    have := Nat.size_le_size (Nat.min_le_left k (K.arity c))
    have := Nat.size_le_size (Nat.sub_le k (K.arity c))
    split
    · exact ⟨by enc_len [length_ePredQuery], by omega, hfrs⟩
    split
    · split <;> exact unwind hlen2 (fallback c (by omega)) (fun _ h => by cases h)
    · have h2 := size_childSupportImage_snd_le D K c lo hi
      have h1 : (D.childSupportImage K c lo hi).1.size ≤ (D.childSupportImage K c lo hi).2.size :=
        Nat.size_le_size (by omega)
      exact ⟨by enc_len [length_ePredQuery, ePredStep_apply, ePredStep_toSum, encOption_some,
        length_encNat_eq_size], hlen2, fallback c (by omega)⟩

private theorem predDescStep_ok {par : PredPar AugFamily} {L W C : ℕ}
    (hC : 12 * (encList eAugNode par.dag.nodes).length + 4 * (eDagCache par.cache).length + 40 ≤ C)
    {q : PredQuery} {frs : List PredFrame} (hq : (ePredQuery q).length ≤ W)
    (hlen : frs.length ≤ L) (hfrs : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W) :
    PredStateOk (L + 1) (W + C) (predDescStep par q frs) := by
  have hfrs' : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W + C :=
    fun fr h => (hfrs fr h).trans (by omega)
  have miss {v : PrevResult} (hv : ∀ j, v ≠ .hit j) : PredStateOk (L + 1) (W + C) (.unwind v frs) :=
    predStateOk_unwind (by omega) (fun j h => absurd h (hv j)) (by omega) hfrs'
  rw [predDescStep_eq]
  rcases hfuel : q.fuel with _ | f
  · exact miss fun _ h => by cases h
  dsimp only
  split
  · exact miss fun _ h => by cases h
  rcases hx : par.dag.nodes[q.node]? with _ | nd
  · exact miss fun _ h => by cases h
  exact predNodeStep_ok hC (List.mem_of_getElem? hx) (by omega) hq hlen hfrs'

private theorem length_ePredState_le {L W : ℕ} {st : PredState} (hok : PredStateOk L W st) :
    (ePredState st).length ≤ 2 * W + L * (2 * W + 1) + 2 := by
  have hfrs {frs : List PredFrame} (hlen : frs.length ≤ L)
      (h : ∀ fr ∈ frs, (ePredFrame fr).length ≤ W) :
      (encList ePredFrame frs).length ≤ L * (2 * W + 1) :=
    (length_encList_le ePredFrame frs (b := W) h).trans (Nat.mul_le_mul_right _ hlen)
  rcases st with ⟨q, frs⟩ | ⟨res, frs⟩ <;> obtain ⟨h1, h2, h3⟩ := hok <;> have := hfrs h2 h3 <;>
    enc_len [ePredState_apply, ePredState_toSum]

/-! ### Polynomial time at every budget -/

private theorem predRunWith_bound {lp : PredPar AugFamily → PredQuery → PrevResult}
    {lr : PredPar AugFamily → RepQuery → PrevResult} (hp : PredBound lp) (hr : RepBound lr) :
    PredBound (predRunWith lp lr) := by
  refine ⟨?_, predRunWith_hit_lt hp.hit_lt hr.hit_lt⟩
  have hpar := fst ePredPar ePredQuery
  have hq := snd ePredPar ePredQuery
  let W : PredPar AugFamily × PredQuery → ℕ := fun p => (ePredQuery p.2).length
  let C : PredPar AugFamily × PredQuery → ℕ := fun p =>
    12 * (encList eAugNode p.1.dag.nodes).length + 4 * (eDagCache p.1.cache).length + 40
  let T : PredPar AugFamily × PredQuery → ℕ := fun p => 2 * p.2.fuel + 1
  have hiter := (iterateWith_spec
    (step := predMachineStep lp lr) hpar
    (unary_add' (unary_mul' (const 2) (ePredQuery_fuel_polyTime hq)) (const 1))
    (ePredState_desc_polyTime hq (const []))
    ((ePredState_elim_polyTime predDescStep_polyTime (predUnwindStep_polyTime hp hr)).of_enc_eq
      fun ⟨_, st⟩ => congrArg ePredState <| by cases st <;> rfl)
    (fun p s st => PredStateOk s (W p + s * C p) st)
    (fun _ => ⟨by simp [W], by simp, by simp⟩)
    (fun p s st _ hok => by
      rw [Nat.succ_mul, ← Nat.add_assoc]
      cases st
      · exact predDescStep_ok le_rfl hok.1 hok.2.1 hok.2.2
      · exact predUnwindStep_ok hp.hit_lt hr.hit_lt _ (by simp only [C]; omega) hok.1 hok.2.1
          hok.2.2)
    (size := fun p => 2 * (W p + T p * C p) + T p * (2 * (W p + T p * C p) + 1) + 2)
    (by growth_poly [eAugDag_nodes_polyTime (ePredPar_dag_polyTime hpar),
      ePredPar_cache_polyTime hpar, ePredQuery_fuel_polyTime hq])
    (fun p s st hs hok => (length_ePredState_le hok).trans (by gcongr))).1
  have hret : ComputableInPolyTime
      (fun p : (PredPar AugFamily × PredQuery) × PrevResult × List PredFrame =>
        p.2.2.head?.elim p.2.1 fun _ => PrevResult.unknown)
      (encProd (encProd ePredPar ePredQuery) (encProd ePrevResult (encList ePredFrame)))
      ePrevResult :=
    optionElimWithInput (encB := ePredFrame) (by polytime) (by polytime) (const _)
  refine ((ePredState_elim_polyTime (const PrevResult.unknown) hret).comp
    (id'.prod hiter)).of_enc_eq fun p => congrArg ePrevResult ?_
  dsimp only [Function.comp_apply, predRunWith]
  rcases (predMachineStep lp lr p.1)^[2 * p.2.fuel + 1] (.desc p.2 []) with _ | ⟨_, _ | _⟩ <;> rfl

private theorem repRunWith_bound {search : PredPar AugFamily → PredQuery → PrevResult}
    {retry : PredPar AugFamily → RepQuery → PrevResult} (hs : PredBound search)
    (hr : RepBound retry) : RepBound (repRunWith search retry) := by
  refine ⟨?_, repRunWith_hit_lt hs.hit_lt hr.hit_lt⟩
  · have hpar := fst ePredPar eRepQuery
    have h : ComputableInPolyTime (fun p : PredPar AugFamily × RepQuery =>
        let rq := p.2; let q := rq.copy; let n := rq.inputs
        PrevResult.casesOn (motive := fun _ => PrevResult)
          (search p.1 ⟨rq.fuel, rq.node, .shift (q * n) :: rq.steps, rq.target,
            if q = rq.qLo then rq.lo - q * n else 0, min n (rq.hi - q * n), rq.arity⟩)
          (fun j => .hit (q * rq.arity + j))
          (if q ≤ rq.qLo then .miss else retry p.1 { rq with copy := q - 1 }) .unknown)
        (encProd ePredPar eRepQuery) ePrevResult := by
      dsimp only
      refine prevResult_cases_polyTime (hs.comp hpar (ePredQuery_mk_polyTime (by polytime)
        (by polytime) (by polytime) (by polytime) (ite_decide (by polytime) (by polytime) (const 0))
        (by polytime) (by polytime))) (by polytime)
        (ite_decide (by polytime) (const _) (hr.comp hpar (by polytime))) (const _)
    refine h.of_enc_eq fun p => congrArg ePrevResult ?_
    dsimp only [repRunWith]
    cases search p.1 _ <;> rfl

private theorem argPrevPredPair_polyTime_and_lt : ∀ b,
    PredBound (argPrevPredPair b).1 ∧ RepBound (argPrevPredPair b).2
  | 0 => ⟨⟨const PrevResult.unknown, fun _ _ _ h => by cases h⟩,
    ⟨const PrevResult.unknown, fun _ _ _ h => by cases h⟩⟩
  | b + 1 =>
    have ih := argPrevPredPair_polyTime_and_lt b
    have h := predRunWith_bound ih.1 ih.2
    ⟨h, repRunWith_bound h ih.2⟩

/-- For every fixed fallback budget `b`, the search `argPrevPredBounded b` is polynomial-time in a
unary output-descent budget, node fuel, search fuel and node, a binary target, wire interval and
cutoff, and predicate steps under `encList ePredStep`, for every DAG under `eAugDag`, cache under
`eDagCache` and gate table. -/
public theorem argPrevPredBounded_polyTime (b : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps outFuel fuel i : γ → ℕ} {steps : γ → List PredStep} {target lo hi k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hidx : ComputableInPolyTime i encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn (encList ePredStep))
    (htarget : ComputableInPolyTime target encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => argPrevPredBounded b (D x) (K x) (AG x) (outSteps x) (outFuel x) (fuel x) (i x)
        (steps x) (target x) (lo x) (hi x) (k x))
      encIn ePrevResult :=
  (argPrevPredPair_polyTime_and_lt (b + 1)).1.comp (ePredPar_mk_polyTime hD hK hAG hOS hOF)
    (ePredQuery_mk_polyTime hfuel hidx hsteps htarget hlo hhi hk)

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
