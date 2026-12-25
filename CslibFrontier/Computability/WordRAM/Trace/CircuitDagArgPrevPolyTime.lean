/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagArgPrevRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrevIdx
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOutRunPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOutSupportPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPredPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPredRunPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPreRunPolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# One step of the argument-slot machine in polynomial time

`argPrevStep` (in `CircuitDagArgPrevRun`) is one step of the frame-stack machine that finds the
last argument slot before a cutoff of a circuit-DAG node that reads a given wire. This file shows
that the step is polynomial-time on the DAGs `Dag WireExpr SubstExpr AugFamily` of the
register-trace compiler, encoded by `eAugDag`, with the cache `eDagCache` and the input-member
query `AugFamily.inputMembersBounded`.

A call step on a node either returns an answer read off the node or calls a child, pushing at most
one frame. At a composition it lists the outputs of the earlier part that carry the wire with
`outPreimagesBounded`, and when that search reports no list it runs the predicate search
`argPrevPredBounded` at fallback budget `4`. A call step on an interval of a balanced node lists
the outputs of the halves that carry the wire with `balOutPreList`. A return step passes an answer
to the top frame. These searches are polynomial-time by `outPreimagesBounded_polyTime`,
`argPrevPredBounded_polyTime` and `dagBalOutBounded_polyTime`, so each step is a case analysis on
the state, the frame and the node whose branches are polynomial-time. The proofs write each match
of the step as eliminators, as `CircuitDagPreRunPolyTime` does for the output-preimage machine.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eArgPrevCont`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eArgPrevState`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eArgPrevPar`: encodings of the frames, states
  and parameters of the machine. Fuels, node indices, the cap and the step budgets of the searches
  are unary; the remaining budget, the mode, wires, cutoffs, interval bounds, offsets and argument
  counts are binary.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.argPrevStep_polyTime`: one step of the machine
  is polynomial-time.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encodings -/

/-- Encoding of `ArgPrevCont`: fuels and node indices in unary; the mode, wires, cutoffs, offsets,
interval bounds, argument counts and gate counts in binary; lists of members and outputs entry by
entry in binary; and the answer so far by `ePrevResult`. -/
enc_inductive eArgPrevCont : ArgPrevCont where
  | shift : encNat
  | appFallback : encUnary, encUnary, encNat, encNat
  | compList : encUnary, encUnary, encUnary, encNat, encNat, encNat, ePrevResult, (encList encNat)
  | balOpList : encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat, (encList encNat),
      encNat, encNat, encNat, encNat, encUnary, ePrevResult, (encList encNat)
  | balLeftFallback : encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat, (encList encNat)

attribute [nolint defsWithUnderscore] eArgPrevCont_toSum eArgPrevCont_elim

/-- Encoding of `ArgPrevState`: fuels and node indices in unary; the budget, wires, cutoffs and
interval bounds in binary; the members entry by entry in binary; the answer by `ePrevResult`; and
the frames by `eArgPrevCont`. -/
enc_inductive eArgPrevState : ArgPrevState where
  | call : encUnary, encNat, encUnary, encNat, encNat, (encList eArgPrevCont)
  | balCall : encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat, encNat,
      (encList encNat), (encList eArgPrevCont)
  | ret : ePrevResult, encNat, (encList eArgPrevCont)

attribute [nolint defsWithUnderscore] eArgPrevState_toSum eArgPrevState_elim

/-- Encoding of `ArgPrevPar AugFamily`: the DAG by `eAugDag`, the cache by `eDagCache`, the gate
table bit by bit, and the step budgets and the cap in unary. -/
enc_structure eArgPrevPar : ArgPrevPar AugFamily where
  dag : eAugDag,
  cache : eDagCache,
  allGates : (encList encBool),
  outSteps : encUnary,
  cap : encUnary,
  preSteps : encUnary

/-! ### One step -/

section Step

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_lt' binary_le' binary_add' binary_sub' binary_mul' binary_div'
  binary_mod' binary_min' dagCache_size_polyTime dagCache_outputCount_polyTime
  dagCache_arity_polyTime dagBalFuel_polyTime augFamily_memberCode_polyTime
  augFamily_sizeSum_polyTime augFamily_aritySum_polyTime augFamily_inputMembersBounded_polyTime
  augFamily_locateBlock_sizeSum_polyTime prevResult_ofOption_polyTime prevResult_shift_polyTime
  prevResult_max_polyTime argWires_polyTime outPreimagesBounded_polyTime outSupportDesc_polyTime
  preWireCap_polyTime dagBalSize_polyTime dagBalOutputs_polyTime dagBalArity_polyTime
  dagBalOutBounded_polyTime

private theorem resume_polyTime {val : γ → PrevResult} {off rem : γ → ℕ}
    {ks : γ → List ArgPrevCont} {retry : γ → ArgPrevState}
    (hval : ComputableInPolyTime val encIn ePrevResult)
    (hoff : ComputableInPolyTime off encIn encNat) (hrem : ComputableInPolyTime rem encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont))
    (hretry : ComputableInPolyTime retry encIn eArgPrevState) :
    ComputableInPolyTime (fun x => ArgPrevState.resume (val x) (off x) (rem x) (ks x) (retry x))
      encIn eArgPrevState :=
  (prevResult_cases_polyTime (fHit := fun x j => .ret (.hit (off x + j)) (rem x) (ks x))
    (fUnk := fun x => .ret .unknown (rem x) (ks x)) hval (by polytime) hretry
    (by polytime)).of_enc_eq fun x => by cases val x <;> rfl

-- The last argument slot below `k` of a code that reads wire `w`.
private theorem codePrev_polyTime {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    {w k : γ → ℕ} (hcd : ComputableInPolyTime cd encIn encCode)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => listPrevIdx? (argWires (cd x)) (· == w x) (k x))
      encIn (encOption encNat) :=
  computableInPolyTime_listPrevIdx? (argWires_polyTime hcd) (by polytime) hk

private theorem dagPropagatePrev_polyTime {count w k : γ → ℕ}
    (hcount : ComputableInPolyTime count encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => dagPropagatePrev (count x) (w x) (k x))
      encIn (encOption encNat) := by
  unfold dagPropagatePrev
  option_match_to_elim
  polytime

-- The last argument slot below `k` of member `t` of `fam` that reads wire `w`, numbered among the
-- argument slots of the family.
private theorem memberPrev_polyTime {fam : γ → AugFamily} {t w k : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily) (ht : ComputableInPolyTime t encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (listPrevIdx? (argWires (DagCodeFamily.member (fam x) (t x)))
        (· == w x) (min (dagArity (DagCodeFamily.member (fam x) (t x)).1)
          (k x - (fam x).aritySum (t x)))).map ((fam x).aritySum (t x) + ·))
      encIn (encOption encNat) := by
  have hmem : ComputableInPolyTime (fun x => DagCodeFamily.member (fam x) (t x)) encIn encCode :=
    augFamily_memberCode_polyTime hfam ht
  exact optionMapWithInput (codePrev_polyTime hmem hw (binary_min'
    (unary_to_binary.comp (dagArity_unary_polyTime (fst' hmem))) (by polytime))) (by polytime)

-- `argPrevCallStep` with its matches on the node and on the output preimages written as
-- eliminators.
private theorem argPrevCallStep_cases_polyTime {par : γ → ArgPrevPar AugFamily}
    {f r i w k : γ → ℕ} {ks : γ → List ArgPrevCont}
    (hpar : ComputableInPolyTime par encIn eArgPrevPar)
    (hf : ComputableInPolyTime f encIn encUnary) (hr : ComputableInPolyTime r encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x =>
      if k x = 0 then .ret .miss (r x) (ks x)
      else (par x).dag.nodes[i x]?.elim (.ret .miss (r x) (ks x)) fun nd =>
        DagNode.casesOn (motive := fun _ => ArgPrevState) nd
          (fun _ cd => .ret (.ofOption (listPrevIdx? (argWires cd) (· == w x) (k x))) (r x) (ks x))
          (fun _ fam t => .ret (.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t))
            (· == w x) (k x))) (r x) (ks x))
          (fun n d c =>
            let Ac := (par x).cache.arity c
            let sc := (par x).cache.size c
            if n + sc ≤ w x then
              if k x ≤ Ac then .ret .miss (r x) (ks x)
              else .call (f x) (r x) d ((par x).cache.outputCount c + (w x - (n + sc))) (k x - Ac)
                (.shift Ac :: ks x)
            else if k x ≤ Ac then .call (f x) (r x) c (w x) (k x) (ks x)
            else (outPreimagesBounded AugFamily.inputMembersBounded (par x).dag (par x).cache
                (par x).allGates (par x).outSteps (par x).cap (par x).preSteps (f x) c (w x)).elim
              (.ret .unknown (r x) (ks x)) fun os? => os?.elim
                (let sup := (par x).dag.outSupportDesc (par x).cache (f x) c (w x);
                  .resume (argPrevPredBounded 4 (par x).dag (par x).cache (par x).allGates
                    (par x).outSteps (par x).dag.nodes.length (f x) d [.out c none] (w x) sup.1
                    sup.2 (k x - Ac)) Ac (r x) (ks x) (.call (f x) (r x) c (w x) Ac (ks x)))
                fun os => os.head?.elim (.call (f x) (r x) c (w x) Ac (ks x)) fun o0 =>
                  if (o0 :: os.tail).length ≤ (par x).cap ∧ (o0 :: os.tail).all
                      (fun o => decide (o ≤ preWireCap (par x).dag (par x).cache (f x) (w x)))
                  then .call (f x) (r x) d o0 (k x - Ac)
                    (.compList (f x) c d (w x) Ac (k x - Ac) .miss os.tail :: ks x)
                  else .ret .unknown (r x) (ks x))
          (fun n c d =>
            let Ac := (par x).cache.arity c
            let sc := (par x).cache.size c
            if n ≤ w x ∧ w x < n + sc then .call (f x) (r x) c (w x) (min (k x) Ac) (ks x)
            else if n + sc ≤ w x then
              if k x ≤ Ac then .ret .miss (r x) (ks x)
              else .call (f x) (r x) d (w x - sc) (k x - Ac) (.shift Ac :: ks x)
            else if k x ≤ Ac then .call (f x) (r x) c (w x) (k x) (ks x)
            else .call (f x) (r x) d (w x) (k x - Ac) (.appFallback (f x) c (w x) Ac :: ks x))
          (fun n m c =>
            let Ac := (par x).cache.arity c
            let sc := (par x).cache.size c
            if Ac = 0 ∨ m = 0 then .ret .miss (r x) (ks x)
            else if w x < m * n then
              if n = 0 then .ret .miss (r x) (ks x)
              else
                let q := w x / n
                if k x ≤ q * Ac then .ret .miss (r x) (ks x)
                else .call (f x) (r x) c (w x % n) (min Ac (k x - q * Ac)) (.shift (q * Ac) :: ks x)
            else if sc = 0 then .ret .miss (r x) (ks x)
            else
              let q := (w x - m * n) / sc
              if m ≤ q ∨ k x ≤ q * Ac then .ret .miss (r x) (ks x)
              else .call (f x) (r x) c (n + (w x - m * n) % sc) (min Ac (k x - q * Ac))
                (.shift (q * Ac) :: ks x))
          (fun n p a b =>
            let Aa := (par x).cache.arity a
            let sa := (par x).cache.size a
            if w x < n then .call (f x) (r x) a (w x) (min (k x) Aa) (ks x)
            else if w x < n + p then
              if k x ≤ Aa then .ret .miss (r x) (ks x)
              else .call (f x) (r x) b (w x - n) (k x - Aa) (.shift Aa :: ks x)
            else if w x < n + p + sa then .call (f x) (r x) a (w x - p) (min (k x) Aa) (ks x)
            else if k x ≤ Aa then .ret .miss (r x) (ks x)
            else .call (f x) (r x) b (w x - n - sa) (k x - Aa) (.shift Aa :: ks x))
          (fun _ _ _ => .ret .miss (r x) (ks x)) (fun _ _ _ => .ret .miss (r x) (ks x))
          (fun n m fam =>
            if n ≤ w x then
              if w x - n < fam.sizeSum m then
                let t := Algorithms.Lean.locateBlock fam.sizeSum m (w x - n)
                let aOff := fam.aritySum t
                if k x ≤ aOff then .ret .miss (r x) (ks x)
                else
                  let mem := DagCodeFamily.member fam t
                  .ret (.ofOption ((listPrevIdx? (argWires mem) (· == w x - fam.sizeSum t)
                    (min (dagArity mem.1) (k x - aOff))).map (aOff + ·))) (r x) (ks x)
              else .ret .miss (r x) (ks x)
            else .ret (.ofOption ((((fam.inputMembersBounded n m (w x)).filter (· < m)).map
              fun t => if k x ≤ fam.aritySum t then none
              else (listPrevIdx? (argWires (DagCodeFamily.member fam t)) (· == w x)
                (min (dagArity (DagCodeFamily.member fam t).1) (k x - fam.aritySum t))).map
                  (fam.aritySum t + ·)).foldr max none)) (r x) (ks x))
          (fun n _ unit m fam =>
            if m = 0 then .call (f x) (r x) unit (w x) (k x) (ks x)
            else .balCall (i x) (f x) (dagBalFuel m) (r x) 0 m (w x) (k x)
              (if w x < n then (fam.inputMembersBounded n m (w x)).filter (· < m) else []) (ks x))
          fun count => .ret (.ofOption (dagPropagatePrev count (w x) (k x))) (r x) (ks x))
      encIn eArgPrevState := by
  apply ite_decide (by polytime) (by polytime)
  apply optionElimWithInput (by polytime) (by polytime)
  apply augNode_cases_polyTime (snd _ _)
  case hLeaf => exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime
    (codePrev_polyTime (by polytime) (by polytime) (by polytime))) (by polytime) (by polytime)
  case hGen => exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime
    (codePrev_polyTime (by simp only [DagCodeFamily.member]; polytime) (by polytime)
      (by polytime))) (by polytime) (by polytime)
  case hPropagate =>
    refine eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime
      (dagPropagatePrev_polyTime (snd _ _) ?_ ?_)) ?_ ?_ <;> polytime
  case hComp =>
    dsimp only
    refine ite_decide (by polytime) (by polytime) (ite_decide (by polytime) (by polytime) ?_)
    refine optionElimWithInput (by polytime) (by polytime) ?_
    refine optionElimWithInput (by polytime) ?_ ?_
    · refine resume_polyTime (argPrevPredBounded_polyTime 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        ?_ ?_ ?_ ?_ <;> polytime
    refine optionElimWithInput (encB := encNat) (by polytime) (by polytime) ?_
    exact ite_decide (by polytime) (by polytime) (by polytime)
  case hPi =>
    dsimp only
    refine ite_decide (by polytime) (ite_decide (by polytime) (ite_decide (by polytime)
      (by polytime) (eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime
        (memberPrev_polyTime (by polytime) (by polytime) ?_ (by polytime))) (by polytime)
        (by polytime))) (by polytime)) ?_
    · polytime
    · exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime (option_foldr_max
        (mapWithInput (filterWithInput (by polytime) (by polytime)) (ite_decide (by polytime)
          (const none) (memberPrev_polyTime (by polytime) (snd _ _) (by polytime)
            (by polytime)))))) (by polytime) (by polytime)
  case hBalanced =>
    refine ite_decide (by polytime) (by polytime) (eArgPrevState_balCall_polyTime (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (ite_decide (by polytime) ?_ (by polytime)) (by polytime))
    exact filterWithInput (by polytime) (by polytime)
  all_goals polytime

private theorem argPrevCallStep_polyTime {par : γ → ArgPrevPar AugFamily}
    {f r i w k : γ → ℕ} {ks : γ → List ArgPrevCont}
    (hpar : ComputableInPolyTime par encIn eArgPrevPar)
    (hf : ComputableInPolyTime f encIn encUnary) (hr : ComputableInPolyTime r encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x => argPrevCallStep AugFamily.inputMembersBounded (par x) (f x)
      (r x) (i x) (w x) (k x) (ks x)) encIn eArgPrevState := by
  refine (argPrevCallStep_cases_polyTime hpar hf hr hi hw hk hks).of_enc_eq fun x =>
    congrArg eArgPrevState ?_
  unfold argPrevCallStep
  split_ifs
  · rfl
  cases (par x).dag.nodes[i x]? with
  | none => rfl
  | some nd =>
    cases nd
    case comp =>
      dsimp only [Option.elim]
      split_ifs <;> try rfl
      rcases outPreimagesBounded _ _ _ _ _ _ _ _ _ _ with _ | _ | _ | ⟨_, _⟩ <;> rfl
    all_goals rfl

@[local fun_prop]
private theorem balOutPreList_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {outSteps cap f balNode bf lo len target oLen : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (houtSteps : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) (hf : ComputableInPolyTime f encIn encUnary)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary) (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (htarget : ComputableInPolyTime target encIn encNat)
    (hoLen : ComputableInPolyTime oLen encIn encNat) :
    ComputableInPolyTime (fun x => balOutPreList (D x) (K x) (outSteps x) (cap x) (f x)
      (balNode x) (bf x) (lo x) (len x) (target x) (oLen x)) encIn (encList encNat) := by
  unfold balOutPreList
  exact filterWithInput (range_binary.comp (binary_min_unary' hcap hoLen)) (by polytime)

-- `argPrevBalStep` with its matches on the node and on the operator outputs written as
-- eliminators.
private theorem argPrevBalStep_cases_polyTime {par : γ → ArgPrevPar AugFamily}
    {balNode fuel bf r lo len w k : γ → ℕ} {ts : γ → List ℕ} {ks : γ → List ArgPrevCont}
    (hpar : ComputableInPolyTime par encIn eArgPrevPar)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary) (hr : ComputableInPolyTime r encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hlen : ComputableInPolyTime len encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat)
    (hts : ComputableInPolyTime ts encIn (encList encNat))
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x =>
      if k x = 0 then .ret .miss (r x) (ks x)
      else (par x).dag.nodes[balNode x]?.elim (.ret .unknown (r x) (ks x)) fun nd =>
        DagNode.casesOn (motive := fun _ => ArgPrevState) nd
          (fun _ _ => .ret .unknown (r x) (ks x))
          (fun _ _ _ => .ret .unknown (r x) (ks x)) (fun _ _ _ => .ret .unknown (r x) (ks x))
          (fun _ _ _ => .ret .unknown (r x) (ks x)) (fun _ _ _ => .ret .unknown (r x) (ks x))
          (fun _ _ _ _ => .ret .unknown (r x) (ks x)) (fun _ _ _ => .ret .unknown (r x) (ks x))
          (fun _ _ _ => .ret .unknown (r x) (ks x)) (fun _ _ _ => .ret .unknown (r x) (ks x))
          (fun n op _ _ fam =>
            if len x ≤ 1 then .ret (.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam
              (lo x))) (· == w x) (k x))) (r x) (ks x)
            else
              let mid := len x / 2
              let lenR := len x - mid
              let sL := dagBalSize ((par x).cache.size op) fam (lo x) mid
              let sR := dagBalSize ((par x).cache.size op) fam (lo x + mid) lenR
              let oL := dagBalOutputs ((par x).cache.outputCount op) fam (lo x) mid
              let oR := dagBalOutputs ((par x).cache.outputCount op) fam (lo x + mid) lenR
              let aL := dagBalArity ((par x).cache.arity op) fam (lo x) mid
              let aR := dagBalArity ((par x).cache.arity op) fam (lo x + mid) lenR
              let outs (lo' len' target oLen : ℕ) := balOutPreList (par x).dag (par x).cache
                (par x).outSteps (par x).cap (par x).dag.nodes.length (balNode x) (bf x) lo' len'
                target oLen
              let search (mode : ℕ) (os : List ℕ) : ArgPrevState :=
                if k x ≤ aL + aR then
                  .ret .miss (r x) (.balOpList (balNode x) (fuel x) (bf x) (lo x) (len x) (w x)
                    (k x) (ts x) mode aL aR sL op .miss [] :: ks x)
                else os.head?.elim (.ret .miss (r x) (.balOpList (balNode x) (fuel x) (bf x)
                  (lo x) (len x) (w x) (k x) (ts x) mode aL aR sL op .miss [] :: ks x)) fun o0 =>
                    .call (fuel x) (r x) op o0 (k x - (aL + aR)) (.balOpList (balNode x) (fuel x)
                      (bf x) (lo x) (len x) (w x) (k x) (ts x) mode aL aR sL op .miss os.tail ::
                        ks x)
              if n + sL + sR ≤ w x then
                if k x ≤ aL + aR then .ret .miss (r x) (ks x)
                else .call (fuel x) (r x) op (oL + oR + (w x - (n + sL + sR))) (k x - (aL + aR))
                  (.shift (aL + aR) :: ks x)
              else if n + sL ≤ w x then
                if oR ≤ (par x).cap then
                  search 0 ((outs (lo x + mid) lenR (w x - sL) oR).map (oL + ·))
                else .ret .unknown (r x) (ks x)
              else if n ≤ w x then
                if oL ≤ (par x).cap then search 1 (outs (lo x) mid (w x) oL)
                else .ret .unknown (r x) (ks x)
              else if !((ts x).any fun t => decide (lo x ≤ t ∧ t < lo x + len x)) then
                .ret .miss (r x) (ks x)
              else if oL ≤ (par x).cap ∧ oR ≤ (par x).cap then
                search 2
                  (outs (lo x) mid (w x) oL ++ (outs (lo x + mid) lenR (w x) oR).map (oL + ·))
              else .ret .unknown (r x) (ks x))
          fun _ => .ret .unknown (r x) (ks x))
      encIn eArgPrevState := by
  apply ite_decide (by polytime) (by polytime)
  apply optionElimWithInput (by polytime) (by polytime)
  apply augNode_cases_polyTime (snd _ _)
  case hBalanced =>
    dsimp only
    refine ite_decide (by polytime) (eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime
      (codePrev_polyTime (by simp only [DagCodeFamily.member]; polytime) (by polytime)
        (by polytime))) (by polytime) (by polytime))
      (ite_decide (by polytime) (by polytime)
      (ite_decide (by polytime) (ite_decide (binary_le' (by polytime)
        (unary_to_binary.comp (by polytime))) ?_ (by polytime))
      (ite_decide (by polytime) (ite_decide (binary_le' (by polytime)
        (unary_to_binary.comp (by polytime))) ?_ (by polytime))
      (ite_decide (by polytime) (by polytime) (ite_decide (decide_and
        (binary_le' (by polytime) (unary_to_binary.comp (by polytime)))
        (binary_le' (by polytime) (unary_to_binary.comp (by polytime)))) ?_ (by polytime))))))
    all_goals refine ite_decide (by polytime) ?_ (optionElimWithInput
      ((head? encNat (encL := encList encNat)).comp ?_) ?_ ?_)
    all_goals try first
      | refine eArgPrevState_ret_polyTime (const _) ?_ (cons' (eArgPrevCont_balOpList_polyTime
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_)
      | refine eArgPrevState_call_polyTime ?_ ?_ ?_ ?_ ?_ (cons' (eArgPrevCont_balOpList_polyTime
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_)
    all_goals polytime
  all_goals polytime

private theorem argPrevBalStep_polyTime {par : γ → ArgPrevPar AugFamily}
    {balNode fuel bf r lo len w k : γ → ℕ} {ts : γ → List ℕ} {ks : γ → List ArgPrevCont}
    (hpar : ComputableInPolyTime par encIn eArgPrevPar)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary) (hr : ComputableInPolyTime r encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hlen : ComputableInPolyTime len encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat)
    (hts : ComputableInPolyTime ts encIn (encList encNat))
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x => argPrevBalStep (par x) (balNode x) (fuel x) (bf x) (r x)
      (lo x) (len x) (w x) (k x) (ts x) (ks x)) encIn eArgPrevState := by
  refine (argPrevBalStep_cases_polyTime hpar hbal hfuel hbf hr hlo hlen hw hk hts
    hks).of_enc_eq fun x => congrArg eArgPrevState ?_
  unfold argPrevBalStep
  by_cases hk0 : k x = 0
  · simp only [hk0, ↓reduceIte]
  simp only [hk0, ↓reduceIte]
  cases (par x).dag.nodes[balNode x]? with
  | none => rfl
  | some nd =>
    cases nd
    case balanced =>
      dsimp only [Option.elim]
      split_ifs <;> try rfl
      all_goals
        split <;> rename_i h <;> simp only [h, List.head?_nil, List.head?_cons, List.tail_cons]
    all_goals rfl

/-- Case analysis on a computed frame is polynomial-time when each branch is. -/
private theorem argPrevCont_cases_polyTime {β : Type} {encB : β ↪ List Bool}
    {k : γ → ArgPrevCont} {fShift : γ → ℕ → β} {fApp : γ → ℕ → ℕ → ℕ → ℕ → β}
    {fComp : γ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult → List ℕ → β}
    {fBal : γ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult →
      List ℕ → β}
    {fLeft : γ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → β}
    (hk : ComputableInPolyTime k encIn eArgPrevCont)
    (hShift : ComputableInPolyTime (fun p : γ × ℕ => fShift p.1 p.2) (encProd encIn encNat)
      encB)
    (hApp : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      fApp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encNat encNat)))) encB)
    (hComp : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × PrevResult × List ℕ =>
      fComp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat
        (encProd encNat (encProd encNat (encProd ePrevResult (encList encNat))))))))) encB)
    (hBal : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ ×
        ℕ × ℕ × PrevResult × List ℕ =>
      fBal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat (encProd (encList encNat)
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encUnary
        (encProd ePrevResult (encList encNat)))))))))))))))) encB)
    (hLeft : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ =>
      fLeft p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat (encList encNat))))))))) encB) :
    ComputableInPolyTime (fun x => ArgPrevCont.casesOn (k x) (fShift x) (fApp x) (fComp x)
      (fBal x) (fLeft x)) encIn encB :=
  ((eArgPrevCont_elim_polyTime hShift hApp hComp hBal hLeft).comp (id'.prod hk)).of_enc_eq
    fun x => by
      dsimp only [Function.comp_apply]
      cases k x <;> simp [eArgPrevCont_elim, eArgPrevCont_toSum]

-- `argPrevRetStep` with its matches on the frame and on the remaining outputs written as
-- eliminators.
private theorem argPrevRetStep_cases_polyTime {val : γ → PrevResult} {rem : γ → ℕ}
    {k0 : γ → ArgPrevCont} {ks : γ → List ArgPrevCont}
    (hval : ComputableInPolyTime val encIn ePrevResult)
    (hrem : ComputableInPolyTime rem encIn encNat)
    (hk0 : ComputableInPolyTime k0 encIn eArgPrevCont)
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x => ArgPrevCont.casesOn (motive := fun _ => ArgPrevState)
      (k0 x) (fun off => .ret ((val x).shift off) (rem x) (ks x))
      (fun fuel c w Ac => .resume (val x) Ac (rem x) (ks x) (.call fuel (rem x) c w Ac (ks x)))
      (fun fuel c d w Ac lim acc os => os.head?.elim
        (.resume (acc.max (val x)) Ac (rem x) (ks x) (.call fuel (rem x) c w Ac (ks x))) fun o' =>
          .call fuel (rem x) d o' lim
            (.compList fuel c d w Ac lim (acc.max (val x)) os.tail :: ks x))
      (fun balNode fuel balFuel lo len w k ts mode aL aR sL op acc os => os.head?.elim
        (.resume (acc.max (val x)) (aL + aR) (rem x) (ks x)
          (if mode = 0 then
            if k ≤ aL then .ret .miss (rem x) (ks x)
            else .balCall balNode fuel balFuel (rem x) (lo + len / 2) (len - len / 2) (w - sL)
              (min aR (k - aL)) ts (.shift aL :: ks x)
          else if mode = 1 then
            .balCall balNode fuel balFuel (rem x) lo (len / 2) w (min k aL) ts (ks x)
          else if k ≤ aL then .balCall balNode fuel balFuel (rem x) lo (len / 2) w k ts (ks x)
          else .balCall balNode fuel balFuel (rem x) (lo + len / 2) (len - len / 2) w
            (min aR (k - aL)) ts
            (.balLeftFallback balNode fuel balFuel lo (len / 2) w aL ts :: ks x)))
          fun o' => .call fuel (rem x) op o' (k - (aL + aR)) (.balOpList balNode fuel balFuel lo len
            w k ts mode aL aR sL op (acc.max (val x)) os.tail :: ks x))
      fun balNode fuel balFuel lo mid w aL ts => .resume (val x) aL (rem x) (ks x)
        (.balCall balNode fuel balFuel (rem x) lo mid w aL ts (ks x))) encIn eArgPrevState := by
  apply argPrevCont_cases_polyTime hk0
  · polytime
  · exact resume_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  · exact optionElimWithInput ((head? encNat (encL := encList encNat)).comp (by polytime))
      (resume_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
      (by polytime)
  · refine optionElimWithInput ((head? encNat (encL := encList encNat)).comp (by polytime))
      (resume_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
      (eArgPrevState_call_polyTime ?_ ?_ ?_ ?_ ?_ (cons' (eArgPrevCont_balOpList_polyTime
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_)) <;> polytime
  · exact resume_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

private theorem argPrevRetStep_polyTime {val : γ → PrevResult} {rem : γ → ℕ}
    {k0 : γ → ArgPrevCont} {ks : γ → List ArgPrevCont}
    (hval : ComputableInPolyTime val encIn ePrevResult)
    (hrem : ComputableInPolyTime rem encIn encNat)
    (hk0 : ComputableInPolyTime k0 encIn eArgPrevCont)
    (hks : ComputableInPolyTime ks encIn (encList eArgPrevCont)) :
    ComputableInPolyTime (fun x => argPrevRetStep (val x) (rem x) (k0 x) (ks x)) encIn
      eArgPrevState := by
  refine (argPrevRetStep_cases_polyTime hval hrem hk0 hks).of_enc_eq fun x =>
    congrArg eArgPrevState ?_
  unfold argPrevRetStep
  rcases k0 x with _ | _ | ⟨_, _, _, _, _, _, _, _ | _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _ | _⟩ | _ <;> rfl

/-- One step `argPrevStep` of the argument-slot machine, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in its parameters under `eArgPrevPar` and its
state under `eArgPrevState`. -/
theorem argPrevStep_polyTime :
    ComputableInPolyTime (fun p : ArgPrevPar AugFamily × ArgPrevState =>
        argPrevStep AugFamily.inputMembersBounded p.1 p.2)
      (encProd eArgPrevPar eArgPrevState) eArgPrevState := by
  refine (eArgPrevState_elim_polyTime
    (g0 := fun p => Nat.casesOn (motive := fun _ => ArgPrevState) p.2.1
      (.ret .unknown p.2.2.1 p.2.2.2.2.2.2) fun f =>
        if p.2.2.1 = 0 then .ret .unknown 0 p.2.2.2.2.2.2
        else argPrevCallStep AugFamily.inputMembersBounded p.1 f (p.2.2.1 - 1) p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (g1 := fun p => Nat.casesOn (motive := fun _ => ArgPrevState) p.2.2.2.1
      (.ret .unknown p.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2) fun bf =>
        if p.2.2.2.2.1 = 0 then .ret .unknown 0 p.2.2.2.2.2.2.2.2.2.2
        else argPrevBalStep p.1 p.2.1 p.2.2.1 bf (p.2.2.2.2.1 - 1) p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2)
    (g2 := fun p => p.2.2.2.head?.elim (.ret p.2.1 p.2.2.1 []) fun k0 =>
      argPrevRetStep p.2.1 p.2.2.1 k0 p.2.2.2.tail) ?_ ?_ ?_).of_enc_eq
    fun ⟨_, st⟩ => congrArg eArgPrevState ?_
  · refine unary_casesOn (by polytime) (by polytime) (ite_decide (by polytime) (by polytime) ?_)
    exact argPrevCallStep_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime)
  · refine unary_casesOn (by polytime) (by polytime) (ite_decide (by polytime) (by polytime) ?_)
    exact argPrevBalStep_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime)
  · exact optionElimWithInput ((head? eArgPrevCont (encL := encList eArgPrevCont)).comp
      (by polytime)) (by polytime) (argPrevRetStep_polyTime (by polytime) (by polytime)
        (by polytime) (by polytime))
  rcases st with ⟨_ | _, _ | _, _, _, _, _⟩ | ⟨_, _, _ | _, _ | _, _, _, _, _, _, _⟩ |
    ⟨_, _, _ | _⟩ <;> rfl

end Step

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
