/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCachePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinarySearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# The output-descent machine of a circuit DAG in polynomial time

`outRun` (in `CircuitDagOutRun`) finds the wire of an output of a circuit-DAG node one step at a
time, keeping the renamings still to be applied on a stack of `OutCont` frames. This file shows
that the machine runs in polynomial time on the DAGs `Dag WireExpr SubstExpr AugFamily` of the
register-trace compiler, encoded by `eAugDag`, with the size cache `eDagCache`.

A step adds at most one frame to the stack (a return into a balanced frame pops it and pushes
two). Every wire that enters a state is checked against the cap, and every node index and fuel is
copied from the state or read from a node of the DAG. So every frame has fields bounded by the
encodings of the DAG, the cache, the cap and the initial state, and the state after `s` steps has
encoding length linear in `s`. `iterateWith_spec` then gives a
polynomial-time run for a unary step budget. With the cap `dagWireCap`, which is polynomial-time
too, this gives the bounded output descent `outDescBounded`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eOutCont`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eOutState`: encodings of the frames and
  states, with node indices and fuels in unary and wires and counts in binary.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.outContOk`: the size bound on a frame that
  the run preserves.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.outRun_polyTime`: a run from a
  polynomial-time state, for a unary step budget and a binary cap, is polynomial-time.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.outDescBounded_polyTime`: the bounded output
  descent is polynomial-time in a unary step budget, fuel and node and a binary output index.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augFamily_locateBlock_sizeSum_polyTime`:
  locating the member of a family that holds a gate is polynomial-time.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Circuit (shiftCodeWire)

/-! ### Encodings of frames and states -/

/-- Encoding of `OutCont`: fuels and node indices in unary, wires and counts in binary. -/
enc_inductive eOutCont : OutCont where
  | shift : encNat, encNat
  | rep : encNat, encNat, encNat, encNat
  | parL : encNat, encNat
  | parR : encNat, encNat, encNat
  | compC : encUnary, encUnary, encNat, encNat, encNat
  | bal : encUnary, encUnary, encUnary, encNat, encNat

attribute [nolint defsWithUnderscore] eOutCont_toSum eOutCont_elim

/-- Encoding of `OutState`: the fuel and node of a call in unary, wires in binary. -/
enc_inductive eOutState : OutState where
  | call : encUnary, encUnary, encNat, (encList eOutCont)
  | ret : (encOption encNat), (encList eOutCont)
  | fail

attribute [nolint defsWithUnderscore] eOutState_toSum eOutState_elim

/-! ### One step -/

section Step

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop]
  binary_lt' binary_mul' binary_mod' listGetElem?_binary_with wireExpr_eval_polyTime
  substExpr_eval_polyTime augFamily_memberCode_polyTime augFamily_sizeSum_polyTime
  augFamily_outputSum_polyTime dagCache_size_polyTime dagCache_outputCount_polyTime
  dagBalFuel_polyTime dagBalSize_polyTime dagBalOutputs_polyTime

@[local fun_prop]
private theorem outRetWire_polyTime {wireCap w : γ → ℕ} {ks : γ → List OutCont}
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime (fun z => outRetWire (wireCap z) (w z) (ks z)) encIn eOutState :=
  ite_decide (binary_le' hw hcap) (eOutState_ret_polyTime ((optionSome encNat).comp hw) hks)
    (const (encOut := eOutState) .fail)

@[local fun_prop]
private theorem outRetOpt_polyTime {wireCap : γ → ℕ} {val : γ → Option ℕ}
    {ks : γ → List OutCont}
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hval : ComputableInPolyTime val encIn (encOption encNat))
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime (fun z => outRetOpt (wireCap z) (val z) (ks z)) encIn eOutState := by
  unfold outRetOpt
  option_match_to_elim
  polytime

/-- Locating the member of a family that holds an output is polynomial-time. -/
@[local fun_prop]
private theorem locateBlock_outputSum_polyTime {fam : γ → AugFamily} {k o : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hk : ComputableInPolyTime k encIn encNat) (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime (fun x => Algorithms.Lean.locateBlock (fam x).outputSum (k x) (o x))
      encIn encNat :=
  Algorithms.Lean.computableInPolyTime_locateBlock hfam hk ho
    (augFamily_outputSum_polyTime (snd _ _))

/-- Locating the member of a family that holds a gate is polynomial-time. -/
theorem augFamily_locateBlock_sizeSum_polyTime {fam : γ → AugFamily} {k g : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hk : ComputableInPolyTime k encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => Algorithms.Lean.locateBlock (fam x).sizeSum (k x) (g x))
      encIn encNat :=
  Algorithms.Lean.computableInPolyTime_locateBlock hfam hk hg
    (augFamily_sizeSum_polyTime (fst _ _) (snd _ _))

/-- The wire of an input or a constant of a substitution is polynomial-time. -/
@[local fun_prop]
private theorem dagSubstWire_polyTime {n : γ → ℕ} {x : γ → ℕ ⊕ Bool}
    (hn : ComputableInPolyTime n encIn encNat)
    (hx : ComputableInPolyTime x encIn (encSum encNat encBool)) :
    ComputableInPolyTime (fun z => dagSubstWire (n z) (x z)) encIn encNat := by
  unfold dagSubstWire
  polytime

private abbrev encRun : (Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ ↪ List Bool :=
  encProd (encProd eAugDag eDagCache) encNat

private theorem outRunStep_call_polyTime :
    ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × (ℕ × ℕ × ℕ × List OutCont) =>
        outRunStep q.1.1.1 q.1.1.2 q.1.2 (.call q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
      (encProd encRun (encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont)))))
      eOutState := by
  have h : ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × (ℕ × ℕ × ℕ × List OutCont) =>
        if q.2.2.2.1 ≤ q.1.2 then
          Nat.casesOn (motive := fun _ => OutState) q.2.1 (.ret none []) fun f =>
            q.1.1.1.nodes[q.2.2.1]?.elim (.ret none []) fun nd =>
              DagNode.casesOn (motive := fun _ => OutState) nd
                (fun _ cd => outRetOpt q.1.2 cd.2[q.2.2.2.1]? q.2.2.2.2)
                (fun _ fam t =>
                  outRetOpt q.1.2 (DagCodeFamily.member fam t).2[q.2.2.2.1]? q.2.2.2.2)
                (fun n d c => .call f d q.2.2.2.1
                  (.compC f c n (q.1.1.2.size c) (q.1.1.2.outputCount c) :: q.2.2.2.2))
                (fun n c d =>
                  if q.2.2.2.1 < q.1.1.2.outputCount c then .call f c q.2.2.2.1 q.2.2.2.2
                  else .call f d (q.2.2.2.1 - q.1.1.2.outputCount c)
                    (.shift n (q.1.1.2.size c) :: q.2.2.2.2))
                (fun n k c =>
                  if 0 < q.1.1.2.outputCount c ∧ q.2.2.2.1 / q.1.1.2.outputCount c < k then
                    .call f c (q.2.2.2.1 % q.1.1.2.outputCount c)
                      (.rep n (q.1.1.2.size c) k (q.2.2.2.1 / q.1.1.2.outputCount c) :: q.2.2.2.2)
                  else .ret none [])
                (fun n p a b => if q.2.2.2.1 < q.1.1.2.outputCount a then
                    .call f a q.2.2.2.1 (.parL n p :: q.2.2.2.2)
                  else .call f b (q.2.2.2.1 - q.1.1.2.outputCount a)
                    (.parR n p (q.1.1.2.size a) :: q.2.2.2.2))
                (fun _ m e => outRetOpt q.1.2
                  (if q.2.2.2.1 < m then some (DagWireMap.wire e q.2.2.2.1) else none) q.2.2.2.2)
                (fun n m ρ => outRetOpt q.1.2
                  (if q.2.2.2.1 < m then some (dagSubstWire n (DagSubstMap.subst ρ q.2.2.2.1))
                    else none) q.2.2.2.2)
                (fun n k fam => outRetOpt q.1.2 (DagCodeFamily.outAt fam n k q.2.2.2.1) q.2.2.2.2)
                (fun _ op unit k fam => if k = 0 then .call f unit q.2.2.2.1 q.2.2.2.2
                  else if k ≤ 1 then
                    outRetOpt q.1.2 (DagCodeFamily.member fam 0).2[q.2.2.2.1]? q.2.2.2.2
                  else .call f op q.2.2.2.1 (.bal f q.2.2.1 (dagBalFuel k - 1) 0 k :: q.2.2.2.2))
                (fun count => outRetOpt q.1.2
                  (if q.2.2.2.1 < count then some (2 * count + 2 * (q.2.2.2.1 + 1)) else none)
                  q.2.2.2.2)
        else .fail)
      (encProd encRun (encProd encUnary (encProd encUnary (encProd encNat (encList eOutCont)))))
      eOutState := by
    apply ite_decide (by polytime) _ (by polytime)
    apply unary_casesOn (by polytime) (by polytime)
    apply optionElimWithInput (by polytime) (by polytime)
    apply augNode_cases_polyTime (snd _ _)
    all_goals
      try simp only [WireExpr.wire_eq_eval, SubstExpr.subst_eq_eval, DagCodeFamily.outAt,
        DagCodeFamily.lookup, DagCodeFamily.member, DagCodeFamilySums.memberSizeSum,
        DagCodeFamilySums.memberOutputSum]
      polytime
  refine h.of_enc_eq fun ⟨⟨⟨D, K⟩, cap⟩, fuel, i, o, ks⟩ => ?_
  dsimp only [outRunStep]
  rcases fuel with _ | f
  · rfl
  · cases D.nodes[i]? with
    | none => rfl
    | some nd => cases nd <;> rfl

/-- Case analysis on a computed frame is polynomial-time when each branch is. -/
private theorem outCont_cases_polyTime {β : Type} {encB : β ↪ List Bool} {k : γ → OutCont}
    {fShift fParL : γ → ℕ → ℕ → β} {fRep : γ → ℕ → ℕ → ℕ → ℕ → β} {fParR : γ → ℕ → ℕ → ℕ → β}
    {fCompC fBal : γ → ℕ → ℕ → ℕ → ℕ → ℕ → β}
    (hk : ComputableInPolyTime k encIn eOutCont)
    (hShift : ComputableInPolyTime (fun p : γ × ℕ × ℕ => fShift p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encNat)) encB)
    (hRep : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      fRep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat (encProd encNat encNat)))) encB)
    (hParL : ComputableInPolyTime (fun p : γ × ℕ × ℕ => fParL p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encNat)) encB)
    (hParR : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fParR p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat encNat))) encB)
    (hCompC : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      fCompC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encNat
        (encProd encNat encNat))))) encB)
    (hBal : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      fBal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encNat encNat))))) encB) :
    ComputableInPolyTime (fun x => OutCont.casesOn (k x) (fShift x) (fRep x) (fParL x) (fParR x)
      (fCompC x) (fBal x)) encIn encB :=
  ((eOutCont_elim_polyTime hShift hRep hParL hParR hCompC hBal).comp (id'.prod hk)).of_enc_eq
    fun x => by
      dsimp only [Function.comp_apply]
      cases k x <;> simp [eOutCont_elim, eOutCont_toSum]

-- A return into a `bal` frame reads the balanced node again. A wire that is an output of one half
-- of the interval descends into that half, and any other wire is renamed past the interval.
@[local fun_prop]
private theorem outRunStep_bal_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {cap w f bn bf lo len : γ → ℕ} {ks : γ → List OutCont}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hcap : ComputableInPolyTime cap encIn encNat) (hw : ComputableInPolyTime w encIn encNat)
    (hf : ComputableInPolyTime f encIn encUnary) (hbn : ComputableInPolyTime bn encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary) (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList eOutCont)) :
    ComputableInPolyTime (fun x => outRunStep (D x) (K x) (cap x)
      (.ret (some (w x)) (.bal (f x) (bn x) (bf x) (lo x) (len x) :: ks x))) encIn eOutState := by
  have h : ComputableInPolyTime (fun x => (D x).nodes[bn x]?.elim .fail fun nd =>
      DagNode.casesOn (motive := fun _ => OutState) nd (fun _ _ => .fail)
        (fun _ _ _ => .fail) (fun _ _ _ => .fail) (fun _ _ _ => .fail) (fun _ _ _ => .fail)
        (fun _ _ _ _ => .fail) (fun _ _ _ => .fail) (fun _ _ _ => .fail) (fun _ _ _ => .fail)
        (fun n op _ _ fam =>
          let h := len x / 2
          let sL := dagBalSize ((K x).size op) fam (lo x) h
          let sR := dagBalSize ((K x).size op) fam (lo x + h) (len x - h)
          let oL := dagBalOutputs ((K x).outputCount op) fam (lo x) h
          let oR := dagBalOutputs ((K x).outputCount op) fam (lo x + h) (len x - h)
          if w x < oL + oR then
            if w x < oL then
              Nat.casesOn (motive := fun _ => OutState) (bf x) (.ret (some 0) (ks x))
                fun bf' => if h ≤ 1 then
                    outRetWire (cap x) ((DagCodeFamily.member fam (lo x)).2[w x]?.getD 0) (ks x)
                  else if w x ≤ cap x then
                    .call (f x) op (w x) (.bal (f x) (bn x) bf' (lo x) h :: ks x)
                  else .fail
            else
              Nat.casesOn (motive := fun _ => OutState) (bf x) (.ret (some 0) (ks x))
                fun bf' => if len x - h ≤ 1 then
                    outRetWire (cap x) (((DagCodeFamily.member fam (lo x + h)).2[w x - oL]?.map
                      (shiftCodeWire n sL)).getD 0) (ks x)
                  else if sL ≤ cap x ∧ w x - oL ≤ cap x then
                    .call (f x) op (w x - oL)
                      (.bal (f x) (bn x) bf' (lo x + h) (len x - h) :: .shift n sL :: ks x)
                  else .fail
          else outRetWire (cap x) (n + (sL + sR) + (w x - (oL + oR))) (ks x))
        (fun _ => .fail)) encIn eOutState := by
    apply optionElimWithInput (by polytime) (by polytime)
    apply augNode_cases_polyTime (snd _ _)
    rotate_left 9
    · refine ite_decide ?_ (ite_decide ?_
        (unary_casesOn ?_ ?_ (ite_decide ?_ ?_ (ite_decide ?_ ?_ ?_)))
        (unary_casesOn ?_ ?_ (ite_decide ?_ ?_ (ite_decide ?_ ?_ ?_)))) ?_
      all_goals (try simp only [DagCodeFamily.member])
      all_goals repeat' (first
        | apply dagBalSize_polyTime | apply dagBalOutputs_polyTime
        | apply decide_and | apply binary_le' | apply binary_add' | apply binary_sub'
        | apply binary_div' | apply outRetWire_polyTime | polytime)
    all_goals polytime
  refine h.of_enc_eq fun x => congrArg eOutState ?_
  dsimp only [outRunStep]
  cases (D x).nodes[bn x]? with
  | none => rfl
  | some nd => cases nd <;> cases bf x <;> rfl

/-- A return step of the output-descent machine, from a DAG, its cache, a cap, an optional wire
and a frame stack, is polynomial-time. -/
private theorem outRunStep_ret_polyTime :
    ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × (Option ℕ × List OutCont) =>
        outRunStep q.1.1.1 q.1.1.2 q.1.2 (.ret q.2.1 q.2.2))
      (encProd encRun (encProd (encOption encNat) (encList eOutCont))) eOutState := by
  have h : ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × (Option ℕ × List OutCont) =>
        q.2.1.elim (.ret none []) fun w => q.2.2.head?.elim (.ret (some w) []) fun k =>
          OutCont.casesOn (motive := fun _ => OutState) k
            (fun n off => outRetWire q.1.2 (shiftCodeWire n off w) q.2.2.tail)
            (fun n sc k' r => outRetWire q.1.2 (Circuit.replicateWire n sc k' r w) q.2.2.tail)
            (fun n p => outRetWire q.1.2 (shiftCodeWire n p w) q.2.2.tail)
            (fun n p sa => outRetWire q.1.2 (shiftCodeWire (n + p) sa (shiftCodeWire 0 n w))
              q.2.2.tail)
            (fun f c n sc mc => if w < mc then (if w ≤ q.1.2 then .call f c w q.2.2.tail else .fail)
              else outRetWire q.1.2 (n + sc + (w - mc)) q.2.2.tail)
            (fun f bn bf lo len => outRunStep q.1.1.1 q.1.1.2 q.1.2
              (.ret (some w) (.bal f bn bf lo len :: q.2.2.tail))))
      (encProd encRun (encProd (encOption encNat) (encList eOutCont))) eOutState := by
    apply optionElimWithInput (encB := encNat) (by polytime) (by polytime)
    apply optionElimWithInput (encB := eOutCont) (by polytime) (by polytime)
    apply outCont_cases_polyTime (snd _ _) <;> polytime
  refine h.of_enc_eq fun ⟨⟨⟨D, K⟩, cap⟩, val, ks⟩ => congrArg eOutState ?_
  rcases val with _ | w
  · rfl
  rcases ks with _ | ⟨k, ks⟩
  · rfl
  cases k <;> rfl

/-- One step of the output-descent machine, from a DAG, its cache, a cap and a state, is
polynomial-time. -/
private theorem outRunStep_polyTime :
    ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × OutState =>
        outRunStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd encRun eOutState) eOutState :=
  (eOutState_elim_polyTime outRunStep_call_polyTime outRunStep_ret_polyTime
    (const (encOut := eOutState) .fail)).of_enc_eq fun ⟨_, st⟩ => congrArg eOutState <| by
      cases st <;> rfl

end Step

/-! ### Size bounds along a run -/

section Bounds

/-- Size bounds on an output frame: its node indices and fuels are at most `U`, and its wires and
counts have binary width at most `B`; for a balanced frame, the end `lo + len` of its member
interval has binary width at most `B`. -/
@[expose] def outContOk (U B : ℕ) : OutCont → Prop
  | .shift n off => n.size ≤ B ∧ off.size ≤ B
  | .rep n sc k q => n.size ≤ B ∧ sc.size ≤ B ∧ k.size ≤ B ∧ q.size ≤ B
  | .parL n p => n.size ≤ B ∧ p.size ≤ B
  | .parR n p sa => n.size ≤ B ∧ p.size ≤ B ∧ sa.size ≤ B
  | .compC f c n sc mc => f ≤ U ∧ c ≤ U ∧ n.size ≤ B ∧ sc.size ≤ B ∧ mc.size ≤ B
  | .bal f bn bf lo len => f ≤ U ∧ bn ≤ U ∧ bf ≤ U ∧ (lo + len).size ≤ B

private theorem length_eOutCont_le {U B : ℕ} {k : OutCont} (hk : outContOk U B k) :
    (eOutCont k).length ≤ 10 * U + 20 * B + 20 := by
  cases k <;> dsimp only [outContOk] at hk
  case' bal _ _ _ lo len =>
    have : lo.size ≤ B := (Nat.size_le_size (Nat.le_add_right lo len)).trans hk.2.2.2
    have : len.size ≤ B := (Nat.size_le_size (Nat.le_add_left len lo)).trans hk.2.2.2
  all_goals enc_len [eOutCont_apply, eOutCont_toSum, length_encNat_eq_size]

/-- Size invariant for an `OutState`: at most `L` frames, each satisfying `outContOk U B`. -/
private def outStateOk (L U B : ℕ) : OutState → Prop
  | .fail => True
  | .call f i o ks => f ≤ U ∧ i ≤ U ∧ o.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .ret none ks => ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k
  | .ret (some w) ks => w.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k

/-- Pushing a bounded frame on a stack of fewer than `L` bounded frames gives a stack of at most
`L` bounded frames. -/
theorem outContOk.cons {ks : List OutCont} {k : OutCont} {L U B : ℕ}
    (hlen : ks.length < L) (hks : ∀ c ∈ ks, outContOk U B c) (hk : outContOk U B k) :
    (k :: ks).length ≤ L ∧ ∀ c ∈ k :: ks, outContOk U B c :=
  ⟨hlen, List.forall_mem_cons.mpr ⟨hk, hks⟩⟩

private theorem outRetWire_ok {L U B wireCap : ℕ} (hcap : wireCap.size ≤ B) (w : ℕ)
    {ks : List OutCont} (hl : ks.length ≤ L) (hks : ∀ k ∈ ks, outContOk U B k) :
    outStateOk L U B (outRetWire wireCap w ks) := by
  unfold outRetWire
  split_ifs with hle
  · exact ⟨(Nat.size_le_size hle).trans hcap, hl, hks⟩
  · trivial

private theorem outRetOpt_ok {L U B wireCap : ℕ} (hcap : wireCap.size ≤ B) (val : Option ℕ)
    {ks : List OutCont} (hl : ks.length ≤ L) (hks : ∀ k ∈ ks, outContOk U B k) :
    outStateOk L U B (outRetOpt wireCap val ks) := by
  cases val with
  | none => exact ⟨by simp, by simp⟩
  | some w => exact outRetWire_ok hcap w hl hks

-- A return into a `bal` frame either finishes at a leaf member, calls the operator node on one
-- half of the range with the frame for that half pushed, or returns past the balanced block.
private theorem outRunStep_bal_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    {wireCap L U B : ℕ}
    (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode D.nodes).length + (eDagCache K).length + wireCap.size + 4 ≤ B)
    {w f bn bf lo len : ℕ} {ks : List OutCont}
    (hk : outContOk U B (.bal f bn bf lo len)) (hl : ks.length < L)
    (hks : ∀ k ∈ ks, outContOk U B k) :
    outStateOk (L + 1) U B
      (outRunStep D K wireCap (.ret (some w) (.bal f bn bf lo len :: ks))) := by
  have hl' : ks.length ≤ L + 1 := by omega
  have hcap : wireCap.size ≤ B := by omega
  dsimp only [outRunStep]
  cases hnd : D.nodes[bn]? with
  | none => trivial
  | some nd =>
    have hfields := (payload_le_length_eAugNode _).trans
      (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
    cases nd with
    | balanced n op unit k' fam =>
      dsimp only at hfields ⊢
      obtain ⟨hf', hbn', hbf', hll'⟩ := hk
      split
      · cases bf with
        | zero => split <;> exact ⟨by simp, hl', hks⟩
        | succ bf' =>
          split <;> dsimp only <;> split_ifs with h3 h4
          · exact outRetWire_ok hcap _ hl' hks
          · exact ⟨hf', by omega, (Nat.size_le_size h4).trans (by omega),
              outContOk.cons (by omega) hks ⟨hf', hbn', by omega,
                (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self len 2) lo)).trans hll'⟩⟩
          · trivial
          · exact outRetWire_ok hcap _ hl' hks
          · exact ⟨hf', by omega, (Nat.size_le_size h4.2).trans (by omega),
              outContOk.cons (Nat.succ_lt_succ hl)
                (List.forall_mem_cons.mpr ⟨⟨by omega,
                  (Nat.size_le_size h4.1).trans (by omega)⟩, hks⟩)
                ⟨hf', hbn', by omega, by
                  rwa [show lo + len / 2 + (len - len / 2) = lo + len by omega]⟩⟩
          · trivial
      · exact outRetWire_ok hcap _ hl' hks
    | _ => trivial

-- A call either answers at the node, fails, or calls a child with at most one frame pushed.
private theorem outRunStep_call_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    {wireCap L U B : ℕ}
    (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode D.nodes).length + (eDagCache K).length + wireCap.size + 4 ≤ B)
    {fuel i o : ℕ} {ks : List OutCont} (hok : outStateOk L U B (.call fuel i o ks)) :
    outStateOk (L + 1) U B (outRunStep D K wireCap (.call fuel i o ks)) := by
  obtain ⟨hf, hi, ho, hlen, hks⟩ := hok
  have hkl : ks.length ≤ L + 1 := by omega
  have hcap : wireCap.size ≤ B := by omega
  dsimp only [outRunStep]
  split_ifs with hoCap
  · cases fuel with
    | zero => exact ⟨by simp, by simp⟩
    | succ f =>
      cases hnd : D.nodes[i]? with
      | none => exact ⟨by simp, by simp⟩
      | some nd =>
        have hfields := (payload_le_length_eAugNode _).trans
          (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
        cases nd with dsimp only at hfields ⊢
        | leaf | gen | pi => exact outRetOpt_ok hcap _ hkl hks
        | wire | subst | propagate => split_ifs <;> exact outRetOpt_ok hcap _ hkl hks
        | comp n d c =>
          have := size_dagCache_size_le K c
          have := size_dagCache_outputCount_le K c
          exact ⟨by omega, by omega, ho,
            outContOk.cons (by omega) hks ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
        | append _ c _ | parallel _ _ c _ =>
          have := size_dagCache_size_le K c
          split_ifs <;>
            first | exact ⟨by omega, by omega, ho, hkl, hks⟩
                  | exact ⟨by omega, by omega, ho,
                      outContOk.cons (by omega) hks ⟨by omega, by omega⟩⟩
                  | exact ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le ..)).trans ho,
                      outContOk.cons (by omega) hks ⟨by omega, by omega⟩⟩
        | replicate n k c =>
          have := size_dagCache_size_le K c
          split_ifs
          · exact ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le ..)).trans ho,
              outContOk.cons (by omega) hks
                ⟨by omega, by omega, by omega, (Nat.size_le_size (Nat.div_le_self ..)).trans ho⟩⟩
          · exact ⟨by simp, by simp⟩
        | balanced n op unit k fam =>
          have := dagBalFuel_le_size_add_two k
          split_ifs
          · exact ⟨by omega, by omega, ho, hkl, hks⟩
          · exact outRetOpt_ok hcap _ hkl hks
          · exact ⟨by omega, by omega, ho, outContOk.cons (by omega) hks
              ⟨by omega, hi, by omega, by simpa only [Nat.zero_add] using (by omega : k.size ≤ B)⟩⟩
  · trivial

-- One step adds at most one frame and keeps every frame within `outContOk U B`.
private theorem outRunStep_ok (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) (wireCap : ℕ)
    {L U B : ℕ} (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode D.nodes).length + (eDagCache K).length + wireCap.size + 4 ≤ B)
    {st : OutState} (hok : outStateOk L U B st) :
    outStateOk (L + 1) U B (outRunStep D K wireCap st) := by
  have hcap : wireCap.size ≤ B := by omega
  cases st with
  | fail => trivial
  | call => exact outRunStep_call_ok D K hU hB hok
  | ret val ks =>
    cases val with
    | none => exact ⟨by simp, by simp⟩
    | some w =>
      obtain ⟨hw, hlen, hks⟩ := hok
      cases ks with
      | nil => exact ⟨hw, by simp, by simp⟩
      | cons k rest =>
        obtain ⟨hk, hrest⟩ := List.forall_mem_cons.mp hks
        rw [List.length_cons] at hlen
        have hrl : rest.length ≤ L + 1 := by omega
        cases k with
        | bal => exact outRunStep_bal_ok D K hU hB hk (by omega) hrest
        | compC f c n sc mc =>
          dsimp only [outRunStep]
          split_ifs with h1 h2
          · exact ⟨hk.1, hk.2.1, (Nat.size_le_size h2).trans (by omega), hrl, hrest⟩
          · trivial
          · exact outRetWire_ok hcap _ hrl hrest
        | _ => exact outRetWire_ok hcap _ hrl hrest

/-- `outContOk` is monotone in both bounds. -/
theorem outContOk_mono {U U' B B' : ℕ} (hU : U ≤ U') (hB : B ≤ B') {k : OutCont}
    (hk : outContOk U B k) : outContOk U' B' k := by
  cases k <;> simp only [outContOk] at hk ⊢ <;> omega

/-- Every frame is bounded by the length of its own encoding. -/
theorem outContOk_of_enc (k : OutCont) :
    outContOk (eOutCont k).length ((eOutCont k).length + 1) k := by
  cases k <;>
    simp only [outContOk, eOutCont_apply, eOutCont_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd, length_encNat_eq_size, encUnary_apply,
      List.length_replicate]
  case' bal f bn bf lo len => have := Nat.size_add_le_max lo len
  all_goals omega

private theorem outStateOk_of_enc {U B : ℕ} (st : OutState)
    (hU : (eOutState st).length ≤ U) (hB : (eOutState st).length + 1 ≤ B) :
    outStateOk (eOutState st).length U B st := by
  have stack (ks : List OutCont) {L : ℕ} (hl : (encList eOutCont ks).length ≤ L)
      (hu : L ≤ U) (hb : L + 1 ≤ B) : ks.length ≤ L ∧ ∀ k ∈ ks, outContOk U B k := by
    refine ⟨(length_le_length_encList eOutCont ks).trans hl, fun k hk => ?_⟩
    have hkl := (length_le_encList_of_mem eOutCont hk).trans hl
    exact outContOk_mono (hkl.trans hu) (by omega) (outContOk_of_enc k)
  cases st with
  | fail => trivial
  | call f i o ks =>
    refine ⟨?_, ?_, ?_, stack ks ?_ hU hB⟩ <;>
      enc_len [eOutState_apply, eOutState_toSum, length_encNat_eq_size] at hU hB ⊢
  | ret val ks =>
    cases val with
    | none =>
      refine stack ks ?_ hU hB
      enc_len [eOutState_apply, eOutState_toSum, encOption_none]
    | some w =>
      refine ⟨?_, stack ks ?_ hU hB⟩ <;>
        enc_len [eOutState_apply, eOutState_toSum, encOption_some, length_encNat_eq_size] at hB ⊢

/-- A stack of at most `L` frames bounded by `outContOk U B` has an encoding of length at most
`L * (20 * U + 40 * B + 41)`. -/
theorem length_outConts_le {ks : List OutCont} {L U B : ℕ}
    (hlen : ks.length ≤ L) (hmem : ∀ k ∈ ks, outContOk U B k) :
    (encList eOutCont ks).length ≤ L * (20 * U + 40 * B + 41) := by
  have h := length_encList_le eOutCont ks (b := 10 * U + 20 * B + 20)
    (fun k hk => length_eOutCont_le (hmem k hk))
  exact h.trans (Nat.mul_le_mul hlen (by omega))

private theorem length_eOutState_le {L U B : ℕ} {st : OutState} (hok : outStateOk L U B st) :
    (eOutState st).length ≤ 6 * U + 6 * B + L * (20 * U + 40 * B + 41) + 12 := by
  cases st with
  | fail => enc_len [eOutState_apply, eOutState_toSum, encUnit_apply]
  | call f i o ks =>
    obtain ⟨_, _, _, hlen, hmem⟩ := hok
    have := length_outConts_le hlen hmem
    enc_len [eOutState_apply, eOutState_toSum, length_encNat_eq_size]
  | ret val ks =>
    cases val with
    | none =>
      have := length_outConts_le hok.1 hok.2
      enc_len [eOutState_apply, eOutState_toSum, encOption_none]
    | some w =>
      obtain ⟨_, hlen, hmem⟩ := hok
      have := length_outConts_le hlen hmem
      enc_len [eOutState_apply, eOutState_toSum, encOption_some, length_encNat_eq_size]

end Bounds

/-! ### Running the machine -/

section Run

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Polynomial-time computability of the bounded-step `OutState` machine for any poly-time initial
state `st0`, unary step budget `steps`, and binary `wireCap`. -/
theorem outRun_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {wireCap steps : γ → ℕ} {st0 : γ → OutState}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hcap : ComputableInPolyTime wireCap encIn encNat)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hst0 : ComputableInPolyTime st0 encIn eOutState) :
    ComputableInPolyTime (fun x => outRun (D x) (K x) (wireCap x) (steps x) (st0 x))
      encIn eOutState := by
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eOutState (st0 x)).length + 4
  let B : γ → ℕ := fun x =>
    (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + (wireCap x).size +
      (eOutState (st0 x)).length + 4
  let L0 : γ → ℕ := fun x => (eOutState (st0 x)).length
  have hU0 (x : γ) :
      (encList eAugNode (D x).nodes).length + 4 ≤ U x ∧ (eOutState (st0 x)).length ≤ U x := by
    dsimp only [U]
    constructor <;> omega
  have hB0 (x : γ) : (eOutState (st0 x)).length + 1 ≤ B x := by
    dsimp only [B]
    omega
  have hcapSize : PolyBounded (fun x => (encIn x).length) fun x => (wireCap x).size := by
    simpa only [length_encNat_eq_size] using hcap.polyBounded_length
  exact (iterateWith_spec
    (step := fun p st => outRunStep p.1.1 p.1.2 p.2 st)
    ((hD.prod hK).prod hcap) hsteps hst0 outRunStep_polyTime
    (fun x s st => outStateOk (L0 x + s) (U x) (B x) st)
    (fun x => by
      simpa only [Nat.add_zero] using
        outStateOk_of_enc (st0 x) (hU0 x).2 (hB0 x))
    (fun x s st _ hok => by
      have room : (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length +
          (wireCap x).size + 4 ≤ B x := by
        dsimp only [B]
        omega
      exact outRunStep_ok (D x) (K x) (wireCap x) (hU0 x).1 room hok)
    (size := fun x =>
      6 * U x + 6 * B x + (L0 x + steps x) * (20 * U x + 40 * B x + 41) + 12)
    (by growth_poly [eAugDag_nodes_polyTime hD, hcapSize])
    (fun x s st hs hok =>
      (length_eOutState_le hok).trans (by gcongr))).1

/-- The input count of a computed node is polynomial-time. -/
theorem augNode_inputs_polyTime {x : γ → DagNode WireExpr SubstExpr AugFamily}
    (hx : ComputableInPolyTime x encIn eAugNode) :
    ComputableInPolyTime (fun z => (x z).inputs) encIn encNat :=
  (augNode_cases_polyTime (fLeaf := fun _ n _ => n) (fGen := fun _ n _ _ => n)
    (fComp := fun _ n _ _ => n) (fAppend := fun _ n _ _ => n)
    (fReplicate := fun _ n k _ => k * n) (fParallel := fun _ n p _ _ => n + p)
    (fWire := fun _ n _ _ => n) (fSubst := fun _ n _ _ => n) (fPi := fun _ n _ _ => n)
    (fBalanced := fun _ n _ _ _ _ => n) (fPropagate := fun _ c => c + c) hx
    (by polytime) (by polytime) (by polytime) (by polytime)
    (binary_mul' (by polytime) (by polytime)) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime)).of_enc_eq fun z => by cases x z <;> rfl

attribute [local fun_prop] binary_foldl_max augNode_inputs_polyTime in
/-- The wire cap `dagWireCap` of a computed DAG and cache is polynomial-time. -/
theorem dagWireCap_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache) :
    ComputableInPolyTime (fun z => dagWireCap (D z) (K z)) encIn encNat := by
  unfold dagWireCap
  polytime

/-- Case analysis on a computed state is polynomial-time when each branch is, as a function of
the input and the constructor's fields under the encodings of `eOutState`. -/
theorem outState_cases_polyTime {β : Type} {encB : β ↪ List Bool} {st : γ → OutState}
    {fCall : γ → ℕ → ℕ → ℕ → List OutCont → β}
    {fRet : γ → Option ℕ → List OutCont → β} {fFail : γ → β}
    (hst : ComputableInPolyTime st encIn eOutState)
    (hCall : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × List OutCont =>
      fCall p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encNat
        (encList eOutCont))))) encB)
    (hRet : ComputableInPolyTime (fun p : γ × Option ℕ × List OutCont => fRet p.1 p.2.1 p.2.2)
      (encProd encIn (encProd (encOption encNat) (encList eOutCont))) encB)
    (hFail : ComputableInPolyTime fFail encIn encB) :
    ComputableInPolyTime (fun x => OutState.casesOn (st x) (fCall x) (fRet x) (fFail x))
      encIn encB :=
  ((eOutState_elim_polyTime hCall hRet (hFail.comp (fst encIn encUnit))).comp
    (id'.prod hst)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases st x <;> simp [eOutState_elim, eOutState_toSum]

/-- The bounded output descent `outDescBounded` is polynomial-time in a unary step budget, fuel
and node and a binary output index. -/
theorem outDescBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {steps fuel i o : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime (fun x => outDescBounded (D x) (K x) (steps x) (fuel x) (i x) (o x))
      encIn (encOption (encOption encNat)) := by
  have hres : ComputableInPolyTime (fun x => OutState.casesOn
      (outRun (D x) (K x) (dagWireCap (D x) (K x) + o x) (steps x) (.call (fuel x) (i x) (o x) []))
      (fun _ _ _ _ => none) (fun val ks => if ks.isEmpty then some val else none) none)
      encIn (encOption (encOption encNat)) := by
    apply outState_cases_polyTime (outRun_polyTime hD hK
      (binary_add' (dagWireCap_polyTime hD hK) ho) hsteps
      (eOutState_call_polyTime hfuel hi ho (const []))) (const none) _ (const none)
    polytime
  refine hres.of_enc_eq fun x => congrArg (encOption (encOption encNat)) ?_
  dsimp only [outDescBounded]
  rcases outRun (D x) (K x) (dagWireCap (D x) (K x) + o x) (steps x)
    (.call (fuel x) (i x) (o x) []) with _ | ⟨val, _ | _⟩ | _ <;> rfl

end Run

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
