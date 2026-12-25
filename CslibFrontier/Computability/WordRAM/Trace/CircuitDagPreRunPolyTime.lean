/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPreRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOutRunPolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The output-preimage machine of a circuit DAG in polynomial time

`outPreimagesBounded` (in `CircuitDagPreRun`) lists the outputs of a circuit-DAG node that carry a
given wire, one step at a time, keeping the work still to be done on a stack of `PreCont` frames.
This file shows that the machine runs in polynomial time on the DAGs
`Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, encoded by `eAugDag`, with the
size cache `eDagCache` and the input-member query `AugFamily.inputMembersBounded`.

A step pushes at most one frame. The lists that a step builds are checked against the length cap
(a composition accumulator against `cap * cap`), every wire that enters a call against the wire
cap, and every node index and fuel is copied from the state or read from a node of the DAG. Some
steps pass a returned list on unchecked, so the caps bound only the states of a run from a call
with an empty stack: from a state whose lists and wires are within the caps, a step gives another
such state with at most one more frame. `outPreimagesBounded` starts from such a call, so its state
after `s` steps has encoding length polynomial in the encodings of the DAG, the cache and the caps
and linear in `s`. `iterateWith_spec` then gives a polynomial-time run for a unary step budget.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePreCont`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePreState`: encodings of the frames and
  states, with node indices and fuels in unary and wires, counts and lists in binary.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.preWireCap_polyTime`: the wire cap
  `preWireCap` is polynomial-time.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.outPreimagesBounded_polyTime`: the machine
  `outPreimagesBounded` is polynomial-time in a unary step budget, output-descent budget, length
  cap, node fuel and node, and a binary wire.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Circuit (shiftCodeWire)

/-! ### Encodings of frames, states and parameters -/

/-- Encoding of `PreCont`: node fuels and indices in unary, wires, counts and lists in binary. -/
enc_inductive ePreCont : PreCont where
  | mapAdd : encNat
  | appSecond : encUnary, encUnary, encNat, encNat
  | appJoin : (encList encNat), encNat
  | compCollect : encUnary, encUnary
  | compNext : encUnary, encUnary, (encList encNat), (encList encNat)

attribute [nolint defsWithUnderscore] ePreCont_toSum ePreCont_elim

/-- Encoding of `PreState`: the fuel and node of a call in unary, wires and lists in binary. -/
enc_inductive ePreState : PreState where
  | call : encUnary, encUnary, encNat, (encList ePreCont)
  | ret : (encOption (encList encNat)), (encList ePreCont)
  | fail

attribute [nolint defsWithUnderscore] ePreState_toSum ePreState_elim

-- The parameters of a run, which every step reads.
private enc_structure ePrePar : PrePar AugFamily where
  dag : eAugDag,
  cache : eDagCache,
  allGates : (encList encBool),
  noSubst : (encList encBool),
  outSteps : encUnary,
  cap : encUnary,
  wireCap : encNat

/-! ### One step -/

section Step

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop]
  binary_add' binary_sub' binary_mul' binary_div' binary_mod' binary_foldl_max range_binary'
  augNode_inputs_polyTime augFamily_memberCode_polyTime augFamily_sizeSum_polyTime
  augFamily_outputSum_polyTime augFamily_inputMembersBounded_polyTime dagCache_size_polyTime
  dagCache_outputCount_polyTime wirePreimagesBounded_polyTime substPreimagesBounded_polyTime
  outDescBounded_polyTime augFamily_locateBlock_sizeSum_polyTime

private theorem dagNoSubst_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).noSubst) encIn (encList encBool) := by
  refine dagTable_bool_polyTime hD DagNode.noSubstStep ?_
  have h : ComputableInPolyTime
      (fun p : List Bool × DagNode WireExpr SubstExpr AugFamily => DagNode.casesOn p.2
        (fun _ _ => true) (fun _ _ _ => true) (fun _ d c => p.1.getD d false && p.1.getD c false)
        (fun _ c d => p.1.getD c false && p.1.getD d false) (fun _ _ c => p.1.getD c false)
        (fun _ _ a b => p.1.getD a false && p.1.getD b false) (fun _ _ _ => true)
        (fun _ _ _ => false) (fun _ _ _ => true)
        (fun _ a b _ _ => p.1.getD a false && p.1.getD b false) (fun _ => true))
      (encProd (encList encBool) eAugNode) encBool := by
    apply augNode_cases_polyTime (snd _ _) <;> polytime
  exact h.of_enc_eq fun p => by cases p.2 <;> rfl

/-- The wire cap `preWireCap` of a computed DAG, cache, binary node fuel and binary wire is
polynomial-time. -/
theorem preWireCap_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {fuel w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => preWireCap (D x) (K x) (fuel x) (w x)) encIn encNat := by
  have := dagWireCap_polyTime hD hK
  unfold preWireCap
  polytime

@[local fun_prop]
private theorem preRetList_polyTime {cap wireCap : γ → ℕ} {xs : γ → List ℕ}
    {ks : γ → List PreCont}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hwcap : ComputableInPolyTime wireCap encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hks : ComputableInPolyTime ks encIn (encList ePreCont)) :
    ComputableInPolyTime (fun x => preRetList (cap x) (wireCap x) (xs x) (ks x))
      encIn ePreState := by
  unfold preRetList
  polytime

@[local fun_prop]
private theorem dag_inputs_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {i : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (D x).inputs (i x)) encIn encNat := by
  unfold Dag.inputs
  polytime

-- `preCallStep` with its matches on the fuel and the node written as eliminators.
private theorem preCallStep_cases_polyTime {par : γ → PrePar AugFamily} {fuel i w : γ → ℕ}
    {ks : γ → List PreCont}
    (hpar : ComputableInPolyTime par encIn ePrePar)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList ePreCont)) :
    ComputableInPolyTime (fun x =>
      if w x ≤ (par x).wireCap then
        Nat.casesOn (motive := fun _ => PreState) (fuel x) (.ret none []) fun f =>
          if ((par x).noSubst.getD (i x) false &&
              decide ((par x).dag.inputs (i x) + (par x).cache.size (i x) ≤ w x)) = true then
            .ret (some []) (ks x)
          else (par x).dag.nodes[i x]?.elim (.ret (some []) (ks x)) fun nd =>
            DagNode.casesOn (motive := fun _ => PreState) nd
              (fun _ cd => preRetList (par x).cap (par x).wireCap
                ((List.range cd.2.length).filter fun o => cd.2[o]? == some (w x)) (ks x))
              (fun _ fam t => preRetList (par x).cap (par x).wireCap
                ((List.range (fam.memberCode t).2.length).filter fun o =>
                  (fam.memberCode t).2[o]? == some (w x)) (ks x))
              (fun n d c =>
                if n + (par x).cache.size c ≤ w x then
                  if (par x).cache.outputCount c + (w x - (n + (par x).cache.size c)) ≤
                      (par x).wireCap then
                    .call f d ((par x).cache.outputCount c + (w x - (n + (par x).cache.size c)))
                      (ks x)
                  else .fail
                else if (par x).allGates.getD d false = true then .ret (some []) (ks x)
                else .call f c (w x) (.compCollect f d :: ks x))
              (fun n c d =>
                if w x < n then
                  .call f c (w x) (.appSecond f d (w x) ((par x).cache.outputCount c) :: ks x)
                else if w x < n + (par x).cache.size c then .call f c (w x) (ks x)
                else .call f d (w x - (par x).cache.size c)
                  (.mapAdd ((par x).cache.outputCount c) :: ks x))
              (fun n k c =>
                if w x < k * n then
                  .call f c (w x % n) (.mapAdd (w x / n * (par x).cache.outputCount c) :: ks x)
                else if 0 < (par x).cache.size c ∧ (w x - k * n) / (par x).cache.size c < k then
                  if n + (w x - k * n) % (par x).cache.size c ≤ (par x).wireCap then
                    .call f c (n + (w x - k * n) % (par x).cache.size c)
                      (.mapAdd ((w x - k * n) / (par x).cache.size c *
                        (par x).cache.outputCount c) :: ks x)
                  else .fail
                else .ret (some []) (ks x))
              (fun n p a b =>
                if w x < n then .call f a (w x) (ks x)
                else if w x < n + p then
                  .call f b (w x - n) (.mapAdd ((par x).cache.outputCount a) :: ks x)
                else if w x < n + p + (par x).cache.size a then .call f a (w x - p) (ks x)
                else .call f b (w x - (n + (par x).cache.size a))
                  (.mapAdd ((par x).cache.outputCount a) :: ks x))
              (fun _ m e => preRetList (par x).cap (par x).wireCap
                (wirePreimagesBounded e (par x).cap (w x) m) (ks x))
              (fun n m ρ =>
                if w x < n then preRetList (par x).cap (par x).wireCap
                  (substPreimagesBounded ρ (par x).cap (w x) m) (ks x)
                else if w x < n + 2 then .ret none [] else .ret (some []) (ks x))
              (fun n k fam =>
                if n ≤ w x then
                  if w x - n < fam.sizeSum k then
                    let t := Algorithms.Lean.locateBlock fam.sizeSum k (w x - n)
                    preRetList (par x).cap (par x).wireCap
                      (((List.range (fam.memberCode t).2.length).filter fun r =>
                        (fam.memberCode t).2[r]?.map (shiftCodeWire n (fam.sizeSum t)) ==
                          some (w x)).map (fam.outputSum t + ·)) (ks x)
                  else .ret (some []) (ks x)
                else
                  preRetList (par x).cap (par x).wireCap
                    (((fam.inputMembersBounded n k (w x)).filter (· < k)).flatMap fun t =>
                      ((List.range (fam.memberCode t).2.length).filter fun r =>
                        (fam.memberCode t).2[r]? == some (w x)).map (fam.outputSum t + ·)).dedup
                    (ks x))
              (fun _ _ unit k _ =>
                if k = 0 then .call f unit (w x) (ks x)
                else if (par x).cache.outputCount (i x) ≤ (par x).cap then
                  preRetList (par x).cap (par x).wireCap
                    ((List.range (par x).cap).filter fun o =>
                      decide (o < (par x).cache.outputCount (i x)) &&
                        (outDescBounded (par x).dag (par x).cache (par x).outSteps (f + 1) (i x)
                          o == some (some (w x)))) (ks x)
                else .fail)
              (fun count =>
                if 2 * count + 2 ≤ w x ∧ (w x - 2 * count) % 2 = 0 ∧
                    (w x - 2 * count) / 2 - 1 < count then
                  preRetList (par x).cap (par x).wireCap [(w x - 2 * count) / 2 - 1] (ks x)
                else .ret (some []) (ks x))
      else .fail) encIn ePreState := by
  apply ite_decide (by polytime) _ (by polytime)
  apply unary_casesOn (by polytime) (by polytime)
  apply ite_decide (by polytime) (by polytime)
  apply optionElimWithInput (by polytime) (by polytime)
  apply augNode_cases_polyTime (snd _ _)
  case hBalanced =>
    exact ite_decide (by polytime) (by polytime) (ite_decide
      (binary_le' (by polytime) (unary_to_binary.comp (by polytime))) (by polytime) (by polytime))
  all_goals polytime

private theorem preCallStep_polyTime {par : γ → PrePar AugFamily} {fuel i w : γ → ℕ}
    {ks : γ → List PreCont}
    (hpar : ComputableInPolyTime par encIn ePrePar)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hks : ComputableInPolyTime ks encIn (encList ePreCont)) :
    ComputableInPolyTime
      (fun x => preCallStep AugFamily.inputMembersBounded (par x) (fuel x) (i x) (w x) (ks x))
      encIn ePreState := by
  refine (preCallStep_cases_polyTime hpar hfuel hi hw hks).of_enc_eq fun x => congrArg ePreState ?_
  unfold preCallStep
  rcases fuel x with _ | f
  · rfl
  · cases (par x).dag.nodes[i x]? with
    | none => rfl
    | some nd => cases nd <;> rfl

-- Case analysis on a computed frame is polynomial-time when each branch is.
private theorem preCont_cases_polyTime {β : Type} {encB : β ↪ List Bool} {k : γ → PreCont}
    {fMapAdd : γ → ℕ → β} {fAppSecond : γ → ℕ → ℕ → ℕ → ℕ → β}
    {fAppJoin : γ → List ℕ → ℕ → β} {fCompCollect : γ → ℕ → ℕ → β}
    {fCompNext : γ → ℕ → ℕ → List ℕ → List ℕ → β}
    (hk : ComputableInPolyTime k encIn ePreCont)
    (hMapAdd : ComputableInPolyTime (fun p : γ × ℕ => fMapAdd p.1 p.2)
      (encProd encIn encNat) encB)
    (hAppSecond : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      fAppSecond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd encNat encNat)))) encB)
    (hAppJoin : ComputableInPolyTime (fun p : γ × List ℕ × ℕ => fAppJoin p.1 p.2.1 p.2.2)
      (encProd encIn (encProd (encList encNat) encNat)) encB)
    (hCompCollect : ComputableInPolyTime (fun p : γ × ℕ × ℕ => fCompCollect p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encB)
    (hCompNext : ComputableInPolyTime (fun p : γ × ℕ × ℕ × List ℕ × List ℕ =>
      fCompNext p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encUnary (encProd encUnary (encProd (encList encNat)
        (encList encNat))))) encB) :
    ComputableInPolyTime (fun x => PreCont.casesOn (k x) (fMapAdd x) (fAppSecond x) (fAppJoin x)
      (fCompCollect x) (fCompNext x)) encIn encB :=
  ((ePreCont_elim_polyTime hMapAdd hAppSecond hAppJoin hCompCollect hCompNext).comp
    (id'.prod hk)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases k x <;> simp [ePreCont_elim, ePreCont_toSum]

private theorem preRetStep_polyTime {par : γ → PrePar AugFamily} {xs : γ → List ℕ}
    {k : γ → PreCont} {ks : γ → List PreCont}
    (hpar : ComputableInPolyTime par encIn ePrePar)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn ePreCont)
    (hks : ComputableInPolyTime ks encIn (encList ePreCont)) :
    ComputableInPolyTime (fun x => preRetStep (par x) (xs x) (k x) (ks x)) encIn ePreState := by
  have h : ComputableInPolyTime (fun x => PreCont.casesOn (motive := fun _ => PreState) (k x)
      (fun off => preRetList (par x).cap (par x).wireCap ((xs x).map (off + ·)) (ks x))
      (fun f d wR oc =>
        if wR ≤ (par x).wireCap then .call f d wR (.appJoin (xs x) oc :: ks x) else .fail)
      (fun osL oc => preRetList (par x).cap (par x).wireCap (osL ++ (xs x).map (oc + ·)) (ks x))
      (fun f d => (xs x).head?.elim (.ret (some []) (ks x)) fun o =>
        if o ≤ (par x).wireCap then .call f d o (.compNext f d [] (xs x).tail :: ks x) else .fail)
      (fun f d acc rem => rem.head?.elim
        (preRetList (par x).cap (par x).wireCap (acc ++ xs x).dedup (ks x)) fun o =>
          if o ≤ (par x).wireCap ∧ (acc ++ xs x).length ≤ (par x).cap * (par x).cap then
            .call f d o (.compNext f d (acc ++ xs x) rem.tail :: ks x)
          else .fail)) encIn ePreState := by
    refine preCont_cases_polyTime hk (by polytime) (by polytime) (by polytime) ?_ ?_ <;>
      apply optionElimWithInput (encB := encNat) (by polytime) (by polytime) <;> polytime
  refine h.of_enc_eq fun x => congrArg ePreState ?_
  unfold preRetStep
  cases k x with
  | compCollect => cases xs x <;> rfl
  | compNext _ _ _ rem => cases rem <;> rfl
  | _ => rfl

private theorem preRunStep_polyTime :
    ComputableInPolyTime
      (fun q : PrePar AugFamily × PreState => preRunStep AugFamily.inputMembersBounded q.1 q.2)
      (encProd ePrePar ePreState) ePreState := by
  have hcall : ComputableInPolyTime
      (fun q : PrePar AugFamily × (ℕ × ℕ × ℕ × List PreCont) =>
      preCallStep AugFamily.inputMembersBounded q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encProd ePrePar (encProd encUnary (encProd encUnary (encProd encNat (encList ePreCont)))))
      ePreState :=
    preCallStep_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hret : ComputableInPolyTime
      (fun q : PrePar AugFamily × (Option (List ℕ) × List PreCont) =>
      q.2.1.elim (.ret none []) fun xs => q.2.2.head?.elim (.ret (some xs) []) fun k =>
        preRetStep q.1 xs k q.2.2.tail)
      (encProd ePrePar (encProd (encOption (encList encNat)) (encList ePreCont))) ePreState := by
    apply optionElimWithInput (encB := encList encNat) (by polytime) (by polytime)
    apply optionElimWithInput (encB := ePreCont) (by polytime) (by polytime)
    exact preRetStep_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
  refine (ePreState_elim_polyTime hcall hret (const (encOut := ePreState) .fail)).of_enc_eq
    fun ⟨_, st⟩ => congrArg ePreState ?_
  rcases st with _ | ⟨_ | _, _ | _⟩ | _ <;> rfl

end Step

/-! ### Size bounds along a run -/

section Bounds

-- Size bounds on a frame: node indices and fuels at most `U`, wires and counts of binary width at
-- most `B`, and lists of at most `C` entries (`C * C` for the accumulator of a composition).
private def preContOk (U B C : ℕ) : PreCont → Prop
  | .mapAdd off => off.size ≤ B
  | .appSecond f d wR oc => f ≤ U ∧ d ≤ U ∧ wR.size ≤ B ∧ oc.size ≤ B
  | .appJoin osL oc => osL.length ≤ C ∧ (∀ v ∈ osL, v.size ≤ B) ∧ oc.size ≤ B
  | .compCollect f d => f ≤ U ∧ d ≤ U
  | .compNext f d acc rem =>
    f ≤ U ∧ d ≤ U ∧ acc.length ≤ C * C ∧ rem.length ≤ C ∧
      (∀ v ∈ acc, v.size ≤ B) ∧ (∀ v ∈ rem, v.size ≤ B)

-- The same bounds on a state, with at most `L` frames.
private def preStateOk (L U B C : ℕ) : PreState → Prop
  | .fail => True
  | .call f i w ks =>
    f ≤ U ∧ i ≤ U ∧ w.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, preContOk U B C k
  | .ret none ks => ks.length ≤ L ∧ ∀ k ∈ ks, preContOk U B C k
  | .ret (some xs) ks =>
    xs.length ≤ C ∧ (∀ v ∈ xs, v.size ≤ B) ∧ ks.length ≤ L ∧
      ∀ k ∈ ks, preContOk U B C k

private theorem length_preList_le {xs : List ℕ} {M B : ℕ} (hl : xs.length ≤ M)
    (hm : ∀ v ∈ xs, v.size ≤ B) : (encList encNat xs).length ≤ M * (2 * B + 1) := by
  have h := length_encList_le encNat xs (b := B) (fun v hv => by
    simpa only [length_encNat_eq_size] using hm v hv)
  exact h.trans (Nat.mul_le_mul_right _ hl)

private theorem length_ePreCont_le {U B C : ℕ} {k : PreCont} (hk : preContOk U B C k) :
    (ePreCont k).length ≤ 10 * U + 10 * B + 2 * (C * C + C) * (2 * B + 1) + 28 := by
  have splitBudget : 2 * (C * C + C) * (2 * B + 1) =
      2 * (C * C * (2 * B + 1)) + 2 * (C * (2 * B + 1)) := by ring
  cases k <;> dsimp only [preContOk] at hk
  case' appJoin => have := length_preList_le hk.1 hk.2.1
  case' compNext =>
    have := length_preList_le hk.2.2.1 hk.2.2.2.2.1
    have := length_preList_le hk.2.2.2.1 hk.2.2.2.2.2
  all_goals enc_len [ePreCont_apply, ePreCont_toSum, length_encNat_eq_size]

private theorem length_ePreState_le {L U B C : ℕ} {st : PreState} (hok : preStateOk L U B C st) :
    (ePreState st).length ≤
      6 * U + 6 * B + 2 * C * (2 * B + 1) +
        L * (20 * U + 20 * B + 4 * (C * C + C) * (2 * B + 1) + 57) + 16 := by
  have stack {ks : List PreCont} (hl : ks.length ≤ L) (hm : ∀ k ∈ ks, preContOk U B C k) :
      (encList ePreCont ks).length ≤
        L * (20 * U + 20 * B + 4 * (C * C + C) * (2 * B + 1) + 57) := by
    have h := length_encList_le ePreCont ks (fun k hk => length_ePreCont_le (hm k hk))
    exact h.trans (Nat.mul_le_mul hl (le_of_eq (by ring)))
  rcases st with ⟨f, i, w, ks⟩ | ⟨_ | xs, ks⟩ | _ <;> dsimp only [preStateOk] at hok
  case' call => have := stack hok.2.2.2.1 hok.2.2.2.2
  case' ret.none => have := stack hok.1 hok.2
  case' ret.some =>
    have := stack hok.2.2.1 hok.2.2.2
    have := length_preList_le hok.1 hok.2.1
    rw [Nat.mul_assoc 2 C]
  all_goals enc_len [ePreState_apply, ePreState_toSum, length_encNat_eq_size, encUnit_apply]

private theorem preContOk_cons {ks : List PreCont} {k : PreCont} {L U B C : ℕ}
    (hlen : ks.length ≤ L) (hks : ∀ c ∈ ks, preContOk U B C c) (hk : preContOk U B C k) :
    (k :: ks).length ≤ L + 1 ∧ ∀ c ∈ k :: ks, preContOk U B C c :=
  ⟨Nat.succ_le_succ hlen, List.forall_mem_cons.mpr ⟨hk, hks⟩⟩

private theorem preRetList_ok {L U B cap wireCap : ℕ} (hcap : wireCap.size ≤ B) (xs : List ℕ)
    {ks : List PreCont} (hl : ks.length ≤ L) (hks : ∀ k ∈ ks, preContOk U B cap k) :
    preStateOk L U B cap (preRetList cap wireCap xs ks) := by
  unfold preRetList
  split_ifs with hcond
  · exact ⟨hcond.1, fun v hv => (Nat.size_le_size (of_decide_eq_true
      (List.all_eq_true.1 hcond.2 v hv))).trans hcap, hl, hks⟩
  · trivial

-- A return passes a bounded list to the top frame, which either returns a bounded list, calls a
-- child with one frame in its place, or fails.
private theorem preRetStep_ok (par : PrePar AugFamily) {L U B : ℕ} (hcap : par.wireCap.size ≤ B)
    {xs : List ℕ} {k : PreCont} {ks : List PreCont} (hxsL : xs.length ≤ par.cap)
    (hxsM : ∀ v ∈ xs, v.size ≤ B) (hk : preContOk U B par.cap k) (hlen : ks.length ≤ L)
    (hks : ∀ c ∈ ks, preContOk U B par.cap c) :
    preStateOk (L + 1) U B par.cap (preRetStep par xs k ks) := by
  have hl : ks.length ≤ L + 1 := by omega
  have hCapB {u : ℕ} (hu : u ≤ par.wireCap) : u.size ≤ B := (Nat.size_le_size hu).trans hcap
  cases k with
  | mapAdd | appJoin => exact preRetList_ok hcap _ hl hks
  | appSecond f d wR oc =>
    dsimp only [preRetStep]
    split_ifs with h1
    · exact ⟨hk.1, hk.2.1, hCapB h1, preContOk_cons hlen hks ⟨hxsL, hxsM, hk.2.2.2⟩⟩
    · trivial
  | compCollect f d =>
    dsimp only [preRetStep]
    cases xs with
    | nil => exact ⟨by simp, by simp, hl, hks⟩
    | cons o tl =>
      dsimp only
      split_ifs with h1
      · exact ⟨hk.1, hk.2, hCapB h1, preContOk_cons hlen hks ⟨hk.1, hk.2, by simp,
          by simp at hxsL; omega, by simp, fun v hv => hxsM v (List.mem_cons_of_mem _ hv)⟩⟩
      · trivial
  | compNext f d acc rem =>
    obtain ⟨hf, hd, -, hrL, haM, hrM⟩ := hk
    dsimp only [preRetStep]
    cases rem with
    | nil => exact preRetList_ok hcap _ hl hks
    | cons o tl =>
      dsimp only
      split_ifs with h1
      · exact ⟨hf, hd, hCapB h1.1, preContOk_cons hlen hks ⟨hf, hd, h1.2,
          by simp at hrL; omega, List.forall_mem_append.mpr ⟨haM, hxsM⟩,
          (List.forall_mem_cons.mp hrM).2⟩⟩
      · trivial

-- A call answers at the node, fails, or calls a child with at most one frame pushed.
private theorem preCallStep_ok (par : PrePar AugFamily) {L U B : ℕ}
    (hU : (encList eAugNode par.dag.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
      par.wireCap.size + 4 ≤ B)
    {fuel i w : ℕ} {ks : List PreCont} (hok : preStateOk L U B par.cap (.call fuel i w ks)) :
    preStateOk (L + 1) U B par.cap (preCallStep AugFamily.inputMembersBounded par fuel i w ks) := by
  obtain ⟨D, K, AG, NS, outSteps, cap, wireCap⟩ := par
  obtain ⟨hf, hi, hw, hlen, hks⟩ := hok
  dsimp only at hU hB hlen hks ⊢
  have hkl : ks.length ≤ L + 1 := by omega
  have hcap : wireCap.size ≤ B := by omega
  have hCapB {u : ℕ} (hu : u ≤ wireCap) : u.size ≤ B := (Nat.size_le_size hu).trans hcap
  have hNil : preStateOk (L + 1) U B cap (.ret (some []) ks) := ⟨by simp, by simp, hkl, hks⟩
  have hNone : preStateOk (L + 1) U B cap (.ret none []) := ⟨by simp, by simp⟩
  have hsub (m : ℕ) : (w - m).size ≤ B := (Nat.size_le_size (Nat.sub_le w m)).trans hw
  dsimp only [preCallStep]
  by_cases hwCap : w ≤ wireCap <;> simp only [hwCap, ↓reduceIte]
  · cases fuel with
    | zero => exact hNone
    | succ f =>
      dsimp only
      split
      · exact hNil
      · cases hnd : D.nodes[i]? with
        | none => exact hNil
        | some nd =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
          cases nd with dsimp only at hfields ⊢
          | replicate n k c =>
            have := size_dagCache_outputCount_le K c
            have hmulB {u : ℕ} (hu : u ≤ w) : (u * K.outputCount c).size ≤ B := by
              have := Nat.size_mul_le u (K.outputCount c)
              have := (Nat.size_le_size hu).trans (Nat.size_le_size hwCap)
              omega
            split_ifs with h1 h2 h4
            · exact ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le _ _)).trans hw,
                preContOk_cons hlen hks (hmulB (Nat.div_le_self w n))⟩
            · exact ⟨by omega, by omega, hCapB h4, preContOk_cons hlen hks
                (hmulB ((Nat.div_le_self _ _).trans (Nat.sub_le w (k * n))))⟩
            · trivial
            · exact hNil
          | _ =>
            (try split_ifs) <;> first
              | exact preRetList_ok hcap _ hkl hks | exact hNil | exact hNone | trivial
              | exact ⟨by omega, by omega, hw, hkl, hks⟩
              | exact ⟨by omega, by omega, hsub _, hkl, hks⟩
              | exact ⟨by omega, by omega, hCapB (by assumption), hkl, hks⟩
              | exact ⟨by omega, by omega, hw, preContOk_cons hlen hks ⟨by omega, by omega⟩⟩
              | exact ⟨by omega, by omega, hw, preContOk_cons hlen hks
                  ⟨by omega, by omega, hw, (size_dagCache_outputCount_le K _).trans (by omega)⟩⟩
              | exact ⟨by omega, by omega, hsub _, preContOk_cons hlen hks
                  ((size_dagCache_outputCount_le K _).trans (by omega))⟩
  · trivial

-- One step adds at most one frame and keeps every frame within `preContOk U B par.cap`.
private theorem preRunStep_ok (par : PrePar AugFamily) {L U B : ℕ}
    (hU : (encList eAugNode par.dag.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode par.dag.nodes).length + (eDagCache par.cache).length +
      par.wireCap.size + 4 ≤ B)
    {st : PreState} (hok : preStateOk L U B par.cap st) :
    preStateOk (L + 1) U B par.cap (preRunStep AugFamily.inputMembersBounded par st) := by
  cases st with
  | fail => trivial
  | call => exact preCallStep_ok par hU hB hok
  | ret val ks =>
    cases val with
    | none => exact ⟨by simp, by simp⟩
    | some xs =>
      obtain ⟨hxsL, hxsM, hlen, hks⟩ := hok
      cases ks with
      | nil => exact ⟨hxsL, hxsM, by simp, by simp⟩
      | cons k ks =>
        obtain ⟨hk, hrest⟩ := List.forall_mem_cons.mp hks
        exact preRetStep_ok par (by omega) hxsL hxsM hk (by simp at hlen; omega) hrest

end Bounds

/-! ### Running the machine -/

/-- The output-preimage machine `outPreimagesBounded`, with the bounded input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget `outSteps`,
length cap `cap`, step budget `steps`, node fuel `fuel` and node `i`, and a binary wire `w`, for
every polynomial-time DAG, cache and gate table. -/
theorem outPreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap steps fuel i w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (houtS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun x => outPreimagesBounded AugFamily.inputMembersBounded (D x) (K x) (AG x) (outSteps x)
        (cap x) (steps x) (fuel x) (i x) (w x))
      encIn (encOption (encOption (encList encNat))) := by
  let par : γ → PrePar AugFamily := fun x =>
    ⟨D x, K x, AG x, (D x).noSubst, outSteps x, cap x, preWireCap (D x) (K x) (fuel x) (w x)⟩
  have := dagNoSubst_polyTime hD
  have hfuelB : ComputableInPolyTime fuel encIn encNat := unary_to_binary.comp hfuel
  have hwcap := preWireCap_polyTime hD hK hfuelB hw
  have hpar : ComputableInPolyTime par encIn ePrePar := by polytime
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + fuel x + i x + 4
  let B : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length +
    (preWireCap (D x) (K x) (fuel x) (w x)).size + (w x).size + 4
  have hcapSize : PolyBounded (fun x => (encIn x).length)
      fun x => (preWireCap (D x) (K x) (fuel x) (w x)).size := by
    simpa only [length_encNat_eq_size] using hwcap.polyBounded_length
  have hwSize : PolyBounded (fun x => (encIn x).length) fun x => (w x).size := by
    simpa only [length_encNat_eq_size] using hw.polyBounded_length
  have hiter := (iterateWith_spec
    (step := fun p st => preRunStep AugFamily.inputMembersBounded p st)
    hpar hsteps (ePreState_call_polyTime hfuel hi hw (const [])) preRunStep_polyTime
    (fun x s st => preStateOk s (U x) (B x) (cap x) st)
    (fun x => ⟨by dsimp only [U]; omega, by dsimp only [U]; omega, by dsimp only [B]; omega,
      by simp, by simp⟩)
    (fun x s st _ hok => preRunStep_ok (par x) (by dsimp only [par, U]; omega)
      (by dsimp only [par, B]; omega) hok)
    (size := fun x =>
      6 * U x + 6 * B x + 2 * cap x * (2 * B x + 1) +
        steps x * (20 * U x + 20 * B x + 4 * (cap x * cap x + cap x) * (2 * B x + 1) + 57) + 16)
    (by growth_poly [eAugDag_nodes_polyTime hD, hcapSize, hwSize])
    (fun x s st hs hok => (length_ePreState_le hok).trans (by gcongr))).1
  have hres : ComputableInPolyTime (fun x => PreState.casesOn
      ((preRunStep AugFamily.inputMembersBounded (par x))^[steps x] (.call (fuel x) (i x) (w x) []))
      (fun _ _ _ _ => none) (fun val ks => if ks.isEmpty then some val else none) none)
      encIn (encOption (encOption (encList encNat))) :=
    ((ePreState_elim_polyTime (const none) (by
      have hp := snd encIn (encProd (encOption (encList encNat)) (encList ePreCont))
      exact ((listIsEmpty' ePreCont).comp (snd' hp)).ite
        ((optionSome (encOption (encList encNat))).comp (fst' hp)) (const none)) (const none)).comp
      (id'.prod hiter)).of_enc_eq fun x => by
        dsimp only [Function.comp_apply]
        cases (preRunStep AugFamily.inputMembersBounded (par x))^[steps x]
          (.call (fuel x) (i x) (w x) []) <;> simp [ePreState_elim, ePreState_toSum]
  refine hres.of_enc_eq fun x => congrArg (encOption (encOption (encList encNat))) ?_
  dsimp only [outPreimagesBounded]
  rcases (preRunStep AugFamily.inputMembersBounded (par x))^[steps x]
    (.call (fuel x) (i x) (w x) []) with _ | ⟨val, _ | _⟩ | _ <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
