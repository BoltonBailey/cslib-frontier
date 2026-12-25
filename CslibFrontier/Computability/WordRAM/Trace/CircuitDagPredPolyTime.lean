/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredRun
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Circuit.Boolean.SubstExprRangePolyTime
import CslibFrontier.Computability.Circuit.Boolean.WireExprRangePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagOutRunPolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time primitives of the previous-consumer search on a circuit DAG

The predicate search `argPrevPredBounded` (in `CircuitDagPredRun`) for an earlier consumer of a
wire shifts and converts search results `PrevResult`, evaluates wire-trace predicates by
`evalPredBounded`, and narrows the outputs of a child that can carry an input interval by
`Dag.childSupportImage`. The previous-consumer query that runs this search also combines results
by `PrevResult.max` and reads the outputs of a balanced node by `dagBalOutBounded` (in
`CircuitDagOutRun`). This file shows that each of these primitives is polynomial-time on the DAGs
`Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, encoded by `eAugDag`, with the
size cache `eDagCache`, for every encoded DAG and cache.

A predicate is evaluated by a fold over its steps. A shift step adds an encoded offset, and an
output step returns a wire that the output-descent machine has checked against the cap
`dagWireCap` plus the current value, so each step widens the value by at most the width of the
step and of the cap. `dagBalOutBounded` is one run of the output-descent machine `outRun`.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.prevResult_cases_polyTime`: case analysis on
  a computed `PrevResult` is polynomial-time when each branch is.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.prevResult_shift_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.prevResult_ofOption_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.prevResult_max_polyTime`: shifting, converting
  and combining search results is polynomial-time.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.evalPredBounded_polyTime`: the bounded
  predicate evaluation is polynomial-time in a unary step budget and node fuel.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.childSupportImage_polyTime` and
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.size_childSupportImage_snd_le`: the support
  image of a child is polynomial-time, and its upper end is no wider than the encodings of the DAG
  and the cache.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.dagBalOutBounded_polyTime`: the bounded
  output of a balanced node is polynomial-time in a unary step budget, fuel, node and interval
  fuel.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_max' augFamily_memberCode_polyTime dagCache_outputCount_polyTime
  wireExpr_inputImage_polyTime substExpr_inputImage_polyTime

/-! ### Search results -/

/-- Case analysis on a computed `PrevResult` is polynomial-time when each branch is, with the
index of a hit in binary. -/
theorem prevResult_cases_polyTime {β : Type} {encB : β ↪ List Bool}
    {r : γ → PrevResult} {fHit : γ → ℕ → β} {fMiss fUnk : γ → β}
    (hr : ComputableInPolyTime r encIn ePrevResult)
    (hHit : ComputableInPolyTime (fun p : γ × ℕ => fHit p.1 p.2) (encProd encIn encNat) encB)
    (hMiss : ComputableInPolyTime fMiss encIn encB)
    (hUnk : ComputableInPolyTime fUnk encIn encB) :
    ComputableInPolyTime (fun x => PrevResult.casesOn (r x) (fHit x) (fMiss x) (fUnk x))
      encIn encB :=
  ((ePrevResult_elim_polyTime hHit (hMiss.comp (fst encIn encUnit))
    (hUnk.comp (fst encIn encUnit))).comp (id'.prod hr)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases r x <;> simp [ePrevResult_elim, ePrevResult_toSum]

/-- Shifting a computed result by a computed offset is polynomial-time. -/
theorem prevResult_shift_polyTime {off : γ → ℕ} {r : γ → PrevResult}
    (hoff : ComputableInPolyTime off encIn encNat)
    (hr : ComputableInPolyTime r encIn ePrevResult) :
    ComputableInPolyTime (fun x => (r x).shift (off x)) encIn ePrevResult :=
  (prevResult_cases_polyTime (fHit := fun x j => PrevResult.hit (off x + j))
    (fMiss := fun _ => PrevResult.miss) (fUnk := fun _ => PrevResult.unknown) hr (by polytime)
    (const _) (const _)).of_enc_eq fun x => by cases r x <;> rfl

/-- Converting a computed option to a result is polynomial-time. -/
theorem prevResult_ofOption_polyTime {o : γ → Option ℕ}
    (ho : ComputableInPolyTime o encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => PrevResult.ofOption (o x)) encIn ePrevResult :=
  (optionElimWithInput (fallback := fun _ => PrevResult.miss) (body := fun _ j => .hit j) ho
    (const _) (by polytime)).of_enc_eq fun x => by cases o x <;> rfl

/-- The maximum of two computed results is polynomial-time. -/
theorem prevResult_max_polyTime {a b : γ → PrevResult}
    (ha : ComputableInPolyTime a encIn ePrevResult)
    (hb : ComputableInPolyTime b encIn ePrevResult) :
    ComputableInPolyTime (fun x => (a x).max (b x)) encIn ePrevResult := by
  have h : ComputableInPolyTime
      (fun x => PrevResult.casesOn (a x)
        (fun i => PrevResult.casesOn (b x) (fun j => .hit (max i j)) (.hit i) .unknown)
        (PrevResult.casesOn (b x) .hit .miss .unknown) .unknown) encIn ePrevResult := by
    refine prevResult_cases_polyTime ha ?_ ?_ (const _)
    · exact prevResult_cases_polyTime (hb.comp (fst _ _)) (by polytime) (by polytime) (const _)
    · exact prevResult_cases_polyTime hb (by polytime) (const _) (const _)
  exact h.of_enc_eq fun x => by cases a x <;> cases b x <;> rfl

/-! ### Predicate evaluation -/

/-- Case analysis on a computed `PredStep`, with the offset of a shift in binary, the node of an
output step in unary and its limit in binary. -/
private theorem predStep_cases_polyTime {β : Type} {encB : β ↪ List Bool}
    {s : γ → PredStep} {fShift : γ → ℕ → β} {fOut : γ → ℕ → Option ℕ → β}
    (hs : ComputableInPolyTime s encIn ePredStep)
    (hShift : ComputableInPolyTime (fun p : γ × ℕ => fShift p.1 p.2) (encProd encIn encNat) encB)
    (hOut : ComputableInPolyTime (fun p : γ × ℕ × Option ℕ => fOut p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary (encOption encNat))) encB) :
    ComputableInPolyTime (fun x => PredStep.casesOn (s x) (fShift x) (fOut x)) encIn encB :=
  ((ePredStep_elim_polyTime hShift hOut).comp (id'.prod hs)).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases s x <;> simp [ePredStep_elim, ePredStep_toSum]

private theorem evalPredStepBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {outSteps outFuel : γ → ℕ} {s : γ → PredStep} {u : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hs : ComputableInPolyTime s encIn ePredStep)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime
      (fun x => evalPredStepBounded (D x) (K x) (outSteps x) (outFuel x) (s x) (u x))
      encIn (encOption encNat) := by
  have h : ComputableInPolyTime (fun x => PredStep.casesOn (motive := fun _ => Option ℕ) (s x)
      (fun off => some (off + u x)) fun c lim =>
        (outDescBounded (D x) (K x) (outSteps x) (outFuel x) c (u x)).elim none fun r =>
          r.elim none fun w => lim.elim (some w) fun n => if w < n then some w else none)
      encIn (encOption encNat) := by
    apply predStep_cases_polyTime hs (by polytime)
    apply optionElimWithInput (outDescBounded_polyTime (hD.comp (fst _ _)) (hK.comp (fst _ _))
      (hOS.comp (fst _ _)) (hOF.comp (fst _ _)) (fst' (snd _ _)) (hu.comp (fst _ _))) (const _)
    polytime
  refine h.of_enc_eq fun x => ?_
  dsimp only [evalPredStepBounded]
  cases s x with
  | shift => rfl
  | out c lim =>
    dsimp only
    rcases outDescBounded (D x) (K x) (outSteps x) (outFuel x) c (u x) with _ | _ | w
    · rfl
    · rfl
    · cases lim <;> rfl

-- Fold the predicate steps from left to right. A failed step stays failed.
private def evalPredFoldStep (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (outSteps outFuel : ℕ) (val : Option ℕ) (step : PredStep) : Option ℕ :=
  val.elim none (evalPredStepBounded D K outSteps outFuel step)

private theorem evalPredBounded_eq_foldl (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (outSteps outFuel : ℕ) (steps : List PredStep) (target u : ℕ) :
    evalPredBounded D K outSteps outFuel steps target u =
      (steps.foldl (evalPredFoldStep D K outSteps outFuel) (some u)).elim false
        (· == target) := by
  induction steps generalizing u with
  | nil => rfl
  | cons step rest ih =>
    rw [evalPredBounded, List.foldl_cons]
    simp only [evalPredFoldStep, Option.elim_some]
    cases evalPredStepBounded D K outSteps outFuel step u with
    | none =>
      rw [List.foldl_fixed' (f := evalPredFoldStep D K outSteps outFuel) (a := none)
        (fun _ => rfl)]
      rfl
    | some v => exact ih v

-- A shift adds an encoded offset, and an output step returns a wire within the wire cap plus the
-- current value, even for a malformed graph or an insufficient budget.
private theorem evalPredFoldStep_growth (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (outSteps outFuel : ℕ) (val : Option ℕ) (step : PredStep) :
    (encOption encNat (evalPredFoldStep D K outSteps outFuel val step)).length ≤
      (encOption encNat val).length + ((ePredStep step).length + (dagWireCap D K).size + 1) := by
  cases val with
  | none => exact Nat.le_add_right _ _
  | some u =>
    cases step with
    | shift off =>
      have := Nat.size_add_le off u
      enc_len [evalPredFoldStep, evalPredStepBounded, Option.elim_some, ePredStep_apply,
        ePredStep_toSum, length_encNat_eq_size]
    | out c lim =>
      simp only [evalPredFoldStep, Option.elim_some, evalPredStepBounded]
      rcases h : outDescBounded D K outSteps outFuel c u with _ | _ | w
      · simp
      · simp
      · have hw := (Nat.size_le_size (outDescBounded_le h)).trans
          (Nat.size_add_le (dagWireCap D K) u)
        cases lim with
        | none => enc_len [length_encNat_eq_size]
        | some n =>
          dsimp only
          split <;> enc_len [length_encNat_eq_size]

/-- The bounded predicate evaluation `evalPredBounded` is polynomial-time in a unary step budget
and node fuel, and a binary target and start value. -/
theorem evalPredBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {outSteps outFuel : γ → ℕ} {steps : γ → List PredStep} {target u : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn (encList ePredStep))
    (htarget : ComputableInPolyTime target encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime
      (fun x => evalPredBounded (D x) (K x) (outSteps x) (outFuel x) (steps x) (target x) (u x))
      encIn encBool := by
  have hstep : ComputableInPolyTime (fun p : (γ × Option ℕ) × PredStep =>
      evalPredFoldStep (D p.1.1) (K p.1.1) (outSteps p.1.1) (outFuel p.1.1) p.1.2 p.2)
      (encProd (encProd encIn (encOption encNat)) ePredStep) (encOption encNat) := by
    unfold evalPredFoldStep
    apply optionElimWithInput (snd' (fst _ _)) (const _)
    exact evalPredStepBounded_polyTime (hD.comp (fst' (fst' (fst _ _))))
      (hK.comp (fst' (fst' (fst _ _)))) (hOS.comp (fst' (fst' (fst _ _))))
      (hOF.comp (fst' (fst' (fst _ _)))) (snd' (fst _ _)) (snd _ _)
  have hfold := foldlWithInput_of_bounded_growth
    (step := fun x => evalPredFoldStep (D x) (K x) (outSteps x) (outFuel x))
    (by polytime : ComputableInPolyTime (fun x => some (u x)) encIn (encOption encNat))
    ⟨hsteps, hstep, inferInstance, inferInstance⟩
    (growth := fun x => (encList ePredStep (steps x)).length + (dagWireCap (D x) (K x)).size + 1)
    ⟨by growth_poly [dagWireCap_polyTime hD hK, fun n : ℕ => (length_encNat_eq_size n).symm],
      fun x val step hmem => by
        have := length_le_encList_of_mem ePredStep hmem
        exact (evalPredFoldStep_growth (D x) (K x) (outSteps x) (outFuel x) val step).trans
          (by omega)⟩
  simp only [evalPredBounded_eq_foldl]
  exact optionElimWithInput hfold (const false) (by polytime)

/-! ### Support images -/

/-- The support image `Dag.childSupportImage` of a computed child, given in unary, is
polynomial-time, with its endpoints in binary. -/
theorem childSupportImage_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {c lo hi : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (D x).childSupportImage (K x) (c x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have h : ComputableInPolyTime (fun x => (D x).nodes[c x]?.elim (0, (K x).outputCount (c x))
      fun nd => DagNode.casesOn (motive := fun _ => ℕ × ℕ) nd
        (fun _ _ => (0, (K x).outputCount (c x))) (fun _ _ _ => (0, (K x).outputCount (c x)))
        (fun _ _ _ => (0, (K x).outputCount (c x))) (fun _ _ _ => (0, (K x).outputCount (c x)))
        (fun _ _ _ => (0, (K x).outputCount (c x)))
        (fun _ _ _ _ => (0, (K x).outputCount (c x)))
        (fun _ m f => f.inputImage m (lo x) (hi x)) (fun _ m ρ => ρ.inputImage m (lo x) (hi x))
        (fun _ _ _ => (0, (K x).outputCount (c x)))
        (fun _ _ _ _ _ => (0, (K x).outputCount (c x))) fun _ => (0, (K x).outputCount (c x)))
      encIn (encProd encNat encNat) := by
    apply optionElimWithInput (by polytime) (by polytime)
    apply augNode_cases_polyTime (snd _ _)
    all_goals polytime
  refine h.of_enc_eq fun x => ?_
  dsimp only [Dag.childSupportImage]
  cases (D x).nodes[c x]? with
  | none => rfl
  | some nd => cases nd <;> rfl

/-- The upper end of a support image is no wider than the encodings of the DAG's nodes and of the
cache, for every node index. -/
theorem size_childSupportImage_snd_le (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (c lo hi : ℕ) :
    (D.childSupportImage K c lo hi).2.size ≤
      (encList eAugNode D.nodes).length + (eDagCache K).length + 4 := by
  have hout := size_dagCache_outputCount_le K c
  unfold Dag.childSupportImage
  rcases hx : D.nodes[c]? with _ | node
  · exact hout.trans (by omega)
  have hfields := (payload_le_length_eAugNode node).trans
    (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))
  cases node with dsimp only at hfields
  | wire n m f =>
    have := Nat.size_le_size (wireInputImage_endpoints_le f m lo hi).2
    dsimp only
    omega
  | subst n m ρ =>
    have := Nat.size_le_size (substInputImage_endpoints_le ρ m lo hi).2
    dsimp only
    omega
  | _ => exact hout.trans (by omega)

/-! ### Outputs of a balanced node -/

/-- The bounded output `dagBalOutBounded` of a balanced node is polynomial-time in a unary step
budget, fuel, node and interval fuel, and a binary interval and output index. -/
theorem dagBalOutBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {steps fuel balNode bf lo len o : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime
      (fun x => dagBalOutBounded (D x) (K x) (steps x) (fuel x) (balNode x) (bf x) (lo x)
        (len x) (o x))
      encIn (encOption encNat) := by
  have h : ComputableInPolyTime (fun x =>
      Nat.casesOn (motive := fun _ => Option ℕ) (bf x) none fun bf' =>
        (D x).nodes[balNode x]?.elim none fun nd =>
          DagNode.casesOn (motive := fun _ => Option ℕ) nd (fun _ _ => none)
            (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
            (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
            (fun _ op _ _ fam =>
              if len x ≤ 1 then (DagCodeFamily.member fam (lo x)).2[o x]?
              else OutState.casesOn (motive := fun _ => Option ℕ)
                (outRun (D x) (K x) (dagWireCap (D x) (K x) + o x) (steps x)
                  (.call (fuel x) op (o x) [.bal (fuel x) (balNode x) bf' (lo x) (len x)]))
                (fun _ _ _ _ => none) (fun val ks => ks.head?.elim val fun _ => none) none)
            fun _ => none)
      encIn (encOption encNat) := by
    apply unary_casesOn hbf (const _)
    apply optionElimWithInput (by polytime) (const _)
    apply augNode_cases_polyTime (snd _ _)
    all_goals try exact const _
    apply ite_decide (by polytime) (by simp only [DagCodeFamily.member]; polytime)
    refine outState_cases_polyTime (outRun_polyTime (by polytime) (by polytime)
      (binary_add' (dagWireCap_polyTime (by polytime) (by polytime)) (by polytime))
      (by polytime) (by polytime)) (const _) ?_ (const _)
    apply optionElimWithInput (encB := eOutCont) <;> polytime
  refine h.of_enc_eq fun x => ?_
  dsimp only [dagBalOutBounded]
  rcases bf x with _ | bf'
  · rfl
  cases (D x).nodes[balNode x]? with
  | none => rfl
  | some nd =>
    cases nd <;> try rfl
    simp only [Option.elim_some]
    split_ifs
    · rfl
    · rcases outRun (D x) (K x) _ _ _ with _ | ⟨val, _ | _⟩ | _ <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
