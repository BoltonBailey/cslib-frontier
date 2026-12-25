/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrevIdx
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagArgDescPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagArgPrevRunSize
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagGateDescPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPredPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPreRunPolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded upstream queries on a circuit DAG in polynomial time

`argPrevBounded` (in `CircuitDagArgPrevRun`) runs the argument-slot machine `argPrevStep` for
`(4 * cap + 5) * rem + 1` steps from a call with an empty stack, and answers what the run returned
if its stack is empty by then. `CircuitDagUpstream` builds on it the step-bounded consumer,
upstream, terminal-port and pair-word queries of a circuit DAG. This file shows that all five are
polynomial-time on the DAGs `Dag WireExpr SubstExpr AugFamily` of the register-trace compiler, with
the input-member query `AugFamily.inputMembersBounded`.

One step is polynomial-time by `argPrevStep_polyTime`, and the encoded state stays polynomial along
the run by `length_eArgPrevState_iterate_le`, so `iterateWith` runs the machine in polynomial time
for a unary budget `rem`. The other queries combine this run with the output searches
`outPreimagesBounded`, `outDescBounded` and `gateDescBounded` and the argument descent
`Dag.argDesc` by case analysis.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.argPrevBounded_polyTime`: the bounded
  argument-slot search is polynomial-time.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.terminalPortBounded_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.pairWordsBounded_polyTime`: the bounded
  terminal-port and pair-word queries are polynomial-time, through private steps for the bounded
  consumer and upstream queries.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### The argument-slot search -/

/-- The run of `argPrevBounded`, before its answer is read off, is polynomial-time. -/
private theorem argPrevRun_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {AG : γ → List Bool} {outSteps cap preSteps fuel rem i w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (argPrevStep AugFamily.inputMembersBounded
        ⟨D x, K x, AG x, outSteps x, cap x, preSteps x⟩)^[(4 * cap x + 5) * rem x + 1]
        (.call (fuel x) (rem x) (i x) (w x) (k x) [])) encIn eArgPrevState := by
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + fuel x + rem x + i x
  let B : γ → ℕ := fun x =>
    U x + (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length +
      (dagWireCap (D x) (K x)).size + (w x).size + (k x).size + 11
  let T : γ → ℕ := fun x => (4 * cap x + 5) * rem x + 1
  refine iterateWith (step := argPrevStep AugFamily.inputMembersBounded)
    (par := fun x => ⟨D x, K x, AG x, outSteps x, cap x, preSteps x⟩)
    (init := fun x => .call (fuel x) (rem x) (i x) (w x) (k x) []) (by polytime) (by polytime)
    (eArgPrevState_call_polyTime hfuel (unary_to_binary.comp hrem) hi hw hk (const []))
    argPrevStep_polyTime (bound := fun x =>
      10 * U x + 6 * B x + 8 * T x + 2 * (U x * (2 * U x + 1)) + T x * (24 * U x +
        24 * (B x + 2 * T x) + 4 * (U x * (2 * U x + 1)) +
        4 * cap x * (2 * (B x + 2 * T x) + 1) + 61) + 12) ?_ fun x s _ => ?_
  · growth_poly [eAugDag_nodes_polyTime hD, dagWireCap_polyTime hD hK,
      fun n : ℕ => (length_encNat_eq_size n).symm]
  · refine (length_eArgPrevState_iterate_le _ (U := U x) (B := B x) ?_ ?_ ?_ ?_
      ((Nat.size_le_self _).trans ?_) ?_ ?_ s).trans (by gcongr)
    all_goals dsimp only [U, B]; omega

/-- The bounded argument-slot search `argPrevBounded`, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget, cap,
output-preimage search budget, node fuel, search budget and node, and a binary wire and cutoff, for
every polynomial-time DAG, cache and gate table. -/
theorem argPrevBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache}
    {AG : γ → List Bool} {outSteps cap preSteps fuel rem i w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => argPrevBounded AugFamily.inputMembersBounded (D x) (K x) (AG x) (outSteps x)
        (cap x) (preSteps x) (fuel x) (rem x) (i x) (w x) (k x))
      encIn ePrevResult := by
  refine ((eArgPrevState_elim_polyTime (g0 := fun _ => PrevResult.unknown)
    (g1 := fun _ => PrevResult.unknown) (g2 := fun p => if p.2.2.2.isEmpty then p.2.1 else .unknown)
    (by polytime) (by polytime) (by polytime)).comp
      (id'.prod (argPrevRun_polyTime hD hK hAG hOS hcap hPS hfuel hrem hi hw hk))).of_enc_eq
    fun x => congrArg ePrevResult ?_
  dsimp only [argPrevBounded, Function.comp_apply]
  rcases (argPrevStep AugFamily.inputMembersBounded
      ⟨D x, K x, AG x, outSteps x, cap x, preSteps x⟩)^[(4 * cap x + 5) * rem x + 1]
      (.call (fuel x) (rem x) (i x) (w x) (k x) []) with _ | _ | ⟨val, _, _ | _⟩ <;>
    simp [eArgPrevState_elim, eArgPrevState_toSum]

/-! ### The consumer, upstream, terminal-port and pair-word queries -/

/-- The node count of a computed DAG is polynomial-time in unary. -/
theorem dag_nodes_length_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).nodes.length) encIn encUnary :=
  (ComputableInPolyTime.length eAugNode (encL := encList eAugNode)).comp
    (eAugDag_nodes_polyTime hD)

attribute [local fun_prop] binary_lt' binary_le' binary_add' binary_sub' binary_mul' binary_min'
  dagCache_size_polyTime dagCache_outputCount_polyTime dagCache_arity_polyTime
  dag_nodes_length_polyTime outPreimagesBounded_polyTime argPrevBounded_polyTime argDesc_polyTime
  gateDescBounded_polyTime outDescBounded_polyTime option_foldr_max

/-- The bounded consumer query `prevConsumerBounded`, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget, cap,
output-preimage search budget, search budget and node, and a binary wire and cutoff, for every
polynomial-time DAG, cache and gate table. -/
private theorem prevConsumerBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {AG : γ → List Bool} {outSteps cap preSteps rem i w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => prevConsumerBounded AugFamily.inputMembersBounded (D x) (K x) (AG x)
        (outSteps x) (cap x) (preSteps x) (rem x) (i x) (w x) (k x))
      encIn ePrevResult := by
  unfold prevConsumerBounded
  option_match_to_elim
  polytime

/-- The bounded upstream query `upstreamBounded`, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget, cap,
output-preimage search budget, search budget and node, and a binary wire count, wire and cutoff, for
every polynomial-time DAG, cache and gate table. -/
private theorem upstreamBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {AG : γ → List Bool} {outSteps cap preSteps rem i wireCount w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => upstreamBounded AugFamily.inputMembersBounded (D x) (K x) (AG x)
        (outSteps x) (cap x) (preSteps x) (rem x) (i x) (wireCount x) (w x) (k x))
      encIn (encOption encNat) :=
  (prevResult_cases_polyTime (fHit := fun x j => some (3 * (wireCount x + j) + 2))
    (fMiss := fun x => some (3 * w x + 2)) (fUnk := fun _ => none)
    (prevConsumerBounded_polyTime hD hK hAG hOS hcap hPS hrem hi hw hk) (by polytime)
    (by polytime) (const none)).of_enc_eq fun x => by
      unfold upstreamBounded
      cases prevConsumerBounded AugFamily.inputMembersBounded (D x) (K x) (AG x) (outSteps x)
        (cap x) (preSteps x) (rem x) (i x) (w x) (k x) <;> rfl

/-- The bounded terminal-port query `terminalPortBounded`, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget, cap,
output-preimage search budget, search budget and node, and a binary wire count and wire, for every
polynomial-time DAG, cache and gate table. -/
theorem terminalPortBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {AG : γ → List Bool} {outSteps cap preSteps rem i wireCount w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun x => terminalPortBounded AugFamily.inputMembersBounded (D x) (K x) (AG x)
        (outSteps x) (cap x) (preSteps x) (rem x) (i x) (wireCount x) (w x))
      encIn (encOption encNat) :=
  upstreamBounded_polyTime hD hK hAG hOS hcap hPS hrem hi hwc hw
    (binary_add' (dagCache_arity_polyTime hK hi) (dagCache_outputCount_polyTime hK hi))

attribute [local fun_prop] upstreamBounded_polyTime

/-- The bounded pair-word query `pairWordsBounded`, with the input-member query
`AugFamily.inputMembersBounded`, is polynomial-time in a unary output-descent budget, cap,
output-preimage search budget, search budget and node, and a binary offset `n`, wire count and
consumer index, for every polynomial-time DAG, cache and gate table. -/
theorem pairWordsBounded_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    {K : γ → DagCache} {AG : γ → List Bool} {outSteps cap preSteps rem n i wireCount k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) (hn : ComputableInPolyTime n encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => pairWordsBounded AugFamily.inputMembersBounded (D x) (K x) (AG x)
        (outSteps x) (cap x) (preSteps x) (rem x) (n x) (i x) (wireCount x) (k x))
      encIn (encOption (encProd encNat (encProd encNat (encProd encNat encNat)))) := by
  unfold pairWordsBounded
  option_match_to_elim
  polytime

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
