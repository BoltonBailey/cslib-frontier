/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.VOLE.MaskedMulCheck
public import CslibFrontier.Computability.Interactive.StrategyEffect
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Masked VOLE views against adaptive receivers

One fixed correction/challenge/reply execution uses a fresh ideal correlation. The receiver may
choose weights using its private setup share, the corrections and private coins, and may retain
state and query its cached share after the reply. The simulator runs those same continuations.
This is an exact view experiment in the existing ideal world, without a new ZK predicate or an
efficiency, reset, concurrent-session or VOLE-in-the-head claim.

This module specializes the arbitrary-degree adaptive-receiver simulation
`qsMaskedCheckReceiverView` / `qsMaskedCheckReceiverSimulate` from `VOLE.HigherDegreeCheck` to
`d = 2` on `maskedMulCheckConstraints` by lifting `maskedMulCheckSpec` receiver strategies via
`maskedToQsReceiver`.

## Main definitions

* `maskedToQsReceiver`: lift a `maskedMulCheckSpec` receiver strategy to
  `qsMaskedCheckSpec F ι n 2`.
* `maskedMulCheckReceiverView`: actual cached-world execution with an arbitrary receiver strategy,
  specializing `qsMaskedCheckReceiverView 2`.
* `maskedMulCheckReceiverSimulate`: witness-free simulation with the same receiver program,
  specializing `qsMaskedCheckReceiverSimulate 2`.

## Main results

* `maskedMulCheckReceiverView_eq_run`: agreement with direct `runAgainst` execution of
  `maskedMulCheck` in `voleWorld`.
* `maskedMulCheckReceiverSimulate_eval_eq`: simplified scalar-slope evaluation law of the
  simulator (identifying `Fin 1 → F` with `F`).
* `maskedMulCheckReceiverView_eq_simulate`: exact equality of full adaptive receiver views.
* `maskedMulCheckReceiverSimulate_accepts`: simulated transcripts satisfy the masked equation.

This is an original semantic extension of the fresh-mask argument in the preceding module.
The source uses scalar-power weights and subfield wires; this full-ring version permits arbitrary
receiver-selected vector weights. The honest masking construction is described in
[BaumEtAl2023FAEST], Section 2.3.2, printed pages 12–13.
Its compiled security theorem is not claimed.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Probability Interactive Interactive.Spec
open scoped BigOperators

variable {F ι Aux View : Type} {n : ℕ}

/-- Adapt a `maskedMulCheckSpec` receiver strategy to `qsMaskedCheckSpec F ι n 2` by converting
the degree-`2` `Fin 2 → F` reply to its affine pair `(reply 1, reply 0)`. -/
@[expose] def maskedToQsReceiver
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (z : Aux) :
    ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (qsMaskedCheckSpec F ι n 2) View) := do
  let v ← V z
  return fun d => do
    let challenge ← v d
    return (show ProbOracleComp (voleReceiverSpec F (n + 1))
      ((ι → F) × VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        [.prover (Fin 2 → F) (OracleInterface.full (Fin 2 → F))] View) from do
      let (r, continuation) ← challenge
      return (r, fun reply => continuation (qsReplyPairEquiv reply)))

variable [CommRing F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The full receiver view in one actual interaction, specializing `qsMaskedCheckReceiverView 2`
via `maskedToQsReceiver` and `qsTranscriptToMasked`. Receiver initialization runs after its setup
share has been cached and before prover initialization; later effects run in protocol order. Only
the role-local sender interface is supplied to the honest prover. Auxiliary input is fixed before
this fresh setup is sampled. -/
@[expose] noncomputable def maskedMulCheckReceiverView (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (w : Fin n → F) (z : Aux) :
    PMF ((F × (Fin (n + 1) → F)) × Transcript (maskedMulCheckSpec F ι n) × View) :=
  (qsMaskedCheckReceiverView 2 (maskedMulCheckConstraints left right output)
    (maskedToQsReceiver V) w z).map
    fun (share, transcript, view) => (share, qsTranscriptToMasked transcript, view)

/-- `maskedMulCheckReceiverView` matches running `(maskedMulCheck left right output).prover`
directly against `V z` via `runAgainst` in `voleWorld F (n + 1)`. -/
theorem maskedMulCheckReceiverView_eq_run (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (w : Fin n → F) (z : Aux) :
    maskedMulCheckReceiverView left right output V w z =
      (voleWorld F (n + 1)).eval do
        let share ← ProbOracleComp.query (.inr ())
        let v ← liftVerifier (V z)
        let p ← liftProver ((maskedMulCheck left right output).prover () w)
        let (transcript, _, view) ← runAgainst (maskedMulCheckSpec F ι n)
          (ProverStrategy.hoist liftProver _ p) (VerifierStrategy.hoist liftVerifier _ v)
        return (share, transcript, view) := by
  simp only [maskedMulCheckReceiverView, qsMaskedCheckReceiverView, voleWorld_eval, PMF.map_bind,
    pmf_norm, interp_norm, VOLECorrelation.senderView, interpret_liftVerifier, maskedToQsReceiver]
  congr 1 with c : 1
  simp [maskedMulCheck, qsMaskedCheck, liftProver, ProbOracleComp.query, OracleComp.sumHandler,
    runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist, maskedMulCheckSpec,
    qsMaskedCheckSpec, threeMoveSpec, qsTranscriptToMasked, interpret_liftVerifier, PMF.map,
    Function.comp_def]

/-- Simulate the private share and full public transcript, directly specializing
`qsMaskedCheckReceiverSimulate 2` via `maskedToQsReceiver` and `qsTranscriptToMasked`. -/
@[expose] noncomputable def maskedMulCheckReceiverSimulate (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (z : Aux) :
    ProbComp ((F × (Fin (n + 1) → F)) × Transcript (maskedMulCheckSpec F ι n) × View) :=
  (fun (share, transcript, view) => (share, qsTranscriptToMasked transcript, view)) <$>
    qsMaskedCheckReceiverSimulate 2 (maskedMulCheckConstraints left right output)
      (maskedToQsReceiver V) z

omit [DecidableEq F] [DecidableEq ι] in
/-- Evaluating `maskedMulCheckReceiverSimulate` agrees with sampling a single uniform slope
`a : F` and computing the constant term via `maskedMulCheckValue`. -/
theorem maskedMulCheckReceiverSimulate_eval_eq (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (z : Aux) :
    ProbComp.eval (maskedMulCheckReceiverSimulate left right output V z) = (do
      let delta ← PMF.uniformOfFintype F
      let q ← PMF.uniformOfFintype (Fin (n + 1) → F)
      let run {α : Type} (program : ProbOracleComp (voleReceiverSpec F (n + 1)) α) : PMF α :=
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun _ => PMF.pure (delta, q))) program
      let v ← run (V z)
      let d ← PMF.uniformOfFintype (Fin n → F)
      let challenge ← run (v d)
      let (r, continuation) ← run challenge
      let a ← PMF.uniformOfFintype F
      let reply := (a, maskedMulCheckValue left right output delta q d r - a * delta)
      let terminal ← run (continuation reply)
      let view ← run terminal
      return ((delta, q), (d, r, reply, ()), view)) := by
  simp only [maskedMulCheckReceiverSimulate, qsMaskedCheckReceiverSimulate, maskedToQsReceiver,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    eval_interpret_voleReceiver, interp_norm, pmf_norm, qsTranscriptToMasked]
  congr 1 with delta : 1
  congr 1 with q : 1
  congr 1 with v : 1
  congr 1 with d : 1
  congr 1 with challenge : 1
  congr 1 with pair : 1
  rcases pair with ⟨r, continuation⟩
  have hreply (hi : Fin 1 → F) :
      qsReplyPairEquiv (qsConsReply 2
        (qsMaskedCheckValue 2 (maskedMulCheckConstraints left right output) delta q d r -
          ∑ k : Fin 1, hi k * delta ^ (k.val + 1)) hi) =
      (hi 0, maskedMulCheckValue left right output delta q d r - hi 0 * delta) := by
    simp [qsReplyPairEquiv, qsConsReply, maskedMulCheckValue_eq_qsMaskedCheckValue]
  simp only [hreply]
  have hfun := PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) F)
  have hb := congrArg (fun p => p.bind fun a =>
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun _ => PMF.pure (delta, q)))
      (continuation (a, maskedMulCheckValue left right output delta q d r - a * delta))).bind
      fun terminal =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun _ => PMF.pure (delta, q))) terminal).bind fun view =>
          PMF.pure ((delta, q), (d, r,
            (a, maskedMulCheckValue left right output delta q d r - a * delta), ()), view)) hfun
  simpa only [pmf_norm, Equiv.funUnique_apply, Fin.default_eq_zero] using hb

/-- Exact simulation against every receiver strategy in the fixed three-message schedule.
The equality retains its private setup share, full transcript and arbitrary terminal view, including
state captured before the challenge and effects after the reply. The witness must satisfy every
selected gate. The setup is trusted and uniform, and the affine mask is fresh for this execution;
no reset, concurrent-session, runtime or plain-model ZK conclusion is asserted. -/
theorem maskedMulCheckReceiverView_eq_simulate (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (w : Fin n → F) (z : Aux)
    (h : ∀ i, w (left i) * w (right i) = w (output i)) :
    maskedMulCheckReceiverView left right output V w z =
      ProbComp.eval (maskedMulCheckReceiverSimulate left right output V z) := by
  rw [maskedMulCheckReceiverView, maskedMulCheckReceiverSimulate, ProbComp.eval_map,
    qsMaskedCheckReceiverView_eq_simulate (by decide : 1 ≤ 2)
      (maskedMulCheckConstraints left right output)
      (totalDegree_maskedMulCheckConstraints_le left right output)
      (maskedToQsReceiver V) w z
      fun i => (eval_maskedMulCheckConstraints_eq_zero_iff left right output w i).mpr (h i)]

omit [DecidableEq F] [DecidableEq ι] in
/-- Every simulated transcript satisfies the masked equation, even when its weights were chosen
adaptively. This concerns the equation, not an arbitrary receiver's terminal decision. -/
theorem maskedMulCheckReceiverSimulate_accepts (left right output : ι → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + 1)))
        (maskedMulCheckSpec F ι n) View))
    (z : Aux)
    {share : F × (Fin (n + 1) → F)} {transcript : Transcript (maskedMulCheckSpec F ι n)}
    {view : View}
    (hv : (share, transcript, view) ∈
      (ProbComp.eval (maskedMulCheckReceiverSimulate left right output V z)).support) :
    MaskedMulCheckAccepts left right output share transcript := by
  rw [maskedMulCheckReceiverSimulate, ProbComp.eval_map, PMF.mem_support_map_iff] at hv
  obtain ⟨⟨s, t, v⟩, ht, hEq⟩ := hv
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl⟩
  exact (maskedMulCheckAccepts_iff_qsMaskedCheckAccepts left right output s t).mpr
    (qsMaskedCheckReceiverSimulate_accepts (by decide : 1 ≤ 2)
      (maskedMulCheckConstraints left right output) (maskedToQsReceiver V) z ht)

end Cslib.Crypto.Protocols.VOLE
