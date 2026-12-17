/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest

/-!
# Honest-Run Completeness Witness for `authGMW2Protocol`

Constructs an explicit honest-execution environment `authGMW2HonestEnv a b` (for `C = ∅` and any
capacity with `6 ≤ cap κ`) exercising every operation of `authGMW2Protocol cap`:

* Zero-slot initialization (`initZero 0`, `initZero 1`).
* All wire-defining operations: `w = 0` (`input 0`, bit `a`), `w = 1` (`input 1`, bit `b`),
  `w = 2` (`const true`), `w = 3` (`not 0`), `w = 4` (`xor 2 3`, evaluating to `true ^^ !a = a`),
  and `w = 5` (`and 4 1`, evaluating to `a && b`).
* Private `0 × 0`-padded openings in both directions (`openTo 5 0` and `openTo 5 1`).
* Pre-abort `queryWire 5 = some .wireReady` and `queryOpen 5 = some (.opened (a && b))` for both
  parties.
* Explicit `AGMWNetQ.abort`, followed by post-abort persistence of `queryWire 5 = some .wireReady`
  and `queryOpen 5 = some (.opened (a && b))` (both parties) alongside
  `queryOpen 0 = some .aborted` (both parties) for the unopened wire `0`.

The proof transfers execution from `authGMW2Protocol cap` to `fAuthGMW 2 cap` paired with
`authGMW2Sim cap` via `eval_exec_authGMW2_bothHonest`, then evaluates the ideal-world schedule by
continuation-passing Hoare triples (`RunsTo`) over a compact freshness invariant (`HonestReady`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2HonestEnv`: honest-run environment for `authGMW2Protocol` on
  inputs `(a, b) : Bool × Bool`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2HonestEnv`: for every `cap`, `κ` with `6 ≤ cap κ`,
  `a b : Bool`, and `z : List Bool`, `authGMW2HonestEnv a b` outputs `true` with probability `1`
  against `authGMW2Protocol cap` and `dummyAdversary` at `C = ∅`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Honest-execution environment (`C = ∅`) exercising `initZero`, `input` (both owners), `const`,
`not`, `xor`, `and`, bidirectional `openTo`, pre-abort polls, `abort`, and post-abort persistence
and abort reporting on `authGMW2Protocol cap` (for `6 ≤ cap κ`). -/
def authGMW2HonestEnv (a b : Bool) :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR := fun _ _ => do
  let qP := fun (i : Fin 2) (x : AuthGMWInput 2) =>
    ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
      (.inl (i, x))
  let qN := fun (q : AGMWNetQ) =>
    ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
      (.inr (.inr (.inl q)))
  let qB := fun (bq : HComMulBackdoor) =>
    ProbOracleComp.query (spec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
      (.inr (.inr (.inr (.inr bq))))
  let sendMul := fun (mId : ℕ) => do
    let _ ← qB (.computeMul mId false)
    let _ ← qB (.commitMulOut mId 0)
    let _ ← qB (.commitMulOut mId 1)
    let _ ← qB (.deliverMul mId 0)
    let _ ← qB (.deliverMul mId 1)
    pure ()
  let delivLin := fun (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) =>
    match agmwGateOpen i w op with
    | some (ids, _) => qB (.hcomAnd (.hcom ⟨i, .deliverOpen ids⟩))
    | none => qB (.hcomAnd (.hcom ⟨i, .deliverCommit (agmwSlotShare w)⟩))
  let runLin := fun (w : ℕ) (op : AuthGMWWireOp 2) (x0 x1 : AuthGMWInput 2) => do
    let _ ← qP 0 x0
    let _ ← qP 1 x1
    let _ ← qN (.startWire 0 w op)
    let _ ← qN (.startWire 1 w op)
    let _ ← delivLin 0 w op
    let _ ← delivLin 1 w op
    let _ ← qN (.finalizeWire w op)
    pure ()
  let runAnd := fun (w w₁ w₂ : ℕ) => do
    let _ ← qP 0 (.gate w (.and w₁ w₂))
    let _ ← qP 1 (.gate w (.and w₁ w₂))
    let _ ← qN (.startWire 0 w (.gate (.and w₁ w₂)))
    let _ ← qN (.startWire 1 w (.gate (.and w₁ w₂)))
    let _ ← qB (.hcomAnd (.deliverAnd 0 (agmwSlotLocAnd w)))
    let _ ← qB (.hcomAnd (.deliverAnd 1 (agmwSlotLocAnd w)))
    let _ ← sendMul (agmwMulAB w)
    let _ ← sendMul (agmwMulBA w)
    let _ ← qN (.finishAndShare 0 w)
    let _ ← qN (.finishAndShare 1 w)
    let _ ← qB (.hcomAnd (.hcom ⟨0, .deliverOpen (agmwLinAnd w)⟩))
    let _ ← qB (.hcomAnd (.hcom ⟨1, .deliverOpen (agmwLinAnd w)⟩))
    let _ ← qN (.finalizeWire w (.gate (.and w₁ w₂)))
    pure ()
  let runOpen := fun (w : ℕ) (r : Fin 2) => do
    let _ ← qP 0 (.openTo w r)
    let _ ← qP 1 (.openTo w r)
    let _ ← qN (.startOpen 0 w r)
    let _ ← qN (.startOpen 1 w r)
    let _ ← sendMul (agmwMulPad w r)
    let _ ← qN (.sendOpen w r)
    let _ ← qB (.hcomAnd (.hcom ⟨1 - r, .deliverOpen (agmwLinOpen w r)⟩))
    let _ ← qN (.finalizeOpen w r)
    pure ()
  let _ ← qN (.initZero 0)
  let _ ← qN (.initZero 1)
  let _ ← runLin 0 (.input 0) (.commitInput 0 0 a) (.commitInput 0 0 false)
  let _ ← runLin 1 (.input 1) (.commitInput 1 1 false) (.commitInput 1 1 b)
  let _ ← runLin 2 (.gate (.const true)) (.gate 2 (.const true)) (.gate 2 (.const true))
  let _ ← runLin 3 (.gate (.not 0)) (.gate 3 (.not 0)) (.gate 3 (.not 0))
  let _ ← runLin 4 (.gate (.xor 2 3)) (.gate 4 (.xor 2 3)) (.gate 4 (.xor 2 3))
  let _ ← runAnd 5 4 1
  let _ ← runOpen 5 0
  let _ ← runOpen 5 1
  let rw0 ← qP 0 (.queryWire 5)
  let rw1 ← qP 1 (.queryWire 5)
  let ro0 ← qP 0 (.queryOpen 5)
  let ro1 ← qP 1 (.queryOpen 5)
  let _ ← qN .abort
  let pw0 ← qP 0 (.queryWire 5)
  let pw1 ← qP 1 (.queryWire 5)
  let po0 ← qP 0 (.queryOpen 5)
  let po1 ← qP 1 (.queryOpen 5)
  let ao0 ← qP 0 (.queryOpen 0)
  let ao1 ← qP 1 (.queryOpen 0)
  pure (decide (rw0 = some .wireReady ∧ rw1 = some .wireReady ∧
    ro0 = some (.opened (a && b)) ∧ ro1 = some (.opened (a && b)) ∧
    pw0 = some .wireReady ∧ pw1 = some .wireReady ∧
    po0 = some (.opened (a && b)) ∧ po1 = some (.opened (a && b)) ∧
    ao0 = some .aborted ∧ ao1 = some .aborted))

/-! ### Ideal-world CPS runner and state-update helpers -/

private abbrev EnvSpec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR

private abbrev envP (i : Fin 2) (x : AuthGMWInput 2) :
    ProbOracleComp EnvSpec (Option AuthGMWOutput) :=
  ProbOracleComp.query (spec := EnvSpec) (.inl (i, x))

private abbrev envN (q : AGMWNetQ) : ProbOracleComp EnvSpec AGMWRealR :=
  ProbOracleComp.query (spec := EnvSpec) (.inr (.inr (.inl q)))

private abbrev envB (bq : HComMulBackdoor) : ProbOracleComp EnvSpec AGMWRealR :=
  ProbOracleComp.query (spec := EnvSpec) (.inr (.inr (.inr (.inr bq))))

private abbrev envMul (mId : ℕ) : ProbOracleComp EnvSpec Unit := do
  let _ ← envB (.computeMul mId false)
  let _ ← envB (.commitMulOut mId 0)
  let _ ← envB (.commitMulOut mId 1)
  let _ ← envB (.deliverMul mId 0)
  let _ ← envB (.deliverMul mId 1)
  pure ()

private abbrev envDelivLin (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    ProbOracleComp EnvSpec AGMWRealR :=
  match agmwGateOpen i w op with
  | some (ids, _) => envB (.hcomAnd (.hcom ⟨i, .deliverOpen ids⟩))
  | none => envB (.hcomAnd (.hcom ⟨i, .deliverCommit (agmwSlotShare w)⟩))

private abbrev envLin (w : ℕ) (op : AuthGMWWireOp 2) (x0 x1 : AuthGMWInput 2) :
    ProbOracleComp EnvSpec Unit := do
  let _ ← envP 0 x0
  let _ ← envP 1 x1
  let _ ← envN (.startWire 0 w op)
  let _ ← envN (.startWire 1 w op)
  let _ ← envDelivLin 0 w op
  let _ ← envDelivLin 1 w op
  let _ ← envN (.finalizeWire w op)
  pure ()

private abbrev envAnd (w w₁ w₂ : ℕ) : ProbOracleComp EnvSpec Unit := do
  let _ ← envP 0 (.gate w (.and w₁ w₂))
  let _ ← envP 1 (.gate w (.and w₁ w₂))
  let _ ← envN (.startWire 0 w (.gate (.and w₁ w₂)))
  let _ ← envN (.startWire 1 w (.gate (.and w₁ w₂)))
  let _ ← envB (.hcomAnd (.deliverAnd 0 (agmwSlotLocAnd w)))
  let _ ← envB (.hcomAnd (.deliverAnd 1 (agmwSlotLocAnd w)))
  let _ ← envMul (agmwMulAB w)
  let _ ← envMul (agmwMulBA w)
  let _ ← envN (.finishAndShare 0 w)
  let _ ← envN (.finishAndShare 1 w)
  let _ ← envB (.hcomAnd (.hcom ⟨0, .deliverOpen (agmwLinAnd w)⟩))
  let _ ← envB (.hcomAnd (.hcom ⟨1, .deliverOpen (agmwLinAnd w)⟩))
  let _ ← envN (.finalizeWire w (.gate (.and w₁ w₂)))
  pure ()

private abbrev envOpen (w : ℕ) (r : Fin 2) : ProbOracleComp EnvSpec Unit := do
  let _ ← envP 0 (.openTo w r)
  let _ ← envP 1 (.openTo w r)
  let _ ← envN (.startOpen 0 w r)
  let _ ← envN (.startOpen 1 w r)
  let _ ← envMul (agmwMulPad w r)
  let _ ← envN (.sendOpen w r)
  let _ ← envB (.hcomAnd (.hcom ⟨1 - r, .deliverOpen (agmwLinOpen w r)⟩))
  let _ ← envN (.finalizeOpen w r)
  pure ()

private abbrev idealM (cap : ℕ → ℕ) (κ : ℕ) :=
  execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ ∅

private noncomputable def idealRun (cap : ℕ → ℕ) (κ : ℕ) {α : Type}
    (p : ProbOracleComp EnvSpec α) (s : AGMWIdealState) : PMF (α × AGMWIdealState) :=
  Machine.closeEval ((idealM cap κ).runFrom p s)

private structure RunsTo (cap : ℕ → ℕ) (κ : ℕ) {α : Type} (sS : AGMWSimState)
    (sF : AuthGMWState 2) (p : ProbOracleComp EnvSpec α)
    (Q : α → AGMWSimState → AuthGMWState 2 → Prop) : Prop where
  run : ∀ (f : α × AGMWIdealState → PMF Bool),
    (∀ a sS' sF', Q a sS' sF' → f (a, (sS', sF')) = PMF.pure true) →
    (idealRun cap κ p (sS, sF)).bind f = PMF.pure true

private theorem RunsTo.pure {cap : ℕ → ℕ} {κ : ℕ} {α : Type} {sS : AGMWSimState}
    {sF : AuthGMWState 2} {a : α} {Q : α → AGMWSimState → AuthGMWState 2 → Prop}
    (h : Q a sS sF) : RunsTo cap κ sS sF (Pure.pure a) Q :=
  ⟨fun f hf => by
    change (PMF.pure (a, (sS, sF))).bind f = PMF.pure true
    rw [PMF.pure_bind]
    exact hf a sS sF h⟩

private theorem RunsTo.bind {cap : ℕ → ℕ} {κ : ℕ} {α β : Type} {sS : AGMWSimState}
    {sF : AuthGMWState 2} {p : ProbOracleComp EnvSpec α} {k : α → ProbOracleComp EnvSpec β}
    {Q : α → AGMWSimState → AuthGMWState 2 → Prop}
    {R : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hp : RunsTo cap κ sS sF p Q)
    (hk : ∀ a sS' sF', Q a sS' sF' → RunsTo cap κ sS' sF' (k a) R) :
    RunsTo cap κ sS sF (p >>= k) R :=
  ⟨fun f hf => by
    have hb : idealRun cap κ (p >>= k) (sS, sF) =
        (idealRun cap κ p (sS, sF)).bind fun y => idealRun cap κ (k y.1) y.2 :=
      (congrArg Machine.closeEval (Machine.runFrom_bind (idealM cap κ) p k (sS, sF))).trans
        (Machine.closeEval_bind _ _)
    rw [hb, PMF.bind_bind]
    exact hp.run (fun y => (idealRun cap κ (k y.1) y.2).bind f)
      fun a sS' sF' h => (hk a sS' sF' h).run f hf⟩

private theorem RunsTo.of_eq {cap : ℕ → ℕ} {κ : ℕ} {α : Type} {sS sS' : AGMWSimState}
    {sF sF' : AuthGMWState 2} {a : α} {p : ProbOracleComp EnvSpec α}
    {Q : α → AGMWSimState → AuthGMWState 2 → Prop}
    (heq : idealRun cap κ p (sS, sF) = PMF.pure (a, (sS', sF'))) (hQ : Q a sS' sF') :
    RunsTo cap κ sS sF p Q :=
  ⟨fun f hf => by
    rw [heq, PMF.pure_bind]
    exact hf a sS' sF' hQ⟩

private theorem step_P {cap : ℕ → ℕ} {κ : ℕ} {β : Type} {sS : AGMWSimState}
    {sF sF' : AuthGMWState 2} {i : Fin 2} {x : AuthGMWInput 2} {r : Option AuthGMWOutput}
    {k : Option AuthGMWOutput → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hx : sF.onInput i x = (r, sF')) (hk : RunsTo cap κ sS sF' (k r) Q) :
    RunsTo cap κ sS sF (envP i x >>= k) Q := by
  refine RunsTo.bind (Q := fun r' a b => r' = r ∧ a = sS ∧ b = sF')
    (RunsTo.of_eq ?_ ⟨rfl, rfl, rfl⟩) ?_
  · refine (congrArg Machine.closeEval
      (Machine.runFrom_query (idealM cap κ) (.inl (i, x)) (sS, sF))).trans ?_
    refine (closeEval_authGMW2Ideal_party cap κ ∅ i x sS sF).trans ?_
    simp only [Finset.notMem_empty, ↓reduceIte, hx]
    rfl
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact hk

private theorem step_P' {cap : ℕ → ℕ} {κ : ℕ} {β : Type} {sS : AGMWSimState}
    {sF : AuthGMWState 2} {i : Fin 2} {x : AuthGMWInput 2}
    {k : Option AuthGMWOutput → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hk : RunsTo cap κ sS (sF.onInput i x).2 (k (sF.onInput i x).1) Q) :
    RunsTo cap κ sS sF (envP i x >>= k) Q :=
  step_P (Prod.eta _).symm hk

private theorem step_B {cap : ℕ → ℕ} {κ : ℕ} {β : Type} {sS : AGMWSimState}
    {sF : AuthGMWState 2} {bq : HComMulBackdoor} {hm' : HComMulState}
    {k : AGMWRealR → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hb : (agmwSimStepBackdoor bq sS.hm).2 = hm')
    (hk : ∀ r, RunsTo cap κ { sS with hm := hm' } sF (k r) Q) :
    RunsTo cap κ sS sF (envB bq >>= k) Q := by
  refine RunsTo.bind (Q := fun _ a b => a = { sS with hm := hm' } ∧ b = sF)
    (RunsTo.of_eq (a := .inr (.inr (.inr (agmwSimStepBackdoor bq sS.hm).1))) ?_ ⟨rfl, rfl⟩) ?_
  · refine (congrArg Machine.closeEval
      (Machine.runFrom_query (idealM cap κ) (.inr (.inr (.inr (.inr bq)))) (sS, sF))).trans ?_
    refine (closeEval_authGMW2Ideal_subNet cap κ ∅ (.inr bq) sS sF).trans ?_
    change PMF.pure ((.inr (.inr (.inr (agmwSimStepBackdoor bq sS.hm).1)) : AGMWRealR),
      ({ sS with hm := (agmwSimStepBackdoor bq sS.hm).2 }, sF)) = _
    rw [hb]
  · rintro r _ _ ⟨rfl, rfl⟩
    exact hk r

private theorem step_N {cap : ℕ → ℕ} {κ : ℕ} {β : Type} {sS sS' : AGMWSimState}
    {sF sF' : AuthGMWState 2} {q : AGMWNetQ}
    {k : AGMWRealR → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hn : agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ q sS) sF = PMF.pure (sS', sF'))
    (hk : RunsTo cap κ sS' sF' (k (.inr (.inl .ack))) Q) :
    RunsTo cap κ sS sF (envN q >>= k) Q := by
  refine RunsTo.bind (Q := fun r a b => r = .inr (.inl .ack) ∧ a = sS' ∧ b = sF')
    (RunsTo.of_eq ?_ ⟨rfl, rfl, rfl⟩) ?_
  · refine (congrArg Machine.closeEval
      (Machine.runFrom_query (idealM cap κ) (.inr (.inr (.inl q))) (sS, sF))).trans ?_
    refine (closeEval_authGMW2Ideal_net cap κ ∅ q sS sF).trans ?_
    rw [hn, PMF.pure_map]
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact hk

private theorem step_N_sample {cap : ℕ → ℕ} {κ : ℕ} {β : Type} {sS : AGMWSimState}
    {sF : AuthGMWState 2} {q : AGMWNetQ} {g : Bool → AGMWSimState}
    {k : AGMWRealR → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hn : agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ q sS) sF = unifBool.eval.map fun d => (g d, sF))
    (hk : ∀ d, RunsTo cap κ (g d) sF (k (.inr (.inl .ack))) Q) :
    RunsTo cap κ sS sF (envN q >>= k) Q := by
  refine RunsTo.bind (Q := fun r a b => r = .inr (.inl .ack) ∧ b = sF ∧ ∃ d, a = g d)
    ⟨fun f hf => ?_⟩ (fun _ _ _ ⟨hr, hf, d, ha⟩ => hr ▸ hf ▸ ha ▸ hk d)
  have heq : idealRun cap κ (envN q) (sS, sF) =
      unifBool.eval.map fun d => (.inr (.inl .ack), (g d, sF)) := by
    refine (congrArg Machine.closeEval
      (Machine.runFrom_query (idealM cap κ) (.inr (.inr (.inl q))) (sS, sF))).trans ?_
    refine (closeEval_authGMW2Ideal_net cap κ ∅ q sS sF).trans ?_
    rw [hn, PMF.map_comp]
    rfl
  rw [heq, PMF.bind_map, show (f ∘ fun d => (.inr (.inl .ack), (g d, sF))) =
    fun _ => PMF.pure true from funext fun d => hf _ _ _ ⟨rfl, rfl, d, rfl⟩, PMF.bind_const]

/-! ### Bank/query helpers and `HonestReady` invariant -/

private theorem agmw_stepInput_commit_eq {hm : HComMulState} {i : Fin 2} {id : ℕ} {b : Bool}
    (hlt : id < (agmwBank hm i).cap) (hnone : (agmwBank hm i).bits id = none) :
    (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, HComMulState.setBankBit]
  simp only [agmwBank] at hlt hnone
  simp [hlt, hnone]

private theorem agmw_stepInput_reqMul_eq {hm : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hmId : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req i = none) :
    (hm.stepInput i (.reqMul mId sp)).2 =
      hm.setMul mId
        { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) } := by
  dsimp only [HComMulState.stepInput]
  simp [hmId, hsp, hnone]

private def updBank (hm : HComMulState) (i : Fin 2) (f : HComState → HComState) : HComMulState :=
  { hm with hcomAnd := { hm.hcomAnd with
      hcom := { bank := Function.update hm.hcomAnd.hcom.bank i (f (agmwBank hm i)) } } }

private theorem bank_updBank_self (hm : HComMulState) (i : Fin 2) (f : HComState → HComState) :
    agmwBank (updBank hm i f) i = f (agmwBank hm i) := by
  simp [agmwBank, updBank]

private theorem bank_updBank_ne (hm : HComMulState) {i k : Fin 2} (h : k ≠ i)
    (f : HComState → HComState) : agmwBank (updBank hm i f) k = agmwBank hm k := by
  simp [agmwBank, updBank, h]

private theorem setBankBit_eq_upd (hm : HComMulState) (i : Fin 2) (id : ℕ) (b : Bool) :
    hm.setBankBit i id b =
      updBank hm i (fun bk => { bk with bits := Function.update bk.bits id (some b) }) := rfl

private theorem bank_setMul (hm : HComMulState) (m : ℕ) (sl : MulSlot) (k : Fin 2) :
    agmwBank (hm.setMul m sl) k = agmwBank hm k := rfl

private theorem bank_setBit_both (hm : HComMulState) (id : ℕ) (k : Fin 2) :
    agmwBank ((hm.setBankBit 0 id false).setBankBit 1 id false) k =
      { agmwBank hm k with bits := Function.update (agmwBank hm k).bits id (some false) } := by
  fin_cases k <;> simp [setBankBit_eq_upd, bank_updBank_ne, bank_updBank_self]

private theorem setOpened_eq_upd (hm : HComMulState) (i : Fin 2) (ids : List ℕ) (v : Bool) :
    agmwSetBankOpened hm i ids v =
      updBank hm i (fun bk => { bk with opened := Function.update bk.opened ids (some v) }) := rfl

private theorem back_deliverCommit {hm : HComMulState} {i : Fin 2} {id : ℕ}
    (hab : (agmwBank hm i).aborted = false) (hb : ((agmwBank hm i).bits id).isSome = true) :
    (agmwSimStepBackdoor (.hcomAnd (.hcom ⟨i, .deliverCommit id⟩)) hm).2 =
      updBank hm i (fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered id true }) := by
  dsimp only [agmwSimStepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor, updBank]
  simp only [agmwBank] at hab hb ⊢
  simp [hab, hb]

private theorem back_deliverOpen {hm : HComMulState} {i : Fin 2} {ids : List ℕ}
    (hab : (agmwBank hm i).aborted = false) (ho : ((agmwBank hm i).opened ids).isSome = true) :
    (agmwSimStepBackdoor (.hcomAnd (.hcom ⟨i, .deliverOpen ids⟩)) hm).2 =
      updBank hm i (fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true }) := by
  dsimp only [agmwSimStepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor, updBank]
  simp only [agmwBank] at hab ho ⊢
  simp [hab, ho]

private theorem back_deliverAnd {hm : HComMulState} {i : Fin 2} {a b d : ℕ}
    (hab : (agmwBank hm i).aborted = false)
    (hp : hm.hcomAnd.andSlots i d = .pending a b) :
    (agmwSimStepBackdoor (.hcomAnd (.deliverAnd i d)) hm).2 =
      { hm with hcomAnd := hm.hcomAnd.setAnd i d (.verified a b) } := by
  dsimp only [agmwSimStepBackdoor, HComAndState.stepBackdoor]
  simp only [agmwBank] at hab
  simp [hab, hp]

private theorem queryMul_ok {hm : HComMulState} {i : Fin 2} {mId : ℕ} {u v : Bool}
    (hlt : mId < (agmwBank hm 0).cap) (hd : (hm.mulSlots mId).delivered i = true)
    (hs : (hm.mulSlots mId).shares = some (u, v)) :
    agmwExtractMulShare (hm.stepInput i (.queryMul mId)).1 = some (if i = 0 then u else v) := by
  have hc : hm.cap = (agmwBank hm 0).cap := rfl
  simp [HComMulState.stepInput, hc, hlt, hd, hs, agmwExtractMulShare]

private theorem queryOpen_ok {hm : HComMulState} {i : Fin 2} {ids : List ℕ} {v : Bool}
    (hlt : ∀ id ∈ ids, id < (agmwBank hm 0).cap)
    (hd : (agmwBank hm (1 - i)).openDelivered ids = true)
    (ho : (agmwBank hm (1 - i)).opened ids = some v) :
    (hm.stepInput i (.queryOpen ids)).1 = some (.openedLin ids v) := by
  have hall : ids.all (· < hm.cap) = true := List.all_eq_true.mpr fun id h =>
    decide_eq_true (hlt id h)
  simp only [agmwBank] at hd ho
  simp [HComMulState.stepInput, hall, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver, hd, ho, HComOutput.toAnd, HComAndOutput.toMul]

private theorem queryCommit_ok {hm : HComMulState} {i : Fin 2} {id : ℕ}
    (hlt : id < (agmwBank hm 0).cap) (hd : (agmwBank hm (1 - i)).comDelivered id = true) :
    (hm.stepInput i (.queryCommit id)).1 = some (.committed id) := by
  have hc : hm.cap = (agmwBank hm 0).cap := rfl
  simp only [agmwBank] at hd
  simp [HComMulState.stepInput, hc, hlt, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver, hd, HComOutput.toAnd, HComAndOutput.toMul]

private theorem queryAnd_ok {hm : HComMulState} {i : Fin 2} {a b d : ℕ}
    (ha : a < (agmwBank hm 0).cap) (hb : b < (agmwBank hm 0).cap) (hd : d < (agmwBank hm 0).cap)
    (hv : hm.hcomAnd.andSlots (1 - i) d = .verified a b) :
    (hm.stepInput i (.queryAnd a b d)).1 = some (.andVerified (1 - i) a b d) := by
  have hc : hm.cap = (agmwBank hm 0).cap := rfl
  simp [HComMulState.stepInput, hc, ha, hb, hd, HComMulState.stepHComAnd, HComAndState.stepInput,
    hv, HComAndOutput.toMul]

private def mulDone (sp : MulSpec) : MulSlot :=
  { req := fun _ => some sp, shares := some (false, false),
    outCommitted := fun _ => true, delivered := fun _ => true, aborted := fun _ => false }

private def setMulDone (mId : ℕ) (sp : MulSpec) (hm : HComMulState) : HComMulState :=
  ((hm.setMul mId (mulDone sp)).setBankBit 0 sp.idU false).setBankBit 1 sp.idV false

private theorem bank_setMulDone {mId : ℕ} {sp : MulSpec} {hm : HComMulState}
    (hu : sp.idU = sp.idV) (k : Fin 2) :
    agmwBank (setMulDone mId sp hm) k =
      { agmwBank hm k with bits := Function.update (agmwBank hm k).bits sp.idU (some false) } := by
  dsimp only [setMulDone]
  rw [← hu, bank_setBit_both, bank_setMul]

private theorem mulSlots_setMulDone (mId m : ℕ) (sp : MulSpec) (hm : HComMulState) :
    (setMulDone mId sp hm).mulSlots m =
      if m = mId then mulDone sp else hm.mulSlots m := by
  dsimp only [setMulDone, HComMulState.setBankBit, HComMulState.setMul]
  by_cases h : m = mId <;> simp [h]

private theorem setMulDone_setMul_self (mId : ℕ) (sp : MulSpec) (sl : MulSlot) (hm : HComMulState) :
    setMulDone mId sp (hm.setMul mId sl) = setMulDone mId sp hm := by
  simp [setMulDone, HComMulState.setBankBit, HComMulState.setMul]

private theorem setMulDone_corrupt (mId : ℕ) (sp : MulSpec) (hm : HComMulState) :
    (setMulDone mId sp hm).corrupt = hm.corrupt := rfl

private theorem setMulDone_andSlots (mId : ℕ) (sp : MulSpec) (hm : HComMulState)
    (k : Fin 2) (id : ℕ) :
    (setMulDone mId sp hm).hcomAnd.andSlots k id = hm.hcomAnd.andSlots k id := rfl

private theorem upd_both_fin2 {α : Type} (f : Fin 2 → α) (v : α) :
    Function.update (Function.update f 0 v) 1 v = fun _ => v := by
  funext k
  fin_cases k <;> rfl

private theorem runs_mul {cap : ℕ → ℕ} {κ : ℕ} {sS : AGMWSimState} {sF : AuthGMWState 2}
    {mId : ℕ} {sp : MulSpec}
    (hlt : mId < (agmwBank sS.hm 0).cap) (hC : sS.hm.corrupt = ∅)
    (hsl : sS.hm.mulSlots mId = { req := fun _ => some sp })
    (ha : (agmwBank sS.hm 0).bits sp.idA = some false)
    (hb : (agmwBank sS.hm 1).bits sp.idB = some false)
    (hu : (agmwBank sS.hm 0).bits sp.idU = none)
    (hv : (agmwBank sS.hm 1).bits sp.idV = none) :
    RunsTo cap κ sS sF (envMul mId) fun _ sS' sF' =>
      sS' = { sS with hm := setMulDone mId sp sS.hm } ∧ sF' = sF := by
  have hc : sS.hm.cap = (agmwBank sS.hm 0).cap := rfl
  let sl1 : MulSlot := { req := fun _ => some sp, shares := some (false, false) }
  let sl2 : MulSlot := { sl1 with outCommitted := Function.update sl1.outCommitted 0 true }
  let sl3 : MulSlot := { sl2 with outCommitted := fun _ => true }
  let sl4 : MulSlot := { sl3 with delivered := Function.update sl3.delivered 0 true }
  let hm1 := sS.hm.setMul mId sl1
  let hm2 := (sS.hm.setMul mId sl2).setBankBit 0 sp.idU false
  let hm3 := ((sS.hm.setMul mId sl3).setBankBit 0 sp.idU false).setBankBit 1 sp.idV false
  let hm4 := hm3.setMul mId sl4
  refine step_B (hm' := hm1) ?_ fun _ => ?_
  · simp [agmwSimStepBackdoor, hc, hlt, hsl, ha, hb, hC, hm1, sl1]
  refine step_B (hm' := hm2) ?_ fun _ => ?_
  · have hc1 : hm1.cap = (agmwBank sS.hm 0).cap := hc
    have hms1 : hm1.mulSlots mId = sl1 := by simp [hm1, HComMulState.setMul]
    have hu1 : (agmwBank hm1 0).bits sp.idU = none := hu
    simp only [agmwSimStepBackdoor, hc1, hlt, ↓reduceIte, hms1, sl1, hu1]
    simp [hm2, hm1, HComMulState.setMul, sl2, sl1]
  refine step_B (hm' := hm3) ?_ fun _ => ?_
  · have hv2 : (agmwBank hm2 1).bits sp.idV = none := by
      dsimp only [hm2]
      rw [setBankBit_eq_upd, bank_updBank_ne _ (by decide)]
      exact hv
    have hc2 : hm2.cap = (agmwBank sS.hm 0).cap := by
      simp [hm2, HComMulState.cap, HComMulState.setBankBit, HComMulState.setMul, agmwBank]
    have hms2 : hm2.mulSlots mId = sl2 := by
      simp [hm2, HComMulState.setBankBit, HComMulState.setMul]
    simp only [agmwSimStepBackdoor, hc2, hlt, ↓reduceIte, hms2, sl2, sl1, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, hv2]
    simp [hm3, hm2, HComMulState.setBankBit, HComMulState.setMul, sl3, sl2, sl1, upd_both_fin2]
  have hc3 : hm3.cap = (agmwBank sS.hm 0).cap := by
    simp [hm3, HComMulState.cap, HComMulState.setBankBit, HComMulState.setMul, agmwBank]
  have hu3 : (agmwBank hm3 0).bits sp.idU = some false := by
    simp [hm3, setBankBit_eq_upd, bank_updBank_ne, bank_updBank_self]
  have hv3 : (agmwBank hm3 1).bits sp.idV = some false := by
    simp [hm3, setBankBit_eq_upd, bank_updBank_self]
  refine step_B (hm' := hm4) ?_ fun _ => ?_
  · have hms3 : hm3.mulSlots mId = sl3 := by
      simp [hm3, HComMulState.setBankBit, HComMulState.setMul]
    simp [agmwSimStepBackdoor, hc3, hlt, hms3, sl3, sl2, sl1, sl4, hm4, hu3, hv3]
  refine step_B (hm' := hm3.setMul mId (mulDone sp)) ?_ fun _ => RunsTo.pure ?_
  · have hc4 : hm4.cap = (agmwBank sS.hm 0).cap := hc3
    have hms4 : hm4.mulSlots mId = sl4 := by simp [hm4, HComMulState.setMul]
    have hu4 : (agmwBank hm4 0).bits sp.idU = some false := hu3
    have hv4 : (agmwBank hm4 1).bits sp.idV = some false := hv3
    simp only [agmwSimStepBackdoor, hc4, hlt, ↓reduceIte, hms4, sl4, sl3, sl2, sl1,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Bool.not_false, Bool.and_self,
      or_true, hu4, hv4, and_self]
    simp [hm4, HComMulState.setMul, upd_both_fin2, mulDone]
  · simp [hm3, setMulDone, HComMulState.setMul, HComMulState.setBankBit]

private structure HonestReady (c : ℕ) (sS : AGMWSimState) (sF : AuthGMWState 2) : Prop where
  f_cap : sF.cap = c
  b_cap : ∀ i, (agmwBank sS.hm i).cap = 6 * c + 1
  corrupt : sS.hm.corrupt = ∅
  f_nab : sF.aborted = false
  p_nab : ∀ i, (sS.party i).aborted = false
  b_nab : ∀ i, (agmwBank sS.hm i).aborted = false
  zero : ∀ i, (sS.party i).zeroCommitted = true ∧ (agmwBank sS.hm i).bits agmwSlotZero = some false
  ready_eq : ∀ i w, (sS.party i).ready w = (sF.wires w).isSome
  ready_bit : ∀ i w, (sF.wires w).isSome = true →
    (agmwBank sS.hm i).bits (agmwSlotShare w) = some false
  fresh_wire : ∀ w, sF.wires w = none →
    (∀ i, sF.wireCmd w i = none ∧ (sS.party i).started w = false ∧
      (sS.party i).shareCommitted w = false ∧
      (agmwBank sS.hm i).bits (agmwSlotShare w) = none ∧
      (agmwBank sS.hm i).bits (agmwSlotLocAnd w) = none ∧
      (agmwBank sS.hm i).bits (agmwSlotMulAB w) = none ∧
      (agmwBank sS.hm i).bits (agmwSlotMulBA w) = none ∧
      sS.hm.hcomAnd.andSlots i (agmwSlotLocAnd w) = .idle) ∧
    sS.hm.mulSlots (agmwMulAB w) = {} ∧ sS.hm.mulSlots (agmwMulBA w) = {}
  fresh_open : ∀ w r, sF.opened w r = false →
    (∀ i, (sS.party i).openStarted w r = false ∧ (sS.party i).openSent w r = false ∧
      (agmwBank sS.hm i).bits (agmwSlotPad w r) = none) ∧
    (sS.party r).opened w = none ∧ sS.hm.mulSlots (agmwMulPad w r) = {}

private def WireBit (w id : ℕ) : Prop :=
  id = agmwSlotShare w ∨ id = agmwSlotLocAnd w ∨ id = agmwSlotMulAB w ∨ id = agmwSlotMulBA w

private theorem not_wireBit_zero (w : ℕ) : ¬ WireBit w agmwSlotZero := by
  dsimp only [WireBit, agmwSlotZero, agmwSlotShare, agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA]
  omega

private theorem not_wireBit_pad (w w' : ℕ) (r : Fin 2) : ¬ WireBit w (agmwSlotPad w' r) := by
  have hr := r.isLt
  dsimp only [WireBit, agmwSlotShare, agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA, agmwSlotPad]
  omega

private theorem not_wireBit_slots {w id : ℕ} (hid : ¬ WireBit w id) :
    id ≠ agmwSlotShare w ∧ id ≠ agmwSlotLocAnd w ∧
      id ≠ agmwSlotMulAB w ∧ id ≠ agmwSlotMulBA w :=
  ⟨fun e => hid (Or.inl e), fun e => hid (Or.inr (Or.inl e)),
    fun e => hid (Or.inr (Or.inr (Or.inl e))), fun e => hid (Or.inr (Or.inr (Or.inr e)))⟩

private theorem wireBit_ne_of_ne {w w' : ℕ} (hne : w' ≠ w) :
    ¬ WireBit w (agmwSlotShare w') ∧ ¬ WireBit w (agmwSlotLocAnd w') ∧
      ¬ WireBit w (agmwSlotMulAB w') ∧ ¬ WireBit w (agmwSlotMulBA w') := by
  dsimp only [WireBit, agmwSlotShare, agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA]
  omega

private theorem agmwSlotPad_ne_zero (w : ℕ) (r : Fin 2) : agmwSlotPad w r ≠ agmwSlotZero := by
  have hr := r.isLt
  dsimp only [agmwSlotPad, agmwSlotZero]
  omega

private theorem agmwSlotShare_ne_andMul (u w : ℕ) :
    agmwSlotShare u ≠ agmwSlotLocAnd w ∧
      agmwSlotShare u ≠ agmwSlotMulAB w ∧
      agmwSlotShare u ≠ agmwSlotMulBA w := by
  dsimp only [agmwSlotShare, agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA]
  omega

private theorem agmwSlotLocAnd_ne_mul (w : ℕ) :
    agmwSlotMulAB w ≠ agmwSlotLocAnd w ∧
      agmwSlotMulBA w ≠ agmwSlotLocAnd w ∧
      agmwSlotMulBA w ≠ agmwSlotMulAB w := by
  dsimp only [agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA]
  omega

private theorem agmwMul_ne {w w' : ℕ} {r : Fin 2} :
    agmwMulBA w ≠ agmwMulAB w ∧
      agmwMulPad w' r ≠ agmwMulAB w ∧
      agmwMulPad w' r ≠ agmwMulBA w := by
  have hr := r.isLt
  dsimp only [agmwMulAB, agmwMulBA, agmwMulPad]
  omega

private theorem HonestReady.preserve {c : ℕ} {sS sS' : AGMWSimState} {sF sF' : AuthGMWState 2}
    {W : ℕ → Prop} {O : ℕ → Fin 2 → Prop} (h : HonestReady c sS sF)
    (hfcap : sF'.cap = c) (hfnab : sF'.aborted = false)
    (hbcap : ∀ i, (agmwBank sS'.hm i).cap = 6 * c + 1)
    (hcorr : sS'.hm.corrupt = ∅) (hpnab : ∀ i, (sS'.party i).aborted = false)
    (hbnab : ∀ i, (agmwBank sS'.hm i).aborted = false)
    (hzero : ∀ i, (sS'.party i).zeroCommitted = true ∧
      (agmwBank sS'.hm i).bits agmwSlotZero = (agmwBank sS.hm i).bits agmwSlotZero)
    (hrdy : ∀ i w', (sS'.party i).ready w' = (sF'.wires w').isSome)
    (hrdyb : ∀ i w', (sF'.wires w').isSome = true →
      (agmwBank sS'.hm i).bits (agmwSlotShare w') = some false)
    (hfw : ∀ w', sF'.wires w' = none → sF.wires w' = none ∧ ¬ W w')
    (hcmd : ∀ w' i, ¬ W w' → sF'.wireCmd w' i = sF.wireCmd w' i)
    (hpw : ∀ i w', ¬ W w' →
      (sS'.party i).started w' = (sS.party i).started w' ∧
      (sS'.party i).shareCommitted w' = (sS.party i).shareCommitted w' ∧
      (agmwBank sS'.hm i).bits (agmwSlotShare w') = (agmwBank sS.hm i).bits (agmwSlotShare w') ∧
      (agmwBank sS'.hm i).bits (agmwSlotLocAnd w') = (agmwBank sS.hm i).bits (agmwSlotLocAnd w') ∧
      (agmwBank sS'.hm i).bits (agmwSlotMulAB w') = (agmwBank sS.hm i).bits (agmwSlotMulAB w') ∧
      (agmwBank sS'.hm i).bits (agmwSlotMulBA w') = (agmwBank sS.hm i).bits (agmwSlotMulBA w') ∧
      sS'.hm.hcomAnd.andSlots i (agmwSlotLocAnd w') = sS.hm.hcomAnd.andSlots i (agmwSlotLocAnd w'))
    (hmw : ∀ w', ¬ W w' →
      sS'.hm.mulSlots (agmwMulAB w') = sS.hm.mulSlots (agmwMulAB w') ∧
      sS'.hm.mulSlots (agmwMulBA w') = sS.hm.mulSlots (agmwMulBA w'))
    (hfo : ∀ w' r', sF'.opened w' r' = false → sF.opened w' r' = false ∧ ¬ O w' r')
    (hpo : ∀ i w' r', ¬ O w' r' →
      (sS'.party i).openStarted w' r' = (sS.party i).openStarted w' r' ∧
      (sS'.party i).openSent w' r' = (sS.party i).openSent w' r' ∧
      (agmwBank sS'.hm i).bits (agmwSlotPad w' r') = (agmwBank sS.hm i).bits (agmwSlotPad w' r'))
    (hro : ∀ w' r', ¬ O w' r' →
      (sS'.party r').opened w' = (sS.party r').opened w' ∧
      sS'.hm.mulSlots (agmwMulPad w' r') = sS.hm.mulSlots (agmwMulPad w' r')) :
    HonestReady c sS' sF' where
  f_cap := hfcap
  b_cap := hbcap
  corrupt := hcorr
  f_nab := hfnab
  p_nab := hpnab
  b_nab := hbnab
  zero i := ⟨(hzero i).1, (hzero i).2.trans (h.zero i).2⟩
  ready_eq := hrdy
  ready_bit := hrdyb
  fresh_wire w' hwn := by
    obtain ⟨hwn', hnw⟩ := hfw w' hwn
    obtain ⟨hi, hm1, hm2⟩ := h.fresh_wire w' hwn'
    refine ⟨fun i => ?_, (hmw w' hnw).1.trans hm1, (hmw w' hnw).2.trans hm2⟩
    obtain ⟨hc, hs, hsc, b1, b2, b3, b4, ha⟩ := hi i
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpw i w' hnw
    exact ⟨(hcmd w' i hnw).trans hc, p1.trans hs, p2.trans hsc, p3.trans b1, p4.trans b2,
      p5.trans b3, p6.trans b4, p7.trans ha⟩
  fresh_open w' r' ho := by
    obtain ⟨ho', hno⟩ := hfo w' r' ho
    obtain ⟨hi, hro', hm⟩ := h.fresh_open w' r' ho'
    exact ⟨fun i => ⟨(hpo i w' r' hno).1.trans (hi i).1, (hpo i w' r' hno).2.1.trans (hi i).2.1,
        (hpo i w' r' hno).2.2.trans (hi i).2.2⟩,
      (hro w' r' hno).1.trans hro', (hro w' r' hno).2.trans hm⟩

private theorem HonestReady.after_wire {c w : ℕ} {v : Bool} {sS sS' : AGMWSimState}
    {sF sF' : AuthGMWState 2} (h : HonestReady c sS sF)
    (hfcap : sF'.cap = c) (hfnab : sF'.aborted = false)
    (hwires : sF'.wires = fun w' => if w' = w then some v else sF.wires w')
    (hopened : sF'.opened = sF.opened)
    (hcmd : ∀ w' i, w' ≠ w → sF'.wireCmd w' i = sF.wireCmd w' i)
    (hbcap : ∀ i, (agmwBank sS'.hm i).cap = 6 * c + 1)
    (hcorr : sS'.hm.corrupt = ∅)
    (hpnab : ∀ i, (sS'.party i).aborted = false)
    (hbnab : ∀ i, (agmwBank sS'.hm i).aborted = false)
    (hzero : ∀ i, (sS'.party i).zeroCommitted = true)
    (hrdy : ∀ i w', (sS'.party i).ready w' = if w' = w then true else (sS.party i).ready w')
    (hshw : ∀ i, (agmwBank sS'.hm i).bits (agmwSlotShare w) = some false)
    (hpw : ∀ i w', w' ≠ w → (sS'.party i).started w' = (sS.party i).started w' ∧
      (sS'.party i).shareCommitted w' = (sS.party i).shareCommitted w')
    (hpo : ∀ i, (sS'.party i).openStarted = (sS.party i).openStarted ∧
      (sS'.party i).openSent = (sS.party i).openSent ∧
      (sS'.party i).opened = (sS.party i).opened)
    (hbits : ∀ i id, ¬ WireBit w id → (agmwBank sS'.hm i).bits id = (agmwBank sS.hm i).bits id)
    (hands : ∀ i id, id ≠ agmwSlotLocAnd w →
      sS'.hm.hcomAnd.andSlots i id = sS.hm.hcomAnd.andSlots i id)
    (hmuls : ∀ m, m ≠ agmwMulAB w → m ≠ agmwMulBA w →
      sS'.hm.mulSlots m = sS.hm.mulSlots m) :
    HonestReady c sS' sF' := by
  refine h.preserve (W := (· = w)) (O := fun _ _ => False) hfcap hfnab hbcap hcorr hpnab hbnab
    (fun i => ⟨hzero i, hbits i _ (not_wireBit_zero w)⟩)
    (fun i w' => by
      rw [hrdy, hwires]
      by_cases hw' : w' = w <;> simp [hw', h.ready_eq])
    (fun i w' hs => by
      rw [hwires] at hs
      by_cases hw' : w' = w
      · subst hw'
        exact hshw i
      · simp only [hw', ↓reduceIte] at hs
        exact (hbits i _ (wireBit_ne_of_ne hw').1).trans (h.ready_bit i w' hs))
    (fun w' hwn => by
      rw [hwires] at hwn
      by_cases hne : w' = w
      · subst hne
        simp at hwn
      · simp only [hne, ↓reduceIte] at hwn
        exact ⟨hwn, hne⟩)
    hcmd
    (fun i w' hne => by
      have hwne := wireBit_ne_of_ne hne
      have hla : agmwSlotLocAnd w' ≠ agmwSlotLocAnd w := by
        dsimp only [agmwSlotLocAnd]
        omega
      exact ⟨(hpw i w' hne).1, (hpw i w' hne).2, hbits i _ hwne.1, hbits i _ hwne.2.1,
        hbits i _ hwne.2.2.1, hbits i _ hwne.2.2.2, hands i _ hla⟩)
    (fun w' hne => by
      refine ⟨hmuls _ ?_ ?_, hmuls _ ?_ ?_⟩ <;>
        (dsimp only [agmwMulAB, agmwMulBA]
         omega))
    (fun w' r' ho => ⟨hopened ▸ ho, not_false⟩)
    (fun i w' r' _ => ⟨(hpo i).1 ▸ rfl, (hpo i).2.1 ▸ rfl, hbits i _ (not_wireBit_pad w w' r')⟩)
    (fun w' r' _ => ⟨(hpo r').2.2 ▸ rfl, hmuls _ agmwMul_ne.2.1 agmwMul_ne.2.2⟩)

/-! ### Reusable macro-step lemmas -/

private theorem sim_startWire_ok {cap : ℕ → ℕ} {κ w : ℕ} {i : Fin 2} {op : AuthGMWWireOp 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hfcap : sF.cap = cap κ) (hib : op.inBounds (cap κ) = true)
    (hnab : (sS.party i).aborted = false) (hns : (sS.party i).started w = false)
    (hdeps : ∀ u ∈ op.deps, (sS.party i).ready u = true)
    (hcmd : sF.wireCmd w i = some op) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.startWire i w op) sS) sF =
      PMF.pure (agmwSimStartWireBody i w op sS, sF) := by
  have hgd : agmwStartWireGuard (cap κ) (sS.party i) w op = true := by
    simp only [agmwStartWireGuard, hw, decide_true, hnab, hns, Bool.not_false, Bool.and_self,
      Bool.true_and, List.all_eq_true]
    exact hdeps
  simp only [agmwSimNet, Finset.notMem_empty, ↓reduceIte, hgd, agmwSimRun_bind, agmwSimRun_back,
    PMF.pure_bind, AuthGMWState.onBackdoor, hfcap, hw, agmwWireVote, hib, hcmd, decide_true,
    Bool.and_self, agmwSimRun_pure]

private theorem sim_finalizeWire_ok {cap : ℕ → ℕ} {κ w : ℕ} {v : Bool} {op : AuthGMWWireOp 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hfcap : sF.cap = cap κ) (hib : op.inBounds (cap κ) = true)
    (hfnab : sF.aborted = false) (hwn : sF.wires w = none)
    (hcmd : ∀ i, sF.wireCmd w i = some op) (hev : sF.evalWireOp w op = some v)
    (hok : ∀ i, agmwCanFinalizePure (cap κ) i (sS.party i) sS.hm w op = true) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.finalizeWire w op) sS) sF =
      PMF.pure ({ sS with party := agmwSetReady ∅ w sS.party },
        { sF with wires := fun w' => if w' = w then some v else sF.wires w' }) := by
  simp only [agmwSimNet, Finset.notMem_empty, and_self, ↓reduceIte, hok 0, hok 1, Bool.and_self,
    agmwSubmitCorruptVote, agmwSimRun_bind, agmwSimRun_pure, PMF.pure_bind, agmwSimRun_back,
    AuthGMWState.onBackdoor, hfcap, hw, hib, hfnab, Bool.not_false, hwn, Option.isNone_none,
    hcmd, implies_true, hev]

private theorem sim_startOpen_ok {cap : ℕ → ℕ} {κ w : ℕ} {i r : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hfcap : sF.cap = cap κ)
    (hnab : (sS.party i).aborted = false) (hrdy : (sS.party i).ready w = true)
    (hz : (sS.party i).zeroCommitted = true) (hns : (sS.party i).openStarted w r = false)
    (hov : sF.openVote w r i = true) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.startOpen i w r) sS) sF =
      PMF.pure ({ party := Function.update sS.party i
                    { sS.party i with openStarted := agmwUpd2 (sS.party i).openStarted w r true }
                  hm := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 },
        sF) := by
  have hgd : agmwStartOpenGuard (cap κ) (sS.party i) w r = true := by
    simp [agmwStartOpenGuard, hw, hnab, hrdy, hz, hns]
  simp only [agmwSimNet, Finset.notMem_empty, ↓reduceIte, hgd, agmwSimRun_bind, agmwSimRun_back,
    PMF.pure_bind, AuthGMWState.onBackdoor, hfcap, hw, agmwOpenVote, hov, agmwSimRun_pure]

private def linBank (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (bk : HComState) : HComState :=
  let bk1 := { bk with bits := Function.update bk.bits (agmwSlotShare w) (some false) }
  match agmwGateOpen i w op with
  | some (ids, exp) => { bk1 with opened := Function.update bk1.opened ids (some exp) }
  | none => bk1

private def linDelivBank (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (bk : HComState) : HComState :=
  match agmwGateOpen i w op with
  | some (ids, _) => { bk with openDelivered := Function.update bk.openDelivered ids true }
  | none => { bk with comDelivered := Function.update bk.comDelivered (agmwSlotShare w) true }

private theorem linBank_meta (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (bk : HComState) :
    (linBank i w op bk).cap = bk.cap ∧ (linBank i w op bk).aborted = bk.aborted ∧
      (linBank i w op bk).bits = Function.update bk.bits (agmwSlotShare w) (some false) := by
  dsimp only [linBank]
  cases agmwGateOpen i w op <;> exact ⟨rfl, rfl, rfl⟩

private theorem linDelivBank_meta (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (bk : HComState) :
    (linDelivBank i w op bk).cap = bk.cap ∧ (linDelivBank i w op bk).aborted = bk.aborted ∧
      (linDelivBank i w op bk).bits = bk.bits ∧ (linDelivBank i w op bk).opened = bk.opened := by
  dsimp only [linDelivBank]
  cases agmwGateOpen i w op <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem startLin_body_eq {c w : ℕ} {i : Fin 2} {op : AuthGMWWireOp 2} {sS : AGMWSimState}
    (hno : agmwAsAnd op = none) (hw : w < c) (hcap : (agmwBank sS.hm i).cap = 6 * c + 1)
    (hnone : (agmwBank sS.hm i).bits (agmwSlotShare w) = none) :
    agmwSimStartWireBody i w op sS =
      { party := Function.update sS.party i
          { sS.party i with
            wireCmd := Function.update (sS.party i).wireCmd w (some op)
            started := Function.update (sS.party i).started w true
            shareCommitted := Function.update (sS.party i).shareCommitted w true }
        hm := updBank sS.hm i (linBank i w op) } := by
  have hc : agmwSimCommit i (agmwSlotShare w) sS.hm = sS.hm.setBankBit i (agmwSlotShare w) false :=
    agmw_stepInput_commit_eq (hcap ▸ agmwSlotShare_lt hw) hnone
  dsimp only [agmwSimStartWireBody]
  rw [hno]
  dsimp only
  rw [hc]
  rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩
  · simp [setBankBit_eq_upd, updBank, linBank, hgo]
  · simp [setBankBit_eq_upd, setOpened_eq_upd, updBank, agmwBank, linBank, hgo]

private theorem step_delivLin {cap : ℕ → ℕ} {κ w : ℕ} {β : Type} {i : Fin 2}
    {op : AuthGMWWireOp 2} {sS : AGMWSimState} {sF : AuthGMWState 2} {bk : HComState}
    {k : AGMWRealR → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hbk : agmwBank sS.hm i = linBank i w op bk) (hnab : bk.aborted = false)
    (hk : ∀ r, RunsTo cap κ { sS with hm := updBank sS.hm i (linDelivBank i w op) } sF
      (k r) Q) :
    RunsTo cap κ sS sF (envDelivLin i w op >>= k) Q := by
  dsimp only [envDelivLin]
  rcases hgo : agmwGateOpen i w op with _ | ⟨ids, exp⟩
  · have hld : linDelivBank i w op = fun b =>
        { b with comDelivered := Function.update b.comDelivered (agmwSlotShare w) true } :=
      funext fun _ => by simp [linDelivBank, hgo]
    rw [hld] at hk
    refine step_B (back_deliverCommit ?_ ?_) hk
    · rw [hbk, (linBank_meta i w op bk).2.1, hnab]
    · rw [hbk, (linBank_meta i w op bk).2.2]
      simp
  · have hld : linDelivBank i w op = fun b =>
        { b with openDelivered := Function.update b.openDelivered ids true } :=
      funext fun _ => by simp [linDelivBank, hgo]
    rw [hld] at hk
    refine step_B (back_deliverOpen ?_ ?_) hk
    · rw [hbk, (linBank_meta i w op bk).2.1, hnab]
    · rw [hbk]
      simp [linBank, hgo]

private theorem checkPeer_lin_ok {c w : ℕ} {i : Fin 2} {op : AuthGMWWireOp 2} {hm : HComMulState}
    {bk : HComState} (hno : agmwAsAnd op = none) (hw : w < c) (hib : op.inBounds c = true)
    (hc0 : (agmwBank hm 0).cap = 6 * c + 1)
    (hbk : agmwBank hm (1 - i) = linDelivBank (1 - i) w op (linBank (1 - i) w op bk)) :
    agmwCheckPeerPure i hm w op = true := by
  dsimp only [agmwCheckPeerPure]
  rw [hno]
  dsimp only
  rcases hgo : agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩
  · exact decide_eq_true (queryCommit_ok (hc0 ▸ agmwSlotShare_lt hw)
      (by simp [hbk, linDelivBank, hgo]))
  · refine decide_eq_true (queryOpen_ok (fun id hid => hc0 ▸ ?_)
      (by simp [hbk, linDelivBank, hgo]) (by simp [hbk, linDelivBank, linBank, hgo]))
    rcases agmwGateOpen_mem hgo id hid with rfl | ⟨u, hu, rfl⟩
    · exact agmwSlotShare_lt hw
    · exact agmwSlotShare_lt ((AuthGMWWireOp.inBounds_iff_deps c op).mp hib u hu)

private theorem runs_finalizeWire {cap : ℕ → ℕ} {κ w : ℕ} {v : Bool} {op : AuthGMWWireOp 2}
    {sS : AGMWSimState} {sF sF2 : AuthGMWState 2}
    {pt : Fin 2 → AGMWPartyState} {hm : HComMulState}
    (h : HonestReady (cap κ) sS sF) (hw : w < cap κ) (hib : op.inBounds (cap κ) = true)
    (hwn : sF.wires w = none)
    (hf2c : sF2.cap = cap κ) (hf2ab : sF2.aborted = false)
    (hf2w : sF2.wires = sF.wires) (hf2o : sF2.opened = sF.opened)
    (hf2cmd : ∀ i, sF2.wireCmd w i = some op)
    (hf2ne : ∀ w' i, w' ≠ w → sF2.wireCmd w' i = sF.wireCmd w' i)
    (hf2ev : sF2.evalWireOp w op = some v)
    (hpt_meta : ∀ i, (pt i).aborted = false ∧ (pt i).zeroCommitted = true ∧
      (pt i).ready = (sS.party i).ready ∧
      (pt i).openStarted = (sS.party i).openStarted ∧
      (pt i).openSent = (sS.party i).openSent ∧
      (pt i).opened = (sS.party i).opened)
    (hpt_w : ∀ i w', w' ≠ w → (pt i).started w' = (sS.party i).started w' ∧
      (pt i).shareCommitted w' = (sS.party i).shareCommitted w')
    (hbcap : ∀ i, (agmwBank hm i).cap = 6 * cap κ + 1)
    (hcorr : hm.corrupt = ∅)
    (hbnab : ∀ i, (agmwBank hm i).aborted = false)
    (hshw : ∀ i, (agmwBank hm i).bits (agmwSlotShare w) = some false)
    (hbits : ∀ i id, ¬ WireBit w id → (agmwBank hm i).bits id = (agmwBank sS.hm i).bits id)
    (hands : ∀ i id, id ≠ agmwSlotLocAnd w →
      hm.hcomAnd.andSlots i id = sS.hm.hcomAnd.andSlots i id)
    (hmuls : ∀ m, m ≠ agmwMulAB w → m ≠ agmwMulBA w → hm.mulSlots m = sS.hm.mulSlots m)
    (hcheck : ∀ i, agmwCanFinalizePure (cap κ) i (pt i) hm w op = true) :
    RunsTo cap κ ⟨pt, hm⟩ sF2 (envN (.finalizeWire w op) >>= fun _ => pure ())
      fun _ sS' sF' =>
        HonestReady (cap κ) sS' sF' ∧
        sF'.wires = (fun w' => if w' = w then some v else sF.wires w') ∧
        sF'.opened = sF.opened := by
  refine step_N (sim_finalizeWire_ok hw hf2c hib hf2ab (hf2w ▸ hwn) hf2cmd hf2ev hcheck)
    (RunsTo.pure ⟨?_, by simp [hf2w], hf2o⟩)
  exact h.after_wire (v := v) hf2c hf2ab (by simp [hf2w]) hf2o hf2ne hbcap hcorr
    (fun i => by fin_cases i <;> simp [agmwSetReady, (hpt_meta _).1])
    hbnab
    (fun i => by fin_cases i <;> simp [agmwSetReady, (hpt_meta _).2.1])
    (fun i w' => by
      fin_cases i <;> simp [agmwSetReady, (hpt_meta _).2.2.1, Function.update_apply])
    hshw
    (fun i w' hne => by fin_cases i <;> simp [agmwSetReady, hpt_w _ w' hne])
    (fun i => by
      fin_cases i <;> simp [agmwSetReady, (hpt_meta _).2.2.2.1, (hpt_meta _).2.2.2.2.1,
        (hpt_meta _).2.2.2.2.2])
    hbits hands hmuls

private theorem runs_lin {cap : ℕ → ℕ} {κ w : ℕ} {v : Bool} {op : AuthGMWWireOp 2}
    {x0 x1 : AuthGMWInput 2} {sS : AGMWSimState} {sF : AuthGMWState 2}
    (h : HonestReady (cap κ) sS sF) (hw : w < cap κ) (hno : agmwAsAnd op = none)
    (hib : op.inBounds (cap κ) = true) (hwn : sF.wires w = none)
    (hdeps : ∀ u ∈ op.deps, (sF.wires u).isSome = true)
    (hx : let sF2 := ((sF.onInput 0 x0).2.onInput 1 x1).2
      sF2.cap = cap κ ∧ sF2.aborted = false ∧ sF2.wires = sF.wires ∧ sF2.opened = sF.opened ∧
      (∀ i, sF2.wireCmd w i = some op) ∧ (∀ w' i, w' ≠ w → sF2.wireCmd w' i = sF.wireCmd w' i) ∧
      sF2.evalWireOp w op = some v) :
    RunsTo cap κ sS sF (envLin w op x0 x1) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧
      sF'.wires = (fun w' => if w' = w then some v else sF.wires w') ∧
      sF'.opened = sF.opened := by
  obtain ⟨hfw, _, _⟩ := h.fresh_wire w hwn
  obtain ⟨_, hs0, _, bS0, _⟩ := hfw 0
  obtain ⟨_, hs1, _, bS1, _⟩ := hfw 1
  rcases hx with ⟨hf2c, hf2ab, hf2w, hf2o, hf2cmd, hf2ne, hf2ev⟩
  refine step_P' (step_P' ?_)
  have hd : ∀ i u, u ∈ op.deps → (sS.party i).ready u = true :=
    fun i u hu => (h.ready_eq i u).trans (hdeps u hu)
  have hS0 := startLin_body_eq (i := 0) hno hw (h.b_cap 0) bS0
  refine step_N ((sim_startWire_ok hw hf2c hib (h.p_nab 0) hs0 (hd 0)
    (hf2cmd 0)).trans (by rw [hS0])) ?_
  refine step_N ((sim_startWire_ok hw hf2c hib (by simp [h.p_nab 1])
    (by simp [hs1]) (fun u hu => by simp [hd 1 u hu]) (hf2cmd 1)).trans (by
      rw [startLin_body_eq (i := 1) hno hw
        (by
          rw [bank_updBank_ne _ (by decide)]
          exact h.b_cap 1)
        (by
          rw [bank_updBank_ne _ (by decide)]
          exact bS1)])) ?_
  refine step_delivLin (bk := agmwBank sS.hm 0)
    (by rw [bank_updBank_ne _ (by decide), bank_updBank_self]) (h.b_nab 0) fun _ => ?_
  refine step_delivLin (bk := agmwBank sS.hm 1)
    (by
      dsimp only
      rw [bank_updBank_ne _ (by decide), bank_updBank_self, bank_updBank_ne _ (by decide)])
    (h.b_nab 1) fun _ => ?_
  let hm4 := updBank (updBank (updBank (updBank sS.hm 0 (linBank 0 w op)) 1 (linBank 1 w op))
    0 (linDelivBank 0 w op)) 1 (linDelivBank 1 w op)
  have hbk4 : ∀ k, agmwBank hm4 k = linDelivBank k w op (linBank k w op (agmwBank sS.hm k)) :=
    fun k => by fin_cases k <;> simp [hm4, bank_updBank_ne, bank_updBank_self]
  have hc4 : ∀ k, (agmwBank hm4 k).cap = 6 * cap κ + 1 := fun k => by
    rw [hbk4, (linDelivBank_meta ..).1, (linBank_meta ..).1, h.b_cap]
  have hnr : ∀ k, (sS.party k).ready w = false := fun k => by
    rw [h.ready_eq, hwn]
    rfl
  refine runs_finalizeWire h hw hib hwn hf2c hf2ab hf2w hf2o hf2cmd hf2ne hf2ev
    (fun i => by fin_cases i <;> simp [h.p_nab, (h.zero _).1])
    (fun i w' hne => by fin_cases i <;> simp [hne])
    hc4 h.corrupt
    (fun i => by rw [hbk4, (linDelivBank_meta ..).2.1, (linBank_meta ..).2.1, h.b_nab])
    (fun i => by
      rw [hbk4, (linDelivBank_meta ..).2.2.1, (linBank_meta ..).2.2]
      simp)
    (fun i id hid => by
      have hne : id ≠ agmwSlotShare w := fun e => hid (Or.inl e)
      rw [hbk4, (linDelivBank_meta ..).2.2.1, (linBank_meta ..).2.2, Function.update_of_ne hne])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun i => by
      dsimp only [agmwCanFinalizePure]
      rw [ite_eq_left (by fin_cases i <;> simp [agmwFinalizeGuard, hw, h.p_nab, hnr])]
      exact checkPeer_lin_ok hno hw hib (hc4 0) (hbk4 (1 - i))

private theorem runs_lin_input {cap : ℕ → ℕ} {κ w : ℕ} {owner : Fin 2} {b0 b1 : Bool}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (hwn : sF.wires w = none) :
    RunsTo cap κ sS sF
      (envLin w (.input owner) (.commitInput w owner b0) (.commitInput w owner b1))
      fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧
      sF'.wires = (fun w' => if w' = w then some (if owner = 0 then b0 else b1) else sF.wires w') ∧
      sF'.opened = sF.opened := by
  have hc0 := ((h.fresh_wire w hwn).1 0).1
  have hc1 := ((h.fresh_wire w hwn).1 1).1
  refine runs_lin h hw rfl rfl hwn (by simp [AuthGMWWireOp.deps]) ?_
  fin_cases owner <;>
    · simp only [AuthGMWState.onInput, h.f_cap, hw, hc0, hc1, Option.isNone_none, and_self,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false, h.f_nab, true_and]
      exact ⟨fun i => by fin_cases i <;> simp, fun w' i hne => by simp [hne],
        by simp [AuthGMWState.evalWireOp]⟩

private theorem runs_lin_gate {cap : ℕ → ℕ} {κ w : ℕ} {v : Bool} {g : AuthGMWGateOp}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (hno : agmwAsAnd (.gate g) = none) (hib : g.inBounds (cap κ) = true)
    (hwn : sF.wires w = none) (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 2) g).deps,
      (sF.wires u).isSome = true)
    (hev : sF.evalWireOp w (.gate g) = some v) :
    RunsTo cap κ sS sF (envLin w (.gate g) (.gate w g) (.gate w g)) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧
      sF'.wires = (fun w' => if w' = w then some v else sF.wires w') ∧
      sF'.opened = sF.opened := by
  have hc0 := ((h.fresh_wire w hwn).1 0).1
  have hc1 := ((h.fresh_wire w hwn).1 1).1
  refine runs_lin h hw hno hib hwn hdeps ?_
  simp only [AuthGMWState.onInput, h.f_cap, hw, hib, hc0, hc1, Option.isNone_none, and_self,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false, h.f_nab, true_and]
  refine ⟨fun i => by fin_cases i <;> simp, fun w' i hne => by simp [hne], ?_⟩
  cases g <;> simpa [AuthGMWState.evalWireOp] using hev

private def andStartHM (w w₁ w₂ : ℕ) (i : Fin 2) (hm : HComMulState) : HComMulState :=
  let hm1 := hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 := { hm1 with
    hcomAnd := hm1.hcomAnd.setAnd i (agmwSlotLocAnd w)
      (.pending (agmwSlotShare w₁) (agmwSlotShare w₂)) }
  let slAB := hm.mulSlots (agmwMulAB w)
  let slBA := hm.mulSlots (agmwMulBA w)
  (hm2.setMul (agmwMulAB w)
    { slAB with req := Function.update slAB.req i (some (agmwSpecAB w w₁ w₂)) }).setMul
    (agmwMulBA w)
    { slBA with req := Function.update slBA.req i (some (agmwSpecBA w w₁ w₂)) }

private theorem startAnd_body_eq {c w w₁ w₂ : ℕ} {i : Fin 2} {sS : AGMWSimState}
    (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c)
    (hc0 : (agmwBank sS.hm 0).cap = 6 * c + 1) (hci : (agmwBank sS.hm i).cap = 6 * c + 1)
    (hloc : (agmwBank sS.hm i).bits (agmwSlotLocAnd w) = none)
    (hand : sS.hm.hcomAnd.andSlots i (agmwSlotLocAnd w) = .idle)
    (hrAB : (sS.hm.mulSlots (agmwMulAB w)).req i = none)
    (hrBA : (sS.hm.mulSlots (agmwMulBA w)).req i = none) :
    agmwSimStartWireBody i w (.gate (.and w₁ w₂)) sS =
      { party := Function.update sS.party i
          { sS.party i with
            wireCmd := Function.update (sS.party i).wireCmd w (some (.gate (.and w₁ w₂)))
            started := Function.update (sS.party i).started w true }
        hm := andStartHM w w₁ w₂ i sS.hm } := by
  have h1 : agmwSimCommit i (agmwSlotLocAnd w) sS.hm =
      sS.hm.setBankBit i (agmwSlotLocAnd w) false :=
    agmw_stepInput_commit_eq (hci ▸ agmwSlotLocAnd_lt hw) hloc
  have hne : agmwMulBA w ≠ agmwMulAB w := (@agmwMul_ne w w 0).1
  dsimp only [agmwSimStartWireBody, agmwAsAnd, andStartHM]
  rw [h1]
  let hm1 := sS.hm.setBankBit i (agmwSlotLocAnd w) false
  let hm2 : HComMulState :=
    { hm1 with
      hcomAnd := hm1.hcomAnd.setAnd i (agmwSlotLocAnd w)
        (.pending (agmwSlotShare w₁) (agmwSlotShare w₂)) }
  have h2 : agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1 =
      hm2 := by simp [agmwSimProveAnd, hm1, hm2, HComMulState.setBankBit, hand]
  rw [show agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w)
      (sS.hm.setBankBit i (agmwSlotLocAnd w) false) = hm2 from h2]
  have hcap2 : hm2.cap = 6 * c + 1 := by
    fin_cases i <;> simp [hm2, hm1, HComMulState.cap, HComAndState.setAnd, HComMulState.setBankBit,
      ← hc0, agmwBank]
  let hm3 := hm2.setMul (agmwMulAB w)
    { hm2.mulSlots (agmwMulAB w) with
      req := Function.update (hm2.mulSlots (agmwMulAB w)).req i (some (agmwSpecAB w w₁ w₂)) }
  have hcap3 : hm3.cap = 6 * c + 1 := hcap2
  rw [agmw_stepInput_reqMul_eq (hm := hm2) (hcap2 ▸ agmwMulAB_lt hw)
    (hcap2 ▸ agmwSpecAB_inBounds hw h₁ h₂) hrAB]
  rw [agmw_stepInput_reqMul_eq (hm := hm3) (hcap3 ▸ agmwMulBA_lt hw)
    (hcap3 ▸ agmwSpecBA_inBounds hw h₁ h₂)
    (by simp [hm3, hm2, hm1, HComMulState.setMul, hne, HComMulState.setBankBit, hrBA])]
  simp [hm3, hm2, hm1, HComMulState.setMul, hne, HComMulState.setBankBit]

private def andFinBank (w : ℕ) (bk : HComState) : HComState :=
  { bk with
    bits := Function.update bk.bits (agmwSlotShare w) (some false)
    opened := Function.update bk.opened (agmwLinAnd w) (some false) }

private theorem sim_finishAnd_ok {cap : ℕ → ℕ} {κ w w₁ w₂ : ℕ} {i : Fin 2}
    {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hc0 : (agmwBank sS.hm 0).cap = 6 * cap κ + 1)
    (hci : (agmwBank sS.hm i).cap = 6 * cap κ + 1)
    (hnab : (sS.party i).aborted = false) (hst : (sS.party i).started w = true)
    (hnsc : (sS.party i).shareCommitted w = false)
    (hcmd : (sS.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hsh : (agmwBank sS.hm i).bits (agmwSlotShare w) = none)
    (hmAB : sS.hm.mulSlots (agmwMulAB w) = mulDone (agmwSpecAB w w₁ w₂))
    (hmBA : sS.hm.mulSlots (agmwMulBA w) = mulDone (agmwSpecBA w w₁ w₂)) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.finishAndShare i w) sS) sF =
      PMF.pure ({ party := Function.update sS.party i
                    { sS.party i with
                      shareCommitted := Function.update (sS.party i).shareCommitted w true }
                  hm := updBank sS.hm i (andFinBank w) }, sF) := by
  have hgd : agmwFinishAndGuard (cap κ) (sS.party i) w = true := by
    simp [agmwFinishAndGuard, hw, hnab, hst, hnsc]
  have q1 := queryMul_ok (i := i) (u := false) (v := false) (hc0 ▸ agmwMulAB_lt hw)
    (by simp [hmAB, mulDone]) (by simp [hmAB, mulDone])
  have q2 := queryMul_ok (i := i) (u := false) (v := false) (hc0 ▸ agmwMulBA_lt hw)
    (by simp [hmBA, mulDone]) (by simp [hmBA, mulDone])
  have hcom : agmwSimCommit i (agmwSlotShare w) sS.hm =
      sS.hm.setBankBit i (agmwSlotShare w) false :=
    agmw_stepInput_commit_eq (hci ▸ agmwSlotShare_lt hw) hsh
  simp only [agmwSimNet, Finset.notMem_empty, ↓reduceIte, hgd, hcmd, q1, q2, hcom,
    agmwSimRun_pure, setBankBit_eq_upd, setOpened_eq_upd, updBank, agmwBank,
    Function.update_self, Function.update_idem, andFinBank]

private theorem agmwLinAnd_lt {c w : ℕ} (hw : w < c) :
    ∀ id ∈ agmwLinAnd w, id < 6 * c + 1 := by
  intro id hid
  simp only [agmwLinAnd, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl | rfl | rfl
  · exact agmwSlotShare_lt hw
  · exact agmwSlotLocAnd_lt hw
  · exact agmwSlotMulAB_lt hw
  · exact agmwSlotMulBA_lt hw

private theorem step_startAnd_ok {cap : ℕ → ℕ} {κ w w₁ w₂ : ℕ} {β : Type} {i : Fin 2}
    {pt : Fin 2 → AGMWPartyState} {hm : HComMulState} {sF : AuthGMWState 2}
    {k : AGMWRealR → ProbOracleComp EnvSpec β} {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hw : w < cap κ) (h₁ : w₁ < cap κ) (h₂ : w₂ < cap κ) (hfcap : sF.cap = cap κ)
    (hib : (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).inBounds (cap κ) = true)
    (hnab : (pt i).aborted = false) (hns : (pt i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).deps, (pt i).ready u = true)
    (hcmd : sF.wireCmd w i = some (.gate (.and w₁ w₂)))
    (hc0 : (agmwBank hm 0).cap = 6 * cap κ + 1) (hci : (agmwBank hm i).cap = 6 * cap κ + 1)
    (hloc : (agmwBank hm i).bits (agmwSlotLocAnd w) = none)
    (hand : hm.hcomAnd.andSlots i (agmwSlotLocAnd w) = .idle)
    (hrAB : (hm.mulSlots (agmwMulAB w)).req i = none)
    (hrBA : (hm.mulSlots (agmwMulBA w)).req i = none)
    (hk : RunsTo cap κ
      ⟨Function.update pt i
          { pt i with
            wireCmd := Function.update (pt i).wireCmd w (some (.gate (.and w₁ w₂)))
            started := Function.update (pt i).started w true },
        andStartHM w w₁ w₂ i hm⟩ sF (k (.inr (.inl .ack))) Q) :
    RunsTo cap κ ⟨pt, hm⟩ sF (envN (.startWire i w (.gate (.and w₁ w₂))) >>= k) Q :=
  step_N ((sim_startWire_ok hw hfcap hib hnab hns hdeps hcmd).trans
    (by rw [startAnd_body_eq hw h₁ h₂ hc0 hci hloc hand hrAB hrBA])) hk

private theorem runs_and_finish {cap : ℕ → ℕ} {κ w w₁ w₂ : ℕ} {v₁ v₂ : Bool}
    {sS : AGMWSimState} {sF sF2 : AuthGMWState 2} {ptS : Fin 2 → AGMWPartyState}
    {hmBA : HComMulState} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (h₁ : w₁ < cap κ) (h₂ : w₂ < cap κ) (hwn : sF.wires w = none)
    (hf2 : sF2 = { sF with
      wireCmd := fun w' j =>
        if w' = w then some (.gate (.and w₁ w₂)) else sF.wireCmd w' j })
    (hv₁ : sF.wires w₁ = some v₁) (hv₂ : sF.wires w₂ = some v₂)
    (hpt : ∀ i, ptS i = { sS.party i with
      wireCmd := Function.update (sS.party i).wireCmd w (some (.gate (.and w₁ w₂)))
      started := Function.update (sS.party i).started w true })
    (hsc : ∀ i, (sS.party i).shareCommitted w = false)
    (hcBA : ∀ k, (agmwBank hmBA k).cap = 6 * cap κ + 1)
    (hnBA : ∀ k, (agmwBank hmBA k).aborted = false)
    (hcorr : hmBA.corrupt = ∅)
    (hsh : ∀ k, (agmwBank hmBA k).bits (agmwSlotShare w) = none)
    (hbits : ∀ k id, ¬ WireBit w id → (agmwBank hmBA k).bits id = (agmwBank sS.hm k).bits id)
    (handV : ∀ k, hmBA.hcomAnd.andSlots k (agmwSlotLocAnd w) =
      .verified (agmwSlotShare w₁) (agmwSlotShare w₂))
    (hands : ∀ k id, id ≠ agmwSlotLocAnd w →
      hmBA.hcomAnd.andSlots k id = sS.hm.hcomAnd.andSlots k id)
    (hmAB : hmBA.mulSlots (agmwMulAB w) = mulDone (agmwSpecAB w w₁ w₂))
    (hmBA' : hmBA.mulSlots (agmwMulBA w) = mulDone (agmwSpecBA w w₁ w₂))
    (hmuls : ∀ m, m ≠ agmwMulAB w → m ≠ agmwMulBA w → hmBA.mulSlots m = sS.hm.mulSlots m) :
    RunsTo cap κ ⟨ptS, hmBA⟩ sF2
      (do
        let _ ← envN (.finishAndShare 0 w)
        let _ ← envN (.finishAndShare 1 w)
        let _ ← envB (.hcomAnd (.hcom ⟨0, .deliverOpen (agmwLinAnd w)⟩))
        let _ ← envB (.hcomAnd (.hcom ⟨1, .deliverOpen (agmwLinAnd w)⟩))
        let _ ← envN (.finalizeWire w (.gate (.and w₁ w₂)))
        pure ())
      (fun _ sS' sF' =>
        HonestReady (cap κ) sS' sF' ∧
        sF'.wires = (fun w' => if w' = w then some (v₁ && v₂) else sF.wires w') ∧
        sF'.opened = sF.opened) := by
  subst hf2
  let ptF0 := Function.update ptS 0
    { ptS 0 with shareCommitted := Function.update (ptS 0).shareCommitted w true }
  let ptF := Function.update ptF0 1
    { ptF0 1 with shareCommitted := Function.update (ptF0 1).shareCommitted w true }
  let hmF0 := updBank hmBA 0 (andFinBank w)
  let hmF1 := updBank hmF0 1 (andFinBank w)
  let delO : HComState → HComState :=
    fun bk => { bk with openDelivered := Function.update bk.openDelivered (agmwLinAnd w) true }
  let hmF2 := updBank hmF1 0 delO
  let hmF := updBank hmF2 1 delO
  refine step_N (sS' := ⟨ptF0, hmF0⟩) (sim_finishAnd_ok (w₁ := w₁) (w₂ := w₂) hw
    (hcBA 0) (hcBA 0) (by simp [hpt, h.p_nab 0]) (by simp [hpt])
    (by simp [hpt, hsc 0]) (by simp [hpt]) (hsh 0) hmAB hmBA') ?_
  refine step_N (sS' := ⟨ptF, hmF1⟩) (sim_finishAnd_ok (w₁ := w₁) (w₂ := w₂) hw
    (by simp [hmF0, bank_updBank_self, andFinBank, hcBA 0])
    (by simp [hmF0, bank_updBank_ne, hcBA 1])
    (by simp [ptF0, hpt, h.p_nab 1]) (by simp [ptF0, hpt])
    (by simp [ptF0, hpt, hsc 1]) (by simp [ptF0, hpt])
    (by simp [hmF0, bank_updBank_ne, hsh 1]) hmAB hmBA') ?_
  refine step_B (hm' := hmF2) (back_deliverOpen
    (by simp [hmF1, hmF0, bank_updBank_ne, bank_updBank_self, andFinBank, hnBA 0])
    (by simp [hmF1, hmF0, bank_updBank_ne, bank_updBank_self, andFinBank])) fun _ => ?_
  refine step_B (hm' := hmF) (back_deliverOpen
    (by simp [hmF2, hmF1, hmF0, bank_updBank_ne, bank_updBank_self, andFinBank, hnBA 1])
    (by simp [hmF2, hmF1, bank_updBank_ne, bank_updBank_self, andFinBank])) fun _ => ?_
  have hbkF : ∀ k, agmwBank hmF k = delO (andFinBank w (agmwBank hmBA k)) := fun k => by
    fin_cases k <;> simp [hmF, hmF2, hmF1, hmF0, bank_updBank_ne, bank_updBank_self]
  have hcF : ∀ k, (agmwBank hmF k).cap = 6 * cap κ + 1 := fun k => by
    rw [hbkF]
    exact hcBA k
  have hnr : ∀ k, (sS.party k).ready w = false := fun k => by
    rw [h.ready_eq, hwn]
    rfl
  refine runs_finalizeWire h hw
    (by simp [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, h₁, h₂]) hwn
    h.f_cap h.f_nab rfl rfl (fun _ => by simp) (fun _ _ hne => by simp [hne])
    (by simp [AuthGMWState.evalWireOp, hv₁, hv₂])
    (fun i => by fin_cases i <;> simp [ptF, ptF0, hpt, h.p_nab, (h.zero _).1])
    (fun i w' hne => by fin_cases i <;> simp [ptF, ptF0, hpt, hne])
    hcF hcorr
    (fun i => by
      rw [hbkF]
      exact hnBA i)
    (fun i => by simp [hbkF, delO, andFinBank])
    (fun i id hid => by
      have n1 : id ≠ agmwSlotShare w := fun e => hid (Or.inl e)
      simp [hbkF, delO, andFinBank, n1, hbits i id hid])
    hands hmuls fun i => by
      dsimp only [agmwCanFinalizePure]
      rw [ite_eq_left (by fin_cases i <;>
        simp [agmwFinalizeGuard, ptF, ptF0, hpt, hw, h.p_nab, hnr])]
      simp only [agmwCheckPeerPure, agmwAsAnd, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨queryAnd_ok (hcF 0 ▸ agmwSlotShare_lt h₁) (hcF 0 ▸ agmwSlotShare_lt h₂)
          (hcF 0 ▸ agmwSlotLocAnd_lt hw) (handV (1 - i)),
        queryOpen_ok (hcF 0 ▸ agmwLinAnd_lt hw)
          (by simp [hbkF, delO]) (by simp [hbkF, delO, andFinBank])⟩

private def andState2 (sF : AuthGMWState 2) (w w₁ w₂ : ℕ) : AuthGMWState 2 :=
  { sF with wireCmd := fun w' j => if w' = w then some (.gate (.and w₁ w₂)) else sF.wireCmd w' j }

private def andStartPair (w w₁ w₂ : ℕ) (hm : HComMulState) : HComMulState :=
  andStartHM w w₁ w₂ 1 (andStartHM w w₁ w₂ 0 hm)

private def andMidHM (w w₁ w₂ : ℕ) (hm : HComMulState) : HComMulState :=
  let hmS := andStartPair w w₁ w₂ hm
  let hmD0 : HComMulState :=
    { hmS with
      hcomAnd := hmS.hcomAnd.setAnd 0 (agmwSlotLocAnd w)
        (.verified (agmwSlotShare w₁) (agmwSlotShare w₂)) }
  { hmD0 with
    hcomAnd := hmD0.hcomAnd.setAnd 1 (agmwSlotLocAnd w)
      (.verified (agmwSlotShare w₁) (agmwSlotShare w₂)) }

private def andMidParty (pt : Fin 2 → AGMWPartyState) (w w₁ w₂ : ℕ) : Fin 2 → AGMWPartyState :=
  let pt0 := Function.update pt 0
    { pt 0 with
      wireCmd := Function.update (pt 0).wireCmd w (some (.gate (.and w₁ w₂)))
      started := Function.update (pt 0).started w true }
  Function.update pt0 1
    { pt0 1 with
      wireCmd := Function.update (pt0 1).wireCmd w (some (.gate (.and w₁ w₂)))
      started := Function.update (pt0 1).started w true }

private theorem runs_and_start {cap : ℕ → ℕ} {κ w w₁ w₂ : ℕ} {v₁ v₂ : Bool}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (h₁ : w₁ < cap κ) (h₂ : w₂ < cap κ) (hwn : sF.wires w = none)
    (hv₁ : sF.wires w₁ = some v₁) (hv₂ : sF.wires w₂ = some v₂)
    (hcont : RunsTo cap κ ⟨andMidParty sS.party w w₁ w₂, andMidHM w w₁ w₂ sS.hm⟩
      (andState2 sF w w₁ w₂)
      (do
        let _ ← envMul (agmwMulAB w)
        let _ ← envMul (agmwMulBA w)
        let _ ← envN (.finishAndShare 0 w)
        let _ ← envN (.finishAndShare 1 w)
        let _ ← envB (.hcomAnd (.hcom ⟨0, .deliverOpen (agmwLinAnd w)⟩))
        let _ ← envB (.hcomAnd (.hcom ⟨1, .deliverOpen (agmwLinAnd w)⟩))
        let _ ← envN (.finalizeWire w (.gate (.and w₁ w₂)))
        pure ())
      (fun _ sS' sF' =>
        HonestReady (cap κ) sS' sF' ∧
        sF'.wires = (fun w' => if w' = w then some (v₁ && v₂) else sF.wires w') ∧
        sF'.opened = sF.opened)) :
    RunsTo cap κ sS sF (envAnd w w₁ w₂) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧
      sF'.wires = (fun w' => if w' = w then some (v₁ && v₂) else sF.wires w') ∧
      sF'.opened = sF.opened := by
  obtain ⟨hfw, hmAB0, hmBA0⟩ := h.fresh_wire w hwn
  obtain ⟨hc0, hs0, _, _, bL0, _, _, ha0⟩ := hfw 0
  obtain ⟨hc1, hs1, _, _, bL1, _, _, ha1⟩ := hfw 1
  have hneM : agmwMulBA w ≠ agmwMulAB w := (@agmwMul_ne w w 0).1
  have hib : (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).inBounds (cap κ) = true := by
    simp [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, h₁, h₂]
  have hrdy : ∀ i u b, sF.wires u = some b → (sS.party i).ready u = true := fun i u _ hu => by
    rw [h.ready_eq, hu]
    rfl
  refine step_P' (step_P (sF' := andState2 sF w w₁ w₂) (r := none) ?_ ?_)
  · simp only [AuthGMWState.onInput, h.f_cap, hw, AuthGMWGateOp.inBounds, h₁, h₂, and_self,
      decide_true, hc0, hc1, Option.isNone_none, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, and_false, Prod.mk.injEq, true_and, andState2]
    congr 1
    funext w' j
    fin_cases j <;> by_cases hw' : w' = w <;> simp [hw']
  let hmS0 := andStartHM w w₁ w₂ 0 sS.hm
  let hmS := andStartPair w w₁ w₂ sS.hm
  have hbkS : ∀ k, agmwBank hmS k =
      { agmwBank sS.hm k with
        bits := Function.update (agmwBank sS.hm k).bits (agmwSlotLocAnd w) (some false) } :=
    bank_setBit_both sS.hm (agmwSlotLocAnd w)
  have hbkS0 : ∀ k, agmwBank hmS0 k =
      agmwBank (sS.hm.setBankBit 0 (agmwSlotLocAnd w) false) k := fun _ => rfl
  refine step_startAnd_ok hw h₁ h₂ h.f_cap hib (h.p_nab 0) hs0
    (by simp [AuthGMWWireOp.deps, hrdy 0 _ _ hv₁, hrdy 0 _ _ hv₂])
    (by simp [andState2]) (h.b_cap 0) (h.b_cap 0) bL0 ha0 (by simp [hmAB0]) (by simp [hmBA0]) ?_
  refine step_startAnd_ok hw h₁ h₂ h.f_cap hib (by simp [h.p_nab 1]) (by simp [hs1])
    (by simp [AuthGMWWireOp.deps, hrdy 1 _ _ hv₁, hrdy 1 _ _ hv₂]) (by simp [andState2])
    (by
      rw [hbkS0, setBankBit_eq_upd, bank_updBank_self]
      exact h.b_cap 0)
    (by
      rw [hbkS0, setBankBit_eq_upd, bank_updBank_ne _ (by decide)]
      exact h.b_cap 1)
    (by
      rw [hbkS0, setBankBit_eq_upd, bank_updBank_ne _ (by decide)]
      exact bL1)
    (by simpa [hmS0, andStartHM, HComMulState.setMul, HComAndState.setAnd,
      HComMulState.setBankBit] using ha1)
    (by simp [andStartHM, HComMulState.setMul, hneM.symm, hmAB0])
    (by simp [andStartHM, HComMulState.setMul, hmBA0]) ?_
  let hmD0 : HComMulState :=
    { hmS with
      hcomAnd := hmS.hcomAnd.setAnd 0 (agmwSlotLocAnd w)
        (.verified (agmwSlotShare w₁) (agmwSlotShare w₂)) }
  refine step_B (hm' := hmD0) (back_deliverAnd
    (by
      change (agmwBank hmS 0).aborted = false
      rw [hbkS]
      exact h.b_nab 0)
    (by simp [andStartHM, HComMulState.setMul, HComAndState.setAnd,
      HComMulState.setBankBit])) fun _ => ?_
  refine step_B (hm' := andMidHM w w₁ w₂ sS.hm) (back_deliverAnd
    (by
      change (agmwBank hmS 1).aborted = false
      rw [hbkS]
      exact h.b_nab 1)
    (by simp [hmD0, hmS, andStartPair, andStartHM, HComMulState.setMul, HComAndState.setAnd,
      HComMulState.setBankBit])) fun _ => hcont

private theorem andMidHM_andSlots_self {w w₁ w₂ : ℕ} {hm : HComMulState} (k : Fin 2) :
    (andMidHM w w₁ w₂ hm).hcomAnd.andSlots k (agmwSlotLocAnd w) =
      .verified (agmwSlotShare w₁) (agmwSlotShare w₂) := by
  fin_cases k <;> simp [andMidHM, HComAndState.setAnd]

private theorem andMidHM_andSlots_ne {w w₁ w₂ id : ℕ} {hm : HComMulState}
    (hid : id ≠ agmwSlotLocAnd w) (k : Fin 2) :
    (andMidHM w w₁ w₂ hm).hcomAnd.andSlots k id = hm.hcomAnd.andSlots k id := by
  fin_cases k <;> simp [andMidHM, andStartPair, andStartHM, HComMulState.setMul,
    HComAndState.setAnd, HComMulState.setBankBit, hid]

private theorem andMidHM_mulSlots_AB {w w₁ w₂ : ℕ} {hm : HComMulState} :
    (andMidHM w w₁ w₂ hm).mulSlots (agmwMulAB w) =
      { hm.mulSlots (agmwMulAB w) with req := fun _ => some (agmwSpecAB w w₁ w₂) } := by
  have hne : agmwMulBA w ≠ agmwMulAB w := (@agmwMul_ne w w 0).1
  simp [andMidHM, andStartPair, andStartHM, HComMulState.setMul, HComMulState.setBankBit, hne.symm,
    upd_both_fin2]

private theorem andMidHM_mulSlots_BA {w w₁ w₂ : ℕ} {hm : HComMulState} :
    (andMidHM w w₁ w₂ hm).mulSlots (agmwMulBA w) =
      { hm.mulSlots (agmwMulBA w) with req := fun _ => some (agmwSpecBA w w₁ w₂) } := by
  simp [andMidHM, andStartPair, andStartHM, HComMulState.setMul, HComMulState.setBankBit,
    upd_both_fin2]

private theorem andMidHM_mulSlots_ne {w w₁ w₂ m : ℕ} {hm : HComMulState}
    (n1 : m ≠ agmwMulAB w) (n2 : m ≠ agmwMulBA w) :
    (andMidHM w w₁ w₂ hm).mulSlots m = hm.mulSlots m := by
  simp [andMidHM, andStartPair, andStartHM, HComMulState.setMul, HComMulState.setBankBit, n1, n2]

private theorem bank_andMidHM {w w₁ w₂ : ℕ} {hm : HComMulState} (k : Fin 2) :
    agmwBank (andMidHM w w₁ w₂ hm) k =
      { agmwBank hm k with
        bits := Function.update (agmwBank hm k).bits (agmwSlotLocAnd w) (some false) } :=
  bank_setBit_both hm (agmwSlotLocAnd w) k

private theorem andMidHM_corrupt (w w₁ w₂ : ℕ) (hm : HComMulState) :
    (andMidHM w w₁ w₂ hm).corrupt = hm.corrupt := rfl

private theorem runs_and {cap : ℕ → ℕ} {κ w w₁ w₂ : ℕ} {v₁ v₂ : Bool}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (h₁ : w₁ < cap κ) (h₂ : w₂ < cap κ) (hwn : sF.wires w = none)
    (hv₁ : sF.wires w₁ = some v₁) (hv₂ : sF.wires w₂ = some v₂) :
    RunsTo cap κ sS sF (envAnd w w₁ w₂) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧
      sF'.wires = (fun w' => if w' = w then some (v₁ && v₂) else sF.wires w') ∧
      sF'.opened = sF.opened := by
  refine runs_and_start h hw h₁ h₂ hwn hv₁ hv₂ ?_
  obtain ⟨hfw, hmAB0, hmBA0⟩ := h.fresh_wire w hwn
  obtain ⟨_, _, hsc0, bS0, _, bAB0, bBA0, _⟩ := hfw 0
  obtain ⟨_, _, hsc1, bS1, _, bAB1, bBA1, _⟩ := hfw 1
  have hneM : agmwMulBA w ≠ agmwMulAB w := (@agmwMul_ne w w 0).1
  have hbt (u b) (hu : sF.wires u = some b) (i : Fin 2) :
      (agmwBank sS.hm i).bits (agmwSlotShare u) = some false := h.ready_bit i u (by simp [hu])
  let hmAB := setMulDone (agmwMulAB w) (agmwSpecAB w w₁ w₂) (andMidHM w w₁ w₂ sS.hm)
  have hbkAB : ∀ k, agmwBank hmAB k = { agmwBank (andMidHM w w₁ w₂ sS.hm) k with
      bits := Function.update (agmwBank (andMidHM w w₁ w₂ sS.hm) k).bits
        (agmwSlotMulAB w) (some false) } :=
    bank_setMulDone rfl
  refine RunsTo.bind (runs_mul (sp := agmwSpecAB w w₁ w₂)
    (bank_andMidHM 0 ▸ h.b_cap 0 ▸ agmwMulAB_lt hw)
    ((andMidHM_corrupt w w₁ w₂ sS.hm).trans h.corrupt)
    (by simp [andMidHM_mulSlots_AB, hmAB0])
    (by simp [bank_andMidHM, agmwSpecAB, (agmwSlotShare_ne_andMul w₁ w).1, hbt w₁ v₁ hv₁])
    (by simp [bank_andMidHM, agmwSpecAB, (agmwSlotShare_ne_andMul w₂ w).1, hbt w₂ v₂ hv₂])
    (by simp [bank_andMidHM, agmwSpecAB, (agmwSlotLocAnd_ne_mul w).1, bAB0])
    (by simp [bank_andMidHM, agmwSpecAB, (agmwSlotLocAnd_ne_mul w).1, bAB1])) ?_
  rintro _ sSAB _ ⟨hsAB, rfl⟩
  rw [show sSAB = ⟨andMidParty sS.party w w₁ w₂, hmAB⟩ from hsAB]
  let hmBA := setMulDone (agmwMulBA w) (agmwSpecBA w w₁ w₂) hmAB
  have hbkBA : ∀ k, agmwBank hmBA k = { agmwBank hmAB k with
      bits := Function.update (agmwBank hmAB k).bits (agmwSlotMulBA w) (some false) } :=
    bank_setMulDone rfl
  refine RunsTo.bind (runs_mul (sp := agmwSpecBA w w₁ w₂)
    (hbkAB 0 ▸ bank_andMidHM 0 ▸ h.b_cap 0 ▸ agmwMulBA_lt hw)
    ((setMulDone_corrupt ..).trans ((andMidHM_corrupt w w₁ w₂ sS.hm).trans h.corrupt))
    (by simp [hmAB, mulSlots_setMulDone, hneM, andMidHM_mulSlots_BA, hmBA0])
    (by simp [hbkAB, bank_andMidHM, agmwSpecBA, (agmwSlotShare_ne_andMul w₂ w).1,
      (agmwSlotShare_ne_andMul w₂ w).2.1, hbt w₂ v₂ hv₂])
    (by simp [hbkAB, bank_andMidHM, agmwSpecBA, (agmwSlotShare_ne_andMul w₁ w).1,
      (agmwSlotShare_ne_andMul w₁ w).2.1, hbt w₁ v₁ hv₁])
    (by simp [hbkAB, bank_andMidHM, agmwSpecBA, (agmwSlotLocAnd_ne_mul w).2.1,
      (agmwSlotLocAnd_ne_mul w).2.2, bBA0])
    (by simp [hbkAB, bank_andMidHM, agmwSpecBA, (agmwSlotLocAnd_ne_mul w).2.1,
      (agmwSlotLocAnd_ne_mul w).2.2, bBA1])) ?_
  rintro _ sSBA _ ⟨hsBA, rfl⟩
  rw [show sSBA = ⟨andMidParty sS.party w w₁ w₂, hmBA⟩ from hsBA]
  refine runs_and_finish h hw h₁ h₂ hwn rfl hv₁ hv₂
    (fun i => by fin_cases i <;> simp [andMidParty]) (fun | 0 => hsc0 | 1 => hsc1)
    (fun k => hbkBA k ▸ hbkAB k ▸ bank_andMidHM k ▸ h.b_cap k)
    (fun k => hbkBA k ▸ hbkAB k ▸ bank_andMidHM k ▸ h.b_nab k)
    ((setMulDone_corrupt ..).trans
      ((setMulDone_corrupt ..).trans ((andMidHM_corrupt w w₁ w₂ sS.hm).trans h.corrupt)))
    (fun k => by fin_cases k <;> simp [hbkBA, hbkAB, bank_andMidHM, (agmwSlotShare_ne_andMul w w).1,
      (agmwSlotShare_ne_andMul w w).2.1, (agmwSlotShare_ne_andMul w w).2.2, bS0, bS1])
    (fun k id hid => by
      simp [hbkBA, hbkAB, bank_andMidHM, (not_wireBit_slots hid).2.1,
        (not_wireBit_slots hid).2.2.1, (not_wireBit_slots hid).2.2.2])
    (fun k => (setMulDone_andSlots ..).trans
      ((setMulDone_andSlots ..).trans (andMidHM_andSlots_self k)))
    (fun k _ hid => (setMulDone_andSlots ..).trans
      ((setMulDone_andSlots ..).trans (andMidHM_andSlots_ne hid k)))
    (by simp [hmBA, hmAB, mulSlots_setMulDone, hneM.symm]) (by simp [hmBA, mulSlots_setMulDone])
    (fun m n1 n2 => by simp [hmBA, hmAB, mulSlots_setMulDone, n1, n2, andMidHM_mulSlots_ne n1 n2])

private def openStartParty (pt : Fin 2 → AGMWPartyState) (w : ℕ) (r : Fin 2) :
    Fin 2 → AGMWPartyState :=
  Function.update
    (Function.update pt 0 { pt 0 with openStarted := agmwUpd2 (pt 0).openStarted w r true })
    1 { pt 1 with openStarted := agmwUpd2 (pt 1).openStarted w r true }

private def openDelivHM (hm : HComMulState) (w : ℕ) (r : Fin 2) (d : Bool) : HComMulState :=
  updBank (agmwSetBankOpened hm (1 - r) (agmwLinOpen w r) d) (1 - r)
    fun bk => { bk with openDelivered := Function.update bk.openDelivered (agmwLinOpen w r) true }

private theorem openDelivHM_meta {c w : ℕ} {r : Fin 2} {d : Bool} {hm : HComMulState}
    (hcap : ∀ k, (agmwBank hm k).cap = 6 * c + 1)
    (hnab : ∀ k, (agmwBank hm k).aborted = false) :
    (∀ k, (agmwBank (openDelivHM hm w r d) k).cap = 6 * c + 1 ∧
      (agmwBank (openDelivHM hm w r d) k).aborted = false ∧
      (agmwBank (openDelivHM hm w r d) k).bits = (agmwBank hm k).bits) ∧
    (openDelivHM hm w r d).corrupt = hm.corrupt ∧
    (∀ k id, (openDelivHM hm w r d).hcomAnd.andSlots k id = hm.hcomAnd.andSlots k id) ∧
    (∀ m, (openDelivHM hm w r d).mulSlots m = hm.mulSlots m) := by
  refine ⟨fun k => ?_, rfl, fun _ _ => rfl, fun _ => rfl⟩
  by_cases hk : k = 1 - r
  · subst hk
    simp [openDelivHM, setOpened_eq_upd, bank_updBank_self, hcap, hnab]
  · simp [openDelivHM, setOpened_eq_upd, bank_updBank_ne _ hk, hcap, hnab]

private theorem openFinParty_fields (pt : Fin 2 → AGMWPartyState) (hm : HComMulState)
    (w : ℕ) (r : Fin 2) (d : Bool) :
    let pt4 := (agmwSimSendOpenState w r d ⟨openStartParty pt w r, hm⟩).party
    let pt5 := Function.update pt4 r
      { pt4 r with opened := Function.update (pt4 r).opened w (some false) }
    (∀ i, (pt5 i).aborted = (pt i).aborted ∧ (pt5 i).zeroCommitted = (pt i).zeroCommitted ∧
      (pt5 i).ready = (pt i).ready ∧ (pt5 i).started = (pt i).started ∧
      (pt5 i).shareCommitted = (pt i).shareCommitted) ∧
    (∀ i w' r', ¬ (w' = w ∧ r' = r) →
      (pt5 i).openStarted w' r' = (pt i).openStarted w' r' ∧
      (pt5 i).openSent w' r' = (pt i).openSent w' r' ∧
      (pt5 r').opened w' = (pt r').opened w') := by
  intro pt4 pt5
  refine ⟨fun i => by fin_cases r <;> fin_cases i <;>
    simp [pt5, pt4, agmwSimSendOpenState, openStartParty], fun i w' r' hne => ⟨?_, ?_, ?_⟩⟩
  · fin_cases r <;> fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one] at hne
        simp [pt5, pt4, agmwSimSendOpenState, openStartParty, agmwUpd2_of_ne _ _ hne]
  · fin_cases r <;> fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one] at hne
        simp [pt5, pt4, agmwSimSendOpenState, openStartParty, agmwUpd2_of_ne _ _ hne]
  · by_cases hrr : r' = r
    · subst hrr
      have hw' : w' ≠ w := fun e => hne ⟨e, rfl⟩
      fin_cases r' <;> simp [pt5, pt4, agmwSimSendOpenState, openStartParty, hw']
    · fin_cases r <;> fin_cases r' <;> simp_all [pt5, pt4, agmwSimSendOpenState, openStartParty]

private theorem step_startOpen_ok {cap : ℕ → ℕ} {κ w : ℕ} {β : Type} {i r : Fin 2}
    {pt : Fin 2 → AGMWPartyState} {hm : HComMulState} {sF : AuthGMWState 2}
    {k : AGMWRealR → ProbOracleComp EnvSpec β} {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hw : w < cap κ) (hfcap : sF.cap = cap κ)
    (hnab : (pt i).aborted = false) (hrdy : (pt i).ready w = true)
    (hz : (pt i).zeroCommitted = true) (hns : (pt i).openStarted w r = false)
    (hov : sF.openVote w r i = true)
    (hc : hm.cap = 6 * cap κ + 1) (hrq : (hm.mulSlots (agmwMulPad w r)).req i = none)
    (hk : RunsTo cap κ
      ⟨Function.update pt i { pt i with openStarted := agmwUpd2 (pt i).openStarted w r true },
        hm.setMul (agmwMulPad w r)
          { hm.mulSlots (agmwMulPad w r) with
            req := Function.update (hm.mulSlots (agmwMulPad w r)).req i (some (agmwSpecPad w r)) }⟩
      sF (k (.inr (.inl .ack))) Q) :
    RunsTo cap κ ⟨pt, hm⟩ sF (envN (.startOpen i w r) >>= k) Q := by
  refine step_N ((sim_startOpen_ok hw hfcap hnab hrdy hz hns hov).trans ?_) hk
  rw [agmw_stepInput_reqMul_eq (hm := hm) (hc ▸ agmwMulPad_lt hw r)
    (hc ▸ agmwSpecPad_inBounds hw r) hrq]

private theorem sim_sendOpen_ok {cap : ℕ → ℕ} {κ w : ℕ} {r : Fin 2}
    {pt : Fin 2 → AGMWPartyState} {hm : HComMulState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hc0 : (agmwBank hm 0).cap = 6 * cap κ + 1)
    (hnab : (pt (1 - r)).aborted = false) (hst : (pt (1 - r)).openStarted w r = true)
    (hns : (pt (1 - r)).openSent w r = false)
    (hms : hm.mulSlots (agmwMulPad w r) = mulDone (agmwSpecPad w r)) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.sendOpen w r) ⟨pt, hm⟩) sF =
      unifBool.eval.map fun d => (agmwSimSendOpenState w r d ⟨pt, hm⟩, sF) := by
  have hgd : agmwSendOpenGuard (cap κ) (pt (1 - r)) w r = true := by
    simp [agmwSendOpenGuard, hw, hnab, hst, hns]
  have qm := queryMul_ok (hm := hm) (i := 1 - r) (u := false) (v := false)
    (hc0 ▸ agmwMulPad_lt hw r) (by simp [hms, mulDone]) (by simp [hms, mulDone])
  simp only [agmwSimNet, Finset.notMem_empty, ↓reduceIte, hgd, qm, agmwSimRun_bind,
    agmwSimRun_sample, agmwSimRun_pure, PMF.bind_map]
  rfl

private theorem agmwLinOpen_lt {c w : ℕ} {r : Fin 2} (hw : w < c) :
    ∀ id ∈ agmwLinOpen w r, id < 6 * c + 1 := by
  intro id hid
  simp only [agmwLinOpen, List.mem_cons, List.not_mem_nil, or_false] at hid
  rcases hid with rfl | rfl
  · exact agmwSlotShare_lt hw
  · exact agmwSlotPad_lt hw r

private theorem agmwSlotPad_inj {w w' : ℕ} {r r' : Fin 2} (hne : ¬ (w' = w ∧ r' = r)) :
    agmwSlotPad w' r' ≠ agmwSlotPad w r ∧ agmwMulPad w' r' ≠ agmwMulPad w r := by
  have hrLt := r.isLt
  have hr'Lt := r'.isLt
  dsimp only [agmwSlotPad, agmwMulPad]
  refine ⟨fun e => hne ⟨by omega, Fin.ext (by omega)⟩,
    fun e => hne ⟨by omega, Fin.ext (by omega)⟩⟩

private theorem sim_finalizeOpen_ok {cap : ℕ → ℕ} {κ w : ℕ} {r : Fin 2} {v d : Bool}
    {pt : Fin 2 → AGMWPartyState} {hm : HComMulState} {sF : AuthGMWState 2}
    (hw : w < cap κ) (hfcap : sF.cap = cap κ) (hfnab : sF.aborted = false)
    (hv : sF.wires w = some v) (hov : ∀ i, sF.openVote w r i = true)
    (hc0 : (agmwBank hm 0).cap = 6 * cap κ + 1)
    (hnab : (pt r).aborted = false)
    (hst : (pt r).openStarted w r = true) (hno : (pt r).opened w = none)
    (hms : hm.mulSlots (agmwMulPad w r) = mulDone (agmwSpecPad w r))
    (hdeliv : (agmwBank hm (1 - r)).openDelivered (agmwLinOpen w r) = true)
    (hopen : (agmwBank hm (1 - r)).opened (agmwLinOpen w r) = some d) :
    agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ (.finalizeOpen w r) ⟨pt, hm⟩) sF =
      PMF.pure
        ({ party := Function.update pt r
             { pt r with opened := Function.update (pt r).opened w (some false) }
           hm := hm },
         { sF with opened := fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r' }) := by
  have hgd : agmwFinalizeOpenGuard (cap κ) (pt r) w r = true := by
    simp [agmwFinalizeOpenGuard, hw, hnab, hst, hno]
  have qm := queryMul_ok (hm := hm) (i := r) (u := false) (v := false)
    (hc0 ▸ agmwMulPad_lt hw r) (by simp [hms, mulDone]) (by simp [hms, mulDone])
  have qo := queryOpen_ok (hm := hm) (i := r) (ids := agmwLinOpen w r) (v := d)
    (fun id hid => hc0 ▸ agmwLinOpen_lt hw id hid) hdeliv hopen
  simp only [agmwSimNet, Finset.notMem_empty, ↓reduceIte, hgd, qm, qo, agmwExtractOpened,
    agmwSimRun_bind, agmwSimRun_pure, PMF.pure_bind, agmwSimRun_back, AuthGMWState.onBackdoor,
    hfcap, hw, hfnab, Bool.not_false, hv, Option.isSome_some, hov, and_self, implies_true]

private theorem runs_open_start {cap : ℕ → ℕ} {κ w : ℕ} {r : Fin 2} {v : Bool}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (hv : sF.wires w = some v) (hno : sF.opened w r = false)
    (hcont : RunsTo cap κ
      ⟨openStartParty sS.party w r, setMulDone (agmwMulPad w r) (agmwSpecPad w r) sS.hm⟩
      { sF with openVote := fun w' r' j => if w' = w ∧ r' = r then true else sF.openVote w' r' j }
      (do
        let _ ← envN (.sendOpen w r)
        let _ ← envB (.hcomAnd (.hcom ⟨1 - r, .deliverOpen (agmwLinOpen w r)⟩))
        let _ ← envN (.finalizeOpen w r)
        pure ())
      fun _ sS' sF' => HonestReady (cap κ) sS' sF' ∧ sF'.wires = sF.wires ∧
        sF'.opened = fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r') :
    RunsTo cap κ sS sF (envOpen w r) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧ sF'.wires = sF.wires ∧
      sF'.opened = fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r' := by
  obtain ⟨hfo, _, hm0⟩ := h.fresh_open w r hno
  have hrdy : ∀ i, (sS.party i).ready w = true := fun i => (h.ready_eq i w).trans (hv ▸ rfl)
  let sF2 : AuthGMWState 2 :=
    { sF with openVote := fun w' r' j => if w' = w ∧ r' = r then true else sF.openVote w' r' j }
  refine step_P' (step_P (sF' := sF2) (r := none) ?_ ?_)
  · simp only [AuthGMWState.onInput, h.f_cap, hw, ↓reduceIte, Prod.mk.injEq, true_and, sF2]
    congr 1
    funext w' r' j
    fin_cases j <;> by_cases hwr : w' = w ∧ r' = r <;> simp [hwr]
  refine step_startOpen_ok hw h.f_cap (h.p_nab 0) (hrdy 0) (h.zero 0).1 (hfo 0).1 (by simp [sF2])
    (h.b_cap 0) (by simp [hm0]) ?_
  refine step_startOpen_ok hw h.f_cap (by simp [h.p_nab 1]) (by simp [hrdy 1])
    (by simp [(h.zero 1).1]) (by simp [(hfo 1).1]) (by simp [sF2]) (h.b_cap 0)
    (by simp [HComMulState.setMul, hm0]) ?_
  refine RunsTo.bind (runs_mul (sp := agmwSpecPad w r) (h.b_cap 0 ▸ agmwMulPad_lt hw r)
    h.corrupt (by simp [HComMulState.setMul, hm0, upd_both_fin2])
    (h.zero 0).2 (h.zero 1).2 (hfo 0).2.2 (hfo 1).2.2) ?_
  rintro _ sS3 _ ⟨hsS3, rfl⟩
  rw [show sS3 = ⟨openStartParty sS.party w r,
      setMulDone (agmwMulPad w r) (agmwSpecPad w r) sS.hm⟩ from
    AGMWSimState.ext
      (by
        subst hsS3
        simp [openStartParty])
      (by
        subst hsS3
        simp [setMulDone_setMul_self])]
  exact hcont

private theorem runs_open {cap : ℕ → ℕ} {κ w : ℕ} {r : Fin 2} {v : Bool}
    {sS : AGMWSimState} {sF : AuthGMWState 2} (h : HonestReady (cap κ) sS sF)
    (hw : w < cap κ) (hv : sF.wires w = some v) (hno : sF.opened w r = false) :
    RunsTo cap κ sS sF (envOpen w r) fun _ sS' sF' =>
      HonestReady (cap κ) sS' sF' ∧ sF'.wires = sF.wires ∧
      sF'.opened = fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r' := by
  refine runs_open_start h hw hv hno ?_
  obtain ⟨hfo, hro, _⟩ := h.fresh_open w r hno
  set pt2 := openStartParty sS.party w r
  set hm3 := setMulDone (agmwMulPad w r) (agmwSpecPad w r) sS.hm
  have hbk3 : ∀ k, agmwBank hm3 k = { agmwBank sS.hm k with
      bits := Function.update (agmwBank sS.hm k).bits (agmwSlotPad w r) (some false) } :=
    bank_setMulDone rfl
  have hms3 : hm3.mulSlots (agmwMulPad w r) = mulDone (agmwSpecPad w r) := by
    simp [hm3, mulSlots_setMulDone]
  have hsent := (hfo (1 - r)).2.1
  refine step_N_sample (sim_sendOpen_ok hw (hbk3 0 ▸ h.b_cap 0)
    (by fin_cases r <;> simp [pt2, openStartParty, h.p_nab])
    (by fin_cases r <;> simp [pt2, openStartParty, agmwUpd2_self])
    (by fin_cases r <;> simpa [pt2, openStartParty] using hsent) hms3) fun d => ?_
  let hm5 := openDelivHM hm3 w r d
  refine step_B (hm' := hm5) (back_deliverOpen
    (by simp [agmwSimSendOpenState, setOpened_eq_upd, bank_updBank_self, hbk3, h.b_nab])
    (by simp [agmwSimSendOpenState, setOpened_eq_upd, bank_updBank_self])) fun _ => ?_
  obtain ⟨hbk5, hcorr5, hand5, hmuls5⟩ := openDelivHM_meta (c := cap κ) (w := w) (r := r) (d := d)
    (hm := hm3) (fun k => by simp [hbk3, h.b_cap]) (fun k => by simp [hbk3, h.b_nab])
  let pt4 := (agmwSimSendOpenState w r d ⟨pt2, hm3⟩).party
  refine step_N (sim_finalizeOpen_ok (d := d) hw h.f_cap h.f_nab hv (fun _ => by simp) (hbk5 0).1
    (by fin_cases r <;> simp [agmwSimSendOpenState, pt2, openStartParty, h.p_nab])
    (by fin_cases r <;> simp [agmwSimSendOpenState, pt2, openStartParty, agmwUpd2_self])
    (by fin_cases r <;> simpa [pt4, agmwSimSendOpenState, pt2, openStartParty] using hro)
    (hmuls5 (agmwMulPad w r) ▸ hms3) (by simp [hm5, openDelivHM, bank_updBank_self])
    (by simp [hm5, openDelivHM, setOpened_eq_upd, bank_updBank_self])) (RunsTo.pure ⟨?_, rfl, rfl⟩)
  obtain ⟨hpf1, hpf2⟩ := openFinParty_fields sS.party hm3 w r d
  have hbits5 : ∀ k id, agmwSlotPad w r ≠ id →
      (agmwBank hm5 k).bits id = (agmwBank sS.hm k).bits id := fun k id hne => by
    rw [(hbk5 k).2.2, hbk3]
    simp [hne.symm]
  refine h.preserve (W := fun _ => False) (O := fun w' r' => w' = w ∧ r' = r) h.f_cap h.f_nab
    (fun k => (hbk5 k).1) (hcorr5 ▸ h.corrupt) (fun i => (hpf1 i).1 ▸ h.p_nab i)
    (fun k => (hbk5 k).2.1)
    (fun i => ⟨(hpf1 i).2.1 ▸ (h.zero i).1, hbits5 i _ (agmwSlotPad_ne_zero w r)⟩)
    (fun i w' => (hpf1 i).2.2.1 ▸ h.ready_eq i w')
    (fun i w' hs => (hbits5 i _ (not_wireBit_slots (not_wireBit_pad w' w r)).1).trans
      (h.ready_bit i w' hs))
    (fun _ hwn => ⟨hwn, id⟩) (fun _ _ _ => rfl)
    (fun i w' _ =>
      have hwne := not_wireBit_slots (not_wireBit_pad w' w r)
      ⟨(hpf1 i).2.2.2.1 ▸ rfl, (hpf1 i).2.2.2.2 ▸ rfl, hbits5 i _ hwne.1, hbits5 i _ hwne.2.1,
        hbits5 i _ hwne.2.2.1, hbits5 i _ hwne.2.2.2, hand5 i (agmwSlotLocAnd w')⟩)
    (fun w' _ => ⟨(hmuls5 (agmwMulAB w')).trans (by simp [hm3, mulSlots_setMulDone,
        (@agmwMul_ne w' w r).2.1.symm]),
      (hmuls5 (agmwMulBA w')).trans (by simp [hm3, mulSlots_setMulDone,
        (@agmwMul_ne w' w r).2.2.symm])⟩)
    (fun w' r' ho => by
      have hne : ¬ (w' = w ∧ r' = r) := fun e => by simp [e] at ho
      simp only [hne, ↓reduceIte] at ho
      exact ⟨ho, hne⟩)
    (fun i w' r' hne => ⟨(hpf2 i w' r' hne).1, (hpf2 i w' r' hne).2.1,
      hbits5 i _ (agmwSlotPad_inj hne).1.symm⟩)
    (fun w' r' hne => ⟨(hpf2 0 w' r' hne).2.2,
      (hmuls5 (agmwMulPad w' r')).trans
        (by simp [hm3, mulSlots_setMulDone, (agmwSlotPad_inj hne).2])⟩)

private theorem runs_initZero {cap : ℕ → ℕ} {κ : ℕ} {β : Type}
    {k : AGMWRealR → ProbOracleComp EnvSpec β}
    {Q : β → AGMWSimState → AuthGMWState 2 → Prop}
    (hk : ∀ sS, HonestReady (cap κ) sS { cap := cap κ } →
      RunsTo cap κ sS { cap := cap κ } (k (.inr (.inl .ack))) Q) :
    RunsTo cap κ (AGMWSimState.init (cap κ) ∅) { cap := cap κ }
      (envN (.initZero 0) >>= fun _ => envN (.initZero 1) >>= k) Q := by
  let hm0 := HComMulState.init (6 * cap κ + 1) ∅
  let hm1 := hm0.setBankBit 0 agmwSlotZero false
  let hm2 := hm1.setBankBit 1 agmwSlotZero false
  let pt1 : Fin 2 → AGMWPartyState := Function.update (fun _ => {}) 0 { zeroCommitted := true }
  let pt2 : Fin 2 → AGMWPartyState := Function.update pt1 1 { zeroCommitted := true }
  have hc0 : agmwSimCommit 0 agmwSlotZero hm0 = hm1 :=
    agmw_stepInput_commit_eq (agmwSlotZero_lt (cap κ)) rfl
  refine step_N (sS' := ⟨pt1, hm1⟩) (sF' := { cap := cap κ })
    (by simp [agmwSimNet, AGMWSimState.init, agmwSimRun_pure, hc0, hm0, pt1]) ?_
  have hc1 : agmwSimCommit 1 agmwSlotZero hm1 = hm2 :=
    agmw_stepInput_commit_eq
      (by simp only [hm1, setBankBit_eq_upd, bank_updBank_ne _ (by decide : (1 : Fin 2) ≠ 0)]
          exact agmwSlotZero_lt (cap κ))
      (by simp only [hm1, setBankBit_eq_upd, bank_updBank_ne _ (by decide : (1 : Fin 2) ≠ 0)]
          rfl)
  refine step_N (sS' := ⟨pt2, hm2⟩) (sF' := { cap := cap κ })
    (by simp [agmwSimNet, agmwSimRun_pure, hc1, pt1, pt2]) (hk _ ?_)
  have hbk2 : ∀ i, agmwBank hm2 i =
      { cap := 6 * cap κ + 1
        bits := Function.update (fun _ => none) agmwSlotZero (some false) } := fun i =>
    bank_setBit_both hm0 agmwSlotZero i
  have hbit : ∀ (i : Fin 2) (id : ℕ), id ≠ agmwSlotZero →
      (agmwBank hm2 i).bits id = none := fun i id hne => by simp [hbk2, hne]
  refine
    { f_cap := rfl
      b_cap := fun i => by rw [hbk2]
      corrupt := rfl, f_nab := rfl
      p_nab := fun i => by fin_cases i <;> rfl
      b_nab := fun i => by rw [hbk2]
      zero := fun i => ⟨by fin_cases i <;> rfl, by simp [hbk2]⟩
      ready_eq := fun i _ => by fin_cases i <;> rfl
      ready_bit := fun _ _ hs => by cases hs
      fresh_wire := fun w _ => ⟨fun i => ⟨rfl, by fin_cases i <;> rfl, by fin_cases i <;> rfl,
        hbit i _ (fun e => not_wireBit_zero w (Or.inl e.symm)),
        hbit i _ (fun e => not_wireBit_zero w (Or.inr (Or.inl e.symm))),
        hbit i _ (fun e => not_wireBit_zero w (Or.inr (Or.inr (Or.inl e.symm)))),
        hbit i _ (fun e => not_wireBit_zero w (Or.inr (Or.inr (Or.inr e.symm)))), rfl⟩, rfl, rfl⟩
      fresh_open := fun w r _ => ⟨fun i => ⟨by fin_cases i <;> rfl, by fin_cases i <;> rfl,
        hbit i _ (agmwSlotPad_ne_zero w r)⟩, by fin_cases r <;> rfl, rfl⟩ }

/-! ### Main completeness theorem -/

/-- Honest-run completeness of `authGMW2Protocol cap`: for every capacity with `6 ≤ cap κ`, input
pair `(a, b)`, and auxiliary input `z`, executing `authGMW2Protocol cap` with `dummyAdversary` at
`C = ∅` under `authGMW2HonestEnv a b` returns `true` with probability `1`. -/
theorem eval_exec_authGMW2HonestEnv (cap : ℕ → ℕ) (κ : ℕ) (hcap : 6 ≤ cap κ)
    (a b : Bool) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅
      (authGMW2HonestEnv a b) κ z).eval = PMF.pure true := by
  rw [eval_exec_authGMW2_bothHonest cap κ (by simp) (by simp), exec,
    Machine.eval_run_eq_bind_closeEval]
  change (PMF.pure (AGMWSimState.init (cap κ) ∅, { cap := cap κ })).bind
    (fun s => (idealRun cap κ (authGMW2HonestEnv a b κ z) s).bind fun y => PMF.pure y.1) =
    PMF.pure true
  rw [PMF.pure_bind]
  refine RunsTo.run (?_ : RunsTo cap κ (AGMWSimState.init (cap κ) ∅) { cap := cap κ }
      (authGMW2HonestEnv a b κ z) fun r _ _ => r = true)
    (fun y => PMF.pure y.1) (fun _ _ _ hr => by rw [hr])
  dsimp only [authGMW2HonestEnv]
  have hlt : ∀ m ≤ 5, m < cap κ := fun _ hm => Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hm) hcap
  refine runs_initZero fun sS0 h0 => ?_
  refine RunsTo.bind (runs_lin_input h0 (hlt 0 (by decide)) rfl) ?_
  rintro _ sS1 sF1 ⟨h1, hw1, ho1⟩
  refine RunsTo.bind (runs_lin_input h1 (hlt 1 (by decide)) (by simp [hw1])) ?_
  rintro _ sS2 sF2 ⟨h2, hw2, ho2⟩
  refine RunsTo.bind (runs_lin_gate (v := true) h2 (hlt 2 (by decide)) rfl rfl (by simp [hw2, hw1])
    (by simp [AuthGMWWireOp.deps]) rfl) ?_
  rintro _ sS3 sF3 ⟨h3, hw3, ho3⟩
  refine RunsTo.bind (runs_lin_gate (v := !a) h3 (hlt 3 (by decide)) rfl
    (by simp [AuthGMWGateOp.inBounds, hlt 0 (by decide)])
    (by simp [hw3, hw2, hw1])
    (by simp [AuthGMWWireOp.deps, hw3, hw2, hw1])
    (by simp [AuthGMWState.evalWireOp, hw3, hw2, hw1])) ?_
  rintro _ sS4 sF4 ⟨h4, hw4, ho4⟩
  refine RunsTo.bind (runs_lin_gate (v := a) h4 (hlt 4 (by decide)) rfl
    (by simp [AuthGMWGateOp.inBounds, hlt 2 (by decide), hlt 3 (by decide)])
    (by simp [hw4, hw3, hw2, hw1])
    (by simp [AuthGMWWireOp.deps, hw4, hw3, hw2, hw1])
    (by simp [AuthGMWState.evalWireOp, hw4, hw3])) ?_
  rintro _ sS5 sF5 ⟨h5, hw5, ho5⟩
  refine RunsTo.bind (runs_and (v₁ := a) (v₂ := b) h5 (hlt 5 (by decide)) (hlt 4 (by decide))
    (hlt 1 (by decide)) (by simp [hw5, hw4, hw3, hw2, hw1]) (by simp [hw5])
    (by simp [hw5, hw4, hw3, hw2])) ?_
  rintro _ sS6 sF6 ⟨h6, hw6, ho6⟩
  have h6o : sF6.opened = fun _ _ => false := by rw [ho6, ho5, ho4, ho3, ho2, ho1]
  refine RunsTo.bind (runs_open (v := a && b) h6 (hlt 5 (by decide)) (by simp [hw6])
    (by simp [h6o])) ?_
  rintro _ sS7 sF7 ⟨h7, hw7, ho7⟩
  refine RunsTo.bind (runs_open (v := a && b) h7 (hlt 5 (by decide)) (by simp [hw7, hw6])
    (by simp [ho7, h6o])) ?_
  rintro _ sS8 sF8 ⟨h8, hw8, ho8⟩
  have h5w : sF8.wires 5 = some (a && b) := by simp [hw8, hw7, hw6]
  have h5o0 : sF8.opened 5 0 = true := by simp [ho8, ho7]
  have h5o1 : sF8.opened 5 1 = true := by simp [ho8]
  have h0o0 : sF8.opened 0 0 = false := by simp [ho8, ho7, h6o]
  have h0o1 : sF8.opened 0 1 = false := by simp [ho8, ho7, h6o]
  have h5lt : 5 < sF8.cap := h8.f_cap ▸ hlt 5 (by decide)
  refine step_P' (step_P' (step_P' (step_P' ?_)))
  have hab : agmwSimRun cap ∅ (agmwSimNet (cap κ) ∅ .abort sS8) sF8 =
      PMF.pure ({ sS8 with party := agmwSetAbort ∅ sS8.party }, { sF8 with aborted := true }) := by
    simp only [agmwSimNet, Finset.notMem_empty, and_self, ↓reduceIte, agmwSimRun_bind,
      agmwSimRun_back, PMF.pure_bind, AuthGMWState.onBackdoor, agmwSimRun_pure]
  simp only [AuthGMWState.onInput, h5lt, h5w, h5o0, h5o1, Option.isSome_some, Option.map_some,
    and_self, ↓reduceIte]
  refine step_N hab (step_P' (step_P' (step_P' (step_P' (step_P' (step_P' (RunsTo.pure ?_)))))))
  simp [AuthGMWState.onInput, h5lt, h5w, h5o0, h5o1, h0o0, h0o1]

end Cslib.Crypto.Protocols.UC
