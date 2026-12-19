/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Shared Simulator Handlers, Kernel Bridge, and Open-Phase Machinery for `UCVSS`

Internal definitions and multi-submodule proof machinery under
`Cslib.Crypto.Protocols.UC.UCVSS.Internal` (privately imported by `UCVSS.Realize` and its
corrupt-dealer and honest-dealer proof submodules):

* `VSSCtx`, `VSSSimState`, the simulator handlers (`simStepDealer`, `simStepPartyCheck`,
  `simStepDealerResolve`, `simOpenCont`, `simHandle`), and `simHandle_isQueryBounded`.
* Single-step kernel bridge lemmas (`step_pure`, `step_poll_eval`, `step_poll_ret`, `step_check`,
  `step_resolve`, `step_fin_pure`, `step_fin_backdoor`, `step_open_poll`, `step_subNet`,
  `step_party_deal`), `SharedOpenInv`, `SharedOpenOps`, and `eval_exec_vssProtocol_eq_of_ops`.
* Shared broadcast-latch helpers (`HonestBcast`, `NetStepRel`, `netStepRel_stepRouted`,
  `stepRouted_complainBcast_submitted`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS.Internal

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Crypto.Protocols.UC

/-! ### 1. Context, simulator state, and step handlers -/

/-- Bundled static parameters for a `UCVSS` realization execution. -/
structure VSSCtx (n : ℕ) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] where
  /-- Designated dealer party index. -/
  dealer : Fin n
  /-- Shamir threshold secret-sharing parameters. -/
  params : Shamir.Params F (Fin n)
  /-- Group generator for Feldman commitments. -/
  g : G
  /-- Bitstring codec for `fsmt` share channels. -/
  codec : ShareCodec F
  /-- Security parameter passed to `fvssNet`. -/
  κ : ℕ
  /-- Static set of corrupted parties. -/
  C : Finset (Fin n)

/-- Internal state of `vssSim`: simulated hybrid state, network state, and sampled `T`-shares. -/
structure VSSSimState (n : ℕ) (F G : Type) [Field F]
    (params : Shamir.Params F (Fin n)) : Type where
  /-- Simulated local hybrid protocol state. -/
  hybrid : VSSHybridState n F G params := {}
  /-- Simulated `(fsmt, fbc)` subroutine network state. -/
  net : VSSNetState n F G params.threshold
  /-- Dummy shares sampled on `ctx.T` once the honest dealer acts. -/
  simTShares : Option (Fin n → F) := none

/-- Backdoor oracle specification exposed to `vssSim` by `fvssCommitted`. -/
abbrev vssBackSpec (n : ℕ) (F G : Type) :
    OracleSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) :=
  netSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G))

section SimDefs

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Fixed `params.threshold`-element superset of `ctx.C` when `C.card ≤ params.threshold`. -/
@[expose] noncomputable def VSSCtx.T (ctx : VSSCtx n F G) : Finset (Fin n) :=
  if hC : ctx.C.card ≤ ctx.params.threshold then
    Classical.choose (Finset.exists_superset_card_eq hC
      (by simpa only [Fintype.card_fin] using ctx.params.threshold_lt_card.le))
  else ∅

/-- `ctx.T` contains `ctx.C` and has cardinality `ctx.params.threshold`. -/
theorem VSSCtx.T_spec (ctx : VSSCtx n F G) (hC : ctx.C.card ≤ ctx.params.threshold) :
    ctx.C ⊆ ctx.T ∧ ctx.T.card = ctx.params.threshold := by
  dsimp only [VSSCtx.T]
  split_ifs
  exact Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using ctx.params.threshold_lt_card.le))

/-- Real hybrid protocol state type for `ctx`. -/
abbrev VSSCtx.HState (ctx : VSSCtx n F G) := VSSHybridState n F G ctx.params
/-- Hybrid subroutine network state type for `ctx`. -/
abbrev VSSCtx.NState (ctx : VSSCtx n F G) := VSSNetState n F G ctx.params.threshold
/-- Simulator state type for `ctx`. -/
abbrev VSSCtx.SState (ctx : VSSCtx n F G) := VSSSimState n F G ctx.params
/-- State projection map from ideal `(SState, VSSState)` to real `(HState, NState)`. -/
abbrev VSSCtx.Proj (ctx : VSSCtx n F G) := ctx.SState × VSSState n F → ctx.HState × ctx.NState
/-- Full routed network query type for `ctx`. -/
abbrev VSSCtx.FullQ (ctx : VSSCtx n F G) :=
  RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G ctx.params.threshold)
/-- Full routed network reply type for `ctx`. -/
abbrev VSSCtx.FullR (ctx : VSSCtx n F G) :=
  RoutedNetR (VSSOutput F) (VSSFullNetR n F G ctx.params.threshold)
/-- Subroutine network query type for `ctx`. -/
abbrev VSSCtx.SubQ (ctx : VSSCtx n F G) :=
  RoutedNetQ n (VSSSubIn n F G ctx.params.threshold) (VSSNetBackQ n F G ctx.params.threshold)
/-- Initial subroutine network state for `ctx`. -/
abbrev VSSCtx.initNet (ctx : VSSCtx n F G) : ctx.NState :=
  VSSNetState.init n ctx.dealer F G ctx.params.threshold ctx.κ ctx.C
/-- Party-port transition of `fvssNet` specialized to `ctx`. -/
abbrev VSSCtx.netIn (ctx : VSSCtx n F G) (i : Fin n)
    (x : VSSSubIn n F G ctx.params.threshold) (s : ctx.NState) := s.onInput ctx.dealer ctx.codec i x
/-- Routed subroutine-network transition specialized to `ctx`. -/
abbrev VSSCtx.stepNet (ctx : VSSCtx n F G) (q : ctx.SubQ) (s : ctx.NState) :=
  s.stepRouted ctx.dealer ctx.codec ctx.C q
/-- Pure `stepFinishDeal` transition specialized to `ctx`. -/
abbrev VSSCtx.stepFin (ctx : VSSCtx n F G) (i : Fin n) (h : ctx.HState) (s : ctx.NState) :=
  stepFinishDealPure ctx.dealer ctx.params ctx.g ctx.codec i h s
/-- Simulator oracle-computation monad for `ctx`. -/
abbrev VSSCtx.SimComp (ctx : VSSCtx n F G) :=
  ProbOracleComp (vssBackSpec n F G) (ctx.FullR × ctx.SState)
/-- Commitment leakage function `s ↦ s • ctx.g` of `fvssCommitted`. -/
@[expose] def VSSCtx.leak (ctx : VSSCtx n F G) : F → G := fun s => s • ctx.g

/-- Effective verified share of honest party `j` at deal finalization by party `i`. -/
@[expose] noncomputable def honestShareAtDeal (ctx : VSSCtx n F G) (i : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) (j : Fin n) : F :=
  let rc := ctx.netIn i .pollCommit stN
  let compl := (pollComplainMap i rc.2).getD (fun _ => none)
  if compl j == some true then
    match (ctx.netIn i .pollResolve rc.2).1 with
    | some (.resolveOut (.delivered (some rm))) => (rm j).getD 0
    | _ => 0
  else (stH.partyShare j).getD 0

/-- Secret extracted by `vssSim` from honest verified shares when the dealer is corrupt. -/
@[expose] noncomputable def extractCorruptSecret (ctx : VSSCtx n F G) (i : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) : F :=
  Shamir.reconstruct ctx.params (Finset.univ \ ctx.C) fun j =>
    honestShareAtDeal ctx i stH stN j.val

/-- Continuation of `simStepDealer` after polling `fvssCommitted`. -/
@[expose] noncomputable def simStepDealerCont (ctx : VSSCtx n F G) (st : ctx.SState) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp
  | .inr (.status stS) => match stS.submittedLeak with
    | none => return (.inr (.inl .ack), st)
    | some C₀ => do
      let σT ← ProbOracleComp.sample (ProbComp.uniform (↥ctx.T → F))
      let C_vec := Shamir.Feldman.interpCoeffCommitOfShares ctx.params ctx.g ctx.T C₀ σT
      let net₁ := (ctx.netIn ctx.dealer (.sendCommit C_vec) st.net).2
      let σDummy : Fin n → F := fun j => if hj : j ∈ ctx.T then σT ⟨j, hj⟩ else 0
      return (.inr (.inl .ack),
        { hybrid := { st.hybrid with dealerSent := true }
          net := sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁
          simTShares := some σDummy })
  | _ => return (.inr (.inl .ack), st)

/-- Simulator handler for `.stepDealer`. -/
@[expose] noncomputable def simStepDealer (ctx : VSSCtx n F G) (st : ctx.SState) : ctx.SimComp :=
  if ctx.dealer ∈ ctx.C then pure (.inr (.inl .ack), st)
  else if st.hybrid.dealerSent then
    pure (.inr (.inl .ack),
      { st with net := flushSharesNet ctx.dealer ctx.codec (List.finRange n) st.net })
  else ProbOracleComp.query (.inr .poll) >>= simStepDealerCont ctx st

/-- Pure simulator state transition for `.stepPartyCheck i`. -/
@[expose] def simStepPartyCheck (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) : ctx.SState :=
  if i ∈ ctx.C || st.hybrid.checked i then st
  else if ctx.dealer ∈ ctx.C then
    let p := stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
    { st with hybrid := p.1, net := p.2 }
  else
    let rc := ctx.netIn i .pollCommit st.net
    let rs := ctx.netIn i .recvShare rc.2
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some _))), some (.shareOut _) =>
      { st with hybrid := { st.hybrid with checked := Function.update st.hybrid.checked i true }
                net := (ctx.netIn i (.sendComplain false) rs.2).2 }
    | _, _ => { st with net := rs.2 }

/-- Pure simulator state transition for `.stepDealerResolve`. -/
@[expose] def simStepDealerResolve (ctx : VSSCtx n F G) (st : ctx.SState) : ctx.SState :=
  if ctx.dealer ∈ ctx.C || st.hybrid.dealerResolved || !st.hybrid.dealerSent then st
  else match st.simTShares, pollComplainMap ctx.dealer st.net with
    | some σT, some compl =>
      if hasComplaint compl then
        let resMap := fun j => if compl j == some true then some (σT j) else none
        { st with hybrid := { st.hybrid with dealerResolved := true }
                  net := (ctx.netIn ctx.dealer (.sendResolve resMap) st.net).2 }
      else st
    | _, _ => st

private def sendDealBackdoor (ctx : VSSCtx n F G) (bq : VSSBackQ n F) (i : Fin n)
    (st' : ctx.SState) : ctx.SimComp := do
  let _ ← ProbOracleComp.query (.inr bq)
  let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
  return (.inr (.inl .ack), st')

private noncomputable def simStepFinishDeal (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) :
    ctx.SimComp :=
  if i ∈ ctx.C || (st.hybrid.dealOut i).isSome then pure (.inr (.inl .ack), st)
  else
    let p := ctx.stepFin i st.hybrid st.net
    match p.1.dealOut i with
    | none => pure (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
    | some b =>
      sendDealBackdoor ctx
        (if b then
          if ctx.dealer ∈ ctx.C then
            .corruptDeal (some (extractCorruptSecret ctx i st.hybrid st.net))
          else .finalizeDeal
        else .corruptDeal none) i { st with hybrid := p.1, net := p.2 }

/-- Continuation of `simStepOpen` after polling `fvssCommitted`. -/
@[expose] noncomputable def simOpenCont (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp
  | .inr (.status stS) =>
    let sendOpen (σ : F) : ctx.SimComp :=
      return (.inr (.inl .ack),
        { st with hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
                  net := (ctx.netIn i (.sendOpen σ) st.net).2 })
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else if ctx.dealer ∈ ctx.C then
      match st.hybrid.partyShare i with
      | none => return (.inr (.inl .ack), st)
      | some σ => sendOpen σ
    else
      match stS.openedSecret, st.simTShares with
      | some s, some σT =>
        if hT : ctx.T.card = ctx.params.threshold then
          sendOpen (Shamir.share ctx.params
            (Shamir.interpCoeffs ctx.params ctx.T hT.le s fun j => σT j.val) s i)
        else return (.inr (.inl .ack), st)
      | _, _ => return (.inr (.inl .ack), st)
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simFinishOpenCont (ctx : VSSCtx n F G) (i : Fin n)
    (C_vec : Fin (ctx.params.threshold + 1) → G) (st : ctx.SState) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp
  | .inr (.status stS) =>
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else match reconstructFromOpens ctx.params ctx.g C_vec (pollOpenMap i st.net) with
      | none => return (.inr (.inl .ack), st)
      | some v => do
        let _ ← ProbOracleComp.query (.inr (.deliverOpen i))
        return (.inr (.inl .ack), { st with
          hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some v) } })
  | _ => return (.inr (.inl .ack), st)

/-- Complete network-query handler of `vssSim` at context `ctx`. -/
noncomputable def simHandle (ctx : VSSCtx n F G) : ctx.FullQ → ctx.SState → ctx.SimComp
  | .inl _, st => pure (.inl none, st)
  | .inr (.inr subQ), st =>
    let res := ctx.stepNet subQ st.net
    pure (.inr (.inr res.1), { st with net := res.2 })
  | .inr (.inl .stepDealer), st => simStepDealer ctx st
  | .inr (.inl (.stepPartyCheck i)), st => pure (.inr (.inl .ack), simStepPartyCheck ctx i st)
  | .inr (.inl .stepDealerResolve), st => pure (.inr (.inl .ack), simStepDealerResolve ctx st)
  | .inr (.inl (.stepFinishDeal i)), st => simStepFinishDeal ctx i st
  | .inr (.inl (.stepOpen i)), st =>
    if i ∈ ctx.C || st.hybrid.openSent i || st.hybrid.dealOut i != some true then
      pure (.inr (.inl .ack), st)
    else ProbOracleComp.query (.inr .poll) >>= simOpenCont ctx i st
  | .inr (.inl (.stepFinishOpen i)), st =>
    if i ∈ ctx.C || (st.hybrid.openOut i).isSome then pure (.inr (.inl .ack), st)
    else match st.hybrid.dealOut i, st.hybrid.dealCommit i with
      | some true, some C_vec =>
        ProbOracleComp.query (.inr .poll) >>= simFinishOpenCont ctx i C_vec st
      | _, _ => pure (.inr (.inl .ack), st)

/-- Evaluation equation of `simHandle` on `.stepDealer`. -/
theorem simHandle_stepDealer (ctx : VSSCtx n F G) (st : ctx.SState) :
    simHandle ctx (.inr (.inl .stepDealer)) st = simStepDealer ctx st := by
  dsimp only [simHandle]

/-- Every activation of `simHandle` makes at most `2` calls (queries and private coin samples). -/
theorem simHandle_isQueryBounded (ctx : VSSCtx n F G) (q : ctx.FullQ) (st : ctx.SState) :
    OracleComp.IsQueryBounded (simHandle ctx q st) 2 := by
  have hpoll (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp)
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) 1) :
      OracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := vssBackSpec n F G) (Sum.inr VSSBackQ.poll) >>= k) 2 :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) hk
  rcases q with _ | (⟨⟩ | _ | ⟨⟩ | i | i | i) | _ <;> try exact .pure _ 2
  · dsimp only [simHandle, simStepDealer]
    split_ifs <;> try exact .pure _ 2
    refine hpoll _ fun r => ?_
    rcases r with _ | (stS | _) <;> try exact .pure _ 1
    dsimp only [simStepDealerCont]
    cases stS.submittedLeak
    · exact .pure _ 1
    · exact (Machine.isQueryBounded_sample (by
        simp only [OracleComp.IsQueryBounded, ProbComp.uniform, PFunctor.FreeM.map_eq_map,
          OracleComp.isCostBounded_map_iff]
        exact .query _)).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [simHandle, simStepFinishDeal]
    by_cases h : (decide (i ∈ ctx.C) || (st.hybrid.dealOut i).isSome) = true
    · simp only [h, ↓reduceIte]
      exact .pure _ 2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases (ctx.stepFin i st.hybrid st.net).1.dealOut i
      · exact .pure _ 2
      · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [simHandle]
    split_ifs <;> try exact .pure _ 2
    refine hpoll _ fun r => ?_
    rcases r with _ | (stS | _) <;> try exact .pure _ 1
    dsimp only [simOpenCont]
    by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq] <;> try exact .pure _ 1
    by_cases hC : ctx.dealer ∈ ctx.C <;> simp only [hC, ↓reduceIte]
    · cases st.hybrid.partyShare i <;> exact .pure _ 1
    · cases stS.openedSecret <;> cases st.simTShares <;> try exact .pure _ 1
      split_ifs <;> exact .pure _ 1
  · dsimp only [simHandle]
    split_ifs <;> try exact .pure _ 2
    rcases st.hybrid.dealOut i with _ | (_ | _) <;> try exact .pure _ 2
    rcases st.hybrid.dealCommit i with _ | Cv <;> try exact .pure _ 2
    refine hpoll _ fun r => ?_
    rcases r with _ | (stS | _) <;> try exact .pure _ 1
    dsimp only [simFinishOpenCont]
    split_ifs <;> try exact .pure _ 1
    cases reconstructFromOpens ctx.params ctx.g Cv (pollOpenMap i st.net)
    · exact .pure _ 1
    · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

end SimDefs

/-! ### 2. Shared ideal-step evaluation, kernel bridge, and `SharedOpenInv` -/

section KernelBridge

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Real execution machine `corruptRouter ctx.C (vssProtocol ...)` for `ctx`. -/
noncomputable abbrev VSSCtx.realM (ctx : VSSCtx n F G) :=
  corruptRouter ctx.C (vssProtocol n ctx.dealer F G ctx.params ctx.g ctx.codec ctx.κ ctx.C)

/-- Ideal execution machine `execMachine (fvssCommitted ...).toProtocol vssSim` for `ctx`. -/
noncomputable abbrev VSSCtx.idealM (ctx : VSSCtx n F G) :=
  execMachine (fvssCommitted n ctx.dealer F G ctx.g).toProtocol
    ((fun κ C =>
      let c : VSSCtx n F G := ⟨ctx.dealer, ctx.params, ctx.g, ctx.codec, κ, C⟩
      { State := c.SState, init := pure { net := c.initNet }
        handle := fun q st => simHandle c q st }) :
      Adversary n ctx.FullQ ctx.FullR
        (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G)))
    ctx.κ ctx.C

/-- Ideal network oracle exposed to `vssSim` by `fvssCommitted`. -/
noncomputable abbrev VSSCtx.idealOr (ctx : VSSCtx n F G) :=
  idealNetOracle (fvssCommitted n ctx.dealer F G ctx.g) ctx.C

/-- Single-step kernel intertwining and invariant preservation obligation at `(st, stF, q)`. -/
abbrev VSSCtx.StepRel (ctx : VSSCtx n F G) (Inv : ctx.SState → VSSState n F → Prop)
    (proj : ctx.Proj) (st : ctx.SState) (stF : VSSState n F)
    (q : Fin n × VSSInput F ⊕ ctx.FullQ) : Prop :=
  (PMF.pure (proj (st, stF))).bind (fun s₁ => Machine.closeEval ((ctx.realM.handle q).run s₁)) =
    (Machine.closeEval ((ctx.idealM.handle q).run (st, stF))).bind
      (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)) ∧
  ∀ y ∈ (Machine.closeEval ((ctx.idealM.handle q).run (st, stF))).support,
    Function.uncurry Inv y.2

variable {ctx : VSSCtx n F G}

private theorem runWith_fvss_backdoor (bq : VSSBackQ n F) {α : Type}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ProbOracleComp (vssBackSpec n F G) α)
    (stF : VSSState n F) :
    ProbOracleComp.runWith ctx.idealOr (ProbOracleComp.query (.inr bq) >>= k) stF =
      ProbOracleComp.runWith ctx.idealOr (k (.inr (stF.onBackdoor ctx.dealer ctx.leak bq).1))
        (stF.onBackdoor ctx.dealer ctx.leak bq).2 := by
  simp only [runWith_norm, VSSCtx.idealOr, idealNetOracle_inr, fvssCommitted, fvss, StateT.run,
    pmf_norm]
  rfl

private theorem closeEval_ideal_inr (q : ctx.FullQ) (st : ctx.SState) (stF : VSSState n F) :
    Machine.closeEval ((ctx.idealM.handle (.inr q)).run (st, stF)) =
      (ProbOracleComp.runWith ctx.idealOr (simHandle ctx q st) stF).map
        fun x => (x.1.1, x.1.2, x.2) := by
  dsimp only [VSSCtx.idealM]
  apply closeEval_execMachine_ideal_inr

private theorem step_of_pure_eq {Inv : ctx.SState → VSSState n F → Prop} (proj : ctx.Proj)
    {q : Fin n × VSSInput F ⊕ ctx.FullQ} {st st' : ctx.SState} {stF stF' : VSSState n F}
    (r : execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR q)
    {realEval : PMF (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR q ×
      (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle q).run (proj (st, stF))) = realEval)
    (hL : realEval = PMF.pure (r, proj (st', stF')))
    (hR : Machine.closeEval ((ctx.idealM.handle q).run (st, stF)) = PMF.pure (r, (st', stF')))
    (hInv : Inv st' stF') : ctx.StepRel Inv proj st stF q :=
  ⟨by uc_norm [hClose.trans hL, hR], fun _ hy => (PMF.mem_support_pure_iff _ _).mp (hR ▸ hy) ▸ hInv⟩

/-- Discharge a pure network-port step returning reply `r`. -/
theorem step_pure {Inv : ctx.SState → VSSState n F → Prop} (proj : ctx.Proj) {q : ctx.FullQ}
    {st st' : ctx.SState} {stF : VSSState n F} (r : ctx.FullR)
    {realEval : PMF (ctx.FullR × (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr q)).run (proj (st, stF))) = realEval)
    (hL : realEval = PMF.pure (r, proj (st', stF)))
    (hS : simHandle ctx q st = pure (r, st')) (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr q) :=
  step_of_pure_eq proj r hClose hL
    ((closeEval_ideal_inr q st stF).trans <|
      (congrArg (PMF.map _) ((congrArg (ProbOracleComp.runWith _ · stF) hS).trans
        (ProbOracleComp.runWith_pure _ _ _))).trans (PMF.pure_map _ _)) hInv

private theorem step_ack {Inv : ctx.SState → VSSState n F → Prop} (proj : ctx.Proj)
    {q : VSSHybridNetQ n} {st st' : ctx.SState} {stF : VSSState n F} {lhs : ctx.HState × ctx.NState}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr (.inr (.inl q)))).run (proj (st, stF))) =
      PMF.pure (.inr (.inl .ack), lhs))
    (hL : lhs = proj (st', stF))
    (hS : simHandle ctx (.inr (.inl q)) st = pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl q))) :=
  step_pure proj (.inr (.inl .ack)) hClose (by rw [hL]) hS hInv

/-- Evaluate an ideal hybrid-network step that starts by polling `fvssCommitted`. -/
theorem step_poll_eval {q : VSSHybridNetQ n} {st : ctx.SState} {stF : VSSState n F}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp)
    (hS : simHandle ctx (.inr (.inl q)) st = ProbOracleComp.query (.inr .poll) >>= k)
    {d : PMF ((ctx.FullR × ctx.SState) × VSSState n F)}
    (hk : ProbOracleComp.runWith ctx.idealOr (k (.inr (.status (stF.status ctx.leak)))) stF = d) :
    Machine.closeEval ((ctx.idealM.handle (.inr (.inr (.inl q)))).run (st, stF)) =
      d.map fun ((r, st'), stF') => (r, st', stF') :=
  (closeEval_ideal_inr (.inr (.inl q)) st stF).trans <|
    congrArg (PMF.map _) <| (congrArg (ProbOracleComp.runWith _ · stF) hS).trans <|
      (runWith_fvss_backdoor .poll k stF).trans hk

/-- Discharge a hybrid-network step whose simulator polls `fvssCommitted` and returns `.ack`. -/
theorem step_poll_ret {Inv : ctx.SState → VSSState n F → Prop} (proj : ctx.Proj)
    (q : VSSHybridNetQ n) {st st' : ctx.SState} {stF : VSSState n F}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp)
    {realEval : PMF (ctx.FullR × (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr (.inr (.inl q)))).run (proj (st, stF))) =
      realEval)
    (hL : realEval = PMF.pure (.inr (.inl .ack), proj (st', stF)))
    (hS : simHandle ctx (.inr (.inl q)) st = ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status ctx.leak))) = pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl q))) :=
  step_of_pure_eq proj (.inr (.inl .ack)) hClose hL
    ((step_poll_eval k hS ((congrArg (ProbOracleComp.runWith _ · stF) hk).trans
      (ProbOracleComp.runWith_pure _ _ _))).trans (PMF.pure_map _ _)) hInv

section StepWrappers

variable {Inv : ctx.SState → VSSState n F → Prop} (proj : ctx.Proj) {st st' : ctx.SState}
  {stF stF' : VSSState n F}

/-- Discharge `.stepPartyCheck i` at an honest party `i ∉ ctx.C`. -/
theorem step_check (i : Fin n) (hi : i ∉ ctx.C)
    (hL : stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i (proj (st, stF)).1
      (proj (st, stF)).2 = proj (st', stF))
    (hS : simStepPartyCheck ctx i st = st') (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepPartyCheck i)))) :=
  step_ack proj
    (closeEval_real_stepPartyCheck ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (by simp [hi, hL]) (by simp [simHandle, hS]) hInv

/-- Discharge `.stepDealerResolve` at an honest dealer (`ctx.dealer ∉ ctx.C`). -/
theorem step_resolve (hd : ctx.dealer ∉ ctx.C)
    (hL : stepDealerResolvePure ctx.dealer ctx.params ctx.codec (proj (st, stF)).1
      (proj (st, stF)).2 = proj (st', stF))
    (hS : simStepDealerResolve ctx st = st') (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealerResolve))) :=
  step_ack proj
    (closeEval_real_stepDealerResolve ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
    (by simp [hd, hL]) (by simp [simHandle, hS]) hInv

/-- Discharge a pure (no-backdoor) `.stepFinishDeal i` step at an honest party `i ∉ ctx.C`. -/
theorem step_fin_pure (i : Fin n) (hi : i ∉ ctx.C) (hdn : st.hybrid.dealOut i = none)
    (hp : (ctx.stepFin i st.hybrid st.net).1.dealOut i = none)
    (hL : ctx.stepFin i (proj (st, stF)).1 (proj (st, stF)).2 =
      proj ({ st with hybrid := (ctx.stepFin i st.hybrid st.net).1 }, stF))
    (hInv : Inv { st with hybrid := (ctx.stepFin i st.hybrid st.net).1 } stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))) :=
  step_ack proj
    (closeEval_real_stepFinishDeal ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (by simp [hi, hL])
    (by simp [simHandle, simStepFinishDeal, hi, hdn, hp, stepFinishDealPure_snd]) hInv

/-- Discharge an active `.stepFinishDeal i` step issuing `bq` and `.deliverDeal i`. -/
theorem step_fin_backdoor (i : Fin n) (hi : i ∉ ctx.C) (hdn : st.hybrid.dealOut i = none)
    {b : Bool} (hp : (ctx.stepFin i st.hybrid st.net).1.dealOut i = some b) (bq : VSSBackQ n F)
    (hbq : (if b then
        if ctx.dealer ∈ ctx.C then .corruptDeal (some (extractCorruptSecret ctx i st.hybrid st.net))
        else .finalizeDeal
      else .corruptDeal none) = bq)
    (hL : ctx.stepFin i (proj (st, stF)).1 (proj (st, stF)).2 =
      proj ({ st with hybrid := (ctx.stepFin i st.hybrid st.net).1 }, stF'))
    (hF : ((stF.onBackdoor ctx.dealer ctx.leak bq).2.onBackdoor ctx.dealer ctx.leak
      (.deliverDeal i)).2 = stF')
    (hInv : Inv { st with hybrid := (ctx.stepFin i st.hybrid st.net).1 } stF') :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  let st' : ctx.SState := { st with hybrid := (ctx.stepFin i st.hybrid st.net).1 }
  have hS : simStepFinishDeal ctx i st = sendDealBackdoor ctx bq i st' := by
    simp only [simStepFinishDeal, hi, hdn, Option.isSome_none, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, VSSCtx.stepFin, hp, hbq, stepFinishDealPure_snd, st']
  exact step_of_pure_eq proj (.inr (.inl .ack))
    (closeEval_real_stepFinishDeal ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (by simp [hi, hL])
    ((closeEval_ideal_inr (.inr (.inl (.stepFinishDeal i))) st stF).trans <| by
      simp only [simHandle, hS, sendDealBackdoor, runWith_fvss_backdoor]
      rw [hF]
      exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ _)).trans
        (PMF.pure_map _ _)) hInv

/-- Discharge `.stepOpen i` at an honest party polling `fvssCommitted`. -/
theorem step_open_poll (i : Fin n) (hi : i ∉ ctx.C) (hos : st.hybrid.openSent i = false)
    (hdo : st.hybrid.dealOut i = some true)
    (hL : stepOpenPure ctx.dealer ctx.params ctx.codec i (proj (st, stF)).1 (proj (st, stF)).2 =
      proj (st', stF))
    (hk : simOpenCont ctx i st (.inr (.status (stF.status ctx.leak))) =
      pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))) :=
  step_poll_ret proj (.stepOpen i) (simOpenCont ctx i st)
    (closeEval_real_stepOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (by simp [hi, hL]) (by simp [simHandle, hi, hos, hdo]) hk hInv

/-- Discharge a direct routed subroutine-network query `.inr (.inr (.inr subQ))`. -/
theorem step_subNet (subQ : ctx.SubQ)
    (h1 : (proj (st, stF)).1 = (proj ({ st with net := (ctx.stepNet subQ st.net).2 }, stF)).1)
    (h2 : ctx.stepNet subQ (proj (st, stF)).2 =
      ((ctx.stepNet subQ st.net).1, (proj ({ st with net := (ctx.stepNet subQ st.net).2 }, stF)).2))
    (hInv : Inv { st with net := (ctx.stepNet subQ st.net).2 } stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inr subQ))) :=
  step_pure proj (.inr (.inr (ctx.stepNet subQ st.net).1))
    (closeEval_real_subNet ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C subQ _ _)
    (by
      dsimp only [VSSCtx.stepNet] at h2 ⊢
      rw [h2, h1]) rfl hInv

private theorem step_party_honest (i : Fin n) (hi : i ∉ ctx.C) (x : VSSInput F)
    (r : Option (VSSOutput F))
    (hL : Machine.closeEval ((ctx.realM.handle (.inl (i, x))).run
      ((proj (st, stF)).1, (proj (st, stF)).2)) = PMF.pure (r, proj (st, stF')))
    (hR : stF.onInput ctx.dealer i x = (r, stF'))
    (hInv : Inv st stF') : ctx.StepRel Inv proj st stF (.inl (i, x)) := by
  refine step_of_pure_eq proj r rfl hL ?_ hInv
  dsimp only [VSSCtx.idealM]
  trans
  · apply closeEval_execMachine_ideal_inl
  simp only [hi, ↓reduceIte, fvssCommitted, fvss, StateT.run, pmf_norm]
  rw [hR]

/-- Discharge an honest dealer `.deal m` input (`ctx.dealer ∉ ctx.C`). -/
theorem step_party_deal (hd : ctx.dealer ∉ ctx.C) (m : F)
    (hL : (if (proj (st, stF)).1.dealerInput.isNone && !(proj (st, stF)).1.dealerSent then
        ({ (proj (st, stF)).1 with dealerInput := some m }, (proj (st, stF)).2)
      else proj (st, stF)) = proj (st, stF'))
    (hR : stF.onInput ctx.dealer ctx.dealer (.deal m) = (none, stF'))
    (hInv : Inv st stF') : ctx.StepRel Inv proj st stF (.inl (ctx.dealer, .deal m)) :=
  step_party_honest proj ctx.dealer hd (.deal m) none
    ((closeEval_real_party ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C ctx.dealer (.deal m)
      _ _).trans (by
        simp only [hd, ↓reduceIte, decide_true, Bool.true_and]
        split_ifs at hL ⊢ <;> exact congrArg (fun x => PMF.pure (none, x)) hL)) hR hInv

end StepWrappers

/-- Shared deal/open synchronization invariant inherited by both corrupt-dealer and honest-dealer
simulation invariants. -/
structure SharedOpenInv (ctx : VSSCtx n F G) (st : ctx.SState) (stF : VSSState n F) : Prop where
  /-- Ideal functionality tracks the exact static corruption set `ctx.C`. -/
  corruptEq : stF.corrupt = ctx.C
  /-- Honest party `j` is in `stF.dealtDelivered` iff its simulated `dealOut j` is set. -/
  dealtMem : ∀ j ∉ ctx.C, j ∈ stF.dealtDelivered ↔ (st.hybrid.dealOut j).isSome
  /-- An honest abort `dealOut j = some false` implies `stF.dealOutcome = some none`. -/
  dealFalseAbort : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some false → stF.dealOutcome = some none
  /-- An honest accept `dealOut j = some true` matches `dealCommit j` and `stF.dealOutcome`. -/
  dealTrueOk : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true →
    ∃ Cv v, st.hybrid.dealCommit j = some Cv ∧ stF.dealOutcome = some (some v) ∧ v • ctx.g = Cv 0
  /-- Every open request was preceded by an accepted deal delivery. -/
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  /-- Any honest open request flips `stF.honestOpen = true`. -/
  openReqHonest : (∃ j ∉ ctx.C, j ∈ stF.openReqs) → stF.honestOpen = true
  /-- Honest open delivery matches `openOut` presence and `stF.dealOutcome`. -/
  openOutSync : (∀ j ∉ ctx.C, j ∈ stF.openDelivered ↔ (st.hybrid.openOut j).isSome) ∧
    (∀ j ∉ ctx.C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

/-- Initial state satisfies `SharedOpenInv`. -/
theorem SharedOpenInv.init :
    SharedOpenInv ctx { net := ctx.initNet } { corrupt := ctx.C } :=
  ⟨rfl, fun _ _ => by simp, nofun, nofun, fun _ h => by simp at h, fun ⟨_, _, h⟩ => by simp at h,
    ⟨fun _ _ => by simp, nofun⟩⟩

/-- Recording an honest `.openReq` preserves `SharedOpenInv`. -/
theorem SharedOpenInv.insertOpenReq {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} {v : F}
    (hv : stF.dealOutcome = some (some v)) (hdd : i ∈ stF.dealtDelivered) :
    SharedOpenInv ctx st { stF with openReqs := insert i stF.openReqs, honestOpen := true } :=
  { sh with
    openReqDealt := fun j hj => (Finset.mem_insert.mp hj).elim
      (fun h => h.symm ▸ ⟨⟨_, hv⟩, hdd⟩) (sh.openReqDealt j)
    openReqHonest := fun _ => rfl }

/-- Delivering an honest reconstructed value preserves `SharedOpenInv`. -/
theorem SharedOpenInv.deliverOpen {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} {v w : F}
    (hv : stF.dealOutcome = some (some v)) (hw : w = v) :
    SharedOpenInv ctx
      { st with hybrid :=
        { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
      { stF with openDelivered := insert i stF.openDelivered } :=
  { sh with
    openOutSync :=
      ⟨fun j hj => by by_cases hji : j = i <;> simp [hji, sh.openOutSync.1 j hj],
       fun j hj u hu => (eq_or_ne j i).elim
        (fun h => Option.some.inj (by simpa [h] using hu) ▸ hw ▸ hv)
        (fun h => sh.openOutSync.2 j hj u (by simpa [h] using hu))⟩ }

/-- Delivering a deal outcome at honest party `i` preserves `SharedOpenInv`. -/
theorem SharedOpenInv.deliverDeal {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {stH' : ctx.HState} {i : Fin n}
    {b : Bool} {o : Option F} (hoo : stH'.openOut = st.hybrid.openOut)
    (hoth : ∀ j ≠ i, stH'.dealOut j = st.hybrid.dealOut j ∧
      stH'.dealCommit j = st.hybrid.dealCommit j)
    (hpi : stH'.dealOut i = some b) (hold : ∀ x, stF.dealOutcome = some x → x = o)
    (hb0 : b = false → o = none)
    (hb1 : b = true → ∃ Cv v, stH'.dealCommit i = some Cv ∧ o = some v ∧ v • ctx.g = Cv 0) :
    SharedOpenInv ctx { st with hybrid := stH' }
      { stF with dealOutcome := some o, dealtDelivered := insert i stF.dealtDelivered } where
  corruptEq := sh.corruptEq
  dealtMem j hj := (eq_or_ne j i).elim (fun h => by simp [h, hpi])
    fun h => by simp [(hoth j h).1, h, sh.dealtMem j hj]
  dealFalseAbort j hj h := congrArg some <| (eq_or_ne j i).elim
    (fun hji => hb0 (by simpa [hji, hpi] using h))
    (fun hji => (hold _ (sh.dealFalseAbort j hj ((hoth j hji).1 ▸ h))).symm)
  dealTrueOk j hj h := (eq_or_ne j i).elim
    (fun hji => let ⟨Cv, v, hdc, hv, hvg⟩ := hb1 (by simpa [hji, hpi] using h)
      ⟨Cv, v, hji ▸ hdc, congrArg some hv, hvg⟩)
    (fun hji => let ⟨Cv, v, hdc, hv, hvg⟩ := sh.dealTrueOk j hj ((hoth j hji).1 ▸ h)
      ⟨Cv, v, (hoth j hji).2.trans hdc, congrArg some (hold _ hv).symm, hvg⟩)
  openReqDealt j hj :=
    let ⟨⟨v, hv⟩, hdd⟩ := sh.openReqDealt j hj
    ⟨⟨v, congrArg some (hold _ hv).symm⟩, Finset.mem_insert_of_mem hdd⟩
  openReqHonest := sh.openReqHonest
  openOutSync := ⟨fun j hj => hoo ▸ sh.openOutSync.1 j hj,
    fun j hj v h => congrArg some (hold _ (sh.openOutSync.2 j hj v (hoo ▸ h))).symm⟩

private theorem SharedOpenInv.dealTrue_iff {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} (hi : i ∉ ctx.C) :
    st.hybrid.dealOut i = some true ↔
      (∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered :=
  ⟨fun h => let ⟨_, v, _, hv, _⟩ := sh.dealTrueOk i hi h
    ⟨⟨v, hv⟩, (sh.dealtMem i hi).mpr (by simp [h])⟩,
   fun ⟨⟨_, hv⟩, hdd⟩ => by
    rcases h : st.hybrid.dealOut i with _ | (_ | _)
    · exact absurd hdd (by simp [sh.dealtMem i hi, h])
    · exact absurd (hv.symm.trans (sh.dealFalseAbort i hi h)) (by simp)
    · rfl⟩

private theorem SharedOpenInv.partyView_eq {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {j : Fin n} (hj : j ∉ ctx.C) :
    st.hybrid.partyView j = stF.partyView j := by
  dsimp only [VSSHybridState.partyView, VSSState.partyView]
  rcases hoo : st.hybrid.openOut j with _ | v
  · have hnot : j ∉ stF.openDelivered := by simp [sh.openOutSync.1 j hj, hoo]
    rcases hd : st.hybrid.dealOut j with _ | (_ | _)
    · have hnd : j ∉ stF.dealtDelivered := by simp [sh.dealtMem j hj, hd]
      rcases stF.dealOutcome with _ | (_ | _) <;> simp [hnot, hnd]
    · simp [sh.dealFalseAbort j hj hd, sh.dealtMem j hj, hd]
    · obtain ⟨_, v, _, hv, _⟩ := sh.dealTrueOk j hj hd
      simp [hv, hnot, sh.dealtMem j hj, hd]
  · simp [sh.openOutSync.2 j hj v hoo, sh.openOutSync.1 j hj, hoo]

/-- Pointwise update of the honest-party `openReq` indicator upon inserting `i ∉ C`. -/
theorem update_openReq_insert (C : Finset (Fin n)) (f : Fin n → Bool) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) :
    Function.update (fun j => if j ∈ C then f j else decide (j ∈ s)) i true =
      fun j => if j ∈ C then f j else decide (j ∈ insert i s) :=
  funext fun j => by by_cases hji : j = i <;> by_cases hjC : j ∈ C <;> simp_all

/-- Operations interface shared by `InvCorrupt` and `InvHonest` to discharge party-port,
skip-guard, `stepOpen`, and `stepFinishOpen` kernel steps generically. -/
structure SharedOpenOps (ctx : VSSCtx n F G) (Inv : ctx.SState → VSSState n F → Prop)
    (proj : ctx.Proj) : Prop where
  /-- Project to `SharedOpenInv`. -/
  toShared : ∀ {st stF}, Inv st stF → SharedOpenInv ctx st stF
  /-- Field agreement between `proj (st, stF)` and `(st.hybrid, st.net)`. -/
  proj_eq : ∀ st stF, Inv st stF →
    (ctx.dealer ∉ ctx.C → st.hybrid.dealerSent = false → (proj (st, stF)).1.dealerRand = none) ∧
    (proj (st, stF)).1.dealerResolved = st.hybrid.dealerResolved ∧
    (proj (st, stF)).1.checked = st.hybrid.checked ∧
    (proj (st, stF)).1.dealOut = st.hybrid.dealOut ∧
    (proj (st, stF)).1.dealCommit = st.hybrid.dealCommit ∧
    (proj (st, stF)).1.openSent = st.hybrid.openSent ∧
    (proj (st, stF)).1.openOut = st.hybrid.openOut ∧
    (proj (st, stF)).1.openReq =
      (fun j => if j ∈ ctx.C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)) ∧
    (∀ j, (proj (st, stF)).1.partyView j = st.hybrid.partyView j) ∧
    (proj (st, stF)).2.openBcast = st.net.openBcast
  /-- Inserting an honest open request preserves `Inv` and commutes with `proj`. -/
  insertOpenReq : ∀ {st stF i v}, Inv st stF → i ∉ ctx.C →
    stF.dealOutcome = some (some v) → i ∈ stF.dealtDelivered →
    Inv st { stF with openReqs := insert i stF.openReqs, honestOpen := true } ∧
      ({ (proj (st, stF)).1 with
          openReq := Function.update (proj (st, stF)).1.openReq i true },
        (proj (st, stF)).2) =
        proj (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true })
  /-- Delivering an honest open output preserves `Inv` and commutes with `proj`. -/
  deliverOpen : ∀ {st stF i v w}, Inv st stF → i ∉ ctx.C → st.hybrid.dealOut i = some true →
    stF.dealOutcome = some (some v) → w = v →
    let st' := { st with hybrid :=
      { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
    let stF' := { stF with openDelivered := insert i stF.openDelivered }
    Inv st' stF' ∧
      ({ (proj (st, stF)).1 with
          openOut := Function.update (proj (st, stF)).1.openOut i (some w) },
        (proj (st, stF)).2) = proj (st', stF')

private theorem step_party_shared {Inv : ctx.SState → VSSState n F → Prop} {proj : ctx.Proj}
    (ops : SharedOpenOps ctx Inv proj) (i : Fin n) (x : VSSInput F)
    {st : ctx.SState} {stF : VSSState n F} (inv : Inv st stF)
    (hdeal : ∀ m, ctx.dealer ∉ ctx.C → ctx.StepRel Inv proj st stF (.inl (ctx.dealer, .deal m))) :
    ctx.StepRel Inv proj st stF (.inl (i, x)) := by
  have sh := ops.toShared inv
  obtain ⟨-, -, -, hdo, -, -, -, -, hpv, -⟩ := ops.proj_eq st stF inv
  have hreal := closeEval_real_party ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i x
    (proj (st, stF)).1 (proj (st, stF)).2
  by_cases hi : i ∈ ctx.C
  · refine step_of_pure_eq proj none hreal (by simp [hi, Prod.mk.eta]) ?_ inv
    dsimp only [VSSCtx.idealM]
    trans
    · apply closeEval_execMachine_ideal_inl
    simp only [hi, ↓reduceIte, pmf_norm]
    rfl
  cases x with
  | deal m =>
    rcases eq_or_ne i ctx.dealer with rfl | hne
    · exact hdeal m hi
    · exact step_party_honest proj i hi (.deal m) none (by simpa [hi, hne, Prod.mk.eta] using hreal)
        (by simp [VSSState.onInput, hne]) inv
  | poll =>
    exact step_party_honest proj i hi .poll (stF.partyView i)
      (by simpa [hi, hpv i, sh.partyView_eq hi, Prod.mk.eta] using hreal) rfl inv
  | openReq =>
    by_cases hdi : st.hybrid.dealOut i = some true
    · obtain ⟨⟨v, hv⟩, hdd⟩ := (sh.dealTrue_iff hi).mp hdi
      obtain ⟨hInv', hproj'⟩ := ops.insertOpenReq inv hi hv hdd
      exact step_party_honest proj i hi .openReq none
        (by simpa [hi, (congrFun hdo i).trans hdi, hproj'] using hreal)
        (by simp [hi, VSSState.onInput, hv, hdd, sh.corruptEq]) hInv'
    · refine step_party_honest proj i hi .openReq none
        (by simpa [hi, hdo, hdi, Prod.mk.eta] using hreal) ?_ inv
      dsimp only [VSSState.onInput]
      rcases hdoF : stF.dealOutcome with _ | (_ | v)
      · rfl
      · rfl
      · have hnd : i ∉ stF.dealtDelivered :=
          fun hd' => hdi ((sh.dealTrue_iff hi).mpr ⟨⟨v, hdoF⟩, hd'⟩)
        simp [hnd]

private theorem step_open_shared {Inv : ctx.SState → VSSState n F → Prop} {proj : ctx.Proj}
    (ops : SharedOpenOps ctx Inv proj) (i : Fin n) {st : ctx.SState} {stF : VSSState n F}
    (inv : Inv st stF)
    (hactive : i ∉ ctx.C → st.hybrid.openSent i = false → st.hybrid.dealOut i = some true →
      i ∈ stF.openReqs → ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i))))) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨-, -, -, -, -, hos, -, hor, -⟩ := ops.proj_eq st stF inv
  by_cases hskip : i ∈ ctx.C ∨ st.hybrid.openSent i = true ∨ st.hybrid.dealOut i ≠ some true
  · refine step_ack proj
      (closeEval_real_stepOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _) ?_
      (by rcases hskip with h | h | h <;> simp [simHandle, h]) inv
    rcases hskip with hi | hosi | hdoi
    · simp [hi]
    · by_cases hi : i ∈ ctx.C <;> simp [hi, stepOpenPure, hos, hosi]
    · by_cases hi : i ∈ ctx.C
      · simp [hi]
      · have hnr : i ∉ stF.openReqs :=
          fun hm => hdoi ((sh.dealTrue_iff hi).mpr (sh.openReqDealt i hm))
        simp [hi, stepOpenPure, hor, hnr]
  · push Not at hskip
    have hosF' : st.hybrid.openSent i = false := Bool.eq_false_iff.mpr hskip.2.1
    by_cases hmem : i ∈ stF.openReqs
    · exact hactive hskip.1 hosF' hskip.2.2 hmem
    · exact step_open_poll proj i hskip.1 hosF' hskip.2.2
        (by simp [stepOpenPure, hor, hskip.1, hmem])
        (by simp [simOpenCont, VSSState.status, hmem]) inv

private theorem step_finishOpen_shared (hg : ctx.g ≠ 0) {Inv : ctx.SState → VSSState n F → Prop}
    {proj : ctx.Proj} (ops : SharedOpenOps ctx Inv proj) (i : Fin n) {st : ctx.SState}
    {stF : VSSState n F} (inv : Inv st stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨-, -, -, hdo, hdc, -, hoo, hor, -, hopen⟩ := ops.proj_eq st stF inv
  let real := closeEval_real_stepFinishOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i
    (proj (st, stF)).1 (proj (st, stF)).2
  by_cases hskip : i ∈ ctx.C ∨ (st.hybrid.openOut i).isSome
  · exact step_ack proj real
      (by rcases hskip with hi | ho
          · simp [hi]
          · by_cases hi : i ∈ ctx.C <;> simp [hi, stepFinishOpenPure, hoo, ho])
      (by simp [simHandle, hskip]) inv
  obtain ⟨hi, hooF⟩ := not_or.mp hskip
  have hooF' : (st.hybrid.openOut i).isSome = false := Bool.eq_false_iff.mpr hooF
  by_cases hmem : i ∈ stF.openReqs
  · have hdi : st.hybrid.dealOut i = some true := (sh.dealTrue_iff hi).mpr (sh.openReqDealt i hmem)
    obtain ⟨Cv, v, hdci, hv, hvCv⟩ := sh.dealTrueOk i hi hdi
    have hpo : pollOpenMap i (proj (st, stF)).2 = pollOpenMap i st.net :=
      funext fun _ => by simp [pollOpenMap, hopen]
    let k := simFinishOpenCont ctx i Cv st
    have hS : simHandle ctx (.inr (.inl (.stepFinishOpen i))) st =
        ProbOracleComp.query (.inr .poll) >>= k := by simp [simHandle, hi, hooF', hdi, hdci, k]
    cases hrec : reconstructFromOpens ctx.params ctx.g Cv (pollOpenMap i st.net) with
    | none =>
      exact step_poll_ret proj (.stepFinishOpen i) k real
        (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem, (congrFun hdo i).trans hdi,
          (congrFun hdc i).trans hdci, hpo, hrec])
        hS (by simp [k, simFinishOpenCont, VSSState.status, hrec]) inv
    | some w =>
      have hwv : w = v := (smul_left_inj hg).mp (by grind)
      obtain ⟨hInv', hproj'⟩ := ops.deliverOpen inv hi hdi hv hwv
      have hbd : (stF.onBackdoor ctx.dealer ctx.leak (.deliverOpen i)).2 =
          { stF with openDelivered := insert i stF.openDelivered } := by
        simp [VSSState.onBackdoor, hv, sh.openReqHonest ⟨i, hi, hmem⟩,
          (sh.dealtMem i hi).mpr (by simp [hdi]), hmem]
      refine step_of_pure_eq proj (.inr (.inl .ack)) real ?_
        ((step_poll_eval k hS (by
          simp only [k, simFinishOpenCont, VSSState.status, hmem, not_true_eq_false, ↓reduceIte,
            hrec]
          rw [runWith_fvss_backdoor, hbd]
          exact ProbOracleComp.runWith_pure _ _ _)).trans (PMF.pure_map _ _)) hInv'
      have hact : (!(proj (st, stF)).1.openReq i || ((proj (st, stF)).1.openOut i).isSome) =
          false := by simp [hor, hmem, hi, hoo, hooF']
      simp only [stepFinishOpenPure, hi, ↓reduceIte, hact, Bool.false_eq_true,
        (congrFun hdo i).trans hdi, (congrFun hdc i).trans hdci, hpo, hrec, hproj']
  · have hno : (if i ∈ ctx.C then ((proj (st, stF)).1, (proj (st, stF)).2)
        else stepFinishOpenPure ctx.params ctx.g i (proj (st, stF)).1 (proj (st, stF)).2) =
        proj (st, stF) := by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem]
    by_cases hact : ∃ Cv, st.hybrid.dealOut i = some true ∧ st.hybrid.dealCommit i = some Cv
    · obtain ⟨Cv, hdi, hdci⟩ := hact
      exact step_poll_ret proj (.stepFinishOpen i) (simFinishOpenCont ctx i Cv st) real
        (congrArg (PMF.pure ∘ (Sum.inr (Sum.inl VSSHybridNetR.ack), ·)) hno)
        (by simp [simHandle, hi, hooF', hdi, hdci])
        (by simp [simFinishOpenCont, VSSState.status, hmem]) inv
    · exact step_ack proj real hno (by
        rcases hdi : st.hybrid.dealOut i with _ | (_ | _)
        · simp [simHandle, hi, hooF', hdi]
        · simp [simHandle, hi, hooF', hdi]
        · rcases hdci : st.hybrid.dealCommit i with _ | Cv
          · simp [simHandle, hi, hooF', hdi, hdci]
          · exact (hact ⟨Cv, hdi, hdci⟩).elim) inv

/-- Generic kernel-intertwining realization driver given `SharedOpenOps` and the active
deal/network step obligations (skipping corrupt and already-done guards automatically). -/
theorem eval_exec_vssProtocol_eq_of_ops (hg : ctx.g ≠ 0)
    {Inv : ctx.SState → VSSState n F → Prop} {proj : ctx.Proj} (ops : SharedOpenOps ctx Inv proj)
    (hproj : proj ({ net := ctx.initNet }, { corrupt := ctx.C }) = ({}, ctx.initNet))
    (hinit : Inv { net := ctx.initNet } { corrupt := ctx.C })
    (hdeal : ∀ m st stF, Inv st stF → ctx.dealer ∉ ctx.C →
      ctx.StepRel Inv proj st stF (.inl (ctx.dealer, .deal m)))
    (hdealer : ∀ st stF, Inv st stF → ctx.dealer ∉ ctx.C →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealer))))
    (hcheck : ∀ i st stF, Inv st stF → i ∉ ctx.C → st.hybrid.checked i = false →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepPartyCheck i)))))
    (hres : ∀ st stF, Inv st stF → ctx.dealer ∉ ctx.C → st.hybrid.dealerSent = true →
      st.hybrid.dealerResolved = false →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealerResolve))))
    (hfin : ∀ i st stF, Inv st stF → i ∉ ctx.C → st.hybrid.dealOut i = none →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))))
    (hopen : ∀ i st stF, Inv st stF → i ∉ ctx.C → st.hybrid.openSent i = false →
      st.hybrid.dealOut i = some true → i ∈ stF.openReqs →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))))
    (hsub : ∀ subQ st stF, Inv st stF → ctx.StepRel Inv proj st stF (.inr (.inr (.inr subQ))))
    {α : Type} (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR)
      α) : (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  have hstep : ∀ q st stF, Inv st stF → ctx.StepRel Inv proj st stF q := fun q st stF inv => by
    obtain ⟨hds, hdr, hchk, hdo, -⟩ := ops.proj_eq st stF inv
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact step_party_shared ops i x inv fun m hd => hdeal m st stF inv hd
    · exact step_pure proj (.inl none)
        (closeEval_real_routed_party ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i x _ _)
        rfl rfl inv
    · by_cases hd : ctx.dealer ∈ ctx.C
      · exact step_pure proj (.inr (.inl .ack))
          (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
          (by simp [hd]) (by simp [simHandle, simStepDealer, hd]) inv
      · exact hdealer st stF inv hd
    · by_cases hskip : i ∈ ctx.C ∨ st.hybrid.checked i = true
      · exact step_ack proj
          (closeEval_real_stepPartyCheck ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
          (by by_cases hi : i ∈ ctx.C <;> simp_all [stepPartyCheckPure])
          (by rcases hskip with h | h <;> simp [simHandle, simStepPartyCheck, h]) inv
      · exact hcheck i st stF inv (not_or.mp hskip).1 (Bool.eq_false_iff.mpr (not_or.mp hskip).2)
    · by_cases hskip : ctx.dealer ∈ ctx.C ∨ st.hybrid.dealerResolved = true ∨ !st.hybrid.dealerSent
      · exact step_ack proj
          (closeEval_real_stepDealerResolve ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
          (by
            by_cases hd : ctx.dealer ∈ ctx.C
            · simp [hd]
            · rcases hskip with h | h | h
              · exact (hd h).elim
              · simp [hd, stepDealerResolvePure, hdr, h]
              · simp [hd, stepDealerResolvePure,
                  hds hd (Bool.eq_false_iff.mpr (by simpa using h))])
          (by rcases hskip with h | h | h <;> simp [simHandle, simStepDealerResolve, h]) inv
      · push Not at hskip
        exact hres st stF inv hskip.1 (by simpa using hskip.2.2) (Bool.eq_false_iff.mpr hskip.2.1)
    · by_cases hskip : i ∈ ctx.C ∨ (st.hybrid.dealOut i).isSome
      · exact step_ack proj
          (closeEval_real_stepFinishDeal ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
          (by by_cases hi : i ∈ ctx.C <;> simp_all [stepFinishDealPure])
          (by simp [simHandle, simStepFinishDeal, hskip]) inv
      · exact hfin i st stF inv (not_or.mp hskip).1
          (Option.not_isSome_iff_eq_none.mp (not_or.mp hskip).2)
    · exact step_open_shared ops i inv fun hi hos hdo hmem => hopen i st stF inv hi hos hdo hmem
    · exact step_finishOpen_shared hg ops i inv
    · exact hsub subQ st stF inv
  refine Machine.eval_run_eq_of_kernel ctx.realM ctx.idealM (fun s => Inv s.1 s.2)
    (fun s => PMF.pure (proj s)) (fun q s hs => (hstep q s.1 s.2 hs).1)
    (fun q s hs => (hstep q s.1 s.2 hs).2) ?_ ?_ program
  · uc_norm [VSSCtx.realM, VSSCtx.idealM, corruptRouter, vssProtocol, compose, vssHybrid,
      hybridWrap, fvssNet, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      fvssCommitted, fvss, IdealFunctionality.toProtocol, hproj]
  · intro s hs
    uc_norm [VSSCtx.idealM, execMachine, Machine.comp, fvssCommitted, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight] at hs
    exact (PMF.mem_support_pure_iff _ _).mp hs ▸ hinit

end KernelBridge

/-! ### 3. Shared broadcast-latch helpers (`HonestBcast` and `NetStepRel`) -/

section NetStep

variable {n : ℕ} {F G : Type}

/-- Honest-sender broadcast invariant: `senderCorrupt = false` and any latched outcome equals
`some m` for the submitted message `m`. -/
@[expose] def HonestBcast {M : Type} (b : BroadcastState n M) : Prop :=
  b.senderCorrupt = false ∧
    ∀ v, b.outcome = some v → ∃ m, b.submitted = some m ∧ v = some m

/-- An initial broadcast channel for an honest sender satisfies `HonestBcast`. -/
theorem HonestBcast.init {M : Type} {C : Finset (Fin n)} {sender : Fin n} (hs : sender ∉ C) :
    HonestBcast (n := n) (M := M) { senderCorrupt := decide (sender ∈ C) } :=
  ⟨by simp [hs], fun _ h => by simp at h⟩

/-- `HonestBcast` is preserved across any `BroadcastStepRel` transition. -/
theorem HonestBcast.of_stepRel {M : Type} {b b' : BroadcastState n M}
    (h : HonestBcast b) (hr : BroadcastStepRel b b') : HonestBcast b' :=
  ⟨hr.honest_iff.mpr h.1, hr.honest_outcome h.1 h.2⟩

/-- An honest broadcast with `submitted = none` has `outcome = none`. -/
theorem HonestBcast.outcome_eq_none {M : Type} {b : BroadcastState n M}
    (h : HonestBcast b) (hsub : b.submitted = none) : b.outcome = none := by
  by_contra hne
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨_, hm, _⟩ := h.2 v hv
  simp [hsub] at hm

/-- Simultaneous `BroadcastStepRel` monotonicity across `commitBcast`, `complainBcast`, and
`resolveBcast`. -/
@[expose] def NetStepRel {t : ℕ} (s₁ s₂ : VSSNetState n F G t) : Prop :=
  BroadcastStepRel s₁.commitBcast s₂.commitBcast ∧
    (∀ k, BroadcastStepRel (s₁.complainBcast k) (s₂.complainBcast k)) ∧
    BroadcastStepRel s₁.resolveBcast s₂.resolveBcast

/-- Reflexivity of `NetStepRel`. -/
theorem NetStepRel.refl {t : ℕ} (s : VSSNetState n F G t) : NetStepRel s s :=
  ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
    SubmitLatchRel.refl _ _ _ _⟩

/-- Transitivity of `NetStepRel`. -/
theorem NetStepRel.trans {t : ℕ} {s₁ s₂ s₃ : VSSNetState n F G t}
    (h₁₂ : NetStepRel s₁ s₂) (h₂₃ : NetStepRel s₂ s₃) : NetStepRel s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k => (h₁₂.2.1 k).trans (h₂₃.2.1 k), h₁₂.2.2.trans h₂₃.2.2⟩

/-- Once every complaint broadcast outcome is set, `NetStepRel` preserves every outcome and
the decoded complaint map verbatim. -/
theorem NetStepRel.complainOutcome_eq {t : ℕ} {s₁ s₂ : VSSNetState n F G t}
    (hm : NetStepRel s₁ s₂) (hks : ∀ j, (s₁.complainBcast j).outcome.isSome) :
    (∀ j, (s₂.complainBcast j).outcome.isSome) ∧
      (fun j => (s₂.complainBcast j).outcome.getD none) =
        fun j => (s₁.complainBcast j).outcome.getD none :=
  let heq : ∀ j, (s₂.complainBcast j).outcome = (s₁.complainBcast j).outcome := fun j =>
    let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks j)
    ((hm.2.1 j).outcome_mono v hv).trans hv.symm
  ⟨fun j => heq j ▸ hks j, funext fun j => congrArg (·.getD none) (heq j)⟩

end NetStep

section NetStepCtx

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  {ctx : VSSCtx n F G}

/-- Every routed subroutine-network transition satisfies `NetStepRel`. -/
theorem netStepRel_stepRouted {t : ℕ}
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)) (s : VSSNetState n F G t) :
    NetStepRel s (s.stepRouted ctx.dealer ctx.codec ctx.C q).2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · simpa [NetStepRel, VSSNetState.stepRouted_inl, hi] using
        vssNet_onInput_broadcastStepRel ctx.dealer ctx.codec i x s
    · simp [VSSNetState.stepRouted_inl, hi, NetStepRel.refl]
  · cases bq with
    | commitB q => exact ⟨broadcastStepRel_onBackdoor q s.commitBcast, (NetStepRel.refl s).2⟩
    | complainB j q =>
      exact ⟨(NetStepRel.refl s).1,
        SubmitLatchRel.update s.complainBcast j (broadcastStepRel_onBackdoor q (s.complainBcast j)),
        (NetStepRel.refl s).2.2⟩
    | resolveB q =>
      exact ⟨(NetStepRel.refl s).1, (NetStepRel.refl s).2.1,
        broadcastStepRel_onBackdoor q s.resolveBcast⟩
    | shareB _ _ | openB _ _ => exact NetStepRel.refl s

/-- Routed subroutine-network queries never modify an honest party's `complainBcast.submitted`. -/
theorem stepRouted_complainBcast_submitted (subQ : ctx.SubQ) {stN : ctx.NState}
    {j : Fin n} (hj : j ∉ ctx.C) :
    ((ctx.stepNet subQ stN).2.complainBcast j).submitted = (stN.complainBcast j).submitted := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · simpa [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi] using
        (vssNet_onInput_ne_submitted ctx.dealer ctx.codec hi x stN).1 j hj
    · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi]
  · cases bq with
    | complainB k q =>
      rcases eq_or_ne j k with rfl | hkj
      · simpa [VSSCtx.stepNet, VSSNetState.stepRouted_inr, VSSNetState.onBackdoor] using
          BroadcastState.onBackdoor_submitted_eq q (stN.complainBcast j)
      · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inr, VSSNetState.onBackdoor, hkj]
    | _ => simp [VSSCtx.stepNet, VSSNetState.stepRouted_inr, VSSNetState.onBackdoor]

end NetStepCtx

end Cslib.Crypto.Protocols.UC.UCVSS.Internal
