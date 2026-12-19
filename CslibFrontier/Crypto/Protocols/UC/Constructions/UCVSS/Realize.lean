/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact `0`-Error UC Simulation of `fvssCommitted` by `vssProtocol`

This module constructs the constant `2`-call dummy-adversary simulator `vssSim` and proves exact
`0`-error execution equality (`eval_exec_vssProtocol_eq_ideal`) between the `(fsmt, fbc)`-hybrid
Feldman VSS protocol `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) with `dummyAdversary` and
the committed-secret ideal VSS functionality `fvssCommitted`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) with `vssSim` in this library's
statistical, call-bounded, static-corruption, pull-only UC port model (`#6043`, `#11047`).

## Model and scope

* **Statistical, call-bounded port model (`#6043`, `#11047`).** Participants have unbounded local
  computation; call budgets (`vssSim_isBounded`, `Machine.IsBounded`) count external oracle queries
  and private random samples only. Corruptions `C : Finset (Fin n)` are static, and message
  delivery is pull-only.
* **Corruption bounds (`dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`).** When the dealer is honest (`dealer ∉ C`),
  `vssSim` samples uniform shares on a `params.threshold`-element superset `T ⊇ C`, interpolates
  the unique Feldman commitment vector `Shamir.Feldman.interpCoeffCommitOfShares` from
  `stS.submittedLeak = some (s • g)` and those shares, and answers honest-party openings using
  `stS.openedSecret`. When the dealer is
  corrupt (`dealer ∈ C`), `vssSim` extracts the committed secret from the
  `n - C.card ≥ params.threshold + 1` verified honest shares.
* **Early-open limitation of `fvssCommitted` (`#11047`).** As documented in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`, `fvssCommitted` unlocks
  `openedSecret` on the **first single honest `.openReq`** after `.deliverDeal` without tracking a
  threshold `t` in the functionality itself; thus `simOpenCont` gives full `(n, t)`-threshold
  privacy (no leakage beyond `s • g`, which uniquely determines `s` when `g ≠ 0` in the
  unbounded-computation statistical model) during dealing and at maximal corruption
  `C.card = params.threshold`, and strictly weaker partial-open privacy when
  `C.card < params.threshold`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim`: constant `2`-call dummy-adversary simulator against
  `fvssCommitted`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_isBounded`: every activation of `vssSim` makes at most
  `2` calls (counting backdoor queries and private coin samples).
* `Cslib.Crypto.Protocols.UC.UCVSS.eval_exec_vssProtocol_eq_ideal`: exact `0`-error execution
  equality between `corruptRouter C (vssProtocol ...)` and `execMachine (fvssCommitted ...) vssSim`
  for every environment program whenever `dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and dummy-adversary
  completeness.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
-/

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Crypto.Protocols.UC

attribute [local simp] VSSNetState.stepRouted_inr

/-! ### 1. Simulator `vssSim` and its `2`-call bound -/

private structure VSSCtx (n : ℕ) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] where
  dealer : Fin n
  params : Shamir.Params F (Fin n)
  g : G
  codec : ShareCodec F
  κ : ℕ
  C : Finset (Fin n)

private structure VSSSimState (n : ℕ) (F G : Type) [Field F]
    (params : Shamir.Params F (Fin n)) : Type where
  hybrid : VSSHybridState n F G params := {}
  net : VSSNetState n F G params.threshold
  simTShares : Option (Fin n → F) := none

private abbrev vssBackSpec (n : ℕ) (F G : Type) :
    OracleSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) :=
  netSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G))

private abbrev VSSFullR (n : ℕ) (F G : Type) (t : ℕ) :=
  RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)

private abbrev VSSSimComp (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) :=
  ProbOracleComp (vssBackSpec n F G) (VSSFullR n F G params.threshold × VSSSimState n F G params)

private noncomputable def vssSimT {n : ℕ} {F : Type} [Field F] (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) : Finset (Fin n) :=
  if hC : C.card ≤ params.threshold then
    Classical.choose (Finset.exists_superset_card_eq hC
      (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))
  else ∅

private theorem vssSimT_spec {n : ℕ} {F : Type} [Field F] {params : Shamir.Params F (Fin n)}
    {C : Finset (Fin n)} (hC : C.card ≤ params.threshold) :
    C ⊆ vssSimT params C ∧ (vssSimT params C).card = params.threshold := by
  dsimp only [vssSimT]
  split_ifs
  exact Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))

section SimDefs

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]

private noncomputable abbrev VSSCtx.T (ctx : VSSCtx n F G) := vssSimT ctx.params ctx.C
private def VSSCtx.leak (ctx : VSSCtx n F G) : F → G := fun s => s • ctx.g
private abbrev VSSCtx.HState (ctx : VSSCtx n F G) := VSSHybridState n F G ctx.params
private abbrev VSSCtx.NState (ctx : VSSCtx n F G) := VSSNetState n F G ctx.params.threshold
private abbrev VSSCtx.SState (ctx : VSSCtx n F G) := VSSSimState n F G ctx.params
private abbrev VSSCtx.Proj (ctx : VSSCtx n F G) :=
  ctx.SState × VSSState n F → ctx.HState × ctx.NState
private abbrev VSSCtx.InvPred (ctx : VSSCtx n F G) := ctx.SState → VSSState n F → Prop
private abbrev VSSCtx.FullQ (ctx : VSSCtx n F G) :=
  RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G ctx.params.threshold)
private abbrev VSSCtx.FullR (ctx : VSSCtx n F G) := VSSFullR n F G ctx.params.threshold
private abbrev VSSCtx.SubQ (ctx : VSSCtx n F G) :=
  RoutedNetQ n (VSSSubIn n F G ctx.params.threshold) (VSSNetBackQ n F G ctx.params.threshold)
private abbrev VSSCtx.SimComp (ctx : VSSCtx n F G) := VSSSimComp n F G ctx.params
private abbrev VSSCtx.initNet (ctx : VSSCtx n F G) : ctx.NState :=
  VSSNetState.init n ctx.dealer F G ctx.params.threshold ctx.κ ctx.C
private abbrev VSSCtx.netIn (ctx : VSSCtx n F G) (i : Fin n)
    (x : VSSSubIn n F G ctx.params.threshold) (s : ctx.NState) := s.onInput ctx.dealer ctx.codec i x
private abbrev VSSCtx.stepNet (ctx : VSSCtx n F G) (q : ctx.SubQ) (s : ctx.NState) :=
  s.stepRouted ctx.dealer ctx.codec ctx.C q
private abbrev VSSCtx.stepFin (ctx : VSSCtx n F G) (i : Fin n) (h : ctx.HState) (s : ctx.NState) :=
  stepFinishDealPure ctx.dealer ctx.params ctx.g ctx.codec i h s

private noncomputable def honestShareAtDeal (ctx : VSSCtx n F G) (i : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) (j : Fin n) : F :=
  let rc := ctx.netIn i .pollCommit stN
  let compl := (pollComplainMap i rc.2).getD (fun _ => none)
  if compl j == some true then
    match (ctx.netIn i .pollResolve rc.2).1 with
    | some (.resolveOut (.delivered (some rm))) => (rm j).getD 0
    | _ => 0
  else (stH.partyShare j).getD 0

private noncomputable def extractCorruptSecret (ctx : VSSCtx n F G) (i : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) : F :=
  Shamir.reconstruct ctx.params (Finset.univ \ ctx.C) fun j =>
    honestShareAtDeal ctx i stH stN j.val

private noncomputable def simStepDealerCont (ctx : VSSCtx n F G) (st : ctx.SState) :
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

private noncomputable def simStepDealer (ctx : VSSCtx n F G) (st : ctx.SState) : ctx.SimComp :=
  if ctx.dealer ∈ ctx.C then pure (.inr (.inl .ack), st)
  else if st.hybrid.dealerSent then
    pure (.inr (.inl .ack),
      { st with net := flushSharesNet ctx.dealer ctx.codec (List.finRange n) st.net })
  else ProbOracleComp.query (.inr .poll) >>= simStepDealerCont ctx st

private def simStepPartyCheck (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) : ctx.SState :=
  if i ∈ ctx.C || st.hybrid.checked i then st
  else if ctx.dealer ∈ ctx.C then
    let p := stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
    { st with hybrid := p.1, net := p.2 }
  else
    let rc := ctx.netIn i .pollCommit st.net
    let rs := ctx.netIn i .recvShare rc.2
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some _))), some (.shareOut _) =>
      { st with
          hybrid := { st.hybrid with checked := Function.update st.hybrid.checked i true }
          net := (ctx.netIn i (.sendComplain false) rs.2).2 }
    | _, _ => { st with net := rs.2 }

private def simStepDealerResolve (ctx : VSSCtx n F G) (st : ctx.SState) : ctx.SState :=
  if ctx.dealer ∈ ctx.C || st.hybrid.dealerResolved || !st.hybrid.dealerSent then st
  else match st.simTShares, pollComplainMap ctx.dealer st.net with
    | some σT, some compl =>
      if hasComplaint compl then
        let resMap : Fin n → Option F := fun j =>
          if compl j == some true then some (σT j) else none
        { st with
            hybrid := { st.hybrid with dealerResolved := true }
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
        else .corruptDeal none)
        i { st with hybrid := p.1, net := p.2 }

private noncomputable def simOpenCont (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp
  | .inr (.status stS) =>
    let sendOpen (σ : F) : ctx.SimComp :=
      return (.inr (.inl .ack),
        { st with
            hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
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
          let rCoins := Shamir.interpCoeffs ctx.params ctx.T hT.le s fun j => σT j.val
          sendOpen (Shamir.share ctx.params rCoins s i)
        else return (.inr (.inl .ack), st)
      | _, _ => return (.inr (.inl .ack), st)
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepOpen (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) :
    ctx.SimComp :=
  if i ∈ ctx.C || st.hybrid.openSent i || st.hybrid.dealOut i != some true then
    pure (.inr (.inl .ack), st)
  else ProbOracleComp.query (.inr .poll) >>= simOpenCont ctx i st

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

private noncomputable def simStepFinishOpen (ctx : VSSCtx n F G) (i : Fin n) (st : ctx.SState) :
    ctx.SimComp :=
  if i ∈ ctx.C || (st.hybrid.openOut i).isSome then pure (.inr (.inl .ack), st)
  else match st.hybrid.dealOut i, st.hybrid.dealCommit i with
    | some true, some C_vec =>
      ProbOracleComp.query (.inr .poll) >>= simFinishOpenCont ctx i C_vec st
    | _, _ => pure (.inr (.inl .ack), st)

end SimDefs

private theorem isQueryBounded_poll_status {n : ℕ} {F G α : Type}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ProbOracleComp (vssBackSpec n F G) α)
    (h1 : ∀ x, OracleComp.IsQueryBounded (k (.inl x)) 1)
    (h2 : OracleComp.IsQueryBounded (k (.inr .ack)) 1)
    (hstatus : ∀ stS, OracleComp.IsQueryBounded (k (.inr (.status stS))) 1) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := vssBackSpec n F G) (Sum.inr VSSBackQ.poll) >>= k) 2 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r =>
    match r with
    | .inr (.status stS) => hstatus stS
    | .inl x => h1 x
    | .inr .ack => h2

public section

/-- Constant `2`-call dummy-adversary simulator for `vssProtocol` realizing `fvssCommitted`. -/
noncomputable def vssSim (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G)) :=
  fun κ C =>
    let ctx : VSSCtx n F G := ⟨dealer, params, g, codec, κ, C⟩
    { State := ctx.SState
      init := pure { net := ctx.initNet }
      handle := fun q st =>
        match q with
        | .inl _ => pure (.inl none, st)
        | .inr (.inr subQ) =>
          let res := ctx.stepNet subQ st.net
          pure (.inr (.inr res.1), { st with net := res.2 })
        | .inr (.inl .stepDealer) => simStepDealer ctx st
        | .inr (.inl (.stepPartyCheck i)) => pure (.inr (.inl .ack), simStepPartyCheck ctx i st)
        | .inr (.inl .stepDealerResolve) => pure (.inr (.inl .ack), simStepDealerResolve ctx st)
        | .inr (.inl (.stepFinishDeal i)) => simStepFinishDeal ctx i st
        | .inr (.inl (.stepOpen i)) => simStepOpen ctx i st
        | .inr (.inl (.stepFinishOpen i)) => simStepFinishOpen ctx i st }

/-- Every activation of `vssSim` makes at most `2` calls (counting backdoor queries and coins). -/
theorem vssSim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) :
    (vssSim n dealer F G params g codec κ C).IsBounded 2 := by
  refine ⟨.pure _ _, fun q st => ?_⟩
  rcases q with p | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ <;> try exact .pure _ 2
  · dsimp only [vssSim, StateT.run, simStepDealer]
    split_ifs <;> try exact .pure _ 2
    refine isQueryBounded_poll_status _ (fun _ => .pure _ 1) (.pure _ 1) fun stS => ?_
    dsimp only [simStepDealerCont]
    cases stS.submittedLeak
    · exact .pure _ 1
    · exact (Machine.isQueryBounded_sample (by
          simp only [OracleComp.IsQueryBounded, ProbComp.uniform, PFunctor.FreeM.map_eq_map,
            OracleComp.isCostBounded_map_iff]
          exact .query _)).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [vssSim, StateT.run, simStepFinishDeal]
    by_cases h : (decide (i ∈ C) || (st.hybrid.dealOut i).isSome) = true
    · simp only [h, ↓reduceIte]
      exact .pure _ 2
    · simp only [h]
      cases (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i
      · exact .pure _ 2
      · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [vssSim, StateT.run, simStepOpen]
    split_ifs <;> try exact .pure _ 2
    refine isQueryBounded_poll_status _ (fun _ => .pure _ 1) (.pure _ 1) fun stS => ?_
    dsimp only [simOpenCont]
    by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq] <;> try exact .pure _ 1
    by_cases hC : dealer ∈ C <;> simp only [hC, ↓reduceIte]
    · cases st.hybrid.partyShare i <;> exact .pure _ 1
    · cases stS.openedSecret <;> cases st.simTShares <;> try exact .pure _ 1
      split_ifs <;> exact .pure _ 1
  · dsimp only [vssSim, StateT.run, simStepFinishOpen]
    split_ifs <;> try exact .pure _ 2
    rcases st.hybrid.dealOut i with _ | (_ | _) <;> try exact .pure _ 2
    rcases st.hybrid.dealCommit i with _ | Cv <;> try exact .pure _ 2
    refine isQueryBounded_poll_status _ (fun _ => .pure _ 1) (.pure _ 1) fun stS => ?_
    dsimp only [simFinishOpenCont]
    by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq] <;> try exact .pure _ 1
    cases reconstructFromOpens params g Cv (pollOpenMap i st.net)
    · exact .pure _ 1
    · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

end -- public section

/-! ### 2. Shared ideal-step evaluation, kernel bridge, and `SharedOpenInv` -/

section KernelBridge

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]

private noncomputable abbrev VSSCtx.realM (ctx : VSSCtx n F G) :=
  corruptRouter ctx.C (vssProtocol n ctx.dealer F G ctx.params ctx.g ctx.codec ctx.κ ctx.C)

private noncomputable abbrev VSSCtx.idealM (ctx : VSSCtx n F G) :=
  execMachine (fvssCommitted n ctx.dealer F G ctx.g).toProtocol
    (vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec) ctx.κ ctx.C

private noncomputable abbrev VSSCtx.idealOr (ctx : VSSCtx n F G) :=
  idealNetOracle (fvssCommitted n ctx.dealer F G ctx.g) ctx.C

private noncomputable abbrev VSSCtx.simH (ctx : VSSCtx n F G) (q : ctx.FullQ) (st : ctx.SState) :
    ctx.SimComp :=
  ((vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec ctx.κ ctx.C).handle q).run st

private abbrev VSSCtx.StepRel (ctx : VSSCtx n F G) (Inv : ctx.InvPred) (proj : ctx.Proj)
    (st : ctx.SState) (stF : VSSState n F) (q : Fin n × VSSInput F ⊕ ctx.FullQ) : Prop :=
  (PMF.pure (proj (st, stF))).bind (fun s₁ =>
      Machine.closeEval ((ctx.realM.handle q).run s₁)) =
    (Machine.closeEval ((ctx.idealM.handle q).run (st, stF))).bind
      (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)) ∧
  ∀ y ∈ (Machine.closeEval ((ctx.idealM.handle q).run (st, stF))).support, Inv y.2.1 y.2.2

variable {ctx : VSSCtx n F G}

@[local simp] private theorem simH_stepDealer (st : ctx.SState) :
    ctx.simH (.inr (.inl .stepDealer)) st = simStepDealer ctx st := rfl

@[local simp] private theorem simH_stepPartyCheck (i : Fin n) (st : ctx.SState) :
    ctx.simH (.inr (.inl (.stepPartyCheck i))) st =
      pure (.inr (.inl .ack), simStepPartyCheck ctx i st) := rfl

@[local simp] private theorem simH_stepDealerResolve (st : ctx.SState) :
    ctx.simH (.inr (.inl .stepDealerResolve)) st =
      pure (.inr (.inl .ack), simStepDealerResolve ctx st) := rfl

@[local simp] private theorem simH_stepFinishDeal (i : Fin n) (st : ctx.SState) :
    ctx.simH (.inr (.inl (.stepFinishDeal i))) st = simStepFinishDeal ctx i st := rfl

@[local simp] private theorem simH_stepOpen (i : Fin n) (st : ctx.SState) :
    ctx.simH (.inr (.inl (.stepOpen i))) st = simStepOpen ctx i st := rfl

@[local simp] private theorem simH_stepFinishOpen (i : Fin n) (st : ctx.SState) :
    ctx.simH (.inr (.inl (.stepFinishOpen i))) st = simStepFinishOpen ctx i st := rfl

private theorem runWith_fvss_pure {α : Type} (a : α) (stF : VSSState n F) :
    ProbOracleComp.runWith ctx.idealOr (pure a) stF = PMF.pure (a, stF) :=
  ProbOracleComp.runWith_pure _ a stF

private theorem runWith_fvss_sample_map {α β : Type} (c : ProbComp α) (f : α → β)
    (stF : VSSState n F) :
    ProbOracleComp.runWith ctx.idealOr (f <$> ProbOracleComp.sample c) stF =
      c.eval.map fun a => (f a, stF) :=
  (ProbOracleComp.runWith_map _ f _ stF).trans <|
    (congrArg (PMF.map _) (ProbOracleComp.runWith_sample _ c stF)).trans (PMF.map_comp _ _ _)

private theorem runWith_fvss_backdoor (bq : VSSBackQ n F) {α : Type}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ProbOracleComp (vssBackSpec n F G) α)
    (stF : VSSState n F) :
    ProbOracleComp.runWith ctx.idealOr (ProbOracleComp.query (.inr bq) >>= k) stF =
      ProbOracleComp.runWith ctx.idealOr (k (.inr (stF.onBackdoor ctx.dealer ctx.leak bq).1))
        (stF.onBackdoor ctx.dealer ctx.leak bq).2 :=
  (ProbOracleComp.runWith_bind _ _ k stF).trans <|
    (congrArg (PMF.bind · _) (ProbOracleComp.runWith_query _ (Sum.inr bq) stF)).trans <| by
      simp only [VSSCtx.idealOr, idealNetOracle_inr, fvssCommitted, fvss, StateT.run,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
      rfl

private theorem step_of_pure_eq {Inv : ctx.InvPred} (proj : ctx.Proj)
    {q : Fin n × VSSInput F ⊕ ctx.FullQ} {st st' : ctx.SState} {stF stF' : VSSState n F}
    (r : execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR q)
    {realEval : PMF (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR q ×
      (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle q).run (proj (st, stF))) = realEval)
    (hL : realEval = PMF.pure (r, proj (st', stF')))
    (hR : Machine.closeEval ((ctx.idealM.handle q).run (st, stF)) = PMF.pure (r, (st', stF')))
    (hInv : Inv st' stF') : ctx.StepRel Inv proj st stF q := by
  refine ⟨?_, fun y hy => ?_⟩
  · uc_norm [hClose.trans hL, hR]
  · obtain rfl : y = (r, (st', stF')) := (PMF.mem_support_pure_iff _ _).mp (hR ▸ hy)
    exact hInv

private theorem step_pure {Inv : ctx.InvPred} (proj : ctx.Proj) {q : ctx.FullQ}
    {st st' : ctx.SState} {stF : VSSState n F} (r : ctx.FullR)
    {realEval : PMF (ctx.FullR × (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr q)).run (proj (st, stF))) = realEval)
    (hL : realEval = PMF.pure (r, proj (st', stF)))
    (hS : ctx.simH q st = pure (r, st')) (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr q) :=
  step_of_pure_eq proj r hClose hL
    ((closeEval_execMachine_ideal_inr (fvssCommitted n ctx.dealer F G ctx.g)
      (vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec) ctx.κ ctx.C q st stF).trans <|
      (congrArg (PMF.map _) ((congrArg (ProbOracleComp.runWith _ · stF) hS).trans
        (runWith_fvss_pure _ stF))).trans (PMF.pure_map _ _)) hInv

private theorem step_poll_eval {q : VSSHybridNetQ n} {st : ctx.SState} {stF : VSSState n F}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp)
    (hS : ctx.simH (.inr (.inl q)) st = ProbOracleComp.query (.inr .poll) >>= k)
    {d : PMF ((ctx.FullR × ctx.SState) × VSSState n F)}
    (hk : ProbOracleComp.runWith ctx.idealOr (k (.inr (.status (stF.status ctx.leak)))) stF = d) :
    Machine.closeEval ((ctx.idealM.handle (.inr (.inr (.inl q)))).run (st, stF)) =
      d.map fun x => (x.1.1, x.1.2, x.2) :=
  (closeEval_execMachine_ideal_inr (fvssCommitted n ctx.dealer F G ctx.g)
    (vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec) ctx.κ ctx.C (.inr (.inl q)) st stF).trans
    <| congrArg (PMF.map _) <| (congrArg (ProbOracleComp.runWith _ · stF) hS).trans <|
      (runWith_fvss_backdoor .poll k stF).trans hk

private theorem step_poll_ret {Inv : ctx.InvPred} (proj : ctx.Proj) (q : VSSHybridNetQ n)
    {st st' : ctx.SState} {stF : VSSState n F}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ctx.SimComp)
    {realEval : PMF (ctx.FullR × (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr (.inr (.inl q)))).run (proj (st, stF))) =
      realEval)
    (hL : realEval = PMF.pure (.inr (.inl .ack), proj (st', stF)))
    (hS : ctx.simH (.inr (.inl q)) st = ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status ctx.leak))) = pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl q))) :=
  step_of_pure_eq proj (.inr (.inl .ack)) hClose hL
    ((step_poll_eval k hS (by rw [hk, runWith_fvss_pure])).trans (PMF.pure_map _ _)) hInv

private theorem step_two_backdoor {Inv : ctx.InvPred} (proj : ctx.Proj) (q : VSSHybridNetQ n)
    {st st' : ctx.SState} {stF stF' : VSSState n F} (bq₁ bq₂ : VSSBackQ n F)
    {realEval : PMF (ctx.FullR × (ctx.HState × ctx.NState))}
    (hClose : Machine.closeEval ((ctx.realM.handle (.inr (.inr (.inl q)))).run (proj (st, stF))) =
      realEval)
    (hL : realEval = PMF.pure (.inr (.inl .ack), proj (st', stF')))
    (hS : ctx.simH (.inr (.inl q)) st = (do
      let _ ← ProbOracleComp.query (.inr bq₁)
      let _ ← ProbOracleComp.query (.inr bq₂)
      return (.inr (.inl .ack), st')))
    (hF : ((stF.onBackdoor ctx.dealer ctx.leak bq₁).2.onBackdoor ctx.dealer ctx.leak bq₂).2 = stF')
    (hInv : Inv st' stF') : ctx.StepRel Inv proj st stF (.inr (.inr (.inl q))) :=
  step_of_pure_eq proj (.inr (.inl .ack)) hClose hL
    ((closeEval_execMachine_ideal_inr (fvssCommitted n ctx.dealer F G ctx.g)
      (vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec) ctx.κ ctx.C (.inr (.inl q)) st stF).trans
      <| (congrArg (PMF.map _) ((congrArg (ProbOracleComp.runWith _ · stF) hS).trans <|
        (runWith_fvss_backdoor bq₁ _ stF).trans <|
          (runWith_fvss_backdoor bq₂ _ _).trans (runWith_fvss_pure _ _))).trans <|
        (PMF.pure_map _ _).trans (by
          dsimp only
          rw [hF]
          rfl)) hInv

private theorem step_check {Inv : ctx.InvPred} (proj : ctx.Proj) (i : Fin n)
    {st st' : ctx.SState} {stF : VSSState n F}
    (hL : (if i ∈ ctx.C then proj (st, stF) else
        stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i (proj (st, stF)).1
          (proj (st, stF)).2) = proj (st', stF))
    (hS : simStepPartyCheck ctx i st = st') (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepPartyCheck i)))) :=
  step_pure proj (.inr (.inl .ack))
    (closeEval_real_stepPartyCheck ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) hL) (by simp [hS]) hInv

private theorem step_resolve {Inv : ctx.InvPred} (proj : ctx.Proj)
    {st st' : ctx.SState} {stF : VSSState n F}
    (hL : (if ctx.dealer ∈ ctx.C then proj (st, stF) else
        stepDealerResolvePure ctx.dealer ctx.params ctx.codec (proj (st, stF)).1
          (proj (st, stF)).2) = proj (st', stF))
    (hS : simStepDealerResolve ctx st = st') (hInv : Inv st' stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealerResolve))) :=
  step_pure proj (.inr (.inl .ack))
    (closeEval_real_stepDealerResolve ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
    (congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) hL) (by simp [hS]) hInv

private theorem step_fin_pure {Inv : ctx.InvPred} (proj : ctx.Proj) (i : Fin n)
    {st st' : ctx.SState} {stF : VSSState n F}
    (hL : (if i ∈ ctx.C then proj (st, stF) else
        ctx.stepFin i (proj (st, stF)).1 (proj (st, stF)).2) = proj (st', stF))
    (hS : ctx.simH (.inr (.inl (.stepFinishDeal i))) st = pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))) :=
  step_pure proj (.inr (.inl .ack))
    (closeEval_real_stepFinishDeal ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) hL) hS hInv

private theorem step_fin_backdoor {Inv : ctx.InvPred} (proj : ctx.Proj) (i : Fin n)
    {st st' : ctx.SState} {stF stF' : VSSState n F} (bq₁ bq₂ : VSSBackQ n F)
    (hL : (if i ∈ ctx.C then proj (st, stF) else
        ctx.stepFin i (proj (st, stF)).1 (proj (st, stF)).2) = proj (st', stF'))
    (hS : ctx.simH (.inr (.inl (.stepFinishDeal i))) st = (do
      let _ ← ProbOracleComp.query (.inr bq₁)
      let _ ← ProbOracleComp.query (.inr bq₂)
      return (.inr (.inl .ack), st')))
    (hF : ((stF.onBackdoor ctx.dealer ctx.leak bq₁).2.onBackdoor ctx.dealer ctx.leak bq₂).2 = stF')
    (hInv : Inv st' stF') : ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))) :=
  step_two_backdoor proj (.stepFinishDeal i) bq₁ bq₂
    (closeEval_real_stepFinishDeal ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) hL) hS hF hInv

private theorem step_open_poll {Inv : ctx.InvPred} (proj : ctx.Proj) (i : Fin n)
    {st st' : ctx.SState} {stF : VSSState n F}
    (hL : (if i ∈ ctx.C then proj (st, stF) else
        stepOpenPure ctx.dealer ctx.params ctx.codec i (proj (st, stF)).1 (proj (st, stF)).2) =
      proj (st', stF))
    (hS : ctx.simH (.inr (.inl (.stepOpen i))) st =
      ProbOracleComp.query (.inr .poll) >>= simOpenCont ctx i st)
    (hk : simOpenCont ctx i st (.inr (.status (stF.status ctx.leak))) =
      pure (.inr (.inl .ack), st'))
    (hInv : Inv st' stF) : ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))) :=
  step_poll_ret proj (.stepOpen i) (simOpenCont ctx i st)
    (closeEval_real_stepOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _)
    (congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) hL) hS hk hInv

private theorem step_subNet {Inv : ctx.InvPred} (proj : ctx.Proj) (subQ : ctx.SubQ)
    {st : ctx.SState} {stF : VSSState n F}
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

private theorem step_party {Inv : ctx.InvPred} (proj : ctx.Proj) (i : Fin n) (x : VSSInput F)
    {st : ctx.SState} {stF stF' : VSSState n F} (r : Option (VSSOutput F))
    (hL : (if i ∈ ctx.C then PMF.pure (none, proj (st, stF))
        else PMF.pure (match x with
          | .deal s =>
            if i = ctx.dealer && (proj (st, stF)).1.dealerInput.isNone &&
                !(proj (st, stF)).1.dealerSent then
              (none, ({ (proj (st, stF)).1 with dealerInput := some s }, (proj (st, stF)).2))
            else (none, proj (st, stF))
          | .openReq =>
            if (proj (st, stF)).1.dealOut i = some true then
              (none, ({ (proj (st, stF)).1 with
                openReq := Function.update (proj (st, stF)).1.openReq i true }, (proj (st, stF)).2))
            else (none, proj (st, stF))
          | .poll => ((proj (st, stF)).1.partyView i, proj (st, stF)))) =
      PMF.pure (r, proj (st, stF')))
    (hR : (if i ∈ ctx.C then PMF.pure (none, (st, stF))
        else PMF.pure ((stF.onInput ctx.dealer i x).1, (st, (stF.onInput ctx.dealer i x).2))) =
      PMF.pure (r, (st, stF')))
    (hInv : Inv st stF') : ctx.StepRel Inv proj st stF (.inl (i, x)) := by
  refine step_of_pure_eq proj r
    (closeEval_real_party ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i x _ _) hL ?_ hInv
  refine (closeEval_execMachine_ideal_inl (fvssCommitted n ctx.dealer F G ctx.g)
    (vssSim n ctx.dealer F G ctx.params ctx.g ctx.codec) ctx.κ ctx.C i x (st, stF)).trans ?_
  refine Eq.trans ?_ hR
  by_cases hi : i ∈ ctx.C
  · simp only [hi, ↓reduceIte]
    rfl
  · simp only [hi, ↓reduceIte, fvssCommitted, fvss, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    rfl

private structure SharedOpenInv (ctx : VSSCtx n F G)
    (st : ctx.SState) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = ctx.C
  dealNone : ∀ j ∉ ctx.C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealFalseAbort : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some false → stF.dealOutcome = some none
  dealTrueOk : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true →
    ∃ Cv v, st.hybrid.dealCommit j = some Cv ∧ stF.dealOutcome = some (some v) ∧ v • ctx.g = Cv 0
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ ctx.C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ ctx.C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ ctx.C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private theorem SharedOpenInv.init :
    SharedOpenInv ctx { net := ctx.initNet } { corrupt := ctx.C } where
  corruptEq := rfl
  dealNone _ _ := by simp
  dealFalseAbort _ _ h := nomatch h
  dealTrueOk _ _ h := nomatch h
  openReqDealt _ h := by simp at h
  openReqHonest := fun ⟨_, _, h⟩ => by simp at h
  openOutSync := ⟨fun _ _ => by simp, fun _ _ _ h => nomatch h⟩

private theorem SharedOpenInv.insertOpenReq {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} {v : F}
    (hv : stF.dealOutcome = some (some v)) (hdd : i ∈ stF.dealtDelivered) :
    SharedOpenInv ctx st { stF with openReqs := insert i stF.openReqs, honestOpen := true } :=
  { sh with
    openReqDealt := fun j hj => (Finset.mem_insert.mp hj).elim
      (fun h => h.symm ▸ ⟨⟨_, hv⟩, hdd⟩) (sh.openReqDealt j)
    openReqHonest := fun _ => rfl }

private theorem SharedOpenInv.deliverOpen {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} {v w : F}
    (hv : stF.dealOutcome = some (some v)) (hw : w = v) :
    SharedOpenInv ctx
      { st with hybrid :=
        { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
      { stF with openDelivered := insert i stF.openDelivered } :=
  { sh with
    openOutSync :=
      ⟨fun j hj => by by_cases hji : j = i <;> simp [hji, sh.openOutSync.1 j hj],
      fun j hj u hu => by
        rcases eq_or_ne j i with rfl | hji
        · simp only [Function.update_self, Option.some.injEq] at hu
          grind
        · exact sh.openOutSync.2 j hj u (by simpa [hji] using hu)⟩ }

private theorem SharedOpenInv.deliverDeal {st : ctx.SState} {stF : VSSState n F}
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
  dealNone j hj := by
    rcases eq_or_ne j i with rfl | hji
    · simp [hpi]
    · simp [(hoth j hji).1, hji, sh.dealNone j hj]
  dealFalseAbort j hj h := congrArg some <| by
    rcases eq_or_ne j i with rfl | hji
    · exact hb0 (by simpa [hpi] using h)
    · exact (hold _ (sh.dealFalseAbort j hj ((hoth j hji).1 ▸ h))).symm
  dealTrueOk j hj h := by
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨Cv, v, hdc, hv, hvg⟩ := hb1 (by simpa [hpi] using h)
      exact ⟨Cv, v, hdc, congrArg some hv, hvg⟩
    · obtain ⟨Cv, v, hdc, hv, hvg⟩ := sh.dealTrueOk j hj ((hoth j hji).1 ▸ h)
      exact ⟨Cv, v, (hoth j hji).2.trans hdc, congrArg some (hold _ hv).symm, hvg⟩
  openReqDealt j hj :=
    let ⟨⟨v, hv⟩, hdd⟩ := sh.openReqDealt j hj
    ⟨⟨v, congrArg some (hold _ hv).symm⟩, Finset.mem_insert_of_mem hdd⟩
  openReqHonest := sh.openReqHonest
  openOutSync := ⟨fun j hj => hoo ▸ sh.openOutSync.1 j hj,
    fun j hj v h => congrArg some (hold _ (sh.openOutSync.2 j hj v (hoo ▸ h))).symm⟩

private theorem SharedOpenInv.dealTrue_iff {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {i : Fin n} (hi : i ∉ ctx.C) :
    st.hybrid.dealOut i = some true ↔
      (∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered := by
  constructor
  · intro h
    obtain ⟨_, v, _, hv, _⟩ := sh.dealTrueOk i hi h
    exact ⟨⟨v, hv⟩, not_not.mp ((sh.dealNone i hi).not.mp (by simp [h]))⟩
  · rintro ⟨⟨v, hv⟩, hdd⟩
    rcases h : st.hybrid.dealOut i with _ | (_ | _)
    · exact False.elim (((sh.dealNone i hi).mp h) hdd)
    · have := sh.dealFalseAbort i hi h
      grind
    · rfl

private theorem SharedOpenInv.partyView_eq {st : ctx.SState} {stF : VSSState n F}
    (sh : SharedOpenInv ctx st stF) {j : Fin n} (hj : j ∉ ctx.C) :
    st.hybrid.partyView j = stF.partyView j := by
  dsimp only [VSSHybridState.partyView, VSSState.partyView]
  cases hoo : st.hybrid.openOut j with
  | some v =>
    rw [sh.openOutSync.2 j hj v hoo]
    simp [not_not.mp ((sh.openOutSync.1 j hj).not.mp (by simp [hoo]))]
  | none =>
    have hnot := (sh.openOutSync.1 j hj).mp hoo
    rcases hd : st.hybrid.dealOut j with _ | (_ | _)
    · have hnd := (sh.dealNone j hj).mp hd
      rcases stF.dealOutcome with _ | (_ | _) <;> simp [hnot, hnd]
    · have hdd : j ∈ stF.dealtDelivered := not_not.mp ((sh.dealNone j hj).not.mp (by simp [hd]))
      simp [sh.dealFalseAbort j hj hd, hdd]
    · have hdd : j ∈ stF.dealtDelivered := not_not.mp ((sh.dealNone j hj).not.mp (by simp [hd]))
      obtain ⟨_, v, _, hv, _⟩ := sh.dealTrueOk j hj hd
      simp [hv, hnot, hdd]

private theorem update_openReq_insert (C : Finset (Fin n)) (f : Fin n → Bool) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) :
    Function.update (fun j => if j ∈ C then f j else decide (j ∈ s)) i true =
      fun j => if j ∈ C then f j else decide (j ∈ insert i s) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [hi]
  · by_cases hjC : j ∈ C <;> simp [hjC, hji]

private structure SharedOpenOps (ctx : VSSCtx n F G)
    (Inv : ctx.InvPred) (proj : ctx.Proj) : Prop where
  toShared : ∀ {st stF}, Inv st stF → SharedOpenInv ctx st stF
  proj_eq : ∀ st stF, Inv st stF →
    (proj (st, stF)).1.dealOut = st.hybrid.dealOut ∧
    (proj (st, stF)).1.dealCommit = st.hybrid.dealCommit ∧
    (proj (st, stF)).1.openSent = st.hybrid.openSent ∧
    (proj (st, stF)).1.openOut = st.hybrid.openOut ∧
    (proj (st, stF)).1.openReq =
      (fun j => if j ∈ ctx.C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)) ∧
    (∀ j, (proj (st, stF)).1.partyView j = st.hybrid.partyView j) ∧
    (proj (st, stF)).2.openBcast = st.net.openBcast
  insertOpenReq : ∀ {st stF i v}, Inv st stF → i ∉ ctx.C →
    stF.dealOutcome = some (some v) → i ∈ stF.dealtDelivered →
    Inv st { stF with openReqs := insert i stF.openReqs, honestOpen := true } ∧
      ({ (proj (st, stF)).1 with
          openReq := Function.update (proj (st, stF)).1.openReq i true },
        (proj (st, stF)).2) =
        proj (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true })
  deliverOpen : ∀ {st stF i v w}, Inv st stF → i ∉ ctx.C → st.hybrid.dealOut i = some true →
    stF.dealOutcome = some (some v) → w = v →
    let st' := { st with hybrid :=
      { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
    let stF' := { stF with openDelivered := insert i stF.openDelivered }
    Inv st' stF' ∧
      ({ (proj (st, stF)).1 with
          openOut := Function.update (proj (st, stF)).1.openOut i (some w) },
        (proj (st, stF)).2) = proj (st', stF')

private theorem step_party_shared {Inv : ctx.InvPred} {proj : ctx.Proj}
    (ops : SharedOpenOps ctx Inv proj) (i : Fin n) (x : VSSInput F)
    {st : ctx.SState} {stF : VSSState n F} (inv : Inv st stF)
    (hdeal : ∀ m, i ∉ ctx.C → ctx.StepRel Inv proj st stF (.inl (i, .deal m))) :
    ctx.StepRel Inv proj st stF (.inl (i, x)) := by
  have sh := ops.toShared inv
  obtain ⟨hdo, -, -, -, -, hpv, -⟩ := ops.proj_eq st stF inv
  by_cases hi : i ∈ ctx.C
  · exact step_party proj i x none (by simp [hi]) (by simp [hi]) inv
  cases x with
  | deal m => exact hdeal m hi
  | poll =>
    exact step_party proj i .poll (stF.partyView i)
      (by simp [hi, hpv i, sh.partyView_eq hi]) (by simp [hi, VSSState.onInput]) inv
  | openReq =>
    by_cases hdi : st.hybrid.dealOut i = some true
    · obtain ⟨⟨v, hv⟩, hdd⟩ := (sh.dealTrue_iff hi).mp hdi
      obtain ⟨hInv', hproj'⟩ := ops.insertOpenReq inv hi hv hdd
      refine step_party proj i .openReq none ?_
        (by simp [hi, VSSState.onInput, hv, hdd, sh.corruptEq]) hInv'
      simp only [hi, ↓reduceIte, (congrFun hdo i).trans hdi]
      exact congrArg (fun x => PMF.pure (none, x)) hproj'
    · have hnot : ¬((∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered) :=
        fun h => hdi ((sh.dealTrue_iff hi).mpr h)
      have hst : stF.onInput ctx.dealer i .openReq = (none, stF) := by
        dsimp only [VSSState.onInput]
        rcases hdoF : stF.dealOutcome with _ | (_ | v)
        · rfl
        · rfl
        · simp [show i ∉ stF.dealtDelivered from fun hd' => hnot ⟨⟨v, hdoF⟩, hd'⟩]
      exact step_party proj i .openReq none (by simp [hi, hdo, hdi]) (by simp [hi, hst]) inv

private theorem step_open_shared {Inv : ctx.InvPred} {proj : ctx.Proj}
    (ops : SharedOpenOps ctx Inv proj) (i : Fin n) {st : ctx.SState} {stF : VSSState n F}
    (inv : Inv st stF)
    (hactive : i ∉ ctx.C → st.hybrid.openSent i = false → st.hybrid.dealOut i = some true →
      i ∈ stF.openReqs → ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i))))) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨-, -, hos, -, hor, -⟩ := ops.proj_eq st stF inv
  by_cases hskip : i ∈ ctx.C ∨ st.hybrid.openSent i = true ∨ st.hybrid.dealOut i ≠ some true
  · refine step_pure proj (.inr (.inl .ack))
      (closeEval_real_stepOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i _ _) ?_
      (by rcases hskip with h | h | h <;> simp [simStepOpen, h]) inv
    rcases hskip with hi | hosi | hdoi
    · simp [hi]
    · by_cases hi : i ∈ ctx.C <;> simp [hi, stepOpenPure, hos, hosi]
    · by_cases hi : i ∈ ctx.C
      · simp [hi]
      · have hnotmem : i ∉ stF.openReqs :=
          fun hm => hdoi ((sh.dealTrue_iff hi).mpr (sh.openReqDealt i hm))
        simp [hi, stepOpenPure, hor, hnotmem]
  · push Not at hskip
    obtain ⟨hi, hosF, hdoi⟩ := hskip
    have hosF' : st.hybrid.openSent i = false := Bool.eq_false_iff.mpr hosF
    by_cases hmem : i ∈ stF.openReqs
    · exact hactive hi hosF' hdoi hmem
    · exact step_open_poll proj i (by simp [hi, stepOpenPure, hor, hmem])
        (by simp [simStepOpen, hi, hosF', hdoi]) (by simp [simOpenCont, VSSState.status, hmem]) inv

private theorem step_finishOpen_shared (hg : ctx.g ≠ 0) {Inv : ctx.InvPred} {proj : ctx.Proj}
    (ops : SharedOpenOps ctx Inv proj) (i : Fin n) {st : ctx.SState} {stF : VSSState n F}
    (inv : Inv st stF) :
    ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishOpen i)))) := by
  have sh := ops.toShared inv
  obtain ⟨hdo, hdc, -, hoo, hor, -, hopen⟩ := ops.proj_eq st stF inv
  have hpo : pollOpenMap i (proj (st, stF)).2 = pollOpenMap i st.net :=
    funext fun _ => by simp [pollOpenMap, hopen]
  let real := closeEval_real_stepFinishOpen ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i
    (proj (st, stF)).1 (proj (st, stF)).2
  by_cases hskip : i ∈ ctx.C ∨ (st.hybrid.openOut i).isSome
  · exact step_pure proj (.inr (.inl .ack)) real
      (by rcases hskip with hi | ho
          · simp [hi]
          · by_cases hi : i ∈ ctx.C <;> simp [hi, stepFinishOpenPure, hoo, ho])
      (by simp [simStepFinishOpen, hskip]) inv
  obtain ⟨hi, hooF⟩ := not_or.mp hskip
  have hooF' : (st.hybrid.openOut i).isSome = false := Bool.eq_false_iff.mpr hooF
  by_cases hdi : st.hybrid.dealOut i = some true
  · obtain ⟨Cv, v, hdci, hv, hvCv⟩ := sh.dealTrueOk i hi hdi
    let k := simFinishOpenCont ctx i Cv st
    have hS : ctx.simH (.inr (.inl (.stepFinishOpen i))) st =
        ProbOracleComp.query (.inr .poll) >>= k := by
      simp [simStepFinishOpen, hi, hooF', hdi, hdci, k]
    by_cases hmem : i ∈ stF.openReqs
    · cases hrec : reconstructFromOpens ctx.params ctx.g Cv (pollOpenMap i st.net) with
      | none =>
        exact step_poll_ret proj (.stepFinishOpen i) k real
          (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem, (congrFun hdo i).trans hdi,
            (congrFun hdc i).trans hdci, hpo, hrec])
          hS (by simp [k, simFinishOpenCont, VSSState.status, hrec]) inv
      | some w =>
        have hwv : w = v := (smul_left_inj hg).mp (by grind)
        obtain ⟨hInv', hproj'⟩ := ops.deliverOpen inv hi hdi hv hwv
        let st' : ctx.SState := { st with
          hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
        have hk : ProbOracleComp.runWith ctx.idealOr (k (.inr (.status (stF.status ctx.leak))))
            stF = PMF.pure ((.inr (.inl .ack), st'),
              { stF with openDelivered := insert i stF.openDelivered }) := by
          rw [show k (.inr (.status (stF.status ctx.leak))) =
              (ProbOracleComp.query (.inr (.deliverOpen i)) >>= fun _ =>
                pure (.inr (.inl .ack), st')) by
            simp [k, simFinishOpenCont, VSSState.status, hmem, hrec, st'],
            runWith_fvss_backdoor, runWith_fvss_pure]
          simp only [VSSState.onBackdoor, hv, sh.openReqHonest ⟨i, hi, hmem⟩,
            not_not.mp ((sh.dealNone i hi).not.mp (by simp [hdi])), hmem, ↓reduceIte, and_self]
          rfl
        refine step_of_pure_eq proj (.inr (.inl .ack)) real ?_
          ((step_poll_eval k hS hk).trans (PMF.pure_map _ _)) hInv'
        simp only [stepFinishOpenPure, hi, ↓reduceIte,
          show (!(proj (st, stF)).1.openReq i || ((proj (st, stF)).1.openOut i).isSome) = false
            by simp [hor, hmem, hi, hoo, hooF'], Bool.false_eq_true,
          (congrFun hdo i).trans hdi, (congrFun hdc i).trans hdci, hpo, hrec]
        exact congrArg (PMF.pure ∘ (Sum.inr (Sum.inl VSSHybridNetR.ack), ·))
          (by simpa [st'] using hproj')
    · exact step_poll_ret proj (.stepFinishOpen i) k real
        (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', hmem])
        hS (by simp [k, simFinishOpenCont, VSSState.status, hmem]) inv
  · exact step_pure proj (.inr (.inl .ack)) real
      (by simp [hi, stepFinishOpenPure, hor, hoo, hooF', show i ∉ stF.openReqs from
        fun hm => hdi ((sh.dealTrue_iff hi).mpr (sh.openReqDealt i hm))])
      (by cases hdo' : st.hybrid.dealOut i <;> simp_all [simStepFinishOpen]) inv

private theorem eval_exec_vssProtocol_eq_of_ops (hg : ctx.g ≠ 0) {Inv : ctx.InvPred}
    {proj : ctx.Proj} (ops : SharedOpenOps ctx Inv proj)
    (hproj : proj ({ net := ctx.initNet }, { corrupt := ctx.C }) = ({}, ctx.initNet))
    (hinit : Inv { net := ctx.initNet } { corrupt := ctx.C })
    (hdeal : ∀ i m st stF, Inv st stF → i ∉ ctx.C → ctx.StepRel Inv proj st stF (.inl (i, .deal m)))
    (hdealer : ∀ st stF, Inv st stF → ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealer))))
    (hcheck : ∀ i st stF, Inv st stF →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepPartyCheck i)))))
    (hres : ∀ st stF, Inv st stF →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl .stepDealerResolve))))
    (hfin : ∀ i st stF, Inv st stF →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepFinishDeal i)))))
    (hopen : ∀ i st stF, Inv st stF → i ∉ ctx.C → st.hybrid.openSent i = false →
      st.hybrid.dealOut i = some true → i ∈ stF.openReqs →
      ctx.StepRel Inv proj st stF (.inr (.inr (.inl (.stepOpen i)))))
    (hsub : ∀ subQ st stF, Inv st stF → ctx.StepRel Inv proj st stF (.inr (.inr (.inr subQ))))
    {α : Type} (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR)
      α) : (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  have hstep : ∀ q st stF, Inv st stF → ctx.StepRel Inv proj st stF q := fun q st stF inv => by
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact step_party_shared ops i x inv fun m hi => hdeal i m st stF inv hi
    · exact step_pure proj (.inl none)
        (closeEval_real_routed_party ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C i x _ _)
        rfl rfl inv
    · exact hdealer st stF inv
    · exact hcheck i st stF inv
    · exact hres st stF inv
    · exact hfin i st stF inv
    · exact step_open_shared ops i inv fun hi hos hdo hmem => hopen i st stF inv hi hos hdo hmem
    · exact step_finishOpen_shared hg ops i inv
    · exact hsub subQ st stF inv
  refine Machine.eval_run_eq_of_kernel ctx.realM ctx.idealM (fun s => Inv s.1 s.2)
    (fun s => PMF.pure (proj s)) (fun q s hs => (hstep q s.1 s.2 hs).1)
    (fun q s hs => (hstep q s.1 s.2 hs).2) ?_ ?_ program
  · uc_norm [VSSCtx.realM, VSSCtx.idealM, corruptRouter, vssProtocol, compose, vssHybrid,
      hybridWrap, fvssNet, execMachine, Machine.comp, liftAdversary, Machine.liftRight, vssSim,
      fvssCommitted, fvss, IdealFunctionality.toProtocol, hproj]
  · intro s hs
    uc_norm [VSSCtx.idealM, execMachine, Machine.comp, vssSim, fvssCommitted, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight] at hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact hinit

private def HonestBcast {M : Type} (b : BroadcastState n M) : Prop :=
  b.senderCorrupt = false ∧
    ∀ v, b.outcome = some v → ∃ m, b.submitted = some m ∧ v = some m

private theorem HonestBcast.of_init {M : Type} {C : Finset (Fin n)} {sender : Fin n}
    (hs : sender ∉ C) :
    HonestBcast (n := n) (M := M) { senderCorrupt := decide (sender ∈ C) } :=
  ⟨by simp [hs], fun _ h => by simp at h⟩

private theorem HonestBcast.of_stepRel {M : Type} {b b' : BroadcastState n M}
    (h : HonestBcast b) (hr : BroadcastStepRel b b') : HonestBcast b' :=
  ⟨hr.honest_iff.mpr h.1, hr.honest_outcome h.1 h.2⟩

private theorem HonestBcast.outcome_eq_none {M : Type} {b : BroadcastState n M}
    (h : HonestBcast b) (hsub : b.submitted = none) : b.outcome = none := by
  by_contra ho
  cases hco : b.outcome with
  | none => exact ho hco
  | some v =>
    obtain ⟨_, hm, _⟩ := h.2 v hco
    grind

private theorem HonestBcast.poll_map_cases {M Out : Type} {sender i : Fin n}
    {b : BroadcastState n M} (h : HonestBcast b) {f : BroadcastOutput M → Out}
    (hf : Function.Injective f) :
    (∀ {m}, (b.onInput sender i .poll).1.map f = some (f (.delivered (some m))) →
        b.submitted = some m) ∧
      ((b.onInput sender i .poll).1.map f = none ∨
        ∃ m, (b.onInput sender i .poll).1.map f = some (f (.delivered (some m)))) := by
  dsimp only [BroadcastState.onInput]
  split_ifs
  · cases ho : b.outcome with
    | none => exact ⟨by simp, Or.inl rfl⟩
    | some v =>
      obtain ⟨m, hm, rfl⟩ := h.2 v ho
      exact ⟨fun hp =>
          Option.some.inj (BroadcastOutput.delivered.inj (hf (Option.some.inj hp))) ▸ hm,
        Or.inr ⟨m, rfl⟩⟩
  · exact ⟨by simp, Or.inl rfl⟩

private theorem HonestBcast.commit_poll_cases {i : Fin n} {stN : ctx.NState}
    (h : HonestBcast stN.commitBcast) :
    (∀ {Cv}, (ctx.netIn i .pollCommit stN).1 = some (.commitOut (.delivered (some Cv))) →
        stN.commitBcast.submitted = some Cv) ∧
      ((ctx.netIn i .pollCommit stN).1 = none ∨
        ∃ Cv, (ctx.netIn i .pollCommit stN).1 = some (.commitOut (.delivered (some Cv)))) :=
  h.poll_map_cases (sender := ctx.dealer) (i := i) (f := VSSSubOut.commitOut)
    fun _ _ => VSSSubOut.commitOut.inj

private theorem HonestBcast.resolve_poll_cases {i : Fin n} {stN : ctx.NState}
    (h : HonestBcast stN.resolveBcast) :
    (∀ {rm}, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm))) →
        stN.resolveBcast.submitted = some rm) ∧
      ((ctx.netIn i .pollResolve stN).1 = none ∨
        ∃ rm, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm)))) :=
  h.poll_map_cases (sender := ctx.dealer) (i := i) (f := VSSSubOut.resolveOut)
    fun _ _ => VSSSubOut.resolveOut.inj

private theorem HonestBcast.broadcast_false_submitted (j : Fin n) {b : BroadcastState n Bool}
    (hb : HonestBcast b) (h : b.submitted = none ∨ b.submitted = some false) :
    (BroadcastState.onInput j j (.broadcast false) b).2.submitted = some false := by
  rcases h with hno | hsf
  · simp [BroadcastState.onInput, hno, hb.outcome_eq_none hno]
  · simp [BroadcastState.onInput, hsf]

end KernelBridge

attribute [local simp] simH_stepDealer simH_stepPartyCheck simH_stepDealerResolve
  simH_stepFinishDeal simH_stepOpen simH_stepFinishOpen

/-! ### 3. Corrupt-dealer kernel (`dealer ∈ C`) -/

section NetStep

variable {n : ℕ} {F G : Type} {t : ℕ}

private def NetStepRel (s₁ s₂ : VSSNetState n F G t) : Prop :=
  BroadcastStepRel s₁.commitBcast s₂.commitBcast ∧
    (∀ k, BroadcastStepRel (s₁.complainBcast k) (s₂.complainBcast k)) ∧
    BroadcastStepRel s₁.resolveBcast s₂.resolveBcast

private theorem NetStepRel.refl (s : VSSNetState n F G t) : NetStepRel s s :=
  ⟨SubmitLatchRel.refl _ _ _ _, fun _ => SubmitLatchRel.refl _ _ _ _,
    SubmitLatchRel.refl _ _ _ _⟩

private theorem NetStepRel.trans {s₁ s₂ s₃ : VSSNetState n F G t}
    (h₁₂ : NetStepRel s₁ s₂) (h₂₃ : NetStepRel s₂ s₃) : NetStepRel s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun k => (h₁₂.2.1 k).trans (h₂₃.2.1 k), h₁₂.2.2.trans h₂₃.2.2⟩

private theorem complainOutcome_eq_of_isSome {s₁ s₂ : VSSNetState n F G t}
    (hm : NetStepRel s₁ s₂) (hks : ∀ j, (s₁.complainBcast j).outcome.isSome) :
    (∀ j, (s₂.complainBcast j).outcome.isSome) ∧
      (fun j => (s₂.complainBcast j).outcome.getD none) =
        fun j => (s₁.complainBcast j).outcome.getD none :=
  ⟨fun j =>
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks j)
      by simp [(hm.2.1 j).outcome_mono v hv],
    funext fun j =>
      let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks j)
      by simp [hv, (hm.2.1 j).outcome_mono v hv]⟩

end NetStep

section CorruptKernel

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  {ctx : VSSCtx n F G}

private theorem netStepRel_stepRouted {t : ℕ}
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)) (s : VSSNetState n F G t) :
    NetStepRel s (s.stepRouted ctx.dealer ctx.codec ctx.C q).2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · simpa [NetStepRel, VSSNetState.stepRouted_inl, hi] using
        vssNet_onInput_broadcastStepRel ctx.dealer ctx.codec i x s
    · simp [VSSNetState.stepRouted_inl, hi, NetStepRel.refl]
  · cases bq with
    | commitB q =>
      exact ⟨broadcastStepRel_onBackdoor q s.commitBcast, (NetStepRel.refl s).2⟩
    | complainB j q =>
      exact ⟨(NetStepRel.refl s).1,
        SubmitLatchRel.update s.complainBcast j (broadcastStepRel_onBackdoor q (s.complainBcast j)),
        (NetStepRel.refl s).2.2⟩
    | resolveB q =>
      exact ⟨(NetStepRel.refl s).1, (NetStepRel.refl s).2.1,
        broadcastStepRel_onBackdoor q s.resolveBcast⟩
    | shareB _ _ | openB _ _ => exact NetStepRel.refl s

private def netAborted (ctx : VSSCtx n F G) (stN : ctx.NState) : Prop :=
  stN.commitBcast.outcome = some none ∨
    ∃ C_vec, stN.commitBcast.outcome = some (some C_vec) ∧
      (∃ k, (stN.complainBcast k).outcome = some (some true)) ∧
      (stN.resolveBcast.outcome = some none ∨
        ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
          (∀ k, (stN.complainBcast k).outcome.isSome) ∧
          ¬validResMap ctx.params ctx.g C_vec
            (fun k => (stN.complainBcast k).outcome.getD none) rm)

private def netCommitted (ctx : VSSCtx n F G) (stN : ctx.NState)
    (C_vec : Fin (ctx.params.threshold + 1) → G) : Prop :=
  stN.commitBcast.outcome = some (some C_vec) ∧
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
    let compl := fun k => (stN.complainBcast k).outcome.getD none
    (¬hasComplaint compl ∨ ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
      validResMap ctx.params ctx.g C_vec compl rm = true)

private theorem netAborted_mono {s₁ s₂ : ctx.NState} (hm : NetStepRel s₁ s₂)
    (h : netAborted ctx s₁) : netAborted ctx s₂ := by
  rcases h with h0 | ⟨C_vec, hC, ⟨k, hk⟩, hres⟩
  · exact Or.inl (hm.1.outcome_mono none h0)
  · refine Or.inr ⟨C_vec, hm.1.outcome_mono (some C_vec) hC,
      ⟨k, (hm.2.1 k).outcome_mono (some true) hk⟩, ?_⟩
    rcases hres with hr0 | ⟨rm, hrm, hks, hbad⟩
    · exact Or.inl (hm.2.2.outcome_mono none hr0)
    · obtain ⟨hks', hfn⟩ := complainOutcome_eq_of_isSome hm hks
      exact Or.inr ⟨rm, hm.2.2.outcome_mono (some rm) hrm, hks', hfn ▸ hbad⟩

private theorem netCommitted_mono {s₁ s₂ : ctx.NState} {C_vec : Fin (ctx.params.threshold + 1) → G}
    (hm : NetStepRel s₁ s₂) (h : netCommitted ctx s₁ C_vec) : netCommitted ctx s₂ C_vec := by
  rcases h with ⟨hC, hks, hok⟩
  obtain ⟨hks', hfn⟩ := complainOutcome_eq_of_isSome hm hks
  exact ⟨hm.1.outcome_mono (some C_vec) hC, hks',
    hfn ▸ hok.imp id fun ⟨rm, hrm, hval⟩ => ⟨rm, hm.2.2.outcome_mono (some rm) hrm, hval⟩⟩

private theorem not_netAborted_of_netCommitted {stN : ctx.NState}
    {C_vec : Fin (ctx.params.threshold + 1) → G}
    (hc : netCommitted ctx stN C_vec) (ha : netAborted ctx stN) : False := by
  rcases hc with ⟨hC, _, hok⟩
  rcases ha with h0 | ⟨C_vec', hC', ⟨k, hk⟩, hres⟩
  · grind
  · obtain rfl : C_vec = C_vec' := by grind
    have hcomp : hasComplaint (fun j => (stN.complainBcast j).outcome.getD none) = true :=
      List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases hok with hnc | ⟨rm, hrm, hval⟩
    · exact hnc hcomp
    · rcases hres with hr0 | ⟨rm', hrm', _, hbad⟩
      · grind
      · grind

private def HonestComplainBcastInv (ctx : VSSCtx n F G) (j : Fin n)
    (stH : ctx.HState) (stN : ctx.NState) : Prop :=
  HonestBcast (stN.complainBcast j) ∧
    (!stH.checked j →
      (stN.complainBcast j).submitted = none ∧ (stN.complainBcast j).outcome = none ∧
        stH.partyShare j = none) ∧
    ((stN.complainBcast j).submitted = some false →
      ∃ C_vec σ, stN.commitBcast.outcome = some (some C_vec) ∧
        stH.partyShare j = some σ ∧ Shamir.Feldman.verifyShare ctx.params ctx.g C_vec j σ)

private def vssProj (ctx : VSSCtx n F G) : ctx.Proj := fun s =>
  ({ s.1.hybrid with
      openReq := fun j => if j ∈ ctx.C then s.1.hybrid.openReq j else decide (j ∈ s.2.openReqs) },
    s.1.net)

private def dealerIdle (h : ctx.HState) : Prop :=
  ¬h.dealerSent ∧ ¬h.dealerResolved ∧ h.dealerInput = none ∧ h.dealerRand = none

private structure InvCorrupt (ctx : VSSCtx n F G)
    (st : ctx.SState) (stF : VSSState n F) : Prop extends SharedOpenInv ctx st stF where
  idle : dealerIdle st.hybrid
  complainHonest : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j st.hybrid st.net
  dealAbortNet : stF.dealOutcome = some none → netAborted ctx st.net
  dealOkNet : ∀ v, stF.dealOutcome = some (some v) →
    ∃ C_vec, netCommitted ctx st.net C_vec ∧ v • ctx.g = C_vec 0

private theorem stepRouted_complainBcast_submitted (subQ : ctx.SubQ) {stN : ctx.NState}
    {j : Fin n} (hj : j ∉ ctx.C) :
    ((ctx.stepNet subQ stN).2.complainBcast j).submitted = (stN.complainBcast j).submitted := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, ↓reduceIte]
      exact (vssNet_onInput_ne_submitted ctx.dealer ctx.codec hi x stN).1 j hj
    · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi]
  · cases bq with
    | complainB k q =>
      rcases eq_or_ne j k with rfl | hkj
      · simpa [VSSCtx.stepNet, VSSNetState.onBackdoor] using
          BroadcastState.onBackdoor_submitted_eq q (stN.complainBcast j)
      · simp [VSSCtx.stepNet, VSSNetState.onBackdoor, hkj]
    | _ => simp [VSSCtx.stepNet, VSSNetState.onBackdoor]

private theorem invCorrupt_init : InvCorrupt ctx { net := ctx.initNet } { corrupt := ctx.C } where
  toSharedOpenInv := SharedOpenInv.init
  idle := ⟨Bool.false_ne_true, Bool.false_ne_true, rfl, rfl⟩
  complainHonest j hj := by simp [HonestComplainBcastInv, HonestBcast, VSSNetState.init, hj]
  dealAbortNet := nofun
  dealOkNet := nofun

private theorem invCorrupt_openOps : SharedOpenOps ctx (InvCorrupt ctx) (vssProj ctx) where
  toShared inv := inv.toSharedOpenInv
  proj_eq _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.insertOpenReq hv hdd }, by
      dsimp only [vssProj]
      congr 2
      exact update_openReq_insert ctx.C _ _ hi⟩
  deliverOpen inv _ _ hv hw :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.deliverOpen hv hw }, rfl⟩

private theorem invCorrupt_of_netStep {st : ctx.SState} {stF : VSSState n F}
    (inv : InvCorrupt ctx st stF) {stH' : ctx.HState} {stN' : ctx.NState}
    (hm : NetStepRel st.net stN') (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH' stN')
    (hid : dealerIdle stH') (hoo : stH'.openOut = st.hybrid.openOut)
    (hdo : stH'.dealOut = st.hybrid.dealOut)
    (hdc : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true →
      stH'.dealCommit j = st.hybrid.dealCommit j) :
    InvCorrupt ctx { st with hybrid := stH', net := stN' } stF :=
  { inv with
    dealNone := hdo ▸ inv.dealNone
    dealFalseAbort := hdo ▸ inv.dealFalseAbort
    dealTrueOk := fun j hj hd =>
      let ⟨Cv, v, hdc', hdo', hvg⟩ := inv.dealTrueOk j hj (hdo ▸ hd)
      ⟨Cv, v, (hdc j hj (hdo ▸ hd)).trans hdc', hdo', hvg⟩
    openOutSync := hoo ▸ inv.openOutSync
    idle := hid
    complainHonest := hc
    dealAbortNet := fun h => netAborted_mono hm (inv.dealAbortNet h)
    dealOkNet := fun v hv =>
      let ⟨Cv, hnc, hvg⟩ := inv.dealOkNet v hv
      ⟨Cv, netCommitted_mono hm hnc, hvg⟩ }

private theorem honestComplainBcastInv_of_unchanged {j : Fin n} {stH stH' : ctx.HState}
    {stN stN' : ctx.NState} (h : HonestComplainBcastInv ctx j stH stN)
    (hc : stH'.checked j = stH.checked j)
    (hp : (stN.complainBcast j).outcome ≠ some (some true) → stH'.partyShare j = stH.partyShare j)
    (hcb : stN'.complainBcast j = stN.complainBcast j)
    (hcm : ∀ v, stN.commitBcast.outcome = some v → stN'.commitBcast.outcome = some v) :
    HonestComplainBcastInv ctx j stH' stN' := by
  obtain ⟨⟨hsc, hout⟩, hbef, hsub⟩ := h
  refine ⟨⟨hcb ▸ hsc, hcb ▸ hout⟩, fun hchk => ?_, fun hsf => ?_⟩
  · obtain ⟨a, b, c⟩ := hbef (hc ▸ hchk)
    exact ⟨hcb ▸ a, hcb ▸ b, (hp (by simp [b])).trans c⟩
  · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsub (hcb ▸ hsf)
    refine ⟨Cv, σ, hcm (some Cv) hCv, (hp ?_).trans hps, hv⟩
    cases hco : (stN.complainBcast j).outcome with
    | none => simp
    | some v =>
      obtain ⟨b, hsb, rfl⟩ := hout v hco
      grind

private theorem honestComplainBcastInv_stepRouted (subQ : ctx.SubQ) {stH : ctx.HState}
    {stN : ctx.NState} {j : Fin n} (hj : j ∉ ctx.C) (h : HonestComplainBcastInv ctx j stH stN) :
    HonestComplainBcastInv ctx j stH (ctx.stepNet subQ stN).2 := by
  obtain ⟨hb0, hbef, hsubF⟩ := h
  have hnet := netStepRel_stepRouted (ctx := ctx) subQ stN
  have hb' := hb0.of_stepRel (hnet.2.1 j)
  have hcb_sub := stepRouted_complainBcast_submitted (ctx := ctx) (stN := stN) subQ hj
  refine ⟨hb', fun hchk => ?_, fun hsf => ?_⟩
  · obtain ⟨h1, -, h3⟩ := hbef hchk
    exact ⟨hcb_sub.trans h1, hb'.outcome_eq_none (hcb_sub.trans h1), h3⟩
  · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsubF (hcb_sub.symm.trans hsf)
    exact ⟨Cv, σ, hnet.1.outcome_mono (some Cv) hCv, hps, hv⟩

private theorem stepPartyCheckPure_props (i : Fin n) (stH : ctx.HState) (stN : ctx.NState)
    (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH stN) :
    let p := stepPartyCheckPure ctx.dealer ctx.params ctx.g ctx.codec i stH stN
    (∃ c ps, p.1 = { stH with checked := c, partyShare := ps }) ∧ NetStepRel stN p.2 ∧
      ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j p.1 p.2 := by
  dsimp only [stepPartyCheckPure]
  by_cases hchk : stH.checked i
  · simp only [hchk, ↓reduceIte]
    exact ⟨⟨_, _, rfl⟩, NetStepRel.refl stN, hc⟩
  simp only [hchk, Bool.false_eq_true, ↓reduceIte, VSSNetState.onInput_pollCommit_snd]
  have h12 : NetStepRel stN (ctx.netIn i .recvShare stN).2 :=
    vssNet_onInput_broadcastStepRel ctx.dealer ctx.codec i .recvShare stN
  have hnone : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH (ctx.netIn i .recvShare stN).2 :=
    fun j hj => honestComplainBcastInv_of_unchanged (hc j hj) rfl (fun _ => rfl) rfl (fun _ => id)
  rcases hrc : (ctx.netIn i .pollCommit stN).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  rcases (ctx.netIn i .recvShare stN).1 with
    _ | ⟨_ | w | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  have leaf (b : Bool) (ps : Fin n → Option F) (hps : ∀ j ≠ i, ps j = stH.partyShare j)
      (hb : b = false → ∃ σ, ps i = some σ ∧ Shamir.Feldman.verifyShare ctx.params ctx.g Cv i σ) :
      let s' := (ctx.netIn i (.sendComplain b) (ctx.netIn i .recvShare stN).2).2
      let h' := { stH with checked := Function.update stH.checked i true, partyShare := ps }
      (∃ c ps', h' = { stH with checked := c, partyShare := ps' }) ∧ NetStepRel stN s' ∧
        ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j h' s' := by
    refine ⟨⟨_, _, rfl⟩, h12.trans (vssNet_onInput_broadcastStepRel _ _ _ _ _), fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨hb0, hbef, -⟩ := hc j hj
      obtain ⟨h1, h2, -⟩ := hbef (by simp [hchk])
      refine ⟨?_, fun hfalse => by simp at hfalse, fun hsf => ?_⟩
      · simpa [VSSNetState.onInput] using
          hb0.of_stepRel (broadcastStepRel_onInput j j (.broadcast b) (stN.complainBcast j))
      · have hb0' : b = false :=
          Option.some.inj (by simpa [VSSNetState.onInput, BroadcastState.onInput, h1, h2] using
            hsf.symm)
        obtain ⟨σ, hσ, hv⟩ := hb hb0'
        exact ⟨Cv, σ, by
          dsimp only [VSSCtx.netIn] at hrc
          dsimp only [VSSCtx.netIn, VSSNetState.onInput]
          grind, hσ, hv⟩
    · exact honestComplainBcastInv_of_unchanged (hc j hj) (by simp [hji])
        (fun _ => hps j hji) (by simp [VSSNetState.onInput, hji]) (fun _ => id)
  dsimp only
  cases ctx.codec.dec w with
  | none => exact leaf true stH.partyShare (fun _ _ => rfl) nofun
  | some σ =>
    dsimp only
    split_ifs with hv
    · exact leaf false _ (fun j hji => Function.update_of_ne hji _ _) fun _ => ⟨σ, by simp, hv⟩
    · exact leaf true stH.partyShare (fun _ _ => rfl) nofun

private theorem verifyShare_honestShareAtDeal {i : Fin n} {stH : ctx.HState} {stN : ctx.NState}
    {Cv : Fin (ctx.params.threshold + 1) → G} {compl : Fin n → Option Bool}
    (hCv : stN.commitBcast.outcome = some (some Cv)) (hpc : pollComplainMap i stN = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm))) ∧
        validResMap ctx.params ctx.g Cv compl rm = true)
    {k : Fin n} (hk : HonestComplainBcastInv ctx k stH stN) :
    Shamir.Feldman.verifyShare ctx.params ctx.g Cv k (honestShareAtDeal ctx i stH stN k) := by
  obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc
  obtain ⟨⟨-, hout⟩, -, hsub⟩ := hk
  cases ho : (stN.complainBcast k).outcome with
  | none => exact False.elim (by simpa [ho] using hks k)
  | some v =>
    obtain ⟨b, hsb, rfl⟩ := hout v ho
    have hck : compl k = some b := by simp [hcompl, ho]
    simp only [honestShareAtDeal, VSSCtx.netIn, VSSNetState.onInput_pollCommit_snd, hpc,
      Option.getD_some, hck]
    cases b
    · obtain ⟨Cv', σ, hCv', hps, hver⟩ := hsub hsb
      obtain rfl : Cv = Cv' := by grind
      simpa [hps] using hver
    · have hhas : hasComplaint compl = true :=
        List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hck]⟩
      obtain ⟨rm, _, hval⟩ := hres.resolve_left (not_not.mpr hhas)
      have hkval := (List.all_eq_true.mp hval) k (List.mem_finRange k)
      cases hrm : rm k <;> simp_all

private theorem stepFinishDealPure_some (hSum : ctx.params.threshold + ctx.C.card < n) {i : Fin n}
    {stH : ctx.HState} {stN : ctx.NState} (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH stN)
    (hdn : stH.dealOut i = none) {b : Bool} (hb : (ctx.stepFin i stH stN).1.dealOut i = some b) :
    (b = false → netAborted ctx (ctx.stepFin i stH stN).2) ∧
      (b = true → ∃ Cv, (ctx.stepFin i stH stN).1.dealCommit i = some Cv ∧
        netCommitted ctx (ctx.stepFin i stH stN).2 Cv ∧
        (extractCorruptSecret ctx i stH stN) • ctx.g = Cv 0) := by
  have hauth : Shamir.authorized ctx.params (Finset.univ \ ctx.C) := by
    rw [Shamir.authorized, Finset.card_sdiff_of_subset (Finset.subset_univ ctx.C)]
    have hle : ctx.C.card ≤ n := by simpa using Finset.card_le_univ ctx.C
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  simp only [stepFinishDealPure, hdn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    VSSNetState.onInput_pollCommit_snd] at hb ⊢
  rcases hrc : (ctx.netIn i .pollCommit stN).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> simp only [hrc] at hb ⊢ <;>
    try exact (Option.some_ne_none b (hb.symm.trans hdn)).elim
  · simp only [Function.update_self, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ => Or.inl (by grind), nofun⟩
  · cases hpc : pollComplainMap i stN with
    | none => simp [hpc, hdn] at hb
    | some compl =>
      have hCv : stN.commitBcast.outcome = some (some Cv) := by grind
      have hExt (hres : ¬hasComplaint compl ∨
          ∃ rm, (ctx.netIn i .pollResolve stN).1 = some (.resolveOut (.delivered (some rm))) ∧
            validResMap ctx.params ctx.g Cv compl rm = true) :
          (extractCorruptSecret ctx i stH stN) • ctx.g = Cv 0 :=
        Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified ctx.params ctx.g Cv hauth _
          fun k => verifyShare_honestShareAtDeal hCv hpc hres
            (hc k.val (Finset.mem_sdiff.mp k.property).2)
      obtain ⟨hks, rfl⟩ := pollComplainMap_props i hpc
      simp only [hpc] at hb ⊢
      split_ifs at hb ⊢ with hnc
      · simp only [Function.update_self, Option.some.injEq] at hb
        subst hb
        have hno : ¬hasComplaint (fun k => (stN.complainBcast k).outcome.getD none) := by
          simpa using hnc
        exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inl hno⟩, hExt (Or.inl hno)⟩⟩
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (by simpa using hnc : hasComplaint _ = true)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks k)
      have hcomp : ∃ k, (stN.complainBcast k).outcome = some (some true) := ⟨k, by grind⟩
      dsimp only [finishDealOfReplies] at hb ⊢
      rcases hrr : (ctx.netIn i .pollResolve stN).1 with
        _ | ⟨_ | _ | _ | ⟨⟨_ | rm⟩⟩ | _⟩ <;>
        simp only [hrr, VSSNetState.onInput_pollResolve_snd] at hb ⊢ <;>
        try exact (Option.some_ne_none b (hb.symm.trans hdn)).elim
      · simp only [Function.update_self, Option.some.injEq] at hb
        subst hb
        exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp, Or.inl (by grind)⟩, nofun⟩
      · have hres : stN.resolveBcast.outcome = some (some rm) := by grind
        by_cases hval : validResMap ctx.params ctx.g Cv
            (fun k => (stN.complainBcast k).outcome.getD none) rm = true
        · simp only [hval, ↓reduceIte, Function.update_self, Option.some.injEq] at hb ⊢
          subst hb
          exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inr ⟨rm, hres, hval⟩⟩,
            hExt (Or.inr ⟨rm, hrr, hval⟩)⟩⟩
        · simp only [hval, Bool.false_eq_true, ↓reduceIte, Function.update_self,
            Option.some.injEq] at hb
          subst hb
          exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp, Or.inr ⟨rm, hres, hks, by simpa using hval⟩⟩,
            nofun⟩

private theorem invCorrupt_of_deliverDeal {st : ctx.SState} {stF : VSSState n F}
    (inv : InvCorrupt ctx st stF) {stH' : ctx.HState}
    (hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j stH' st.net)
    (hid : dealerIdle stH') (hoo : stH'.openOut = st.hybrid.openOut)
    {i : Fin n} (hoth : ∀ j ≠ i, stH'.dealOut j = st.hybrid.dealOut j ∧
      stH'.dealCommit j = st.hybrid.dealCommit j)
    {b : Bool} (hp : stH'.dealOut i = some b) (val : F)
    (hab : b = false → netAborted ctx st.net)
    (hcom : b = true → ∃ Cv, stH'.dealCommit i = some Cv ∧ netCommitted ctx st.net Cv ∧
      val • ctx.g = Cv 0) :
    InvCorrupt ctx { st with hybrid := stH' } { stF with
      dealOutcome := some (stF.dealOutcome.getD (if b then some val else none)),
      dealtDelivered := insert i stF.dealtDelivered } := by
  generalize ho : stF.dealOutcome.getD (if b then some val else none) = o
  have hold : ∀ x, stF.dealOutcome = some x → x = o := fun x h => by rw [← ho, h, Option.getD_some]
  have hG : (o = none → netAborted ctx st.net) ∧
      ∀ v, o = some v → ∃ Cv, netCommitted ctx st.net Cv ∧ v • ctx.g = Cv 0 := by
    rcases hdo : stF.dealOutcome with _ | _ | v₀
    · cases b <;> simp only [hdo, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at ho <;>
        subst ho
      · exact ⟨fun _ => hab rfl, nofun⟩
      · obtain ⟨Cv, -, hnc, hv⟩ := hcom rfl
        exact ⟨nofun, fun v h => ⟨Cv, hnc, Option.some.inj h ▸ hv⟩⟩
    · rw [← hold _ hdo]
      exact ⟨fun _ => inv.dealAbortNet hdo, nofun⟩
    · obtain ⟨Cv, hnc, hv⟩ := inv.dealOkNet v₀ hdo
      rw [← hold _ hdo]
      exact ⟨nofun, fun v h => ⟨Cv, hnc, Option.some.inj h ▸ hv⟩⟩
  have hb0 : b = false → o = none := fun hb => by
    cases o with
    | none => rfl
    | some v => exact (not_netAborted_of_netCommitted (hG.2 v rfl).choose_spec.1 (hab hb)).elim
  have hb1 : b = true → ∃ Cv v, stH'.dealCommit i = some Cv ∧ o = some v ∧ v • ctx.g = Cv 0 :=
    fun hb => by
      obtain ⟨Cv, hdc, hnc, -⟩ := hcom hb
      cases o with
      | none => exact (not_netAborted_of_netCommitted hnc (hG.1 rfl)).elim
      | some v =>
        obtain ⟨Cv', hnc', hv⟩ := hG.2 v rfl
        obtain rfl : Cv = Cv' := by grind [hnc.1, hnc'.1]
        exact ⟨Cv, v, hdc, rfl, hv⟩
  exact
    { toSharedOpenInv := inv.toSharedOpenInv.deliverDeal hoo hoth hp hold hb0 hb1
      idle := hid
      complainHonest := hc
      dealAbortNet := fun h => hG.1 (Option.some.inj h)
      dealOkNet := fun v h => hG.2 v (Option.some.inj h) }

private theorem invCorrupt_step_finishDeal (hd : ctx.dealer ∈ ctx.C)
    (hSum : ctx.params.threshold + ctx.C.card < n) (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvCorrupt ctx st stF) :
    ctx.StepRel (InvCorrupt ctx) (vssProj ctx) st stF (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  by_cases hskip : (decide (i ∈ ctx.C) || (st.hybrid.dealOut i).isSome) = true
  · refine step_fin_pure (vssProj ctx) i ?_ (by simp [simStepFinishDeal, hskip]) inv
    by_cases hi : i ∈ ctx.C
    · simp only [vssProj, hi, ↓reduceIte]
    · have hdo : (st.hybrid.dealOut i).isSome = true := by simpa [hi] using hskip
      simp only [vssProj, hi, ↓reduceIte, stepFinishDealPure, hdo]
  have hi : i ∉ ctx.C := fun h => by simp [h] at hskip
  have hdn : st.hybrid.dealOut i = none := by simpa [hi, Option.isSome_iff_ne_none] using hskip
  let p := ctx.stepFin i st.hybrid st.net
  obtain ⟨h1, h2, h3, h4, hchk, hor, -, hoo, hoth, hps⟩ :=
    stepFinishDealPure_fields ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
  have hid : dealerIdle p.1 :=
    ⟨h1 ▸ inv.idle.1, h2 ▸ inv.idle.2.1, h3.trans inv.idle.2.2.1, h4.trans inv.idle.2.2.2⟩
  have hc : ∀ j ∉ ctx.C, HonestComplainBcastInv ctx j p.1 st.net := fun j hj =>
    honestComplainBcastInv_of_unchanged (inv.complainHonest j hj) (congrFun hchk j)
      (fun ho => by
        rcases eq_or_ne j i with rfl | hji
        · exact not_not.mp fun hne => ho (hps hne)
        · exact (hoth j hji).2.2) rfl (fun _ => id)
  cases hp : p.1.dealOut i with
  | none =>
    exact step_fin_pure (vssProj ctx) i (st' := { st with hybrid := p.1 })
      (by simp [vssProj, hi, p, stepFinishDealPure_openReq, hor])
      (by simp [simStepFinishDeal, hskip, p, hp])
      (invCorrupt_of_netStep inv (NetStepRel.refl st.net) hc hid hoo
        (funext fun j => (eq_or_ne j i).elim (fun h => h ▸ hp.trans hdn.symm)
          fun hji => (hoth j hji).1)
        fun j _ hj => (hoth j fun h => by simp [h, hdn] at hj).2.1)
  | some b =>
    let val := extractCorruptSecret ctx i st.hybrid st.net
    refine step_fin_backdoor (vssProj ctx) i (st' := { st with hybrid := p.1 })
      (stF' := { stF with
        dealOutcome := some (stF.dealOutcome.getD (if b then some val else none))
        dealtDelivered := insert i stF.dealtDelivered })
      (.corruptDeal (if b then some val else none)) (.deliverDeal i)
      (by simp [vssProj, hi, p, stepFinishDealPure_openReq, hor])
      (by
        cases b <;>
          simp only [simH_stepFinishDeal, simStepFinishDeal, hskip, Bool.false_eq_true, ↓reduceIte,
            p, hp, hd, val, stepFinishDealPure_snd] <;>
          rfl)
      (by cases hdo : stF.dealOutcome <;> simp [VSSState.onBackdoor, inv.corruptEq, hd, hdo]) ?_
    obtain ⟨hbf, hbt⟩ := stepFinishDealPure_some hSum inv.complainHonest hdn hp
    exact invCorrupt_of_deliverDeal inv hc hid hoo
      (fun j hji => ⟨(hoth j hji).1, (hoth j hji).2.1⟩) hp val
      (fun hb => by simpa using hbf hb)
      (fun hb =>
        let ⟨Cv, hdc, hnc, hval⟩ := hbt hb
        ⟨Cv, hdc, by simpa using hnc, hval⟩)

private theorem eval_exec_vssProtocol_eq_ideal_corrupt (hg : ctx.g ≠ 0) (hd : ctx.dealer ∈ ctx.C)
    (hSum : ctx.params.threshold + ctx.C.card < n) {α : Type}
    (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR) α) :
    (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  refine eval_exec_vssProtocol_eq_of_ops hg invCorrupt_openOps
    (by
      simp only [vssProj, Prod.mk.injEq, and_true]
      congr 1
      funext j
      simp)
    invCorrupt_init ?_ ?_ ?_ ?_ (fun i _ _ inv => invCorrupt_step_finishDeal hd hSum i inv) ?_ ?_
    program
  · intro i m st stF inv hi
    have hne : i ≠ ctx.dealer := fun he => hi (he ▸ hd)
    exact step_party (vssProj ctx) i (.deal m) none
      (by simp [vssProj, hi, hne]) (by simp [hi, VSSState.onInput, hne]) inv
  · intro st stF inv
    exact step_pure (vssProj ctx) (.inr (.inl .ack))
      (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
      (by simp [vssProj, hd]) (by simp [simStepDealer, hd]) inv
  · intro i st stF inv
    by_cases hskip : i ∈ ctx.C ∨ st.hybrid.checked i = true
    · exact step_check (vssProj ctx) i
        (by rcases hskip with hi | hc
            · simp [vssProj, hi]
            · by_cases hi : i ∈ ctx.C <;> simp [vssProj, hi, stepPartyCheckPure, hc])
        (by rcases hskip with h | h <;> simp [simStepPartyCheck, h]) inv
    obtain ⟨hi, hchk⟩ := not_or.mp hskip
    obtain ⟨⟨c, ps, hp1⟩, hm, hc⟩ := stepPartyCheckPure_props i st.hybrid st.net inv.complainHonest
    exact step_check (vssProj ctx) i (by simp [vssProj, hi, stepPartyCheckPure_openReq, hp1])
      (by simp [simStepPartyCheck, hi, hd, hchk])
      (invCorrupt_of_netStep inv hm hc (hp1 ▸ inv.idle) (hp1 ▸ rfl) (hp1 ▸ rfl)
        fun _ _ _ => hp1 ▸ rfl)
  · intro st stF inv
    exact step_resolve (vssProj ctx) (by simp [vssProj, hd])
      (by simp [simStepDealerResolve, hd]) inv
  · intro i st stF inv hi hos hdo hmem
    have hS : ctx.simH (.inr (.inl (.stepOpen i))) st =
        ProbOracleComp.query (.inr .poll) >>= simOpenCont ctx i st := by
      simp [simStepOpen, hi, hos, hdo]
    cases hps : st.hybrid.partyShare i with
    | none =>
      exact step_open_poll (vssProj ctx) i
        (by simp [vssProj, hi, stepOpenPure, hmem, hos, hdo, hps])
        hS (by simp [simOpenCont, VSSState.status, hmem, hd, hps]) inv
    | some σ =>
      exact step_open_poll (vssProj ctx) i
        (st' := { st with
          hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
          net := (ctx.netIn i (.sendOpen σ) st.net).2 })
        (by simp [vssProj, hi, stepOpenPure, hmem, hos, hdo, hps]) hS
        (by simp [simOpenCont, VSSState.status, hmem, hps, hd])
        { inv with
          complainHonest := fun j hj => honestComplainBcastInv_of_unchanged
            (inv.complainHonest j hj) rfl (fun _ => rfl) rfl (fun _ => id) }
  · intro subQ st stF inv
    exact step_subNet (vssProj ctx) subQ rfl rfl
      (invCorrupt_of_netStep inv (netStepRel_stepRouted subQ st.net)
        (fun j hj => honestComplainBcastInv_stepRouted subQ hj (inv.complainHonest j hj))
        inv.idle rfl rfl fun _ _ _ => rfl)

end CorruptKernel

/-! ### 4. Honest-dealer kernel (`dealer ∉ C`) -/

section HonestKernel

variable {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
  {ctx : VSSCtx n F G}

private noncomputable def rSimOf (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (s : F) (σT : Fin n → F) : Shamir.Randomness ctx.params :=
  Shamir.interpCoeffs ctx.params ctx.T hT.le s fun j => σT j.val

private theorem share_rSimOf (hT : ctx.T.card = ctx.params.threshold) (s : F) (σT : Fin n → F)
    {j : Fin n} (hj : j ∈ ctx.T) : Shamir.share ctx.params (rSimOf ctx hT s σT) s j = σT j :=
  Shamir.share_interpCoeffs ctx.params ctx.T hT.le s (fun k => σT k.val) ⟨j, hj⟩

private noncomputable def overrideSharesNet (ctx : VSSCtx n F G)
    (r : Shamir.Randomness ctx.params) (s : F) (net : ctx.NState) : ctx.NState :=
  { net with
    shareChan := fun j =>
      let c := net.shareChan j
      if j ∈ ctx.C then c
      else { c with msg := some (ctx.codec.enc (Shamir.share ctx.params r s j)) } }

@[local simp] private theorem pollComplainMap_overrideSharesNet
    (r : Shamir.Randomness ctx.params) (s : F) (i : Fin n) (net : ctx.NState) :
    pollComplainMap i (overrideSharesNet ctx r s net) = pollComplainMap i net := rfl

private noncomputable def honestHybridOf (ctx : VSSCtx n F G)
    (hT : ctx.T.card = ctx.params.threshold) (st : ctx.SState) (stF : VSSState n F) :
    ctx.HState :=
  let rand := if st.hybrid.dealerSent then
      match stF.submitted, st.simTShares with
      | some s, some σT => some (rSimOf ctx hT s σT)
      | _, _ => none
    else none
  { dealerInput := stF.submitted
    dealerRand := rand
    dealerSent := st.hybrid.dealerSent
    dealerResolved := st.hybrid.dealerResolved
    checked := st.hybrid.checked
    partyShare := fun j =>
      match stF.submitted, rand with
      | some s, some r =>
        if st.hybrid.checked j then some (Shamir.share ctx.params r s j) else none
      | _, _ => none
    dealOut := st.hybrid.dealOut
    dealCommit := st.hybrid.dealCommit
    openReq := fun j => if j ∈ ctx.C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)
    openSent := st.hybrid.openSent
    openOut := st.hybrid.openOut }

private noncomputable def honestNetOf (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) : ctx.NState :=
  if st.hybrid.dealerSent then
    match stF.submitted, st.simTShares with
    | some s, some σT => overrideSharesNet ctx (rSimOf ctx hT s σT) s st.net
    | _, _ => st.net
  else st.net

private theorem honestNetOf_bcast_eq {α : Type} (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) (f : ctx.NState → α)
    (hf : ∀ r s net, f (overrideSharesNet ctx r s net) = f net) :
    f (honestNetOf ctx hT st stF) = f st.net := by
  dsimp only [honestNetOf]
  split_ifs
  · cases stF.submitted <;> cases st.simTShares <;> simp [hf]
  · rfl

@[local simp] private theorem honestNetOf_commitBcast (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) :
    (honestNetOf ctx hT st stF).commitBcast = st.net.commitBcast :=
  honestNetOf_bcast_eq hT st stF VSSNetState.commitBcast fun _ _ _ => rfl

@[local simp] private theorem honestNetOf_complainBcast (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) :
    (honestNetOf ctx hT st stF).complainBcast = st.net.complainBcast :=
  honestNetOf_bcast_eq hT st stF VSSNetState.complainBcast fun _ _ _ => rfl

@[local simp] private theorem honestNetOf_resolveBcast (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) :
    (honestNetOf ctx hT st stF).resolveBcast = st.net.resolveBcast :=
  honestNetOf_bcast_eq hT st stF VSSNetState.resolveBcast fun _ _ _ => rfl

@[local simp] private theorem honestNetOf_openBcast (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) :
    (honestNetOf ctx hT st stF).openBcast = st.net.openBcast :=
  honestNetOf_bcast_eq hT st stF VSSNetState.openBcast fun _ _ _ => rfl

private theorem honestNetOf_recvShare {hT : ctx.T.card = ctx.params.threshold} {i : Fin n}
    (hi : i ∉ ctx.C) {st : ctx.SState} {stF : VSSState n F} :
    ((honestNetOf ctx hT st stF).onInput ctx.dealer ctx.codec i .recvShare).2 =
      honestNetOf ctx hT
        { st with net := (st.net.onInput ctx.dealer ctx.codec i .recvShare).2 } stF := by
  dsimp only [honestNetOf]
  split_ifs
  · rcases stF.submitted with _ | s <;> rcases st.simTShares with _ | σT <;> try rfl
    simp only [VSSNetState.onInput, overrideSharesNet, hi, ↓reduceIte]
    congr 1
    funext j
    by_cases hji : j = i <;> simp [hi, hji, SmtState.input]
  · rfl

private noncomputable def honestProj (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold) :
    ctx.Proj := fun s => (honestHybridOf ctx hT s.1 s.2, honestNetOf ctx hT s.1 s.2)

private structure InvHonest (ctx : VSSCtx n F G) (hT : ctx.T.card = ctx.params.threshold)
    (st : ctx.SState) (stF : VSSState n F) : Prop extends SharedOpenInv ctx st stF where
  notSent : ¬st.hybrid.dealerSent →
    st.simTShares = none ∧ stF.dealOutcome = none ∧ ¬st.hybrid.dealerResolved ∧
      (∀ j, st.hybrid.checked j = false) ∧
      (∀ j ∉ ctx.C, st.hybrid.dealOut j = none ∧ st.hybrid.dealCommit j = none ∧
        ¬st.hybrid.openSent j ∧ st.hybrid.openOut j = none) ∧
      st.net.commitBcast.submitted = none ∧ st.net.resolveBcast.submitted = none ∧
      (∀ j, (st.net.shareChan j).msg = none ∧ (st.net.shareChan j).live = false ∧
        (st.net.shareChan j).delivered = false)
  sentOk : st.hybrid.dealerSent = true →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      st.net.commitBcast.submitted =
        some (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s) ∧
      (∀ j, (st.net.shareChan j).msg = some (ctx.codec.enc (if j ∈ ctx.T then σT j else 0)))
  commitHonest : HonestBcast st.net.commitBcast
  resolveHonest : HonestBcast st.net.resolveBcast
  notResolved : ¬st.hybrid.dealerResolved → st.net.resolveBcast.submitted = none
  resolveSubmitted : ∀ rm, st.net.resolveBcast.submitted = some rm →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      ∃ compl : Fin n → Option Bool,
        (∀ k, compl k = (st.net.complainBcast k).outcome.getD none ∧
          (st.net.complainBcast k).outcome.isSome) ∧
        hasComplaint compl = true ∧
        rm = fun j => if compl j == some true then some (σT j) else none
  complainHonest : ∀ j ∉ ctx.C, HonestBcast (st.net.complainBcast j) ∧
    ((st.net.complainBcast j).submitted = none ∨ (st.net.complainBcast j).submitted = some false) ∧
    (st.hybrid.checked j = true ↔ (st.net.complainBcast j).submitted = some false)
  dealOutcomeSync :
    stF.dealOutcome = none ∨ ∃ s, stF.submitted = some s ∧ stF.dealOutcome = some (some s)
  dealChecked : ∀ j ∉ ctx.C, st.hybrid.dealOut j = some true → st.hybrid.checked j = true
  dealNeFalse : ∀ j ∉ ctx.C, st.hybrid.dealOut j ≠ some false

private theorem InvHonest.sent_of_commit {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    {Cv : Fin (ctx.params.threshold + 1) → G} (h : st.net.commitBcast.submitted = some Cv) :
    st.hybrid.dealerSent = true := by
  by_contra hns
  obtain ⟨-, -, -, -, -, h0, -⟩ := inv.notSent hns
  simp [h0] at h

private theorem InvHonest.sent_of_dealOut {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    {j : Fin n} (hj : j ∉ ctx.C) {b : Bool} (h : st.hybrid.dealOut j = some b) :
    st.hybrid.dealerSent = true := by
  by_contra hns
  obtain ⟨-, -, -, -, hpar, -⟩ := inv.notSent hns
  simp [(hpar j hj).1] at h

private theorem InvHonest.of_shareChan {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) {net : ctx.NState}
    (hc : net.commitBcast = st.net.commitBcast) (hco : net.complainBcast = st.net.complainBcast)
    (hr : net.resolveBcast = st.net.resolveBcast)
    (hm : ∀ j, (net.shareChan j).msg = (st.net.shareChan j).msg)
    (hns : ¬st.hybrid.dealerSent → ∀ j, (net.shareChan j).live = false ∧
      (net.shareChan j).delivered = false) :
    InvHonest ctx hT { st with net := net } stF :=
  { inv with
    notSent := fun hn =>
      let ⟨h1, h2, h3, hchk, h4, h5, h6, h7⟩ := inv.notSent hn
      ⟨h1, h2, h3, hchk, h4, hc ▸ h5, hr ▸ h6, fun j => ⟨(hm j).trans (h7 j).1, hns hn j⟩⟩
    sentOk := fun hd =>
      let ⟨s, σT, hs, hsim, hcb, hmsg⟩ := inv.sentOk hd
      ⟨s, σT, hs, hsim, hc ▸ hcb, fun j => (hm j).trans (hmsg j)⟩
    commitHonest := hc ▸ inv.commitHonest
    resolveHonest := hr ▸ inv.resolveHonest
    notResolved := fun hn => hr ▸ inv.notResolved hn
    resolveSubmitted := fun rm h =>
      let ⟨s, σT, hs, hsim, compl, hck, hhas, hrm⟩ := inv.resolveSubmitted rm (hr ▸ h)
      ⟨s, σT, hs, hsim, compl, fun k => hco ▸ hck k, hhas, hrm⟩
    complainHonest := fun j hj => hco ▸ inv.complainHonest j hj }

private theorem invHonest_init (hd : ctx.dealer ∉ ctx.C) (hT : ctx.T.card = ctx.params.threshold) :
    InvHonest ctx hT { net := ctx.initNet } { corrupt := ctx.C } where
  toSharedOpenInv := SharedOpenInv.init
  notSent _ := ⟨rfl, rfl, Bool.false_ne_true, fun _ => rfl,
    fun _ _ => ⟨rfl, rfl, Bool.false_ne_true, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  sentOk h := by simp at h
  commitHonest := HonestBcast.of_init hd
  resolveHonest := HonestBcast.of_init hd
  notResolved _ := rfl
  resolveSubmitted _ h := by cases h
  complainHonest j hj :=
    ⟨HonestBcast.of_init hj, Or.inl rfl, ⟨Bool.false_ne_true.elim, fun h => by cases h⟩⟩
  dealOutcomeSync := Or.inl rfl
  dealChecked _ _ h := nomatch h
  dealNeFalse _ _ h := nomatch h

private theorem invHonest_openOps (hT : ctx.T.card = ctx.params.threshold) :
    SharedOpenOps ctx (InvHonest ctx hT) (honestProj ctx hT) where
  toShared inv := inv.toSharedOpenInv
  proj_eq st stF _ :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [honestProj, VSSHybridState.partyView, honestHybridOf], by simp [honestProj]⟩
  insertOpenReq inv hi hv hdd :=
    ⟨{ inv with toSharedOpenInv := inv.toSharedOpenInv.insertOpenReq hv hdd }, by
      dsimp only [honestProj, honestHybridOf, honestNetOf]
      simp only [Prod.mk.injEq, VSSHybridState.mk.injEq, true_and, and_true]
      exact update_openReq_insert ctx.C _ _ hi⟩
  deliverOpen inv hi hdi hv hw :=
    ⟨{ inv with
        toSharedOpenInv := inv.toSharedOpenInv.deliverOpen hv hw
        notSent := fun hn => False.elim (hn (inv.sent_of_dealOut hi hdi)) }, rfl⟩

private theorem invHonest_step_party_deal {hT : ctx.T.card = ctx.params.threshold}
    (i : Fin n) (hi : i ∉ ctx.C) (m : F) {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inl (i, .deal m)) := by
  by_cases hact : i = ctx.dealer ∧ stF.submitted.isNone = true ∧ !st.hybrid.dealerSent = true
  · obtain ⟨rfl, hsub, hns⟩ := hact
    have hns' : ¬st.hybrid.dealerSent := by simpa using hns
    obtain ⟨-, hdo, -, -, -, -, hres0, -⟩ := inv.notSent hns'
    exact step_party (honestProj ctx hT) ctx.dealer (.deal m) none
      (stF' := { stF with submitted := some m })
      (by simp [honestProj, hi, honestHybridOf, honestNetOf, hsub, Bool.eq_false_iff.mpr hns'])
      (by simp [hi, VSSState.onInput, hsub, hdo])
      { inv with
        sentOk := fun hs => False.elim (hns' hs)
        resolveSubmitted := fun rm hr => by simp [hres0] at hr
        dealOutcomeSync := Or.inl hdo }
  · have hst : stF.onInput ctx.dealer i (.deal m) = (none, stF) := by
      dsimp only [VSSState.onInput]
      split_ifs with hc
      · exfalso
        refine hact ⟨hc.1, hc.2.1, ?_⟩
        by_contra hds
        obtain ⟨_, _, hsub, _⟩ := inv.sentOk (Bool.eq_true_of_not_eq_false (by simpa using hds))
        simp [hsub] at hc
      · rfl
    have hLnone : (i = ctx.dealer && stF.submitted.isNone && !st.hybrid.dealerSent) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hact ⟨h.1.1, h.1.2, h.2⟩
    exact step_party (honestProj ctx hT) i (.deal m) none
      (by simp [honestProj, hi, honestHybridOf, hLnone]) (by simp [hi, hst]) inv

private theorem shareChan_override_update (f : Fin n → F) (j : Fin n) (ch : Fin n → SmtState)
    (c' : SmtState) :
    (fun k =>
      let c := Function.update ch j c' k
      if k ∈ ctx.C then c else { c with msg := some (ctx.codec.enc (f k)) }) =
      Function.update (fun k =>
        let c := ch k
        if k ∈ ctx.C then c else { c with msg := some (ctx.codec.enc (f k)) })
        j (if j ∈ ctx.C then c' else { c' with msg := some (ctx.codec.enc (f j)) }) := by
  funext k
  by_cases hkj : k = j <;> simp [hkj]

private theorem honestNetOf_stepRouted (hd : ctx.dealer ∉ ctx.C)
    (hT : ctx.T.card = ctx.params.threshold) (subQ : ctx.SubQ)
    {st : ctx.SState} {stF : VSSState n F}
    (hsent : st.hybrid.dealerSent = true → ∃ s σT, stF.submitted = some s ∧
      st.simTShares = some σT ∧ ∀ j, (st.net.shareChan j).msg.isSome = true) :
    ctx.stepNet subQ (honestNetOf ctx hT st stF) =
      ((ctx.stepNet subQ st.net).1,
        honestNetOf ctx hT { st with net := (ctx.stepNet subQ st.net).2 } stF) := by
  by_cases hds : st.hybrid.dealerSent
  · obtain ⟨s, σT, hsub, hsim, hmsg⟩ := hsent hds
    rcases subQ with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ ctx.C
      · have hne : i ≠ ctx.dealer := fun he => hd (he ▸ hi)
        cases x
        case recvShare =>
          simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, ↓reduceIte,
            VSSNetState.onInput, honestNetOf, overrideSharesNet, hds, hsub, hsim, Prod.mk.injEq,
            VSSNetState.mk.injEq, true_and, and_true]
          simpa [hi] using (shareChan_override_update (ctx := ctx)
            (Shamir.share ctx.params (rSimOf ctx hT s σT) s) i st.net.shareChan _).symm
        all_goals
          simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, honestNetOf, overrideSharesNet,
            hds, hsub, hsim, VSSNetState.onInput, hne]
      · simp [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, honestNetOf, hds, hsub, hsim]
    · cases bq with
      | shareB j q =>
        by_cases hj : j ∈ ctx.C
        · simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inr, VSSNetState.onBackdoor,
            honestNetOf, overrideSharesNet, hds, hsub, hsim, ↓reduceIte, hj, Prod.mk.injEq,
            VSSNetState.mk.injEq, true_and, and_true]
          simpa [hj] using (shareChan_override_update (ctx := ctx)
            (Shamir.share ctx.params (rSimOf ctx hT s σT) s) j st.net.shareChan _).symm
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
          simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inr, VSSNetState.onBackdoor,
            honestNetOf, overrideSharesNet, hds, hsub, hsim, ↓reduceIte, hj]
          let w' := some (ctx.codec.enc (Shamir.share ctx.params (rSimOf ctx hT s σT) s j))
          have h₁ : (SmtState.backdoor q { st.net.shareChan j with msg := w' }).1 =
              (SmtState.backdoor q (st.net.shareChan j)).1 := by
            cases q <;> simp [SmtState.backdoor, hw, w']
            split_ifs <;> simp [hw]
          have h₂ : (SmtState.backdoor q { st.net.shareChan j with msg := w' }).2 =
              { (SmtState.backdoor q (st.net.shareChan j)).2 with msg := w' } := by
            cases q <;> simp only [SmtState.backdoor]
            split_ifs <;> rfl
          refine Prod.ext (congrArg (Sum.inr ∘ VSSNetBackR.shareR) h₁)
            (congrArg (fun ch => { st.net with shareChan := ch }) ?_)
          rw [h₂]
          funext k
          by_cases hkj : k = j <;> simp [hj, hkj, w']
      | commitB _ | complainB _ _ | resolveB _ | openB _ =>
        simp [VSSCtx.stepNet, honestNetOf, overrideSharesNet, hds, hsub, hsim,
          VSSNetState.onBackdoor]
  · simp [VSSCtx.stepNet, honestNetOf, hds]

private theorem vssNet_stepRouted_preserves (hd : ctx.dealer ∉ ctx.C) (subQ : ctx.SubQ)
    (net : ctx.NState) :
    let s' := (ctx.stepNet subQ net).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    (∀ j, (net.shareChan j).msg = none → (net.shareChan j).live = false →
      (net.shareChan j).delivered = false →
      (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
        (s'.shareChan j).delivered = false) ∧
    (∀ j w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ctx.C
    · have hne : i ≠ ctx.dealer := fun he => hd (he ▸ hi)
      have hsub := (vssNet_onInput_ne_submitted ctx.dealer ctx.codec hi x net).2 hd
      simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, ↓reduceIte]
      refine ⟨hsub.1, hsub.2, ?_, ?_⟩
      · intro j h1 h2 h3
        cases x
        case recvShare =>
          rcases eq_or_ne j i with rfl | hji <;>
            simp [VSSNetState.onInput, SmtState.input, h1, h2, h3, ‹_›]
        all_goals simp [VSSNetState.onInput, hne, h1, h2, h3]
      · intro j w h
        cases x
        case recvShare =>
          rcases eq_or_ne j i with rfl | hji
          · by_cases hdel : (net.shareChan j).delivered <;>
              simp [VSSNetState.onInput, SmtState.input, h, hdel]
          · simp [VSSNetState.onInput, hji, h]
        all_goals simp [VSSNetState.onInput, hne, h]
    · simp only [VSSCtx.stepNet, VSSNetState.stepRouted_inl, hi, ↓reduceIte]
      exact ⟨trivial, trivial, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h⟩
  · cases bq with
    | commitB q =>
      exact ⟨BroadcastState.onBackdoor_submitted_eq q _, rfl, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩,
        fun _ _ h => h⟩
    | resolveB q =>
      exact ⟨rfl, BroadcastState.onBackdoor_submitted_eq q _, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩,
        fun _ _ h => h⟩
    | complainB _ _ | openB _ =>
      exact ⟨rfl, rfl, fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, fun _ _ h => h⟩
    | shareB j q =>
      refine ⟨rfl, rfl, fun k h1 h2 h3 => ?_, fun k w h => ?_⟩
      · rcases eq_or_ne k j with rfl | hkj
        · cases q <;> simp [VSSCtx.stepNet, VSSNetState.onBackdoor, SmtState.backdoor, h1, h2, h3]
        · simp [VSSCtx.stepNet, VSSNetState.onBackdoor, hkj, h1, h2, h3]
      · rcases eq_or_ne k j with rfl | hkj
        · cases q <;> by_cases hl : (net.shareChan k).live <;>
            simp [VSSCtx.stepNet, VSSNetState.onBackdoor, SmtState.backdoor, h, hl]
        · simp [VSSCtx.stepNet, VSSNetState.onBackdoor, hkj, h]

private theorem invHonest_step_subNet (hd : ctx.dealer ∉ ctx.C)
    {hT : ctx.T.card = ctx.params.threshold} (subQ : ctx.SubQ)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inr (.inr (.inr subQ))) := by
  have hnet := netStepRel_stepRouted (ctx := ctx) subQ st.net
  have hr := honestNetOf_stepRouted hd hT subQ fun hds =>
    let ⟨s, σT, hsub, hsim, _, hmsg⟩ := inv.sentOk hds
    ⟨s, σT, hsub, hsim, fun j => by simp [hmsg j]⟩
  obtain ⟨hpc, hpr, hpch, hpm⟩ := vssNet_stepRouted_preserves hd subQ st.net
  exact step_subNet (honestProj ctx hT) subQ rfl hr
    { inv with
      notSent := fun hn =>
        let ⟨h1, h2, h3, hchk, h4, h5, h6, h7⟩ := inv.notSent hn
        ⟨h1, h2, h3, hchk, h4, hpc ▸ h5, hpr ▸ h6,
          fun j => hpch j (h7 j).1 (h7 j).2.1 (h7 j).2.2⟩
      sentOk := fun hds =>
        let ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
        ⟨s, σT, hsub, hsim, hpc ▸ hcb, fun j => hpm j _ (hmsg j)⟩
      commitHonest := inv.commitHonest.of_stepRel hnet.1
      resolveHonest := inv.resolveHonest.of_stepRel hnet.2.2
      notResolved := fun hn => hpr ▸ inv.notResolved hn
      resolveSubmitted := fun rm hrm => by
        obtain ⟨s, σT, hsub, hsim, compl, hck, hhas, hrmeq⟩ :=
          inv.resolveSubmitted rm (hpr ▸ hrm)
        exact ⟨s, σT, hsub, hsim, compl, fun k => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hck k).2
          simp [(hck k).1, hv, (hnet.2.1 k).outcome_mono v hv], hhas, hrmeq⟩
      complainHonest := fun j hj =>
        let ⟨h1, h2, h3⟩ := inv.complainHonest j hj
        have hpcb := stepRouted_complainBcast_submitted (ctx := ctx) (stN := st.net) subQ hj
        ⟨h1.of_stepRel (hnet.2.1 j), hpcb ▸ h2, hpcb ▸ h3⟩ }

private theorem flushSharesNet_overrideSharesNet (r : Shamir.Randomness ctx.params) (s : F)
    (ps : List (Fin n)) (net : ctx.NState) (hmsg : ∀ j, (net.shareChan j).msg.isSome = true) :
    flushSharesNet ctx.dealer ctx.codec ps (overrideSharesNet ctx r s net) =
      overrideSharesNet ctx r s (flushSharesNet ctx.dealer ctx.codec ps net) := by
  induction ps generalizing net with
  | nil => rfl
  | cons a rest ih =>
    have hfl' : (ctx.netIn ctx.dealer (.flushShare a) (overrideSharesNet ctx r s net)).2 =
        overrideSharesNet ctx r s (ctx.netIn ctx.dealer (.flushShare a) net).2 := by
      simp only [VSSCtx.netIn, VSSNetState.onInput, ↓reduceIte, overrideSharesNet]
      congr 1
      funext j
      rcases eq_or_ne j a with rfl | hja
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
        by_cases hj : j ∈ ctx.C <;> by_cases harm : (net.shareChan j).armed <;>
          simp [hj, SmtState.input, hw, harm]
      · simp [hja]
    dsimp only [flushSharesNet]
    rw [List.foldl_cons, hfl']
    exact ih _ fun j => by
      have hm1 := flushSharesNet_shareChan_msg ctx.dealer ctx.codec [a] net j
      rw [flushSharesNet, List.foldl_cons, List.foldl_nil] at hm1
      simpa [hm1] using hmsg j

private theorem sendSharesNet_overrideSharesNet (r : Shamir.Randomness ctx.params) (s : F)
    (m₂ : Fin n → F) (hm : ∀ j ∈ ctx.C, m₂ j = Shamir.share ctx.params r s j) (net : ctx.NState)
    (hnone : ∀ j, (net.shareChan j).msg = none) :
    sendSharesNet ctx.dealer ctx.codec (Shamir.share ctx.params r s) (List.finRange n) net =
      overrideSharesNet ctx r s (sendSharesNet ctx.dealer ctx.codec m₂ (List.finRange n) net) ∧
    ∀ j, ((sendSharesNet ctx.dealer ctx.codec m₂ (List.finRange n) net).shareChan j).msg =
      some (ctx.codec.enc (m₂ j)) := by
  have h1s := (sendSharesNet_fields ctx.dealer ctx.codec (Shamir.share ctx.params r s)
    (List.finRange n) net).2.2.2.2
  have h2s := (sendSharesNet_fields ctx.dealer ctx.codec m₂ (List.finRange n) net).2.2.2.2
  refine ⟨?_, fun j => ?_⟩
  · dsimp only [overrideSharesNet]
    rw [VSSNetState.mk.injEq]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    funext j
    rw [h1s j, h2s j]
    simp only [List.mem_finRange, ↓reduceIte]
    by_cases hj : j ∈ ctx.C
    · simp [hj, hm j hj]
    · by_cases harm : (net.shareChan j).armed <;> simp [hj, SmtState.input, hnone j, harm]
  · rw [h2s j]
    simp only [List.mem_finRange, ↓reduceIte, SmtState.input, hnone j]
    by_cases harm : (net.shareChan j).armed <;> simp [harm]

private theorem sendDummy_facts (hC : ctx.C.card ≤ ctx.params.threshold)
    (hT : ctx.T.card = ctx.params.threshold) (s : F) (σT : ↥ctx.T → F) (net : ctx.NState)
    (hnone : ∀ j, (net.shareChan j).msg = none) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ ctx.T then σT ⟨j, hj⟩ else 0
    let C_vec := Shamir.Feldman.interpCoeffCommitOfShares ctx.params ctx.g ctx.T (s • ctx.g) σT
    let net₁ := (ctx.netIn ctx.dealer (.sendCommit C_vec) net).2
    Shamir.interpCoeffs ctx.params ctx.T hT.le s (fun j => σT j) = rSimOf ctx hT s σDummy ∧
      C_vec = Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σDummy) s ∧
      sendSharesNet ctx.dealer ctx.codec (Shamir.share ctx.params (rSimOf ctx hT s σDummy) s)
          (List.finRange n) net₁ = overrideSharesNet ctx (rSimOf ctx hT s σDummy) s
          (sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁) ∧
      ∀ j, ((sendSharesNet ctx.dealer ctx.codec σDummy (List.finRange n) net₁).shareChan j).msg =
        some (ctx.codec.enc (σDummy j)) := by
  intro σDummy C_vec net₁
  have hr : Shamir.interpCoeffs ctx.params ctx.T hT.le s (fun j => σT j) =
      rSimOf ctx hT s σDummy := by
    dsimp only [rSimOf]
    congr 1
    funext ⟨j, hj⟩
    simp [σDummy, hj]
  exact ⟨hr, (Shamir.Feldman.interpCoeffCommitOfShares_interpCoeffs ctx.params ctx.g hT.le s
      σT).trans (by rw [hr]),
    sendSharesNet_overrideSharesNet _ s σDummy
      (fun j hj => (share_rSimOf hT s σDummy ((vssSimT_spec hC).1 hj)).symm) net₁
      fun j => by simp [net₁, VSSCtx.netIn, VSSNetState.onInput, hnone j]⟩

private theorem invHonest_step_dealer (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF (.inr (.inr (.inl .stepDealer))) := by
  by_cases hds : st.hybrid.dealerSent = true
  · obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
    exact step_pure (honestProj ctx hT)
      (st' := { st with net := flushSharesNet ctx.dealer ctx.codec (List.finRange n) st.net })
      (.inr (.inl .ack))
      (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
      (by simp [honestProj, honestHybridOf, honestNetOf, hd, hds, hsub, hsim,
        flushSharesNet_overrideSharesNet _ s _ st.net fun j => by simp [hmsg j]])
      (by simp [simStepDealer, hd, hds])
      (inv.of_shareChan (by simp) (by simp) (by simp) (fun j => by simp) fun hn => absurd hds hn)
  have hns : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
  have hS : ctx.simH (.inr (.inl .stepDealer)) st =
      ProbOracleComp.query (.inr .poll) >>= simStepDealerCont ctx st := by
    simp [simStepDealer, hd, hns]
  cases hsub : stF.submitted with
  | none =>
    exact step_poll_ret (honestProj ctx hT) .stepDealer (simStepDealerCont ctx st)
      (closeEval_real_stepDealer ctx.dealer ctx.params ctx.g ctx.codec ctx.κ ctx.C _ _)
      (by simp [honestProj, honestHybridOf, honestNetOf, hd, hns, hsub])
      hS (by simp [simStepDealerCont, VSSState.status, hsub]) inv
  | some s =>
    obtain ⟨-, -, -, hchk, -, hcb0, hres0, hch⟩ := inv.notSent hds
    let u := ProbComp.uniform (↥ctx.T → F)
    let fSim : (↥ctx.T → F) → ctx.FullR × ctx.SState := fun σT =>
      let σ : Fin n → F := fun j => if hj : j ∈ ctx.T then σT ⟨j, hj⟩ else 0
      (.inr (.inl .ack), ⟨{ st.hybrid with dealerSent := true }, sendSharesNet ctx.dealer ctx.codec
        σ (List.finRange n) (ctx.netIn ctx.dealer (.sendCommit
          (Shamir.Feldman.interpCoeffCommitOfShares ctx.params ctx.g ctx.T (s • ctx.g) σT))
            st.net).2, some σ⟩)
    have hR : Machine.closeEval ((ctx.idealM.handle (.inr (.inr (.inl .stepDealer)))).run (st, stF))
        = u.eval.map fun σT => ((fSim σT).1, (fSim σT).2, stF) := by
      refine (step_poll_eval _ hS (d := u.eval.map fun σT => (fSim σT, stF)) ?_).trans
        (PMF.map_comp _ _ _)
      rw [show simStepDealerCont ctx st (.inr (.status (stF.status ctx.leak))) =
          fSim <$> ProbOracleComp.sample u by
        simp only [simStepDealerCont, VSSState.status, hsub, bind_pure_comp, Functor.map, u]
        rfl, runWith_fvss_sample_map]
    refine ⟨?_, fun y hy => ?_⟩
    · refine (PMF.pure_bind _ _).trans ((closeEval_real_stepDealer ctx.dealer ctx.params ctx.g
        ctx.codec ctx.κ ctx.C _ _).trans ?_)
      simp only [hd, hns, hsub, hR, honestHybridOf, honestNetOf, Bool.false_eq_true, ↓reduceIte,
        PMF.pure_map, u, ProbComp.eval_uniform, ← Shamir.uniformOfFintype_map_interpCoeffs
        ctx.params hT s, PMF.map_comp, Function.comp_def, fSim]
      refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      refine congrArg (PMF.map · _) (funext fun σT => ?_)
      obtain ⟨hr_eq, hc_eq, hsend, -⟩ := sendDummy_facts hC hT s σT st.net fun j => (hch j).1
      simp only [hr_eq, stepDealerWithRand, ← hc_eq, hsend]
      exact congrArg (Sum.inr (Sum.inl VSSHybridNetR.ack), ·) (Prod.ext
        (by simp [honestProj, honestHybridOf, hsub, hchk])
        (by simp [honestProj, honestNetOf, hsub]))
    · obtain ⟨σT, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
      obtain ⟨-, hcb_eq, -, hmsg⟩ := sendDummy_facts hC hT s σT st.net fun j => (hch j).1
      dsimp only [fSim, VSSCtx.netIn, VSSNetState.onInput]
      exact { inv with
        notSent := nofun
        sentOk := fun _ => ⟨s, _, hsub, rfl, hcb_eq ▸ by
          simp [BroadcastState.onInput, hcb0, inv.commitHonest.outcome_eq_none hcb0],
          fun j => (hmsg j).trans (by by_cases hj : j ∈ ctx.T <;> simp [hj])⟩
        commitHonest := by
          simpa using inv.commitHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
        resolveHonest := by simpa using inv.resolveHonest
        notResolved := fun hn => by simpa using inv.notResolved hn
        resolveSubmitted := fun rm hr => by simp [hres0] at hr
        complainHonest := fun j hj => by simpa using inv.complainHonest j hj }

private def IsBcastSubIn {d : ℕ} : VSSSubIn n F G d → Prop
  | .sendShare .. | .flushShare .. | .recvShare => False
  | _ => True

private theorem overrideSharesNet_nonShare (r : Shamir.Randomness ctx.params) (s : F)
    (i : Fin n) (x : VSSSubIn n F G ctx.params.threshold) (hx : IsBcastSubIn x) (net : ctx.NState) :
    (ctx.netIn i x (overrideSharesNet ctx r s net)).1 = (ctx.netIn i x net).1 ∧
    (ctx.netIn i x (overrideSharesNet ctx r s net)).2 =
      overrideSharesNet ctx r s (ctx.netIn i x net).2 := by
  cases x <;> simp_all [IsBcastSubIn, VSSCtx.netIn, VSSNetState.onInput, overrideSharesNet]

private theorem overrideSharesNet_recvShare (r : Shamir.Randomness ctx.params) (s : F)
    {σ : Fin n → F} {i : Fin n} (hi : i ∉ ctx.C) (net : ctx.NState)
    (hmsg : (net.shareChan i).msg = some (ctx.codec.enc (σ i))) :
    (ctx.netIn i .recvShare (overrideSharesNet ctx r s net)).2 =
      overrideSharesNet ctx r s (ctx.netIn i .recvShare net).2 ∧
    (ctx.netIn i .recvShare (overrideSharesNet ctx r s net)).1 =
      (if (net.shareChan i).delivered then
        some (.shareOut (ctx.codec.enc (Shamir.share ctx.params r s i))) else none) ∧
    (ctx.netIn i .recvShare net).1 =
      (if (net.shareChan i).delivered then some (.shareOut (ctx.codec.enc (σ i))) else none) := by
  simp only [VSSCtx.netIn, VSSNetState.onInput, overrideSharesNet, hi, ↓reduceIte]
  refine ⟨congrArg (fun ch => { net with shareChan := ch }) ?_, ?_, ?_⟩
  · funext j
    by_cases hji : j = i <;> simp [hi, hji, SmtState.input]
  · by_cases hdel : (net.shareChan i).delivered <;> simp [SmtState.input, hdel]
  · by_cases hdel : (net.shareChan i).delivered <;> simp [SmtState.input, hmsg, hdel]

private theorem invHonest_recvShare {hT : ctx.T.card = ctx.params.threshold} (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    InvHonest ctx hT { st with net := (ctx.netIn i .recvShare st.net).2 } stF := by
  refine inv.of_shareChan rfl rfl rfl (fun j => ?_) (fun hn j => ?_)
  · rcases eq_or_ne j i with rfl | hji
    · by_cases hdel : (st.net.shareChan j).delivered <;>
        simp [VSSCtx.netIn, VSSNetState.onInput, SmtState.input, hdel]
    · simp [VSSCtx.netIn, VSSNetState.onInput, hji]
  · obtain ⟨_, _, _, _, _, _, _, h7⟩ := inv.notSent hn
    rcases eq_or_ne j i with rfl | hji <;>
      simp [VSSCtx.netIn, VSSNetState.onInput, SmtState.input, (h7 j).2.1, (h7 j).2.2, ‹_›]

private theorem invHonest_step_partyCheck_complain (hd : ctx.dealer ∉ ctx.C)
    {hT : ctx.T.card = ctx.params.threshold} (i : Fin n) (hi : i ∉ ctx.C)
    {st : ctx.SState} {stF : VSSState n F} (hchk : st.hybrid.checked i = false)
    (inv : InvHonest ctx hT st stF) (hds : st.hybrid.dealerSent = true)
    {C_vec : Fin (ctx.params.threshold + 1) → G}
    (hCvec : (ctx.netIn i .pollCommit st.net).1 = some (.commitOut (.delivered (some C_vec))))
    (hdel : (st.net.shareChan i).delivered = true) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  obtain ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
  obtain ⟨hpc1, -⟩ := inv.commitHonest.commit_poll_cases (ctx := ctx) (i := i)
  let r := rSimOf ctx hT s σT
  have hcb' := hpc1 hCvec
  have hCeq : C_vec = Shamir.Feldman.commit ctx.params ctx.g r s := by grind
  let r2 := (ctx.netIn i .recvShare st.net).2
  let r3 := (ctx.netIn i (.sendComplain false) r2).2
  have hp1 := overrideSharesNet_nonShare r s i .pollCommit trivial st.net
  have hp2 := overrideSharesNet_recvShare r s
    (σ := fun j => if j ∈ ctx.T then σT j else 0) hi st.net (hmsg i)
  have hp3 := overrideSharesNet_nonShare r s i (.sendComplain false) trivial r2
  have hInv2 := invHonest_recvShare i inv
  have hco : ∀ k, (r3.complainBcast k).outcome = (r2.complainBcast k).outcome := fun k => by
    rcases eq_or_ne k i with rfl | hki
    · simpa [r3, VSSCtx.netIn, VSSNetState.onInput] using
        BroadcastState.onInput_outcome_eq k k (.broadcast false) (r2.complainBcast k)
    · simp [r3, VSSCtx.netIn, VSSNetState.onInput, hki]
  let st' : ctx.SState :=
    ⟨{ st.hybrid with checked := Function.update st.hybrid.checked i true }, r3, st.simTShares⟩
  refine step_check (honestProj ctx hT) i (st' := st') ?_
    (by simp [simStepPartyCheck, hi, hchk, hd, hCvec, hp2.2.2, hdel, r2, r3, st', VSSCtx.netIn])
    { hInv2 with
      notSent := fun hn => False.elim (hn hds)
      resolveSubmitted := fun rm hr =>
        let ⟨s', σ', hs', hsim', compl, hck, hhas, hrm⟩ := hInv2.resolveSubmitted rm hr
        ⟨s', σ', hs', hsim', compl, fun k => hco k ▸ hck k, hhas, hrm⟩
      complainHonest := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · have hsubf := (hInv2.complainHonest j hj).1.broadcast_false_submitted j
            (hInv2.complainHonest j hj).2.1
          exact ⟨by simpa [st', r3, r2, VSSCtx.netIn, VSSNetState.onInput] using
              (hInv2.complainHonest j hj).1.of_stepRel (broadcastStepRel_onInput _ _ _ _),
            .inr (by simpa [st', r3, r2, VSSCtx.netIn, VSSNetState.onInput] using hsubf),
            by simpa [st', r3, r2, VSSCtx.netIn, VSSNetState.onInput] using hsubf⟩
        · simpa [st', r3, r2, VSSCtx.netIn, VSSNetState.onInput, hji] using
            hInv2.complainHonest j hj
      dealChecked := fun j hj hdt =>
        (eq_or_ne j i).elim (fun h => by simp [st', h]) fun hji => by
          simpa [st', hji] using hInv2.dealChecked j hj hdt }
  have hps : Function.update (fun j => if st.hybrid.checked j = true then
        some (Shamir.share ctx.params r s j) else none) i (some (Shamir.share ctx.params r s i)) =
      fun j => if Function.update st.hybrid.checked i true j = true then
        some (Shamir.share ctx.params r s j) else none := funext fun j => by
    by_cases hji : j = i <;> simp [hji]
  simp only [honestProj, stepPartyCheckPure, honestHybridOf, honestNetOf, r, r2, r3, hi, hds, hchk,
    Bool.false_eq_true, ↓reduceIte, hsub, hsim, VSSCtx.netIn, hp1.1,
    VSSNetState.onInput_pollCommit_snd, hCvec, hp2.1, hp2.2.1, hdel, ShareCodec.dec_enc, hCeq,
    Shamir.Feldman.verifyShare_commit, hp3.2, st', hps]

private theorem invHonest_step_partyCheck (hd : ctx.dealer ∉ ctx.C)
    {hT : ctx.T.card = ctx.params.threshold} (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepPartyCheck i)))) := by
  by_cases hact : i ∈ ctx.C ∨ st.hybrid.checked i = true
  · exact step_check (honestProj ctx hT) i
      (by rcases hact with hi | hchk
          · simp [honestProj, hi]
          · by_cases hi : i ∈ ctx.C <;>
              simp [honestProj, hi, stepPartyCheckPure, honestHybridOf, hchk])
      (by rcases hact with h | h <;> simp [simStepPartyCheck, h]) inv
  obtain ⟨hi, hchk⟩ := not_or.mp hact
  have hchkF : st.hybrid.checked i = false := Bool.eq_false_iff.mpr hchk
  obtain ⟨hpc1, hpc_cases⟩ := inv.commitHonest.commit_poll_cases (ctx := ctx) (i := i)
  rcases hpc_cases with hp | ⟨C_vec, hp⟩
  · have hp' : ((honestNetOf ctx hT st stF).onInput ctx.dealer ctx.codec i .pollCommit).1 = none :=
      by simpa [VSSCtx.netIn, VSSNetState.onInput] using hp
    exact step_check (honestProj ctx hT) i
      (by simp [honestProj, stepPartyCheckPure, honestHybridOf, hi, hchkF, hp',
        honestNetOf_recvShare hi, VSSCtx.netIn])
      (by simp [simStepPartyCheck, hi, hchkF, hd, hp, VSSCtx.netIn]) (invHonest_recvShare i inv)
  have hds := inv.sent_of_commit (hpc1 hp)
  by_cases hdel : (st.net.shareChan i).delivered = true
  · exact invHonest_step_partyCheck_complain hd i hi hchkF inv hds hp hdel
  have hdelF : (st.net.shareChan i).delivered = false := Bool.eq_false_iff.mpr hdel
  obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
  have hp2 := overrideSharesNet_recvShare (rSimOf ctx hT s σT) s
    (σ := fun j => if j ∈ ctx.T then σT j else 0) hi st.net (hmsg i)
  dsimp only [VSSCtx.netIn] at hp2
  exact step_check (honestProj ctx hT) i
    (by simp [honestProj, stepPartyCheckPure, honestHybridOf, hi, hchkF,
      honestNetOf, hds, hsub, hsim, hp2.1, hp2.2.1, hdelF, VSSCtx.netIn])
    (by simp [simStepPartyCheck, hi, hchkF, hd, hp, hp2.2.2, hdelF, VSSCtx.netIn])
    (invHonest_recvShare i inv)

private theorem pollComplainMap_true_mem_corrupt {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    {i j : Fin n} {compl : Fin n → Option Bool}
    (hpc : pollComplainMap i st.net = some compl) (hj : compl j = some true) : j ∈ ctx.C := by
  obtain ⟨hk, hkeq⟩ := pollComplainMap_props i hpc
  have hjk := congrFun hkeq j
  by_contra hjC
  cases ho' : (st.net.complainBcast j).outcome with
  | none => simpa [ho'] using hk j
  | some v =>
    obtain ⟨m, hm, rfl⟩ := (inv.complainHonest j hjC).1.2 v ho'
    rw [hj, ho', Option.getD_some] at hjk
    obtain rfl : m = true := Option.some.inj hjk.symm
    rcases (inv.complainHonest j hjC).2.1 with hs | hs <;> simp [hs] at hm

private theorem invHonest_step_dealerResolve (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {hT : ctx.T.card = ctx.params.threshold}
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl .stepDealerResolve))) := by
  by_cases hnoop : st.hybrid.dealerResolved = true ∨ ¬st.hybrid.dealerSent
  · have hnoop' := hnoop.imp id Bool.eq_false_iff.mpr
    exact step_resolve (honestProj ctx hT)
      (by rcases hnoop' with h | h <;>
        simp [honestProj, hd, stepDealerResolvePure, honestHybridOf, h])
      (by rcases hnoop' with h | h <;> simp [simStepDealerResolve, hd, h]) inv
  obtain ⟨hdrF, hds⟩ := not_or.mp hnoop
  replace hds : st.hybrid.dealerSent = true := not_not.mp hds
  have hdr0 : st.hybrid.dealerResolved = false := Bool.eq_false_iff.mpr hdrF
  obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
  cases hpc : pollComplainMap ctx.dealer st.net with
  | none =>
    exact step_resolve (honestProj ctx hT)
      (by simp [honestProj, hd, stepDealerResolvePure, honestHybridOf, honestNetOf, hds, hdr0,
        hsub, hsim, hpc])
      (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc]) inv
  | some compl =>
    by_cases hc : hasComplaint compl = true
    · let resMap : Fin n → Option F := fun j => if compl j == some true then some (σT j) else none
      let r' := (ctx.netIn ctx.dealer (.sendResolve resMap) st.net).2
      have hp := overrideSharesNet_nonShare (rSimOf ctx hT s σT) s ctx.dealer
        (.sendResolve resMap) trivial st.net
      have hres_eq : (fun j => if compl j == some true then
          some (Shamir.share ctx.params (rSimOf ctx hT s σT) s j) else none) = resMap :=
        funext fun j => by
          by_cases hj : compl j = some true
          · have hsh := share_rSimOf hT s σT
              ((vssSimT_spec hC).1 (pollComplainMap_true_mem_corrupt inv hpc hj))
            simp [resMap, hj, hsh]
          · simp [resMap, hj]
      have hsub0 := inv.notResolved hdrF
      exact step_resolve (honestProj ctx hT)
        (st' := { st with hybrid := { st.hybrid with dealerResolved := true }, net := r' })
        (by simp only [honestProj, stepDealerResolvePure, honestHybridOf, honestNetOf, hd, hds,
          hdr0, hsub, hsim, hpc, hc, hres_eq, hp.2, r', ↓reduceIte, Bool.false_eq_true,
          pollComplainMap_overrideSharesNet, VSSCtx.netIn])
        (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hc, resMap, r', VSSCtx.netIn])
        { inv with
          notSent := fun hn => False.elim (hn hds)
          notResolved := fun hn => False.elim (hn rfl)
          resolveHonest := by
            simpa [r', VSSCtx.netIn, VSSNetState.onInput] using
              inv.resolveHonest.of_stepRel (broadcastStepRel_onInput _ _ _ _)
          resolveSubmitted := fun rm hrm => ⟨s, σT, hsub, hsim, compl, fun k =>
            ⟨congrFun (pollComplainMap_props ctx.dealer hpc).2 k,
              (pollComplainMap_props ctx.dealer hpc).1 k⟩,
            hc, Option.some.inj (hrm.symm.trans (by
              simp [r', VSSCtx.netIn, VSSNetState.onInput, BroadcastState.onInput, hsub0,
                inv.resolveHonest.outcome_eq_none hsub0, resMap, beq_iff_eq]))⟩ }
    · have hcF : hasComplaint compl = false := Bool.eq_false_iff.mpr hc
      exact step_resolve (honestProj ctx hT)
        (by simp [honestProj, hd, stepDealerResolvePure, honestHybridOf, honestNetOf, hds, hdr0,
          hsub, hsim, hpc, hcF])
        (by simp [simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hcF]) inv

private theorem stepFinishDealPure_honest_eq {hT : ctx.T.card = ctx.params.threshold}
    (i : Fin n) (hi : i ∉ ctx.C) {st : ctx.SState} {stF : VSSState n F}
    (inv : InvHonest ctx hT st stF) :
    ctx.stepFin i (honestHybridOf ctx hT st stF) (honestNetOf ctx hT st stF) =
      honestProj ctx hT ({ st with hybrid := (ctx.stepFin i st.hybrid st.net).1 }, stF) := by
  have hpc_eq : pollComplainMap i (honestNetOf ctx hT st stF) = pollComplainMap i st.net := by
    simp [pollComplainMap]
  have hrc_eq : (ctx.netIn i .pollCommit (honestNetOf ctx hT st stF)).1 =
      (ctx.netIn i .pollCommit st.net).1 := by simp [VSSCtx.netIn, VSSNetState.onInput]
  have hrr_eq : (ctx.netIn i .pollResolve (honestNetOf ctx hT st stF)).1 =
      (ctx.netIn i .pollResolve st.net).1 := by simp [VSSCtx.netIn, VSSNetState.onInput]
  have hf := stepFinishDealPure_fields ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
  refine Prod.ext ?_ (by simp [honestProj, honestNetOf, VSSCtx.stepFin, hf.1])
  dsimp only [VSSCtx.stepFin, stepFinishDealPure, honestProj]
  simp only [VSSNetState.onInput_pollCommit_snd, VSSCtx.netIn] at hrc_eq hrr_eq ⊢
  simp only [hrc_eq, hpc_eq]
  by_cases hdo : (st.hybrid.dealOut i).isSome
  · simp [honestHybridOf, hdo]
  have hdo' : ((honestHybridOf ctx hT st stF).dealOut i).isSome = false := by
    simpa [honestHybridOf] using hdo
  simp only [hdo, hdo', Bool.false_eq_true, ↓reduceIte]
  rcases (ctx.netIn i .pollCommit st.net).1 with _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try rfl
  cases hpc : pollComplainMap i st.net with
  | none => rfl
  | some compl =>
    have hci : (compl i == some true) = false := Bool.eq_false_iff.mpr fun h =>
      hi (pollComplainMap_true_mem_corrupt inv hpc (beq_iff_eq.mp h))
    dsimp only
    split_ifs
    · rfl
    · simp only [finishDealOfReplies, hrr_eq]
      rcases (ctx.netIn i .pollResolve st.net).1 with _ | ⟨_ | _ | _ | ⟨⟨_ | rm⟩⟩ | _⟩ <;> try rfl
      by_cases hval : validResMap ctx.params ctx.g Cv compl rm = true <;>
        simp [hval, hci, honestHybridOf]

private theorem finishDeal_honest_cases {hT : ctx.T.card = ctx.params.threshold}
    {i : Fin n} (hi : i ∉ ctx.C) (hC : ctx.C.card ≤ ctx.params.threshold)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    (hdoN : st.hybrid.dealOut i = none) :
    ctx.stepFin i st.hybrid st.net = (st.hybrid, st.net) ∨
      ∃ s σT, st.hybrid.dealerSent = true ∧ stF.submitted = some s ∧ st.simTShares = some σT ∧
        st.hybrid.checked i = true ∧ (ctx.stepFin i st.hybrid st.net).1.dealOut i = some true ∧
        (ctx.stepFin i st.hybrid st.net).1.dealCommit i =
          some (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s) := by
  obtain ⟨hcp1, hrc_cases⟩ := inv.commitHonest.commit_poll_cases (ctx := ctx) (i := i)
  obtain ⟨hpr1, hrr_cases⟩ := inv.resolveHonest.resolve_poll_cases (ctx := ctx) (i := i)
  simp only [VSSCtx.stepFin, stepFinishDealPure, hdoN, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, VSSNetState.onInput_pollCommit_snd]
  rcases hrc_cases with hrc | ⟨Cv, hrc⟩
  · simp [hrc]
  have hds := inv.sent_of_commit (hcp1 hrc)
  obtain ⟨s, σT, hsub, hsim, hcb, _⟩ := inv.sentOk hds
  have hcb' := hcp1 hrc
  obtain rfl : Cv = Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s := by grind
  simp only [VSSCtx.netIn] at hrc hrr_cases ⊢
  simp only [hrc]
  cases hpc : pollComplainMap i st.net with
  | none => simp
  | some compl =>
    obtain ⟨⟨-, hout⟩, hsub', hchk⟩ := inv.complainHonest i hi
    replace hchk := hchk.mpr <| hsub'.resolve_left fun hn => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((pollComplainMap_props i hpc).1 i)
      obtain ⟨_, hm, _⟩ := hout v hv
      simp [hn] at hm
    cases hhc : hasComplaint compl with
    | false => refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, ?_⟩ <;> simp [hhc]
    | true =>
      simp only [hhc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        VSSNetState.onInput_pollResolve_snd]
      rcases hrr_cases with hrr | ⟨rm, hrr⟩
      · simp [hrr, finishDealOfReplies]
      · obtain ⟨_, _, _, hsim', _, hck₀, _, hrm⟩ := inv.resolveSubmitted rm (hpr1 hrr)
        have hvr : validResMap ctx.params ctx.g
            (Shamir.Feldman.commit ctx.params ctx.g (rSimOf ctx hT s σT) s) compl rm = true := by
          rw [validResMap, List.all_eq_true]
          intro j _
          by_cases hc : compl j = some true
          · have hrmj : rm j = some (σT j) := by
              rw [hrm, Option.some.inj (hsim.symm.trans hsim')]
              simp [(hck₀ j).1, ← congrFun (pollComplainMap_props i hpc).2 j, hc]
            simp [hc, hrmj, ← share_rSimOf hT s σT
              ((vssSimT_spec hC).1 (pollComplainMap_true_mem_corrupt inv hpc hc)),
              Shamir.Feldman.verifyShare_commit]
          · simp [hc]
        refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, ?_⟩ <;>
          simp [hrr, hvr, finishDealOfReplies]

private theorem invHonest_step_finishDeal (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {hT : ctx.T.card = ctx.params.threshold} (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepFinishDeal i)))) := by
  by_cases hact : i ∈ ctx.C ∨ (st.hybrid.dealOut i).isSome
  · exact step_fin_pure (honestProj ctx hT) i
      (by by_cases hi : i ∈ ctx.C
          · simp [honestProj, hi]
          · simp [honestProj, hi, VSSCtx.stepFin, stepFinishDealPure, honestHybridOf,
              hact.resolve_left hi])
      (by simp [simStepFinishDeal, hact]) inv
  obtain ⟨hi, hdo⟩ := not_or.mp hact
  have hdoN : st.hybrid.dealOut i = none := Option.not_isSome_iff_eq_none.mp hdo
  have heq := stepFinishDealPure_honest_eq i hi inv
  rcases finishDeal_honest_cases hi hC inv hdoN with hp_eq | ⟨s, σT, hds, hsub, _, hchk, hp, hcom⟩
  · rw [hp_eq] at heq
    exact step_fin_pure (honestProj ctx hT) i (by simp [honestProj, hi, heq])
      (by simp [simStepFinishDeal, hi, hdoN, hp_eq]) inv
  let p := ctx.stepFin i st.hybrid st.net
  obtain ⟨hfs, hfr, -, -, hfc, -, -, hoo, hfo, -⟩ :=
    stepFinishDealPure_fields ctx.dealer ctx.params ctx.g ctx.codec i st.hybrid st.net
  have hold : ∀ x, stF.dealOutcome = some x → x = some s := fun x hx => by
    rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hds'⟩
    · simp [h0] at hx
    · grind
  exact step_fin_backdoor (honestProj ctx hT) i (st' := { st with hybrid := p.1 })
    (stF' := { stF with
      dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered })
    .finalizeDeal (.deliverDeal i)
    (by
      simp only [hi, ↓reduceIte]
      exact heq)
    (by
      simp only [simH_stepFinishDeal, simStepFinishDeal, hi, hdoN, Option.isSome_none,
        decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, p, VSSCtx.stepFin, hp, hd,
        stepFinishDealPure_snd]
      rfl)
    (by
      rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hdoF⟩
      · simp [VSSState.onBackdoor, hsub, hd, inv.corruptEq, h0]
      · simp [VSSState.onBackdoor, hsub, hdoF, Option.some.inj (hs'.symm.trans hsub)])
    { inv with
      toSharedOpenInv := inv.toSharedOpenInv.deliverDeal hoo
        (fun j hji => ⟨(hfo j hji).1, (hfo j hji).2.1⟩) hp hold nofun
        fun _ => ⟨_, s, hcom, rfl, Shamir.Feldman.commit_zero ctx.params ctx.g
          (rSimOf ctx hT s σT) s⟩
      notSent := fun hn => False.elim (hn (hfs.trans hds))
      sentOk := fun _ => inv.sentOk hds
      notResolved := fun hn => inv.notResolved (hfr ▸ hn)
      complainHonest := fun j hj => by simpa [p, VSSCtx.stepFin, hfc] using inv.complainHonest j hj
      dealOutcomeSync := Or.inr ⟨s, hsub, rfl⟩
      dealChecked := fun j hj hdt => (eq_or_ne j i).elim (fun h => h ▸ hfc.symm ▸ hchk)
        fun hji => hfc.symm ▸ inv.dealChecked j hj ((hfo j hji).1 ▸ hdt)
      dealNeFalse := fun j hj => (eq_or_ne j i).elim (fun h => by simp [h, p, VSSCtx.stepFin, hp])
        fun hji => (hfo j hji).1 ▸ inv.dealNeFalse j hj }

private theorem invHonest_step_open_active (hd : ctx.dealer ∉ ctx.C)
    {hT : ctx.T.card = ctx.params.threshold} (i : Fin n)
    {st : ctx.SState} {stF : VSSState n F} (inv : InvHonest ctx hT st stF)
    (hi : i ∉ ctx.C) (hos : st.hybrid.openSent i = false) (hdo : st.hybrid.dealOut i = some true)
    (hmem : i ∈ stF.openReqs) :
    ctx.StepRel (InvHonest ctx hT) (honestProj ctx hT) st stF
      (.inr (.inr (.inl (.stepOpen i)))) := by
  have hchk := inv.dealChecked i hi hdo
  have hds := inv.sent_of_dealOut hi hdo
  obtain ⟨s, σT, hsub, hsim, -, -⟩ := inv.sentOk hds
  obtain ⟨_, v, -, hv, -⟩ := inv.dealTrueOk i hi hdo
  have hdoF : stF.dealOutcome = some (some s) := by
    rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hds'⟩
    · simp [h0] at hv
    · grind
  let r := rSimOf ctx hT s σT
  have hp := overrideSharesNet_nonShare r s i (.sendOpen (Shamir.share ctx.params r s i))
    trivial st.net
  exact step_open_poll (honestProj ctx hT) i
    (st' := { st with
      hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
      net := (ctx.netIn i (.sendOpen (Shamir.share ctx.params r s i)) st.net).2 })
    (by simp [honestProj, stepOpenPure, honestHybridOf, honestNetOf, hi, hmem, hos, hdo, hds, hsub,
      hsim, hchk, hp.2, r, VSSCtx.netIn])
    (by simp [simStepOpen, hi, hos, hdo])
    (by simp [simOpenCont, VSSState.status, inv.openReqHonest ⟨i, hi, hmem⟩, hdoF, hmem, hd, hsim,
      hT, r, rSimOf])
    { inv with notSent := fun hn => False.elim (hn hds) }

private theorem eval_exec_vssProtocol_eq_ideal_honest (hg : ctx.g ≠ 0) (hd : ctx.dealer ∉ ctx.C)
    (hC : ctx.C.card ≤ ctx.params.threshold) {α : Type}
    (program : ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F) ctx.FullQ ctx.FullR) α) :
    (ctx.realM.run program).eval = (ctx.idealM.run program).eval := by
  have hT := (vssSimT_spec hC).2
  exact eval_exec_vssProtocol_eq_of_ops hg (invHonest_openOps hT)
    (by
      simp only [honestProj, honestHybridOf, honestNetOf, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq, and_true]
      congr 1
      funext j
      simp)
    (invHonest_init hd hT)
    (fun i m _ _ inv hi => invHonest_step_party_deal i hi m inv)
    (fun _ _ inv => invHonest_step_dealer hd hC inv)
    (fun i _ _ inv => invHonest_step_partyCheck hd i inv)
    (fun _ _ inv => invHonest_step_dealerResolve hd hC inv)
    (fun i _ _ inv => invHonest_step_finishDeal hd hC i inv)
    (fun i _ _ inv hi hos hdo hmem => invHonest_step_open_active hd i inv hi hos hdo hmem)
    (fun subQ _ _ inv => invHonest_step_subNet hd subQ inv) program

end HonestKernel

public section

/-- **Exact `0`-error execution simulation of `vssProtocol` against `fvssCommitted`:** for every
static corruption set `C` satisfying `dealer ∉ C → C.card ≤ params.threshold` and
`dealer ∈ C → params.threshold + C.card < n`, every `g ≠ 0`, and every environment program,
running `vssProtocol` with `dummyAdversary` matches running `fvssCommitted` with `vssSim`. -/
theorem eval_exec_vssProtocol_eq_ideal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hC : dealer ∉ C → C.card ≤ params.threshold)
    (hSum : dealer ∈ C → params.threshold + C.card < n) {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  let ctx : VSSCtx n F G := ⟨dealer, params, g, codec, κ, C⟩
  by_cases hd : dealer ∈ C
  · exact eval_exec_vssProtocol_eq_ideal_corrupt (ctx := ctx) hg hd (hSum hd) program
  · exact eval_exec_vssProtocol_eq_ideal_honest (ctx := ctx) hg hd (hC hd) program

end -- public section

end Cslib.Crypto.Protocols.UC.UCVSS
