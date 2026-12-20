/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.UniformRelabel

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: adaptive simulator and ghost-free mid hybrid

Companion module to `UCAdaptiveOTPChannel.ErasingPre`, `UCAdaptiveOTPChannel.ErasingMid`, and
`UCAdaptiveOTPChannel.ErasingDDH`. Defines the constant-budget (`Polynomial.C 9`) adaptive
simulator `bhOTPSim` against `fsmtGroupAdaptive`, proves its per-activation query bound
(`bhOTPSim_polyBounded`) and honest-run completeness against `fsmtGroupAdaptive`
(`eval_adaptiveExec_fsmt_bhOTPSim_honest_complete`), and defines the ghost-free mid hybrid machine
`bhMidPlainMachine` along with distributional equivalence to `bhMidMachine true`
(`eval_bhMid_true_eq_plain`).

This module provides the simulator construction, constant call-budget certificate, honest-run
ideal-world completeness, and erasure-channel machine-equivalence step only; synchronization
invariants and full `AdaptiveEmulatesWithin` realization against `fsmtGroupAdaptive` are left to
follow-up work under #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.FsmtNetSpec`, `Cslib.Crypto.Protocols.UC.BHSimState`: simulator
  network signature and internal simulator state.
* `Cslib.Crypto.Protocols.UC.fsmtPartyOutOf`, `Cslib.Crypto.Protocols.UC.fsmtCorruptMsgOf`,
  `Cslib.Crypto.Protocols.UC.bhSimRecvDerive`, `Cslib.Crypto.Protocols.UC.bhSimSyncSender`,
  `Cslib.Crypto.Protocols.UC.bhSimSyncRecv`, `Cslib.Crypto.Protocols.UC.bhSimSyncDeliver`,
  `Cslib.Crypto.Protocols.UC.bhSimSync`, `Cslib.Crypto.Protocols.UC.bhSimDeliverC`,
  `Cslib.Crypto.Protocols.UC.bhSimBody`, `Cslib.Crypto.Protocols.UC.bhOTPSim`: adaptive simulator
  and its query/sync/delivery subroutines.
* `Cslib.Crypto.Protocols.UC.bhPlainFinish`, `Cslib.Crypto.Protocols.UC.bhPlainHandle`,
  `Cslib.Crypto.Protocols.UC.bhMidPlainMachine`: ghost-free mid hybrid machine.

## Main results

* `Cslib.Crypto.Protocols.UC.bhOTPSim_polyBounded`: `bhOTPSim` makes at most `9` calls per
  activation (`Polynomial.C 9`).
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_fsmt_bhOTPSim_honest_complete`: honest-run
  completeness of `bhOTPSim` against `fsmtGroupAdaptive` on `bhHonestEnv` with probability `1`.
* `Cslib.Crypto.Protocols.UC.eval_bhMid_true_eq_plain`: stripping ghost flags leaves
  `bhMidMachine true` distributionally unchanged.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto

/-- Backdoor/network query signature seen by `bhOTPSim` when talking to `fsmtGroupAdaptive`. -/
abbrev FsmtNetSpec :=
  netSpec (AdaptiveNetQ 2 SmtInput SmtBackdoor)
    (AdaptiveNetR (List Bool) SmtStatus (Option (List Bool)))

/-- Internal state of `bhOTPSim`. -/
structure BHSimState : Type where
  /-- Simulated protocol state (`pendingMsg = none` while `0` is honest; `recvKey = none` while
  `lazyRecvKey = true`; `delivered = none` while `simDelivered = true`). -/
  bh : BHState := {}
  /-- Both parties were honest when `pubC` was simulated as uniform `z' • g`, receiver `1` has
  not yet been corrupted, and `deliverC` has not yet released the ciphertext. -/
  lazyRecvKey : Bool := false
  /-- `deliverC` released a lazily simulated ciphertext while receiver `1` remained honest; `1`'s
  delivered word lives on `fsmt` until `1` is corrupted. -/
  simDelivered : Bool := false
  deriving DecidableEq

/-- Extract optional output word from an `fsmtGroupAdaptive` party reply. -/
@[expose] def fsmtPartyOutOf :
    AdaptiveNetR (List Bool) SmtStatus (Option (List Bool)) → Option (List Bool)
  | .party o => o
  | _ => none

/-- Extract optional revealed message word from an `fsmtGroupAdaptive` corruption reply. -/
@[expose] def fsmtCorruptMsgOf :
    AdaptiveNetR (List Bool) SmtStatus (Option (List Bool)) → Option (List Bool)
  | .corrupt (some rep) => rep.current
  | _ => none

/-- Sample receiver `1`'s ephemeral exponent `b` inside `bhOTPSim` and set `pubB`, `recvKey`. -/
@[expose] def bhSimRecvDerive (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem : F.Carrier desc) (s : BHState) : ProbOracleComp FsmtNetSpec BHState := do
  let b ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
  let q := F.order desc
  let wB := F.encode desc ((b : ZMod q) • F.generator desc)
  let wK := F.encode desc ((b : ZMod q) • aElem)
  pure { s with pubB := some wB, recvKey := some wK }

/-- Synchronize sender submission status in `BHState` (`≤ 1` coin call). -/
@[expose] def bhSimSyncSender (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (sm : SmtStatus) (bh : BHState) : ProbOracleComp FsmtNetSpec BHState :=
  if (0 : Fin 2) ∉ bh.corrupted && sm.submitted && bh.pubA.isNone then do
    let a ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
    let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
    pure { bh with pubA := some wA, senderExp := some a, honestSubmitted := true }
  else pure bh

/-- Synchronize receiver activation and key derivation in `BHState` (`≤ 1` coin call). -/
@[expose] def bhSimSyncRecv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (sm : SmtStatus) (bh : BHState) : ProbOracleComp FsmtNetSpec BHState :=
  if (1 : Fin 2) ∉ bh.corrupted && sm.receiverActive then
    let s₁ := { bh with recvActive := true }
    if s₁.pubB.isNone then
      match s₁.deliveredA.bind (F.decode desc) with
      | some aElem => bhSimRecvDerive F desc aElem s₁
      | none => pure s₁
    else pure s₁
  else pure bh

/-- Synchronize honest-sender ciphertext simulation or corrupt-receiver completion (`≤ 2` calls). -/
@[expose] def bhSimSyncDeliver (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (sm : SmtStatus) (st : BHSimState) (bh : BHState) : ProbOracleComp FsmtNetSpec BHSimState :=
  if (0 : Fin 2) ∉ bh.corrupted && sm.live && !bh.senderSent then
    if (1 : Fin 2) ∉ bh.corrupted then do
      let z ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
      let wC := F.encode desc ((z : ZMod (F.order desc)) • F.generator desc)
      pure { st with
        bh := { bh with senderExp := none, pendingMsg := none,
                        senderSent := true, pubC := some wC, recvKey := none }
        lazyRecvKey := true }
    else do
      let _ ← queryNet (.net .deliver)
      let rM ← queryNet (.party 1 .recv)
      pure { st with bh := bhFinishSender F desc { bh with pendingMsg := fsmtPartyOutOf rM } }
  else pure { st with bh := bh }

/-- Synchronize `BHSimState` with `fsmt`'s observable `SmtStatus` flags (`≤ 5` calls). -/
@[expose] def bhSimSync (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHSimState) : ProbOracleComp FsmtNetSpec BHSimState := do
  let rSt ← queryNet (.net .status)
  let sm : SmtStatus := match rSt with
    | .net sm => sm
    | _ => { submitted := false, live := false, receiverActive := false }
  let bh₁ ← bhSimSyncSender F desc sm st.bh
  let bh₂ ← bhSimSyncRecv F desc sm bh₁
  bhSimSyncDeliver F desc sm st bh₂

/-- Simulator handler for `.net (.deliverC w)`. -/
@[expose] def bhSimDeliverC (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (st : BHSimState) :
    ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) :=
  if st.simDelivered then pure (.net .ack, st)
  else if st.lazyRecvKey then
    if st.bh.delivered.isNone && decide (st.bh.pubC = some w) then do
      let _ ← queryNet (.net .deliver)
      pure (.net .ack, { st with lazyRecvKey := false, simDelivered := true })
    else pure (.net .ack, st)
  else
    let bh' := bhDeliverC F desc w st.bh
    if st.bh.delivered.isNone && decide ((1 : Fin 2) ∉ st.bh.corrupted) then
      match bh'.delivered with
      | some wM' =>
        if !st.bh.honestSubmitted then do
          let _ ← queryNet (.party 0 (.send wM'))
          let _ ← queryNet (.net .arm)
          let _ ← queryNet (.party 0 .recv)
          let _ ← queryNet (.net .deliver)
          pure (.net .ack, { st with bh := bh' })
        else if (0 : Fin 2) ∈ st.bh.corrupted then do
          let _ ← queryNet (.net .arm)
          let _ ← queryNet (.party 0 .recv)
          let _ ← queryNet (.net .deliver)
          pure (.net .ack, { st with bh := bh' })
        else do
          let _ ← queryNet (.net .deliver)
          pure (.net .ack, { st with bh := bh' })
      | none => pure (.net .ack, { st with bh := bh' })
    else pure (.net .ack, { st with bh := bh' })

/-- Post-sync body of `bhOTPSim` (`≤ 4` calls). -/
@[expose] def bhSimBody (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × BHSimState) :=
  match q with
  | .party i x =>
    if i ∈ st.bh.corrupted then
      if i = 0 then
        match x with
        | .send w =>
          if st.bh.pendingMsg.isNone && !st.bh.senderSent && F.isElem (desc, w) then do
            let a ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
            let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
            let s₁ := { st.bh with pubA := some wA, senderExp := some a, pendingMsg := some w }
            pure (.party none, { st with bh := bhFinishSender F desc s₁ })
          else pure (.party none, { st with bh := bhFinishSender F desc st.bh })
        | .recv => pure (.party none, { st with bh := bhFinishSender F desc st.bh })
      else
        let s₁ := { st.bh with recvActive := true }
        if s₁.pubB.isNone then
          match s₁.deliveredA.bind (F.decode desc) with
          | some aElem => do
            let s₂ ← bhSimRecvDerive F desc aElem s₁
            pure (.party s₁.delivered, { st with bh := s₂ })
          | none => pure (.party s₁.delivered, { st with bh := s₁ })
        else pure (.party s₁.delivered, { st with bh := s₁ })
    else pure (.party none, st)
  | .corrupt i =>
    if i ∈ st.bh.corrupted then
      pure (.corrupt (some { current := bhViewOf i st.bh, history := none }), st)
    else do
      let rC ← queryNet (.corrupt i)
      let rev := fsmtCorruptMsgOf rC
      let bh₁ := { st.bh with corrupted := insert i st.bh.corrupted }
      if i = 0 then
        let bh₂ := if !bh₁.senderSent then { bh₁ with pendingMsg := rev } else bh₁
        pure (.corrupt (some { current := bhViewOf 0 bh₂, history := none }), { st with bh := bh₂ })
      else if st.lazyRecvKey then do
        let _ ← queryNet (.net .deliver)
        let rM ← queryNet (.party 1 .recv)
        let rk :=
          match bh₁.pubC.bind (F.decode desc), (fsmtPartyOutOf rM).bind (F.decode desc) with
          | some cElem, some mElem => some (F.encode desc (cElem - mElem))
          | _, _ => none
        let bh₂ := { bh₁ with recvKey := rk }
        pure (.corrupt (some { current := bhViewOf 1 bh₂, history := none }),
          { st with bh := bh₂, lazyRecvKey := false })
      else if st.simDelivered then
        let bh₂ := { bh₁ with delivered := rev }
        pure (.corrupt (some { current := bhViewOf 1 bh₂, history := none }),
          { st with bh := bh₂, simDelivered := false })
      else
        pure (.corrupt (some { current := bhViewOf 1 bh₁, history := none }), { st with bh := bh₁ })
  | .net nq =>
    match nq with
    | .leakA => pure (.net (.leak st.bh.pubA), st)
    | .leakB => pure (.net (.leak st.bh.pubB), st)
    | .leakC => pure (.net (.leak st.bh.pubC), st)
    | .deliverA w =>
      if st.bh.deliveredA.isNone && (decide (st.bh.pubA = some w) ||
          (st.bh.pubA.isNone && decide ((0 : Fin 2) ∈ st.bh.corrupted))) then
        match F.decode desc w with
        | some aElem =>
          let s₁ := { st.bh with deliveredA := some w }
          if s₁.recvActive && decide ((1 : Fin 2) ∉ s₁.corrupted) && s₁.pubB.isNone then do
            let s₂ ← bhSimRecvDerive F desc aElem s₁
            pure (.net .ack, { st with bh := s₂ })
          else pure (.net .ack, { st with bh := s₁ })
        | none => pure (.net .ack, st)
      else pure (.net .ack, st)
    | .deliverB w =>
      let bh' := bhDeliverB F desc w st.bh
      if st.bh.deliveredB.isNone && bh'.deliveredB.isSome then do
        let _ ← queryNet (.net .arm)
        pure (.net .ack, { st with bh := bh' })
      else pure (.net .ack, { st with bh := bh' })
    | .deliverC w => bhSimDeliverC F desc w st

/-- Explicit constant-budget (`Polynomial.C 9`) adaptive simulator for the erasing Beaver–Haber
DH-OTP channel `bhOTPChannel F d` against `fsmtGroupAdaptive F d`, with lazy receiver-key
equivocation (`K := c - m`) on post-send adaptive corruption of party `1`. -/
@[expose] def bhOTPSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) :
    AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) where
  initial := C₀
  machine κ :=
    { State := BHSimState
      init := pure { bh := { corrupted := C₀ κ } }
      handle q := StateT.mk fun st => do
        let st₁ ← bhSimSync F (d κ) st
        bhSimBody F (d κ) q st₁ }

private theorem isQueryBounded_sample_unifFinVal {ι : Type} {spec : ι → Type} (q : ℕ) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := spec) (Fin.val <$> ProbComp.unifFin (q - 1))) 1 :=
  Machine.isQueryBounded_sample
    ((OracleComp.isCostBounded_map_iff Fin.val (ProbComp.unifFin (q - 1)) 1).mpr
      (ProbComp.isQueryBounded_unifFin (q - 1)))

private theorem qb_qbind_step {ι : Type} {spec : ι → Type} {α : Type} {n : ℕ}
    (q : ι) (k : spec q → ProbOracleComp spec α) (hn : 1 ≤ n)
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) (n - 1)) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) n :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind hk).mono (by omega)

local macro "qb_qchain" : tactic =>
  `(tactic| repeat' first
    | exact .pure _ _
    | refine qb_qbind_step _ _ (by decide) fun _ => ?_)

private theorem qb_bhSimRecvDerive (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem : F.Carrier desc) (s : BHState) :
    OracleComp.IsQueryBounded (bhSimRecvDerive F desc aElem s) 1 :=
  (isQueryBounded_sample_unifFinVal (F.order desc)).bind_pure

private theorem qb_bhSimSync (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHSimState) : OracleComp.IsQueryBounded (bhSimSync F desc st) 5 := by
  refine qb_qbind_step _ _ (by decide) fun rSt => ?_
  dsimp only
  have hS : ∀ sm bh, OracleComp.IsQueryBounded (bhSimSyncSender F desc sm bh) 1 := fun sm bh => by
    dsimp only [bhSimSyncSender]
    split_ifs <;> first | exact .pure _ 1 | exact (isQueryBounded_sample_unifFinVal _).bind_pure
  have hR : ∀ sm bh, OracleComp.IsQueryBounded (bhSimSyncRecv F desc sm bh) 1 := fun sm bh => by
    dsimp only [bhSimSyncRecv]
    split_ifs <;> try exact .pure _ 1
    cases bh.deliveredA.bind (F.decode desc) <;>
      first | exact .pure _ 1 | exact qb_bhSimRecvDerive F desc _ _
  have hD : ∀ sm bh, OracleComp.IsQueryBounded (bhSimSyncDeliver F desc sm st bh) 2 :=
      fun sm bh => by
    dsimp only [bhSimSyncDeliver, queryNet]
    split_ifs <;> first
      | exact ((isQueryBounded_sample_unifFinVal _).bind_pure).mono (m := 2) (by decide)
      | qb_qchain
  exact OracleComp.IsCostBounded.bind (hS _ st.bh) fun bh₁ =>
    OracleComp.IsCostBounded.bind (hR _ bh₁) (hD _)

private theorem qb_bhSimDeliverC (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (w : List Bool) (st : BHSimState) :
    OracleComp.IsQueryBounded (bhSimDeliverC F desc w st) 4 := by
  dsimp only [bhSimDeliverC, queryNet]
  split_ifs <;> try qb_qchain
  all_goals
    cases (bhDeliverC F desc w st.bh).delivered <;> qb_qchain

private theorem qb_bhSimBody (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    OracleComp.IsQueryBounded (bhSimBody F desc q st) 4 := by
  cases q with
  | party i x =>
    dsimp only [bhSimBody]
    split_ifs <;> try exact .pure _ 4
    · cases x with
      | recv => exact .pure _ 4
      | send w =>
        dsimp only
        split_ifs
        · exact ((isQueryBounded_sample_unifFinVal (F.order desc)).bind_pure).mono (by decide)
        · exact .pure _ 4
    · cases st.bh.deliveredA.bind (F.decode desc) with
      | none => exact .pure _ 4
      | some a => exact ((qb_bhSimRecvDerive F desc a _).bind_pure).mono (by decide)
  | corrupt i =>
    dsimp only [bhSimBody, queryNet]
    split_ifs <;> qb_qchain
  | net nq =>
    cases nq with
    | leakA | leakB | leakC => exact .pure _ 4
    | deliverA w =>
      dsimp only [bhSimBody]
      split_ifs <;> try exact .pure _ 4
      all_goals
        cases F.decode desc w <;> first
          | exact ((qb_bhSimRecvDerive F desc _ _).bind_pure).mono (by decide)
          | exact .pure _ 4
    | deliverB w =>
      dsimp only [bhSimBody, queryNet]
      split_ifs <;> qb_qchain
    | deliverC w => exact qb_bhSimDeliverC F desc w st

/-- `bhOTPSim` makes at most `9` oracle/coin calls per activation (`Polynomial.C 9`). -/
theorem bhOTPSim_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) :
    (bhOTPSim F d C₀).PolyBounded (Polynomial.C 9) := fun κ => by
  rw [Polynomial.eval_C]
  exact ⟨OracleComp.IsCostBounded.pure _ _, fun q st =>
    OracleComp.IsCostBounded.bind (qb_bhSimSync F (d κ) st)
      (fun st₁ => qb_bhSimBody F (d κ) q st₁)⟩

private abbrev FsmtRouterSpec :=
  adaptiveProtocolSpec 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))

private def fsmtRun {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (prog : ProbOracleComp FsmtRouterSpec α) (s : SmtState)
    (tr : Fin 2 → List (Option (List Bool))) :
    ProbOracleComp OracleSpec.empty
      (α × AdaptiveRouterState ((fsmtGroupAdaptive F d).machine κ).State (Option (List Bool)) 2) :=
  (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ ∅).runFrom prog
    { inner := s, corrupted := ∅, trace := tr }

private theorem fsmtRun_party {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (i : Fin 2) (x : SmtInput) (s : SmtState) (tr : Fin 2 → List (Option (List Bool)))
    (k : FsmtRouterSpec (.inl (.party i x)) → ProbOracleComp FsmtRouterSpec α) :
    fsmtRun F d κ (ProbOracleComp.query (spec := FsmtRouterSpec) (.inl (.party i x)) >>= k) s tr =
      let p := SmtState.input (fun κ w => F.isElem (d κ, w)) i x s
      fsmtRun F d κ (k p.1) p.2 (fun j => tr j ++ [fsmtGroupReveal κ p.2 j]) := by
  dsimp only [fsmtRun]
  refine (Machine.runFrom_bind _ _ _ _).trans ?_
  simp only [Machine.runFrom_query, adaptiveRouter, fsmtGroupAdaptive, fsmt,
    IdealFunctionality.toAdaptive, AdaptiveProtocol.recordSnapshot, StateT.run, Finset.notMem_empty,
    ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]

private theorem fsmtRun_backdoor {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (q : SmtBackdoor) (s : SmtState) (tr : Fin 2 → List (Option (List Bool)))
    (k : FsmtRouterSpec (.inr (.net q)) → ProbOracleComp FsmtRouterSpec α) :
    fsmtRun F d κ (ProbOracleComp.query (spec := FsmtRouterSpec) (.inr (.net q)) >>= k) s tr =
      let p := SmtState.backdoor q s
      fsmtRun F d κ (k (.net p.1)) p.2 (fun j => tr j ++ [fsmtGroupReveal κ p.2 j]) := by
  dsimp only [fsmtRun]
  refine (Machine.runFrom_bind _ _ _ _).trans ?_
  simp only [Machine.runFrom_query, adaptiveRouter, fsmtGroupAdaptive, fsmt,
    IdealFunctionality.toAdaptive, AdaptiveProtocol.recordSnapshot, StateT.run,
    ProbOracleComp.sample_pure, pure_bind]

private theorem fsmtRun_sample {α β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (p : ProbComp α) (s : SmtState) (tr : Fin 2 → List (Option (List Bool)))
    (k : α → ProbOracleComp FsmtRouterSpec β) :
    fsmtRun F d κ (ProbOracleComp.sample p >>= k) s tr =
      ProbOracleComp.sample p >>= fun a => fsmtRun F d κ (k a) s tr := by
  dsimp only [fsmtRun]
  exact (Machine.runFrom_bind _ _ _ _).trans
    ((congrArg (· >>= _) (Machine.runFrom_sample _ p _)).trans (bind_map_left _ _ _))

private theorem fsmtRun_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (a : α) (s : SmtState) (tr : Fin 2 → List (Option (List Bool))) :
    fsmtRun F d κ (pure a) s tr = pure (a, { inner := s, corrupted := ∅, trace := tr }) :=
  Machine.runFrom_pure _ a _

attribute [local uc_norm] fsmtRun_party fsmtRun_backdoor fsmtRun_sample fsmtRun_pure

local syntax "fsmt_step" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| fsmt_step) => `(tactic| fsmt_step [])
  | `(tactic| fsmt_step [$xs,*]) =>
    `(tactic| uc_norm [SmtState.input, SmtState.backdoor, Finset.notMem_empty,
      not_false_eq_true, decide_true, Option.isNone_some, Option.isNone_none, Option.isSome_some,
      Option.bind_some, Bool.not_false, Bool.not_true, Bool.true_or, Bool.true_and, Bool.and_true,
      Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, queryNet,
      $xs,*])

/-- Honest-run completeness of `bhOTPSim` against `fsmtGroupAdaptive`: when both parties are honest
(`C₀ = ∅`) and `bhHonestEnv` relays `A`, `B`, and `c` through `bhOTPSim`, receiver `1` recovers
`F.encode (d κ) (m κ)` with probability `1`. -/
theorem eval_adaptiveExec_fsmt_bhOTPSim_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
      (bhOTPSim F d (fun _ => ∅)) (bhHonestEnv F d m) κ z).eval = PMF.pure true := by
  rw [adaptiveExec, adaptiveExecMachine, Machine.run_comp]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hlink : (adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ ∅).link
      ((liftAdaptiveAdversary ((bhOTPSim F d (fun _ => ∅)).machine κ)).link
        (bhHonestEnv F d m κ z)) =
      Prod.fst <$> fsmtRun F d κ
        ((liftAdaptiveAdversary ((bhOTPSim F d (fun _ => ∅)).machine κ)).link
          (bhHonestEnv F d m κ z))
        { secParam := κ } (fun j => [fsmtGroupReveal κ { secParam := κ } j]) := by
    simp only [Machine.link, fsmtRun, adaptiveRouter, fsmtGroupAdaptive, fsmt,
      IdealFunctionality.toAdaptive, AdaptiveProtocol.applyInitialCorruptions, Finset.notMem_empty,
      ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
    rfl
  change Machine.closeEval ((adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ ∅).link
    ((liftAdaptiveAdversary ((bhOTPSim F d (fun _ => ∅)).machine κ)).link
      (bhHonestEnv F d m κ z))) = PMF.pure true
  rw [hlink]
  fsmt_step [Machine.link, bhHonestEnv, liftAdaptiveAdversary, Machine.liftRight, bhOTPSim,
    StateT.run_lift, StateT.run, StateT.mk, F.isElem_encode, bhSimSync, bhSimSyncSender]
  drop_uniform with a
  fsmt_step [hne, F.decode_encode, bhSimSync, bhSimSyncSender, bhSimSyncRecv, bhSimSyncDeliver,
    bhSimRecvDerive, bhSimBody]
  drop_uniform with b
  fsmt_step [F.isElem_encode, bhDeliverB, bhSimSync, bhSimSyncSender, bhSimSyncRecv,
    bhSimSyncDeliver, bhSimBody]
  drop_uniform with c
  fsmt_step [hne, bhSimDeliverC, bhSimSync, bhSimSyncSender, bhSimSyncRecv, bhSimSyncDeliver,
    bhSimBody]

/-! ### Ghost-free mid hybrid machine `bhMidPlainMachine` -/

/-- Ghost-free version of `bhMidFinishSender F desc true` operating directly on `BHState`. -/
@[expose] def bhPlainFinish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) : ProbOracleComp OracleSpec.empty BHState :=
  match bhFinishArgs F desc s with
  | none => pure s
  | some (_, m, _) =>
    if (0 : Fin 2) ∉ s.corrupted ∧ (1 : Fin 2) ∉ s.corrupted then do
      let z ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
      let kElem : F.Carrier desc := (z : ZMod (F.order desc)) • F.generator desc
      pure { s with senderExp := none, pendingMsg := none,
                    senderSent := true, pubC := some (F.encode desc (m + kElem)),
                    recvKey := some (F.encode desc kElem) }
    else pure (bhFinishSender F desc s)

/-- Ghost-free version of `bhMidHandle F desc true`. -/
@[expose] def bhPlainHandle (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT BHState (ProbOracleComp OracleSpec.empty) (BHDummySpec q)
  | .inl (.party i x), s =>
    if i ∈ s.corrupted then pure (none, s)
    else if i = 0 then
      match x with
      | .send w =>
        if s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w) then do
          let a ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
          let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
          let s₁ : BHState := { s with pubA := some wA, senderExp := some a, pendingMsg := some w,
                                       honestSubmitted := true }
          let s₂ ← bhPlainFinish F desc s₁
          pure (none, s₂)
        else do let s₂ ← bhPlainFinish F desc s; pure (none, s₂)
      | .recv => do let s₂ ← bhPlainFinish F desc s; pure (none, s₂)
    else bhRecvStep F desc s
  | .inl .status, s => pure (s.corrupted, s)
  | .inr (.party i x), s =>
    if i ∈ s.corrupted then do
      let p ← if i = 0 then bhSenderStep F desc x s else bhRecvStep F desc s
      pure (.party p.1, p.2)
    else pure (.party none, s)
  | .inr (.corrupt i), s =>
    let s' := if i ∈ s.corrupted then s else { s with corrupted := insert i s.corrupted }
    pure (.corrupt (some { current := bhViewOf i s', history := none }), s')
  | .inr (.net nq), s => do
    let p ← bhNetStep F desc nq s
    pure (.net p.1, p.2)

/-- Ghost-free mid hybrid machine over `BHDummySpec`. -/
@[expose] def bhMidPlainMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) : Machine OracleSpec.empty BHDummySpec where
  State := BHState
  init := pure { corrupted := C₀ }
  handle := bhPlainHandle F desc

private theorem bhPlainFinish_eq_map (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHMidState) :
    bhPlainFinish F desc st.inner = BHMidState.inner <$> bhMidFinishSender F desc true st := by
  dsimp only [bhPlainFinish, bhMidFinishSender]
  cases bhFinishArgs F desc st.inner with
  | none => rfl
  | some _ =>
    by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
    · simp only [hc, not_false_eq_true, and_self, ↓reduceIte, map_bind, map_pure]
    · simp only [hc, ↓reduceIte, map_pure]

private theorem bhPlainHandle_eq_map (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHMidState) :
    bhPlainHandle F desc q st.inner =
      Prod.map _root_.id BHMidState.inner <$> bhMidHandle F desc true q st := by
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · dsimp only [bhPlainHandle, bhMidHandle]
    by_cases hi : i ∈ st.inner.corrupted
    · simp only [hi, ↓reduceIte]
      rfl
    · by_cases hi0 : i = 0
      · subst hi0
        simp only [hi, ↓reduceIte]
        have hf (t : BHMidState) :
            (bhPlainFinish F desc t.inner >>= fun s₂ => pure ((none : Option (List Bool)), s₂)) =
              Prod.map _root_.id BHMidState.inner <$>
                (bhMidFinishSender F desc true t >>= fun st₂ => pure (none, st₂)) := by
          rw [bhPlainFinish_eq_map F desc t, bind_map_left, map_bind]
          simp only [map_pure]
          rfl
        cases x with
        | recv => exact hf st
        | send w =>
          dsimp only
          split_ifs
          · rw [map_bind]
            exact bind_congr fun a => hf { st with inner := { st.inner with
              pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)),
              senderExp := some a, pendingMsg := some w, honestSubmitted := true } }
          · exact hf st
      · simp only [hi, hi0, ↓reduceIte, map_bind, map_pure]
        exact (bind_pure _).symm
  · rfl
  · dsimp only [bhPlainHandle, bhMidHandle]
    split_ifs <;> simp only [map_bind, map_pure] <;> rfl
  · rfl
  · simp only [bhPlainHandle, bhMidHandle, map_bind, map_pure]
    rfl

/-- Stripping the ghost flags `earlyCorrupt`/`bothHonestAtSend` leaves `bhMidMachine true`
distributionally unchanged. -/
theorem eval_bhMid_true_eq_plain (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) (prog : ProbOracleComp BHDummySpec Bool) :
    ((bhMidMachine F desc C₀ true).run prog).eval =
      ((bhMidPlainMachine F desc C₀).run prog).eval := by
  refine (congrArg ProbComp.eval (congrArg Machine.closeProgram ?_)).symm
  simp only [Machine.link, bhMidPlainMachine, bhMidMachine, ProbOracleComp.sample_pure, pure_bind]
  change Prod.fst <$> (bhMidPlainMachine F desc C₀).runFrom prog (bhMidInit C₀).inner = _
  rw [Machine.runFrom_map_state (bhMidPlainMachine F desc C₀) (bhMidMachine F desc C₀ true)
    BHMidState.inner (bhPlainHandle_eq_map F desc) prog (bhMidInit C₀), Functor.map_map]
  rfl

end Cslib.Crypto.Protocols.UC
