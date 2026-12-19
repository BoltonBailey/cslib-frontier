/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Protocol
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact 0-error UC realization of `fbc` by the `fsyncSig`-hybrid Dolev–Strong protocol

This module defines the unified straight-line dummy-adversary simulator `dsSim` for the uncapped
`fsyncSig`-hybrid UC broadcast protocol `dsProtocol n sender t M` (`Protocol.lean`, adapted from
`[DolevStrong1983]` §4, Theorem 3, pp. 662–663) against `fbc n sender M` (`Broadcast.lean`), and
proves exact 0-error UC emulation via `Machine.eval_run_eq_of_kernel` (`KernelIntertwine.lean`) for
`#8377`:

* `eval_exec_dolevStrong_eq_ideal`: for every static corruption set `C : Finset (Fin n)` with
  `C.card ≤ t ∨ C = Finset.univ`, every environment `Z`, security parameter `κ`, and auxiliary
  input `z`, running `dsProtocol n sender t M` with `dummyAdversary` has the exact same output
  distribution as running `fbc n sender M` with `dsSim n sender t M`.
* `emulatesDummyWithin_dolevStrong`, `realizesWithin_dolevStrong`, `realizes_dolevStrong`: setting
  `t = n - 1` yields unrestricted dishonest-majority UC realization across **all** static
  corruption sets `C : Finset (Fin n)` (every subset satisfies `C.card ≤ n - 1 ∨ C = Finset.univ`),
  with simulator call budget `2` and error `0`.

## Scope and model

`Realizes`, `RealizesWithin`, and `EmulatesDummyWithin` are this library's call-bounded,
statistical, static-corruption, pull-based UC notions (`#6043`;
`CslibFrontier/Crypto/Protocols/UC/Emulation.lean`), bounding oracle calls per activation while
leaving local computation unbounded; they are not Canetti's polynomial-time ITM UC notion
(`[Canetti2020]`, Definition 20). As documented in `Protocol.lean`, `dsProtocol` runs over the
novel `fsyncSig` hybrid and omits Theorem 3's two-value relay cap and per-round message
deduplication (so neither Theorem 3's `O(n²)` communication bound nor polynomial PPT message-size
bounds under `#6043` are claimed here). Non-triviality of `dsProtocol` against adversary-scheduled
delivery is established by `eval_exec_dolevStrong_honest_complete` in `Protocol.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.DSSimState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsSim`: straight-line dummy-adversary simulator against
  `fbc`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsSim_polyBounded`: `dsSim` makes at most `2` calls per
  activation.
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dolevStrong_eq_ideal`: exact 0-error UC
  simulation for all `C.card ≤ t ∨ C = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.emulatesDummyWithin_dolevStrong`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.realizesWithin_dolevStrong`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.realizes_dolevStrong`: unrestricted dishonest-majority
  (`t = n - 1`) call-bounded UC realization of `fbc`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC

/-- Private state of `dsSim`: an internal copy of the hybrid protocol state and `fsyncSig` state. -/
structure DSSimState (n : ℕ) (M : Type) : Type where
  /-- Simulated Dolev–Strong hybrid protocol state. -/
  hybrid : DSHybridState n M := {}
  /-- Simulated `fsyncSig` state. -/
  syncSig : SyncSigState n M

/-- Unified straight-line dummy-adversary simulator for `dsProtocol n sender t M` against
`fbc n sender M`: maintains an internal copy of `(DSHybridState, SyncSigState)`, polls `fbc` on
honest sender's round-`0` step (`poll`, and `finalize` once `submitted = some m`), and on any
honest party's final round-`(t + 1)` step calls `corruptBroadcast out` (a no-op when `sender ∉ C`)
followed by `deliver i`. -/
def dsSim (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    Adversary n
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M))
      (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M)) := fun _ C => {
  State := DSSimState n M
  init := pure { syncSig := { corrupt := C } }
  handle
    | .inl _ => fun st => pure (.inl none, st)
    | .inr (.inl (.stepParty i)) => fun st =>
      if i ∈ C then pure (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = 0 ∧ st.hybrid.nextRound i = 0 ∧ i = sender then do
        let rPoll ← queryNet (.inr .poll)
        match rPoll with
        | .inr (.status (some m) _ _) =>
          let _ ← queryNet (.inr .finalize)
          let stH₀ : DSHybridState n M := { st.hybrid with senderInput := some m }
          let res := stepHonestParty sender t i stH₀ st.syncSig
          return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
        | _ => return (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = t + 1 ∧ st.hybrid.nextRound i = t + 1 then do
        let res := stepHonestParty sender t i st.hybrid st.syncSig
        let out : Option M := (res.1.decided t i).getD none
        let _ ← queryNet (.inr (.corruptBroadcast out))
        let _ ← queryNet (.inr (.deliver i))
        return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
      else
        let res := stepHonestParty sender t i st.hybrid st.syncSig
        pure (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
    | .inr (.inr subQ) => fun st =>
      let res := st.syncSig.stepRouted sender (t + 1) C subQ
      pure (.inr (.inr res.1), { st with syncSig := res.2 }) }

end Cslib.Crypto.Protocols.UC.DolevStrong

end

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Simulator call budget -/

/-- Every activation of `dsSim` makes at most `2` calls to `fbc`'s routed network port. -/
theorem dsSim_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) (M : Type) [DecidableEq M] :
    (dsSim n sender t M).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 2, fun q st => ?_⟩
  rcases q with _ | ⟨⟨i⟩⟩ | _
  · exact .pure _ 2
  · dsimp only [dsSim, StateT.run]
    split_ifs
    · exact .pure _ 2
    · refine .liftBind (cost := fun _ => 1) _ _ 1 fun rPoll => ?_
      match rPoll with
      | .inr (.status (some _) _ _) =>
        exact .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0
      | .inl _ | .inr (.status none _ _) | .inr .ack => exact .pure _ 1
    · exact .liftBind (cost := fun _ => 1) _ _ 1 fun _ =>
        .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0
    · exact .pure _ 2
  · exact .pure _ 2

/-! ### Exact 0-error UC simulation via `KernelIntertwine` -/

private theorem runFrom_fbc_backdoor_bind {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ)
    (C : Finset (Fin n)) (bq : BroadcastBackQ n M)
    (k : RoutedNetR (BroadcastOutput M) (BroadcastBackR n M) →
      ProbOracleComp (netSpec (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
        (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M))) α)
    (stF : BroadcastState n M) :
    (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
        (liftNet (queryNet (.inr bq) >>= k)) stF =
      (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
        (liftNet (k (.inr (stF.onBackdoor bq).1))) (stF.onBackdoor bq).2 := by
  refine runFrom_liftNet_bind_of_pure _ k ?_
  change (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inr bq))) stF = _
  uc_norm [corruptRouter_handle_inr_inr, fbc, IdealFunctionality.toProtocol, StateT.run]

section Coupling

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- Deterministic specialization of `Machine.eval_run_eq_of_kernel` for two closed machines
related by a state map `f : M₂.State → M₁.State` on an invariant `Inv`. -/
private theorem eval_run_eq_of_det_map {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop) (f : M₂.State → M₁.State)
    (hinit : ∃ s₂, M₂.init.eval = PMF.pure s₂ ∧ M₁.init.eval = PMF.pure (f s₂) ∧ Inv s₂)
    (hstep : ∀ q s₂, Inv s₂ →
      ∃ r s₂',
        Machine.closeEval ((M₁.handle q).run (f s₂)) = PMF.pure (r, f s₂') ∧
        Machine.closeEval ((M₂.handle q).run s₂) = PMF.pure (r, s₂') ∧
        Inv s₂')
    (program : ProbOracleComp E α) :
    (M₁.run program).eval = (M₂.run program).eval := by
  obtain ⟨s₂₀, h2, h1, hinv0⟩ := hinit
  refine Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (f s))
    (fun q s hs => ?_) (fun q s hs y hy => ?_) ?_ ?_ program
  · obtain ⟨r, s₂', h1', h2', _⟩ := hstep q s hs
    rw [PMF.pure_bind, h1', h2', PMF.pure_bind, PMF.pure_map]
  · obtain ⟨_, _, _, h2', hinv'⟩ := hstep q s hs
    exact (PMF.mem_support_pure_iff _ _).mp (h2' ▸ hy) ▸ hinv'
  · rw [h1, h2, PMF.pure_bind]
  · intro s hs
    exact (PMF.mem_support_pure_iff _ _).mp (h2 ▸ hs) ▸ hinv0

attribute [local simp] BroadcastState.onBackdoor_submitted_eq
  BroadcastState.onBackdoor_senderCorrupt_eq

/-- Unconditional state map from ideal states `(stSim, stF)` to real states `(stH, stS)`:
`fbc`'s `submitted` slot always equals the real protocol's `senderInput`. -/
private def realOfIdeal (s : DSSimState n M × BroadcastState n M) :
    DSHybridState n M × SyncSigState n M :=
  ({ s.1.hybrid with senderInput := s.2.submitted }, s.1.syncSig)

omit [DecidableEq M] in
@[local grind =]
private theorem realOfIdeal_snd (s : DSSimState n M × BroadcastState n M) :
    (realOfIdeal s).2 = s.1.syncSig := rfl

/-- Coupling invariant between ideal-world states `(stSim, stF)` and `realOfIdeal (stSim, stF)`. -/
private structure IdealInv (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (s : DSSimState n M × BroadcastState n M) : Prop where
  ds : DSInv sender t C (realOfIdeal s).1 (realOfIdeal s).2
  corrupt : s.2.senderCorrupt = decide (sender ∈ C)
  honest_outcome : sender ∉ C → ∀ v, s.2.outcome = some v →
    ∃ m, s.2.submitted = some m ∧ v = some m
  honest_started : sender ∉ C → 1 ≤ s.1.hybrid.nextRound sender →
    ∃ m, s.2.submitted = some m ∧ s.2.outcome = some (some m)
  corrupt_outcome : sender ∈ C → ∀ out₀, s.2.outcome = some out₀ →
    ∃ j : Fin n, j ∉ C ∧ s.1.hybrid.decided t j = some out₀
  delivered_iff : ∀ i, i ∉ C → (i ∈ s.2.delivered ↔ (s.1.hybrid.decided t i).isSome)
  decided_eq : ∀ i, i ∉ C → ∀ out, s.1.hybrid.decided t i = some out → s.2.outcome = some out

/-- Shared single-step coupling goal between `corruptRouter C (dsProtocol ...)` and
`execMachine fbc.toProtocol dsSim`. -/
private def StepCoupled (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput M) ⊕ RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (s : DSSimState n M × BroadcastState n M) : Prop :=
  ∃ r s',
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle q).run
      (realOfIdeal s)) = PMF.pure (r, realOfIdeal s') ∧
    Machine.closeEval (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
      q).run s) = PMF.pure (r, s') ∧
    IdealInv sender t C s'

/-- `stepHonestParty` commutes with overwriting `senderInput` whenever it is not `sender`'s
round-`0` step. -/
private theorem stepHonestParty_with_senderInput (sender i : Fin n) (t : ℕ) (sub : Option M)
    (stH : DSHybridState n M) (stS : SyncSigState n M)
    (hnot0 : ¬ (stS.currentRound = 0 ∧ stH.nextRound i = 0 ∧ i = sender)) :
    stepHonestParty sender t i { stH with senderInput := sub } stS =
      ({ (stepHonestParty sender t i stH stS).1 with senderInput := sub },
        (stepHonestParty sender t i stH stS).2) := by
  dsimp only [stepHonestParty, dsRoundCompute]
  split_ifs <;> first | rfl | omega

private theorem closeEval_real_party_ideal (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : BroadcastInput M) (s s' : DSSimState n M × BroadcastState n M)
    (r : Option (BroadcastOutput M))
    (h : (if i ∈ C then (none, realOfIdeal s)
      else match x with
        | .broadcast m => (none, ((realOfIdeal s).1.recordSenderInput sender i m, s.1.syncSig))
        | .poll => ((s.1.hybrid.decided t i).map .delivered, realOfIdeal s)) =
      (r, realOfIdeal s')) :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inl (i, x))).run (realOfIdeal s)) = PMF.pure (r, realOfIdeal s') := by
  refine (closeEval_real_party sender t κ C i x (realOfIdeal s).1 s.1.syncSig).trans ?_
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at h ⊢ <;> exact congrArg PMF.pure h

private theorem closeEval_real_stepParty_ideal (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (s s' : DSSimState n M × BroadcastState n M)
    (h : (if i ∈ C then realOfIdeal s
      else stepHonestParty sender t i (realOfIdeal s).1 s.1.syncSig) = realOfIdeal s') :
    Machine.closeEval (((corruptRouter C (dsProtocol n sender t M κ C)).handle
      (.inr (.inr (.inl (.stepParty i))))).run (realOfIdeal s)) =
      PMF.pure (.inr (.inl .ack), realOfIdeal s') :=
  (closeEval_real_stepParty sender t κ C i (realOfIdeal s).1 s.1.syncSig).trans
    (congrArg (fun st => PMF.pure ((Sum.inr (Sum.inl DSNetR.ack) :
      RoutedNetR (BroadcastOutput M) (DSFullNetR n M)), st)) h)

private theorem closeEval_sim_of_runFrom (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (s : DSSimState n M × BroadcastState n M)
    (r : RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) (s' : DSSimState n M × BroadcastState n M)
    (h : (corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom
      (liftNet (((dsSim n sender t M κ C).handle q).run s.1)) s.2 = pure ((r, s'.1), s'.2)) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inr q)).run s) = PMF.pure (r, s') :=
  (congrArg Machine.closeEval (execMachine_handle_inr (fbc n sender M).toProtocol
    (dsSim n sender t M) κ C q s)).trans
    ((congrArg Machine.closeEval (congrArg (_ <$> ·) h)).trans (by uc_norm))

private theorem closeEval_sim_pure (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
    (s : DSSimState n M × BroadcastState n M)
    (r : RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) (stSim' : DSSimState n M)
    (h : ((dsSim n sender t M κ C).handle q).run s.1 = pure (r, stSim')) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inr q)).run s) = PMF.pure (r, (stSim', s.2)) :=
  closeEval_sim_of_runFrom sender t κ C q s r (stSim', s.2) (by
    rw [h]
    uc_norm [liftNet])

private theorem closeEval_ideal_party (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (x : BroadcastInput M) (s : DSSimState n M × BroadcastState n M) :
    Machine.closeEval
      (((execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C).handle
        (.inl (i, x))).run s) =
      PMF.pure ((s.2.onInput sender i x).1, (s.1, (s.2.onInput sender i x).2)) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem (fbc n sender M).toProtocol
    (dsSim n sender t M) κ C hi x s)).trans ?_
  uc_norm [fbc, IdealFunctionality.toProtocol, StateT.run]

private theorem ideal_step_party_broadcast (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (m : M) (s : DSSimState n M × BroadcastState n M)
    (hs : IdealInv sender t C s) : StepCoupled sender t κ C (.inl (i, .broadcast m)) s := by
  by_cases hc : i = sender ∧ s.2.submitted.isNone = true
  · obtain ⟨rfl, hnone⟩ := hc
    have hsub : s.2.submitted = none := Option.isNone_iff_eq_none.mp hnone
    have hout : s.2.outcome = none := Option.eq_none_iff_forall_ne_some.mpr fun v ho => by
      obtain ⟨_, _, _⟩ := hs.honest_outcome hi v ho
      grind
    set stF' : BroadcastState n M := { s.2 with submitted := some m }
    have hrec : (realOfIdeal s).1.recordSenderInput i i m = (realOfIdeal (s.1, stF')).1 := by
      simp [realOfIdeal, DSHybridState.recordSenderInput, hsub, stF']
    refine ⟨none, (s.1, stF'),
      closeEval_real_party_ideal i t κ C i (.broadcast m) s (s.1, stF') none
        ((ite_eq_right_iff.mpr fun h => absurd h hi).trans (Prod.ext rfl (Prod.ext hrec rfl))),
      by rw [closeEval_ideal_party i t κ C hi,
        show s.2.onInput i i (.broadcast m) = (none, stF') by
          simp [BroadcastState.onInput, hsub, hout, stF']],
      { hs with
        ds := hrec ▸ hs.ds.recordSenderInput m
        honest_outcome := fun _ _ h2 => absurd h2 (by simp [stF', hout])
        honest_started := fun h1 h2 => by
          obtain ⟨_, _, _⟩ := hs.honest_started h1 h2
          grind
        corrupt_outcome := fun hc => absurd hc hi }⟩
  · have hrec : (realOfIdeal s).1.recordSenderInput sender i m = (realOfIdeal s).1 := by
      simp only [DSHybridState.recordSenderInput, realOfIdeal, hc, ↓reduceIte]
    have hnc : ¬ (i = sender ∧ s.2.submitted.isNone = true ∧ s.2.outcome.isNone = true) :=
      fun h => hc ⟨h.1, h.2.1⟩
    exact ⟨none, s,
      closeEval_real_party_ideal sender t κ C i (.broadcast m) s s none
        ((ite_eq_right_iff.mpr fun h => absurd h hi).trans (Prod.ext rfl (Prod.ext hrec rfl))),
      by rw [closeEval_ideal_party sender t κ C hi,
        show s.2.onInput sender i (.broadcast m) = (none, s.2) by
          simp only [BroadcastState.onInput, hnc, ↓reduceIte]], hs⟩

private theorem ideal_step_party_poll (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s) :
    StepCoupled sender t κ C (.inl (i, .poll)) s := by
  have houtEq : (s.1.hybrid.decided t i).map .delivered = (s.2.onInput sender i .poll).1 := by
    dsimp only [BroadcastState.onInput]
    cases hd : s.1.hybrid.decided t i with
    | none => simp [hs.delivered_iff i hi, hd]
    | some out => simp [hs.delivered_iff i hi, hd, hs.decided_eq i hi out hd]
  refine ⟨(s.2.onInput sender i .poll).1, s,
    closeEval_real_party_ideal sender t κ C i .poll s s _ (by simp [hi, houtEq]), ?_, hs⟩
  rw [closeEval_ideal_party sender t κ C hi]
  dsimp only [BroadcastState.onInput]
  split_ifs <;> rfl

private theorem ideal_step_sender_round0 (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hsC : sender ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hr0 : s.1.syncSig.currentRound = 0) (hnr : s.1.hybrid.nextRound sender = 0) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty sender)))) s := by
  cases hsub : s.2.submitted with
  | none =>
    have hnoop := stepHonestParty_sender_round0_none sender t (realOfIdeal s).1 s.1.syncSig
      hr0 hsub
    exact ⟨.inr (.inl .ack), s,
      closeEval_real_stepParty_ideal sender t κ C sender s s
        ((ite_eq_right_iff.mpr fun h => absurd h hsC).trans hnoop),
      closeEval_sim_of_runFrom sender t κ C (.inr (.inl (.stepParty sender))) s _ _ (by
        simp only [dsSim, StateT.run, hsC, hr0, hnr, ↓reduceIte, and_self]
        refine (runFrom_fbc_backdoor_bind sender κ C .poll _ s.2).trans ?_
        simp only [BroadcastState.onBackdoor, hsub]
        uc_norm [liftNet]), hs⟩
  | some m =>
    set stH₀ : DSHybridState n M := { s.1.hybrid with senderInput := some m }
    set res := stepHonestParty sender t sender stH₀ s.1.syncSig
    have hreal0 : realOfIdeal s = (stH₀, s.1.syncSig) := by simp [realOfIdeal, stH₀, hsub]
    have hds' : DSInv sender t C res.1 res.2 := (hreal0 ▸ hs.ds).stepHonestParty hsC
    have hcorF : s.2.senderCorrupt = false := by simp [hs.corrupt, hsC]
    set stF' : BroadcastState n M := (s.2.onBackdoor .finalize).2
    obtain ⟨hdel', hout'⟩ : stF'.delivered = s.2.delivered ∧ stF'.outcome = some (some m) := by
      dsimp only [stF', BroadcastState.onBackdoor]
      rw [hsub]
      cases ho : s.2.outcome with
      | none => simp [hcorF]
      | some v =>
        obtain ⟨_, _, _⟩ := hs.honest_outcome hsC v ho
        simp_all
    have hresDec : ∀ p, res.1.decided t p = s.1.hybrid.decided t p := fun p => by
      rcases eq_or_ne p sender with rfl | hps <;> grind
    have hreal' : realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, stF') = res := by
      have hsubRes : res.1.senderInput = some m := stepHonestParty_senderInput ..
      rw [realOfIdeal, BroadcastState.onBackdoor_submitted_eq, hsub, ← hsubRes]
    exact ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, stF'),
      closeEval_real_stepParty_ideal sender t κ C sender s _
        (by simp only [hsC, ↓reduceIte, hreal', hreal0, res]),
      closeEval_sim_of_runFrom sender t κ C (.inr (.inl (.stepParty sender))) s _ _ (by
        simp only [dsSim, StateT.run, hsC, hr0, hnr, ↓reduceIte, and_self]
        refine (runFrom_fbc_backdoor_bind sender κ C .poll _ s.2).trans ?_
        simp only [BroadcastState.onBackdoor, hsub]
        exact (runFrom_fbc_backdoor_bind sender κ C .finalize _ _).trans (by uc_norm [liftNet])),
      { ds := hreal' ▸ hds'
        corrupt := by simp [stF', hs.corrupt]
        honest_outcome := fun _ v hv =>
          ⟨m, by simp [stF', hsub], Option.some.inj (hv.symm.trans hout')⟩
        honest_started := fun _ _ => ⟨m, by simp [stF', hsub], hout'⟩
        corrupt_outcome := fun hc => absurd hc hsC
        delivered_iff := fun p hp => (hdel' ▸ hs.delivered_iff p hp).trans (by rw [hresDec p])
        decided_eq := fun p hp out hdec => by
          obtain ⟨_, _, _⟩ := hs.honest_outcome hsC out (hs.decided_eq p hp out (hresDec p ▸ hdec))
          grind }⟩

private theorem final_corruptBroadcast_outcome {sender i : Fin n} {t : ℕ} {C : Finset (Fin n)}
    (hCcard : C.card ≤ t) (hi : i ∉ C) {s : DSSimState n M × BroadcastState n M}
    (hs : IdealInv sender t C s) (hr : s.1.syncSig.currentRound = t + 1)
    (hnr : s.1.hybrid.nextRound i = t + 1) {out : Option M}
    (hds' : DSInv sender t C ({ (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1 with
      senderInput := s.2.submitted }) (stepHonestParty sender t i s.1.hybrid s.1.syncSig).2)
    (hout : (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1.decided t i = some out)
    (hother : ∀ p, p ≠ i →
      (stepHonestParty sender t i s.1.hybrid s.1.syncSig).1.decided t p = s.1.hybrid.decided t p) :
    (s.2.onBackdoor (.corruptBroadcast out)).2.outcome = some out := by
  dsimp only [BroadcastState.onBackdoor]
  by_cases hsC : sender ∈ C
  · cases ho : s.2.outcome with
    | none => simp [hs.corrupt, hsC]
    | some out₀ =>
      simp only [hs.corrupt, hsC, ho, decide_true, Option.isNone_some, Bool.false_eq_true,
        and_false, ↓reduceIte]
      obtain ⟨j, hjC, hjDec⟩ := hs.corrupt_outcome hsC out₀ ho
      exact hds'.agreement hCcard hi hjC hout ((hother j (by grind)).trans hjDec) ▸ rfl
  · simp only [hs.corrupt, hsC, decide_false, Bool.false_eq_true, false_and, ↓reduceIte]
    obtain ⟨m, hm, houtEq⟩ := hds'.validity_exists hsC hi hout
    have hge := (hs.ds.party sender hsC).nextRound_ge
    dsimp only [realOfIdeal] at hge
    obtain ⟨m', hm', ho'⟩ := hs.honest_started hsC (by omega)
    rw [ho', houtEq, Option.some.inj (hm'.symm.trans hm)]

/-- Unified step equivalence on honest-party finalization at round `t + 1` (covers both
`sender ∈ C` via `DSInv.agreement` and `sender ∉ C` via `DSInv.validity_exists`). -/
private theorem ideal_step_final (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ) {i : Fin n} (hi : i ∉ C)
    (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hr : s.1.syncSig.currentRound = t + 1) (hnr : s.1.hybrid.nextRound i = t + 1) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty i)))) s := by
  have hCcard : C.card ≤ t := hC.resolve_right fun hu => hi (hu ▸ Finset.mem_univ i)
  set res := stepHonestParty sender t i s.1.hybrid s.1.syncSig
  have hcomm : stepHonestParty sender t i (realOfIdeal s).1 s.1.syncSig =
      ({ res.1 with senderInput := s.2.submitted }, res.2) :=
    stepHonestParty_with_senderInput sender i t s.2.submitted s.1.hybrid s.1.syncSig (by omega)
  have hds' : DSInv sender t C ({ res.1 with senderInput := s.2.submitted }) res.2 := by
    have := hs.ds.stepHonestParty hi
    rwa [realOfIdeal_snd, hcomm] at this
  have hother : ∀ p, p ≠ i → res.1.decided t p = s.1.hybrid.decided t p := by grind
  let out : Option M := decideSingleton (res.1.extracted i)
  have hout : res.1.decided t i = some out := by grind
  set stF₁ := (s.2.onBackdoor (.corruptBroadcast out)).2
  set stF₂ := (stF₁.onBackdoor (.deliver i)).2
  have hdel₁ : stF₁.delivered = s.2.delivered := by
    dsimp only [stF₁, BroadcastState.onBackdoor]
    split_ifs <;> rfl
  have houtF₁ : stF₁.outcome = some out :=
    final_corruptBroadcast_outcome hCcard hi hs hr hnr hds' hout hother
  obtain ⟨hout₂, hdel₂⟩ : stF₂.outcome = some out ∧ stF₂.delivered = insert i s.2.delivered := by
    simp only [stF₂, BroadcastState.onBackdoor, houtF₁, Option.isSome_some, ↓reduceIte, hdel₁,
      and_self]
  have hreal' : realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, stF₂) =
      ({ res.1 with senderInput := s.2.submitted }, res.2) := by
    simp [realOfIdeal, stF₂, stF₁]
  have hval : sender ∉ C → ∃ m, stF₂.submitted = some m ∧ out = some m := fun hsC =>
    let ⟨m, hm, houtEq⟩ := hds'.validity_exists hsC hi hout
    ⟨m, by simpa [stF₂, stF₁] using hm, houtEq⟩
  exact ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, stF₂),
    closeEval_real_stepParty_ideal sender t κ C i s _
      (by simp only [hi, ↓reduceIte, hcomm, hreal']),
    closeEval_sim_of_runFrom sender t κ C (.inr (.inl (.stepParty i))) s _ _ (by
      simp only [dsSim, StateT.run, hi, hr, hnr, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_and, ↓reduceIte, and_self]
      rw [show (res.1.decided t i).getD none = out by simp [hout]]
      exact (runFrom_fbc_backdoor_bind sender κ C (.corruptBroadcast out) _ s.2).trans
        ((runFrom_fbc_backdoor_bind sender κ C (.deliver i) _ _).trans (by uc_norm [liftNet]))),
    { ds := hreal' ▸ hds'
      corrupt := by simp [stF₂, stF₁, hs.corrupt]
      honest_outcome := fun hsC v hv =>
        let ⟨m, hm, houtEq⟩ := hval hsC
        ⟨m, hm, (Option.some.inj (hv.symm.trans hout₂)).trans houtEq⟩
      honest_started := fun hsC _ =>
        let ⟨m, hm, houtEq⟩ := hval hsC
        ⟨m, hm, houtEq ▸ hout₂⟩
      corrupt_outcome := fun _ out' ho' =>
        ⟨i, hi, Option.some.inj (hout₂.symm.trans ho') ▸ hout⟩
      delivered_iff := fun p hp => by
        rcases eq_or_ne p i with rfl | hpi
        · simp [hdel₂, hout]
        · simp [hdel₂, hpi, hother p hpi, hs.delivered_iff p hp]
      decided_eq := fun p hp out' hdec' => by
        rcases eq_or_ne p i with rfl | hpi
        · exact hout₂.trans (congrArg some (Option.some.inj (hout.symm.trans hdec')))
        · rw [hout₂, hds'.agreement hCcard hi hp hout hdec'] }⟩

private theorem ideal_step_other (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ C) (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s)
    (hnot0 : ¬ (s.1.syncSig.currentRound = 0 ∧ s.1.hybrid.nextRound i = 0 ∧ i = sender))
    (hnotF : ¬ (s.1.syncSig.currentRound = t + 1 ∧ s.1.hybrid.nextRound i = t + 1)) :
    StepCoupled sender t κ C (.inr (.inr (.inl (.stepParty i)))) s := by
  set res := stepHonestParty sender t i s.1.hybrid s.1.syncSig
  have hcomm : stepHonestParty sender t i (realOfIdeal s).1 s.1.syncSig =
      realOfIdeal ({ hybrid := res.1, syncSig := res.2 }, s.2) :=
    stepHonestParty_with_senderInput sender i t s.2.submitted s.1.hybrid s.1.syncSig hnot0
  have hds := hs.ds
  have hdec : ∀ p, res.1.decided t p = s.1.hybrid.decided t p := fun p => by
    rcases eq_or_ne p i with rfl | hpi
    · by_cases hfin : s.1.hybrid.nextRound p = t + 2
      · rw [show res = (s.1.hybrid, s.1.syncSig) from
          stepHonestParty_of_noop sender p t s.1.hybrid s.1.syncSig (by grind)]
      · grind
    · grind
  have hstarted : 1 ≤ res.1.nextRound sender → 1 ≤ s.1.hybrid.nextRound sender := by
    rcases eq_or_ne sender i with rfl | hsi <;> grind
  exact ⟨.inr (.inl .ack), ({ hybrid := res.1, syncSig := res.2 }, s.2),
    closeEval_real_stepParty_ideal sender t κ C i s _ (by simp [hi, hcomm]),
    closeEval_sim_pure sender t κ C (.inr (.inl (.stepParty i))) s _ _ (by
      simp [dsSim, StateT.run, hi, hnot0, hnotF, res]),
    { hs with
      ds := hcomm ▸ hs.ds.stepHonestParty hi
      honest_started := fun h1 h2 => hs.honest_started h1 (hstarted h2)
      corrupt_outcome := fun h1 out₀ h2 =>
        let ⟨j, hjC, hj⟩ := hs.corrupt_outcome h1 out₀ h2
        ⟨j, hjC, (hdec j).trans hj⟩
      delivered_iff := fun p hp => (hs.delivered_iff p hp).trans (by rw [hdec p])
      decided_eq := fun p hp out h2 => hs.decided_eq p hp out ((hdec p).symm.trans h2) }⟩

private theorem ideal_step_syncSig (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
    (s : DSSimState n M × BroadcastState n M) (hs : IdealInv sender t C s) :
    StepCoupled sender t κ C (.inr (.inr (.inr subQ))) s := by
  set res := s.1.syncSig.stepRouted sender (t + 1) C subQ
  exact ⟨.inr (.inr res.1), ({ s.1 with syncSig := res.2 }, s.2),
    closeEval_real_syncSig sender t κ C subQ (realOfIdeal s).1 s.1.syncSig,
    closeEval_sim_pure sender t κ C (.inr (.inr subQ)) s _ _ rfl,
    { hs with ds := hs.ds.stepRouted subQ }⟩

/-- Exact 0-error UC simulation of `dsProtocol n sender t M` (the uncapped `fsyncSig`-hybrid UC
adaptation after `[DolevStrong1983]` §4, Theorem 3, pp. 662–663; `#8377`, call-bounded model
`#6043`): for every static corruption set `C : Finset (Fin n)` with `C.card ≤ t ∨ C = Finset.univ`,
every environment `Z`, security parameter `κ`, and auxiliary input `z`, running
`dsProtocol n sender t M` with `dummyAdversary` has the exact same output distribution as running
`fbc n sender M` with `dsSim n sender t M`. -/
theorem eval_exec_dolevStrong_eq_ideal (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)))
    (κ : ℕ) (z : List Bool) :
    (exec (dsProtocol n sender t M) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fbc n sender M).toProtocol (dsSim n sender t M) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  refine eval_run_eq_of_det_map (corruptRouter C (dsProtocol n sender t M κ C))
    (execMachine (fbc n sender M).toProtocol (dsSim n sender t M) κ C)
    (IdealInv sender t C) realOfIdeal ?_ ?_ (Z κ z)
  · exact ⟨({ syncSig := { corrupt := C } }, { senderCorrupt := decide (sender ∈ C) }),
      by simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, dsSim, fbc,
        corruptRouter, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure],
      by simp only [corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid,
        fsyncSig, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure, realOfIdeal],
      { ds := DSInv.init sender t C, corrupt := rfl
        honest_outcome := fun _ _ h => nomatch h
        honest_started := fun _ h => absurd h (Nat.not_succ_le_zero _)
        corrupt_outcome := fun _ _ h => nomatch h
        delivered_iff := fun _ _ => by grind
        decided_eq := fun _ _ _ _ => by grind }⟩
  · intro q s hs
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | qNet | subQ
    · by_cases hi : i ∈ C
      · exact ⟨none, s,
          closeEval_real_party_ideal sender t κ C i x s s none (by simp [hi]),
          by uc_norm [execMachine_handle_inl_of_mem _ _ _ _ hi], hs⟩
      · cases x with
        | broadcast m => exact ideal_step_party_broadcast sender t κ C hi m s hs
        | poll => exact ideal_step_party_poll sender t κ C hi s hs
    · exact ⟨.inl none, s, closeEval_real_routed_party sender t κ C i x _ _,
        closeEval_sim_pure sender t κ C (.inl (i, x)) s _ _ rfl, hs⟩
    · rcases qNet with ⟨i⟩
      by_cases hi : i ∈ C
      · exact ⟨.inr (.inl .ack), s,
          closeEval_real_stepParty_ideal sender t κ C i s s (by simp [hi]),
          closeEval_sim_pure sender t κ C (.inr (.inl (.stepParty i))) s _ _
            (by simp [dsSim, StateT.run, hi]), hs⟩
      · by_cases h0 : s.1.syncSig.currentRound = 0 ∧ s.1.hybrid.nextRound i = 0 ∧ i = sender
        · obtain ⟨hr0, hnr, rfl⟩ := h0
          exact ideal_step_sender_round0 i t κ C hi s hs hr0 hnr
        · by_cases hF : s.1.syncSig.currentRound = t + 1 ∧ s.1.hybrid.nextRound i = t + 1
          · exact ideal_step_final sender t κ C hC hi s hs hF.1 hF.2
          · exact ideal_step_other sender t κ C hi s hs h0 hF
    · exact ideal_step_syncSig sender t κ C subQ s hs

/-- Every subset of `Fin n` either has cardinality at most `n - 1` or equals `Finset.univ`. -/
theorem card_le_pred_or_eq_univ (C : Finset (Fin n)) :
    C.card ≤ n - 1 ∨ C = Finset.univ := by
  by_cases hu : C = Finset.univ
  · exact Or.inr hu
  · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hu⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    exact Or.inl (Nat.le_sub_one_of_lt hlt)

/-- Unrestricted dishonest-majority dummy-adversary emulation (`t = n - 1`) for the uncapped
`fsyncSig`-hybrid UC adaptation after `[DolevStrong1983]` §4, Theorem 3 (`#8377`, `#6043`):
`dsProtocol n sender (n - 1) M` UC-emulates `fbc n sender M` against `dummyAdversary` with
simulator call budget `2` and error `0`, for every static corruption set `C : Finset (Fin n)`. -/
theorem emulatesDummyWithin_dolevStrong (sender : Fin n) :
    EmulatesDummyWithin (dsProtocol n sender (n - 1) M) (fbc n sender M).toProtocol 2
      (fun _ _ => 0) :=
  ⟨dsSim n sender (n - 1) M, dsSim_polyBounded n sender (n - 1) M, fun C Z _ _ κ z => by
    rw [advantage, eval_exec_dolevStrong_eq_ideal sender (n - 1) C
      (card_le_pred_or_eq_univ C) Z κ z, Game.advantage_self]⟩

/-- Concrete unrestricted dishonest-majority UC realization (`t = n - 1`; `#8377`, `#6043`):
`dsProtocol n sender (n - 1) M` concretely UC-realizes `fbc n sender M` with simulator overhead
`compSimPoly 2` and error `0`. -/
theorem realizesWithin_dolevStrong (sender : Fin n) :
    RealizesWithin (dsProtocol n sender (n - 1) M) (fbc n sender M) (compSimPoly 2)
      (fun _ _ _ => 0) :=
  (emulatesDummyWithin_dolevStrong sender).emulatesWithin

/-- Unrestricted dishonest-majority call-bounded UC realization (`t = n - 1`) of `fbc n sender M`
by the uncapped `fsyncSig`-hybrid UC adaptation `dsProtocol n sender (n - 1) M` (after
`[DolevStrong1983]` §4, Theorem 3, pp. 662–663; `#8377`, omitting Theorem 3's two-value relay cap
and `O(n²)` communication bound): holds across all static corruption sets `C : Finset (Fin n)`
(tolerating up to `n - 1` Byzantine corruptions) in this library's call-bounded, statistical,
static-corruption UC model (`#6043`, `Emulation.lean`). -/
theorem realizes_dolevStrong (sender : Fin n) :
    Realizes (dsProtocol n sender (n - 1) M) (fbc n sender M) :=
  (realizesWithin_dolevStrong sender).emulates fun _ _ => negligible_zero

end Coupling

end Cslib.Crypto.Protocols.UC.DolevStrong
