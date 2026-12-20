/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete UC bounds and a boundary counterexample for receiver-output AND

Original results in this library's statistical, call-bounded, static-corruption UC model (not cited
theorems): concrete counterparts of `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizes_receiverAnd`
and `realizes_of_realizes_fot`, and a counterexample showing that the receiver's local mask is
needed.

1. **Exact concrete UC realizations (`0` error, `1`-call simulator):**
   `emulatesDummyWithin_receiverAnd` (`EmulatesDummyWithin` at budget `1`, error `0`),
   `realizesWithin_receiverAnd` (`RealizesWithin` with call overhead `compSimPoly 1`), and the OT
   composition `realizesWithin_of_realizesWithin_fot` via `RealizesWithin.compose_trans`.
2. **Necessity of receiver choice masking (`inOTNoRecvMask`):**
   If receiver `1` omits the local `first.getD false && bit` mask (`inOTNoRecvMask`), a `4`-query
   deterministic environment `noRecvMaskSepEnv` at `C = {0}` (corrupted sender submitting
   `⟨true, false⟩` to `fot Bool`, honest receiver inputting `false`) has real acceptance `1` and
   ideal acceptance `0` against every simulator, so the advantage is exactly `1` in `4` external
   queries.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOTNoRecvMask`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv`: unmasked-receiver boundary protocol
  and deterministic `4`-query distinguishing environment.

## Main results

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.emulatesDummyWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizesWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizesWithin_of_realizesWithin_fot`: exact `0`-error
  concrete call-bounded UC realizations and OT composition.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_noRecvMaskSepEnv_real`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_noRecvMaskSepEnv_ideal`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.advantage_noRecvMask_eq_one`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.not_realizesWithin_inOTNoRecvMask`: concrete necessity of
  the receiver mask (`4`-query advantage `1`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Sections 23.5.3 (p. 1043–1044) and 23.5.7 (p. 1056), for the receiver-output AND protocol.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

open Cslib.Crypto Probability
open scoped NNReal

/-! ### Exact `0`-error concrete UC realizations and OT composition -/

/-- One ideal bit OT realizes `ReceiverAnd.functionality` against the dummy adversary with a
`1`-call simulator (`simulator`) and exact zero distinguishing advantage. -/
theorem emulatesDummyWithin_receiverAnd :
    EmulatesDummyWithin (compose inOT (fot Bool).toProtocol) functionality.toProtocol 1
      (fun _ _ => 0) :=
  ⟨simulator, simulator_polyBounded, fun C Z _ _ κ z => by
    rw [advantage, exec_inOT_eq]
    simp⟩

/-- Concrete `RealizesWithin` realization of `ReceiverAnd.functionality` from `inOT` and `fot Bool`
with simulator call overhead `compSimPoly 1` and exact zero distinguishing error. -/
theorem realizesWithin_receiverAnd :
    RealizesWithin (compose inOT (fot Bool).toProtocol) functionality (compSimPoly 1)
      (fun _ _ _ => 0) :=
  emulatesDummyWithin_receiverAnd.emulatesBlackBoxWithin.emulatesWithin

/-- Concrete OT composition: substituting any protocol `π` concretely realizing `fot Bool` with
overhead `g` and error `ε` yields concrete realization of `ReceiverAnd.functionality`. -/
theorem realizesWithin_of_realizesWithin_fot {NQ NR : Type}
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (fot Bool) g ε) :
    RealizesWithin (compose inOT π) functionality
      ((compSimPoly 1).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ) :=
  (RealizesWithin.compose_trans inOT_polyBounded hπ realizesWithin_receiverAnd).mono
    fun _ _ _ => by simp only [add_zero, le_rfl]

/-! ### Unmasked-receiver concrete counterexample (`4`-query advantage `1` at `C = {0}`) -/

/-- Counterexample hybrid protocol omitting receiver `1`'s local `first.getD false && bit` mask:
honest party `1` forwards the delivered OT bit directly. -/
@[expose] def inOTNoRecvMask :
    HybridProtocol 2 (SFEInput Bool) (SFEOutput Bool) Unit Unit (OTInput Bool) (OTOutput Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle q _ := match q with
      | .inl (0, .input a) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (0, .send ⟨false, a⟩)
        return (none, ())
      | .inl (1, .input b) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .choose b)
        return (none, ())
      | .inl (1, .query) => do
        let o ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .query)
        let answer := o.map fun
          | .delivered bit => SFEOutput.output bit
          | .aborted => .aborted
        return (answer, ())
      | .inl _ => pure (none, ())
      | .inr () => pure ((), ()) }

/-- Deterministic `4`-query distinguishing environment at `C = {0}`: corrupted sender submits
`⟨true, false⟩` to `fot Bool`, honest receiver inputs `false`, OT is delivered, and the receiver is
polled (`true` iff output is `some (.output true)`). -/
@[expose] def noRecvMaskSepEnv : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
      (.inr (.inr (.inr (.inl (0, .send ⟨true, false⟩)))))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .input false))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
      (.inr (.inr (.inr (.inr .deliver))))
    let out ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .query))
    return decide (out = some (.output true))

/-- `noRecvMaskSepEnv` makes at most `4` oracle queries (`Polynomial.C 4`) at every parameter. -/
theorem noRecvMaskSepEnv_polyBounded :
    noRecvMaskSepEnv.PolyBounded (Polynomial.C 4) := fun _ _ => by
  rw [Polynomial.eval_C]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- `noRecvMaskSepEnv` makes at most `4` external oracle queries (`ProbOracleComp.IsQueryBounded`)
at every security parameter. -/
theorem noRecvMaskSepEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (noRecvMaskSepEnv κ z) 4 :=
  OracleComp.IsCostBounded.of_le (by simpa using noRecvMaskSepEnv_polyBounded κ z) fun q => by
    cases q
    · simp
    · simp

private theorem noRecvMask_net_step (κ : ℕ) (q : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (s : OTState Bool) {r} {s' : OTState Bool}
    (hq : ((corruptRouter ({0} : Finset (Fin 2))
      ((fot Bool).toProtocol κ {0})).handle (.inr q)).run s =
      ProbOracleComp.sample (pure (r, s'))) :
    ((corruptRouter ({0} : Finset (Fin 2))
      (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})).handle
        (.inr (.inr (.inr q)))).run ((), s) =
      pure (.inr (.inr r), ((), s')) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [compose, hybridWrap, hybridWrapWith, Machine.comp, routeNet, queryAdv, queryNet,
    StateT.run, StateT.lift]
  uc_norm [hq]

private theorem noRecvMask_party1_step (κ : ℕ) (x : SFEInput Bool) (s : OTState Bool)
    {q : OTInput Bool} {f : Option (OTOutput Bool) → Option (SFEOutput Bool)}
    {r' : Option (OTOutput Bool)} {s' : OTState Bool}
    (hlocal : (inOTNoRecvMask κ {0}).handle (.inl (1, x)) () =
      (do
        let o ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool)) (1, q)
        return (f o, ())))
    (hfot : ((fot Bool).onInput 1 q).run s = pure (r', s')) :
    ((corruptRouter ({0} : Finset (Fin 2))
      (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})).handle (.inl (1, x))).run ((), s) =
      pure (f r', ((), s')) := by
  have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [corruptRouter_handle_inl_of_notMem _ _ h1n]
  dsimp only [compose, hybridWrap, Machine.comp, StateT.run]
  rw [hlocal]
  uc_norm [corruptRouter_handle_inl_of_notMem _ _ h1n]
  dsimp only [IdealFunctionality.toProtocol, corruptRouter, StateT.run]
  have hfot' : (fot Bool).onInput 1 q s = pure (r', s') := hfot
  uc_norm [hfot', PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.liftM_pure]

/-- Against `compose inOTNoRecvMask (fot Bool).toProtocol` with the dummy adversary at `C = {0}`,
`noRecvMaskSepEnv` returns `true` with probability `1`. -/
theorem eval_exec_noRecvMaskSepEnv_real (κ : ℕ) (z : List Bool) :
    (exec (compose inOTNoRecvMask (fot Bool).toProtocol) (dummyAdversary 2 _ _) {0}
      noRecvMaskSepEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  let R := corruptRouter ({0} : Finset (Fin 2)) (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})
  rw [Machine.eval_run_of_init_pure R (noRecvMaskSepEnv κ z) rfl]
  let s1 : R.State := ((), { senderMsgs := some ⟨true, false⟩ })
  let s2 : R.State := ((), { senderMsgs := some ⟨true, false⟩, receiverChoice := some false })
  let s3 : R.State := ((), ⟨some ⟨true, false⟩, some false, true, false⟩)
  have h1 : (R.handle (.inr (.inr (.inr (.inl (0, .send ⟨true, false⟩)))))).run
      ((), ({} : OTState Bool)) = pure (.inr (.inr (.inl none)), s1) :=
    noRecvMask_net_step κ (.inl (0, .send ⟨true, false⟩)) {} (r := .inl none) (s' := s1.2) rfl
  have h2 : (R.handle (.inl (1, .input false))).run s1 = pure (none, s2) :=
    noRecvMask_party1_step κ (.input false) s1.2 (q := .choose false) (f := fun _ => none)
      (r' := none) (s' := s2.2) rfl rfl
  have h3 : (R.handle (.inr (.inr (.inr (.inr .deliver))))).run s2 =
      pure (.inr (.inr (.inr .ack)), s3) :=
    noRecvMask_net_step κ (.inr .deliver) s2.2 (r := .inr .ack) (s' := s3.2) rfl
  have h4 : (R.handle (.inl (1, .query))).run s3 = pure (some (.output true), s3) :=
    noRecvMask_party1_step κ .query s3.2 (q := .query) (r' := some (.delivered true))
      (s' := s3.2) rfl (by simp [fot, OTState.receiverOutput, OTMessages.select, StateT.run, s3])
  dsimp only [noRecvMaskSepEnv]
  uc_norm [h1, h2, h3, h4]

private def receiverFalseInv (s : SFEState 2 Bool) : Prop :=
  s.inputs 1 = some false ∨ (s.inputs 1 = none ∧ s.delivered 1 = false)

private theorem receiverFalseInv_idealNet_step
    (q : RoutedNetQ 2 (SFEInput Bool) OTBackdoor) {s : functionality.State}
    {y : netSpec (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply) q × functionality.State}
    (hinv : receiverFalseInv s)
    (hy : y ∈ (idealNetOracle functionality ({0} : Finset (Fin 2)) q s).support) :
    receiverFalseInv y.2 := by
  have hpure {β : Type} {a b : β} {t t' : SFEState 2 Bool}
      (hy' : (b, t') ∈ (ProbComp.eval (pure (a, t))).support) (h : receiverFalseInv t) :
      receiverFalseInv t' := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
    exact hy'.2 ▸ h
  rcases q with ⟨i, x⟩ | bq
  · rw [idealNetOracle_inl] at hy
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hy
      obtain ⟨⟨r, s'⟩, hy', rfl⟩ := hy
      obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      cases x with
      | input a =>
        dsimp only [functionality, Gate.ideal, Gate.submit, fsfe, SFEState.input, StateT.run] at hy'
        split_ifs at hy' <;> refine hpure hy' ?_
        · simpa only [receiverFalseInv, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        · exact hinv
      | query => exact hpure hy' hinv
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy
      exact hy ▸ hinv
  · rw [idealNetOracle_inr, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨r, s'⟩, hy', rfl⟩ := hy
    cases bq with
    | query => exact hpure hy' hinv
    | deliver =>
      dsimp only [functionality, Gate.ideal, Gate.deliver, fsfe, SFEState.backdoor,
        StateT.run] at hy'
      simp only [bind_pure_comp, map_pure] at hy'
      split_ifs at hy' with hdel <;> refine hpure hy' ?_
      · exact hinv.elim Or.inl fun ⟨h1, _⟩ => absurd hdel (by simp [SFEState.allSubmitted, h1])
      · exact hinv
    | abort =>
      dsimp only [functionality, Gate.ideal, Gate.abort, fsfe, SFEState.backdoor, StateT.run] at hy'
      split_ifs at hy' <;> (try simp only [bind_pure_comp, map_pure] at hy') <;>
        exact hpure hy' hinv

private theorem receiverFalseInv_party1_false (s : SFEState 2 Bool) (hinv : receiverFalseInv s) :
    (∃ s', (functionality.onInput 1 (.input false)).run s = pure (none, s') ∧
      s'.inputs 1 = some false) ∧
    (∃ r, (functionality.onInput 1 .query).run s = pure (r, s) ∧ r ≠ some (.output true)) := by
  refine ⟨?_, _, rfl, ?_⟩
  · dsimp only [functionality, Gate.ideal, Gate.submit, fsfe, SFEState.input, StateT.run]
    split_ifs <;> refine ⟨_, rfl, ?_⟩
    · simp
    · rcases hinv with h1 | ⟨h1, _⟩ <;> simp_all
  · rcases hinv with h1 | ⟨_, h2⟩
    · simp only [SFEState.partyOutput, SFEState.eval?]
      split_ifs <;> simp [h1]
    · simp [SFEState.partyOutput, h2]

private theorem receiverFalseInv_adv_step
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (prog : NetQ) (sS : (S κ {0}).State) (s : functionality.State)
    {x : execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR (.inr prog) ×
      (execMachine functionality.toProtocol S κ {0}).State}
    (hinv : receiverFalseInv s)
    (hx : x ∈ (Machine.closeEval
      (((execMachine functionality.toProtocol S κ {0}).handle (.inr prog)).run
        (sS, s))).support) :
    receiverFalseInv x.2.2 := by
  have hx' := (closeEval_execMachine_ideal_inr functionality S κ {0} prog sS s) ▸ hx
  obtain ⟨⟨⟨r, sA'⟩, sP'⟩, hy, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx'
  have hinv' := ProbOracleComp.runWith_invariant (idealNetOracle functionality {0}) receiverFalseInv
    (fun q _ hs' _ _ hstep => receiverFalseInv_idealNet_step q hs' hstep)
    (((S κ {0}).handle prog).run sS) s hinv (r, sA') sP' hy
  exact hEq ▸ hinv'

/-- Against `ReceiverAnd.functionality` and **every** simulator `S` at `C = {0}`,
`noRecvMaskSepEnv` returns `true` with probability `0`. -/
theorem eval_exec_noRecvMaskSepEnv_ideal
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (z : List Bool) :
    (exec functionality.toProtocol S {0} noRecvMaskSepEnv κ z).eval = PMF.pure false := by
  let M := execMachine functionality.toProtocol S κ {0}
  have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.link (noRecvMaskSepEnv κ z)) = PMF.pure false
  dsimp only [Machine.link, noRecvMaskSepEnv]
  have hinit : M.init =
      (S κ {0}).init >>= fun sS => pure ((sS, ({} : SFEState 2 Bool)) : M.State) := rfl
  uc_norm [hinit]
  dsimp only [M]
  refine (PMF.bind_congr_on_support _ _ _ fun sS _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨_, sA1, sP1⟩ hx1 => ?_).trans (PMF.bind_const _ _)
  obtain ⟨s1', hs1', hs1_val⟩ :=
    (receiverFalseInv_party1_false sP1 (receiverFalseInv_adv_step S κ _ sS {} (Or.inr ⟨rfl, rfl⟩)
      hx1)).1
  have hstep1 : Machine.closeEval
      (((execMachine functionality.toProtocol S κ {0}).handle (.inl (1, .input false))).run
        ((sA1, sP1) : M.State)) = PMF.pure (none, ((sA1, s1') : M.State)) :=
    (closeEval_execMachine_ideal_inl functionality S κ {0} 1 (.input false) (sA1, sP1)).trans
      (by uc_norm [h1n, ↓reduceIte, hs1'])
  rw [hstep1]
  refine (PMF.pure_bind _ _).trans
    ((PMF.bind_congr_on_support _ _ _ fun ⟨_, sA2, sP2⟩ hx2 => ?_).trans (PMF.bind_const _ _))
  obtain ⟨r2, hr2, hr2_ne⟩ :=
    (receiverFalseInv_party1_false sP2 (receiverFalseInv_adv_step S κ _ sA1 s1' (Or.inl hs1_val)
      hx2)).2
  have hstep2 : Machine.closeEval
      (((execMachine functionality.toProtocol S κ {0}).handle (.inl (1, .query))).run
        ((sA2, sP2) : M.State)) = PMF.pure (r2, ((sA2, sP2) : M.State)) :=
    (closeEval_execMachine_ideal_inl functionality S κ {0} 1 .query (sA2, sP2)).trans
      (by uc_norm [h1n, ↓reduceIte, hr2])
  rw [hstep2]
  exact (PMF.pure_bind _ _).trans (by simp only [hr2_ne, decide_false])

/-- Exact concrete distinguishing advantage `1` separating `compose inOTNoRecvMask (fot Bool)` from
`ReceiverAnd.functionality` against every simulator `S` in `4` deterministic queries. -/
theorem advantage_noRecvMask_eq_one
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (z : List Bool) :
    advantage (compose inOTNoRecvMask (fot Bool).toProtocol) functionality.toProtocol
      (dummyAdversary 2 _ _) S {0} noRecvMaskSepEnv κ z = 1 := by
  rw [advantage, eval_exec_noRecvMaskSepEnv_real, eval_exec_noRecvMaskSepEnv_ideal]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Concrete impossibility: `compose inOTNoRecvMask (fot Bool).toProtocol` cannot concretely
realize `ReceiverAnd.functionality` with any error satisfying `ε 1 (Polynomial.C 4) κ < 1`. -/
theorem not_realizesWithin_inOTNoRecvMask (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hε : ε 1 (Polynomial.C 4) κ < 1) :
    ¬ RealizesWithin (compose inOTNoRecvMask (fot Bool).toProtocol) functionality g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  have h1 := hadv {0} noRecvMaskSepEnv (Polynomial.C 4) noRecvMaskSepEnv_polyBounded κ []
  rw [advantage_noRecvMask_eq_one] at h1
  exact absurd h1 (not_le_of_gt hε)

end Cslib.Crypto.Protocols.UC.ReceiverAnd
