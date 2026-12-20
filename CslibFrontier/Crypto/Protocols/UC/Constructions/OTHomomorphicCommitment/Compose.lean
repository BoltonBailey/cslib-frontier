/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Security
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# End-to-End Unconditional UC Realizations of `fHCom`, `fHCom2`, and `fHComAnd` from Bit OT

This module composes the unidirectional `fotFixedLen`-hybrid homomorphic commitment protocol
(`HCom.Realize`), party-swap symmetry (`PairEmbed`), two-session bidirectional routing
(`MultiSession`), the unconditional bit-OT-to-string-OT protocol (`StringOT.Realize`),
and the committed-AND protocol (`ComAnd.Security`) into end-to-end unconditional statistical
UC realizations in this library's call-bounded static-corruption port model:

1. **Both commitment directions from fixed-length string OT (arbitrary `cap : ℕ → ℕ`):**
   `realizes_hCom_of_fotFixedLen` realizes `fHCom sender cap` for either `sender : Fin 2` via
   `fHCom_embedPair_swap` (`(fHCom 0 cap).embedPair 1 0 _ = fHCom 1 cap`), and
   `realizes_hCom2_of_fotFixedLen` pairs both directions into `fHCom2 cap` via the stateless exact
   `0`-error wrapper `hCom2Hybrid`. Neither requires a polynomial bound on `cap`.
2. **Both commitment directions and `fHComAnd` from bidirectional 1-out-of-2 bit OT (polynomially
   bounded `cap`):**
   `realizes_hCom_of_fot`, `realizes_hCom2_of_fot`, and `realizes_hComAnd_of_fot` replace the
   dynamic `fotFixedLen (hComOTLen cap)` subroutines with `stringOTProtocol (hComOTLen cap)` (via
   `Realizes.composeDyn_trans`) and replace `fHCom2 (extCap cap)` inside `comAndHybrid cap` with
   `hCom2ProtocolOfFot (extCap cap)` (via `Realizes.compose_trans`).

## Model scope and OT directionality

* **Pairwise bidirectional bit OT (no unidirectional OT reversal):** Session `0` (`fHCom 0 cap`,
  committer `0` to verifier `1`) invokes `stringOTProtocol` over `fot Bool` (`0 → 1` bit OT),
  while session `1` (`fHCom 1 cap`, committer `1` to verifier `0`) invokes the party-swapped
  protocol `(hComProtocolOfFot 0 cap).embedPair 1 0 _`, which uses `(fot Bool).embedPair 1 0 _`
  (`1 → 0` bit OT). This matches pairwise bidirectional bit OT for `#1212` and does not claim
  unidirectional OT reversal.
* **Call-bounded statistical UC model and authenticated-channel wire guards:** All `Realizes`
  statements hold in this library's static-corruption, pull-based, call-bounded UC execution model
  (`Execution.lean`, `Composition.lean`, `DynamicMultiSession.lean`, `MultiSession.lean`) with zero
  computational assumptions; no PPT ITM claim is made. Outer network ports of `hComHybrid0`
  (and the composed `stringOTHybrid` / `comAndHybrid` layers) enforce authenticated-channel wire
  guards between honest parties as part of the UC hybrid model (the adversary observes and
  schedules all outer network traffic, but cannot forge messages from an honest party).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComProtocolOfFotFixedLen`: directional `fotFixedLen`-hybrid protocol
  realizing `fHCom sender cap` for `sender : Fin 2`.
* `Cslib.Crypto.Protocols.UC.hCom2Hybrid`: stateless 2-session `MultiHybridProtocol` routing
  `commit`/`openLin` of party `i` to session `i` and `queryCommit`/`queryOpen` to session `1 - i`.
* `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFotFixedLen`: bidirectional `fotFixedLen`-hybrid
  protocol realizing `fHCom2 cap`.
* `Cslib.Crypto.Protocols.UC.hComProtocolOfFot`: directional bit-OT-hybrid protocol realizing
  `fHCom sender cap`.
* `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFot`: bidirectional bit-OT-hybrid protocol realizing
  `fHCom2 cap`.
* `Cslib.Crypto.Protocols.UC.hComAndProtocolOfFot`: end-to-end bit-OT-hybrid protocol realizing
  `fHComAnd cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.fHCom_embedPair_swap`: party-swap identity
  `(fHCom 0 cap).embedPair 1 0 _ = fHCom 1 cap`.
* `Cslib.Crypto.Protocols.UC.realizes_hCom_of_fotFixedLen`: unconditional
  `Realizes (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap)`.
* `Cslib.Crypto.Protocols.UC.exists_dummy_hCom2_of_fHCom`,
  `Cslib.Crypto.Protocols.UC.realizesWithin_hCom2_of_fHCom`,
  `Cslib.Crypto.Protocols.UC.realizes_hCom2_of_fHCom`: exact `0`-error realization of `fHCom2 cap`
  from two directional `fHCom` sessions.
* `Cslib.Crypto.Protocols.UC.realizes_hCom2_of_fotFixedLen`: unconditional
  `Realizes (hCom2ProtocolOfFotFixedLen cap) (fHCom2 cap)`.
* `Cslib.Crypto.Protocols.UC.realizes_hCom_of_fot`: unconditional
  `Realizes (hComProtocolOfFot sender cap) (fHCom sender cap)` for `PolynomiallyBounded cap`.
* `Cslib.Crypto.Protocols.UC.realizes_hCom2_of_fot`: unconditional
  `Realizes (hCom2ProtocolOfFot cap) (fHCom2 cap)` for `PolynomiallyBounded cap`.
* `Cslib.Crypto.Protocols.UC.realizes_hComAnd_of_fot`: unconditional
  `Realizes (hComAndProtocolOfFot cap) (fHComAnd cap)` for `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC realization, dummy adversary,
  and single- and multi-session composition in this library's call-bounded static-corruption model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  commitment security.
* [G. Brassard, C. Crépeau, J.-M. Robert, *All-or-Nothing Disclosure of
  Secrets*][BrassardCrepeauRobert1987] and [C. Crépeau, *Equivalence between Two Flavours of
  Oblivious Transfers*][Crepeau1988]: unconditional bit-OT to string-OT reductions composed here.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Crypto.Protocols.UC.HCom
open scoped NNReal

/-! ### Party-swap symmetry for `fHCom` and `fotFixedLen`-hybrid directional realization -/

/-- Swapping the two party roles `(0, 1) ↦ (1, 0)` in `fHCom 0 cap` yields `fHCom 1 cap`
definitionally on every state and transition. -/
theorem fHCom_embedPair_swap (cap : ℕ → ℕ) :
    (fHCom 0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide) = fHCom 1 cap := by
  dsimp only [fHCom, IdealFunctionality.embedPair]
  congr 1
  funext i x
  fin_cases i <;> rfl

/-- Directional `fotFixedLen (hComOTLen cap)`-hybrid protocol realizing `fHCom sender cap`:
session `0` runs `hComProtocol0 cap` directly and session `1` runs its party-swapped lifting
`(hComProtocol0 cap).embedPair 1 0 _`. -/
@[expose] def hComProtocolOfFotFixedLen (sender : Fin 2) (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :=
  match sender with
  | 0 => hComProtocol0 cap
  | 1 => (hComProtocol0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)

/-- Capacity-independent call budget `8 * X + 2` for `hComProtocolOfFotFixedLen sender cap`. -/
theorem hComProtocolOfFotFixedLen_polyBounded (sender : Fin 2) (cap : ℕ → ℕ) :
    (hComProtocolOfFotFixedLen sender cap).PolyBounded (8 * Polynomial.X + 2) := by
  fin_cases sender
  · exact hComProtocol0_polyBounded cap
  · exact (hComProtocol0_polyBounded cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)

/-- Unconditional UC realization of `fHCom sender cap` for either `sender : Fin 2` in the
dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid model with authenticated-channel wire guards on
the outer network port (no polynomial bound on `cap` needed). -/
theorem realizes_hCom_of_fotFixedLen (sender : Fin 2) (cap : ℕ → ℕ) :
    Realizes (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap) := by
  fin_cases sender
  · exact realizes_hCom0_of_fotFixedLen cap
  · exact (fHCom_embedPair_swap cap) ▸ (realizes_hCom0_of_fotFixedLen cap).embedPair (by decide)

/-! ### Bidirectional `fHCom2` wrapper from two directional `fHCom` sessions -/

/-- Stateless 2-session `MultiHybridProtocol` implementing `fHCom2` from two directional `fHCom`
sessions: party `i`'s sender commands (`commit`, `openLin`) are routed to session `i`, and its
receiver polls (`queryCommit`, `queryOpen`) are routed to session `1 - i`. -/
@[expose] def hCom2Hybrid :
    MultiHybridProtocol 2 2 HComInput HComOutput Empty Empty HComInput HComOutput :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, x) => StateT.lift <|
            match x with
            | .commit _ _ | .openLin _ =>
              ProbOracleComp.query (spec := multiPartySpec 2 2 HComInput HComOutput) ⟨i, i, x⟩
            | .queryCommit _ | .queryOpen _ =>
              ProbOracleComp.query (spec := multiPartySpec 2 2 HComInput HComOutput) ⟨1 - i, i, x⟩
        | .inr e => Empty.elim e }

/-- `hCom2Hybrid` makes at most `1` subroutine call per activation. -/
theorem hCom2Hybrid_polyBounded : hCom2Hybrid.PolyBounded 1 := by
  intro κ C
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | e
  · cases x <;>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact Empty.elim e

private def hComInputIsSender : HComInput → Bool
  | .commit _ _ | .openLin _ => true
  | .queryCommit _ | .queryOpen _ => false

/-- Exact `0`-error stateless simulator reducing `composeFamily hCom2Hybrid (fHCom · cap)` to
`fHCom2 cap`. -/
private def hCom2Sim :
    Adversary 2
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))
      (RoutedNetQ 2 HComInput HCom2Backdoor)
      (RoutedNetR HComOutput (Option HComOutput)) :=
  fun _ C =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure (.inl none)
        | .inr (.outer e) => Empty.elim e
        | .inr (.sub s (.inl (i, x))) => fun _ =>
          if i ∈ C ∧ ((s = i ∧ hComInputIsSender x = true) ∨
              (s ≠ i ∧ hComInputIsSender x = false)) then do
            let r ← ProbOracleComp.query
              (spec := netSpec (RoutedNetQ 2 HComInput HCom2Backdoor)
                (RoutedNetR HComOutput (Option HComOutput)))
              (.inl (i, x))
            match r with
            | .inl out => return (.inr (.inr (.inl out)), ())
            | .inr _ => return (.inr (.inr (.inl none)), ())
          else return (.inr (.inr (.inl none)), ())
        | .inr (.sub s (.inr bq)) => fun _ => do
          let r ← ProbOracleComp.query
            (spec := netSpec (RoutedNetQ 2 HComInput HCom2Backdoor)
              (RoutedNetR HComOutput (Option HComOutput)))
            (.inr ⟨s, bq⟩)
          match r with
          | .inr out => return (.inr (.inr (.inr out)), ())
          | .inl _ => return (.inr (.inr (.inr none)), ()) }

private theorem hCom2Sim_isBounded : ∀ κ C, (hCom2Sim κ C).IsBounded 1 := fun _ _ =>
  ⟨.pure _ _, fun q _ => by
    rcases q with _ | e | ⟨_, ⟨_, _⟩ | _⟩
    · exact .pure _ _
    · exact e.elim
    · dsimp only [hCom2Sim, StateT.run]
      split_ifs
      · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun r => by
          cases r <;> exact .pure _ _
      · exact .pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun r => by
        cases r <;> exact .pure _ _⟩

private theorem closeEval_hCom2_handle_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComInput)
    (bank : (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State) :
    let s : Fin 2 := if hComInputIsSender x then i else 1 - i
    let res := if i ∈ C then (none, bank s) else HComState.stepInput s i x (bank s)
    Machine.closeEval
        (((composeFamily hCom2Hybrid (fun s => (fHCom s cap).toProtocol) κ C).handle
          (.inl (i, x))).run ((), bank)) =
      PMF.pure (res.1, ((), Function.update bank s res.2)) := by
  have hsub (s : Fin 2) :
      Machine.closeEval (((corruptRouter C ((fHCom s cap).toProtocol κ C)).handle
          (.inl (i, x))).run (bank s)) =
        PMF.pure (if i ∈ C then (none, bank s) else HComState.stepInput s i x (bank s)) := by
    by_cases hi : i ∈ C <;>
      uc_norm! [hi, corruptRouter_handle_inl_of_mem, corruptRouter_handle_inl_of_notMem,
        IdealFunctionality.toProtocol, fHCom]
  uc_norm! [Machine.closeEval_comp_handle, multiHybridWrap_handle_inl]
  cases x <;> (
    dsimp only [hCom2Hybrid, hComInputIsSender, ↓reduceIte, StateT.lift, StateT.run,
      map_eq_bind_pure_comp]
    uc_norm! [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure C _ ⟨_, i, _⟩ bank _ _ _
      (hsub _), liftMultiParty_pure])

private theorem closeEval_hCom2_subNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : Fin 2) (rq : RoutedNetQ 2 HComInput HComBackdoor)
    (bank : (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State)
    {r : RoutedNetR HComOutput (Option HComOutput)}
    {st' : (corruptRouter C ((fHCom s cap).toProtocol κ C)).State}
    (hs : Machine.closeEval (((corruptRouter C ((fHCom s cap).toProtocol κ C)).handle
        (.inr rq)).run (bank s)) = PMF.pure (r, st')) :
    Machine.closeEval (((corruptRouter C
        (composeFamily hCom2Hybrid (fun s => (fHCom s cap).toProtocol) κ C)).handle
      (.inr (.inr (.sub s rq)))).run ((), bank)) =
      PMF.pure (.inr (.inr r), ((), Function.update bank s st')) := by
  uc_norm! [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle,
    multiHybridWrap_handle_inr_sub, SSP.parFinDep_handle, hs]

private theorem eval_exec_hCom2_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
        (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom2 cap).toProtocol hCom2Sim C Z κ z).eval := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  let P := composeFamily hCom2Hybrid (fun s => (fHCom s cap).toProtocol) κ C
  let M₁ := corruptRouter C P
  let M₂ := execMachine (fHCom2 cap).toProtocol hCom2Sim κ C
  let μ : M₂.State → PMF M₁.State := fun s => PMF.pure ((), s.2.bank)
  refine Machine.eval_run_eq_of_kernel M₁ M₂ (fun _ => True) μ ?_
    (fun _ _ _ _ _ => trivial) (by
      change (ProbComp.eval ((OracleComp.pi fun _ : Fin 2 =>
          (pure { cap := cap κ } : ProbComp HComState)) >>=
          fun sP => (pure () : ProbComp Unit) >>= fun sA => pure (sA, sP))) =
        (ProbComp.eval ((pure (HCom2State.init (cap κ)) : ProbComp HCom2State) >>=
          fun sP => (pure () : ProbComp Unit) >>= fun sA => pure (sA, sP))).bind μ
      uc_norm! [μ, ProbComp.eval_pi_pure])
    (fun _ _ => trivial) (Z κ z)
  rintro q ⟨⟨⟩, (sF : (fHCom2 cap).State)⟩ _
  uc_norm! [μ]
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | e | ⟨s, rq⟩
  · by_cases hi : i ∈ C
    · uc_norm! [M₁, M₂, corruptRouter_handle_inl_of_mem C P hi,
        closeEval_execMachine_ideal_inl_of_mem (fHCom2 cap) hCom2Sim κ hi]
    · dsimp only [M₁]
      rw [corruptRouter_handle_inl_of_notMem C P hi x]
      refine (closeEval_hCom2_handle_inl cap κ C i x sF.bank).trans ?_
      uc_norm! [M₂, closeEval_execMachine_ideal_inl_of_notMem (fHCom2 cap) hCom2Sim κ hi, hi]
      cases x <;> rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        uc_norm! [fHCom2, StateT.run, HCom2State.stepInput, HComState.stepInput,
          HComState.stepReceiver, hComInputIsSender, hi, Fin.reduceSub, Fin.reduceEq,
          Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  · by_cases hi : i ∈ C
    · uc_norm! [M₁, M₂, P, closeEval_corruptRouter_inr_inl_mem C P hi,
        closeEval_hCom2_handle_inl cap κ C i x sF.bank,
        closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C, hCom2Sim,
        ProbOracleComp.runWith_pure, hi, Function.update_eq_self]
    · uc_norm! [M₁, M₂, closeEval_corruptRouter_inr_inl_notMem C P hi,
        closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C, hCom2Sim,
        ProbOracleComp.runWith_pure]
  · exact e.elim
  · rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · uc_norm! [M₁, M₂, P, closeEval_hCom2_subNet cap κ C s (.inl (i, x)) sF.bank
            (r := .inl ((sF.bank s).stepInput s i x).1) (st' := ((sF.bank s).stepInput s i x).2)
            ((closeEval_corruptRouter_inr_inl_mem C ((fHCom s cap).toProtocol κ C) hi x
              (sF.bank s)).trans (by uc_norm [IdealFunctionality.toProtocol, fHCom, StateT.run])),
          closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C]
        cases x <;> rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (
          simp only [hCom2Sim, hComInputIsSender, StateT.run, hi, and_true, and_false,
            or_false, false_or, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, idealNetOracle_inl, pmf_norm]
          uc_norm! [fHCom2, StateT.run, HCom2State.stepInput, HComState.stepInput,
            HComState.stepSender, HComState.stepReceiver, Fin.reduceSub, Fin.reduceEq, ↓reduceIte,
            Function.update_eq_self])
      · uc_norm! [M₁, M₂, P, closeEval_hCom2_subNet cap κ C s (.inl (i, x)) sF.bank
            (closeEval_corruptRouter_inr_inl_notMem C ((fHCom s cap).toProtocol κ C) hi x _),
          closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C, Function.update_eq_self]
        uc_norm [hCom2Sim, StateT.run, hi, false_and, ↓reduceIte, ProbOracleComp.runWith_pure]
    · uc_norm! [M₁, M₂, P, closeEval_hCom2_subNet cap κ C s (.inr bq) sF.bank
          (r := .inr ((sF.bank s).stepBackdoor bq).1) (st' := ((sF.bank s).stepBackdoor bq).2)
          ((closeEval_corruptRouter_inr_inr C ((fHCom s cap).toProtocol κ C) bq
            (sF.bank s)).trans (by uc_norm [IdealFunctionality.toProtocol, fHCom, StateT.run])),
        closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C]
      simp only [hCom2Sim, StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, idealNetOracle_inr, pmf_norm]
      uc_norm [fHCom2, StateT.run]

/-- Exact dummy-adversary realization of `fHCom2 cap` from `fHCom 0 cap` and `fHCom 1 cap` with
simulator call budget `1` and zero distinguishing advantage against arbitrary environments. -/
theorem exists_dummy_hCom2_of_fHCom (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded 1) ∧
      ∀ C Z κ z, advantage (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
        (fHCom2 cap).toProtocol (dummyAdversary 2 _ _) S_D C Z κ z = 0 :=
  ⟨hCom2Sim, hCom2Sim_isBounded, fun C Z κ z => by
    unfold advantage
    rw [eval_exec_hCom2_dummy_eq cap C Z κ z, Game.advantage_self]⟩

/-- Concrete exact `0`-error UC realization of `fHCom2 cap` from two directional `fHCom` sessions
via `hCom2Hybrid`. -/
theorem realizesWithin_hCom2_of_fHCom (cap : ℕ → ℕ) :
    RealizesWithin (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol) (fHCom2 cap)
      (compSimPoly 1) (fun _ _ _ => 0) := by
  obtain ⟨S_D, hSD, hadv⟩ := exists_dummy_hCom2_of_fHCom cap
  exact EmulatesDummyWithin.emulatesWithin
    ⟨S_D, fun κ C => by simpa using hSD κ C, fun C Z _ _ κ z => le_of_eq (hadv C Z κ z)⟩

/-- Unconditional asymptotic UC realization of `fHCom2 cap` from two directional `fHCom`
sessions. -/
theorem realizes_hCom2_of_fHCom (cap : ℕ → ℕ) :
    Realizes (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol) (fHCom2 cap) :=
  (realizesWithin_hCom2_of_fHCom cap).emulates fun _ _ => Crypto.negligible_zero

/-! ### Bidirectional `fotFixedLen`-hybrid realization of `fHCom2` -/

/-- Bidirectional `fotFixedLen (hComOTLen cap)`-hybrid protocol realizing `fHCom2 cap`. -/
abbrev hCom2ProtocolOfFotFixedLen (cap : ℕ → ℕ) :=
  composeFamily hCom2Hybrid fun s => hComProtocolOfFotFixedLen s cap

/-- Capacity-independent call budget `48 * X + 14` for `hCom2ProtocolOfFotFixedLen cap`. -/
theorem hCom2ProtocolOfFotFixedLen_polyBounded (cap : ℕ → ℕ) :
    (hCom2ProtocolOfFotFixedLen cap).PolyBounded (48 * Polynomial.X + 14) :=
  (composeFamily_polyBounded hCom2Hybrid_polyBounded
    (fun s => hComProtocolOfFotFixedLen_polyBounded s cap)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      omega

/-- Unconditional UC realization of `fHCom2 cap` in the dynamic-SID `fotFixedLen (hComOTLen cap)`
hybrid model with authenticated-channel wire guards on the outer network ports (no polynomial bound
on `cap` needed). -/
theorem realizes_hCom2_of_fotFixedLen (cap : ℕ → ℕ) :
    Realizes (hCom2ProtocolOfFotFixedLen cap) (fHCom2 cap) :=
  Emulates.trans
    (Emulates.composeFamily hCom2Hybrid_polyBounded
      (fun s => hComProtocolOfFotFixedLen_polyBounded s cap)
      (fun s => fHCom_polyBounded s cap)
      (fun s => realizes_hCom_of_fotFixedLen s cap))
    (realizes_hCom2_of_fHCom cap)

/-! ### End-to-end realizations of `fHCom`, `fHCom2`, and `fHComAnd` from bit OT -/

/-- Directional bit-OT-hybrid protocol realizing `fHCom sender cap`: session `0` composes
`hComHybrid0 cap` with `stringOTProtocol (hComOTLen cap)` over `fot Bool` (`0 → 1`), and session
`1` runs its party-swapped lifting `(·).embedPair 1 0 _` over `(fot Bool).embedPair 1 0 _`
(`1 → 0`). -/
@[expose] def hComProtocolOfFot (sender : Fin 2) (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput
      (DynNetQ ℕ HComNetQ
        (RoutedNetQ 2 (OTInput (List Bool))
          (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))))
      (HComNetR ⊕ RoutedNetR (OTOutput (List Bool))
        (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)) :=
  match sender with
  | 0 => composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))
  | 1 => (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).embedPair
      (1 : Fin 2) (0 : Fin 2) (by decide)

/-- Polynomial call-budget bound for `hComProtocolOfFot sender cap` when `cap κ ≤ pCap.eval κ`. -/
theorem hComProtocolOfFot_polyBounded (sender : Fin 2) {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    (hComProtocolOfFot sender cap).PolyBounded
      ((8 * Polynomial.X + 3) * (16 * pCap + 22 * Polynomial.X + 13)) := by
  have h0 : (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).PolyBounded
      ((8 * Polynomial.X + 3) * (16 * pCap + 22 * Polynomial.X + 13)) :=
    (composeDyn_polyBounded (hComHybrid0_polyBounded cap)
      (stringOTProtocol_polyBounded (pLen := pCap + Polynomial.X) fun κ => by
        simpa [hComOTLen] using Nat.add_le_add_right (hcap κ) κ)).mono fun κ => by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X, Polynomial.eval_one]
          nlinarith
  fin_cases sender
  · exact h0
  · exact h0.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)

/-- Unconditional UC realization of `fHCom sender cap` from 1-out-of-2 bit OT (`fot Bool` for
`sender = 0` and `(fot Bool).embedPair 1 0 _` for `sender = 1`), with authenticated-channel wire
guards on the outer network ports, whenever `cap` is polynomially bounded. -/
theorem realizes_hCom_of_fot (sender : Fin 2) {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hComProtocolOfFot sender cap) (fHCom sender cap) := by
  obtain ⟨pCap, hpCap⟩ := hcap.exists_polynomial_le
  have h0 : Realizes (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
      (fHCom 0 cap) :=
    Realizes.composeDyn_trans (hComHybrid0_polyBounded cap)
      (stringOTProtocol_polyBounded (pLen := pCap + Polynomial.X) fun κ => by
        simpa [hComOTLen] using Nat.add_le_add_right (hpCap κ).2 κ)
      (fotFixedLen_polyBounded (hComOTLen cap)) (realizes_stringOT (hComOTLen cap))
      (realizes_hCom0_of_fotFixedLen cap)
  fin_cases sender
  · exact h0
  · exact (fHCom_embedPair_swap cap) ▸ h0.embedPair (by decide)

/-- Bidirectional bit-OT-hybrid protocol realizing `fHCom2 cap`, pairing both directional
bit-OT-hybrid commitment protocols behind `hCom2Hybrid`. -/
abbrev hCom2ProtocolOfFot (cap : ℕ → ℕ) :=
  composeFamily hCom2Hybrid fun s => hComProtocolOfFot s cap

/-- Polynomial call-budget bound for `hCom2ProtocolOfFot cap` when `cap κ ≤ pCap.eval κ`. -/
theorem hCom2ProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    (hCom2ProtocolOfFot cap).PolyBounded
      (6 * ((8 * Polynomial.X + 3) * (16 * pCap + 22 * Polynomial.X + 13)) + 2) :=
  (composeFamily_polyBounded hCom2Hybrid_polyBounded
    (fun s => hComProtocolOfFot_polyBounded s hcap)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      nlinarith

/-- Unconditional UC realization of `fHCom2 cap` from bidirectional 1-out-of-2 bit OT (`fot Bool`
and `(fot Bool).embedPair 1 0 _`), with authenticated-channel wire guards on the outer network
ports, whenever `cap` is polynomially bounded. -/
theorem realizes_hCom2_of_fot {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hCom2ProtocolOfFot cap) (fHCom2 cap) := by
  obtain ⟨pCap, hpCap⟩ := hcap.exists_polynomial_le
  exact Emulates.trans
    (Emulates.composeFamily hCom2Hybrid_polyBounded
      (fun s => hComProtocolOfFot_polyBounded s fun κ => (hpCap κ).2)
      (fun s => fHCom_polyBounded s cap)
      (fun s => realizes_hCom_of_fot s hcap))
    (realizes_hCom2_of_fHCom cap)

/-- End-to-end bit-OT-hybrid protocol realizing `fHComAnd cap` by instantiating `comAndHybrid cap`'s
`fHCom2 (extCap cap)` subroutine with `hCom2ProtocolOfFot (extCap cap)`. -/
abbrev hComAndProtocolOfFot (cap : ℕ → ℕ) :=
  compose (comAndHybrid cap) (hCom2ProtocolOfFot (extCap cap))

/-- Polynomial call-budget bound for `hComAndProtocolOfFot cap` when `cap κ ≤ pCap.eval κ`. -/
theorem hComAndProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    let pHCom2 :=
      6 * ((8 * Polynomial.X + 3) * (16 * ((2 * Polynomial.X + 1) * pCap) + 22 * Polynomial.X + 13))
        + 2
    (hComAndProtocolOfFot cap).PolyBounded ((3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2) :=
  (compose_polyBounded (comAndHybrid_polyBounded cap)
    (hCom2ProtocolOfFot_polyBounded (pCap := (2 * Polynomial.X + 1) * pCap) fun κ => by
      simp only [extCap, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      nlinarith [hcap κ])).mono fun κ => by
        simp

/-- Unconditional UC realization of `fHComAnd cap` (bidirectional XOR-homomorphic bit commitment
with committed-AND proofs) from bidirectional 1-out-of-2 bit OT (`fot Bool` and
`(fot Bool).embedPair 1 0 _`), with authenticated-channel wire guards on the outer network ports,
whenever `cap` is polynomially bounded, with zero computational assumptions. -/
theorem realizes_hComAnd_of_fot {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hComAndProtocolOfFot cap) (fHComAnd cap) :=
  Realizes.compose_trans (comAndHybrid_polyBounded cap)
    (realizes_hCom2_of_fot (by
      unfold extCap
      fun_prop))
    (realizes_comAnd hcap)

/-! ### Checked boundary and instantiation witnesses -/

/-- Swapping parties maps `fHCom 0`'s sender/receiver roles to `fHCom 1`. -/
private example :
    ((fHCom 0 (fun _ => 2)).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)).onInput
        1 (.commit 0 true) =
      (fHCom 1 (fun _ => 2)).onInput 1 (.commit 0 true) :=
  rfl

/-- Concrete instantiation of the end-to-end bit-OT realizations at capacity `fun κ => κ + 4`. -/
private example :
    Realizes (hComProtocolOfFot 1 (fun κ => κ + 4)) (fHCom 1 (fun κ => κ + 4)) ∧
    Realizes (hCom2ProtocolOfFot (fun κ => κ + 4)) (fHCom2 (fun κ => κ + 4)) ∧
    Realizes (hComAndProtocolOfFot (fun κ => κ + 4)) (fHComAnd (fun κ => κ + 4)) := by
  have hpb : PolynomiallyBounded (fun κ => κ + 4) := by fun_prop
  exact ⟨realizes_hCom_of_fot 1 hpb, realizes_hCom2_of_fot hpb, realizes_hComAnd_of_fot hpb⟩

end Cslib.Crypto.Protocols.UC
