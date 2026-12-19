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
  · change Realizes ((hComProtocol0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (fHCom 1 cap)
    rw [← fHCom_embedPair_swap cap]
    exact (realizes_hCom0_of_fotFixedLen cap).embedPair (by decide)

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

private theorem hCom2Sim_isBounded : ∀ κ C, (hCom2Sim κ C).IsBounded 1 := fun _ _ => by
  refine ⟨.pure _ _, fun q _ => ?_⟩
  rcases q with _ | e | ⟨_, ⟨_, _⟩ | _⟩
  · exact .pure _ _
  · exact Empty.elim e
  · dsimp only [hCom2Sim, StateT.run]
    split_ifs
    · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => by
        cases r <;> exact .pure _ _).mono (by omega)
    · exact .pure _ _
  · dsimp only [hCom2Sim, StateT.run]
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono (by omega)

private theorem hCom2_runCall (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : SubSessionCall 2 2 HComInput)
    (bank : (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State)
    {r : Option HComOutput}
    {st' : (corruptRouter C ((fHCom c.session cap).toProtocol κ C)).State}
    (hs : Machine.closeEval (((corruptRouter C ((fHCom c.session cap).toProtocol κ C)).handle
        (.inl (c.party, c.input))).run (bank c.session)) = PMF.pure (r, st')) :
    Machine.closeEval ((sessionRouter C (fun s => (fHCom s cap).toProtocol κ C)).runFrom
        (liftMultiParty (NQ := RoutedNetQ 2 HComInput HComBackdoor)
          (NR := RoutedNetR HComOutput (Option HComOutput))
          ((StateT.lift (ProbOracleComp.query
            (spec := multiPartySpec 2 2 HComInput HComOutput) c)).run ())) bank) =
      PMF.pure ((r, ()), Function.update bank c.session st') := by
  have hlift : (StateT.lift (ProbOracleComp.query
        (spec := multiPartySpec 2 2 HComInput HComOutput) c)).run () =
      (ProbOracleComp.query (spec := multiPartySpec 2 2 HComInput HComOutput) c >>=
        fun r => pure (r, ())) := by
    simp [StateT.lift, StateT.run, map_eq_bind_pure_comp]
  rw [hlift]
  refine (closeEval_runFrom_sessionRouter_liftMultiParty_query_pure C
    (fun s => (fHCom s cap).toProtocol κ C) c bank r st' _ hs).trans ?_
  rw [liftMultiParty_pure]
  exact Machine.closeEval_pure _

private theorem closeEval_hCom2_handle_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComInput)
    (bank : (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State) :
    let s : Fin 2 := if hComInputIsSender x then i else 1 - i
    let res := if i ∈ C then (none, bank s) else HComState.stepInput s i x (bank s)
    Machine.closeEval
        (((composeFamily hCom2Hybrid (fun s => (fHCom s cap).toProtocol) κ C).handle
          (.inl (i, x))).run ((), bank)) =
      PMF.pure (res.1, ((), Function.update bank s res.2)) := by
  have hsub {s : Fin 2} (st : HComState) :
      Machine.closeEval (((corruptRouter C ((fHCom s cap).toProtocol κ C)).handle
          (.inl (i, x))).run st) =
        PMF.pure (if i ∈ C then (none, st) else HComState.stepInput s i x st) := by
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi]
      exact (congrArg (fun p => Machine.closeEval (p.run st))
        (corruptRouter_handle_inl_of_mem C ((fHCom s cap).toProtocol κ C) hi x)).trans
        (Machine.closeEval_pure _)
    · rw [ite_eq_right hi]
      exact (congrArg (fun p => Machine.closeEval (p.run st))
        (corruptRouter_handle_inl_of_notMem C ((fHCom s cap).toProtocol κ C) hi x)).trans
        ((Machine.closeEval_sample _).trans (ProbComp.eval_pure _))
  let s : Fin 2 := if hComInputIsSender x then i else 1 - i
  let res := if i ∈ C then (none, bank s) else HComState.stepInput s i x (bank s)
  let u₁ : (multiHybridWrap (NQ := RoutedNetQ 2 HComInput HComBackdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput)) (hCom2Hybrid κ C)).State := ()
  refine (Machine.closeEval_comp_handle (multiHybridWrap (hCom2Hybrid κ C))
    (sessionRouter C fun s => (fHCom s cap).toProtocol κ C) (.inl (i, x)) u₁ bank).trans ?_
  refine (congrArg (PMF.map _) ?_).trans
    (PMF.pure_map _ ((res.1, u₁), Function.update bank s res.2))
  refine (congrArg (fun p => Machine.closeEval
      ((sessionRouter C fun s => (fHCom s cap).toProtocol κ C).runFrom p bank))
    (multiHybridWrap_handle_inl (hCom2Hybrid κ C) (i, x) u₁)).trans ?_
  cases x <;> (
    dsimp only [hCom2Hybrid, hComInputIsSender, ↓reduceIte, s, res]
    exact hCom2_runCall cap κ C _ _ (hsub _))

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
  let P := composeFamily hCom2Hybrid (fun s => (fHCom s cap).toProtocol) κ C
  let u₁ : (multiHybridWrap (NQ := RoutedNetQ 2 HComInput HComBackdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput)) (hCom2Hybrid κ C)).State := ()
  refine (closeEval_corruptRouter_inr_inr C P (.sub s rq) (u₁, bank)).trans ?_
  refine (congrArg (PMF.map _) ?_).trans
    (PMF.pure_map _ (Sum.inr r, u₁, Function.update bank s st'))
  refine (Machine.closeEval_comp_handle (multiHybridWrap (hCom2Hybrid κ C))
    (sessionRouter C fun s => (fHCom s cap).toProtocol κ C) (.inr (.sub s rq)) u₁ bank).trans ?_
  refine (congrArg (PMF.map _) ?_).trans
    (PMF.pure_map _ ((Sum.inr r, u₁), Function.update bank s st'))
  refine (congrArg (fun p => Machine.closeEval
      ((sessionRouter C fun s => (fHCom s cap).toProtocol κ C).runFrom p bank))
    (multiHybridWrap_handle_inr_sub (hCom2Hybrid κ C) s rq u₁)).trans ?_
  refine (congrArg Machine.closeEval ((Machine.runFrom_map _ _ _ _).trans
    (congrArg (Functor.map _) (Machine.runFrom_query _ _ _)))).trans ?_
  refine (Machine.closeEval_map _ _).trans ?_
  refine (congrArg (PMF.map _) ((congrArg Machine.closeEval (SSP.parFinDep_handle
    (fun s => corruptRouter C ((fHCom s cap).toProtocol κ C)) s (.inr rq) bank)).trans
    ((Machine.closeEval_map _ _).trans ((congrArg (PMF.map _) hs).trans
      (PMF.pure_map _ _))))).trans (PMF.pure_map _ _)

private theorem closeEval_hCom2_ideal_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
    (sF : (fHCom2 cap).State)
    {r : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))}
    {sF' : (fHCom2 cap).State}
    (hr : ProbOracleComp.runWith (idealNetOracle (fHCom2 cap) C)
        (((hCom2Sim κ C).handle q).run ()) sF = PMF.pure ((r, ()), sF')) :
    Machine.closeEval
        (((execMachine (fHCom2 cap).toProtocol hCom2Sim κ C).handle (.inr q)).run ((), sF)) =
      PMF.pure (r, ((), sF')) :=
  (closeEval_execMachine_ideal_inr (fHCom2 cap) hCom2Sim κ C q () sF).trans
    ((congrArg (PMF.map _) hr).trans (PMF.pure_map _ _))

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
  let mkBank : (fHCom2 cap).State →
      (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State := HCom2State.bank
  let μ : M₂.State → PMF M₁.State := fun s => PMF.pure ((), mkBank s.2)
  have hinit : M₁.init.eval = M₂.init.eval.bind μ := by
    change ProbComp.eval ((OracleComp.pi fun _ : Fin 2 =>
        (pure { cap := cap κ } : ProbComp HComState)) >>=
        fun sP => (pure () : ProbComp Unit) >>= fun sA => pure (sA, sP)) =
      (ProbComp.eval ((pure (HCom2State.init (cap κ)) : ProbComp HCom2State) >>=
        fun sP => (pure () : ProbComp Unit) >>= fun sA => pure (sA, sP))).bind μ
    simp only [ProbComp.eval_bind, ProbComp.eval_pi_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact (PMF.pure_bind ((), HCom2State.init (cap κ)) μ).symm
  refine Machine.eval_run_eq_of_kernel M₁ M₂ (fun _ => True) μ ?_
    (fun _ _ _ _ _ => trivial) hinit (fun _ _ => trivial) (Z κ z)
  rintro q ⟨⟨⟩, (sF : (fHCom2 cap).State)⟩ _
  let st₁ : M₁.State := ((), mkBank sF)
  have hstep {α : Type} {lhs : PMF (α × M₁.State)} {rhs : PMF (α × M₂.State)} {a : α}
      {bank' : (sessionRouter C fun s => (fHCom s cap).toProtocol κ C).State}
      {sF' : (fHCom2 cap).State} (hL : lhs = PMF.pure (a, ((), bank')))
      (hR : rhs = PMF.pure (a, ((), sF'))) (hb : bank' = mkBank sF') :
      lhs = rhs.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
    rw [hL, hR, hb]
    exact ((PMF.pure_bind (a, ((), sF'))
      (fun y : α × M₂.State => PMF.map (fun s₁ => (y.1, s₁)) (μ y.2))).trans
      (PMF.pure_map _ _)).symm
  refine (PMF.pure_bind st₁ _).trans ?_
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | e | ⟨s, rq⟩
  · by_cases hi : i ∈ C
    · exact hstep
        ((congrArg (fun p => Machine.closeEval (p.run st₁))
          (corruptRouter_handle_inl_of_mem C P hi x)).trans (Machine.closeEval_pure _))
        (closeEval_execMachine_ideal_inl_of_mem (fHCom2 cap) hCom2Sim κ hi x ((), sF)) rfl
    · have hL := (congrArg (fun p => Machine.closeEval (p.run st₁))
        (corruptRouter_handle_inl_of_notMem C P hi x)).trans
        (closeEval_hCom2_handle_inl cap κ C i x (mkBank sF))
      simp only [hi, ↓reduceIte] at hL
      exact hstep (sF' := (HCom2State.stepInput i x sF).2) hL
        ((closeEval_execMachine_ideal_inl_of_notMem (fHCom2 cap) hCom2Sim κ hi x ((), sF)).trans
          (by
            uc_norm [fHCom2, StateT.run]
            cases x <;> fin_cases i <;> rfl))
        (by cases x <;> fin_cases i <;> first | rfl | exact Function.update_eq_self _ _)
  · exact hstep (sF' := sF) (by
        by_cases hi : i ∈ C
        · refine ((closeEval_corruptRouter_inr_inl_mem C P hi x st₁).trans
            (congrArg (PMF.map _) (closeEval_hCom2_handle_inl cap κ C i x (mkBank sF)))).trans ?_
          simp only [hi, ↓reduceIte]
          exact (PMF.pure_map _ _).trans
            (congrArg (fun b => PMF.pure (Sum.inl none, (), b)) (Function.update_eq_self _ _))
        · exact closeEval_corruptRouter_inr_inl_notMem C P hi x st₁)
      (closeEval_hCom2_ideal_inr cap κ C (.inl (i, x)) sF (by uc_norm [hCom2Sim])) rfl
  · exact Empty.elim e
  · rcases rq with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · have hL := closeEval_hCom2_subNet cap κ C s (.inl (i, x)) (mkBank sF)
          ((closeEval_corruptRouter_inr_inl_mem C ((fHCom s cap).toProtocol κ C) hi x
            (sF.bank s)).trans (by
              uc_norm [IdealFunctionality.toProtocol, fHCom, StateT.run]
              rfl))
        by_cases ha : (s = i ∧ hComInputIsSender x = true) ∨ (s ≠ i ∧ hComInputIsSender x = false)
        · exact hstep (sF' := (HCom2State.stepInput i x sF).2) hL
            (closeEval_hCom2_ideal_inr cap κ C (.inr (.sub s (.inl (i, x)))) sF (by
              dsimp only [hCom2Sim, StateT.run]
              rw [ite_eq_left ⟨hi, ha⟩, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                idealNetOracle_inl, ite_eq_left hi]
              uc_norm [fHCom2, StateT.run]
              cases x <;> fin_cases s <;> fin_cases i <;> simp [hComInputIsSender] at ha <;> rfl))
            (by cases x <;> fin_cases s <;> fin_cases i <;> simp [hComInputIsSender] at ha <;>
              first | rfl | exact Function.update_eq_self _ _)
        · exact hstep (sF' := sF) hL
            (closeEval_hCom2_ideal_inr cap κ C (.inr (.sub s (.inl (i, x)))) sF (by
              simp only [hCom2Sim, StateT.run, ha, and_false, ↓reduceIte,
                ProbOracleComp.runWith_pure]
              cases x <;> fin_cases s <;> fin_cases i <;> simp [hComInputIsSender] at ha <;> rfl))
            (by cases x <;> fin_cases s <;> fin_cases i <;> simp [hComInputIsSender] at ha <;>
              exact Function.update_eq_self _ _)
      · exact hstep (sF' := sF) (closeEval_hCom2_subNet cap κ C s (.inl (i, x)) (mkBank sF)
            (closeEval_corruptRouter_inr_inl_notMem C ((fHCom s cap).toProtocol κ C) hi x
              (sF.bank s)))
          (closeEval_hCom2_ideal_inr cap κ C (.inr (.sub s (.inl (i, x)))) sF
            (by uc_norm [hCom2Sim, StateT.run, hi]))
          (Function.update_eq_self _ _)
    · exact hstep (sF' := (HCom2State.stepBackdoor ⟨s, bq⟩ sF).2)
        (closeEval_hCom2_subNet cap κ C s (.inr bq) (mkBank sF)
          ((closeEval_corruptRouter_inr_inr C ((fHCom s cap).toProtocol κ C) bq
            (sF.bank s)).trans (by
              uc_norm [IdealFunctionality.toProtocol, fHCom, StateT.run]
              rfl)))
        (closeEval_hCom2_ideal_inr cap κ C (.inr (.sub s (.inr bq))) sF (by
          dsimp only [hCom2Sim, StateT.run]
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
          uc_norm [fHCom2, StateT.run])) rfl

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
  have hdummy : EmulatesDummyWithin
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol) (fHCom2 cap).toProtocol
      1 (fun _ _ => 0) :=
    ⟨S_D, fun κ C => by simpa [Polynomial.eval_one] using hSD κ C,
      fun C Z _ _ κ z => le_of_eq (hadv C Z κ z)⟩
  exact hdummy.emulatesWithin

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
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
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
  have hlen : ∀ κ, hComOTLen cap κ ≤ (pCap + Polynomial.X).eval κ := fun κ => by
    simp only [hComOTLen, Polynomial.eval_add, Polynomial.eval_X]
    exact Nat.add_le_add_right (hcap κ) κ
  have h0 : (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).PolyBounded
      ((8 * Polynomial.X + 3) * (16 * pCap + 22 * Polynomial.X + 13)) :=
    (composeDyn_polyBounded (hComHybrid0_polyBounded cap)
      (stringOTProtocol_polyBounded hlen)).mono fun κ => by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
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
  have hlen : ∀ κ, hComOTLen cap κ ≤ (pCap + Polynomial.X).eval κ := fun κ => by
    simp only [hComOTLen, Polynomial.eval_add, Polynomial.eval_X]
    exact Nat.add_le_add_right (hpCap κ).2 κ
  have h0 : Realizes (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
      (fHCom 0 cap) :=
    Realizes.composeDyn_trans (hComHybrid0_polyBounded cap) (stringOTProtocol_polyBounded hlen)
      (fotFixedLen_polyBounded (hComOTLen cap)) (realizes_stringOT (hComOTLen cap))
      (realizes_hCom0_of_fotFixedLen cap)
  fin_cases sender
  · exact h0
  · change Realizes
      ((composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).embedPair
        (1 : Fin 2) (0 : Fin 2) (by decide))
      (fHCom 1 cap)
    rw [← fHCom_embedPair_swap cap]
    exact h0.embedPair (by decide)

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
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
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
    (hComAndProtocolOfFot cap).PolyBounded ((3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2) := by
  have hext : ∀ κ, extCap cap κ ≤ ((2 * Polynomial.X + 1) * pCap).eval κ := fun κ => by
    simp only [extCap, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    have hc := hcap κ
    nlinarith
  exact (compose_polyBounded (comAndHybrid_polyBounded cap)
    (hCom2ProtocolOfFot_polyBounded hext)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      nlinarith

/-- Unconditional UC realization of `fHComAnd cap` (bidirectional XOR-homomorphic bit commitment
with committed-AND proofs) from bidirectional 1-out-of-2 bit OT (`fot Bool` and
`(fot Bool).embedPair 1 0 _`), with authenticated-channel wire guards on the outer network ports,
whenever `cap` is polynomially bounded, with zero computational assumptions. -/
theorem realizes_hComAnd_of_fot {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hComAndProtocolOfFot cap) (fHComAnd cap) := by
  have hextPB : PolynomiallyBounded (extCap cap) := by
    unfold extCap
    fun_prop
  exact Realizes.compose_trans (comAndHybrid_polyBounded cap)
    (realizes_hCom2_of_fot hextPB)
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
