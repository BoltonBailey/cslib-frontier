/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.PMFSwap

/-!
# Dynamic-SID multi-session universal composition

This module extends the fixed-arity `Fin m` multi-session composition of
`CslibFrontier.Crypto.Protocols.UC.MultiSession` to an arbitrary `[DecidableEq SID]` type of
session identifiers with **lazy first-touch session creation**, bounded dynamically by the caller's
polynomial query budget.

## Scope and relation to [Canetti2020]

These results adapt Theorem 22 and Corollaries 23–24 of [Canetti2020] (JACM pp. 28:58–28:59; ePrint
2000/067, rev. February 11, 2020, pp. 61–62) to dynamically chosen session identifiers `sid : SID`
with depth-1 subroutine sessions in this library's call-bounded statistical UC model (**not the full
PPT ITM Theorem 22, which remains open; see `#11047`**). Specifically:

1. **Dynamic first-touch `SID` creation vs. recursive ITI spawning.** Calling protocols and
   environments may query arbitrary `sid : SID` (including when `SID` is infinite, e.g., `ℕ` or
   `List Bool`); `SSP.parFinLazy` and `dynHybridSim` initialize each session's state lazily on its
   first access (matching the single-functionality lazy pattern of `IdealFunctionality.multiSession`
   in `CslibFrontier.Crypto.Protocols.UC.JointState`), and
   `SSP.mem_support_parFinLazy_touched_card_le` / `SSP.touchedSessions_transcript_card_le` (in
   `CslibFrontier.Crypto.Protocols.SSP.ParFinLazy`) prove that on every supported path of a
   `b`-bounded execution at most `b` distinct `SID`s are initialized or queried. Subroutines do not
   recursively spawn nested dynamic sub-sessions (depth-1 call tree).
2. **Homogeneous subroutine protocol `σ`.** Every dynamic session instantiates the same subroutine
   protocol `σ` (or `F.toProtocol`), whereas fixed-arity heterogeneous families are treated in
   `CslibFrontier.Crypto.Protocols.UC.MultiSession`.
3. **Call-bounded statistical model vs. PPT ITMs and §4.4.** `DynHybridProtocol.PolyBounded`,
   `Protocol.PolyBounded`, `Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle
   calls and private samples per activation, leaving local computation, state size, and message
   length unbounded; corruptions `C : Finset (Fin n)` are static and shared across the calling
   protocol and all dynamic sessions; interfaces are pull-based. No implication to or from
   Canetti's PPT or §4.4 notions is claimed.

## Proof strategy

Given a `b`-query-bounded program over `SSP.dynSessionSpec SID E`, `SSP.allocMachine` assigns each
newly touched `sid : SID` to the next slot in `Fin (b + 1)` on first access
(`SSP.eval_run_parFinLazy_eq_parFin_alloc`), using `SSP.run_parFinLazy_eq_parFin` from
`CslibFrontier.Crypto.Protocols.SSP.ParFinLazy` to pass from lazy first-touch initialization to
eager `SSP.parFin` over `Fin (b + 1)`, and then invoking `SSP.advantage_parFin_le_sum` from
`CslibFrontier.Crypto.Protocols.SSP.Hybrid` / `MultiSession`.
Because `dynHybridSim` itself initializes simulator states lazily on first touch with per-activation
budget `2 * pD + 1`, a single simulator serves every environment budget `pZ` uniformly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DynSessionCall`: named record selecting a dynamic subroutine session
  `sid : SID` and target party port `party`.
* `Cslib.Crypto.Protocols.UC.dynPartySpec`, `Cslib.Crypto.Protocols.UC.DynHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.DynHybridProtocol.PolyBounded`: dynamic-SID hybrid protocol interfaces.
* `Cslib.Crypto.Protocols.UC.DynNetQ`: composed network request port tagging outer vs. per-session
  subroutine traffic.
* `Cslib.Crypto.Protocols.UC.dynSessionRouter`, `Cslib.Crypto.Protocols.UC.eagerDynSessionRouter`:
  lazy first-touch parallel router over `[DecidableEq SID]` via `SSP.parFinLazy`, and its eager
  deterministic counterpart for pure ideal functionalities.
* `Cslib.Crypto.Protocols.UC.dynHybridWrap`, `Cslib.Crypto.Protocols.UC.composeDyn`: dynamic-SID
  subroutine replacement.
* `Cslib.Crypto.Protocols.UC.dynHybridSim`: lazy parallel simulator creating session states on
  first touch.
* `Cslib.Crypto.Protocols.UC.absorbDynHybrid`, `Cslib.Crypto.Protocols.UC.dynSessionHopEnv`:
  absorbed dynamic-SID environment and single-hop hybrid distinguisher.
* `Cslib.Crypto.Protocols.UC.dynSessionHopPoly`: explicit polynomial budget bound for single-hop
  environments.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_dynHybridWrap`,
  `Cslib.Crypto.Protocols.UC.absorbDynHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.composeDyn_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynHybridSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynSessionHopEnv_polyBounded`: call-budget preservation independent of
  any pre-chosen session count.
* `Cslib.Crypto.Protocols.UC.exec_composeDyn_dummy`: running `composeDyn ρ π` with the dummy
  adversary equals running `dynSessionRouter` against `absorbDynHybrid`.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeDyn_dynHybridSim_eq_parFin`: running `composeDyn ρ φ`
  with `dynHybridSim S` agrees in distribution with eager `SSP.parFin` over `Fin (b + 1)` via
  `SSP.allocMachine`.
* `Cslib.Crypto.Protocols.UC.advantage_composeDyn_le_sum`: telescoping hybrid bound reducing the
  dynamic-SID distinguishing advantage to a sum over `Fin (b + 1)` of single-session advantages
  against `dynSessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.eval_run_corruptRouter_composeDyn_eq_eager`: lazy-to-eager reduction
  for `composeDyn ρ F.toProtocol` when `F` has pure transitions.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeDyn`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeDyn_trans`: concrete and asymptotic dynamic-SID
  universal composition.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59); IACR ePrint 2000/067 (rev.
  February 11, 2020), pp. 61–62.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin`, `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Dynamic-SID hybrid protocols, routers, simulator, and budgets -/

section Protocols

/-- A subroutine party-port call from a dynamic-SID hybrid protocol, targeting party port `party`
of dynamically chosen session `sid : SID`. -/
structure DynSessionCall (SID : Type) (n : ℕ) (SubIn : Type) : Type where
  /-- Target subroutine session identifier. -/
  sid : SID
  /-- Target party port index (`0 ≤ party < n`) in that subroutine session. -/
  party : Fin n
  /-- Input (or poll token) delivered to `(sid, party)`. -/
  input : SubIn
  deriving DecidableEq

/-- The party-port interface of dynamic-SID subroutine sessions of `n` parties: each
`DynSessionCall` receives an optional output of the subroutine. -/
@[expose] def dynPartySpec (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    DynSessionCall SID n SubIn → Type :=
  fun _ => Option SubOut

/-- An `n`-party protocol in the dynamic-SID hybrid model calling depth-1 subroutine sessions
indexed by `SID`. -/
abbrev DynHybridProtocol (SID : Type) (n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 :=
  ℕ → Finset (Fin n) → Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)

/-- Every activation of the dynamic-SID hybrid protocol at security parameter `κ` makes at most
`p.eval κ` calls, counting private samples and subroutine calls. -/
@[expose] def DynHybridProtocol.PolyBounded {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- Network-side query to a dynamic-SID composed protocol: either a query to the outer calling
protocol `ρ`'s own network port, or a query to dynamic subroutine session `sid`'s routed network
port. -/
inductive DynNetQ (SID NetQ SubRoutedQ : Type) : Type
  /-- A query directed to the outer calling protocol `ρ`'s own network port. -/
  | outer (query : NetQ)
  /-- A query directed to dynamic subroutine session `sid`'s routed network port. -/
  | sub (sid : SID) (query : SubRoutedQ)
  deriving DecidableEq

/-- Split a `DynNetQ` into an outer query or a `(sid, q)` subroutine query. -/
abbrev DynNetQ.split {SID NetQ SubRoutedQ : Type} :
    DynNetQ SID NetQ SubRoutedQ → NetQ ⊕ SID × SubRoutedQ
  | .outer q => .inl q
  | .sub sid q => .inr (sid, q)

/-- Lazy first-touch parallel router for dynamic-SID subroutine sessions of `σ` sharing the static
corruption set `C`. Each session `sid : SID` is initialized on first access inside
`SSP.parFinLazy`. -/
@[expose] def dynSessionRouter {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ NR : Type} (C : Finset (Fin n)) (σ : Machine OracleSpec.empty
      (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) :=
  SSP.parFinLazy fun _ => corruptRouter C σ

/-- Lift a program calling only `dynPartySpec` to call
`SSP.dynSessionSpec SID (protocolSpec ...)`. -/
@[expose] def liftDynParty {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    ProbOracleComp (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)))
        (Sum.inl k))
      fun c => ProbOracleComp.query
        (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
        (c.sid, Sum.inl (c.party, c.input)))
    program

/-- Wrap a dynamic-SID hybrid protocol machine so its subroutine party calls target
`SSP.dynSessionSpec SID` and each session's network port is exposed under `DynNetQ.sub sid`. -/
@[expose] def dynHybridWrap {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
      (protocolSpec n In Out (DynNetQ SID NetQ NQ) (NetR ⊕ NR)) :=
  hybridWrapWith liftDynParty DynNetQ.split
    (fun p => ProbOracleComp.query
      (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR)) (p.1, Sum.inr p.2))
    M

/-- Dynamic-SID homogeneous subroutine replacement: `ρ` calling lazily initialized independent
instances of `σ` indexed by `SID`. -/
@[expose] def composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (dynHybridWrap (ρ κ C)).comp (dynSessionRouter C (σ κ C))

/-- Lift a single-session network program at session `sid` into the composed network interface. -/
private def liftDynSubNet {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type} (sid : SID)
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    ProbOracleComp
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec
          (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))))
        (Sum.inl k))
      fun q => subReply <$> ProbOracleComp.query
        (spec := netSpec
          (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
        (.inr (.sub sid q)))
    program

/-- Lazy parallel machine combining dynamic-SID copies of a single-session simulator `S` on the
composed network interface, initializing session `sid`'s simulator state on first network query
`.inr (.sub sid q)`. -/
def dynHybridSimMachine {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    Machine
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := SID → Option S.State
  init := pure fun _ => none
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p))
    | .inr (.outer q) => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.outer q)))
    | .inr (.sub sid q) => fun s => do
        let st ← match s sid with
          | some st => pure st
          | none => ProbOracleComp.sample S.init
        liftDynSubNet sid ((fun x => (Sum.inr (Sum.inr x.1), Function.update s sid (some x.2))) <$>
          (S.handle q).run st)

/-- Lazy parallel simulator for `composeDyn ρ π` against `composeDyn ρ φ`, creating an independent
instance of `S` on first network touch of each `sid : SID`. Because session states are created
lazily, one fixed simulator serves environments of every polynomial call budget. -/
@[expose] def dynHybridSim {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  fun κ C => dynHybridSimMachine (S κ C)

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the dynamic-SID
subroutine interface `SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut ...)`. -/
@[expose] def absorbDynHybrid {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (SSP.dynSessionSpec SID
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)))
      Bool :=
  (routeCorrupt C (dynHybridWrap (ρ κ C))).link (Z κ z)

/-- Single-hop reduction environment for dynamic-SID composition at `(κ, z)` with `b + 1` allocated
slots and hop index `j₀ : Fin (b + 1)`: at `(κ, z)` it runs `absorbDynHybrid C ρ Z κ z` reindexed
through `SSP.allocMachine SID b _` against `SSP.hybridDistinguisher` (ideal simulated sessions
below `j₀`, external challenge at `j₀`, real sessions above `j₀`), and outputs `pure false`
elsewhere. -/
@[expose] def dynSessionHopEnv {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) (b : ℕ) (j₀ : Fin (b + 1)) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ' z' =>
    if κ' = κ ∧ z' = z then
      SSP.hybridDistinguisher
        (fun _ => corruptRouter C (π κ C))
        (fun _ => execMachine φ S κ C)
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))
        j₀
    else
      pure false

/-- Polynomial query budget of each single-hop hybrid distinguisher `dynSessionHopEnv` when at most
`absorbPoly pZ pρ + 1` dynamic slots are needed. -/
@[expose] noncomputable def dynSessionHopPoly (pZ pρ pπ pφ pD : Polynomial ℕ) : Polynomial ℕ :=
  absorbPoly (absorbPoly pZ pρ) ((absorbPoly pZ pρ + 1) * sessionUnitPoly pπ pφ pD)

private theorem isQueryBounded_liftDynParty {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type}
    {program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α} {t : ℕ}
    (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded (liftDynParty (NQ := NQ) (NR := NR) program) t :=
  h.interpret fun | .inl _ => .query _ | .inr _ => .query _

private theorem isQueryBounded_liftDynSubNet {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type} (sid : SID)
    {program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α}
    {t : ℕ} (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded
      (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid program) t :=
  h.interpret fun
    | .inl _ => .query _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- Wrap a machine `M` so its state is initialized lazily on its first activation. -/
private def lazyInit {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E) :
    Machine I E where
  State := Option M.State
  init := pure none
  handle q s := do
    let st ← match s with
      | some st => pure st
      | none => ProbOracleComp.sample M.init
    (fun x => (x.1, some x.2)) <$> (M.handle q).run st

private theorem dynHybridSimMachine_handle_sub {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (sid : SID) (q : RoutedNetQ n SubIn NQ₁) (s : SID → Option S.State) :
    ((dynHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).handle
        (.inr (.sub sid q))).run s =
      (fun x => (Sum.inr (Sum.inr x.1), Function.update s sid x.2)) <$>
        liftDynSubNet sid (((lazyInit S).handle q).run (s sid)) := by
  dsimp only [dynHybridSimMachine, lazyInit, StateT.run]
  cases s sid with
  | none =>
    simp only [liftDynSubNet, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
      map_bind, OracleComp.interpret_map, Functor.map_map]
    rw [← OracleComp.substitute_eq_interpret]
    rfl
  | some st =>
    simp only [pure_bind, liftDynSubNet, OracleComp.interpret_map, Functor.map_map]

/-- Wrapping a `t`-bounded dynamic-SID hybrid machine yields a `(t + 1)`-bounded machine. -/
theorem isBounded_dynHybridWrap {SID : Type} {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (dynHybridWrap (NQ := NQ) (NR := NR) M).IsBounded (t + 1) :=
  isBounded_hybridWrapWith h isQueryBounded_liftDynParty (fun _ => .query _)

/-- Absorbing a `pρ`-bounded dynamic-SID hybrid protocol into a `pZ`-bounded environment gives
query bound `(absorbPoly pZ pρ).eval κ`. -/
theorem absorbDynHybrid_polyBounded {SID : Type} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z, (absorbDynHybrid C ρ Z κ z).IsQueryBounded ((absorbPoly pZ pρ).eval κ) := by
  intro κ z
  have hM : (routeCorrupt C
      (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR)
        (ρ κ C))).IsBounded (pρ.eval κ + 1) :=
    isBounded_routeCorrupt C (isBounded_dynHybridWrap (hρ κ C))
  refine (Machine.isQueryBounded_link hM (hZ κ z)).mono (le_of_eq ?_)
  simp [absorbPoly, Polynomial.eval_ofNat]

/-- Composing a `pρ`-bounded dynamic-SID hybrid protocol with a `pσ`-bounded protocol yields a
`((pρ + 1) * (2 * pσ + 1) + 2 * pσ)`-bounded composed protocol, independent of the number of
sessions touched. -/
theorem composeDyn_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {σ : Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (composeDyn ρ σ).PolyBounded ((pρ + 1) * (2 * pσ + 1) + 2 * pσ) := by
  intro κ C
  have hwrap :
      (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR)
        (ρ κ C)).IsBounded (pρ.eval κ + 1) :=
    isBounded_dynHybridWrap (hρ κ C)
  have hrouter : (dynSessionRouter (SID := SID) C (σ κ C)).IsBounded (2 * pσ.eval κ) :=
    SSP.isBounded_parFinLazy fun _ => isBounded_routeCorrupt C (hσ κ C)
  refine (hwrap.comp hrouter).mono (le_of_eq ?_)
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]

/-- The lazy dynamic-SID simulator `dynHybridSim S` for a `pS`-bounded simulator `S` has polynomial
call budget `2 * pS + 1`, independent of any session count. -/
theorem dynHybridSim_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) :
    (dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (2 * pS + 1) := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | outer | ⟨sid, q⟩
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query (E := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p) outerReply s).mono (by simp)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query (E := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.outer outer)) outerReply s).mono
      (by simp)
  · dsimp only [dynHybridSim] at s ⊢
    uc_norm! [dynHybridSimMachine_handle_sub]
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_liftDynSubNet (t := pS.eval κ + pS.eval κ) sid ?_)).mono ?_
    · dsimp only [lazyInit, StateT.run]
      cases s sid with
      | none =>
        exact (Machine.isQueryBounded_sample (hS κ C).1).bind fun st =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hS κ C).2 q st)
      | some st =>
        simp only [pure_bind]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr ((hS κ C).2 q st)).mono (by omega)
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega

/-- Each single-hop hybrid reduction environment
`dynSessionHopEnv C ρ π φ S Z κ z ((absorbPoly pZ pρ).eval κ) j₀` has polynomial call budget
`dynSessionHopPoly pZ pρ pπ pφ pD`. -/
theorem dynSessionHopEnv_polyBounded {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (hS : S.PolyBounded pD) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) (j₀ : Fin ((absorbPoly pZ pρ).eval κ + 1)) :
    (dynSessionHopEnv C ρ π φ S Z κ z ((absorbPoly pZ pρ).eval κ) j₀).PolyBounded
      (dynSessionHopPoly pZ pρ pπ pφ pD) := by
  intro κ' z'
  dsimp only [dynSessionHopEnv]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    refine (SSP.isQueryBounded_hybridDistinguisher
      (fun _ => corruptRouter C (π κ' C)) (fun _ => execMachine φ S κ' C) j₀
      (t := (sessionUnitPoly pπ pφ pD).eval κ')
      (fun _ => (isBounded_routeCorrupt C (hπ κ' C)).mono (by simp [sessionUnitPoly]))
      (fun _ => ((Machine.isBounded_liftRight (partySpec n SubIn SubOut) (hS κ' C)).comp
        (isBounded_routeCorrupt C (hφ κ' C))).mono (by simp [sessionUnitPoly]))
      (SSP.isQueryBounded_link_allocMachine _ _ (absorbDynHybrid_polyBounded C hρ hZ κ' z'))).mono
      (le_of_eq ?_)
    simp [dynSessionHopPoly, absorbPoly]
  · exact OracleComp.IsCostBounded.pure false _

end Protocols

/-! ### Execution identities and reduction to `SSP.parFin` -/

section ExecutionBridge

private abbrev SubNetSpec (n : ℕ) (SubIn SubOut NQ NR : Type) :=
  netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)

private abbrev DynSubSpec (SID : Type) (n : ℕ) (SubIn SubOut NQ NR : Type) :=
  SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
    (RoutedNetR SubOut NR))

private def liftDynSessionNet {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type} (sid : SID)
    (program : ProbOracleComp (SubNetSpec n SubIn SubOut NQ NR) α) :
    ProbOracleComp (DynSubSpec SID n SubIn SubOut NQ NR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (DynSubSpec SID n SubIn SubOut NQ NR))
        (Sum.inl k))
      fun q => ProbOracleComp.query (spec := DynSubSpec SID n SubIn SubOut NQ NR) (sid, Sum.inr q))
    program

private def dynParLiftAdversary {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : Machine (SubNetSpec n SubIn SubOut NQ₂ NR₂) (SubNetSpec n SubIn SubOut NQ₁ NR₁)) :
    Machine (DynSubSpec SID n SubIn SubOut NQ₂ NR₂) (DynSubSpec SID n SubIn SubOut NQ₁ NR₁) where
  State := SID → Option S.State
  init := pure fun _ => none
  handle
    | (sid, .inl p) => StateT.lift
        (ProbOracleComp.query (spec := DynSubSpec SID n SubIn SubOut NQ₂ NR₂) (sid, Sum.inl p))
    | (sid, .inr q) => fun s =>
        (fun x => (x.1, Function.update s sid x.2)) <$>
          liftDynSessionNet sid (((lazyInit S).handle q).run (s sid))

/-- Running `composeDyn ρ π` with the dummy adversary is running `dynSessionRouter` against
`absorbDynHybrid`. -/
theorem exec_composeDyn_dummy {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    exec (composeDyn ρ π) (dummyAdversary n _ _) C Z κ z =
      (dynSessionRouter (SID := SID) C (π κ C)).run (absorbDynHybrid C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, composeDyn, corruptRouter_comp, absorbDynHybrid]

private theorem runFrom_dynParLiftAdversary_liftDynParty {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (S : Machine (SubNetSpec n SubIn SubOut NQ₂ NR₂) (SubNetSpec n SubIn SubOut NQ₁ NR₁))
    (program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α)
    (s : (dynParLiftAdversary (SID := SID) S).State) :
    (dynParLiftAdversary S).runFrom (liftDynParty program) s =
      (fun a => (a, s)) <$> liftDynParty program :=
  Machine.runFrom_interpret_sumHandler_of_forward (dynParLiftAdversary S) _ _
    (fun c s => (Machine.runFrom_query (dynParLiftAdversary S) (c.sid, .inl (c.party, c.input))
      s).trans ((StateT.run_lift _ s).trans (bind_pure_comp _ _))) program s

private theorem dyn_handle_swap {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (S : Machine (SubNetSpec n SubIn SubOut NQ₂ NR₂) (SubNetSpec n SubIn SubOut NQ₁ NR₁))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
    (sρ : M.State) (sS : SID → Option S.State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (dynHybridWrap
        (NQ := RoutedNetQ n SubIn NQ₂) (NR := RoutedNetR SubOut NR₂) M)).runFrom
        (((liftAdversary (n := n) (In := In) (Out := Out)
          (dynHybridSimMachine (SID := SID) S)).handle q).run sS) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (dynParLiftAdversary S).runFrom
          (((routeCorrupt C (dynHybridWrap (NQ := RoutedNetQ n SubIn NQ₁)
            (NR := RoutedNetR SubOut NR₁) M)).handle q).run sρ) sS) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | ⟨sid, q⟩
  · by_cases hi : i ∈ C
    · uc_norm! [liftAdversary_handle_inl, routeCorrupt_handle_inl, hi, ↓reduceIte]
    · uc_norm! [liftAdversary_handle_inl, routeCorrupt_handle_inl, hi, ↓reduceIte]
      uc_norm! [dynHybridWrap, hybridWrapWith, StateT.run, runFrom_dynParLiftAdversary_liftDynParty]
  · by_cases hi : i ∈ C
    · uc_norm! [liftAdversary_handle_inr, dynHybridSimMachine, StateT.run_lift_map,
        routeCorrupt_handle_inr_inl, hi, ↓reduceIte]
      uc_norm! [dynHybridWrap, hybridWrapWith, StateT.run, runFrom_dynParLiftAdversary_liftDynParty]
    · uc_norm! [liftAdversary_handle_inr, dynHybridSimMachine, StateT.run_lift_map,
        routeCorrupt_handle_inr_inl, hi, ↓reduceIte]
  · have hwrap (NR' NQ' : Type) :
        ((dynHybridWrap (NQ := NQ') (NR := NR') M).handle (.inr (.outer q))).run sρ =
          (fun p => (Sum.inl p.1, p.2)) <$> liftDynParty ((M.handle (.inr q)).run sρ) :=
      hybridWrapWith_handle_inr_inl (M := M) (lift := liftDynParty)
        (splitNet := DynNetQ.split) rfl sρ (OracleComp.interpret_map _ _ _)
    uc_norm! [liftAdversary_handle_inr, dynHybridSimMachine, StateT.run_lift_map,
      routeCorrupt_handle_inr_inr, hwrap, runFrom_dynParLiftAdversary_liftDynParty]
  · have hsub := runFrom_routeCorrupt_hybridWrapWith_liftNet_sub (M := M)
      (lift := liftDynParty) (splitNet := DynNetQ.split)
      (subQuery := fun p : SID × RoutedNetQ n SubIn NQ₂ =>
        ProbOracleComp.query (spec := DynSubSpec SID n SubIn SubOut NQ₂ NR₂) (p.1, Sum.inr p.2))
      C (DynNetQ.sub sid) (fun q => (sid, q)) (fun _ => rfl)
      (((lazyInit S).handle q).run (sS sid)) sρ
    uc_norm! [liftAdversary_handle_inr, dynHybridSimMachine_handle_sub, routeCorrupt_handle_inr_inr]
    uc_norm! [dynHybridWrap, liftDynSubNet, hsub]
    uc_norm [hybridWrapWith, DynNetQ.split, StateT.run_lift_map, dynParLiftAdversary, StateT.run,
      bind_pure_comp]

private theorem eval_exec_composeDyn_dynHybridSim_swapped {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      (((dynParLiftAdversary (SID := SID) (S κ C)).comp (dynSessionRouter C (φ κ C))).run
        (absorbDynHybrid C ρ Z κ z)).eval := by
  simp only [exec, execMachine, composeDyn, corruptRouter_comp, dynHybridSim, absorbDynHybrid,
    Machine.run_comp, ← Machine.link_comp]
  exact eval_run_link_swap (liftAdversary (dynHybridSimMachine (S κ C)))
    (routeCorrupt C (dynHybridWrap (ρ κ C))) (routeCorrupt C (dynHybridWrap (ρ κ C)))
    (dynParLiftAdversary (S κ C)) _root_.id _root_.id (id_map _) (id_map _)
    (fun q s => dyn_handle_swap C (ρ κ C) (S κ C) q s.1 s.2)
    (dynSessionRouter C (φ κ C)) (Z κ z)

private theorem parFinLazy_handle_eq_lazyInit {SID : Type} [DecidableEq SID] {ιE : Type}
    {E : ιE → Type} (P : Machine OracleSpec.empty E) (sid : SID) (q : ιE)
    (s : SID → Option P.State) :
    ((SSP.parFinLazy fun _ : SID => P).handle (sid, q)).run s =
      (fun x => (x.1, Function.update s sid x.2)) <$> ((lazyInit P).handle q).run (s sid) := by
  dsimp only [SSP.parFinLazy, lazyInit, StateT.run]
  cases s sid <;> simp only [pure_bind, map_bind, Functor.map_map, bind_pure_comp]

private theorem liftRight_comp_handle_inl {ιL ιI ιE : Type} {L : ιL → Type} {I : ιI → Type}
    {E : ιE → Type} (A : Machine I E) (P : Machine OracleSpec.empty (L ⊕ₒ I))
    (p : ιL) (sA : A.State) (sP : P.State) :
    (((Machine.liftRight L A).comp P).handle (.inl p)).run (sA, sP) =
      (fun x => (x.1, (sA, x.2))) <$> (P.handle (.inl p)).run sP := by
  uc_norm [Machine.comp, Machine.liftRight, StateT.run, StateT.lift, MonadLift.monadLift,
    bind_pure_comp]

private theorem runFrom_dynSessionRouter_liftDynSessionNet {SID : Type} [DecidableEq SID]
    {n : ℕ} {SubIn SubOut NQ NR α : Type} (C : Finset (Fin n))
    (φ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) (sid : SID)
    (program : ProbOracleComp (SubNetSpec n SubIn SubOut NQ NR) α)
    (s : (dynSessionRouter (SID := SID) C φ).State) :
    (dynSessionRouter C φ).runFrom (liftDynSessionNet sid program) s =
      (fun x => (x.1, Function.update s sid x.2)) <$>
        (lazyInit (corruptRouter C φ)).runFrom (liftNet program) (s sid) := by
  refine (bind_pure _).symm.trans ((Machine.runFrom_interpret_intertwine (dynSessionRouter C φ)
    (lazyInit (corruptRouter C φ)) (fun q => ProbOracleComp.query (sid, Sum.inr q))
    (fun q => ProbOracleComp.query (Sum.inr q)) (fun _ => True)
    (fun s₁ s₂ => s₁ = Function.update s sid s₂) program
    (.of_forall (fun q => by cases q <;> trivial) _) s (s sid) (Function.update_eq_self sid s).symm
    pure (fun (a, t) => pure (a, Function.update s sid t)) (fun a _ _ h => by rw [h])
    fun q s₁ s₂ k₁ k₂ _ hR hk => ?_).trans (bind_pure_comp _ _))
  subst hR
  uc_norm! [parFinLazy_handle_eq_lazyInit, Function.update_self]
  exact bind_congr fun (r, t) => hk r _ t (Function.update_idem ..)

private theorem eval_run_dynParLiftAdversary_comp_eq_parFinLazy_lazyExec {SID : Type}
    [DecidableEq SID] {n : ℕ} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ α : Type}
    (C : Finset (Fin n))
    (φ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ₂ NR₂))
    (S : Machine (SubNetSpec n SubIn SubOut NQ₂ NR₂) (SubNetSpec n SubIn SubOut NQ₁ NR₁))
    (prog : ProbOracleComp (DynSubSpec SID n SubIn SubOut NQ₁ NR₁) α) :
    (((dynParLiftAdversary (SID := SID) S).comp (dynSessionRouter C φ)).run prog).eval =
      ((SSP.parFinLazy fun _ : SID =>
        (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit S)).comp
          (lazyInit (corruptRouter C φ))).run prog).eval := by
  let M := (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (lazyInit S)).comp
    (lazyInit (corruptRouter C φ))
  let rep : (SSP.parFinLazy fun _ : SID => M).State →
      ((dynParLiftAdversary (SID := SID) S).comp (dynSessionRouter C φ)).State :=
    fun s => (fun sid => (s sid).elim none Prod.fst, fun sid => (s sid).elim none Prod.snd)
  refine (SSP.eval_run_eq_of_represent _ _ rep ?_ ?_ prog).symm
  · simp [Machine.comp, dynParLiftAdversary, dynSessionRouter, SSP.parFinLazy, rep, Option.elim]
  · rintro ⟨sid, q⟩ s
    have hrep_upd (sS' : Option S.State) (sφ' : Option (corruptRouter C φ).State) :
        rep (Function.update s sid (some (sS', sφ'))) =
          (Function.update (rep s).1 sid sS', Function.update (rep s).2 sid sφ') :=
      Prod.ext
        (funext fun x => Function.apply_update (fun _ o => Option.elim o none Prod.fst) s sid
          (some (sS', sφ')) x)
        (funext fun x => Function.apply_update (fun _ o => Option.elim o none Prod.snd) s sid
          (some (sS', sφ')) x)
    have hL_handle : ((SSP.parFinLazy fun _ : SID => M).handle (sid, q)).run s =
        (fun x => (x.1, Function.update s sid (some x.2))) <$>
          (M.handle q).run ((rep s).1 sid, (rep s).2 sid) := by
      dsimp only [SSP.parFinLazy, StateT.run, rep]
      cases s sid with
      | none =>
        have hM_init : M.init = pure (none, none) := by
          simp [M, Machine.comp, liftAdversary, Machine.liftRight, lazyInit]
        uc_norm [hM_init, bind_pure_comp]
      | some st => uc_norm [bind_pure_comp]
    rw [hL_handle]
    rcases q with p | nq
    · rw [liftRight_comp_handle_inl (lazyInit S) (lazyInit (corruptRouter C φ)) p
        ((rep s).1 sid) ((rep s).2 sid)]
      dsimp only [Machine.comp, dynParLiftAdversary, dynSessionRouter, StateT.run, StateT.lift,
        MonadLift.monadLift]
      uc_norm! [bind_pure_comp, parFinLazy_handle_eq_lazyInit]
      exact congrArg (PMF.map · _) (funext fun x => Prod.ext rfl <|
        (hrep_upd ((rep s).1 sid) x.2).trans (congrArg (·, _) (Function.update_eq_self _ _)))
    · uc_norm [M, Machine.comp, dynParLiftAdversary, liftAdversary, Machine.liftRight, StateT.run,
        runFrom_dynSessionRouter_liftDynSessionNet]
      exact congrArg (PMF.map · _) (funext fun ⟨⟨_, sS'⟩, sφ'⟩ => Prod.ext rfl (hrep_upd sS' sφ'))

/-- If a closed machine `M_lazy` agrees with `M_eager` once a state component `τ` is initialized
(`toLazy`), and while uninitialized (`embedNone s`) every activation either leaves `τ` untouched
(`step`) or samples `initT` and transitions to `M_eager`, then `M_lazy` and `M_eager` induce the
same output distribution on every program. -/
private theorem eval_run_lazy_eq_eager {ιE : Type} {E : ιE → Type} {τ σ α : Type}
    (M_lazy M_eager : Machine OracleSpec.empty E)
    (initT : ProbComp τ) (initS : ProbComp σ)
    (embedNone : σ → M_lazy.State) (mkEager : τ × σ → M_eager.State)
    (toLazy : M_eager.State → M_lazy.State)
    (hinitL : M_lazy.init.eval = initS.eval.map embedNone)
    (hinitE : M_eager.init.eval =
      initS.eval.bind fun s => initT.eval.map fun t => mkEager (t, s))
    (hsome : ∀ q sE, (M_lazy.handle q).run (toLazy sE) =
      Prod.map _root_.id toLazy <$> (M_eager.handle q).run sE)
    (hnone : ∀ q s,
      (∃ step : ProbOracleComp OracleSpec.empty (E q × σ),
        (M_lazy.handle q).run (embedNone s) = Prod.map _root_.id embedNone <$> step ∧
        ∀ t, (M_eager.handle q).run (mkEager (t, s)) =
          (fun x => (x.1, mkEager (t, x.2))) <$> step) ∨
      (M_lazy.handle q).run (embedNone s) =
        ProbOracleComp.sample initT >>= fun t =>
          Prod.map _root_.id toLazy <$> (M_eager.handle q).run (mkEager (t, s)))
    (prog : ProbOracleComp E α) :
    (M_lazy.run prog).eval = (M_eager.run prog).eval := by
  have hrun : ∀ (p : ProbOracleComp E α) (s : σ),
      Machine.closeEval (Prod.fst <$> M_lazy.runFrom p (embedNone s)) =
        initT.eval.bind fun t =>
          Machine.closeEval (Prod.fst <$> M_eager.runFrom p (mkEager (t, s))) := by
    intro p
    induction p using OracleComp.induction with
    | pure a =>
      intro s
      simp only [Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.bind_const]
    | query_bind q cont ih =>
      intro s
      simp only [PFunctor.FreeM.bind_eq_bind]
      rcases q with k | e
      · uc_norm! [runFrom_query_sample]
        pmf_swap with a
        simpa only [← Machine.closeEval_map] using ih a s
      · rcases hnone e s with ⟨step, hL, hE⟩ | htrig
        · uc_norm [hL, hE]
          pmf_swap with x
          simpa only [← Machine.closeEval_map] using ih x.1 x.2
        · uc_norm [htrig, Machine.runFrom_map_state M_lazy M_eager toLazy hsome]
  change Machine.closeEval (M_lazy.link prog) = Machine.closeEval (M_eager.link prog)
  uc_norm [Machine.link, hinitL, hinitE]
  exact congrArg _ (funext fun s => by simpa only [Machine.closeEval_map] using hrun prog s)

/-- Parallel `SSP.parFin` preserves distributional equivalence of component machines. -/
private theorem eval_run_parFin_congr {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (M₀ M₁ : Fin m → Machine OracleSpec.empty E)
    (h : ∀ (j : Fin m) (p : ProbOracleComp E α), ((M₀ j).run p).eval = ((M₁ j).run p).eval)
    (prog : ProbOracleComp (SSP.sessionSpec m E) α) :
    ((SSP.parFin M₀).run prog).eval = ((SSP.parFin M₁).run prog).eval := by
  have hstep : ∀ k ≤ m,
      ((SSP.parFin (Game.hybridFamily M₀ M₁ 0)).run prog).eval =
        ((SSP.parFin (Game.hybridFamily M₀ M₁ k)).run prog).eval := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      let j₀ : Fin m := ⟨k, hk⟩
      rw [← Game.update_hybridFamily_real M₀ M₁ j₀, ← SSP.eval_run_hybridReduction_comp,
        Machine.run_comp, h j₀ _, ← Machine.run_comp, SSP.eval_run_hybridReduction_comp,
        Game.update_hybridFamily_ideal M₀ M₁ j₀]
  simpa only [Game.hybridFamily_zero, Game.hybridFamily_self] using hstep m le_rfl

/-- Running `composeDyn ρ φ` with `dynHybridSim S` against an environment whose absorbed program
`absorbDynHybrid C ρ Z κ z` is `b`-query-bounded has the same output distribution as running
`b + 1` eager parallel ideal-world executions `execMachine φ S κ C` against the first-touch
reindexed program `(SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z)`. -/
theorem eval_exec_composeDyn_dynHybridSim_eq_parFin {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) {b : ℕ} (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      ((SSP.parFin fun _ : Fin (b + 1) => execMachine φ S κ C).run
        ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))).eval := by
  rw [eval_exec_composeDyn_dynHybridSim_swapped,
    eval_run_dynParLiftAdversary_comp_eq_parFinLazy_lazyExec,
    SSP.eval_run_parFinLazy_eq_parFin_alloc _ b hb]
  refine (eval_run_parFin_congr _ (fun _ : Fin (b + 1) =>
      (liftAdversary (lazyInit (S κ C))).comp (corruptRouter C (φ κ C))) (fun _ p => ?_) _).trans
    (eval_run_parFin_congr _ _ (fun _ p => ?_) _)
  · rw [Machine.run_comp, Machine.run_comp]
    exact eval_run_lazy_eq_eager (lazyInit (corruptRouter C (φ κ C))) (corruptRouter C (φ κ C))
      (corruptRouter C (φ κ C)).init (pure ()) (fun _ => none) Prod.fst some (by simp [lazyInit])
      (by simp only [pmf_norm]; exact (PMF.map_id _).symm)
      (fun _ _ => by uc_norm [lazyInit, StateT.run])
      (fun _ _ => Or.inr rfl) _
  · exact eval_run_lazy_eq_eager
      ((liftAdversary (lazyInit (S κ C))).comp (corruptRouter C (φ κ C)))
      (execMachine φ S κ C) (S κ C).init (corruptRouter C (φ κ C)).init
      (fun sφ => (none, sφ)) _root_.id (fun x => (some x.1, x.2))
      (by simp only [Machine.comp, liftAdversary, Machine.liftRight, lazyInit, pmf_norm, PMF.map])
      (by simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, pmf_norm,
        PMF.map, id_eq])
      (fun q ⟨sS, sφ⟩ => by
        rcases q with p | e
        · uc_norm! [liftRight_comp_handle_inl]
        · uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, lazyInit,
            StateT.run])
      (fun q sφ => by
        rcases q with p | e
        · exact Or.inl ⟨((corruptRouter C (φ κ C)).handle (.inl p)).run sφ,
            liftRight_comp_handle_inl (lazyInit (S κ C)) (corruptRouter C (φ κ C)) p none sφ,
            fun t => liftRight_comp_handle_inl (S κ C) (corruptRouter C (φ κ C)) p t sφ⟩
        · exact Or.inr (by
            uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, lazyInit,
              StateT.run])) p

/-- Hybrid telescoping bound for dynamic-SID sessions: for any `b`-query-bounded absorbed
environment `absorbDynHybrid C ρ Z κ z`, the dummy-adversary distinguishing advantage between
`composeDyn ρ π` and `composeDyn ρ φ` (under `dynHybridSim S`) is at most the sum over
`j : Fin (b + 1)` of single-session advantages against `dynSessionHopEnv`. -/
theorem advantage_composeDyn_le_sum {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) {b : ℕ}
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    advantage (composeDyn ρ π) (composeDyn ρ φ)
        (dummyAdversary n _ _) (dynHybridSim S) C Z κ z ≤
      ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C
          (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z := by
  have hcongr :
      advantage (composeDyn ρ π) (composeDyn ρ φ)
          (dummyAdversary n _ _) (dynHybridSim S) C Z κ z =
        SSP.advantage ((SSP.allocMachine SID b _).link (absorbDynHybrid C ρ Z κ z))
          (SSP.parFin fun _ : Fin (b + 1) => corruptRouter C (π κ C))
          (SSP.parFin fun _ : Fin (b + 1) => execMachine φ S κ C) := by
    simp only [advantage, SSP.advantage, exec_composeDyn_dummy, dynSessionRouter,
      SSP.eval_run_parFinLazy_eq_parFin_alloc _ b hb,
      eval_exec_composeDyn_dynHybridSim_eq_parFin ρ φ S C Z κ z hb]
  rw [hcongr]
  refine (SSP.advantage_parFin_le_sum (fun _ => corruptRouter C (π κ C))
    (fun _ => execMachine φ S κ C) _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  simp only [advantage, SSP.advantage, dynSessionHopEnv, exec, execMachine,
    dummyAdversary, Machine.liftRight_id, Machine.run_comp, Machine.link_id, ↓reduceIte,
    and_self]

end ExecutionBridge

/-! ### Dynamic-SID UC composition theorems -/

section Composition

/-- Dynamic-SID composition step for `EmulatesDummyWithin`, extending
`EmulatesDummyWithin.composeMulti` from fixed `Fin m` to an arbitrary `[DecidableEq SID]` with
lazy first-touch session creation (`dynHybridSim`).
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem, which remains open (`#11047`). -/
theorem EmulatesDummyWithin.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (composeDyn ρ π) (composeDyn ρ φ)
      (2 * pD + 1)
      (fun pZ κ => ((absorbPoly pZ pρ).eval κ + 1) •
        ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨dynHybridSim S_D, dynHybridSim_polyBounded hSD, fun C Z pZ hZ κ z => ?_⟩
  have habs := absorbDynHybrid_polyBounded C hρ hZ κ z
  refine (advantage_composeDyn_le_sum ρ π φ S_D C Z κ z habs).trans ?_
  calc ∑ j : Fin ((absorbPoly pZ pρ).eval κ + 1),
        advantage π φ (dummyAdversary n _ _) S_D C
          (dynSessionHopEnv C ρ π φ S_D Z κ z ((absorbPoly pZ pρ).eval κ) j) κ z
      ≤ ∑ _j : Fin ((absorbPoly pZ pρ).eval κ + 1), ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ :=
        Finset.sum_le_sum fun j _ =>
          hadv C _ _ (dynSessionHopEnv_polyBounded C hρ hπ hφ hSD hZ κ z j) κ z
    _ = ((absorbPoly pZ pρ).eval κ + 1) • ε (dynSessionHopPoly pZ pρ pπ pφ pD) κ := by
        simp [Finset.sum_const]

/-- Dynamic-SID concrete quantitative composition step for `EmulatesWithin` with lazy first-touch
session creation over an arbitrary `[DecidableEq SID]`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem, which remains open (`#11047`). -/
theorem EmulatesWithin.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (composeDyn ρ π) (composeDyn ρ φ)
      (Polynomial.X * (2 * g.comp (Polynomial.X + 1) + 1 + 1) +
        (2 * g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ κ =>
        ((absorbPoly (absorbPoly pZ pA) pρ).eval κ + 1) •
          ε 1 (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ (g.comp (Polynomial.X + 1))) κ) :=
  (EmulatesDummyWithin.composeDyn hρ hπ hφ h.emulatesDummyWithin_comp).emulatesWithin

/-- Dynamic-SID composition step for `Emulates` with lazy first-touch session creation over an
arbitrary `[DecidableEq SID]`: if `π` emulates `φ` and `ρ`, `π`, `φ` are polynomially call-bounded,
then `composeDyn ρ π` emulates `composeDyn ρ φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
theorem, which remains open (`#11047`). -/
theorem Emulates.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : Emulates π φ) :
    Emulates (composeDyn ρ π) (composeDyn ρ φ) := by
  obtain ⟨S_D, pD, hSD, hadv⟩ :=
    h _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  have hdummy : ∃ ε : Polynomial ℕ → ℕ → ℝ≥0,
      (∀ pZ, Negligible (ε pZ)) ∧ EmulatesDummyWithin π φ pD ε := by
    choose ε hε hε_adv using hadv
    exact ⟨ε, hε, S_D, hSD, fun C Z pZ hZ κ z => hε_adv pZ C Z hZ κ z⟩
  rcases hdummy with ⟨ε, hε, hD⟩
  refine (EmulatesDummyWithin.composeDyn hρ hπ hφ hD).emulatesWithin.emulates fun pA pZ => ?_
  have hneg : Negligible (ε (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ pD)) :=
    hε (dynSessionHopPoly (absorbPoly pZ pA) pρ pπ pφ pD)
  have hpoly : PolynomiallyBounded
      (fun κ => (absorbPoly (absorbPoly pZ pA) pρ).eval κ + 1) := by
    fun_prop
  simpa only [nsmul_eq_mul] using hneg.polynomiallyBounded_mul hpoly

/-- Dynamic-SID composition step for `Realizes`, replacing dynamically created instances of `F` in
`composeDyn ρ F.toProtocol` with a protocol `π` realizing `F`.
Adapts Corollary 23 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
corollary, which remains open (`#11047`). -/
theorem Realizes.composeDyn {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (h : Realizes π F) :
    Emulates (UC.composeDyn ρ π) (UC.composeDyn ρ F.toProtocol) :=
  Emulates.composeDyn hρ hπ hF h

/-- Dynamic-SID transitive hybrid replacement step for `Realizes`, this library's own call-bounded
emulation relation against an ideal functionality: if `π` realizes `F` and
`composeDyn ρ F.toProtocol` realizes `G`, then `composeDyn ρ π` realizes `G`.
Adapts Corollary 24 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions,
depth-1 dynamic sessions, and this library's call-bounded statistical model; not the full PPT ITM
corollary, which remains open (`#11047`). -/
theorem Realizes.composeDyn_trans {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR GQ GR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hπF : Realizes π F) (hρG : Realizes (UC.composeDyn ρ F.toProtocol) G) :
    Realizes (UC.composeDyn ρ π) G :=
  Emulates.trans (Realizes.composeDyn hρ hπ hF hπF) hρG

end Composition

/-! ### Eager deterministic dynamic-session router and `liftDynParty` laws -/

section EagerRouter

/-- Lifting a pure value through `liftDynParty` returns that value unchanged. -/
theorem liftDynParty_pure {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type} (a : α) :
    liftDynParty (SID := SID) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (pure a) = pure a := rfl

/-- `liftDynParty` commutes with monadic bind. -/
theorem liftDynParty_bind {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α β : Type}
    (p : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α)
    (k : α → ProbOracleComp (dynPartySpec SID n SubIn SubOut) β) :
    liftDynParty (NQ := NQ) (NR := NR) (p >>= k) =
      liftDynParty (NQ := NQ) (NR := NR) p >>= fun a => liftDynParty (NQ := NQ) (NR := NR) (k a) :=
  OracleComp.interpret_bind _ p k

/-- `liftDynParty` maps a subroutine party call `c` to `(c.sid, .inl (c.party, c.input))`. -/
theorem liftDynParty_query {SID : Type} {n : ℕ} {SubIn SubOut NQ NR : Type}
    (c : DynSessionCall SID n SubIn) :
    liftDynParty (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (ProbOracleComp.query (spec := dynPartySpec SID n SubIn SubOut) c) =
      ProbOracleComp.query (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
        (c.sid, Sum.inl (c.party, c.input)) :=
  OracleComp.interpret_query _ _

/-- `liftDynParty` leaves private sampling `ProbOracleComp.sample` unchanged. -/
theorem liftDynParty_sample {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α : Type} (p : ProbComp α) :
    liftDynParty (SID := SID) (n := n) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ) (NR := NR)
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  dsimp only [liftDynParty]
  exact (ProbOracleComp.interpret_sample _ _ p).trans (OracleComp.substitute_eq_interpret _ _).symm

/-- Eager deterministic dynamic-session router for a pure ideal functionality with initial state
`initSt`, party transition `onIn`, and backdoor transition `onBack`, sharing static corruption set
`C`. Replaces the lazy `Option`-wrapped `dynSessionRouter C (F.toProtocol κ C)` with a total state
function `SID → S` (`eval_run_corruptRouter_composeDyn_eq_eager`). -/
@[expose] def eagerDynSessionRouter {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S : Type}
    (C : Finset (Fin n)) (initSt : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S)
    (onBack : BackQ → S → BackR × S) :
    Machine OracleSpec.empty
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut
        (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR))) where
  State := SID → S
  init := pure fun _ => initSt
  handle
    | (sid, .inl (i, x)) => fun sub =>
      if i ∈ C then pure (none, sub)
      else
        let p := onIn i x (sub sid)
        pure (p.1, Function.update sub sid p.2)
    | (sid, .inr q) => fun sub =>
      let p := routedPure C onIn onBack q (sub sid)
      pure (p.1, Function.update sub sid p.2)

/-- Closed evaluation of `(eagerDynSessionRouter ...).runFrom` on a lifted private sample followed
by a continuation binds over `p.eval`. -/
theorem closeEval_runFrom_liftDynParty_sample_bind {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S α β : Type} (C : Finset (Fin n)) (initSt : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S)
    (onBack : BackQ → S → BackR × S)
    (p : ProbComp α) (k : α → ProbOracleComp (dynPartySpec SID n SubIn SubOut) β)
    (sub : SID → S) :
    Machine.closeEval
        ((eagerDynSessionRouter C initSt onIn onBack).runFrom
          (liftDynParty (ProbOracleComp.sample p >>= k)) sub) =
      p.eval.bind fun a =>
        Machine.closeEval
          ((eagerDynSessionRouter C initSt onIn onBack).runFrom (liftDynParty (k a)) sub) := by
  uc_norm [liftDynParty_bind, liftDynParty_sample]

/-- Evaluating a single party query against `eagerDynSessionRouter`. -/
theorem runFrom_eagerDynSessionRouter_query_inl {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S : Type} (C : Finset (Fin n)) (initSt : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S)
    (onBack : BackQ → S → BackR × S) (sid : SID) (i : Fin n) (x : SubIn) (sub : SID → S) :
    (eagerDynSessionRouter C initSt onIn onBack).runFrom
        (ProbOracleComp.query (sid, Sum.inl (i, x))) sub =
      if i ∈ C then pure (none, sub)
      else
        let p := onIn i x (sub sid)
        pure (p.1, Function.update sub sid p.2) := by
  uc_norm [eagerDynSessionRouter, StateT.run]

/-- Evaluating a single routed network query against `eagerDynSessionRouter`. -/
theorem runFrom_eagerDynSessionRouter_query_inr {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S : Type} (C : Finset (Fin n)) (initSt : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S)
    (onBack : BackQ → S → BackR × S) (sid : SID) (rq : RoutedNetQ n SubIn BackQ)
    (sub : SID → S) :
    (eagerDynSessionRouter C initSt onIn onBack).runFrom
        (ProbOracleComp.query (sid, Sum.inr rq)) sub =
      let p := routedPure C onIn onBack rq (sub sid)
      pure (p.1, Function.update sub sid p.2) := by
  uc_norm [eagerDynSessionRouter, StateT.run]

private theorem dynSessionRouter_toProtocol_handle_pure {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {initSt : F.State}
    {onIn : Fin n → SubIn → F.State → Option SubOut × F.State}
    {onBack : BackQ → F.State → BackR × F.State}
    (hinitF : F.init κ C = pure initSt)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (sid : SID) (q : Fin n × SubIn ⊕ RoutedNetQ n SubIn BackQ) (f : SID → Option F.State) :
    ((dynSessionRouter C (F.toProtocol κ C)).handle (sid, q)).run f =
      match q with
      | .inl (i, x) =>
        let p := if i ∈ C then (none, (f sid).getD initSt) else onIn i x ((f sid).getD initSt)
        pure (p.1, Function.update f sid (some p.2))
      | .inr rq =>
        let p := routedPure C onIn onBack rq ((f sid).getD initSt)
        pure (p.1, Function.update f sid (some p.2)) := by
  have hcr (st : F.State) :
      ((corruptRouter C (F.toProtocol κ C)).handle q).run st =
        match q with
        | .inl (i, x) => pure (if i ∈ C then (none, st) else onIn i x st)
        | .inr rq => pure (routedPure C onIn onBack rq st) := by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq <;> dsimp only
    · by_cases hi : i ∈ C
      · uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]
      · uc_norm [corruptRouter_handle_inl_of_notMem _ _ hi, IdealFunctionality.toProtocol, hi,
          ↓reduceIte, hIn]
    · by_cases hi : i ∈ C
      · uc_norm! [corruptRouter_handle_inr_inl_of_mem _ _ hi, IdealFunctionality.toProtocol,
          routedPure_inl, hi, ↓reduceIte, hIn]
      · uc_norm! [corruptRouter_handle_inr_inl_of_notMem _ _ hi, routedPure_inl, hi, ↓reduceIte]
    · uc_norm [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, routedPure_inr, hBack]
  uc_norm! [dynSessionRouter, parFinLazy_handle_eq_lazyInit]
  dsimp only [lazyInit]
  cases f sid with
  | none =>
    change _ <$> (ProbOracleComp.sample (F.init κ C) >>= fun st =>
      (fun x => (x.1, some x.2)) <$> ((corruptRouter C (F.toProtocol κ C)).handle q).run st) = _
    uc_norm [hinitF, hcr initSt]
    cases q <;> rfl
  | some st =>
    change _ <$> (pure st >>= fun st =>
      (fun x => (x.1, some x.2)) <$> ((corruptRouter C (F.toProtocol κ C)).handle q).run st) = _
    uc_norm [hcr st]
    cases q <;> rfl

/-- Running any program against the lazy `dynSessionRouter C (F.toProtocol κ C)` of a pure ideal
functionality `F` intertwines exactly with `eagerDynSessionRouter C initSt onIn onBack`. -/
theorem runFrom_dynSessionRouter_eq_eager {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR α β : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {initSt : F.State}
    {onIn : Fin n → SubIn → F.State → Option SubOut × F.State}
    {onBack : BackQ → F.State → BackR × F.State}
    (hinitF : F.init κ C = pure initSt)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (prog : ProbOracleComp (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut
      (RoutedNetQ n SubIn BackQ) (RoutedNetR SubOut BackR))) α)
    (f : SID → Option F.State) (g : SID → F.State)
    (hfg : ∀ sid, (f sid).getD initSt = g sid)
    (k₁ : α × (SID → Option F.State) → ProbOracleComp OracleSpec.empty β)
    (k₂ : α × (SID → F.State) → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ a f' g', (∀ sid, (f' sid).getD initSt = g' sid) → k₁ (a, f') = k₂ (a, g')) :
    ((dynSessionRouter C (F.toProtocol κ C)).runFrom prog f >>= k₁) =
      ((eagerDynSessionRouter C initSt onIn onBack).runFrom prog g >>= k₂) := by
  refine Machine.runFrom_intertwine (dynSessionRouter C (F.toProtocol κ C))
    (eagerDynSessionRouter C initSt onIn onBack) (fun _ => True)
    (fun f' g' => ∀ sid, (f' sid).getD initSt = g' sid)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog)
    f g hfg k₁ k₂ hk fun ⟨sid, q⟩ (f' : SID → Option F.State) (g' : SID → F.State)
      _ _ _ (hR : ∀ j, (f' j).getD initSt = g' j) hcont => ?_
  have hupd (v : F.State) (j : SID) :
      (Function.update f' sid (some v) j).getD initSt = Function.update g' sid v j := by
    by_cases hj : j = sid <;> simp [Function.update, hj, hR j]
  rcases q with ⟨i, x⟩ | rq
  · by_cases hi : i ∈ C
    · uc_norm [dynSessionRouter_toProtocol_handle_pure F κ C hinitF hIn hBack,
        eagerDynSessionRouter, hi, ↓reduceIte, hR sid]
      exact hcont none _ g' fun j =>
        (hupd (g' sid) j).trans (congrFun (Function.update_eq_self sid g') j)
    · uc_norm [dynSessionRouter_toProtocol_handle_pure F κ C hinitF hIn hBack,
        eagerDynSessionRouter, hi, ↓reduceIte, hR sid]
      exact hcont _ _ _ (hupd _)
  · uc_norm [dynSessionRouter_toProtocol_handle_pure F κ C hinitF hIn hBack,
      eagerDynSessionRouter, hR sid]
    exact hcont _ _ _ (hupd _)

/-- Replacing the lazy `dynSessionRouter` of `composeDyn ρ F.toProtocol` with
`eagerDynSessionRouter` preserves exact execution distribution for every pure ideal functionality
`F` and every environment program `prog`. -/
theorem eval_run_corruptRouter_composeDyn_eq_eager {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut BackQ BackR : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {initSt : F.State}
    {onIn : Fin n → SubIn → F.State → Option SubOut × F.State}
    {onBack : BackQ → F.State → BackR × F.State}
    (hinitF : F.init κ C = pure initSt)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (prog : ProbOracleComp (execSpec n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn BackQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR))) Bool) :
    ((corruptRouter C (composeDyn ρ F.toProtocol κ C)).run prog).eval =
      ((corruptRouter C ((dynHybridWrap (ρ κ C)).comp
        (eagerDynSessionRouter C initSt onIn onBack))).run prog).eval := by
  simp only [composeDyn, corruptRouter_comp, Machine.run_comp]
  simp only [Machine.run, Machine.link]
  refine congrArg (ProbComp.eval ∘ Machine.closeProgram) ?_
  have h1 : (dynSessionRouter (SID := SID) C (F.toProtocol κ C)).init = pure (fun _ => none) := rfl
  have h2 : (eagerDynSessionRouter (SID := SID) C initSt onIn onBack).init =
      pure (fun _ => initSt) := rfl
  uc_norm [h1, h2]
  refine bind_congr fun sH => (map_eq_pure_bind _ _).trans <|
    (runFrom_dynSessionRouter_eq_eager (SID := SID) F κ C hinitF hIn hBack
      ((routeCorrupt C (dynHybridWrap (ρ κ C))).runFrom prog sH) (fun _ => none)
      (fun _ => initSt) (fun _ => rfl) (fun p => pure p.1.1) (fun p => pure p.1.1)
      (fun _ _ _ _ => rfl)).trans (map_eq_pure_bind _ _).symm

end EagerRouter

end Cslib.Crypto.Protocols.UC
