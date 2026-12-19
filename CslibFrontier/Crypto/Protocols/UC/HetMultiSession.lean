/-
Copyright (c) 2026 Karn Seth, Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.SSP.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Heterogeneous multi-session universal composition for a fixed session family

This module proves fixed-arity heterogeneous multi-session composition steps for this library's own
call-bounded, static-corruption port-model emulation notions (`UC.EmulatesDummyWithin`,
`UC.Emulates`, `UC.Realizes`), where each subroutine session `j : Fin m` of a calling hybrid
protocol may carry its own party input/output types (`SubIn j`, `SubOut j`) and its own real/ideal
network message types (`NQ₁ j`, `NR₁ j` and `NQ₂ j`, `NR₂ j`), via explicit parallel simulation
and the dependent multi-session state-separating hybrid bound `SSP.advantage_parFinDep_le_sum`
[BrzuskaDFKK2018].

## Scope and relation to [Canetti2020]

These results adapt Theorem 22, Corollaries 23–24, and Section 6.3 of [Canetti2020] to a **fixed
number `m` of sessions chosen in advance; not dynamic session creation; this is not the full
Theorem 22** (remaining dynamic-spawning and PPT runtime gaps tracked under #5293). Specifically:

1. **Fixed `Fin m` session family vs. dynamic `SID` spawning and `#8665`.** In Theorem 22 of
   [Canetti2020] (JACM p. 28:58; ePrint 2000/067, rev. February 11, 2020, p. 61), a calling
   protocol dynamically spawns `poly(κ)` subroutine sessions indexed by bitstring session
   identifiers across a recursive ITI call tree. The existing homogeneous construction in
   `CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession` (#8665) handles lazy first-touch
   creation over arbitrary `[DecidableEq SID]` identifiers for depth-1 instances of one shared
   subroutine protocol. Here `m : ℕ` is a fixed finite arity (`Fin m`) of depth-1 heterogeneous
   subroutine sessions (universally quantified over `{m : ℕ}` in every theorem); combining
   heterogeneous interfaces with lazy `SID` allocation or recursive ITI spawning is outside scope
   here (#5293).
2. **Heterogeneous §6.3 families with tagged sigma network replies.** In Section 6.3 of
   [Canetti2020] (JACM p. 28:67; ePrint 2000/067, rev. February 11, 2020, p. 70), distinct session
   identifiers may invoke distinct protocols and functionalities. Here the party count `n` is
   shared, while each session `j : Fin m` carries its own `(SubIn j, SubOut j)` and `(NQ j, NR j)`
   with composed network replies `NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))`
   carrying the session tag `j` (whereas `CslibFrontier.Crypto.Protocols.UC.MultiSession` uses an
   untagged reply type for constant interfaces).
3. **Per-activation machine budgets and total environment budget vs. PPT ITMs and §4.4.**
   `HetMultiHybridProtocol.PolyBounded`, `Protocol.PolyBounded`, and `Adversary.PolyBounded` bound
   oracle calls and private samples per activation (and during initial state sampling), whereas
   `Environment.PolyBounded` bounds the total number of oracle calls and private samples made by the
   environment over the whole interaction `Z κ z` (see `Cslib.Crypto.Protocols.UC.Emulates`). Pure
   computation, state size, and message length remain unbounded (#5293). By contrast, Section 4.4
   of [Canetti2020] (JACM p. 28:48; ePrint p. 50) defines statistical emulation with unbounded
   computation and quantitative running-time simulation overhead, and Theorem 22 is proved for PPT
   ITMs; no implication to or from Canetti's PPT or Section 4.4 notions is established here.
4. **Static same-party corruptions `C : Finset (Fin n)` vs. adaptive per-identity corruptions.**
   The calling protocol `ρ κ C` and all `m` subroutine sessions `corruptRouter C (σ j κ C)` share
   the same static corruption set `C`, fixed prior to execution.
5. **Typed ports as structural analogue of Canetti's runtime checks.** Canetti enforces subroutine
   isolation, subroutine-extended session addressing, and `(π, φ, ξ)`-compliance dynamically at
   runtime via ITI identity/PID/SID checks and the control function. In this model, those runtime
   checks have a static type-level analogue: closed `Machine OracleSpec.empty` encapsulation inside
   `SSP.parFinDep`, indexed network ports (`HetMultiNetQ.sub j q`), and typed subroutine party
   ports (`HetSubSessionCall m n SubIn`, unrestricted corresponding to `ξ = univ`).

Unlike the single-session theorem (`m = 1` in `UC.Emulates.compose`), where only `hρ` needs a
polynomial call budget, for `m ≥ 2` the single-hop hybrid distinguisher `hetSessionHopEnv`
internally simulates both real sessions `π j` (`j > j₀`) and ideal simulated sessions `(φ j, S j)`
(`j < j₀`), so polynomial call budgets on both `π` and `φ` (`hπ`, `hφ`) are essential—matching
Canetti's hypothesis that `ρ`, `π`, and `φ` are all bounded protocols.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HetSubSessionCall`: named record selecting a target subroutine
  session `session : Fin m`, party `party : Fin n`, and session-typed input `SubIn session`.
* `Cslib.Crypto.Protocols.UC.hetMultiPartySpec`,
  `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol.PolyBounded`: heterogeneous multi-session
  hybrid protocols.
* `Cslib.Crypto.Protocols.UC.HetMultiNetQ`: composed network request port tagging outer vs.
  per-session subroutine traffic (paired with the sum-sigma reply type
  `NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))`).
* `Cslib.Crypto.Protocols.UC.hetSessionSpec`,
  `Cslib.Crypto.Protocols.UC.hetSessionRouter`,
  `Cslib.Crypto.Protocols.UC.liftHetMultiParty`: `m` isolated static-corruption sessions via
  `SSP.parFinDep` and lifting of subroutine party calls.
* `Cslib.Crypto.Protocols.UC.MultiReplyPkg`, `Cslib.Crypto.Protocols.UC.pkgMultiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.pkgComposeHetFamily`, `Cslib.Crypto.Protocols.UC.pkgMultiHybridSim`,
  `Cslib.Crypto.Protocols.UC.pkgAbsorbHetMultiHybrid`: single reply-packaging engine shared between
  the tagged heterogeneous API and the untagged homogeneous `MultiSession` compatibility layer.
* `Cslib.Crypto.Protocols.UC.hetReplyPkg`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.hetMultiHybridSim`,
  `Cslib.Crypto.Protocols.UC.absorbHetMultiHybrid`,
  `Cslib.Crypto.Protocols.UC.hetSessionHopEnv`: tagged heterogeneous specialization of the
  packaged engine.
* `Cslib.Crypto.Protocols.UC.sessionUnitPoly`, `Cslib.Crypto.Protocols.UC.sessionHopPoly`:
  explicit polynomial budget bounds for single-hop environments.

## Main results

* `Cslib.Crypto.Protocols.UC.liftHetMultiParty_map`,
  `Cslib.Crypto.Protocols.UC.liftHetMultiParty_bind`,
  `Cslib.Crypto.Protocols.UC.liftHetMultiParty_query_inl`,
  `Cslib.Crypto.Protocols.UC.liftHetMultiParty_query_inr`,
  `Cslib.Crypto.Protocols.UC.liftHetMultiParty_sample`: interface laws for lifting
  subroutine party-port programs (`liftHetMultiParty`) over maps, binds, private coins, and calls.
* `Cslib.Crypto.Protocols.UC.exec_composeHetFamily_dummy`: running `composeHetFamily ρ π` with
  the dummy adversary equals running `hetSessionRouter` against `absorbHetMultiHybrid`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pkgComposeHetFamily_pkgMultiHybridSim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_hetMultiHybridSim`,
  `Cslib.Crypto.Protocols.UC.hetMultiHybridSim_eq_pkg`: running the composed protocol with the
  parallel simulator has the same output distribution as running `m` parallel ideal-world
  executions against the absorbed environment (with `hetMultiHybridSim` reduced definitionally to
  `pkgMultiHybridSim`).
* `Cslib.Crypto.Protocols.UC.advantage_pkgComposeHetFamily_le_sum_of_bound`,
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_le_sum`: telescoping hybrid bounds.
* `Cslib.Crypto.Protocols.UC.absorbHetMultiHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.pkgComposeHetFamily_polyBounded`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_polyBounded`,
  `Cslib.Crypto.Protocols.UC.pkgMultiHybridSim_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.pkgMultiHybridSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hetMultiHybridSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hetSessionHopEnv_polyBounded`: call-budget bounds.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.pkgComposeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.pkgComposeHetFamily`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeHetFamily_trans`: fixed-session composition steps
  for `UC.EmulatesDummyWithin`, `UC.Emulates`, and `UC.Realizes` (shared with `MultiSession`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59), Section 6.2 (hybrid proof,
  pp. 28:59–28:67), and Section 6.3 (heterogeneous families, p. 28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 65, 70.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFinDep` and
  `SSP.advantage_parFinDep_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Ports, heterogeneous hybrid protocols, and session routing -/

/-- A subroutine party-port call from a heterogeneous multi-session hybrid protocol: delivers
`input : SubIn session` to party `party` of subroutine session `session`. -/
structure HetSubSessionCall (m n : ℕ) (SubIn : Fin m → Type) : Type where
  /-- Target subroutine session index (`0 ≤ session < m`). -/
  session : Fin m
  /-- Target party port index (`0 ≤ party < n`) in that subroutine session. -/
  party : Fin n
  /-- Input (or poll token) delivered to `(session, party)`. -/
  input : SubIn session

instance {m n : ℕ} {SubIn : Fin m → Type} [∀ j, DecidableEq (SubIn j)] :
    DecidableEq (HetSubSessionCall m n SubIn)
  | ⟨s₁, p₁, i₁⟩, ⟨s₂, p₂, i₂⟩ =>
    if hs : s₁ = s₂ then by
      subst hs
      exact if hp : p₁ = p₂ then
        if hi : i₁ = i₂ then isTrue (by subst hp hi; rfl)
        else isFalse fun h => hi (by cases h; rfl)
      else isFalse fun h => hp (by cases h; rfl)
    else isFalse fun h => hs (by cases h; rfl)

/-- The party-port interface of `m` heterogeneous subroutine sessions of `n` parties: each
`HetSubSessionCall` receives an optional output of type `SubOut c.session`. -/
@[expose] def hetMultiPartySpec (m n : ℕ) (SubIn SubOut : Fin m → Type) :
    HetSubSessionCall m n SubIn → Type :=
  fun c => Option (SubOut c.session)

/-- An `n`-party protocol in the heterogeneous multi-session hybrid model of `m` subroutine
sessions with session-indexed party inputs `SubIn` and outputs `SubOut`. -/
abbrev HetMultiHybridProtocol (m n : ℕ) (In Out NetQ NetR : Type)
    (SubIn SubOut : Fin m → Type) : Type 1 :=
  ℕ → Finset (Fin n) →
    Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)

/-- Every activation of the heterogeneous multi-session hybrid protocol at security parameter `κ`
makes at most `p.eval κ` calls, counting private samples and subroutine calls. -/
@[expose] def HetMultiHybridProtocol.PolyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- Network-side query to a heterogeneous multi-session composed protocol: either a query to the
calling protocol `ρ`'s own network port, or a query to subroutine session `session`'s routed
network port. -/
inductive HetMultiNetQ (m : ℕ) (NetQ : Type) (SubRoutedQ : Fin m → Type) : Type
  /-- A query directed to the outer calling protocol `ρ`'s own network port. -/
  | outer (query : NetQ)
  /-- A query directed to subroutine session `session`'s routed network port. -/
  | sub (session : Fin m) (query : SubRoutedQ session)

instance {m : ℕ} {NetQ : Type} {SubRoutedQ : Fin m → Type}
    [DecidableEq NetQ] [∀ j, DecidableEq (SubRoutedQ j)] :
    DecidableEq (HetMultiNetQ m NetQ SubRoutedQ)
  | .outer q₁, .outer q₂ =>
    if h : q₁ = q₂ then isTrue (h ▸ rfl) else isFalse fun hh => h (by cases hh; rfl)
  | .outer _, .sub _ _ => isFalse fun h => by cases h
  | .sub _ _, .outer _ => isFalse fun h => by cases h
  | .sub j₁ q₁, .sub j₂ q₂ =>
    if hj : j₁ = j₂ then by
      subst hj
      exact if hq : q₁ = q₂ then isTrue (hq ▸ rfl) else isFalse fun h => hq (by cases h; rfl)
    else isFalse fun h => hj (by cases h; rfl)

/-- The combined interface of `m` heterogeneous subroutine sessions. -/
abbrev hetSessionSpec {m : ℕ} (n : ℕ) (SubIn SubOut NQ NR : Fin m → Type) :=
  SSP.depSessionSpec fun j : Fin m => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)

/-- Parallel router for `m` independent heterogeneous subroutine sessions sharing the static
corruption set `C`. Each session `j : Fin m` owns its private state inside `SSP.parFinDep`. -/
@[expose] def hetSessionRouter {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    (σ : (j : Fin m) →
      Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j))) :
    Machine OracleSpec.empty
      (hetSessionSpec n SubIn SubOut
        (fun j => RoutedNetQ n (SubIn j) (NQ j))
        (fun j => RoutedNetR (SubOut j) (NR j))) :=
  SSP.parFinDep fun j => corruptRouter C (σ j)

/-- A program calling only the heterogeneous multi-session subroutine party port, lifted to call
the `m`-session interface `hetSessionSpec`. -/
@[expose] def liftHetMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    ProbOracleComp (hetSessionSpec n SubIn SubOut NQ NR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (hetSessionSpec n SubIn SubOut NQ NR)) (Sum.inl k))
      fun c : HetSubSessionCall m n SubIn => ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut NQ NR)
        ⟨c.session, Sum.inl (c.party, c.input)⟩)
    program

/-- Mapping over a heterogeneous multi-session party-interface program commutes with
`liftHetMultiParty`. -/
theorem liftHetMultiParty_map {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (f : α → β) (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (f <$> program) = f <$> liftHetMultiParty program :=
  OracleComp.interpret_map _ _ _

/-- Binding over a heterogeneous multi-session party-interface program commutes with
`liftHetMultiParty`. -/
theorem liftHetMultiParty_bind {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (p : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α)
    (k : α → ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) β) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (p >>= k) =
      liftHetMultiParty p >>= fun a => liftHetMultiParty (k a) := by
  rw [liftHetMultiParty]; erw [OracleComp.interpret_bind]; rfl

/-- `liftHetMultiParty` preserves random-coin queries `.inl k`. -/
theorem liftHetMultiParty_query_inl {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} (k : ℕ) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (hetMultiPartySpec m n SubIn SubOut)) (.inl k)) =
      OracleComp.query
        (spec := probOracleSpec
          (SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
        (.inl k) := by
  rw [liftHetMultiParty]; erw [OracleComp.interpret_query]

/-- `liftHetMultiParty` routes a subroutine party query `c` to session `c.session`. -/
theorem liftHetMultiParty_query_inr {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    (c : HetSubSessionCall m n SubIn) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (hetMultiPartySpec m n SubIn SubOut)) (.inr c)) =
      OracleComp.query
        (spec := probOracleSpec
          (SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
        (.inr ⟨c.session, Sum.inl (c.party, c.input)⟩) := by
  rw [liftHetMultiParty]; erw [OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]; rfl

/-- `liftHetMultiParty` preserves private-coin samples `ProbOracleComp.sample p`. -/
theorem liftHetMultiParty_sample {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (p : ProbComp α) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
        (ProbOracleComp.sample (spec := hetMultiPartySpec m n SubIn SubOut) p) =
      ProbOracleComp.sample p := by
  change OracleComp.interpret _ (ProbOracleComp.sample p) = _
  rw [ProbOracleComp.interpret_sample, ← OracleComp.substitute_eq_interpret]
  rfl

/-- Packaging of per-session routed network replies `RoutedNetR (SubOut j) (NR j)` into an outer
composed reply summand `OuterR`, shared between tagged heterogeneous and untagged homogeneous
multi-session composition. -/
structure MultiReplyPkg (m : ℕ) (SubOut NR : Fin m → Type) (OuterR : Type) : Type where
  /-- Embed session `j`'s routed network reply into `OuterR`. -/
  inj : (j : Fin m) → RoutedNetR (SubOut j) (NR j) → OuterR
  /-- Project an `OuterR` value back to session `j`'s routed network reply. -/
  proj : (j : Fin m) → OuterR → RoutedNetR (SubOut j) (NR j)
  /-- Projecting an injected session `j` reply recovers the original reply. -/
  proj_inj : ∀ (j : Fin m) (r : RoutedNetR (SubOut j) (NR j)), proj j (inj j r) = r

/-- Tagged sigma reply packaging for heterogeneous multi-session composition. -/
@[expose] def hetReplyPkg (m : ℕ) (SubOut NR : Fin m → Type) :
    MultiReplyPkg m SubOut NR ((i : Fin m) × RoutedNetR (SubOut i) (NR i)) where
  inj j r := ⟨j, r⟩
  proj j
    | ⟨i, r⟩ => if h : i = j then h ▸ r else .inl none
  proj_inj _ _ := dite_eq_left rfl

/-- Wrap a heterogeneous multi-session hybrid protocol machine using an arbitrary reply injection
`inj`. -/
@[expose] def pkgMultiHybridWrap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (hetSessionSpec n SubIn SubOut NQ NR)
      (protocolSpec n In Out (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => liftHetMultiParty ((M.handle (.inl p)).run s)
    | .inr (.outer q) => fun s => liftHetMultiParty ((Sum.inl <$> M.handle (.inr q)).run s)
    | .inr (.sub j q) => StateT.lift ((fun r => Sum.inr (inj j r)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, Sum.inr q⟩)

/-- Packaged heterogeneous multi-session subroutine replacement over reply packaging `P`. -/
@[expose] def pkgComposeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) :
    Protocol n In Out
      (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
      (NetR ⊕ OuterR) :=
  fun κ C => (pkgMultiHybridWrap P.inj (ρ κ C)).comp (hetSessionRouter C fun j => σ j κ C)

/-- Absorbed heterogeneous hybrid distinguisher parameterized by reply packaging `P`. -/
@[expose] def pkgAbsorbHetMultiHybrid {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR)
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ i))
        (fun i => RoutedNetR (SubOut i) (NR i)))
      Bool :=
  (routeCorrupt C (pkgMultiHybridWrap P.inj (ρ κ C))).link (Z κ z)

/-- Heterogeneous multi-session subroutine replacement: the hybrid protocol `ρ` with its `m`
subroutine sessions answered by the independent heterogeneous protocol family `σ` behind
`hetSessionRouter C`, sharing the same parties and static corruption set `C`. -/
@[expose] def composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) :
    Protocol n In Out
      (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))) :=
  pkgComposeHetFamily (hetReplyPkg m SubOut NR) ρ σ

/-! ### Heterogeneous multi-session simulator, absorbed hybrid, and single-hop environment -/

/-- Project an outer composed reply to session `j`'s routed network reply via `P.proj j`. -/
private def pkgSubReply {m : ℕ} {Out NetR : Type} {SubOut NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (j : Fin m) :
    RoutedNetR Out (NetR ⊕ OuterR) → RoutedNetR (SubOut j) (NR j)
  | .inr (.inr r) => P.proj j r
  | _ => .inl none

private def liftPkgMultiSubNet {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR α : Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    ProbOracleComp
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
        (RoutedNetR Out (NetR ⊕ OuterR))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
          (RoutedNetR Out (NetR ⊕ OuterR))))
        (Sum.inl k))
      fun q => pkgSubReply P j <$> ProbOracleComp.query
        (spec := netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
          (RoutedNetR Out (NetR ⊕ OuterR)))
        (.inr (.sub j q)))
    program

private def pkgMultiHybridSimMachine {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j)))) :
    Machine
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₂)))
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₁))) where
  State := (j : Fin m) → (S j).State
  init := OracleComp.pi fun j => (S j).init
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₂))) (.inl p))
    | .inr (.outer q) => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₂))) (.inr (.outer q)))
    | .inr (.sub j q) => fun s =>
        liftPkgMultiSubNet P₂ j
          ((fun x => (Sum.inr (Sum.inr (P₁.inj j x.1)), Function.update s j x.2)) <$>
            ((S j).handle q).run (s j))

/-- Packaged parallel simulator for `pkgComposeHetFamily P₁ ρ π` against
`pkgComposeHetFamily P₂ ρ φ`. -/
def pkgMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))) :
    Adversary n
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁))
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₂)) :=
  fun κ C => pkgMultiHybridSimMachine P₁ P₂ fun j => S j κ C

/-- The composed simulator for `composeHetFamily ρ π` against `composeHetFamily ρ φ`, running an
independent simulator `S j` for each heterogeneous subroutine session `j : Fin m`. -/
def hetMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))) :
    Adversary n
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i)))) :=
  pkgMultiHybridSim (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S

/-- Definitional bridge identifying `hetMultiHybridSim` with `pkgMultiHybridSim`. -/
theorem hetMultiHybridSim_eq_pkg {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))) :
    hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S =
      pkgMultiHybridSim (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S := by
  rfl

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the `m`-session
heterogeneous subroutine interface. -/
@[expose] def absorbHetMultiHybrid {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i)))))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ i))
        (fun i => RoutedNetR (SubOut i) (NR i)))
      Bool :=
  pkgAbsorbHetMultiHybrid (hetReplyPkg m SubOut NR) C ρ Z κ z

/-- Packaged single-hop reduction environment for session `j₀` over reply packaging `P`. -/
private def pkgSessionHopEnv {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁)
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁)))
    (j₀ : Fin m) :
    Environment n (SubIn j₀) (SubOut j₀)
      (RoutedNetQ n (SubIn j₀) (NQ₁ j₀)) (RoutedNetR (SubOut j₀) (NR₁ j₀)) :=
  fun κ z =>
    SSP.hybridDistinguisherDep
      (fun j => corruptRouter C (π j κ C))
      (fun j => execMachine (φ j) (S j) κ C)
      (pkgAbsorbHetMultiHybrid P₁ C ρ Z κ z)
      j₀

/-- Single-hop reduction environment for heterogeneous session `j₀`: runs ideal simulated sessions
`(φ j, S j)` for `j < j₀`, forwards session `j₀` externally, and runs real sessions `π j` for
`j > j₀`. -/
def hetSessionHopEnv {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (j₀ : Fin m) :
    Environment n (SubIn j₀) (SubOut j₀)
      (RoutedNetQ n (SubIn j₀) (NQ₁ j₀)) (RoutedNetR (SubOut j₀) (NR₁ j₀)) :=
  pkgSessionHopEnv (hetReplyPkg m SubOut NR₁) C ρ π φ S Z j₀

/-- Definitional unfolding of `hetSessionHopEnv` as `SSP.hybridDistinguisherDep` over
`absorbHetMultiHybrid`. -/
theorem hetSessionHopEnv_apply {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (j₀ : Fin m) (κ : ℕ) (z : List Bool) :
    hetSessionHopEnv C ρ π φ S Z j₀ κ z =
      SSP.hybridDistinguisherDep
        (fun j => corruptRouter C (π j κ C))
        (fun j => execMachine (φ j) (S j) κ C)
        (absorbHetMultiHybrid C ρ Z κ z) j₀ := by
  rfl

/-- Polynomial dominating both a real session `corruptRouter C (π j κ C)` (`pπ`) and an ideal
simulated session `execMachine (φ j) (S j) κ C` (`(pD + 1) * (pφ + 1) + pφ`). -/
@[expose] noncomputable def sessionUnitPoly (pπ pφ pD : Polynomial ℕ) : Polynomial ℕ :=
  pπ + ((pD + 1) * (pφ + 1) + pφ)

/-- Polynomial call-budget bound for single-hop hybrid distinguishers (`hetSessionHopEnv`). -/
@[expose] noncomputable def sessionHopPoly (m : ℕ) (pZ pρ pπ pφ pD : Polynomial ℕ) :
    Polynomial ℕ :=
  absorbPoly (absorbPoly pZ pρ) (Polynomial.C m * sessionUnitPoly pπ pφ pD)

/-! ### Execution identities -/

private theorem exec_pkgComposeHetFamily_dummy {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR)))
    (κ : ℕ) (z : List Bool) :
    exec (pkgComposeHetFamily P ρ π) (dummyAdversary n _ _) C Z κ z =
      (hetSessionRouter C fun j => π j κ C).run (pkgAbsorbHetMultiHybrid P C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, pkgComposeHetFamily, corruptRouter_comp, pkgAbsorbHetMultiHybrid]

/-- Running `composeHetFamily ρ π` with the dummy adversary is running `hetSessionRouter` against
`absorbHetMultiHybrid`. -/
theorem exec_composeHetFamily_dummy {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i)))))
    (κ : ℕ) (z : List Bool) :
    exec (composeHetFamily ρ π) (dummyAdversary n _ _) C Z κ z =
      (hetSessionRouter C fun j => π j κ C).run (absorbHetMultiHybrid C ρ Z κ z) :=
  exec_pkgComposeHetFamily_dummy (hetReplyPkg m SubOut NR) ρ π C Z κ z

section Swap

private def liftHetSessionNet {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ i))
        (fun i => RoutedNetR (SubOut i) (NR i))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i))))
        (Sum.inl k))
      fun q => ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i)))
        ⟨j, Sum.inr q⟩)
    program

private def parLiftHetAdversary {m n : ℕ} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j)))) :
    Machine
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
        (fun i => RoutedNetR (SubOut i) (NR₂ i)))
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
        (fun i => RoutedNetR (SubOut i) (NR₁ i))) where
  State := (j : Fin m) → (S j).State
  init := OracleComp.pi fun j => (S j).init
  handle
    | ⟨j, .inl p⟩ => StateT.lift (ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
          (fun i => RoutedNetR (SubOut i) (NR₂ i)))
        ⟨j, Sum.inl p⟩)
    | ⟨j, .inr q⟩ => fun s =>
        liftHetSessionNet j ((fun x => (x.1, Function.update s j x.2)) <$>
          ((S j).handle q).run (s j))

private theorem runFrom_parLiftHetAdversary_liftHetMultiParty {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {α : Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α)
    (s : (parLiftHetAdversary S).State) :
    (parLiftHetAdversary S).runFrom (liftHetMultiParty program) s =
      (fun a => (a, s)) <$> liftHetMultiParty program := by
  refine Machine.runFrom_interpret_of_forward (parLiftHetAdversary S) _ _ (fun q s => ?_) program s
  cases q with
  | inl k => exact runFrom_query_sample _ k s
  | inr c => simp only [sumHandler, parLiftHetAdversary]; rfl

private theorem liftHetSessionNet_map {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (j : Fin m) (f : α → β) (p : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    liftHetSessionNet j (f <$> p) = f <$> liftHetSessionNet j p := OracleComp.interpret_map _ _ _

private theorem pkgMultiHybridWrap_handle_inl {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (p : Fin n × In) (s : M.State) :
    ((pkgMultiHybridWrap (NQ := NQ) (NR := NR) inj M).handle (.inl p)).run s =
      liftHetMultiParty ((M.handle (.inl p)).run s) := rfl

private theorem pkgMultiHybridWrap_handle_inr_outer {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (s : M.State) :
    ((pkgMultiHybridWrap (NQ := NQ) (NR := NR) inj M).handle (.inr (.outer q))).run s =
      (fun p => (Sum.inl p.1, p.2)) <$> liftHetMultiParty ((M.handle (.inr q)).run s) := by
  change liftHetMultiParty ((Sum.inl <$> M.handle (.inr q)).run s) = _
  rw [StateT.run_map, liftHetMultiParty_map]

private theorem pkgMultiHybridWrap_handle_inr_sub {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (j : Fin m) (q : NQ j) (s : M.State) :
    ((pkgMultiHybridWrap (NR := NR) inj M).handle (.inr (.sub j q))).run s =
      (fun a => (Sum.inr (inj j a), s)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, Sum.inr q⟩ := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift_map]

private theorem pkgMultiHybridSimMachine_handle_inl {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (p : Fin n × In) (s : (pkgMultiHybridSimMachine P₁ P₂ S).State) :
    ((pkgMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S).handle (.inl p)).run s =
      (fun a => (outerReply a, s)) <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₂))) (.inl p) := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift_map]

private theorem pkgMultiHybridSimMachine_handle_inr_outer {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (q : NetQ) (s : (pkgMultiHybridSimMachine P₁ P₂ S).State) :
    ((pkgMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S).handle (.inr (.outer q))).run s =
      (fun a => (outerReply a, s)) <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ OuterR₂))) (.inr (.outer q)) := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift_map]

private theorem pkgMultiHybridSimMachine_handle_inr_sub {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (j : Fin m) (q : RoutedNetQ n (SubIn j) (NQ₁ j))
    (s : (pkgMultiHybridSimMachine P₁ P₂ S).State) :
    ((pkgMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S).handle (.inr (.sub j q))).run s =
      (fun x => (Sum.inr (Sum.inr (P₁.inj j x.1)), Function.update s j x.2)) <$>
        liftPkgMultiSubNet P₂ j (((S j).handle q).run (s j)) :=
  OracleComp.interpret_map _ _ _

private theorem runFrom_routeCorrupt_liftNet_liftPkgMultiSubNet {m n : ℕ}
    {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {OuterR α : Type}
    (P : MultiReplyPkg m SubOut NR OuterR)
    (C : Finset (Fin n))
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α)
    (s : M.State) :
    (routeCorrupt C
        (pkgMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ i))
          (NR := fun i => RoutedNetR (SubOut i) (NR i)) P.inj M)).runFrom
        (liftNet (liftPkgMultiSubNet P j program)) s =
      (fun a => (a, s)) <$> liftHetSessionNet j program := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram, liftPkgMultiSubNet, OracleComp.interpret_interpret,
    liftHetSessionNet]
  refine Machine.runFrom_interpret_of_forward
    (routeCorrupt C (pkgMultiHybridWrap P.inj M)) _ _ (fun q s => ?_) program s
  cases q with
  | inl k => simpa only [OracleComp.interpret_query] using runFrom_query_sample _ k s
  | inr q =>
    simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query, Machine.runFrom_map,
      Machine.runFrom_query]
    change Prod.map (pkgSubReply P j) _root_.id <$>
      ((Sum.inr <$> StateT.lift ((fun r => Sum.inr (P.inj j r)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i))) ⟨j, Sum.inr q⟩)).run s) = _
    uc_norm [bind_pure_comp, pkgSubReply, P.proj_inj]

private theorem parLiftHetAdversary_handle_inr {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (j : Fin m) (q : RoutedNetQ n (SubIn j) (NQ₁ j)) (s : (parLiftHetAdversary S).State) :
    ((parLiftHetAdversary S).handle ⟨j, Sum.inr q⟩).run s =
      liftHetSessionNet j ((fun x => (x.1, Function.update s j x.2)) <$>
        ((S j).handle q).run (s j)) := rfl

private theorem het_handle_swap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (C : Finset (Fin n))
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (q : (Fin n × In) ⊕ RoutedNetQ n In
      (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
    (sρ : M.State) (sS : (j : Fin m) → (S j).State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (pkgMultiHybridWrap
        (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
        (NR := fun i => RoutedNetR (SubOut i) (NR₂ i)) P₂.inj M)).runFrom
        (((liftAdversary (n := n) (In := In) (Out := Out)
          (pkgMultiHybridSimMachine P₁ P₂ S)).handle q).run sS) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (parLiftHetAdversary S).runFrom
          (((routeCorrupt C (pkgMultiHybridWrap
            (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
            (NR := fun i => RoutedNetR (SubOut i) (NR₁ i)) P₁.inj M)).handle q).run sρ) sS) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | ⟨j, q⟩
  · erw [liftAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
      routeCorrupt_handle_inl, routeCorrupt_handle_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · rfl
    · erw [pkgMultiHybridWrap_handle_inl, pkgMultiHybridWrap_handle_inl,
        runFrom_parLiftHetAdversary_liftHetMultiParty]
      uc_norm
  · erw [liftAdversary_handle_inr, pkgMultiHybridSimMachine_handle_inl,
      Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
      Machine.runFrom_query, routeCorrupt_handle_inr_inl, routeCorrupt_handle_inr_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · erw [pkgMultiHybridWrap_handle_inl, pkgMultiHybridWrap_handle_inl, Machine.runFrom_map,
        runFrom_parLiftHetAdversary_liftHetMultiParty]
      uc_norm
    · rfl
  · erw [liftAdversary_handle_inr, pkgMultiHybridSimMachine_handle_inr_outer,
      Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
      Machine.runFrom_query, routeCorrupt_handle_inr_inr, routeCorrupt_handle_inr_inr,
      pkgMultiHybridWrap_handle_inr_outer, pkgMultiHybridWrap_handle_inr_outer]
    uc_norm
    erw [runFrom_parLiftHetAdversary_liftHetMultiParty]
    uc_norm
  · erw [liftAdversary_handle_inr, pkgMultiHybridSimMachine_handle_inr_sub,
      Machine.liftRightProgram_map, Machine.runFrom_map,
      runFrom_routeCorrupt_liftNet_liftPkgMultiSubNet, routeCorrupt_handle_inr_inr,
      pkgMultiHybridWrap_handle_inr_sub]
    uc_norm
    erw [parLiftHetAdversary_handle_inr, liftHetSessionNet_map]
    uc_norm

private theorem runFrom_hetSessionRouter_liftHetSessionNet {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (C : Finset (Fin n))
    (φ : (j : Fin m) → Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α)
    (s : (hetSessionRouter C φ).State) :
    (hetSessionRouter C φ).runFrom (liftHetSessionNet j program) s =
      (fun x => (x.1, Function.update s j x.2)) <$>
        (corruptRouter C (φ j)).runFrom (liftNet program) (s j) := by
  refine (bind_pure _).symm.trans ((Machine.runFrom_interpret_intertwine (hetSessionRouter C φ)
    (corruptRouter C (φ j)) (fun q => ProbOracleComp.query ⟨j, Sum.inr q⟩)
    (fun q => ProbOracleComp.query (Sum.inr q)) (fun _ => True)
    (fun s₁ s₂ => s₁ = Function.update s j s₂) program
    (.of_forall (fun q => by cases q <;> trivial) _) s (s j) (Function.update_eq_self j s).symm
    pure (fun (a, t) => pure (a, Function.update s j t)) (fun a _ _ h => by rw [h])
    fun q s₁ s₂ k₁ k₂ _ hR hk => ?_).trans (bind_pure_comp _ _))
  subst hR
  erw [Machine.runFrom_query, Machine.runFrom_query, SSP.parFinDep_handle, bind_map_left,
    Function.update_self]
  exact bind_congr fun (r, t) => hk r _ t (Function.update_idem ..)

private theorem eval_run_parLiftHetAdversary_comp_hetSessionRouter {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {α : Type}
    (C : Finset (Fin n))
    (φ : (j : Fin m) →
      Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)))
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (program : ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
        (fun i => RoutedNetR (SubOut i) (NR₁ i))) α) :
    (((parLiftHetAdversary S).comp (hetSessionRouter C φ)).run program).eval =
      ((SSP.parFinDep fun j =>
          (liftAdversary (n := n) (In := SubIn j) (Out := SubOut j) (S j)).comp
            (corruptRouter C (φ j))).run program).eval := by
  refine SSP.eval_run_eq_of_represent
    ((parLiftHetAdversary S).comp (hetSessionRouter C φ))
    (SSP.parFinDep fun j =>
      (liftAdversary (n := n) (In := SubIn j) (Out := SubOut j) (S j)).comp
        (corruptRouter C (φ j)))
    (fun s j => (s.1 j, s.2 j)) ?_ ?_ program
  · have hpair := congrArg (PMF.map fun f (j : Fin m) => (f j).swap)
      (ProbComp.eval_pi_pair (fun j => (φ j).init) (fun j => (S j).init))
    rw [← ProbComp.eval_pi_map] at hpair
    simp only [map_bind, map_pure, Prod.swap_prod_mk, PMF.map_bind, PMF.map_comp] at hpair
    uc_norm [Machine.comp, parLiftHetAdversary, hetSessionRouter, SSP.parFinDep]
    exact hpair.symm
  · rintro ⟨j, q⟩ ⟨sS, sφ⟩
    conv_lhs =>
      enter [2, 1, 1]
      change Equiv.prodAssoc _ _ _ <$>
        (hetSessionRouter C φ).runFrom (((parLiftHetAdversary S).handle ⟨j, q⟩).run sS) sφ
    rcases q with p | nq
    on_goal 1 =>
      erw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
        SSP.parFinDep_handle, SSP.parFinDep_handle]
      simp only [Machine.comp, liftAdversary, Machine.liftRight, StateT.run, StateT.lift,
        bind_pure_comp]
      erw [Machine.runFrom_map, Machine.runFrom_query]
    on_goal 2 =>
      erw [parLiftHetAdversary_handle_inr, liftHetSessionNet_map, Machine.runFrom_map,
        runFrom_hetSessionRouter_liftHetSessionNet, SSP.parFinDep_handle]
      simp only [Machine.comp, liftAdversary, Machine.liftRight, StateT.run]
    all_goals
      uc_norm
      refine congrArg (PMF.map · _) (funext fun ⟨r, sφ'⟩ => ?_)
      dsimp only [hetSessionRouter, parLiftHetAdversary, SSP.parFinDep, Function.comp_apply,
        Prod.map_apply, id_eq] at r sφ' sS sφ ⊢
      erw [Equiv.prodAssoc_apply]
      refine Prod.ext rfl (funext fun i => ?_)
      obtain rfl | hi := eq_or_ne i j <;> simp [*]

end Swap

/-- Packaged simulation identity for arbitrary reply packaging `P₁`, `P₂`. -/
theorem eval_exec_pkgComposeHetFamily_pkgMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (pkgComposeHetFamily P₂ ρ φ) (pkgMultiHybridSim P₁ P₂ S) C Z κ z).eval =
      ((SSP.parFinDep fun j => execMachine (φ j) (S j) κ C).run
        (pkgAbsorbHetMultiHybrid P₁ C ρ Z κ z)).eval := by
  simp only [exec, execMachine, pkgComposeHetFamily, corruptRouter_comp, pkgMultiHybridSim,
    pkgAbsorbHetMultiHybrid, Machine.run_comp]
  rw [← Machine.link_comp]
  refine (eval_run_link_swap
    (liftAdversary (n := n) (In := In) (Out := Out)
      (pkgMultiHybridSimMachine P₁ P₂ fun j => S j κ C))
    (routeCorrupt C (pkgMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
      (NR := fun i => RoutedNetR (SubOut i) (NR₂ i)) P₂.inj (ρ κ C)))
    (routeCorrupt C (pkgMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
      (NR := fun i => RoutedNetR (SubOut i) (NR₁ i)) P₁.inj (ρ κ C)))
    (parLiftHetAdversary fun j => S j κ C)
    _root_.id _root_.id (id_map _) (id_map _)
    (fun q s => het_handle_swap P₁ P₂ C (ρ κ C) (fun j => S j κ C) q s.1 s.2)
    (hetSessionRouter C fun j => φ j κ C) (Z κ z)).trans ?_
  rw [Machine.link_comp, ← Machine.run_comp]
  exact eval_run_parLiftHetAdversary_comp_hetSessionRouter C (fun j => φ j κ C)
    (fun j => S j κ C) _

/-- Running `composeHetFamily ρ φ` with `hetMultiHybridSim S` has the same output distribution as
running `m` parallel ideal-world executions `execMachine (φ j) (S j) κ C` against
`absorbHetMultiHybrid`. -/
theorem eval_exec_composeHetFamily_hetMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily ρ φ) (hetMultiHybridSim S) C Z κ z).eval =
      ((SSP.parFinDep fun j => execMachine (φ j) (S j) κ C).run
        (absorbHetMultiHybrid C ρ Z κ z)).eval :=
  eval_exec_pkgComposeHetFamily_pkgMultiHybridSim
    (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) ρ φ S C Z κ z

/-! ### Hybrid telescoping advantage bound and polynomial call budgets -/

private theorem advantage_pkgComposeHetFamily_le_sum {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁)))
    (κ : ℕ) (z : List Bool) :
    advantage (pkgComposeHetFamily P₁ ρ π) (pkgComposeHetFamily P₂ ρ φ)
        (dummyAdversary n _ _) (pkgMultiHybridSim P₁ P₂ S) C Z κ z ≤
      ∑ j : Fin m,
        advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C
          (pkgSessionHopEnv P₁ C ρ π φ S Z j) κ z := by
  rw [advantage, exec_pkgComposeHetFamily_dummy, eval_exec_pkgComposeHetFamily_pkgMultiHybridSim]
  refine (SSP.advantage_parFinDep_le_sum
    (fun j => corruptRouter C (π j κ C))
    (fun j => execMachine (φ j) (S j) κ C)
    (pkgAbsorbHetMultiHybrid P₁ C ρ Z κ z)).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [advantage, SSP.advantage, pkgSessionHopEnv, exec, execMachine, dummyAdversary,
    Machine.liftRight_id, Machine.run_comp, Machine.link_id]

/-- Hybrid telescoping bound for `m` fixed heterogeneous sessions under `hetMultiHybridSim S`. -/
theorem advantage_composeHetFamily_le_sum {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily ρ π) (composeHetFamily ρ φ)
        (dummyAdversary n _ _) (hetMultiHybridSim S) C Z κ z ≤
      ∑ j : Fin m,
        advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C
          (hetSessionHopEnv C ρ π φ S Z j) κ z :=
  advantage_pkgComposeHetFamily_le_sum
    (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) ρ π φ S C Z κ z

private theorem isBounded_pkgMultiHybridWrap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    {M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (pkgMultiHybridWrap (NQ := NQ) (NR := NR) inj M).IsBounded (t + 1) := by
  have hl {α : Type} {prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α}
      (hp : OracleComp.IsQueryBounded prog t) :
      OracleComp.IsQueryBounded (liftHetMultiParty (NQ := NQ) (NR := NR) prog) t :=
    hp.interpret fun | .inl _ => .query _ | .inr _ => .query _
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | outer | ⟨j, q⟩
  · exact (hl (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · erw [pkgMultiHybridWrap_handle_inr_outer]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hl (h.2 (.inr outer) s))).mono
      (Nat.le_succ t)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query
      (E := hetSessionSpec n SubIn SubOut NQ NR)
      ⟨j, Sum.inr q⟩ (fun r => Sum.inr (inj j r)) s).mono (Nat.le_add_left 1 t)

private theorem pkgAbsorbHetMultiHybrid_isQueryBounded_at {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR))}
    {κ qρ qZ : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (pkgAbsorbHetMultiHybrid P C ρ Z κ z)
      (qρ + 1 + qZ * (qρ + 2)) := by
  dsimp only [pkgAbsorbHetMultiHybrid]
  exact Machine.isQueryBounded_link
    (isBounded_routeCorrupt C (isBounded_pkgMultiHybridWrap P.inj hρ)) hZ

private theorem pkgAbsorbHetMultiHybrid_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z,
      OracleComp.IsQueryBounded (pkgAbsorbHetMultiHybrid P C ρ Z κ z)
        ((absorbPoly pZ pρ).eval κ) := fun κ z => by
  simpa [absorbPoly, Polynomial.eval_ofNat] using
    pkgAbsorbHetMultiHybrid_isQueryBounded_at P C (hρ κ C) (hZ κ z)

/-- Absorbing `ρ` into `Z` has query bound `(absorbPoly pZ pρ).eval κ`. -/
theorem absorbHetMultiHybrid_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z, (absorbHetMultiHybrid C ρ Z κ z).IsQueryBounded ((absorbPoly pZ pρ).eval κ) :=
  pkgAbsorbHetMultiHybrid_polyBounded (hetReplyPkg m SubOut NR) C hρ hZ

/-- Composing a `pρ`-bounded hybrid with `pσ`-bounded sessions over reply packaging `P` has call
budget `(pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ`. -/
theorem pkgComposeHetFamily_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (P : MultiReplyPkg m SubOut NR OuterR)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (pkgComposeHetFamily P ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) := fun κ C =>
  ((isBounded_pkgMultiHybridWrap P.inj (hρ κ C)).comp
    (SSP.isBounded_parFinDep fun j => isBounded_routeCorrupt C (hσ j κ C))).mono
    (le_of_eq (by simp))

/-- Composing a `pρ`-bounded hybrid with `pσ`-bounded sessions is polynomially bounded. -/
theorem composeHetFamily_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (composeHetFamily ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) :=
  pkgComposeHetFamily_polyBounded (hetReplyPkg m SubOut NR) hρ hσ

private theorem isQueryBounded_liftPkgMultiSubNet {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR α : Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (j : Fin m)
    {program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α} {t : ℕ}
    (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded
      (liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) P j program)
      t :=
  OracleComp.IsCostBounded.interpret (fun
    | Sum.inl k => OracleComp.IsCostBounded.query (Sum.inl k)
    | Sum.inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) h

/-- Pointwise-at-`(κ, C)` call budget of `pkgMultiHybridSim`: if each `S j κ C` has budget `qS`,
then `pkgMultiHybridSim P₁ P₂ S κ C` has budget `m * qS + 1`. -/
theorem pkgMultiHybridSim_isBounded_at {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {κ qS : ℕ} {C : Finset (Fin n)} (hS : ∀ j, (S j κ C).IsBounded qS) :
    ((pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S) κ C).IsBounded (m * qS + 1) := by
  refine ⟨?_, fun q s => ?_⟩
  · simpa [pkgMultiHybridSim, pkgMultiHybridSimMachine] using
      (OracleComp.isCostBounded_pi fun j => (hS j).1).mono (Nat.le_succ (m * qS))
  · dsimp only [pkgMultiHybridSim] at s ⊢
    rcases q with p | outer | ⟨j, q⟩
    · exact (ProbOracleComp.isQueryBounded_run_lift_map_query (E := netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
          (RoutedNetR Out (NetR ⊕ OuterR₂))) (.inl p) outerReply s).mono (by simp)
    · exact (ProbOracleComp.isQueryBounded_run_lift_map_query (E := netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
          (RoutedNetR Out (NetR ⊕ OuterR₂)))
        (.inr (.outer outer)) outerReply s).mono (by simp)
    · erw [pkgMultiHybridSimMachine_handle_inr_sub]
      refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_liftPkgMultiSubNet P₂ j ((hS j).2 q (s j)))).mono ?_
      exact (Nat.le_mul_of_pos_left qS j.pos).trans (Nat.le_succ _)

/-- Parallel composition `pkgMultiHybridSim P₁ P₂ S` of `pS`-bounded simulators has polynomial
call budget `Polynomial.C m * pS + 1`. -/
theorem pkgMultiHybridSim_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pS : Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded pS) :
    (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        P₁ P₂ S).PolyBounded (Polynomial.C m * pS + 1) := fun κ C => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    using pkgMultiHybridSim_isBounded_at P₁ P₂ (fun j => hS j κ C)

/-- Parallel composition `hetMultiHybridSim S` has call budget `Polynomial.C m * pS + 1`. -/
theorem hetMultiHybridSim_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pS : Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded pS) :
    (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (Polynomial.C m * pS + 1) :=
  pkgMultiHybridSim_polyBounded (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) hS

private theorem pkgSessionHopEnv_isQueryBounded_at {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁))}
    {κ qZ qρ qπ qφ qD : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded qρ)
    (hπ : ∀ j, (π j κ C).IsBounded qπ)
    (hφ : ∀ j, (φ j κ C).IsBounded qφ)
    (hS : ∀ j, (S j κ C).IsBounded qD)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (j₀ : Fin m) :
    OracleComp.IsQueryBounded (pkgSessionHopEnv P₁ C ρ π φ S Z j₀ κ z)
      (m * (qπ + ((qD + 1) * (qφ + 1) + qφ)) + 1 +
        (qρ + 1 + qZ * (qρ + 2)) * (m * (qπ + ((qD + 1) * (qφ + 1) + qφ)) + 2)) := by
  have hreal : ∀ j : Fin m,
      (corruptRouter C (π j κ C)).IsBounded (qπ + ((qD + 1) * (qφ + 1) + qφ)) := fun j =>
    (isBounded_routeCorrupt C (hπ j)).mono (Nat.le_add_right _ _)
  have hideal : ∀ j : Fin m,
      (execMachine (φ j) (S j) κ C).IsBounded (qπ + ((qD + 1) * (qφ + 1) + qφ)) := fun j =>
    ((Machine.isBounded_liftRight (partySpec n (SubIn j) (SubOut j)) (hS j)).comp
      (isBounded_routeCorrupt C (hφ j))).mono (Nat.le_add_left _ _)
  dsimp only [pkgSessionHopEnv]
  exact SSP.isQueryBounded_hybridDistinguisherDep
    (fun j => corruptRouter C (π j κ C)) (fun j => execMachine (φ j) (S j) κ C)
    j₀ hreal hideal (pkgAbsorbHetMultiHybrid_isQueryBounded_at P₁ C hρ hZ)

/-- Packaged hybrid telescoping bound from pointwise call-bounded single-session advantages. -/
theorem advantage_pkgComposeHetFamily_le_sum_of_bound {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    (C : Finset (Fin n))
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁))}
    {κ qZ qρ qπ qφ qD : ℕ} {z : List Bool} {ε : Fin m → ℝ≥0}
    (hρ : (ρ κ C).IsBounded qρ)
    (hπ : ∀ j, (π j κ C).IsBounded qπ)
    (hφ : ∀ j, (φ j κ C).IsBounded qφ)
    (hS : ∀ j, (S j κ C).IsBounded qD)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ)
    (h : ∀ (j : Fin m)
      (Z' : Environment n (SubIn j) (SubOut j)
        (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))),
      OracleComp.IsQueryBounded (Z' κ z)
        (m * (qπ + ((qD + 1) * (qφ + 1) + qφ)) + 1 +
          (qρ + 1 + qZ * (qρ + 2)) * (m * (qπ + ((qD + 1) * (qφ + 1) + qφ)) + 2)) →
      advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C Z' κ z ≤ ε j) :
    advantage (pkgComposeHetFamily P₁ ρ π) (pkgComposeHetFamily P₂ ρ φ)
        (dummyAdversary n _ _) (pkgMultiHybridSim P₁ P₂ S) C Z κ z ≤ ∑ j : Fin m, ε j :=
  (advantage_pkgComposeHetFamily_le_sum P₁ P₂ ρ π φ S C Z κ z).trans
    (Finset.sum_le_sum fun j _ =>
      h j (pkgSessionHopEnv P₁ C ρ π φ S Z j)
        (pkgSessionHopEnv_isQueryBounded_at P₁ C hρ hπ hφ hS hZ j))

private theorem pkgSessionHopEnv_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ OuterR₁))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ) (hS : ∀ j, (S j).PolyBounded pD)
    (hZ : Z.PolyBounded pZ) (j₀ : Fin m) :
    (pkgSessionHopEnv P₁ C ρ π φ S Z j₀).PolyBounded (sessionHopPoly m pZ pρ pπ pφ pD) := by
  intro κ z
  simpa only [sessionHopPoly, sessionUnitPoly, absorbPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat] using
    pkgSessionHopEnv_isQueryBounded_at P₁ C (hρ κ C) (fun j => hπ j κ C) (fun j => hφ j κ C)
      (fun j => hS j κ C) (hZ κ z) j₀

/-- Single-hop distinguisher `hetSessionHopEnv` has budget `sessionHopPoly`. -/
theorem hetSessionHopEnv_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ) (hS : ∀ j, (S j).PolyBounded pD)
    (hZ : Z.PolyBounded pZ) (j₀ : Fin m) :
    (hetSessionHopEnv C ρ π φ S Z j₀).PolyBounded (sessionHopPoly m pZ pρ pπ pφ pD) :=
  pkgSessionHopEnv_polyBounded (hetReplyPkg m SubOut NR₁) C hρ hπ hφ hS hZ j₀

/-! ### Heterogeneous multi-session UC composition theorems -/

private theorem eval_le_sum_eval {m : ℕ} (p : Fin m → Polynomial ℕ) (j : Fin m) (κ : ℕ) :
    (p j).eval κ ≤ (∑ i : Fin m, p i).eval κ :=
  (Finset.single_le_sum (f := fun i => (p i).eval κ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans_eq (map_sum (Polynomial.evalRingHom κ) p Finset.univ).symm

/-- Composition helper extracting a uniform dummy-adversary polynomial bound `pD` across all
`m` heterogeneous subroutine sessions from pointwise `Emulates` hypotheses. -/
private theorem exists_emulatesDummyWithin_uniform {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    (h : ∀ j, Emulates (π j) (φ j)) :
    ∃ (pD : Polynomial ℕ) (ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0),
      (∀ j pZ, Negligible (ε j pZ)) ∧ ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j) := by
  choose S_D pD hSD hadv using fun j => (emulates_iff_emulatesDummy (π j) (φ j)).mp (h j)
  let pD_max : Polynomial ℕ := ∑ j : Fin m, pD j
  have hdummy (j : Fin m) : ∃ ε : Polynomial ℕ → ℕ → ℝ≥0,
      (∀ pZ, Negligible (ε pZ)) ∧ EmulatesDummyWithin (π j) (φ j) pD_max ε := by
    choose ε hε hε_adv using hadv j
    exact ⟨ε, hε, S_D j, (hSD j).mono fun κ => eval_le_sum_eval pD j κ,
      fun C Z pZ hZ κ z => hε_adv pZ C Z hZ κ z⟩
  choose ε hε hD using hdummy
  exact ⟨pD_max, ε, hε, hD⟩

/-- Packaged `EmulatesDummyWithin` composition step shared between `composeHetFamily` and
`MultiSession.composeFamily`. -/
theorem EmulatesDummyWithin.pkgComposeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j)) :
    EmulatesDummyWithin (pkgComposeHetFamily P₁ ρ π) (pkgComposeHetFamily P₂ ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  choose S_D hSD hadv using h
  refine ⟨pkgMultiHybridSim P₁ P₂ S_D, pkgMultiHybridSim_polyBounded P₁ P₂ hSD,
    fun C Z pZ hZ κ z => ?_⟩
  refine (advantage_pkgComposeHetFamily_le_sum P₁ P₂ ρ π φ S_D C Z κ z).trans
    (Finset.sum_le_sum fun j _ => ?_)
  exact hadv j C _ _ (pkgSessionHopEnv_polyBounded P₁ C hρ hπ hφ hSD hZ j) κ z

/-- Fixed-session heterogeneous composition step for `EmulatesDummyWithin`, this library's own
call-bounded dummy-adversary emulation relation, with parallel simulator `hetMultiHybridSim` over
`m` fixed sessions carrying per-session party and network interfaces.
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
rev. February 11, 2020, pp. 61, 70) to static corruptions and a fixed `Fin m` heterogeneous session
family — not the full PPT / dynamic-session Theorem 22 (#5293); see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem EmulatesDummyWithin.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j)) :
    EmulatesDummyWithin (composeHetFamily ρ π) (composeHetFamily ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) :=
  EmulatesDummyWithin.pkgComposeHetFamily
    (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) hρ hπ hφ h

/-- Packaged `Emulates` composition step shared between `composeHetFamily` and
`MultiSession.composeFamily`. -/
theorem Emulates.pkgComposeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ : Polynomial ℕ} {pπ pφ : Fin m → Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j)) (h : ∀ j, Emulates (π j) (φ j)) :
    Emulates (pkgComposeHetFamily P₁ ρ π) (pkgComposeHetFamily P₂ ρ φ) := by
  obtain ⟨pD_max, ε, hε, hD⟩ := exists_emulatesDummyWithin_uniform h
  let pπ_max : Polynomial ℕ := ∑ j : Fin m, pπ j
  let pφ_max : Polynomial ℕ := ∑ j : Fin m, pφ j
  have hπ_max : ∀ j, (π j).PolyBounded pπ_max :=
    fun j κ C => (hπ j κ C).mono (eval_le_sum_eval pπ j κ)
  have hφ_max : ∀ j, (φ j).PolyBounded pφ_max :=
    fun j κ C => (hφ j κ C).mono (eval_le_sum_eval pφ j κ)
  refine (EmulatesDummyWithin.pkgComposeHetFamily P₁ P₂ hρ hπ_max hφ_max hD).emulatesWithin.emulates
    fun pA pZ => ?_
  rw [← Finset.sum_fn]
  exact Negligible.sum Finset.univ fun j _ =>
    hε j (sessionHopPoly m (absorbPoly pZ pA) pρ pπ_max pφ_max pD_max)

/-- Fixed-session heterogeneous composition step for `Emulates`, this library's own call-bounded
emulation relation, allowing per-session party input/output types, real/ideal network message types,
and per-session call-budget polynomials `pπ j` and `pφ j`.
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
rev. February 11, 2020, pp. 61, 70) to static corruptions and a fixed `Fin m` heterogeneous session
family — not the full PPT / dynamic-session Theorem 22 (#5293); see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem Emulates.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ : Polynomial ℕ} {pπ pφ : Fin m → Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j)) (h : ∀ j, Emulates (π j) (φ j)) :
    Emulates (composeHetFamily ρ π) (composeHetFamily ρ φ) :=
  Emulates.pkgComposeHetFamily
    (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) hρ hπ hφ h

/-- Fixed-session heterogeneous composition step for `Realizes`, this library's own call-bounded
emulation relation against an ideal functionality, replacing each ideal functionality `F j` in
`composeHetFamily ρ` with a call-bounded protocol `π j` realizing `F j`.
Adapts Corollary 23 and Section 6.3 of [Canetti2020] (JACM p. 28:59, p. 28:67; ePrint 2000/067,
rev. February 11, 2020, pp. 62, 70) to static corruptions and a fixed `Fin m` heterogeneous session
family — not the full PPT / dynamic-session theorem (#5293); see the module docstring for the
relation to Canetti's PPT theorem. -/
theorem Realizes.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR BackQ BackR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {F : (j : Fin m) → IdealFunctionality n (SubIn j) (SubOut j) (BackQ j) (BackR j)}
    {pρ : Polynomial ℕ} {pπ pF : Fin m → Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hF : ∀ j, (F j).toProtocol.PolyBounded (pF j))
    (h : ∀ j, Realizes (π j) (F j)) :
    Emulates (composeHetFamily ρ π) (composeHetFamily ρ fun j => (F j).toProtocol) :=
  Emulates.composeHetFamily hρ hπ hF h

/-- Fixed-session transitive heterogeneous hybrid replacement step for `Realizes`, this library's
own call-bounded emulation relation against an ideal functionality: if each `π j` realizes `F j`
and `composeHetFamily ρ (fun j => (F j).toProtocol)` realizes `G`, then `composeHetFamily ρ π`
realizes `G`.
Adapts Corollary 24 and Section 6.3 of [Canetti2020] (JACM p. 28:59, p. 28:67; ePrint 2000/067,
rev. February 11, 2020, pp. 62, 70) to static corruptions and a fixed `Fin m` heterogeneous session
family — not the full PPT / dynamic-session theorem (#5293); see the module docstring for the
relation to Canetti's PPT theorem. -/
theorem Realizes.composeHetFamily_trans {m n : ℕ} {In Out NetQ NetR GQ GR : Type}
    {SubIn SubOut NQ NR BackQ BackR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {F : (j : Fin m) → IdealFunctionality n (SubIn j) (SubOut j) (BackQ j) (BackR j)}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ : Polynomial ℕ} {pπ pF : Fin m → Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hF : ∀ j, (F j).toProtocol.PolyBounded (pF j))
    (hπF : ∀ j, Realizes (π j) (F j))
    (hρG : Realizes (UC.composeHetFamily ρ fun j => (F j).toProtocol) G) :
    Realizes (UC.composeHetFamily ρ π) G :=
  Emulates.trans (Realizes.composeHetFamily hρ hπ hF hπF) hρG

end Cslib.Crypto.Protocols.UC
