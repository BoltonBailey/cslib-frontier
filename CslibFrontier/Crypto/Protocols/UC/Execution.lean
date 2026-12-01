/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.Linking
public import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Call-bounded UC execution with static corruptions

This module defines an execution experiment for the universal-composability (UC) framework of
[Canetti2020], in this library's novel call-bounded port model: its budgets
(`Protocol.PolyBounded`, `Adversary.PolyBounded`, `Environment.PolyBounded`) bound oracle call
counts only, with unbounded local computation, and computational polynomial-time machine execution
is open in #6043. For `n`-party protocols with a fixed set of statically corrupted parties, in the
package style of `CslibFrontier.Crypto.Protocols.UC.Machine`:

* A *protocol* `π : UC.Protocol n In Out NetQ NetR` is, for every security parameter `κ` and set
  of corrupted parties `C`, a closed machine with a *party port* (`.inl (i, x)` gives input `x` to
  party `i`, or polls it, and returns its pending output, if any) and a *network port* (`.inr q`).
  An ideal functionality `F` is the protocol `F.toProtocol` whose network port is the
  functionality's backdoor.
* An *adversary* `A : UC.Adversary n AdvQ AdvR NetQ NetR` is, for every `κ` and `C`, a machine that
  answers the environment's queries of type `AdvQ` by talking to a network port with queries `NetQ`.
* An *environment* `Z : UC.Environment n In Out AdvQ AdvR` is, for every `κ` and auxiliary input
  `z`, a program with private coins that activates honest parties and the adversary and finally
  outputs a bit.

In the execution `UC.exec π A C Z κ z`, the protocol `π κ C` is wrapped in `UC.corruptRouter C`: on
the party port, the environment reaches only honest parties (`i ∉ C`), while the adversary reaches
the party port of corrupted parties (`i ∈ C`) through `.inl (i, x)` on its network port, and every
other network query `.inr q` is forwarded to `π κ C`. Thus `corruptRouter C` itself only redirects
party-port inputs and outputs for `C`; stronger corruption behavior (such as Byzantine state
exposure or arbitrary message injection, as in [Canetti2020]) is determined by how `π κ C` depends
on `C`, and a protocol independent of `C` is tested only against party-port input/output
substitution. Messages are pulled: a machine's outgoing messages wait in its state until queried.

`UC.advantage π φ A S C Z κ z` is the distinguishing advantage of `Z` between `(π, A)` and
`(φ, S)`. The budgets `Protocol.PolyBounded`, `Adversary.PolyBounded` and
`Environment.PolyBounded` bound the number of calls of every activation, and the calls of the whole
environment, by a polynomial in `κ`; the environment may read an auxiliary input of any length, but
its budget does not grow with it, as in the model of [Canetti2020] where the environment's run time
is bounded in terms of the security parameter. As always for call budgets, they bound interaction,
not running time. `UC.SimPolyBound g pA pS` bounds a simulator's budget by `g`
evaluated at `κ` plus the adversary's budget.

## Main definitions

* `Cslib.Crypto.Protocols.UC.partySpec`, `Cslib.Crypto.Protocols.UC.netSpec`,
  `Cslib.Crypto.Protocols.UC.protocolSpec`, `Cslib.Crypto.Protocols.UC.execSpec`: the ports.
* `Cslib.Crypto.Protocols.UC.queryParty`, `Cslib.Crypto.Protocols.UC.queryAdv`,
  `Cslib.Crypto.Protocols.UC.queryNet`: named query helpers on the party, adversary, and network
  ports.
* `Cslib.Crypto.Protocols.UC.Protocol`, `Cslib.Crypto.Protocols.UC.IdealFunctionality`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.toProtocol`, `Cslib.Crypto.Protocols.UC.Adversary`,
  `Cslib.Crypto.Protocols.UC.Environment`: the participants of the execution.
* `Cslib.Crypto.Protocols.UC.RoutedNetQ`, `Cslib.Crypto.Protocols.UC.RoutedNetR`,
  `Cslib.Crypto.Protocols.UC.ExecAdversary`: the network port of a protocol behind
  static-corruption routing, and the adversaries that talk to it.
* `Cslib.Crypto.Protocols.UC.routeNet`, `Cslib.Crypto.Protocols.UC.routedPure`,
  `Cslib.Crypto.Protocols.UC.corruptRouter`, `Cslib.Crypto.Protocols.UC.liftNet`,
  `Cslib.Crypto.Protocols.UC.liftAdversary`: static-corruption routing and the adversary's place in
  front of the network port.
* `Cslib.Crypto.Protocols.UC.execMachine`, `Cslib.Crypto.Protocols.UC.exec`,
  `Cslib.Crypto.Protocols.UC.advantage`: the execution experiment and its distinguishing advantage.
* `Cslib.Crypto.Protocols.UC.Protocol.PolyBounded`,
  `Cslib.Crypto.Protocols.UC.Adversary.PolyBounded`,
  `Cslib.Crypto.Protocols.UC.Environment.PolyBounded`, `Cslib.Crypto.Protocols.UC.SimPolyBound`:
  polynomial budgets.

## Main results

* `Cslib.Crypto.Protocols.UC.handle_corruptRouter_map_state`: state representations of protocol
  machines lift through `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.corruptRouter_invariant_of_mem_support_runFrom`: reflexive, transitive
  per-activation state invariants lift through `corruptRouter` and multi-step `runFrom` runs.
* `Cslib.Crypto.Protocols.UC.runFrom_liftNet_map_state`: network-port state representations factor
  `liftNet` runs through a network-interface machine.
* `Cslib.Crypto.Protocols.UC.runFrom_liftNet_bind_of_pure`: deterministic prefix simplification for
  `liftNet (m >>= g)` against a protocol-interface machine.
* `Cslib.Crypto.Protocols.UC.advantage_self`, `Cslib.Crypto.Protocols.UC.advantage_comm`,
  `Cslib.Crypto.Protocols.UC.advantage_triangle`: the advantage is a pseudometric on executions.
* `Cslib.Crypto.Protocols.UC.SimPolyBound.refl`, `Cslib.Crypto.Protocols.UC.SimPolyBound.trans`:
  simulator budgets compose.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: the model of execution
  and UC emulation. This module covers static corruptions with a fixed number of parties per
  session, and identifies a session with one closed machine per `(κ, C)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open Polynomial (eval)

/-! ### Ports -/

/-- The party port of `n` parties: the query `(i, x)` gives input `x` to party `i` (or polls it),
and the reply is party `i`'s pending output, if any. -/
abbrev partySpec (n : ℕ) (In Out : Type) : Fin n × In → Type := fun _ => Option Out

/-- A port answering every query of type `Q` with a reply of type `R`. -/
abbrev netSpec (Q R : Type) : Q → Type := fun _ => R

/-- The ports of a protocol: the party port and the network port. -/
abbrev protocolSpec (n : ℕ) (In Out NetQ NetR : Type) : (Fin n × In) ⊕ NetQ → Type :=
  partySpec n In Out ⊕ₒ netSpec NetQ NetR

/-- The ports of an execution seen by the environment: the party port and the adversary port. -/
abbrev execSpec (n : ℕ) (In Out AdvQ AdvR : Type) : (Fin n × In) ⊕ AdvQ → Type :=
  partySpec n In Out ⊕ₒ netSpec AdvQ AdvR

/-- Library infrastructure (no cited result): query party `i` with input `x` on the party port of an
execution or protocol interface (`execSpec` / `protocolSpec`). -/
abbrev queryParty {n : ℕ} {In Out AdvQ AdvR : Type} (i : Fin n) (x : In) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) (Option Out) :=
  ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR) (.inl (i, x))

/-- Library infrastructure (no cited result): send query `q` to the adversary (or network) port of
an execution or protocol interface (`execSpec` / `protocolSpec`). -/
abbrev queryAdv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) AdvR :=
  ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR) (.inr q)

/-- Library infrastructure (no cited result): send query `q` on a standalone network port
(`netSpec NetQ NetR`). -/
abbrev queryNet {NetQ NetR : Type} (q : NetQ) : ProbOracleComp (netSpec NetQ NetR) NetR :=
  ProbOracleComp.query (spec := netSpec NetQ NetR) q

/-! ### Participants -/

/-- An `n`-party protocol: a closed machine with a party port and a network port for every security
parameter and set of corrupted parties. -/
abbrev Protocol (n : ℕ) (In Out NetQ NetR : Type) : Type 1 :=
  ℕ → Finset (Fin n) → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)

/-- An `n`-party ideal functionality: a trusted machine with private state, which answers party
inputs and the simulator's backdoor queries. -/
structure IdealFunctionality (n : ℕ) (In Out BackQ BackR : Type) : Type 1 where
  /-- The private state. -/
  State : Type
  /-- The initial state, given the security parameter and the corrupted parties. -/
  init : ℕ → Finset (Fin n) → ProbComp State
  /-- Party `i` gives input `x` (or polls) and receives its pending output, if any. -/
  onInput : Fin n → In → StateT State ProbComp (Option Out)
  /-- A backdoor query of the adversary. -/
  onBackdoor : BackQ → StateT State ProbComp BackR

/-- The ideal protocol of a functionality: party inputs go to `onInput`, and the network port is the
backdoor. -/
@[expose] def IdealFunctionality.toProtocol {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) : Protocol n In Out BackQ BackR :=
  fun κ C => {
    State := F.State
    init := F.init κ C
    handle
      | .inl (i, x) => fun s => ProbOracleComp.sample ((F.onInput i x).run s)
      | .inr q => fun s => ProbOracleComp.sample ((F.onBackdoor q).run s) }

/-- An adversary (or simulator): a machine answering the environment's queries `AdvQ` with replies
`AdvR`, talking to a network port with queries `NetQ` and replies `NetR`. -/
abbrev Adversary (n : ℕ) (AdvQ AdvR NetQ NetR : Type) : Type 1 :=
  ℕ → Finset (Fin n) → Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)

/-- An environment: for every security parameter and auxiliary input, a program with private coins
that activates parties and the adversary and outputs a bit. -/
abbrev Environment (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  ℕ → List Bool → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool

/-- The network queries of an `n`-party protocol with party inputs `In` and network queries `NetQ`
behind static-corruption routing (`corruptRouter`): `.inl (i, x)` is an input to corrupted party
`i`, and `.inr q` is a network query of the protocol. -/
abbrev RoutedNetQ (n : ℕ) (In NetQ : Type) : Type := (Fin n × In) ⊕ NetQ

/-- The network replies of a protocol with party outputs `Out` and network replies `NetR` behind
static-corruption routing: `.inl o` is the pending output of a corrupted party, if any, and `.inr r`
is a network reply of the protocol. -/
abbrev RoutedNetR (Out NetR : Type) : Type := Option Out ⊕ NetR

/-- An adversary in the UC execution of an `n`-party protocol with party inputs `In`, outputs `Out`
and network port `NetQ`/`NetR`: it answers the environment's queries `AdvQ` with replies `AdvR` by
talking to the protocol's network port behind static-corruption routing. -/
abbrev ExecAdversary (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type 1 :=
  Adversary n AdvQ AdvR (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)

/-! ### Execution -/

section Execution

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

/-- Network-side static-corruption routing over a monad `m`: an adversary-routed input
`.inl (i, x)` reaches `onIn i x` only when `i ∈ C` (returning `.inl none` otherwise), and a
network query `.inr q` is forwarded to `onBack q`. -/
@[expose] def routeNet {m : Type → Type} [Monad m] {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (onIn : Fin n → In → m (Option Out)) (onBack : NetQ → m NetR) :
    RoutedNetQ n In NetQ → m (RoutedNetR Out NetR)
  | .inl (i, x) => if i ∈ C then Sum.inl <$> onIn i x else pure (.inl none)
  | .inr q => Sum.inr <$> onBack q

/-- Library infrastructure (no cited result): `routeNet` on an adversary-routed party input runs
`onIn` for corrupted parties and refuses honest parties. -/
@[simp] theorem routeNet_inl {m : Type → Type} [Monad m] {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (onIn : Fin n → In → m (Option Out)) (onBack : NetQ → m NetR)
    (i : Fin n) (x : In) :
    routeNet C onIn onBack (.inl (i, x)) =
      if i ∈ C then Sum.inl <$> onIn i x else pure (.inl none) := rfl

/-- Library infrastructure (no cited result): `routeNet` on a network query forwards to `onBack`
and wraps the reply in `Sum.inr`. -/
@[simp] theorem routeNet_inr {m : Type → Type} [Monad m] {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (onIn : Fin n → In → m (Option Out)) (onBack : NetQ → m NetR)
    (q : NetQ) :
    routeNet C onIn onBack (.inr q) = Sum.inr <$> onBack q := rfl

/-- Static-corruption routing, for corrupted parties `C`, of a functionality given by pure step
functions `onIn` (party inputs) and `onBack` (backdoor queries): an input to a corrupted party runs
the party's step, an input to an honest party is refused, and a backdoor query runs the backdoor
step. -/
@[expose] def routedPure {n : ℕ} {In Out BackQ BackR S : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → Option Out × S) (onBack : BackQ → S → BackR × S)
    (q : RoutedNetQ n In BackQ) (s : S) : RoutedNetR Out BackR × S :=
  Id.run ((routeNet (m := StateM S) C (fun i x => StateT.mk fun s => pure (onIn i x s))
    (fun b => StateT.mk fun s => pure (onBack b s)) q).run s)

/-- Static-corruption routing. The environment's input `(i, x)` reaches party `i` only when `i` is
honest; the adversary's `.inl (i, x)` reaches party `i` only when `i` is corrupted; every other
network query of the adversary is forwarded to the protocol. -/
@[expose] def corruptRouter (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)) :
    Machine OracleSpec.empty
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then pure none else P.handle (.inl (i, x))
    | .inr q => routeNet C (fun i x => P.handle (.inl (i, x))) (fun b => P.handle (.inr b)) q

/-- Library infrastructure (no cited result): on an honest party query (`i ∉ C`), `corruptRouter`
forwards the activation to `P`. -/
@[simp] theorem corruptRouter_handle_inl_of_notMem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∉ C) (x : In) :
    (corruptRouter C P).handle (.inl (i, x)) = P.handle (.inl (i, x)) := by
  simp only [corruptRouter, hi, ↓reduceIte]

/-- Library infrastructure (no cited result): on a corrupted party query (`i ∈ C`),
`corruptRouter` returns `none` without changing `P`'s state. -/
@[simp] theorem corruptRouter_handle_inl_of_mem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) :
    (corruptRouter C P).handle (.inl (i, x)) = pure none := by
  simp only [corruptRouter, hi, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): on an adversary-routed query to a corrupted party
(`i ∈ C`), `corruptRouter` forwards to `P`'s party port and wraps the reply in `Sum.inl`. -/
@[simp] theorem corruptRouter_handle_inr_inl_of_mem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) :
    (corruptRouter C P).handle (.inr (.inl (i, x))) = Sum.inl <$> P.handle (.inl (i, x)) := by
  simp only [corruptRouter, routeNet, hi, ↓reduceIte]

/-- Library infrastructure (no cited result): on an adversary-routed query to an honest party
(`i ∉ C`), `corruptRouter` returns `.inl none` without changing `P`'s state. -/
@[simp] theorem corruptRouter_handle_inr_inl_of_notMem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∉ C) (x : In) :
    (corruptRouter C P).handle (.inr (.inl (i, x))) = pure (.inl none) := by
  simp only [corruptRouter, routeNet, hi, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): on a network query `.inr q`, `corruptRouter` forwards
to `P`'s network port and wraps the reply in `Sum.inr`. -/
@[simp] theorem corruptRouter_handle_inr_inr (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (q : NetQ) :
    (corruptRouter C P).handle (.inr (.inr q)) = Sum.inr <$> P.handle (.inr q) := rfl

/-- Intertwining two protocol machines intertwines their `corruptRouter` wrappers for any static
corruption set `C`. -/
theorem handle_corruptRouter_map_state (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (f : P₂.State → P₁.State)
    (h : ∀ q s, (P₁.handle q).run (f s) = Prod.map _root_.id f <$> (P₂.handle q).run s)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : P₂.State) :
    ((corruptRouter C P₁).handle q).run (f s) =
      Prod.map _root_.id f <$> ((corruptRouter C P₂).handle q).run s := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi]
      erw [StateT.run_pure, StateT.run_pure]
      exact (map_pure (Prod.map _root_.id f) (none, s)).symm
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact h (Sum.inl (i, x)) s
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hi]
      erw [StateT.run_map, StateT.run_map, h (Sum.inl (i, x)) s, Functor.map_map, Functor.map_map]
      rfl
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      erw [StateT.run_pure, StateT.run_pure]
      exact (map_pure (Prod.map _root_.id f) (Sum.inl none, s)).symm
  · simp only [corruptRouter_handle_inr_inr]
    erw [StateT.run_map, StateT.run_map, h (Sum.inr q) s, Functor.map_map, Functor.map_map]
    rfl

/-- Lifts a reflexive, transitive per-activation relation `R` from single steps of `P` through
`corruptRouter C P` and any multi-step execution `runFrom prog s`. -/
theorem corruptRouter_invariant_of_mem_support_runFrom {α : Type} (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (R : P.State → P.State → Prop) (hrefl : ∀ s, R s s)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hsingle : ∀ q₀ s r,
      r ∈ (Machine.closeEval ((P.handle q₀).run s)).support → R s r.2)
    (prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α)
    (s : P.State) {x : α × P.State}
    (hx : x ∈ (Machine.closeEval ((corruptRouter C P).runFrom prog s)).support) :
    R s x.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C P) (fun _ => True) R hrefl htrans prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) s hx ?_
  intro q s' y _ hy
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C P hi] at hy
      rw [StateT.run_pure, Machine.mem_support_closeEval_pure] at hy
      subst hy; exact hrefl s'
    · rw [corruptRouter_handle_inl_of_notMem C P hi] at hy
      exact hsingle (.inl (i, inp)) s' y hy
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C P hi] at hy
      erw [StateT.run_map, Machine.mem_support_closeEval_map] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact hsingle (.inl (i, inp)) s' r hr
    · rw [corruptRouter_handle_inr_inl_of_notMem C P hi] at hy
      erw [StateT.run_pure, Machine.mem_support_closeEval_pure] at hy
      subst hy; exact hrefl s'
  · rw [corruptRouter_handle_inr_inr] at hy
    erw [StateT.run_map, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨r, hr, rfl⟩
    exact hsingle (.inr bq) s' r hr

/-- A program calling only the network port, as a program calling the ports of a protocol. -/
abbrev liftNet {α : Type} (program : ProbOracleComp (netSpec NetQ NetR) α) :
    ProbOracleComp (protocolSpec n In Out NetQ NetR) α :=
  Machine.liftRightProgram (partySpec n In Out) program

/-- Running a network-port program `liftNet program` against a protocol-interface machine `M₁`
from `f s` factors through a network-interface machine `M₂` whenever `f` intertwines `M₁`'s
network-port handler (`M₁.handle (.inr q)`) with `M₂.handle q`. -/
theorem runFrom_liftNet_map_state {ιI : Type} {I : ιI → Type} {α : Type}
    (M₁ : Machine I (protocolSpec n In Out NetQ NetR))
    (M₂ : Machine I (netSpec NetQ NetR))
    (f : M₂.State → M₁.State)
    (h : ∀ q s, (M₁.handle (.inr q)).run (f s) = Prod.map _root_.id f <$> (M₂.handle q).run s)
    (program : ProbOracleComp (netSpec NetQ NetR) α) (s : M₂.State) :
    M₁.runFrom (liftNet program) (f s) = Prod.map _root_.id f <$> M₂.runFrom program s := by
  let M₁' : Machine I (netSpec NetQ NetR) :=
    { State := M₁.State
      init := M₁.init
      handle := fun q => M₁.handle (.inr q) }
  have hlift : M₁.runFrom (liftNet program) (f s) = M₁'.runFrom program (f s) := by
    simp only [Machine.runFrom, liftNet, Machine.liftRightProgram, OracleComp.interpret_interpret]
    congr 2
    funext q
    rcases q with k | q
    · simp only [sumHandler, OracleComp.interpret_query, Machine.handler]
    · simp only [sumHandler, ProbOracleComp.query, OracleComp.interpret_query, Machine.handler, M₁']
  rw [hlift]
  exact Machine.runFrom_map_state M₁' M₂ f h program s

/-- If the prefix `m` of a network-port program returns `(x, f')` deterministically against a
protocol-interface machine `R`, then `liftNet (m >>= g)` continues from `f'` with `g x`. -/
theorem runFrom_liftNet_bind_of_pure {α β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {m : ProbOracleComp (netSpec NetQ NetR) α} (g : α → ProbOracleComp (netSpec NetQ NetR) β)
    {f f' : R.State} {x : α} (h : R.runFrom (liftNet m) f = pure (x, f')) :
    R.runFrom (liftNet (m >>= g)) f = R.runFrom (liftNet (g x)) f' := by
  dsimp only [liftNet] at h ⊢
  rw [Machine.liftRightProgram_bind, Machine.runFrom_bind, h, pure_bind]

/-- The adversary in front of the network port: party queries pass through unchanged, and the
adversary's activations call the network port. -/
abbrev liftAdversary (A : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) :
    Machine (protocolSpec n In Out NetQ NetR) (execSpec n In Out AdvQ AdvR) :=
  Machine.liftRight (partySpec n In Out) A

/-- The closed system the environment talks to: the adversary in front of the corruption-routed
protocol. -/
@[expose] def execMachine (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ)
    (C : Finset (Fin n)) : Machine OracleSpec.empty (execSpec n In Out AdvQ AdvR) :=
  (liftAdversary (A κ C)).comp (corruptRouter C (π κ C))

/-- Library infrastructure (no cited result): an honest party query (`i ∉ C`) to `execMachine`
bypasses the adversary, runs `π κ C` on party `i`, and leaves the adversary's state unchanged. -/
theorem execMachine_handle_inl_of_notMem (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : (execMachine π A κ C).State) :
    ((execMachine π A κ C).handle (.inl (i, x))).run s =
      (fun p : Option Out × (π κ C).State =>
        ((p.1, (s.1, p.2)) : Option Out × (execMachine π A κ C).State)) <$>
        ((π κ C).handle (.inl (i, x))).run s.2 := by
  rcases s with ⟨sA, sP⟩
  change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (π κ C)).runFrom
    ((StateT.lift (queryParty i x)).run sA) sP = _
  simp only [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem C (π κ C) hi]
  exact Functor.map_map _ _ _

/-- Library infrastructure (no cited result): a corrupted party query (`i ∈ C`) to `execMachine`
returns `none` without invoking the adversary or changing either state. -/
@[simp] theorem execMachine_handle_inl_of_mem (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∈ C) (x : In) :
    (execMachine π A κ C).handle (.inl (i, x)) = pure none := by
  funext ⟨sA, sP⟩
  change Equiv.prodAssoc _ _ _ <$> (corruptRouter C (π κ C)).runFrom
    ((StateT.lift (queryParty i x)).run sA) sP = pure (none, (sA, sP))
  simp only [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inl_of_mem C (π κ C) hi, StateT.run_pure, map_pure]
  rfl

/-- Library infrastructure (no cited result): an adversary query `q` to `execMachine` runs
`(A κ C).handle q` lifted onto the network port against `corruptRouter C (π κ C)` and reassociates
the resulting state pair. -/
theorem execMachine_handle_inr (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (q : AdvQ) (s : (execMachine π A κ C).State) :
    ((execMachine π A κ C).handle (.inr q)).run s =
      (fun (((r, sA), sP) : (AdvR × (A κ C).State) × (corruptRouter C (π κ C)).State) =>
        ((r, (sA, sP)) : AdvR × (execMachine π A κ C).State)) <$>
        (corruptRouter C (π κ C)).runFrom (liftNet (((A κ C).handle q).run s.1)) s.2 := rfl

/-- The UC execution experiment: the environment's output bit when it interacts with protocol `π`
and adversary `A`, with corrupted parties `C`, security parameter `κ` and auxiliary input `z`. -/
@[expose] def exec (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) : ProbComp Bool :=
  (execMachine π A κ C).run (Z κ z)

variable {NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}

/-- The advantage of the environment `Z` in distinguishing protocol `π` with adversary `A` from
protocol `φ` with adversary `S`. -/
@[expose] noncomputable def advantage (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) : NNReal :=
  Game.advantage (exec π A C Z κ z).eval (exec φ S C Z κ z).eval

/-- An execution cannot be distinguished from itself. -/
@[simp] theorem advantage_self (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage π π A A C Z κ z = 0 :=
  Game.advantage_self _

/-- The advantage is symmetric. -/
theorem advantage_comm (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage π φ A S C Z κ z = advantage φ π S A C Z κ z :=
  Game.advantage_comm _ _

/-- The triangle inequality through an intermediate protocol and adversary. -/
theorem advantage_triangle (π₁ : Protocol n In Out NetQ₁ NetR₁) (π₂ : Protocol n In Out NetQ₂ NetR₂)
    (π₃ : Protocol n In Out NetQ₃ NetR₃)
    (A₁ : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (A₂ : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (A₃ : ExecAdversary n In Out NetQ₃ NetR₃ AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage π₁ π₃ A₁ A₃ C Z κ z ≤
      advantage π₁ π₂ A₁ A₂ C Z κ z + advantage π₂ π₃ A₂ A₃ C Z κ z :=
  Game.advantage_triangle _ _ _

end Execution

/-! ### Polynomial budgets -/

section Budgets

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

/-- Polynomial oracle-call-count bound on protocol activations (bounding oracle call counts only
and leaving local computation unbounded, in this library's novel call-bounded port model;
computational polynomial-time machine execution is open in #6043): every activation of the protocol
at security parameter `κ` makes at most `p.eval κ` calls. -/
@[expose] def Protocol.PolyBounded (π : Protocol n In Out NetQ NetR) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (π κ C).IsBounded (p.eval κ)

/-- Polynomial oracle-call-count bound on adversary activations (bounding oracle call counts only
and leaving local computation unbounded, in this library's novel call-bounded port model;
computational polynomial-time machine execution is open in #6043): every activation of the adversary
at security parameter `κ` makes at most `p.eval κ` calls. -/
@[expose] def Adversary.PolyBounded (A : Adversary n AdvQ AdvR NetQ NetR) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

/-- Polynomial oracle-call-count bound on an environment (bounding oracle call counts only and
leaving local computation unbounded, in this library's novel call-bounded port model; computational
polynomial-time machine execution is open in #6043): at security parameter `κ`, the environment
makes at most `p.eval κ` calls in total, counting its private samples, whatever its auxiliary
input. -/
@[expose] def Environment.PolyBounded (Z : Environment n In Out AdvQ AdvR) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ z, (Z κ z).IsQueryBounded (p.eval κ)

/-- The simulator budget `pS` is at most `g` evaluated at the security parameter plus the adversary
budget `pA`. Since polynomials over `ℕ` are monotone, this is a bound by a polynomial in both the
security parameter and the adversary's budget. -/
@[expose] def SimPolyBound (g pA pS : Polynomial ℕ) : Prop :=
  ∀ κ : ℕ, pS.eval κ ≤ g.eval (κ + pA.eval κ)

theorem Protocol.PolyBounded.mono {π : Protocol n In Out NetQ NetR} {p q : Polynomial ℕ}
    (h : π.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : π.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem Adversary.PolyBounded.mono {A : Adversary n AdvQ AdvR NetQ NetR} {p q : Polynomial ℕ}
    (h : A.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : A.PolyBounded q :=
  fun κ C => (h κ C).mono (hpq κ)

theorem Environment.PolyBounded.mono {Z : Environment n In Out AdvQ AdvR} {p q : Polynomial ℕ}
    (h : Z.PolyBounded p) (hpq : ∀ κ, p.eval κ ≤ q.eval κ) : Z.PolyBounded q :=
  fun κ z => (h κ z).mono (hpq _)

/-- An adversary's own budget is a simulator budget for it. -/
theorem SimPolyBound.refl (pA : Polynomial ℕ) : SimPolyBound Polynomial.X pA pA := fun κ => by
  simp only [Polynomial.eval_X]
  exact Nat.le_add_left _ _

/-- Simulator budgets compose: a simulator for a simulator. -/
theorem SimPolyBound.trans {g₁₂ g₂₃ pA pS₂ pS₃ : Polynomial ℕ} (h₁₂ : SimPolyBound g₁₂ pA pS₂)
    (h₂₃ : SimPolyBound g₂₃ pS₂ pS₃) :
    SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA pS₃ := fun κ => by
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  calc pS₃.eval κ ≤ g₂₃.eval (κ + pS₂.eval κ) := h₂₃ κ
    _ ≤ g₂₃.eval (κ + pA.eval κ + g₁₂.eval (κ + pA.eval κ)) :=
      g₂₃.eval_mono (Nat.add_le_add (Nat.le_add_right _ _) (h₁₂ κ))

/-- The simulator's budget is dominated pointwise by `g` composed with `X + pA`. -/
theorem SimPolyBound.le_eval_comp {g pA pS : Polynomial ℕ} (h : SimPolyBound g pA pS) (κ : ℕ) :
    pS.eval κ ≤ (g.comp (Polynomial.X + pA)).eval κ := by
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  exact h κ

end Budgets

end Cslib.Crypto.Protocols.UC
