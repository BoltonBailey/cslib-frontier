/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Single-step routing, network batching, and closed evaluation for UC protocols

Generic one-step routing, deterministic `corruptRouter` step equations, sequential network-call
batching (`queryNetAll`), and closed-evaluation wiring lemmas for composed UC protocols
(`corruptRouter C (compose ρ σ κ C)`). All definitions and lemmas in this module are original
library infrastructure (no cited definition or result).

## Main definitions

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep`: one step of a functionality seen
  through static-corruption routing.
* `Cslib.Crypto.Protocols.UC.idealNetOracle`: network-port oracle exposed to the simulator when
  interacting with `corruptRouter C (F.toProtocol κ C)`, with party-input and backdoor equations
  `Cslib.Crypto.Protocols.UC.idealNetOracle_inl` and `Cslib.Crypto.Protocols.UC.idealNetOracle_inr`.
* `Cslib.Crypto.Protocols.UC.queryNetAll`: issue a list of network queries in order and ignore the
  replies.

## Main results

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep_eq_corruptRouter`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.routedStep_run_pure`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inl_run_pure`,
  `Cslib.Crypto.Protocols.UC.IdealFunctionality.corruptRouter_handle_inr_run_pure`: routed step
  equivalences and deterministic `corruptRouter` single-step laws.
* `Cslib.Crypto.Protocols.UC.queryNetAll_append`,
  `Cslib.Crypto.Protocols.UC.runFrom_liftNet_queryNet_map_pure`,
  `Cslib.Crypto.Protocols.UC.runFrom_liftNet_queryNetAll`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_queryNetAll`: network-call batching, append splitting,
  deterministic evaluation, and query budgets.
* `Cslib.Crypto.Protocols.UC.closeEval_toProtocol_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_toProtocol_inr`: closed single-step evaluation of
  `IdealFunctionality.toProtocol` on party inputs and backdoor queries.
* `Cslib.Crypto.Protocols.UC.runFrom_liftParty_bind_of_pure`: evaluates a pure `liftParty` bind
  continuation via `Machine.runFrom_bind`.
* `Cslib.Crypto.Protocols.UC.runFrom_corruptRouter_queryParty`,
  `Cslib.Crypto.Protocols.UC.runFrom_corruptRouter_toProtocol_queryParty_pure`: an honest party
  query `queryParty i x` (`i ∉ C`) against `corruptRouter C P` evaluates `P`'s party handler
  (and specializes for pure `F.toProtocol`).
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_party_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_routed_party`: closed evaluation of
  party and adversary-routed party activations of `corruptRouter C (compose ρ σ κ C)`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inr_inr_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inr_inr_inr`: generic closed-step lemmas for
  corrupted hybrid-protocol composition over an arbitrary subroutine machine `P`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_hybridNet_sample_bind`: closed
  evaluation of hybrid-network scheduling queries `.inr (.inr (.inl q))`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_subNet`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_compose_subNet_routedPure`: closed
  evaluation of direct subroutine-network queries `.inr (.inr (.inr subQ))`.
* `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inl_of_mem`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inl_of_notMem`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inr`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_queryParty`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_dummyBack`: generic closed-step lemmas
  for `execMachine F.toProtocol S κ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}

/-! ### Routed steps and deterministic `corruptRouter` handlers -/

/-- One step of the functionality `G` as it is seen through static-corruption routing with
corrupted parties `C`: an input to a corrupted party runs the party's step, an input to an honest
party is refused, and a backdoor query runs the backdoor step. A protocol that keeps the state of
`G` and answers its network port with this step embeds `G`
(`IdealFunctionality.routedStep_eq_corruptRouter`). -/
@[expose] def IdealFunctionality.routedStep {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) :
    RoutedNetQ n In BackQ → StateT G.State ProbComp (RoutedNetR Out BackR) :=
  routeNet C G.onInput G.onBackdoor

/-- The routed step of a functionality is the network port of its ideal protocol behind
`corruptRouter`, as a private sample of the caller. -/
theorem IdealFunctionality.routedStep_eq_corruptRouter {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr q)).run s =
      ProbOracleComp.sample ((G.routedStep C q).run s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi, IdealFunctionality.routedStep, routeNet,
        hi, ↓reduceIte]
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
      rfl
  · uc_norm [corruptRouter_handle_inr_inr, IdealFunctionality.routedStep, routeNet]

/-- If the handlers of a functionality return the step functions `onIn` and `onBack`, its routed
step returns `routedPure`. -/
theorem IdealFunctionality.routedStep_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    (G.routedStep C q).run s = pure (routedPure C onIn onBack q s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rw [StateT.run_map, hIn, map_pure]
      rfl
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rfl
  · simp only [IdealFunctionality.routedStep, routedPure, routeNet]
    rw [StateT.run_map, hBack, map_pure]
    rfl

/-- A party activation of a deterministic functionality behind `corruptRouter` runs `onIn` only for
honest parties. -/
theorem IdealFunctionality.corruptRouter_handle_inl_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s)) (i : Fin n) (x : In)
    (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inl (i, x))).run s =
      pure (if i ∈ C then (none, s) else onIn i x s) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi]
    simp only [hi, ↓reduceIte]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem C _ hi]
    simp only [hi, ↓reduceIte]
    change ProbOracleComp.sample ((G.onInput i x).run s) = _
    rw [hIn]
    rfl

/-- Any network activation of a deterministic functionality behind `corruptRouter` evaluates to
`routedPure`. -/
theorem IdealFunctionality.corruptRouter_handle_inr_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((corruptRouter C (G.toProtocol κ C)).handle (.inr q)).run s =
      pure (routedPure C onIn onBack q s) := by
  rw [G.routedStep_eq_corruptRouter κ C q s, G.routedStep_run_pure C hIn hBack]
  rfl

/-! ### Batching network calls -/

/-- Issue the network calls of a list in order and ignore the replies. -/
@[expose] def queryNetAll {Q R : Type} (qs : List Q) : ProbOracleComp (netSpec Q R) Unit :=
  qs.foldlM (fun _ q => (fun _ => ()) <$> queryNet q) ()

/-- `queryNetAll` over `qs₁ ++ qs₂` sequences `queryNetAll qs₁` and `queryNetAll qs₂`. -/
theorem queryNetAll_append {Q R : Type} (qs₁ qs₂ : List Q) :
    queryNetAll (R := R) (qs₁ ++ qs₂) =
      (queryNetAll (R := R) qs₁ >>= fun _ => queryNetAll (R := R) qs₂) := by
  dsimp only [queryNetAll]
  rw [List.foldlM_append]

/-- A mapped network call against a machine whose network activation `(R.handle (.inr q)).run s`
returns `pure res` maps `g` over `res.1`. -/
theorem runFrom_liftNet_queryNet_map_pure {n : ℕ} {In Out NetQ NetR β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (g : NetR → β) (q : NetQ) (s : R.State) (res : NetR × R.State)
    (hstep : (R.handle (.inr q)).run s = pure res) :
    R.runFrom (liftNet (g <$> queryNet q)) s = pure (g res.1, res.2) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.liftRightProgram_query,
    Machine.runFrom_query, hstep]
  rfl

/-- Running `queryNetAll qs` against a deterministic protocol-port machine folds `(step q s).2` over
`qs`. -/
theorem runFrom_liftNet_queryNetAll {n : ℕ} {In Out NetQ NetR : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (step : NetQ → R.State → NetR × R.State)
    (hstep : ∀ q s, (R.handle (.inr q)).run s = pure (step q s))
    (qs : List NetQ) (s : R.State) :
    R.runFrom (liftNet (queryNetAll (R := NetR) qs)) s =
      pure ((), qs.foldl (fun s q => (step q s).2) s) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [queryNetAll, List.foldlM_cons]
    exact (runFrom_liftNet_bind_of_pure R _
      (runFrom_liftNet_queryNet_map_pure R (fun _ => ()) q s (step q s) (hstep q s))).trans
      (ih _)

/-- `queryNetAll qs` makes at most `qs.length` calls. -/
theorem isQueryBounded_queryNetAll {Q R : Type} (qs : List Q) :
    (queryNetAll (R := R) qs).IsQueryBounded qs.length := by
  have hf : ∀ (_ : Unit) (q : Q),
      ((fun _ => ()) <$> queryNet (NetR := R) q).IsQueryBounded 1 := fun _ q =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  simpa only [queryNetAll, Nat.mul_one] using OracleComp.IsCostBounded.foldlM hf () qs

/-! ### Composed protocol closed-evaluation wiring -/

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a party input reduces to
`onInput`. -/
theorem closeEval_toProtocol_inl (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (x : In) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inl (i, x))).run s) =
      ((F.onInput i x).run s).eval :=
  Machine.closeEval_sample ((F.onInput i x).run s)

/-- Evaluating one activation of `IdealFunctionality.toProtocol` on a backdoor query reduces to
`onBackdoor`. -/
theorem closeEval_toProtocol_inr (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ)
    (C : Finset (Fin n)) (q : NetQ) (s : F.State) :
    Machine.closeEval (((F.toProtocol κ C).handle (.inr q)).run s) =
      ((F.onBackdoor q).run s).eval :=
  Machine.closeEval_sample ((F.onBackdoor q).run s)

/-- If a party-port program prefix `p` evaluates purely to `(a, s')` against a protocol-interface
machine `R`, then `liftParty (p >>= k)` continues from `s'` with `k a`. -/
theorem runFrom_liftParty_bind_of_pure {n : ℕ} {In Out NetQ NetR α β : Type}
    (R : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {p : ProbOracleComp (partySpec n In Out) α}
    (k : α → ProbOracleComp (partySpec n In Out) β) {s s' : R.State} {a : α}
    (hp : R.runFrom (liftParty p) s = pure (a, s')) :
    R.runFrom (liftParty (p >>= k)) s = R.runFrom (liftParty (k a)) s' := by
  rw [liftParty_bind, Machine.runFrom_bind, hp, pure_bind]

/-- Running an honest party query `queryParty i x` (`i ∉ C`) against `corruptRouter C P`
evaluates `P`'s party-port handler on `(.inl (i, x))`. -/
theorem runFrom_corruptRouter_queryParty (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : P.State) :
    (corruptRouter C P).runFrom (queryParty i x) s = (P.handle (.inl (i, x))).run s := by
  erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C P hi x]; rfl

/-- Specialization of `runFrom_corruptRouter_queryParty` for `F.toProtocol` when
`(F.onInput i x).run s` is pure (`(F.onInput i x).run s = pure res`). -/
theorem runFrom_corruptRouter_toProtocol_queryParty_pure
    (F : IdealFunctionality n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : F.State)
    (res : Option Out × F.State) (h : (F.onInput i x).run s = pure res) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x) s = pure res := by
  rw [runFrom_corruptRouter_queryParty C (F.toProtocol κ C) hi x s]
  change ProbOracleComp.sample ((F.onInput i x).run s) = _
  rw [h, ProbOracleComp.sample_pure]

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a party query `.inl (i, x)` when
`ρ` handles honest party inputs purely as `pure (r, sρ')`: returns `none` unchanged for `i ∈ C`,
and `(r, (sρ', sσ))` otherwise. -/
theorem closeEval_corruptRouter_compose_party_pure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (sρ sρ' : (ρ κ C).State) (sσ : (σ κ C).State)
    (r : Option Out)
    (h : i ∉ C → ((ρ κ C).handle (.inl (i, x))).run sρ = pure (r, sρ')) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inl (i, x))).run (sρ, sσ)) =
      if i ∈ C then PMF.pure (none, (sρ, sσ))
      else PMF.pure (r, (sρ', sσ)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_mem C _ hi]
    exact Machine.closeEval_pure _
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle,
      hybridWrap_handle_inl, h hi, liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map]
    rfl

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on an adversary-routed party query
`.inr (.inl (i, x))` when `ρ` handles corrupted party inputs purely as `pure (none, sρ)`: always
returns `.inl none` without changing state. -/
theorem closeEval_corruptRouter_compose_routed_party
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (sρ : (ρ κ C).State) (sσ : (σ κ C).State)
    (h : i ∈ C → ((ρ κ C).handle (.inl (i, x))).run sρ = pure (none, sρ)) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inl (i, x)))).run (sρ, sσ)) =
      PMF.pure (.inl none, (sρ, sσ)) := by
  by_cases hi : i ∈ C
  · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle,
      hybridWrap_handle_inl, h hi, liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
an honest party input (`i ∉ C`): `M`'s party handler runs with subroutine calls answered by
`P`'s party port. -/
theorem closeEval_corruptHybrid_inl (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    {i : Fin n} (hi : i ∉ C) (x : In) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inl (i, x))).run (sA, sP)) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inl (i, x))).run sA) sP).map
        fun ((reply, sA'), sP') => (reply, (sA', sP')) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  refine (Machine.closeEval_comp_handle (hybridWrap M) P (.inl (i, x)) sA sP).trans ?_
  refine (congrArg (PMF.map _) (closeEval_runFrom_liftParty P _ sP)).trans ?_
  rfl

private theorem closeEval_corruptHybrid_inr_inr_step {α : Type} (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    (y : NetQ ⊕ NQ) {sA : M.State} {sP : P.State}
    {μ : PMF α} {f : α → NetR ⊕ NR} {g : α → M.State × P.State}
    (h : Machine.closeEval (P.runFrom (((hybridWrap (NQ := NQ) (NR := NR) M).handle
        (.inr y)).run sA) sP) =
      μ.map fun a => ((f a, (g a).1), (g a).2)) :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inr (.inr y))).run (sA, sP)) =
      μ.map fun a => ((Sum.inr (f a) : RoutedNetR Out (NetR ⊕ NR)), g a) := by
  refine (closeEval_corruptRouter_inr_inr C _ y _).trans ?_
  refine (congrArg (PMF.map _)
    (Machine.closeEval_comp_handle (hybridWrap M) P (.inr y) sA sP)).trans ?_
  erw [h, PMF.map_comp, PMF.map_comp]
  rfl

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
an outer network query `.inr (.inr (.inl q))`: `M`'s network handler runs with subroutine calls
answered by `P`'s party port and wraps the reply in `Sum.inr (Sum.inl _)`. -/
theorem closeEval_corruptHybrid_inr_inr_inl (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    (q : NetQ) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inr (.inr (.inl q)))).run (sA, sP)) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inr q)).run sA) sP).map
        fun ((reply, sA'), sP') =>
          ((Sum.inr (Sum.inl reply) : RoutedNetR Out (NetR ⊕ NR)), (sA', sP')) := by
  refine closeEval_corruptHybrid_inr_inr_step C (.inl q)
    (f := fun p : (NetR × M.State) × P.State => Sum.inl p.1.1)
    (g := fun p : (NetR × M.State) × P.State => (p.1.2, p.2)) ?_
  uc_norm [hybridWrap_handle_inr_inl M q sA, closeEval_runFrom_liftParty]

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
a subroutine query `.inr (.inr (.inr q))`: forwards `q` directly to `P`'s network port and wraps
the reply in `Sum.inr (Sum.inr _)`. -/
theorem closeEval_corruptHybrid_inr_inr_inr (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    (q : NQ) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inr (.inr (.inr q)))).run (sA, sP)) =
      (Machine.closeEval ((P.handle (.inr q)).run sP)).map
        fun (reply, sP') =>
          ((Sum.inr (Sum.inr reply) : RoutedNetR Out (NetR ⊕ NR)), (sA, sP')) := by
  refine closeEval_corruptHybrid_inr_inr_step C (.inr q)
    (f := fun p : NR × P.State => Sum.inr p.1)
    (g := fun p : NR × P.State => (sA, p.2)) ?_
  uc_norm [hybridWrap_handle_inr_inr M q sA]

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a hybrid-network query
`.inr (.inr (.inl q))` reduces to `closeEval` of `(ρ κ C).handle (.inr q)` run against
`corruptRouter C (σ κ C)`. -/
theorem closeEval_corruptRouter_compose_hybridNet
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      (Machine.closeEval ((corruptRouter C (σ κ C)).runFrom
        (liftParty (((ρ κ C).handle (.inr q)).run sρ)) sσ)).map
        fun ((r, sρ'), sσ') => (.inr (.inl r), (sρ', sσ')) :=
  (closeEval_corruptHybrid_inr_inr_inl C q).trans
    (congrArg (PMF.map _)
      (closeEval_runFrom_liftParty (corruptRouter C (σ κ C)) _ sσ).symm)

/-- Pure specialization of `closeEval_corruptRouter_compose_hybridNet`: when running
`(ρ κ C).handle (.inr q)` from `sρ` against `corruptRouter C (σ κ C)` from `sσ` returns
`pure ((r, sρ'), sσ')`, closed evaluation returns `PMF.pure (.inr (.inl r), (sρ', sσ'))`. -/
theorem closeEval_corruptRouter_compose_hybridNet_pure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ sρ' : (ρ κ C).State) (sσ sσ' : (σ κ C).State) (r : NetR)
    (h : (corruptRouter C (σ κ C)).runFrom
        (liftParty (((ρ κ C).handle (.inr q)).run sρ)) sσ = pure ((r, sρ'), sσ')) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      PMF.pure (.inr (.inl r), (sρ', sσ')) := by
  erw [closeEval_corruptRouter_compose_hybridNet, h]
  uc_norm

/-- Sample-prefixed specialization of `closeEval_corruptRouter_compose_hybridNet`: marginalizes an
initial private `ProbComp` draw `p` out via `closeEval_runFrom_liftParty_sample_bind`. -/
theorem closeEval_corruptRouter_compose_hybridNet_sample_bind
    {α : Type} (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : NetQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State)
    (p : ProbComp α) (k : α → ProbOracleComp (partySpec n SubIn SubOut) (NetR × (ρ κ C).State))
    (h : ((ρ κ C).handle (.inr q)).run sρ = ProbOracleComp.sample p >>= k) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inl q)))).run (sρ, sσ)) =
      p.eval.bind fun a =>
        (Machine.closeEval ((corruptRouter C (σ κ C)).runFrom (liftParty (k a)) sσ)).map
          fun ((r, sρ'), sσ') => (.inr (.inl r), (sρ', sσ')) := by
  erw [closeEval_corruptRouter_compose_hybridNet, h]
  uc_norm

/-- Closed evaluation of `corruptRouter C (compose ρ σ κ C)` on a direct subroutine-network query
`.inr (.inr (.inr subQ))` delegates directly to `corruptRouter C (σ κ C)` without modifying
`ρ`'s state `sρ`. -/
theorem closeEval_corruptRouter_compose_subNet
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n SubIn NQ) (sρ : (ρ κ C).State) (sσ : (σ κ C).State) :
    Machine.closeEval (((corruptRouter C (compose ρ σ κ C)).handle
        (.inr (.inr (.inr subQ)))).run (sρ, sσ)) =
      (Machine.closeEval (((corruptRouter C (σ κ C)).handle (.inr subQ)).run sσ)).map
        fun (r, sσ') => (.inr (.inr r), (sρ, sσ')) :=
  closeEval_corruptHybrid_inr_inr_inr C subQ

/-- Specialization of `closeEval_corruptRouter_compose_subNet` when the subroutine `F.toProtocol`
answers party inputs and backdoor queries via pure functions `onIn` and `onBack`, reducing
`.inr (.inr (.inr subQ))` to `routedPure C onIn onBack subQ sσ`. -/
theorem closeEval_corruptRouter_compose_subNet_routedPure
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : NQ → F.State → NR × F.State)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (subQ : RoutedNetQ n SubIn NQ) (sρ : (ρ κ C).State) (sσ : F.State) :
    Machine.closeEval (((corruptRouter C (compose ρ F.toProtocol κ C)).handle
        (.inr (.inr (.inr subQ)))).run (sρ, sσ)) =
      PMF.pure (.inr (.inr (routedPure C onIn onBack subQ sσ).1),
        (sρ, (routedPure C onIn onBack subQ sσ).2)) := by
  erw [closeEval_corruptRouter_compose_subNet]
  rcases subQ with ⟨i, sx⟩ | bq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, closeEval_toProtocol_inl, hIn]
      uc_norm [routedPure_inl, hi, ↓reduceIte]
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi]
      uc_norm [routedPure_inl, hi, ↓reduceIte]
  · erw [closeEval_corruptRouter_inr_inr, closeEval_toProtocol_inr, hBack]
    uc_norm [routedPure_inr]

/-! ### Closed-step evaluation for `execMachine F.toProtocol S` -/

/-- Network-port oracle exposed to the simulator when interacting with
`corruptRouter C (F.toProtocol κ C)`: closed evaluation of `F.routedStep C`. -/
noncomputable def idealNetOracle {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    (q : RoutedNetQ n In BackQ) (s : F.State) :
    PMF (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) q × F.State) :=
  ((F.routedStep C q).run s).eval

/-- Evaluation of `idealNetOracle F C` on an adversary-routed party input `.inl (i, x)`. -/
theorem idealNetOracle_inl {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (i : Fin n) (x : In)
    (s : F.State) :
    idealNetOracle F C (.inl (i, x)) s =
      if i ∈ C then
        PMF.map (fun p : Option Out × F.State => (Sum.inl p.1, p.2))
          ((F.onInput i x).run s).eval
      else PMF.pure (.inl none, s) := by
  by_cases hi : i ∈ C
  · uc_norm [idealNetOracle, IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte]
  · simp only [idealNetOracle, IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte]
    rfl

/-- Evaluation of `idealNetOracle F C` on an adversary backdoor query `.inr q`. -/
theorem idealNetOracle_inr {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (q : BackQ)
    (s : F.State) :
    idealNetOracle F C (.inr q) s =
      PMF.map (fun p : BackR × F.State => (Sum.inr p.1, p.2))
        ((F.onBackdoor q).run s).eval := by
  uc_norm [idealNetOracle, IdealFunctionality.routedStep, routeNet_inr]

/-- Closed evaluation of `execMachine F.toProtocol S κ C` on a party-port input `.inl (i, x)`:
corrupted parties return `(none, s)`, while honest parties bypass `S` and evaluate
`(F.onInput i x).run s.2`. -/
theorem closeEval_execMachine_ideal_inl {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : In)
    (s : (S κ C).State × F.State) :
    (Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inl (i, x))).run s) :
        PMF (Option Out × ((S κ C).State × F.State))) =
      if i ∈ C then PMF.pure (none, s)
      else ((F.onInput i x).run s.2).eval.map fun p => (p.1, (s.1, p.2)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, execMachine_handle_inl_of_mem F.toProtocol S κ C hi]
    exact Machine.closeEval_pure (none, s)
  · simp only [hi, ↓reduceIte]
    erw [execMachine_handle_inl_of_notMem F.toProtocol S κ C hi x s, Machine.closeEval_map]
    exact congrArg (PMF.map _) (Machine.closeEval_sample ((F.onInput i x).run s.2))

/-- Corrupted-party specialization of `closeEval_execMachine_ideal_inl`. -/
theorem closeEval_execMachine_ideal_inl_of_mem {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C) (x : In)
    (s : (S κ C).State × F.State) :
    (Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inl (i, x))).run s) :
        PMF (Option Out × ((S κ C).State × F.State))) =
      PMF.pure (none, s) := by
  rw [closeEval_execMachine_ideal_inl]
  simp only [hi, ↓reduceIte]

/-- Honest-party specialization of `closeEval_execMachine_ideal_inl`. -/
theorem closeEval_execMachine_ideal_inl_of_notMem {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (x : In)
    (s : (S κ C).State × F.State) :
    (Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inl (i, x))).run s) :
        PMF (Option Out × ((S κ C).State × F.State))) =
      ((F.onInput i x).run s.2).eval.map fun p => (p.1, (s.1, p.2)) := by
  rw [closeEval_execMachine_ideal_inl]
  simp only [hi, ↓reduceIte]

/-- Closed evaluation of `execMachine F.toProtocol S κ C` on an adversary query `.inr q`:
runs `(S κ C).handle q` against `idealNetOracle F C`. -/
theorem closeEval_execMachine_ideal_inr {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ) (sS : (S κ C).State) (sF : F.State) :
    (Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inr q)).run (sS, sF)) :
        PMF (AdvR × ((S κ C).State × F.State))) =
      (ProbOracleComp.runWith (idealNetOracle F C) (((S κ C).handle q).run sS) sF).map
        (fun ((r, sS'), sF') => (r, (sS', sF'))) := by
  have h := congrArg Machine.closeEval (execMachine_handle_inr F.toProtocol S κ C q (sS, sF))
  refine h.trans ?_
  rw [Machine.closeEval_map, closeEval_runFrom_liftNet]
  congr 1
  have horacle : (fun nq (t : F.State) =>
      Machine.closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inr nq)).run t)) =
      idealNetOracle F C :=
    funext fun nq => funext fun t =>
      (congrArg Machine.closeEval (F.routedStep_eq_corruptRouter κ C nq t)).trans
        (Machine.closeEval_sample ((F.routedStep C nq).run t))
  exact congrFun (congrFun (congrArg ProbOracleComp.runWith horacle) _) sF

/-- Closed stepping of an honest-party query `queryParty i x >>= k` (`i ∉ C`) under
`execMachine F.toProtocol S κ C`: evaluates `(F.onInput i x).run sF` directly without touching
`S`'s state `sS`. -/
theorem closeEval_execMachine_ideal_queryParty {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (x : In)
    (k : Option Out → ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sS : (S κ C).State) (sF : F.State) :
    (Machine.closeEval ((execMachine F.toProtocol S κ C).runFrom
        (queryParty i x >>= k) (sS, sF)) :
        PMF (α × ((S κ C).State × F.State))) =
      ((F.onInput i x).run sF).eval.bind fun p =>
        Machine.closeEval ((execMachine F.toProtocol S κ C).runFrom (k p.1) (sS, p.2)) :=
  (Machine.closeEval_runFrom_query_bind (execMachine F.toProtocol S κ C)
    (.inl (i, x)) k (sS, sF)).trans
    ((congrArg (·.bind fun y => Machine.closeEval ((execMachine F.toProtocol S κ C).runFrom
        (k y.1) y.2))
      (closeEval_execMachine_ideal_inl_of_notMem F S κ hi x (sS, sF))).trans
      (PMF.bind_map _ _ _))

/-- Closed stepping of a dummy-adversary backdoor query `queryAdv (.inr bq) >>= k` under
`execMachine F.toProtocol (dummyAdversary n _ _) κ C`: evaluates `(F.onBackdoor bq).run sF` and
passes `.inr p.1` to `k`. -/
theorem closeEval_execMachine_ideal_dummyBack {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n)) (bq : BackQ)
    (k : RoutedNetR Out BackR →
      ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α)
    (sA : (dummyAdversary n (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) κ C).State)
    (sF : F.State) :
    (Machine.closeEval ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
        (queryAdv (.inr bq) >>= k) (sA, sF)) :
        PMF (α × ((dummyAdversary n (RoutedNetQ n In BackQ)
          (RoutedNetR Out BackR) κ C).State × F.State))) =
      ((F.onBackdoor bq).run sF).eval.bind fun p =>
        Machine.closeEval ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
          (k (.inr p.1)) (sA, p.2)) := by
  have h1 := closeEval_execMachine_ideal_inr F
    (dummyAdversary n (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) κ C (.inr bq) sA sF
  have h2 : ProbOracleComp.runWith (idealNetOracle F C)
      ((fun a => (a, sA)) <$> ProbOracleComp.query (.inr bq)) sF =
      (((F.onBackdoor bq).run sF).eval).map fun p => ((Sum.inr p.1, sA), p.2) := by
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, idealNetOracle_inr, PMF.map_comp]
    rfl
  have hstep : Machine.closeEval
      (((execMachine F.toProtocol (dummyAdversary n _ _) κ C).handle (.inr (.inr bq))).run
        (sA, sF)) =
      (((F.onBackdoor bq).run sF).eval).map fun p => (Sum.inr p.1, (sA, p.2)) :=
    h1.trans ((congrArg (PMF.map fun ((r, sS'), sF') => (r, (sS', sF'))) h2).trans
      (PMF.map_comp _ _ _))
  refine (Machine.closeEval_runFrom_query_bind
    (execMachine F.toProtocol (dummyAdversary n _ _) κ C) (.inr (.inr bq)) k (sA, sF)).trans
    ((congrArg (·.bind fun y => Machine.closeEval
      ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom (k y.1) y.2)) hstep).trans
      (PMF.bind_map _ _ _))

end Cslib.Crypto.Protocols.UC
