/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Call-Cost Budgets and Quantitative `gRO` Separations

Concrete call-cost, coin-bit-budget, local-realization, and sharp quantitative non-programmability
infrastructure for the shared non-programmable Global Random Oracle (`gRO` in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO`) atop
`CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete`.

## Model and scope

* **Originality:** All definitions and theorems in this module are **original library
  infrastructure** (not a formalization of a cited theorem from [CanettiDPW2007] or
  [Canetti2020], which are cited for model context only).
* **Statistical, call-bounded global-setup port model (#6043, #11047):** Participants have
  unbounded local computation, fixed party count `n`, static corruptions `C : Finset (Fin n)`, and
  pull-only communication sharing one live `gRO outLen` instance. Both `Machine.IsBounded` and
  `gWithinCalls` (`OracleComp.IsQueryBounded`) charge `1` per **external oracle query and private
  random sample** on every path (contrast `ProbOracleComp.IsQueryBounded`), while `gROCoinBitCost`
  charges `Nat.clog 2 (k + 1)` coin bits per `ProbComp.unifFin k` draw (`0` on `gRO` cache hits
  and exact `outLen κ` on misses).
* **Tight multi-query and composite execution bounds:** Because `(gRO outLen κ).init` makes `0`
  calls (`pure []`) and every activation makes at most `1` call (`0` on hit, `1` on miss),
  `gRO_runFrom_isQueryBounded`, `gRO_run_isQueryBounded`, and `globalExec_gRO_isQueryBounded` avoid
  the factor-`2` overhead of generic `Machine.isQueryBounded_runFrom` / `IsBounded.comp`.
* **Local realization and `1`-vs-`2` separations:** `localROProto` realizes `indepROFunc` with
  `0` distinguishing error (`localROProto_indistinguishableWithin_indepROFunc` over arbitrary
  `{Resource : Type*}` and `Within`, and `localROProto_realizesWithin_indepROFunc` /
  `localROProto_realizes_indepROFunc`). For any corruption set `C : Finset (Fin 1)`, `1`-query
  environments (`ProbOracleComp.IsQueryBounded · 1`) achieve `0` advantage against
  `gDummyAdversary`, whereas `2`-query `roMismatchEnv` achieves exact advantage
  `1 - (2⁻¹ : ℝ≥0) ^ (outLen κ)` against arbitrary simulators for `indepROFunc` (and exact `1`
  for `flipROProto` whenever `1 ≤ outLen κ`); similarly `sameKeyCheckProg` achieves advantage
  `1 - (2⁻¹ : ℝ≥0) ^ (outLen κ)` separating `gRO` from `uncachedROSetup`, whereas every `1`-query
  distinguisher (`ProbOracleComp.IsQueryBounded · 1`) gets `0` advantage.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gROCoinBitCost`: coin-bit cost charging `Nat.clog 2 (k + 1)` bits per
  `unifFin k` draw (`0` on `gRO` cache hit, `outLen κ` on cache miss).
* `Cslib.Crypto.Protocols.UC.gROReaderProto`, `Cslib.Crypto.Protocols.UC.indepROFunc`,
  `Cslib.Crypto.Protocols.UC.localROProto`: `1`-party global `gRO`-reading protocol, local
  private-RO ideal functionality, and plain-UC closed local-RO protocol.
* `Cslib.Crypto.Protocols.UC.flipROProto`, `Cslib.Crypto.Protocols.UC.roMismatchEnv`:
  bit-complementing deviating protocol and minimal `2`-query non-programmability environment.
* `Cslib.Crypto.Protocols.UC.uncachedROSetup`, `Cslib.Crypto.Protocols.UC.sameKeyCheckProg`:
  stateless uncached oracle setup and `2`-query cache-consistency distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.gRO_handle_isCostBounded_of_lookup_some`,
  `Cslib.Crypto.Protocols.UC.gRO_handle_isCostBounded_coinBits`: exact cache-hit (`0` cost for
  arbitrary `cost`) and per-activation (`outLen κ` coin bits) characterizations of `gRO`.
* `Cslib.Crypto.Protocols.UC.gRO_runFrom_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.gRO_run_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_isCostBounded_of_cached`,
  `Cslib.Crypto.Protocols.UC.gRO_runFrom_isCostBounded_coinBits`,
  `Cslib.Crypto.Protocols.UC.globalExec_gRO_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.globalExec_gRO_gCompose_isQueryBounded`: tight factor-`1` query and
  coin-bit bounds for `gRO` runs, cached runs (`0` cost for arbitrary `cost`), and composed GUC
  executions.
* `Cslib.Crypto.Protocols.UC.gRO_closeEval_handle_miss_apply`: exact `(2 ^ outLen κ)⁻¹` fresh
  miss mass per length-`outLen κ` digest.
* `Cslib.Crypto.Protocols.UC.localROProto_indistinguishableWithin_indepROFunc`,
  `Cslib.Crypto.Protocols.UC.localROProto_realizesWithin_indepROFunc`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_indepRO_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_indepRO_eq`,
  `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_gROReader_indepRO`,
  `Cslib.Crypto.Protocols.UC.not_gRealizesWithin_gROReader_indepRO`: minimal `q = 2`
  non-programmability separation (`1 - (2⁻¹) ^ outLen κ`, `0` at `q = 1`), contrasting with
  `0`-error local-RO realization.
* `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_flipRO_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_reader_flipRO_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_gROReader_flipRO`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_uncached_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.gRO_advantage_uncached_twoQueries_eq`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_gRO_uncached`: minimal `q = 2` exact-`1`
  deviating-protocol separation (for `1 ≤ outLen κ`) and `1 - (2⁻¹) ^ outLen κ` uncached-oracle
  separation (`0` at `q = 1`).

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432): shared global-RO model context.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC and call-bounded execution
  context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Cache-hit / cache-miss budgets, coin-bit budgets, and tight `gRO` query bounds -/

/-- Random-coin bit cost on closed `ProbOracleComp OracleSpec.empty` programs: each uniform choice
`ProbComp.unifFin k` from `Fin (k + 1)` charges `Nat.clog 2 (k + 1)` bits. -/
@[expose] def gROCoinBitCost : ℕ ⊕ Empty → ℕ
  | .inl k => Nat.clog 2 (k + 1)
  | .inr e => e.elim

/-- On a cache hit `cache.lookup q = some v`, `gRO` returns `(v, cache)` without sampling. -/
@[simp]
theorem gRO_handle_of_lookup_some (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (v : List Bool) (h : cache.lookup q = some v) :
    ((gRO outLen κ).handle q).run cache = pure (v, cache) := by
  dsimp only [gRO, StateT.run]
  rw [memoize_of_some _ _ _ _ h, ProbOracleComp.sample_pure]

/-- On a cache miss `cache.lookup q = none`, `gRO` draws one `BitString.uniformBits (outLen κ)`
digest and prepends `(q, v)` to the cache. -/
@[simp, scoped grind =]
theorem gRO_handle_of_lookup_none (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (h : cache.lookup q = none) :
    ((gRO outLen κ).handle q).run cache =
      (fun v => (v, (q, v) :: cache)) <$>
        ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
  dsimp only [gRO, StateT.run]
  rw [memoize_of_none _ _ _ h, ProbOracleComp.sample_bind]
  simp only [ProbOracleComp.sample_pure, bind_pure_comp]

/-- Exact cache-hit cost (`0` for arbitrary `cost`): when `q` is in `cache`, `gRO` spends `0`
cost. -/
theorem gRO_handle_isCostBounded_of_lookup_some {cost : ℕ ⊕ Empty → ℕ}
    (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) (cache : List (List Bool × List Bool))
    (v : List Bool) (h : cache.lookup q = some v) :
    OracleComp.IsCostBounded cost (((gRO outLen κ).handle q).run cache) 0 := by
  rw [gRO_handle_of_lookup_some outLen κ q cache v h]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Exact `outLen κ`-bit sampling budget for `ProbOracleComp.sample (BitString.uniformBits m)`. -/
private theorem gRO_uniformBits_isCostBounded_coinBits (m : ℕ) :
    OracleComp.IsCostBounded gROCoinBitCost
      (ProbOracleComp.sample (spec := OracleSpec.empty) (BitString.uniformBits m)) m := by
  rw [BitString.uniformBits, ProbOracleComp.sample_map, OracleComp.isCostBounded_map_iff,
    ProbOracleComp.sample_unifFin]
  have hq : OracleComp.IsCostBounded gROCoinBitCost
      (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl (2 ^ m - 1)))
      (gROCoinBitCost (.inl (2 ^ m - 1))) :=
    OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl (2 ^ m - 1))
  simpa only [gROCoinBitCost, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.clog_pow 2 m Nat.one_lt_two] using hq

/-- Every `gRO` activation spends at most `outLen κ` coin bits from any cache state. -/
theorem gRO_handle_isCostBounded_coinBits (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    OracleComp.IsCostBounded gROCoinBitCost (((gRO outLen κ).handle q).run cache) (outLen κ) := by
  cases h : cache.lookup q with
  | some v =>
    exact (gRO_handle_isCostBounded_of_lookup_some outLen κ q cache v h).mono (Nat.zero_le _)
  | none =>
    rw [gRO_handle_of_lookup_none outLen κ q cache h]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (gRO_uniformBits_isCostBounded_coinBits (outLen κ))

/-- Tight factor-`1` query-budget preservation for `gRO.runFrom`: running an `m`-call program
over `gRO` from any cache preserves `OracleComp.IsQueryBounded m` without factor-`2` overhead. -/
theorem gRO_runFrom_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {m : ℕ} (h : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((gRO outLen κ).runFrom prog cache) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h cache
  rcases q with k | q₀
  · change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) 1
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_unifFin]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl k))
  · exact (gRO_isBounded outLen κ).2 q₀ s

/-- Tight factor-`1` query-budget preservation for `gRO.run`: since `(gRO outLen κ).init = pure []`
has `0` cost, closing `prog` of budget `m` against `gRO` stays within `m` calls. -/
theorem gRO_run_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    {m : ℕ} (h : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((gRO outLen κ).run prog) m := by
  refine Machine.isQueryBounded_closeProgram ?_
  uc_norm [Machine.link]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (gRO_runFrom_isQueryBounded outLen κ prog [] h)

/-- Coin-bit budget preservation for `(gRO outLen κ).runFrom`: each `unifFin k` draw charges
`Nat.clog 2 (k + 1)` bits and each `gRO` query charges at most `outLen κ` bits. -/
theorem gRO_runFrom_isCostBounded_coinBits (outLen : ℕ → ℕ) (κ : ℕ)
    {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool)) {B : ℕ}
    (h : OracleComp.IsCostBounded
      (Sum.elim (fun k => Nat.clog 2 (k + 1)) (fun _ => outLen κ)) prog B) :
    OracleComp.IsCostBounded gROCoinBitCost ((gRO outLen κ).runFrom prog cache) B := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h cache
  rcases q with k | q₀
  · change OracleComp.IsCostBounded gROCoinBitCost
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) (Nat.clog 2 (k + 1))
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_unifFin]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl k))
  · exact gRO_handle_isCostBounded_coinBits outLen κ q₀ s

/-- A query-only program whose queries all hit `cache` incurs `0` cost under `gRO` for arbitrary
cost function `cost`. -/
theorem gRO_runFrom_isCostBounded_of_cached {cost : ℕ ⊕ Empty → ℕ}
    (outLen : ℕ → ℕ) (κ : ℕ) {α : Type} (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) α)
    (cache : List (List Bool × List Bool))
    (hc : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) (fun q => (cache.lookup q).isSome)) prog) :
    OracleComp.IsCostBounded cost ((gRO outLen κ).runFrom prog cache) 0 := by
  induction prog using OracleComp.induction with
  | pure a => exact OracleComp.IsCostBounded.pure _ 0
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hc
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hc
    rcases q with k | q₀
    · exact False.elim hq.1
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq.1
      change OracleComp.IsCostBounded cost
        ((gRO outLen κ).runFrom (ProbOracleComp.query q₀ >>= cont) cache) 0
      uc_norm [gRO_handle_of_lookup_some outLen κ q₀ cache v hv]
      exact ih v (hq.2 v)

private theorem gRO_run_link_shareRight_isQueryBounded (outLen : ℕ → ℕ) (κ : ℕ) {n : ℕ}
    {In Out NetQ NetR : Type} (C : Finset (Fin n))
    {M : Machine (netSpec (List Bool) (List Bool)) (protocolSpec n In Out NetQ NetR)}
    {env : ProbOracleComp
      (execSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ
        netSpec (List Bool) (List Bool)) Bool}
    {qM qE : ℕ} (hM : M.IsBounded qM) (hE : OracleComp.IsQueryBounded env qE) :
    OracleComp.IsQueryBounded
      ((gRO outLen κ).run (Machine.link (shareRight (routeCorrupt C M)) env))
      (ucAbsorbBound qE qM) :=
  gRO_run_isQueryBounded outLen κ _
    (Machine.isQueryBounded_link
      (isBounded_shareRight ((isBounded_routeCorrupt C hM).mono (Nat.le_succ qM))) hE)

/-- Tight total-call budget for `GlobalExec` against `gRO`: connects `ucAbsorbBound` for `π`,
`A`, and `test` without losing a factor of `2` on `gRO`. -/
theorem globalExec_gRO_isQueryBounded {outLen : ℕ → ℕ} {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type}
    {π : GlobalProtocol n In Out NetQ NetR (netSpec (List Bool) (List Bool))}
    {A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (netSpec (List Bool) (List Bool))}
    {κ qπ qA qZ : ℕ}
    {test : GlobalTest n In Out AdvQ AdvR (netSpec (List Bool) (List Bool))}
    (hπ : (π κ test.corrupted).IsBounded qπ) (hA : (A κ test.corrupted).IsBounded qA)
    (hZ : gWithinCalls κ qZ test) :
    OracleComp.IsQueryBounded (GlobalExec (gRO outLen) π A test.corrupted test.env κ test.aux)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) :=
  globalExec_isQueryBounded_of_run (gRO outLen) π A test.corrupted test.env
    (fun p _ hp => gRO_run_isQueryBounded outLen κ p hp) hπ hA hZ

/-- Tight total-call budget for composed `gCompose ρ σ` executions against `gRO`. -/
theorem globalExec_gRO_gCompose_isQueryBounded {outLen : ℕ → ℕ} {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut (netSpec (List Bool) (List Bool))}
    {σ : GlobalProtocol n SubIn SubOut NQ NR (netSpec (List Bool) (List Bool))}
    {A : GlobalExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR (netSpec (List Bool) (List Bool))}
    {κ qρ qσ qA qZ : ℕ}
    {test : GlobalTest n In Out AdvQ AdvR (netSpec (List Bool) (List Bool))}
    (hρ : (ρ κ test.corrupted).IsBounded qρ) (hσ : (σ κ test.corrupted).IsBounded qσ)
    (hA : (A κ test.corrupted).IsBounded qA) (hZ : gWithinCalls κ qZ test) :
    OracleComp.IsQueryBounded
      (GlobalExec (gRO outLen) (gCompose ρ σ) A test.corrupted test.env κ test.aux)
      (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound qZ qA) qρ) qσ) := by
  rw [gExec_eq_gExec_dummy, gExec_gCompose_dummy, gExec_dummyAdversary]
  exact gRO_run_link_shareRight_isQueryBounded outLen κ test.corrupted hσ
    (gAbsorbHybrid_isBounded_at test.corrupted hρ
      (gAbsorbAdversary_isBounded_at test.corrupted hA hZ))

/-- Exact mass `(2 ^ outLen κ)⁻¹` for every length-`outLen κ` fresh cache-miss output
`(v, (q, v) :: cache)`. -/
theorem gRO_closeEval_handle_miss_apply (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) (v : List Bool)
    (hmiss : cache.lookup q = none) (hlen : v.length = outLen κ) :
    Machine.closeEval (((gRO outLen κ).handle q).run cache) (v, (q, v) :: cache) =
      ((2 : ℝ≥0∞) ^ outLen κ)⁻¹ := by
  rw [closeEval_gRO_handle, memoize_of_none _ _ _ hmiss]
  change ((BitString.uniformList (outLen κ)).map fun w => (w, (q, w) :: cache))
      (v, (q, v) :: cache) = _
  rw [Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [← hlen, BitString.uniformList]
  have hv :
      ((Probability.PMF.uniformOfFintype (Fin v.length → Bool)).map List.ofFn) v =
        (Probability.PMF.uniformOfFintype (Fin v.length → Bool)) v.get := by
    have h := Probability.PMF.map_apply_of_injective
      (p := Probability.PMF.uniformOfFintype (Fin v.length → Bool)) List.ofFn_injective v.get
    rwa [List.ofFn_get] at h
  rw [hv, Probability.PMF.uniformOfFintype_apply]
  simp

/-! ### Non-programmability, deviating-protocol, and uncached-oracle separations -/

/-- `1`-party global-setup protocol reading the shared `gRO` at the party's bitstring query. -/
@[expose] def gROReaderProto :
    GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => StateT.lift (some <$> ProbOracleComp.query
          (spec := netSpec (List Bool) (List Bool)) x)
      | .inr _ => pure () }

/-- Ideal `1`-party random-oracle functionality maintaining its own private list cache `memoize`
(independent of any global `gRO` instance). -/
@[expose] def indepROFunc (outLen : ℕ → ℕ) :
    IdealFunctionality 1 (List Bool) (List Bool) Unit Unit where
  State := ℕ × List (List Bool × List Bool)
  init κ _ := pure (κ, [])
  onInput _ x s := do
    let (v, cache') ← (memoize (fun _ => BitString.uniformBits (outLen s.1)) x).run s.2
    return (some v, (s.1, cache'))
  onBackdoor _ s := pure ((), s)

/-- Plain-UC protocol closing `gROReaderProto`'s query port against a **local** private `gRO`
instance via `HybridFunctionality.close`. -/
@[expose] def localROProto (outLen : ℕ → ℕ) :
    Protocol 1 (List Bool) (List Bool) Unit Unit :=
  HybridFunctionality.close
    { State := Unit
      init := fun _ _ => pure ()
      onInput := fun _ x => StateT.lift (some <$> ProbOracleComp.query
        (spec := netSpec (List Bool) (List Bool)) x)
      onBackdoor := fun _ => pure () }
    (fun κ _ => gRO outLen κ)

/-- Deviating `1`-party global protocol reading shared `gRO` at `x` and flipping every digest bit.
-/
@[expose] def flipROProto :
    GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => StateT.lift ((fun v => some (v.map Bool.not)) <$> ProbOracleComp.query
          (spec := netSpec (List Bool) (List Bool)) x)
      | .inr _ => pure () }

/-- Stateless uncached random-oracle setup drawing a fresh `BitString.uniformBits (outLen κ)`
digest on every query without memoization. -/
@[expose] def uncachedROSetup (outLen : ℕ → ℕ) :
    GlobalSetup (netSpec (List Bool) (List Bool)) := fun κ =>
  { State := Unit
    init := pure ()
    handle := fun _ s => (·, s) <$> ProbOracleComp.sample (BitString.uniformBits (outLen κ)) }

/-- Minimal `2`-query global-setup environment querying party `0` on `q₀` and then querying shared
`gRO` directly on `q₀`, checking whether the two digests match. -/
@[expose] def roMismatchEnv {AdvQ AdvR : Type} (q₀ : List Bool) :
    GlobalEnvironment 1 (List Bool) (List Bool) AdvQ AdvR (netSpec (List Bool) (List Bool)) :=
  fun _ _ => do
    let pOut ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) AdvQ AdvR ⊕ₒ netSpec (List Bool) (List Bool))
      (.inl (.inl ((0 : Fin 1), q₀)))
    let gDigest ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) AdvQ AdvR ⊕ₒ netSpec (List Bool) (List Bool))
      (.inr q₀)
    return decide (pOut = some gDigest)

/-- Minimal `2`-query cache-consistency distinguisher querying `q₀` twice and testing equality. -/
@[expose] def sameKeyCheckProg (q₀ : List Bool) :
    ProbOracleComp (netSpec (List Bool) (List Bool)) Bool := do
  let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
  let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q₀
  return decide (v₁ = v₂)

/-- `roMismatchEnv q₀` makes at most `2` calls under `gWithinCalls`. -/
theorem roMismatchEnv_withinCalls {AdvQ AdvR : Type} (q₀ : List Bool) (κ : ℕ)
    (C : Finset (Fin 1)) (z : List Bool) :
    gWithinCalls κ 2 (⟨C, roMismatchEnv (AdvQ := AdvQ) (AdvR := AdvR) q₀, z⟩ :
      GlobalTest 1 (List Bool) (List Bool) AdvQ AdvR (netSpec (List Bool) (List Bool))) :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).mono (by decide)

/-- `sameKeyCheckProg q₀` makes at most `2` external queries (`ProbOracleComp.IsQueryBounded`). -/
theorem sameKeyCheckProg_isQueryBounded (q₀ : List Bool) :
    ProbOracleComp.IsQueryBounded (sameKeyCheckProg q₀) 2 :=
  ((ProbOracleComp.IsQueryBounded.query q₀).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query q₀)).mono (by decide)

private theorem eval_exec_localROProto (outLen : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 (List Bool) (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (localROProto outLen) A C Z κ z).eval =
      (exec (indepROFunc outLen).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (localROProto outLen)
    (indepROFunc outLen).toProtocol A C Z κ z (fun p => (κ, p.2))
    (by uc_norm [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, indepROFunc, IdealFunctionality.toProtocol]) fun q s => ?_
  rcases q with ⟨i, x⟩ | _
  · uc_norm [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, indepROFunc, IdealFunctionality.toProtocol, protocolSpec, gRO,
      StateT.run, StateT.lift, Equiv.prodAssoc_apply]
  · uc_norm [localROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, indepROFunc, IdealFunctionality.toProtocol, Equiv.prodAssoc_apply]
    uc_norm [StateT.run]

/-- Unconditional `0`-error concrete realization of `indepROFunc outLen` by `localROProto
outLen` for every adversary `A`, universe-polymorphic `Resource : Type*`, and predicate
`Within`. -/
theorem localROProto_indistinguishableWithin_indepROFunc (outLen : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 1 (List Bool) (List Bool) Unit Unit AdvQ AdvR)
    {Resource : Type*}
    (Within : ℕ → Resource → UCTest 1 (List Bool) (List Bool) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (localROProto outLen) A)
      (ucGame (indepROFunc outLen).toProtocol A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    dsimp only [ucGame]
    rw [eval_exec_localROProto, Game.advantage_self]

/-- With a **local** private `gRO` instance, `localROProto` UC-realizes `indepROFunc` with zero
distinguishing error (`advantage = 0`). -/
theorem localROProto_realizesWithin_indepROFunc (outLen : ℕ → ℕ) :
    RealizesWithin (localROProto outLen) (indepROFunc outLen) Polynomial.X (fun _ _ _ => 0) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z pZ hZ κ z => ?_⟩
  rw [advantage, eval_exec_localROProto, Game.advantage_self]

/-- With a **local** private `gRO` instance, `localROProto` asymptotically UC-realizes
`indepROFunc`. -/
theorem localROProto_realizes_indepROFunc (outLen : ℕ → ℕ) :
    Realizes (localROProto outLen) (indepROFunc outLen) :=
  (localROProto_realizesWithin_indepROFunc outLen).emulates fun _ _ => negligible_zero

private theorem gExec_gROReader_within_one_eq_zero (outLen : ℕ → ℕ)
    (π : GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (C : Finset (Fin 1)) (sπ₀ : (π κ C).State)
    (hinit : (π κ C).init = pure sπ₀)
    (hback : ((π κ C).handle (.inr ())).run sπ₀ = pure ((), sπ₀))
    (hparty : ∀ x,
      (Machine.closeEval ((gRO outLen κ).runFrom
        (((π κ C).handle (.inl ((0 : Fin 1), x))).run sπ₀) [])).map (Prod.fst ∘ Prod.fst) =
        (BitString.uniformList (outLen κ)).map some)
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto π
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_handle_fst (gRO outLen) gROReaderProto π C κ
    () sπ₀ [] rfl hinit rfl (fun i x => ?_) (fun u => ?_) Z z hZ
  · obtain rfl : i = 0 := Fin.eq_zero i
    rw [hparty x]
    uc_norm [gROReaderProto, memoize_nil]
  · cases u
    uc_norm [gROReaderProto, hback]

/-- Query minimality (`q = 1`): against `gDummyAdversary` for any corruption set
`C : Finset (Fin 1)`, every `1`-query environment achieves exact advantage `0` between
`gROReaderProto` and `(indepROFunc outLen).toGlobalProtocol`. -/
theorem gRO_advantage_reader_indepRO_within_one_eq_zero (outLen : ℕ → ℕ)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gExec_gROReader_within_one_eq_zero outLen (indepROFunc outLen).toGlobalProtocol κ C
    (κ, []) rfl (by uc_norm [IdealFunctionality.toGlobalProtocol, indepROFunc, StateT.run])
    (fun x => ?_) Z z hZ
  uc_norm [IdealFunctionality.toGlobalProtocol, indepROFunc, StateT.run, ProbComp.eval_memoize,
    memoize_nil, BitString.eval_uniformBits]

/-- Exact distinguishing advantage `1 - (2⁻¹ : ℝ≥0) ^ m` between `PMF.pure true` and two
independent `uniformList m` equality checks. -/
private theorem advantage_pure_true_uniform_diag (m : ℕ) :
    Game.advantage (PMF.pure true) ((BitString.uniformList m).bind fun r₁ =>
      (BitString.uniformList m).map fun r₂ => decide (r₁ = r₂)) = 1 - (2⁻¹ : ℝ≥0) ^ m := by
  have hdiag :
      ((BitString.uniformList m).bind fun r₁ =>
        (BitString.uniformList m).map fun r₂ => decide (r₁ = r₂)) true = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [BitString.uniformList, PMF.bind_map]
    refine Probability.PMF.bind_apply_of_forall _ fun f₁ => ?_
    have hinner : ((Probability.PMF.uniformOfFintype (Fin m → Bool)).map List.ofFn).map
        (fun r₂ => decide (List.ofFn f₁ = r₂)) =
        (Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun f₂ =>
          PMF.pure (decide (f₁ = f₂)) := by
      simp only [PMF.map_comp, Function.comp_def, List.ofFn_injective.eq_iff]
      rfl
    rw [Function.comp_apply, hinner, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
    simp
  rw [Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability, hdiag]
  ennreal_to_nnreal
  rw [inv_pow]

private theorem link_gLiftAdversary_roMismatchEnv {AdvQ AdvR : Type} (q₀ : List Bool)
    (A : GlobalAdversary 1 AdvQ AdvR (RoutedNetQ 1 (List Bool) Unit)
      (RoutedNetR (List Bool) Unit) (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    (gLiftAdversary (In := List Bool) (Out := List Bool) (A κ ∅)).link (roMismatchEnv q₀ κ z) =
      ProbOracleComp.sample (A κ ∅).init >>= fun _ => roMismatchEnv q₀ κ z := by
  dsimp only [Machine.link, roMismatchEnv]
  refine congrArg (Bind.bind _) (funext fun sA => ?_)
  uc_norm [gLiftAdversary, Machine.liftRight, Machine.liftLeft]

private theorem eval_gExec_roMismatchEnv (outLen : ℕ → ℕ) (q₀ : List Bool) {AdvQ AdvR : Type}
    (π : GlobalProtocol 1 (List Bool) (List Bool) Unit Unit (netSpec (List Bool) (List Bool)))
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit AdvQ AdvR
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) (sπ₀ : (π κ ∅).State) (hi : (π κ ∅).init = pure sπ₀) :
    (GlobalExec (gRO outLen) π S ∅ (roMismatchEnv q₀) κ z).eval =
      (Machine.closeEval ((gRO outLen κ).runFrom
        (((π κ ∅).handle (.inl ((0 : Fin 1), q₀))).run sπ₀) [])).bind fun y =>
          (memoize (fun _ => BitString.uniformList (outLen κ)) q₀ y.2).map
            fun r => decide (y.1.1 = some r.1) := by
  let M := (shareRight (routeCorrupt ∅ (π κ ∅))).comp (gRO outLen κ)
  have hinit : M.init.eval = PMF.pure (sπ₀, []) := by
    uc_norm [M, Machine.comp, shareRight, routeCorrupt, hi]
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  change (M.run (gAbsorbAdversary ∅ S (roMismatchEnv q₀) κ z)).eval = _
  rw [gAbsorbAdversary, link_gLiftAdversary_roMismatchEnv]
  uc_norm [PMF.bind_const]
  rw [Machine.eval_run_of_init_pure M _ hinit]
  uc_norm [roMismatchEnv, M, Machine.comp, shareRight, routeCorrupt, Finset.notMem_empty,
    ↓reduceIte, Equiv.prodAssoc_apply]
  uc_norm [gRO, StateT.run, Equiv.prodAssoc_apply, ProbComp.eval_memoize,
    BitString.eval_uniformBits]

private theorem eval_gExec_gROReader_dummy (outLen : ℕ → ℕ) (q₀ : List Bool)
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) gROReaderProto
      (gDummyAdversary 1 (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
        (netSpec (List Bool) (List Bool)))
      ∅ (roMismatchEnv q₀) κ z).eval = PMF.pure true := by
  rw [eval_gExec_roMismatchEnv outLen q₀ _ _ κ z () rfl]
  uc_norm [gROReaderProto, memoize_nil]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
  have hhit : ([(q₀, v)] : List (List Bool × List Bool)).lookup q₀ = some v := by
    simp [List.lookup]
  rw [memoize_of_some _ _ _ v hhit]
  simp

private theorem eval_gExec_indepRO_any (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) (indepROFunc outLen).toGlobalProtocol S ∅
      (roMismatchEnv q₀) κ z).eval =
      (BitString.uniformList (outLen κ)).bind fun r₁ =>
        (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
  rw [eval_gExec_roMismatchEnv outLen q₀ _ S κ z (κ, []) rfl]
  uc_norm [IdealFunctionality.toGlobalProtocol, indepROFunc, StateT.run, ProbComp.eval_memoize,
    memoize_nil, BitString.eval_uniformBits, Option.some.injEq]

/-- **Exact non-programmability separation (`q = 2`):** against shared `gRO outLen`, every
(unbounded) simulator `S` incurs distinguishing advantage `1 - (2⁻¹ : ℝ≥0) ^ outLen κ` against
the `2`-query environment `roMismatchEnv q₀` separating `gROReaderProto` from `indepROFunc`. -/
theorem gRO_advantage_reader_indepRO_eq (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
      (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z =
      1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  rw [gAdvantage, eval_gExec_gROReader_dummy, eval_gExec_indepRO_any,
    advantage_pure_true_uniform_diag]

/-- Universe-polymorphic `{Resource : Type*}` non-programmability separation for `gRO` vs.
`indepROFunc`: refutes any `Game.IndistinguishableWithin` bound strictly below
`1 - (2⁻¹) ^ outLen κ` whenever `Within` admits the single witness `⟨∅, roMismatchEnv q₀, z⟩`. -/
theorem not_gIndistinguishableWithin_gROReader_indepRO {Resource : Type*}
    {Within : ℕ → Resource → GlobalTest 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) → Prop}
    (outLen : ℕ → ℕ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (z : List Bool)
    (hWithin : Within κ r ⟨∅, roMismatchEnv q₀, z⟩)
    (hε : ε κ r < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame (gRO outLen) gROReaderProto)
      (gGame (gRO outLen) (indepROFunc outLen).toGlobalProtocol S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, roMismatchEnv q₀, z⟩ hWithin ?_
  simpa only [show Game.advantage
      (gDummyGame (gRO outLen) gROReaderProto ⟨∅, roMismatchEnv q₀, z⟩ κ)
      (gGame (gRO outLen) (indepROFunc outLen).toGlobalProtocol S
        ⟨∅, roMismatchEnv q₀, z⟩ κ) =
      gAdvantage (gRO outLen) gROReaderProto (indepROFunc outLen).toGlobalProtocol
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z from rfl,
    gRO_advantage_reader_indepRO_eq] using hε

/-- Concrete `GRealizesWithin` non-programmability separation for `gROReaderProto` vs.
`indepROFunc` against shared `gRO` below `1 - (2⁻¹) ^ outLen κ` at `pA = 1`, `pZ = 2`. -/
theorem not_gRealizesWithin_gROReader_indepRO (outLen : ℕ → ℕ) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hε : ε 1 2 κ < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ GRealizesWithin (gRO outLen) gROReaderProto (indepROFunc outLen) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ (gDummyAdversary 1 _ _ _) 1
    (gDummyAdversary_polyBounded 1 _ _ _)
  have hle := hadv ∅ (roMismatchEnv []) 2 (fun κ' z' => by
    rw [Polynomial.eval_ofNat]
    exact roMismatchEnv_withinCalls [] κ' ∅ z') κ []
  rw [gRO_advantage_reader_indepRO_eq] at hle
  exact not_lt_of_ge hle hε

/-- Query minimality (`q = 1`) for `flipROProto`: every `1`-query environment gets exact advantage
`0` against `gDummyAdversary` for any corruption set `C : Finset (Fin 1)`, since bit complement
preserves `BitString.uniformList`. -/
theorem gRO_advantage_reader_flipRO_within_one_eq_zero (outLen : ℕ → ℕ)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (gRO outLen) gROReaderProto flipROProto
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gExec_gROReader_within_one_eq_zero outLen flipROProto κ C PUnit.unit rfl rfl
    (fun x => ?_) Z z hZ
  have hbij : Function.Bijective (List.map Bool.not) :=
    Function.Involutive.bijective fun l => by simp [List.map_map, Function.comp_def]
  uc_norm [flipROProto, memoize_nil]
  change (BitString.uniformList (outLen κ)).map (some ∘ List.map Bool.not) = _
  rw [← PMF.map_comp, BitString.uniformList_map_of_bijective _ hbij (fun _ => List.length_map _)]

/-- Helper: flipping every bit of a nonempty `List Bool` never fixes the list. -/
private theorem list_map_not_ne_self {v : List Bool} (hv : 1 ≤ v.length) :
    v.map Bool.not ≠ v := by
  cases v with
  | nil => simp at hv
  | cons b bs =>
    intro h
    have hb := (List.cons.inj h).1
    cases b <;> cases hb

private theorem eval_gExec_flipRO_any {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ)
    (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) :
    (GlobalExec (gRO outLen) flipROProto S ∅ (roMismatchEnv q₀) κ z).eval = PMF.pure false := by
  rw [eval_gExec_roMismatchEnv outLen q₀ _ S κ z () rfl]
  uc_norm [flipROProto, memoize_nil]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  have hvlen : 1 ≤ v.length := (BitString.length_of_mem_support_uniformList hv).symm ▸ hlen
  have hhit : ([(q₀, v)] : List (List Bool × List Bool)).lookup q₀ = some v := by
    simp [List.lookup]
  rw [memoize_of_some _ _ _ v hhit]
  simp [list_map_not_ne_self hvlen]

/-- **Exact-`1` deviating-protocol separation (`q = 2`):** whenever `1 ≤ outLen κ`, `roMismatchEnv`
achieves exact advantage `1` separating `(gROReaderProto, gDummyAdversary)` from `(flipROProto, S)`
for every (unbounded) simulator `S`. -/
theorem gRO_advantage_reader_flipRO_eq_one {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ)
    (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    (z : List Bool) :
    gAdvantage (gRO outLen) gROReaderProto flipROProto
      (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z = 1 := by
  rw [gAdvantage, eval_gExec_gROReader_dummy, eval_gExec_flipRO_any hlen]
  simp [Game.advantage, Game.succProbability]

/-- Universe-polymorphic `{Resource : Type*}` refutation of any `Game.IndistinguishableWithin`
bound `< 1` between `gROReaderProto` and `flipROProto` whenever `1 ≤ outLen κ` and `Within`
admits the single witness `⟨∅, roMismatchEnv q₀, z⟩`. -/
theorem not_gIndistinguishableWithin_gROReader_flipRO {Resource : Type*}
    {Within : ℕ → Resource → GlobalTest 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) → Prop}
    {outLen : ℕ → ℕ} {κ : ℕ} (hlen : 1 ≤ outLen κ) (q₀ : List Bool)
    (S : GlobalExecAdversary 1 (List Bool) (List Bool) Unit Unit
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)))
    {ε : ℕ → Resource → ℝ≥0} (r : Resource) (z : List Bool)
    (hWithin : Within κ r ⟨∅, roMismatchEnv q₀, z⟩) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame (gRO outLen) gROReaderProto)
      (gGame (gRO outLen) flipROProto S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨∅, roMismatchEnv q₀, z⟩ hWithin ?_
  simpa only [show Game.advantage
      (gDummyGame (gRO outLen) gROReaderProto ⟨∅, roMismatchEnv q₀, z⟩ κ)
      (gGame (gRO outLen) flipROProto S ⟨∅, roMismatchEnv q₀, z⟩ κ) =
      gAdvantage (gRO outLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv q₀) κ z from rfl,
    gRO_advantage_reader_flipRO_eq_one hlen] using hε

/-- Query minimality (`q = 1`) for memoized `gRO` vs. stateless `uncachedROSetup`: every `1`-query
program (`ProbOracleComp.IsQueryBounded D 1`, allowing arbitrary private coins) has exact
advantage `0` between `gRO` and `uncachedROSetup`. -/
theorem gRO_advantage_uncached_within_one_eq_zero (outLen : ℕ → ℕ) (κ : ℕ)
    (D : ProbOracleComp (netSpec (List Bool) (List Bool)) Bool)
    (hD : ProbOracleComp.IsQueryBounded D 1) :
    Game.advantage ((gRO outLen κ).run D).eval ((uncachedROSetup outLen κ).run D).eval = 0 := by
  have hEq := Machine.eval_run_eq_of_probQueryBounded_one (gRO outLen κ) (uncachedROSetup outLen κ)
    [] () rfl rfl (fun q => ?_) hD
  · rw [hEq, Game.advantage_self]
  · rw [closeEval_gRO_handle, memoize_nil]
    uc_norm [uncachedROSetup, StateT.run, BitString.eval_uniformBits]
    exact (PMF.map_id _).symm

/-- Exact fresh-miss vs. cache-hit advantage (`1 - (2⁻¹) ^ outLen κ`) separating memoized `gRO`
from stateless `uncachedROSetup` in `2` queries (`sameKeyCheckProg q₀`). -/
theorem gRO_advantage_uncached_twoQueries_eq (outLen : ℕ → ℕ) (q₀ : List Bool) (κ : ℕ) :
    Game.advantage ((gRO outLen κ).run (sameKeyCheckProg q₀)).eval
        ((uncachedROSetup outLen κ).run (sameKeyCheckProg q₀)).eval =
      1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
  have hRO : ((gRO outLen κ).run (sameKeyCheckProg q₀)).eval = PMF.pure true := by
    rw [gRO_eval_run, sameKeyCheckProg, gRO_runFrom_query_bind_query]
    uc_norm [decide_true]
    exact PMF.bind_const _ _
  have hUncached :
      ((uncachedROSetup outLen κ).run (sameKeyCheckProg q₀)).eval =
        (BitString.uniformList (outLen κ)).bind fun r₁ =>
          (BitString.uniformList (outLen κ)).map fun r₂ => decide (r₁ = r₂) := by
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [uncachedROSetup, sameKeyCheckProg, StateT.run, BitString.eval_uniformBits]
  rw [hRO, hUncached, advantage_pure_true_uniform_diag]

/-- Universe-polymorphic `{Resource : Type*}` refutation of any `Game.IndistinguishableWithin`
bound `< 1 - (2⁻¹) ^ outLen κ` between memoized `gRO` and stateless `uncachedROSetup` whenever
`Within` admits `fun _ _ => sameKeyCheckProg q₀`. -/
theorem not_indistinguishableWithin_gRO_uncached {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) → Prop}
    (outLen : ℕ → ℕ) (q₀ : List Bool)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hWithin : Within κ r (fun _ _ => sameKeyCheckProg q₀))
    (hε : ε κ r < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
        ((gRO outLen k).run (D k [])).eval)
      (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
        ((uncachedROSetup outLen k).run (D k [])).eval)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r (fun _ _ => sameKeyCheckProg q₀) hWithin ?_
  simpa only [gRO_advantage_uncached_twoQueries_eq] using hε

end Cslib.Crypto.Protocols.UC

end
