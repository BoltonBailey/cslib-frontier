/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Security and Guessing Bounds for `foprf`

Original library characterizations (no cited theorem) over `Game.SuccWithin` and
`Game.IndistinguishableWithin` for the ideal two-party oblivious pseudorandom function
functionality `foprf gen outBits` (`CslibFrontier/Crypto/Protocols/UC/Functionality/OPRF.lean`),
in the static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (adapted from [Canetti2020], `#6043`, `#11047`):

1. **Unconditional `0`-error concrete ticket conservation (`foprf_ticketConservation_succWithin`):**
   lifting `foprf_ticket_conservation` along arbitrary `execMachine` executions
   (`execMachine_foprf_ticket_conservation`), no environment/adversary pair `(Z, A)` under any
   static corruption set `C : Finset (Fin 2)` can violate `s.used ≤ s.allowed` (checked at final
   `allowed < used` in `oprfTicketViolationGame`, matching all-prefix conservation on `foprf`),
   yielding `Game.SuccWithin` error `0` over arbitrary `{Resource : Type*}` and `Within`.
2. **Unconditional `0`-error concrete client-input privacy
   (`foprf_clientPrivacy_indistinguishableWithin`):**
   for any corruption set `C : Finset (Fin 2)`, adversary `A` (even if server `0 ∈ C` issues
   `deliver`, `offlineEval`, `serverEval`, `allow`, `params`, or `status` queries arbitrarily), and
   environment `Z`, rewriting every client-`1` `.eval x` submission via `mapClientEvalEnv f`
   preserves the execution distribution exactly (`eval_exec_foprf_mapClientEvalEnv_eq`), provided
   `Z κ z` satisfies `OPRFAvoidsPoll` (matching `.inl (i, .poll) => i ≠ 1` directly so client `1`'s
   local `.poll` port is not called when `1 ∉ C`; otherwise a polled output can be tested against
   `.offlineEval` when `0 ∈ C` or against colliding inputs when `f` is non-injective—when
   `1 ∈ C`, `.inl (1, _)` inputs are ignored without poll restrictions), yielding
   `Game.IndistinguishableWithin` error `0` over arbitrary `{Resource : Type*}` and `Within`.
3. **Unconditional `(2 ^ outBits κ)⁻¹` unqueried-output guessing bound
   (`foprf_freshGuess_succWithin`):**
   no environment/adversary pair `(Z, A)` outputting a candidate `(x, y)` with `(none, x)` absent
   from `s.table` predicts `evalTable outBits (none, x)` in `oprfFreshGuessGame` with probability
   exceeding `((2 : ℝ≥0) ^ outBits κ)⁻¹` (`< 1` whenever `1 ≤ outBits κ`), unconditionally over
   arbitrary `{Resource : Type*}` and `Within`, and the `0`-query predictor `oprfZeroGuessEnv`
   attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly (`succProbability_oprfZeroGuessEnv_foprf`).

## Scope and model conventions

All theorems hold in `cslib-frontier`'s statistical, unbounded-local-computation,
static-corruption, pull-port typed execution model (`#6043`, `#11047`):
`ProbOracleComp.IsQueryBounded` bounds external oracle queries and coin draws on every path while
leaving local computation unbounded, and `foprf` results do not depend on `Polynomial` or
`Negligible` runtime assumptions (for the Hashed-DH realization proofs, see
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Protocol.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfTicketViolationGame`: concrete UC ticket-conservation game
  checking `allowed st.2 < used st.2`.
* `Cslib.Crypto.Protocols.UC.OPRF.mapClientEvalInput`,
  `Cslib.Crypto.Protocols.UC.OPRF.mapClientEvalEnv`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFAvoidsPoll`: honest-client `.eval` rewrite and port
  predicate excluding `queryParty 1 .poll`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfFreshGuessGame`: adaptive unqueried-input guessing game.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.execMachine_foprf_ticket_conservation`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprf_ticketConservation_succWithin`: lifted ticket invariant
  and unconditional `0`-error concrete ticket conservation for `foprf gen outBits`.
* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_foprf_mapClientEvalEnv_eq`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprf_clientPrivacy_indistinguishableWithin`: execution invariance
  and unconditional `0`-error concrete client-input privacy for `foprf gen outBits` (requiring
  `OPRFAvoidsPoll` when `1 ∉ C`).
* `Cslib.Crypto.Protocols.UC.OPRF.foprf_freshGuess_succWithin`: unconditional
  `(2 ^ outBits κ)⁻¹` unqueried-output guessing bound.

Tightness witness: `Cslib.Crypto.Protocols.UC.OPRF.oprfZeroGuessEnv`,
`Cslib.Crypto.Protocols.UC.OPRF.oprfZeroGuessEnv_isQueryBounded`, and
`Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfZeroGuessEnv_foprf` witness exact
`((2 : ℝ≥0) ^ outBits κ)⁻¹` success probability in `0` queries.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF security notions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### 1. Unconditional `0`-error concrete ticket conservation (`oprfTicketViolationGame`) -/

/-- Concrete UC ticket-conservation game over an OPRF functionality `F` whose state exposes
`used` and `allowed` counters: runs `Z κ z` against `execMachine F.toProtocol A κ C` and wins iff
the final state satisfies `allowed < used`. -/
@[expose] noncomputable def oprfTicketViolationGame {Param AdvQ AdvR : Type}
    (F : IdealFunctionality 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param))
    (used allowed : F.State → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return decide (allowed st₁.2 < used st₁.2)).eval

private theorem mem_support_execMachine_foprf_init {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (foprf gen outBits).toProtocol A κ C).init.eval.support) :
    st₀.2.secParam = κ ∧ st₀.2.allowed = 0 ∧ st₀.2.used = 0 ∧ st₀.2.table = [] := by
  let s : OPRFState Param := st₀.2
  have hinit : s ∈ (ProbComp.eval (gen κ >>= fun p =>
      pure ({
        secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
        clientCorrupt := decide ((1 : Fin 2) ∈ C) } : OPRFState Param))).support :=
    (mem_support_execMachine_init hst₀).2
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hinit
  rcases hinit with ⟨p, _, hp⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  change s.secParam = κ ∧ s.allowed = 0 ∧ s.used = 0 ∧ s.table = []
  simp [hp]

private theorem execMachine_foprf_inv {Param AdvQ AdvR α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (P : OPRFState Param → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s tab', P s → P { s with table := tab' })
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α)
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State} (hs₀ : P st₀.2)
    {a : α} {st₁ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (foprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    P st₁.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (foprf gen outBits).toProtocol A κ C
    (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fun q₀ s r hr hs => ?_) prog st₀ hx hs₀
  have htab' : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s' := by
    intro s _ _ s' hp _ hm
    rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
    exact htab s _ hp
  rcases q₀ with ⟨i, inp⟩ | bq
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (foprfOnInput outBits i inp s))).support
      at hr
    rw [Machine.closeEval_sample] at hr
    exact foprfOnInput_inv outBits P hallow huse hslot htab' i inp s hs hr
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (foprfOnBackdoor outBits bq s))).support
      at hr
    rw [Machine.closeEval_sample] at hr
    exact foprfOnBackdoor_inv outBits P huse hslot htab' bq s hs hr

/-- `foprf_ticket_conservation` lifted along `execMachine (foprf gen outBits).toProtocol A κ C`. -/
theorem execMachine_foprf_ticket_conservation {Param AdvQ AdvR α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α)
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.TicketInv)
    {a : α} {st₁ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (foprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.TicketInv :=
  execMachine_foprf_inv gen outBits A κ C OPRFState.TicketInv
    (fun _ h => Nat.le_succ_of_le h) (fun _ _ hlt => Nat.succ_le_of_lt hlt)
    (fun _ _ _ h => h) (fun _ _ h => h) prog hs₀ hx

/-- **Unconditional `0`-error concrete ticket conservation:** across every adversary `A`, every
static corruption set `C`, every auxiliary input `z`, and arbitrary `{Resource : Type*}` / `Within`,
`oprfTicketViolationGame` against `foprf gen outBits` succeeds with probability `0`. -/
theorem foprf_ticketConservation_succWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  suffices hfalse :
      oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z Z κ =
        PMF.pure false by
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id
    (oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z Z κ),
    Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [oprfTicketViolationGame] at hb
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hb'⟩
  rw [Machine.closeProgram_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb'
  rcases hb' with ⟨⟨_, st₁⟩, hrun, hb''⟩
  rw [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb''
  have ⟨_, ha₀, hu₀, _⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
  have hs₀ : st₀.2.TicketInv := by simp [OPRFState.TicketInv, ha₀, hu₀]
  have hinv := execMachine_foprf_ticket_conservation gen outBits A κ C (Z κ z) hs₀ hrun
  dsimp only at hinv hb''
  rw [id_eq, hb'', decide_eq_false (Nat.not_lt.mpr hinv)]

/-! ### 2. Unconditional `0`-error concrete client-input privacy (`mapClientEvalEnv`) -/

/-- Rewrites honest client `1`'s `.eval x` inputs via `f`, forwarding all other inputs. -/
@[expose] def mapClientEvalInput (f : List Bool → List Bool) : OPRFInput → OPRFInput
  | .eval x => .eval (f x)
  | inp => inp

/-- Environment adapter applying `f` to every client (`1`) `.eval` query in `Z`. -/
@[expose] def mapClientEvalEnv {Param AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) :
    Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        fun
          | .inl (1, inp) => ProbOracleComp.query (Sum.inl (1, mapClientEvalInput f inp))
          | q => ProbOracleComp.query q)
      (Z κ z)

/-- Program predicate asserting the environment never calls client `1`'s local `.poll` port
(matching `.inl (i, .poll) => i ≠ 1` while allowing arbitrary `.eval`, `deliver`, `offlineEval`,
`serverEval`, `allow`, `params`, and `status` queries). -/
@[expose] def OPRFAvoidsPoll {Param AdvQ AdvR α : Type}
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (fun
      | .inl (i, .poll) => i ≠ 1
      | _ => True)
    prog

private theorem mapClientEvalEnv_avoidsPoll {Param AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OPRFAvoidsPoll (Z κ z)) :
    OPRFAvoidsPoll (mapClientEvalEnv f Z κ z) := by
  dsimp only [OPRFAvoidsPoll, mapClientEvalEnv] at hZ ⊢
  generalize Z κ z = prog at hZ ⊢
  induction prog using OracleComp.induction with
  | pure a => simp [OracleComp.interpret_pure, OracleComp.QueriesSatisfy.pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind] at hZ ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hZ
    refine OracleComp.QueriesSatisfy.bind ?_ fun r => ih r (hq.2 r)
    rcases q with k | ⟨⟨i, inp⟩ | a⟩
    · exact OracleComp.QueriesSatisfy.query (by simp)
    · fin_cases i
      · cases inp
        all_goals exact OracleComp.QueriesSatisfy.query (by simp)
      · cases inp with
        | poll => exact OracleComp.QueriesSatisfy.query (by simpa using hq.1)
        | _ => exact OracleComp.QueriesSatisfy.query (by simp [mapClientEvalInput])
    · exact OracleComp.QueriesSatisfy.query (by simp)

private abbrev OPRFTableKey := Option (List Bool) × List Bool

private structure OPRFFunState (Param : Type) where
  secParam : ℕ
  param : Param
  serverCorrupt : Bool
  allowed : ℕ
  used : ℕ
  pending : Option (List Bool)
  table : RandomOracle.Cache (fun _ : OPRFTableKey => ℕ)

private structure OPRFBlindState (Param : Type) where
  core : OPRFFunState Param
  deferred : List OPRFTableKey

private structure OPRFGhostlessState (Param : Type) where
  secParam : ℕ
  param : Param
  serverCorrupt : Bool
  allowed : ℕ
  used : ℕ
  hasPending : Bool
  table : RandomOracle.Cache (fun _ : OPRFTableKey => ℕ)

private noncomputable def toFunState {Param : Type} (s : OPRFState Param) : OPRFFunState Param where
  secParam := s.secParam
  param := s.param
  serverCorrupt := s.serverCorrupt
  allowed := s.allowed
  used := s.used
  pending := s.pending
  table := RandomOracle.ofList s.table

private noncomputable def funStepIn {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : OPRFInput) (s : OPRFFunState Param) :
    PMF (Option (OPRFOutput Param) × OPRFFunState Param) :=
  if i = 0 then
    match x with
    | .params => PMF.pure (some (.params s.param), s)
    | .allow => PMF.pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp =>
      (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval) (none, inp)
        s.table).map fun (y, tab') => (some (.value y), { s with table := tab' })
    | .eval _ | .poll => PMF.pure (none, s)
  else
    match x with
    | .params => PMF.pure (some (.params s.param), s)
    | .eval inp =>
      match s.pending with
      | none => PMF.pure (none, { s with pending := some inp })
      | some _ => PMF.pure (none, s)
    | .poll => PMF.pure (none, s)
    | .serverEval _ | .allow => PMF.pure (none, s)

private noncomputable def funStepBack {Param : Type} (outBits : ℕ → ℕ)
    (q : OPRFBackQ) (s : OPRFFunState Param) : PMF (OPRFBackR Param × OPRFFunState Param) :=
  match q with
  | .status => PMF.pure (.status {
      param := s.param, allowed := s.allowed, pending := s.pending.isSome }, s)
  | .deliver tag =>
    match s.pending with
    | none => PMF.pure (.status { param := s.param, allowed := s.allowed, pending := false }, s)
    | some inp =>
      if s.serverCorrupt then
        (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval)
          (some (tag.getD []), inp) s.table).map fun (_, tab') =>
            (.status { param := s.param, allowed := s.allowed, pending := false },
              { s with pending := none, table := tab' })
      else if s.used < s.allowed then
        (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval)
          (none, inp) s.table).map fun (_, tab') =>
            (.status { param := s.param, allowed := s.allowed, pending := false },
              { s with pending := none, used := s.used + 1, table := tab' })
      else
        PMF.pure (.status { param := s.param, allowed := s.allowed, pending := true }, s)
  | .offlineEval tag inp =>
    if s.serverCorrupt then
      (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval)
        (some tag, inp) s.table).map fun (y, tab') =>
          (.evalResult (some y), { s with table := tab' })
    else PMF.pure (.evalResult none, s)

private noncomputable def blindStepIn {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : OPRFInput) (b : OPRFBlindState Param) :
    PMF (Option (OPRFOutput Param) × OPRFBlindState Param) :=
  (funStepIn outBits i x b.core).map fun (r, c') => (r, { b with core := c' })

private noncomputable def blindStepBack {Param : Type} (outBits : ℕ → ℕ)
    (q : OPRFBackQ) (b : OPRFBlindState Param) : PMF (OPRFBackR Param × OPRFBlindState Param) :=
  match q with
  | .status => PMF.pure (.status {
      param := b.core.param, allowed := b.core.allowed, pending := b.core.pending.isSome }, b)
  | .deliver tag =>
    match b.core.pending with
    | none => PMF.pure (.status {
        param := b.core.param, allowed := b.core.allowed, pending := false }, b)
    | some inp =>
      if b.core.serverCorrupt then
        PMF.pure (.status { param := b.core.param, allowed := b.core.allowed, pending := false },
          { core := { b.core with pending := none },
            deferred := (some (tag.getD []), inp) :: b.deferred })
      else if b.core.used < b.core.allowed then
        PMF.pure (.status { param := b.core.param, allowed := b.core.allowed, pending := false },
          { core := { b.core with pending := none, used := b.core.used + 1 },
            deferred := (none, inp) :: b.deferred })
      else
        PMF.pure (.status {
          param := b.core.param, allowed := b.core.allowed, pending := true }, b)
  | .offlineEval tag inp =>
    if b.core.serverCorrupt then
      (RandomOracle.answer (fun _ => (dyadicSample outBits b.core.secParam).eval)
        (some tag, inp) b.core.table).map fun (y, tab') =>
          (.evalResult (some y), { b with core := { b.core with table := tab' } })
    else PMF.pure (.evalResult none, b)

private noncomputable def ghostlessStepIn {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : OPRFInput) (s : OPRFGhostlessState Param) :
    PMF (Option (OPRFOutput Param) × OPRFGhostlessState Param) :=
  if i = 0 then
    match x with
    | .params => PMF.pure (some (.params s.param), s)
    | .allow => PMF.pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp =>
      (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval) (none, inp)
        s.table).map fun (y, tab') => (some (.value y), { s with table := tab' })
    | .eval _ | .poll => PMF.pure (none, s)
  else
    match x with
    | .params => PMF.pure (some (.params s.param), s)
    | .eval _ =>
      if s.hasPending then PMF.pure (none, s)
      else PMF.pure (none, { s with hasPending := true })
    | .poll => PMF.pure (none, s)
    | .serverEval _ | .allow => PMF.pure (none, s)

private noncomputable def ghostlessStepBack {Param : Type} (outBits : ℕ → ℕ)
    (q : OPRFBackQ) (s : OPRFGhostlessState Param) :
    PMF (OPRFBackR Param × OPRFGhostlessState Param) :=
  match q with
  | .status => PMF.pure (.status {
      param := s.param, allowed := s.allowed, pending := s.hasPending }, s)
  | .deliver _ =>
    if s.hasPending then
      if s.serverCorrupt then
        PMF.pure (.status { param := s.param, allowed := s.allowed, pending := false },
          { s with hasPending := false })
      else if s.used < s.allowed then
        PMF.pure (.status { param := s.param, allowed := s.allowed, pending := false },
          { s with hasPending := false, used := s.used + 1 })
      else
        PMF.pure (.status { param := s.param, allowed := s.allowed, pending := true }, s)
    else PMF.pure (.status { param := s.param, allowed := s.allowed, pending := false }, s)
  | .offlineEval tag inp =>
    if s.serverCorrupt then
      (RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval)
        (some tag, inp) s.table).map fun (y, tab') =>
          (.evalResult (some y), { s with table := tab' })
    else PMF.pure (.evalResult none, s)

private noncomputable def routedHandler {S Out BackR : Type} (C : Finset (Fin 2))
    (stepIn : Fin 2 → OPRFInput → StateT S PMF (Option Out))
    (stepBack : OPRFBackQ → StateT S PMF BackR) :
    (q : RoutedNetQ 2 OPRFInput OPRFBackQ) → StateT S PMF (RoutedNetR Out BackR)
  | .inl (i, x), s =>
    if i ∈ C then (stepIn i x s).map fun p => (.inl p.1, p.2)
    else PMF.pure (.inl none, s)
  | .inr bq, s => (stepBack bq s).map fun p => (.inr p.1, p.2)

private noncomputable def execHandler {Param AdvQ AdvR S : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (stepIn : Fin 2 → OPRFInput → StateT S PMF (Option (OPRFOutput Param)))
    (stepBack : OPRFBackQ → StateT S PMF (OPRFBackR Param)) :
    (q : (Fin 2 × OPRFInput) ⊕ AdvQ) →
      StateT ((A κ C).State × S) PMF (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR q)
  | .inl (i, x), (sA, s) =>
    if i ∈ C then PMF.pure (none, (sA, s))
    else (stepIn i x s).map fun (r, s') => (r, (sA, s'))
  | .inr qA, (sA, s) =>
    (ProbOracleComp.runWith (routedHandler C stepIn stepBack)
      (((A κ C).handle qA).run sA) s).map fun ((r, sA'), s') => (r, (sA', s'))

private theorem evalTable_map_toFunState {Param : Type} (outBits : ℕ → ℕ)
    (key : OPRFTableKey) (s : OPRFState Param) :
    (evalTable outBits key s).eval.map (fun (y, s') => (y, (toFunState s').table)) =
      RandomOracle.answer (fun _ => (dyadicSample outBits s.secParam).eval) key
        (toFunState s).table := by
  simp only [evalTable, evalRandomOracleOn, toFunState, evalRandomOracle, StateT.run, bind_assoc,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [ProbComp.eval_memoize]
  simpa only [PMF.map, Function.comp_def] using
    RandomOracle.memoize_map_ofList (fun _ => (dyadicSample outBits s.secParam).eval) key s.table

private theorem evalTable_bind_map_toFunState {Param α : Type} (outBits : ℕ → ℕ)
    (key : OPRFTableKey) (s₀ : OPRFState Param)
    (f₀ : ℕ → OPRFState Param → α) (g₀ : ℕ → OPRFState Param → OPRFState Param)
    (hf₀ : ∀ y tab', f₀ y { s₀ with table := tab' } = f₀ y s₀)
    (hg₀ : ∀ y tab',
      toFunState (g₀ y { s₀ with table := tab' }) =
        { toFunState s₀ with table := RandomOracle.ofList tab' }) :
    ((evalTable outBits key s₀ >>= fun r => pure (f₀ r.1 r.2, g₀ r.1 r.2)).eval.map
        (fun (r, s') => (r, toFunState s'))) =
      (RandomOracle.answer (fun _ => (dyadicSample outBits s₀.secParam).eval) key
        (toFunState s₀).table).map fun (y, tab') =>
          (f₀ y s₀, { toFunState s₀ with table := tab' }) := by
  rw [ProbComp.eval_bind, PMF.map_bind]
  have hcongr :
      ((evalTable outBits key s₀).eval.bind fun a =>
        PMF.map (fun (r, s') => (r, toFunState s'))
          (ProbComp.eval (pure (f₀ a.1 a.2, g₀ a.1 a.2)))) =
        (evalTable outBits key s₀).eval.bind fun a =>
          PMF.pure (f₀ a.1 s₀, { toFunState s₀ with table := (toFunState a.2).table }) := by
    refine PMF.bind_congr_on_support (evalTable outBits key s₀).eval _ _ fun ⟨y, s'⟩ hm => ?_
    rw [ProbComp.eval_pure, PMF.pure_map]
    rcases evalTable_mem_support outBits key s₀ hm with ⟨tab', rfl⟩
    exact congrArg PMF.pure (Prod.ext (hf₀ y tab') (hg₀ y tab'))
  rw [hcongr, ← evalTable_map_toFunState outBits key s₀]
  simp only [pmf_norm, PMF.map]

private theorem foprfOnInput_map_toFunState {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : OPRFInput) (s : OPRFState Param)
    (hi : i = 1 → x ≠ .poll ∧ s.clientCorrupt = false) :
    (foprfOnInput outBits i x s).eval.map (fun (r, s') => (r, toFunState s')) =
      funStepIn outBits i x (toFunState s) := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | serverEval inp =>
      exact evalTable_bind_map_toFunState (α := Option (OPRFOutput Param)) outBits (none, inp) s
        (fun y _ => some (.value y)) (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    | _ => simp [foprfOnInput, funStepIn, toFunState, pmf_norm]
  · have hi1 : i = 1 := by omega
    subst hi1
    rcases hi rfl with ⟨hnp, hcc⟩
    cases x with
    | poll => exact absurd rfl hnp
    | eval inp =>
      dsimp only [foprfOnInput, funStepIn, toFunState]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hcc, Bool.false_eq_true]
      cases hp : s.pending
      · simp [pmf_norm]
      · simp [hp, pmf_norm]
    | _ => simp [foprfOnInput, funStepIn, toFunState, pmf_norm]

private theorem foprfOnBackdoor_map_toFunState {Param : Type} (outBits : ℕ → ℕ)
    (q : OPRFBackQ) (s : OPRFState Param) :
    (foprfOnBackdoor outBits q s).eval.map (fun (r, s') => (r, toFunState s')) =
      funStepBack outBits q (toFunState s) := by
  cases q with
  | status => simp [foprfOnBackdoor, funStepBack, OPRFState.toStatus, toFunState, pmf_norm]
  | deliver tag =>
    dsimp only [foprfOnBackdoor, funStepBack, toFunState, OPRFState.toStatus]
    cases hp : s.pending with
    | none => simp [hp, pmf_norm]
    | some inp =>
      split_ifs with hsc hlt
      · simpa only [toFunState, OPRFState.toStatus, Option.isSome_none] using
          evalTable_bind_map_toFunState outBits (some (tag.getD []), inp) { s with pending := none }
            (fun _ s' => (OPRFBackR.status s'.toStatus : OPRFBackR Param))
            (fun y s' => { s' with ready := some y }) (fun _ _ => rfl) (fun _ _ => rfl)
      · simpa only [toFunState, OPRFState.toStatus, Option.isSome_none] using
          evalTable_bind_map_toFunState outBits (none, inp)
            { s with pending := none, used := s.used + 1 }
            (fun _ s' => (OPRFBackR.status s'.toStatus : OPRFBackR Param))
            (fun y s' => { s' with ready := some y }) (fun _ _ => rfl) (fun _ _ => rfl)
      · simp [hp, pmf_norm]
  | offlineEval tag inp =>
    dsimp only [foprfOnBackdoor, funStepBack, toFunState]
    split_ifs
    · exact evalTable_bind_map_toFunState outBits (some tag, inp) s
        (fun y _ => (OPRFBackR.evalResult (some y) : OPRFBackR Param))
        (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    · simp [pmf_norm]

private theorem execMachine_foprf_step_fun {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (q : (Fin 2 × OPRFInput) ⊕ AdvQ)
    (st : (execMachine (foprf gen outBits).toProtocol A κ C).State)
    (hq : (match q with | .inl (i, .poll) => i ≠ 1 | _ => True))
    (hcc : st.2.clientCorrupt = false) :
    (Machine.closeEval (((execMachine (foprf gen outBits).toProtocol A κ C).handle q).run st)).map
        (fun (a, st') => (a, (st'.1, toFunState st'.2))) =
      execHandler A κ C (funStepIn outBits) (funStepBack outBits) q (st.1, toFunState st.2) := by
  rcases q with ⟨i, x⟩ | qA
  all_goals rcases st with ⟨sA', sF'⟩
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inl (foprf gen outBits) A κ C i x (sA', sF'))).trans ?_
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, execHandler, PMF.map, PMF.pure_bind, Function.comp]
    · simp only [hi, ↓reduceIte, execHandler, IdealFunctionality.toProtocol, foprf, StateT.run]
      have hi' : i = 1 → x ≠ .poll ∧ sF'.clientCorrupt = false := by
        rintro rfl
        refine ⟨fun hp => ?_, hcc⟩
        subst hp
        exact hq rfl
      have hstep := congrArg (PMF.map fun p => (p.1, (sA', p.2)))
        (foprfOnInput_map_toFunState outBits i x sF' hi')
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp] at hstep ⊢
      exact hstep
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inr (foprf gen outBits) A κ C qA sA' sF')).trans ?_
    simp only [execHandler]
    have hinner := ProbOracleComp.runWith_map_state (idealNetOracle (foprf gen outBits) C)
      (routedHandler C (funStepIn outBits) (funStepBack outBits)) toFunState (fun q' s' => by
        rcases q' with ⟨i, x⟩ | bq
        · refine (congrArg (PMF.map _) (idealNetOracle_inl (foprf gen outBits) C i x s')).trans ?_
          by_cases hi : i ∈ C
          · simp only [hi, ↓reduceIte, routedHandler, foprf, StateT.run, PMF.map_comp,
              Function.comp_def, ← foprfOnInput_map_toFunState outBits i x s'
                (fun h => False.elim (h1 (h ▸ hi)))]
          · simp [hi, routedHandler, PMF.pure_map]
        · refine (congrArg (PMF.map _) (idealNetOracle_inr (foprf gen outBits) C bq s')).trans ?_
          simp only [routedHandler, foprf, StateT.run, PMF.map_comp, Function.comp_def,
            ← foprfOnBackdoor_map_toFunState outBits bq s'])
      (((A κ C).handle qA).run sA') sF'
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp] using
      congrArg (PMF.map fun ((r, sA''), s'') => (r, (sA'', s''))) hinner

private theorem eval_exec_foprf_eq_fun {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OPRFAvoidsPoll (Z κ z)) :
    (exec (foprf gen outBits).toProtocol A C Z κ z).eval =
      (gen κ).eval.bind fun p =>
        ((A κ C).init.eval).bind fun sA =>
          (ProbOracleComp.runWith (execHandler A κ C (funStepIn outBits) (funStepBack outBits))
            (Z κ z)
            (sA, {
              secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
              allowed := 0, used := 0, pending := none,
              table := fun _ => none })).map Prod.fst := by
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let sF₀ : Param → (A κ C).State → M.State := fun p' sA' => (sA', {
    secParam := κ, param := p', serverCorrupt := decide ((0 : Fin 2) ∈ C),
    clientCorrupt := decide ((1 : Fin 2) ∈ C) })
  have hinit : M.init.eval = (gen κ).eval.bind fun p' => ((A κ C).init).eval.bind fun sA' =>
      PMF.pure (sF₀ p' sA') := by
    dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, foprf]
    simp only [bind_assoc, pure_bind, pmf_norm]
    rfl
  rw [hinit]
  simp only [PMF.bind_bind]
  congr 1
  funext p
  congr 1
  funext sA
  rw [PMF.pure_bind, Machine.closeEval_runFrom]
  simpa only [pmf_norm, PMF.map, toFunState, RandomOracle.ofList_nil, sF₀] using
    ProbOracleComp.runWith_map_fst_simulation_of_queries
      (fun q t => Machine.closeEval ((M.handle q).run t))
      (execHandler A κ C (funStepIn outBits) (funStepBack outBits))
      (fun st => PMF.pure (st.1, toFunState st.2))
      (fun q => match q with | .inl (i, .poll) => i ≠ 1 | _ => True)
      (fun st => st.2.clientCorrupt = false)
      (fun q st _ hcc r st' hm => execMachine_foprf_inv gen outBits A κ C
        (fun s => s.clientCorrupt = false) (fun _ h => h) (fun _ h _ => h) (fun _ _ _ h => h)
        (fun _ _ h => h) (ProbOracleComp.query q) hcc
        (by simpa only [Machine.runFrom_query] using hm))
      (fun q st hq hcc => by simpa only [pmf_norm, PMF.map] using
        execMachine_foprf_step_fun gen outBits A κ C h1 q st hq hcc)
      (Z κ z) (sF₀ p sA) hZ (decide_eq_false h1)

private noncomputable def relateBlindToFun {Param : Type} (outBits : ℕ → ℕ)
    (b : OPRFBlindState Param) : PMF (OPRFFunState Param) :=
  (RandomOracle.answerList (fun _ => (dyadicSample outBits b.core.secParam).eval)
    b.deferred b.core.table).map fun tab' =>
    { b.core with table := tab' }

private theorem blindStep_sim_funStep {Param : Type} (outBits : ℕ → ℕ) :
    (∀ i x (b : OPRFBlindState Param),
      (blindStepIn outBits i x b).bind (fun (r, b') => (relateBlindToFun outBits b').map (r, ·)) =
        (relateBlindToFun outBits b).bind (funStepIn outBits i x)) ∧
    (∀ q (b : OPRFBlindState Param),
      (blindStepBack outBits q b).bind (fun (r, b') => (relateBlindToFun outBits b').map (r, ·)) =
        (relateBlindToFun outBits b).bind (funStepBack outBits q)) := by
  have hcomm (b : OPRFBlindState Param) (k : OPRFTableKey) :=
    (RandomOracle.answerList_bind_answer (fun _ => (dyadicSample outBits b.core.secParam).eval)
      b.deferred k b.core.table).symm
  refine ⟨fun i x b => ?_, fun q b => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      cases x with
      | serverEval inp =>
        simpa [blindStepIn, funStepIn, relateBlindToFun, pmf_norm, PMF.map] using
          congrArg (PMF.map fun (y, tab') => (some (OPRFOutput.value y : OPRFOutput Param),
            ({ b.core with table := tab' } : OPRFFunState Param))) (hcomm b (none, inp))
      | _ => simp [blindStepIn, funStepIn, relateBlindToFun, pmf_norm, PMF.map]
    · have hi1 : i = 1 := by omega
      subst hi1
      cases x with
      | eval inp =>
        cases hp : b.core.pending
        · simp [blindStepIn, funStepIn, relateBlindToFun, show (1 : Fin 2) ≠ 0 by decide, hp,
            pmf_norm, PMF.map]
        · simp [blindStepIn, funStepIn, relateBlindToFun, show (1 : Fin 2) ≠ 0 by decide, hp,
            pmf_norm, PMF.map]
      | _ => simp [blindStepIn, funStepIn, relateBlindToFun,
          show (1 : Fin 2) ≠ 0 by decide, pmf_norm, PMF.map]
  · cases q with
    | status => simp [blindStepBack, funStepBack, relateBlindToFun, pmf_norm, PMF.map]
    | deliver tag =>
      cases hp : b.core.pending with
      | none => simp [blindStepBack, funStepBack, relateBlindToFun, hp, pmf_norm, PMF.map]
      | some inp =>
        dsimp only [blindStepBack, funStepBack, relateBlindToFun, hp]
        let stR : OPRFBackR Param :=
          .status { param := b.core.param, allowed := b.core.allowed, pending := false }
        split_ifs with hsc hlt
        · simpa [funStepBack, hp, hsc, stR, RandomOracle.answerList_cons, pmf_norm, PMF.map] using
            congrArg (PMF.map fun p =>
              (stR, ({ b.core with pending := none, table := p.2 } : OPRFFunState Param)))
              (hcomm b (some (tag.getD []), inp))
        · simpa [funStepBack, hp, hsc, hlt, stR, RandomOracle.answerList_cons,
              pmf_norm, PMF.map] using
            congrArg (PMF.map fun p =>
              (stR, ({ b.core with pending := none, used := b.core.used + 1, table := p.2 } :
                OPRFFunState Param))) (hcomm b (none, inp))
        · simp [funStepBack, hp, hsc, hlt, pmf_norm, PMF.map]
    | offlineEval tag inp =>
      dsimp only [blindStepBack, funStepBack, relateBlindToFun]
      split_ifs with hsc
      · simpa [funStepBack, hsc, pmf_norm, PMF.map] using congrArg (PMF.map fun p =>
          ((OPRFBackR.evalResult (some p.1) : OPRFBackR Param),
            ({ b.core with table := p.2 } : OPRFFunState Param))) (hcomm b (some tag, inp))
      · simp [funStepBack, hsc, pmf_norm, PMF.map]

private def dropGhost {Param : Type} (b : OPRFBlindState Param) : OPRFGhostlessState Param :=
  { secParam := b.core.secParam, param := b.core.param, serverCorrupt := b.core.serverCorrupt,
    allowed := b.core.allowed, used := b.core.used,
    hasPending := b.core.pending.isSome, table := b.core.table }

private theorem blindStep_dropGhost {Param : Type} (outBits : ℕ → ℕ) :
    (∀ i x (b : OPRFBlindState Param),
      (blindStepIn outBits i x b).map (fun (r, b') => (r, dropGhost b')) =
        ghostlessStepIn outBits i x (dropGhost b)) ∧
    (∀ q (b : OPRFBlindState Param),
      (blindStepBack outBits q b).map (fun (r, b') => (r, dropGhost b')) =
        ghostlessStepBack outBits q (dropGhost b)) := by
  refine ⟨fun i x b => ?_, fun q b => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      cases x
      all_goals simp [blindStepIn, funStepIn, ghostlessStepIn, dropGhost, pmf_norm]
    · have hi1 : i = 1 := by omega
      subst hi1
      cases x with
      | eval _ =>
        cases hp : b.core.pending
        · simp [blindStepIn, funStepIn, ghostlessStepIn, dropGhost,
            show (1 : Fin 2) ≠ 0 by decide, hp]
        · simp [blindStepIn, funStepIn, ghostlessStepIn, dropGhost,
            show (1 : Fin 2) ≠ 0 by decide, hp]
      | _ => simp [blindStepIn, funStepIn, ghostlessStepIn, dropGhost,
          show (1 : Fin 2) ≠ 0 by decide]
  · cases q with
    | status => simp [blindStepBack, ghostlessStepBack, dropGhost]
    | deliver _ =>
      cases hp : b.core.pending
      · simp [blindStepBack, ghostlessStepBack, dropGhost, hp, Option.isSome]
      · simp only [blindStepBack, ghostlessStepBack, dropGhost, hp, Option.isSome_some]
        split_ifs
        · simp
        · simp
        · simp [hp, pmf_norm]
    | offlineEval _ _ =>
      dsimp only [blindStepBack, ghostlessStepBack, dropGhost]
      split_ifs
      · simp [pmf_norm]
      · simp [pmf_norm]

private theorem execHandler_prob_simulation {Param AdvQ AdvR S₁ S₂ : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (stepIn₁ : Fin 2 → OPRFInput → StateT S₁ PMF (Option (OPRFOutput Param)))
    (stepBack₁ : OPRFBackQ → StateT S₁ PMF (OPRFBackR Param))
    (stepIn₂ : Fin 2 → OPRFInput → StateT S₂ PMF (Option (OPRFOutput Param)))
    (stepBack₂ : OPRFBackQ → StateT S₂ PMF (OPRFBackR Param))
    (relate : S₁ → PMF S₂)
    (hIn : ∀ i x s₁,
      (stepIn₁ i x s₁).bind (fun (r, s₁') => (relate s₁').map (r, ·)) =
        (relate s₁).bind (stepIn₂ i x))
    (hBack : ∀ q s₁,
      (stepBack₁ q s₁).bind (fun (r, s₁') => (relate s₁').map (r, ·)) =
        (relate s₁).bind (stepBack₂ q))
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) Bool)
    (sA : (A κ C).State) (s₁ : S₁) :
    (ProbOracleComp.runWith (execHandler A κ C stepIn₁ stepBack₁) prog (sA, s₁)).map Prod.fst =
      (relate s₁).bind fun s₂ =>
        (ProbOracleComp.runWith (execHandler A κ C stepIn₂ stepBack₂) prog (sA, s₂)).map
          Prod.fst := by
  have hrun := ProbOracleComp.runWith_map_fst_simulation
    (execHandler A κ C stepIn₁ stepBack₁) (execHandler A κ C stepIn₂ stepBack₂)
    (fun st => (relate st.2).map (st.1, ·))
    (fun q ⟨sA', s'⟩ => by
      rcases q with ⟨i, x⟩ | qA
      · by_cases hi : i ∈ C
        · simp [execHandler, hi, PMF.map, PMF.pure_bind]
        · simp only [execHandler, hi, ↓reduceIte, PMF.bind_map, Function.comp_def]
          have hm := congrArg (PMF.map fun (r, t') => (r, (sA', t'))) (hIn i x s')
          simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hm
      · simp only [execHandler, PMF.bind_map, Function.comp_def]
        have hinner := ProbOracleComp.runWith_simulation
          (routedHandler C stepIn₁ stepBack₁) (routedHandler C stepIn₂ stepBack₂) relate
          (fun q' t' => by
            rcases q' with ⟨i, x⟩ | bq
            · by_cases hi : i ∈ C
              · have hrout : routedHandler C stepIn₂ stepBack₂ (.inl (i, x)) =
                    fun s => (stepIn₂ i x s).map (fun (r, s') => (.inl r, s')) :=
                  funext fun s => by simp [routedHandler, hi]
                simp only [routedHandler, hi, ↓reduceIte, PMF.bind_map, Function.comp_def]
                rw [hrout]
                have hm := congrArg (PMF.map fun ((r : Option (OPRFOutput Param)), t'') =>
                  ((Sum.inl r : RoutedNetR (OPRFOutput Param) (OPRFBackR Param)), t''))
                  (hIn i x t')
                simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hm
              · have hrout : routedHandler C stepIn₂ stepBack₂ (.inl (i, x)) =
                    fun s => PMF.pure (.inl none, s) :=
                  funext fun s => by simp [routedHandler, hi]
                rw [hrout]
                simp [routedHandler, hi, PMF.map, Function.comp_def, PMF.pure_bind]
            · have hrout : routedHandler C stepIn₂ stepBack₂ (.inr bq) =
                  fun s => (stepBack₂ bq s).map (fun (r, s') => (.inr r, s')) :=
                funext fun s => by simp [routedHandler]
              simp only [routedHandler, PMF.bind_map, Function.comp_def]
              rw [hrout]
              have hm := congrArg (PMF.map fun ((r : OPRFBackR Param), t'') =>
                ((Sum.inr r : RoutedNetR (OPRFOutput Param) (OPRFBackR Param)), t''))
                (hBack bq t')
              simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hm)
          (((A κ C).handle qA).run sA') s'
        have houter := congrArg (PMF.map fun ((r, sA''), t') => (r, (sA'', t'))) hinner
        simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using houter)
    prog (sA, s₁)
  simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using hrun

private theorem eval_exec_foprf_eq_ghostless {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OPRFAvoidsPoll (Z κ z)) :
    (exec (foprf gen outBits).toProtocol A C Z κ z).eval =
      (gen κ).eval.bind fun p =>
        ((A κ C).init.eval).bind fun sA =>
          (ProbOracleComp.runWith
            (execHandler A κ C (ghostlessStepIn outBits) (ghostlessStepBack outBits))
            (Z κ z)
            (sA, {
              secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
              allowed := 0, used := 0, hasPending := false, table := fun _ => none })).map
                Prod.fst := by
  rw [eval_exec_foprf_eq_fun gen outBits A C h1 Z κ z hZ]
  congr 1
  funext p
  congr 1
  funext sA
  let c₀ : OPRFFunState Param := {
    secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
    allowed := 0, used := 0, pending := none, table := fun _ => none }
  let b₀ : OPRFBlindState Param := { core := c₀, deferred := [] }
  have hbf := execHandler_prob_simulation A κ C (blindStepIn outBits) (blindStepBack outBits)
    (funStepIn outBits) (funStepBack outBits) (relateBlindToFun outBits)
    (blindStep_sim_funStep outBits).1 (blindStep_sim_funStep outBits).2 (Z κ z) sA b₀
  simp only [show relateBlindToFun outBits b₀ = PMF.pure b₀.core by
    simp [relateBlindToFun, b₀, RandomOracle.answerList], PMF.pure_bind] at hbf
  have hbg := execHandler_prob_simulation A κ C (blindStepIn outBits) (blindStepBack outBits)
    (ghostlessStepIn outBits) (ghostlessStepBack outBits) (fun b => PMF.pure (dropGhost b))
    (fun i x b => by simpa [pmf_norm, PMF.map] using (blindStep_dropGhost outBits).1 i x b)
    (fun q b => by simpa [pmf_norm, PMF.map] using (blindStep_dropGhost outBits).2 q b)
    (Z κ z) sA b₀
  simp only [PMF.pure_bind, b₀, dropGhost] at hbg
  exact hbf.symm.trans hbg

private theorem runWith_mapClientEvalEnv_eq {Param AdvQ AdvR S : Type}
    (o : (q : Fin 2 × OPRFInput ⊕ AdvQ) →
      StateT S PMF (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR q))
    (f : List Bool → List Bool)
    (ho : ∀ inp st, o (.inl (1, mapClientEvalInput f inp)) st = o (.inl (1, inp)) st)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool) (st : S) :
    ProbOracleComp.runWith o (mapClientEvalEnv f Z κ z) st =
      ProbOracleComp.runWith o (Z κ z) st := by
  dsimp only [mapClientEvalEnv]
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  refine congrArg (fun o' => ProbOracleComp.runWith o' (Z κ z) st)
    (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, inp⟩ | qA
  · fin_cases i
    · exact ProbOracleComp.runWith_query o (.inl (0, inp)) s
    · change ProbOracleComp.runWith o
        (ProbOracleComp.query (.inl (1, mapClientEvalInput f inp))) s = o (.inl (1, inp)) s
      rw [ProbOracleComp.runWith_query]
      exact ho inp s
  · exact ProbOracleComp.runWith_query o (.inr qA) s

/-- **Exact UC execution invariance under client-`1` input rewriting:** for any corruption set `C`,
even if server `0 ∈ C`, every adversary `A` and environment `Z` produces the exact same execution
distribution under `mapClientEvalEnv f Z` and `Z` (when `1 ∉ C`, requires `OPRFAvoidsPoll (Z κ z)`;
when `1 ∈ C`, holds unconditionally because `.inl (1, _)` inputs are dropped). -/
theorem eval_exec_foprf_mapClientEvalEnv_eq {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : (1 : Fin 2) ∉ C → OPRFAvoidsPoll (Z κ z)) :
    (exec (foprf gen outBits).toProtocol A C (mapClientEvalEnv f Z) κ z).eval =
      (exec (foprf gen outBits).toProtocol A C Z κ z).eval := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    refine congrArg (PMF.map Prod.fst)
      (runWith_mapClientEvalEnv_eq _ f (fun inp ⟨sA, sF⟩ => ?_) Z κ z st₀)
    exact (closeEval_execMachine_ideal_inl_of_mem (foprf gen outBits) A κ h1
        (mapClientEvalInput f inp) (sA, sF)).trans
      (closeEval_execMachine_ideal_inl_of_mem (foprf gen outBits) A κ h1 inp (sA, sF)).symm
  · rw [eval_exec_foprf_eq_ghostless gen outBits A C h1 (mapClientEvalEnv f Z) κ z
        (mapClientEvalEnv_avoidsPoll f Z κ z (hZ h1)),
      eval_exec_foprf_eq_ghostless gen outBits A C h1 Z κ z (hZ h1)]
    congr 1
    funext p
    congr 1
    funext sA
    congr 1
    exact runWith_mapClientEvalEnv_eq _ f
      (fun inp st => by cases inp <;> simp [mapClientEvalInput, execHandler, h1, ghostlessStepIn])
      Z κ z _

/-- **Unconditional `0`-error concrete client-input privacy:** for any corruption set `C`,
adversary `A`, input rewrite `f`, and `{Resource : Type*}` / `Within` ensuring `OPRFAvoidsPoll`
when `1 ∉ C`, `mapClientEvalEnv f Z` and `Z` are `Game.IndistinguishableWithin` with error `0`. -/
theorem foprf_clientPrivacy_indistinguishableWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (f : List Bool → List Bool) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR → Prop)
    (hNoPoll : (1 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → OPRFAvoidsPoll (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (foprf gen outBits).toProtocol A C (mapClientEvalEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (foprf gen outBits).toProtocol A C Z κ' z).eval)
      Within (fun _ _ => 0) :=
  fun κ r Z hW => by
    dsimp only
    rw [eval_exec_foprf_mapClientEvalEnv_eq gen outBits A C f Z κ z (fun h1 => hNoPoll h1 κ r Z hW),
      Game.advantage_self]

/-! ### 3. Unconditional `(2 ^ outBits κ)⁻¹` guessing bound and `0`-query witness -/

/-- Adaptive unqueried-input guessing game over `foprf gen outBits`: runs `adv κ z` against
`execMachine (foprf gen outBits).toProtocol A κ C` to output `(x, y)`, rejects if `(none, x)` was
already evaluated in `st₁.2.table`, and otherwise evaluates `evalTable outBits (none, x) st₁.2` and
wins iff the output equals `y`. -/
@[expose] noncomputable def oprfFreshGuessGame {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR)
      (List Bool × ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((x, y), st₁) ← M.runFrom (adv κ z) st₀
    match st₁.2.table.lookup (none, x) with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample (evalTable outBits (none, x) st₁.2)
      return decide (v = y)).eval

/-- **Unconditional unqueried-output guessing bound:** no environment/adversary pair `(adv, A)`
predicts a fresh `(none, x)` evaluation of `foprf gen outBits` with probability exceeding
`((2 : ℝ≥0) ^ outBits κ)⁻¹`, across arbitrary `{Resource : Type*}` and `Within`. -/
theorem foprf_freshGuess_succWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (List Bool × ℕ)) → Prop) :
    Game.SuccWithin (oprfFreshGuessGame gen outBits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ _ adv _
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  let stage1 : ProbComp ((List Bool × ℕ) × M.State) := Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) st₀
  let stage2 : ((List Bool × ℕ) × M.State) → Game := fun ((x, y), (_, sF)) =>
    match sF.table.lookup (none, x) with
    | some _ => PMF.pure false
    | none => ProbComp.eval ((evalTable outBits (none, x) sF).bind
        fun r => pure (decide (r.1 = y)))
  have hgame : oprfFreshGuessGame gen outBits A C z adv κ = stage1.eval.bind stage2 := by
    dsimp only [oprfFreshGuessGame, stage1]
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun st₀ =>
      congrArg (PMF.bind _) (funext fun ⟨⟨x, y⟩, ⟨_, sF⟩⟩ => ?_))
    cases hlu : sF.table.lookup (none, x)
    · simp [stage2, hlu, PFunctor.FreeM.bind_eq_bind]
    · simp [stage2, hlu, ProbComp.eval_pure, Machine.closeProgram_pure]
  rw [hgame]
  refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨⟨x, y⟩, ⟨sA, sF⟩⟩ hx => ?_
  simp only [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hx
  rcases hx with ⟨st₀, hst₀, hx'⟩
  have ⟨hsec₀, _⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
  have hsec₁ : sF.secParam = κ :=
    execMachine_foprf_inv gen outBits A κ C (fun s' => s'.secParam = κ)
      (fun _ h => h) (fun _ h _ => h) (fun _ _ _ h => h) (fun _ _ h => h)
      (adv κ z) hsec₀ hx'
  dsimp only [stage2]
  cases hmiss : sF.table.lookup (none, x) with
  | some _ => simp [Game.succProbability]
  | none =>
    simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, hsec₁,
      memoize_of_none _ _ _ hmiss, bind_assoc, pure_bind, PFunctor.FreeM.bind_eq_bind,
      Game.succProbability, pmf_norm]
    rw [Probability.PMF.bind_pure_decide_eq_apply_true']
    rw [← ENNReal.coe_le_coe]
    refine ENNReal.coe_toNNReal_le_self.trans ((eval_dyadicSample_le outBits κ y).trans_eq ?_)
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant zero-guess environment (`0` queries) guessing `(x₀, 0)`. -/
@[expose] def oprfZeroGuessEnv {Param AdvQ AdvR : Type} (x₀ : List Bool) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR)
      (List Bool × ℕ) :=
  fun _ _ => pure (x₀, 0)

/-- `oprfZeroGuessEnv` uses `0` oracle queries. -/
theorem oprfZeroGuessEnv_isQueryBounded {Param AdvQ AdvR : Type} (x₀ : List Bool) (κ : ℕ)
    (z : List Bool) :
    (oprfZeroGuessEnv (Param := Param) (AdvQ := AdvQ) (AdvR := AdvR) x₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `oprfZeroGuessEnv` attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly in `oprfFreshGuessGame`,
matching `foprf_freshGuess_succWithin` tightly (compose with `Game.SuccWithin.not_of_lt`). -/
theorem succProbability_oprfZeroGuessEnv_foprf {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z x₀ : List Bool) (κ : ℕ) :
    Game.succProbability
      (oprfFreshGuessGame gen outBits A C z (oprfZeroGuessEnv x₀) κ) =
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  have hgame :
      oprfFreshGuessGame gen outBits A C z (oprfZeroGuessEnv x₀) κ =
        ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
    dsimp only [oprfFreshGuessGame, oprfZeroGuessEnv]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    have hinit :
        ((execMachine (foprf gen outBits).toProtocol A κ C).init.eval).bind (fun st₀ =>
          ProbComp.eval (Machine.closeProgram (do
            let ((x, y), st₁) ←
              (execMachine (foprf gen outBits).toProtocol A κ C).runFrom (pure (x₀, 0)) st₀
            match st₁.2.table.lookup (none, x) with
            | some _ => return false
            | none =>
              let (v, _) ← ProbOracleComp.sample (evalTable outBits (none, x) st₁.2)
              return decide (v = y)))) =
          ((execMachine (foprf gen outBits).toProtocol A κ C).init.eval).bind fun _ =>
            ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
      refine PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_
      have ⟨hsec0, _, _, htab0⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
      simp only [Machine.runFrom_pure, pure_bind, htab0, List.lookup_nil, evalTable,
        evalRandomOracleOn, evalRandomOracle, StateT.run, hsec0, memoize_nil, bind_assoc,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
        ProbComp.eval_bind,
        PFunctor.FreeM.bind_eq_bind]
    rw [hinit, PMF.bind_const]
  rw [hgame]
  have happly : ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample outBits κ).eval 0 := by
    rw [PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    exact Probability.PMF.bind_pure_decide_eq_apply_true' _ 0
  have hle := eval_dyadicSample_apply outBits κ 0
  have hpos : 0 < 2 ^ outBits κ := Nat.two_pow_pos (outBits κ)
  simp only [hpos, ↓reduceIte] at hle
  have hinv : ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ = (((2 : ℝ≥0) ^ outBits κ)⁻¹ : ℝ≥0) := by
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [Game.succProbability, happly, hle, hinv, ENNReal.toNNReal_coe]

end Cslib.Crypto.Protocols.UC.OPRF
