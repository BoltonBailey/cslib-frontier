/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete
import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnce
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Tactic.NormNum

/-!
# UC distributed protocol and machine closeness tests
-/

set_option linter.privateModule false

/-!
## Tests for `DistributedProtocol` per-party state isolation builder

Exercises `CslibFrontier.Crypto.Protocols.UC.DistributedProtocol` on concrete two-party protocols
`P_msg` and `P_corruptMark`:

* Call-budget certificate transfer (`toMachine_isBounded`, `toProtocol_polyBounded`,
  `toAdaptive_polyBounded`).
* Initial distribution support characterization (`mem_support_init_iff`).
* Static honest-party isolation in `corruptRouter` (`corruptRouter_runFrom_parties_eq`) and in the
  full `execMachine` against an explicit adversary (`execMachine_runFrom_parties_eq`).
* Adaptive honest-party isolation in `adaptiveRouter` with non-trivial `onCorrupt`
  (`adaptiveRouter_runFrom_parties_eq`, `toAdaptive_onCorrupt_parties_ne`) and corruption report
  view (`toAdaptive_corruptionReport_current`).
* Adaptive-to-static round-trip (`toAdaptive_toStatic_of_onCorrupt_eq`).
-/
namespace CslibFrontierTests.Crypto.UCDistributedProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Concrete two-party message-passing distributed protocol -/

/-- Party inputs for `P_msg`. -/
inductive MsgIn : Type
  | send
  | poll
  deriving DecidableEq

/-- Concrete two-party distributed protocol: party `0` samples a uniform initial coin and writes
it to the shared network buffer on `.send`; any party returns its local bit on `.poll`.
`onCorrupt` is the identity. -/
@[reducible] def P_msg : DistributedProtocol 2 MsgIn Bool Unit (Option Bool) where
  PartyState := Option Bool
  NetState := Option Bool
  initParty _ i :=
    if i = 0 then do
      let c ← ProbComp.unifFin 1
      pure (some (decide (c = 0)))
    else pure none
  initNet _ := pure none
  onInput _ _ inp := fun (ps, ns) =>
    match inp with
    | .send => pure (none, (ps, ps))
    | .poll => pure (ps, (ps, ns))
  onNet _ _ := fun ns => pure (ns, ns)
  onCorrupt _ _ ps := ps

/-- Polynomial call-budget witness for `P_msg`. -/
theorem P_msg_polyBounded : P_msg.PolyBounded 1 0 0 0 where
  initParty _ i := by
    by_cases hi : i = 0
    · simp only [P_msg, hi, ↓reduceIte, Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.query 1).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · simp only [P_msg, hi, ↓reduceIte, Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.pure (none : Option Bool) 0).mono (by omega)
  initNet _ := by
    simpa only [P_msg, Polynomial.eval_zero] using
      OracleComp.IsCostBounded.pure (none : Option Bool) 0
  onInput _ _ inp ps ns := by
    cases inp <;> simpa only [P_msg, Polynomial.eval_zero, StateT.run] using
      OracleComp.IsCostBounded.pure _ 0
  onNet _ _ ns := by
    simpa only [P_msg, Polynomial.eval_zero, StateT.run] using OracleComp.IsCostBounded.pure _ 0

/-- Call-budget check for `P_msg.toMachine` via `toMachine_isBounded`. -/
theorem P_msg_toMachine_isBounded (κ : ℕ) : (P_msg.toMachine κ).IsBounded (2 * 1 + 0 + 0 + 0) :=
  P_msg.toMachine_isBounded
    (by simpa only [Polynomial.eval_one] using P_msg_polyBounded.initParty κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.initNet κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.onInput κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.onNet κ)

/-- Call-budget check for `P_msg.toProtocol` via `toProtocol_polyBounded`. -/
theorem P_msg_toProtocol_polyBounded :
    P_msg.toProtocol.PolyBounded (Polynomial.C 2 * 1 + 0 + 0 + 0) :=
  DistributedProtocol.toProtocol_polyBounded P_msg_polyBounded

/-- Call-budget check for `P_msg.toAdaptive` via `toAdaptive_polyBounded`. -/
theorem P_msg_toAdaptive_polyBounded (mem : PartyMemory) :
    (P_msg.toAdaptive mem).PolyBounded (Polynomial.C 2 * 1 + 0 + 0 + 0) :=
  DistributedProtocol.toAdaptive_polyBounded P_msg_polyBounded mem

/-- Initial-support check: party `1`'s initial state is `none` and `net` is `none` on every
supported initial state of `P_msg.toMachine κ`. -/
theorem P_msg_init_support (κ : ℕ) (s : DistributedState 2 (Option Bool) (Option Bool))
    (hs : s ∈ (ProbComp.eval (P_msg.toMachine κ).init).support) :
    s.parties 1 = none ∧ s.net = none := by
  rw [P_msg.mem_support_init_iff] at hs
  rcases hs with ⟨hparties, hnet⟩
  have h1 := hparties 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [P_msg, hne, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h1 hnet
  exact ⟨h1, hnet⟩

/-- Adaptive-to-static round-trip check for `P_msg`. -/
theorem P_msg_toAdaptive_toStatic (mem : PartyMemory) :
    (P_msg.toAdaptive mem).toStatic = P_msg.toProtocol :=
  P_msg.toAdaptive_toStatic_of_onCorrupt_eq mem fun _ _ _ => rfl

/-- Concrete corruption report check on an explicit `DistributedState` by `rfl`. -/
example (mem : PartyMemory) (κ : ℕ) :
    ((P_msg.toAdaptive mem).corruptionReport κ 0
      { inner := { parties := fun i => if i = 0 then some true else some false, net := none }
        corrupted := ∅
        trace := fun _ => [] }).current = some true := rfl

/-! ### Static honest-party isolation with an explicit adversary -/

/-- Concrete adversary that sends `.send` on behalf of corrupted party `0` and queries the
network buffer. -/
@[reducible] def A_msg :
    ExecAdversary 2 MsgIn Bool Unit (Option Bool) Unit (Option Bool) :=
  fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun _ s => do
      let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
      let buf ← ProbOracleComp.query (.inr ())
      match buf with
      | .inr r => pure (r, s)
      | .inl _ => pure (none, s) }

/-- Concrete static environment program interacting only with corrupted party `0` and the
adversary, never directly activating honest party `1`. -/
def staticEnvProg : ProbOracleComp (execSpec 2 MsgIn Bool Unit (Option Bool)) (Option Bool) := do
  let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
  let buf ← ProbOracleComp.query (.inr ())
  pure buf

private theorem staticEnvProg_queriesSatisfy :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => ∀ x : MsgIn, q ≠ .inl ((1 : Fin 2), x)) staticEnvProg :=
  OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
    fun _ => OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
      fun _ => OracleComp.QueriesSatisfy.pure _

/-- Static `corruptRouter` preserves honest party `1`'s local state across corrupted-party
activations and network queries when `C = {0}`. -/
theorem P_msg_corruptRouter_honest_isolated (κ : ℕ)
    (s : DistributedState 2 (Option Bool) (Option Bool))
    {y : Option Bool × DistributedState 2 (Option Bool) (Option Bool)}
    (hy : y ∈ (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2)) (P_msg.toMachine κ)).runFrom
      (do
        let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
        let _ ← ProbOracleComp.query (.inr (.inl ((0 : Fin 2), MsgIn.send)))
        let _ ← ProbOracleComp.query (.inr (.inr ()))
        pure (none : Option Bool)) s)).support) :
    y.2.parties 1 = s.parties 1 := by
  refine P_msg.corruptRouter_runFrom_parties_eq κ {0} 1 (by decide) _ ?_ s hy
  exact OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
    fun _ => OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query fun _ h => by cases h)
      fun _ => OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query fun _ h => by cases h)
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- Full `execMachine` with adversary `A_msg` preserves honest party `1`'s local state when
`C = {0}`. -/
theorem P_msg_execMachine_honest_isolated (κ : ℕ)
    (sP : DistributedState 2 (Option Bool) (Option Bool))
    {a : Option Bool} {sA' : Unit} {sP' : DistributedState 2 (Option Bool) (Option Bool)}
    (hy : (a, sA', sP') ∈ (Machine.closeEval
      ((execMachine P_msg.toProtocol A_msg κ {0}).runFrom staticEnvProg ((), sP))).support) :
    sP'.parties 1 = sP.parties 1 :=
  P_msg.execMachine_runFrom_parties_eq A_msg κ {0} 1 (by decide) staticEnvProg
    staticEnvProg_queriesSatisfy () sP hy

/-! ### Adaptive honest-party isolation with non-trivial `onCorrupt` -/

/-- Concrete two-party protocol whose `onCorrupt` actively mutates the corrupted party's local
state to `true`. -/
@[reducible] def P_corruptMark : DistributedProtocol 2 MsgIn Bool Unit Bool where
  PartyState := Bool
  NetState := Bool
  initParty _ _ := pure false
  initNet _ := pure false
  onInput _ _ inp := fun (ps, ns) =>
    match inp with
    | .send => pure (none, (true, true))
    | .poll => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure (ns, ns)
  onCorrupt _ _ _ := true

/-- Non-trivial `onCorrupt` on party `0` still leaves party `1`'s local state untouched. -/
theorem P_corruptMark_onCorrupt_ne (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState 2 Bool Bool) :
    ((P_corruptMark.toAdaptive mem).onCorrupt κ 0 s).parties 1 = s.parties 1 :=
  P_corruptMark.toAdaptive_onCorrupt_parties_ne mem κ (by decide) s

/-- Adaptive environment program that activates party `0`, queries the network, and adaptively
corrupts party `0`, never touching party `1`. -/
def adaptiveEnvProg :
    ProbOracleComp (adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool)
      (AdaptiveNetR Bool Bool Bool) := do
  let _ ← ProbOracleComp.query (.inl (.party 0 .send))
  let _ ← ProbOracleComp.query (.inr (.net ()))
  ProbOracleComp.query
    (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool) (.inr (.corrupt 0))

private theorem adaptiveEnvProg_queriesSatisfy :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q =>
        (∀ x : MsgIn, q ≠ .inl (.party (1 : Fin 2) x)) ∧ q ≠ .inr (.corrupt (1 : Fin 2)))
      adaptiveEnvProg := by
  refine OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query ?_) fun _ =>
    OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query ?_) fun _ =>
      OracleComp.QueriesSatisfy.query ?_
  · exact ⟨(fun _ h => by simp at h), by simp⟩
  · exact ⟨(fun _ h => by simp at h), by simp⟩
  · exact ⟨(fun _ h => by simp at h), by simp⟩

/-- Under `.adaptive` routing on `P_corruptMark`, activating and corrupting party `0` (plus a
network query) leaves honest party `1` uncorrupted and preserves its local state. -/
theorem P_corruptMark_adaptive_honest_isolated (mem : PartyMemory) (κ : ℕ)
    (s : AdaptiveRouterState (DistributedState 2 Bool Bool) Bool 2)
    (hs : (1 : Fin 2) ∉ s.corrupted)
    {y : AdaptiveNetR Bool Bool Bool × AdaptiveRouterState (DistributedState 2 Bool Bool) Bool 2}
    (hy : y ∈ (Machine.closeEval
      ((adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅).runFrom
        adaptiveEnvProg s)).support) :
    (1 : Fin 2) ∉ y.2.corrupted ∧ y.2.inner.parties 1 = s.inner.parties 1 :=
  P_corruptMark.adaptiveRouter_runFrom_parties_eq .adaptive mem κ ∅ 1 adaptiveEnvProg
    adaptiveEnvProg_queriesSatisfy s hs hy

/-- Positive test of the `onCorrupt` hook under `.adaptive` routing: starting from the all-false
initial state and corrupting party `0` produces a point mass whose report carries the post-hook
`current := true` alongside the pre-corruption trace (`some [false]` when `.nonErasing`, `none`
when `.erasing`), mutating party `0`'s cell to `true` while leaving party `1`'s cell at `false`. -/
theorem P_corruptMark_adaptive_corrupt_marks_zero (mem : PartyMemory) (κ : ℕ) :
    Machine.closeEval
      ((adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅).runFrom
        (ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool) (.inr (.corrupt 0)))
        { inner := { parties := fun _ => false, net := false }
          corrupted := ∅
          trace := fun _ => [false] }) =
      PMF.pure
        (.corrupt (some { current := true
                          history := if mem = .nonErasing then some [false] else none }),
         { inner := { parties := fun i => decide (i = 0), net := false }
           corrupted := {0}
           trace := fun _ => [false] }) := by
  let M := adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅
  let q : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.corrupt 0)
  let sM : M.State :=
    { inner := { parties := fun _ => false, net := false }
      corrupted := ∅
      trace := fun _ => [false] }
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.runFrom (ProbOracleComp.query q) sM) = _
  rw [Machine.runFrom_query]
  dsimp only [M, q, sM, adaptiveRouter, StateT.run]
  simp only [h0, ↓reduceIte, Machine.closeEval_pure]
  congr 1
  refine Prod.ext ?_ ?_
  · cases mem <;>
      simp [AdaptiveProtocol.corruptionReport, DistributedProtocol.toAdaptive, P_corruptMark]
  · simp only [DistributedProtocol.toAdaptive, P_corruptMark, insert_empty_eq]
    congr 1
    apply DistributedState.ext
    · funext i
      fin_cases i <;> decide
    · rfl

/-- Under `.adaptive` routing on `P_msg` (where `onCorrupt` is the identity), when party `0` starts
uncorrupted, activating party `0`, querying the network, and corrupting party `0` returns
`.corrupt (some report)` revealing party `0`'s exact local state `s.inner.parties 0`. -/
theorem P_msg_adaptive_corrupt_reveals (mem : PartyMemory) (κ : ℕ)
    (s : AdaptiveRouterState (DistributedState 2 (Option Bool) (Option Bool)) (Option Bool) 2)
    (hs0 : (0 : Fin 2) ∉ s.corrupted)
    {y : AdaptiveNetR Bool (Option Bool) (Option Bool) ×
      AdaptiveRouterState (DistributedState 2 (Option Bool) (Option Bool)) (Option Bool) 2}
    (hy : y ∈ (Machine.closeEval
      ((adaptiveRouter .adaptive (P_msg.toAdaptive mem) κ ∅).runFrom
        (do
          let _ ← ProbOracleComp.query (.inl (.party (0 : Fin 2) MsgIn.send))
          let _ ← ProbOracleComp.query (.inr (.net ()))
          ProbOracleComp.query
            (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit (Option Bool) (Option Bool))
            (.inr (.corrupt 0))) s)).support) :
    ∃ report, y.1 = .corrupt (some report) ∧ report.current = s.inner.parties 0 := by
  let M := adaptiveRouter .adaptive (P_msg.toAdaptive mem) κ ∅
  let q₁ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inl (.party 0 .send)
  let q₂ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.net ())
  let q₃ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.corrupt 0)
  let sM : M.State := s
  let yM : AdaptiveNetR Bool (Option Bool) (Option Bool) × M.State := y
  have hy' : yM ∈ (Machine.closeEval (M.runFrom
      (ProbOracleComp.query q₁ >>= fun _ =>
        ProbOracleComp.query q₂ >>= fun _ => ProbOracleComp.query q₃) sM)).support := hy
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.mem_support_closeEval_bind] at hy'
  obtain ⟨⟨_, s₁⟩, hs₁, hy'⟩ := hy'
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.mem_support_closeEval_bind] at hy'
  obtain ⟨⟨_, s₂⟩, hs₂, hy'⟩ := hy'
  rw [Machine.runFrom_query] at hy'
  have hs₁_step : s₁.corrupted = s.corrupted ∧ s₁.inner.parties 0 = s.inner.parties 0 := by
    dsimp only [M, q₁, sM, adaptiveRouter, StateT.run] at hs₁
    simp only [hs0, ↓reduceIte] at hs₁
    erw [Machine.mem_support_closeEval_bind] at hs₁
    obtain ⟨⟨_, inner₁⟩, hinner₁, hs₁'⟩ := hs₁
    erw [Machine.mem_support_closeEval_pure] at hs₁'
    have hcor : s₁.corrupted = s.corrupted := congrArg (fun p => p.2.corrupted) hs₁'
    have hin : s₁.inner = inner₁ := congrArg (fun p => p.2.inner) hs₁'
    dsimp only [DistributedProtocol.toAdaptive, DistributedProtocol.toMachine, P_msg,
      StateT.run] at hinner₁
    erw [Machine.mem_support_closeEval_bind] at hinner₁
    obtain ⟨⟨_, ps₁, ns₁⟩, hps₁, hinner₁'⟩ := hinner₁
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps₁
    erw [Machine.mem_support_closeEval_pure] at hinner₁'
    have hps : ps₁ = s.inner.parties 0 := congrArg (fun p => p.2.1) hps₁
    have h0 : inner₁.parties 0 = ps₁ := by
      have := congrArg (fun p => p.2.parties 0) hinner₁'
      simpa only [Function.update_self] using this
    exact ⟨hcor, (congrArg (fun st => st.parties 0) hin).trans (h0.trans hps)⟩
  have hs₂_step : s₂.corrupted = s.corrupted ∧ s₂.inner.parties 0 = s.inner.parties 0 := by
    dsimp only [M, q₂, adaptiveRouter, StateT.run] at hs₂
    erw [Machine.mem_support_closeEval_bind] at hs₂
    obtain ⟨⟨_, inner₂⟩, hinner₂, hs₂'⟩ := hs₂
    erw [Machine.mem_support_closeEval_pure] at hs₂'
    have hnet : inner₂.parties = s₁.inner.parties :=
      P_msg.mem_support_closeEval_handle_net κ () s₁.inner hinner₂
    exact ⟨(congrArg (fun p => p.2.corrupted) hs₂').trans hs₁_step.1,
      (congrArg (fun p => p.2.inner.parties 0) hs₂').trans
        ((congrFun hnet 0).trans hs₁_step.2)⟩
  have hs₂0 : (0 : Fin 2) ∉ s₂.corrupted := hs₂_step.1 ▸ hs0
  dsimp only [M, q₃, adaptiveRouter, StateT.run] at hy'
  simp only [hs₂0, ↓reduceIte] at hy'
  erw [Machine.mem_support_closeEval_pure] at hy'
  refine ⟨_, congrArg Prod.fst hy', ?_⟩
  simp only [AdaptiveProtocol.corruptionReport, DistributedProtocol.toAdaptive, P_msg,
    Function.update_self, hs₂_step.2]

end CslibFrontierTests.Crypto.UCDistributedProtocol

/-!
## Tests of statistical replacement in machines and distributed protocols

1. **A fresh draw per query** (`closeTo_eval_run_drawEach`). A stateless machine answers every
   query with a fresh draw. Replacing its sampler by an `ε`-close one moves a program with at most
   `N` queries by at most `N * ε`, by `Machine.closeTo_eval_run_of_isQueryBounded`. This is the
   case that the state budget of `UC.MachineCloseness` does not cover: the machine has no state
   that could count the draws. At `2 ^ 20` queries and `ε = 2 ^ (-128)` the bound is
   `2 ^ (-108)`.
2. **A two-party distributed protocol** (`emulatesDummyWithin_holdProto`). Each party draws a
   value at initialization and returns it on input. Replacing the sampler by an `ε κ`-close one
   gives emulation with error `2 * ε κ`, whatever the number of calls, by
   `DistributedProtocol.emulatesDummyWithin_toProtocol`: the two initial draws cost `ε κ` each and
   the activations are identical.
3. **Tightness.** One query to machines that answer `false` and `true` is distinguished with
   advantage `1`, so the bound `N * ε` is attained at `N = 1` and `ε = 1`.
-/

section

namespace CslibFrontierTests.Crypto.UCDistributedClosenessConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### A fresh draw per query -/

/-- A stateless machine that answers every query with a fresh draw from `p`. -/
def drawEach {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Unit
  init := pure ()
  handle _ := fun s => do
    let x ← ProbOracleComp.sample p
    pure (x, s)

/-- Replacing the sampler of `drawEach` by an `ε`-close one moves the run of a program with at
most `N` queries by at most `N * ε`. -/
theorem closeTo_eval_run_drawEach {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) {prog : ProbOracleComp (fun _ : Unit => X) α} {N : ℕ}
    (hN : prog.IsQueryBounded N) :
    CloseTo ((drawEach p₁).run prog).eval ((drawEach p₂).run prog).eval (N * ε) := by
  have h := Machine.closeTo_eval_run_of_isQueryBounded (drawEach p₁) (drawEach p₂)
    id (δ := 0) (ε := ε) (by simp [drawEach]) (fun q s => ?_) hN
  · simpa only [zero_add] using h
  · simp only [drawEach, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure]
    erw [_root_.PMF.map_bind]
    simp only [_root_.PMF.pure_map]
    exact hp.bind_left _

/-- `2 ^ 20` draws from a sampler that is `2 ^ (-128)`-close are `2 ^ (-108)`-close. -/
example : (2 : ℝ≥0) ^ 20 * ((2 : ℝ≥0) ^ 128)⁻¹ = ((2 : ℝ≥0) ^ 108)⁻¹ := by
  rw [show (128 : ℕ) = 20 + 108 from rfl, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Tightness -/

/-- One query to `drawEach (pure false)` and to `drawEach (pure true)` is distinguished with
advantage `1`: the bound `N * ε` of `closeTo_eval_run_drawEach` is attained at `N = 1`, `ε = 1`. -/
example :
    Game.advantage ((drawEach (pure false)).run (ProbOracleComp.query ())).eval
      ((drawEach (pure true)).run (ProbOracleComp.query ())).eval = 1 := by
  have key : ∀ b : Bool,
      ((drawEach (pure b)).run (ProbOracleComp.query ())).eval = _root_.PMF.pure b := fun b => by
    have h : _root_.PMF.map Prod.fst (Machine.closeEval (StateT.run (fun s : Unit =>
        (pure (b, s) : ProbOracleComp OracleSpec.empty (Bool × Unit))) ())) =
        _root_.PMF.pure b := by
      erw [Machine.closeEval_pure, _root_.PMF.pure_map]
    rw [Machine.eval_run_eq_bind_closeEval]
    simpa [drawEach] using h
  rw [key, key]
  simp [Game.advantage, Game.succProbability]

/-! ### A two-party distributed protocol -/

/-- Two parties, each holding a value drawn by `p κ` at initialization; an input to a party
returns its value. The network is trivial. -/
abbrev holdProto {X : Type} (p : ℕ → ProbComp X) : DistributedProtocol 2 Unit X Unit Unit where
  PartyState := X
  NetState := Unit
  initParty κ _ := p κ
  initNet _ := pure ()
  onInput _ _ _ := fun s => pure (some s.1, s)
  onNet _ _ := fun s => pure ((), s)

/-- Replacing the initial sampler of both parties by an `ε κ`-close one gives emulation with
error `2 * ε κ`, independent of the number of calls of the environment. -/
theorem emulatesDummyWithin_holdProto {X : Type} {p₁ p₂ : ℕ → ProbComp X} {ε : ℕ → ℝ≥0}
    (hp : ∀ κ, CloseTo (p₁ κ).eval (p₂ κ).eval (ε κ)) :
    EmulatesDummyWithin (holdProto p₁).toProtocol (holdProto p₂).toProtocol 1
      (fun _ κ => 2 * ε κ) := by
  have h := DistributedProtocol.emulatesDummyWithin_toProtocol (holdProto p₁) (holdProto p₂)
    id id (εP := ε) (εN := 0) (ε := 0)
    (fun κ _ => by rw [_root_.PMF.map_id]; exact hp κ) (fun κ => by simp [holdProto])
    (fun κ i x ps ns => by simp [holdProto, StateT.run])
    (fun κ q ns => by simp [holdProto, StateT.run])
  simpa only [Pi.zero_apply, add_zero, mul_zero, Nat.cast_ofNat] using h

end CslibFrontierTests.Crypto.UCDistributedClosenessConcrete

end

/-!
## Tests for statistical closeness of machine runs

A machine that draws one value at its first query and answers every query with it. Replacing its
sampler by an `ε`-close one changes the run of every program, with any number of queries, by at
most `ε`, by `Machine.closeTo_eval_run` with the budget `ε` before the draw and `0` after it.
-/
namespace CslibFrontierTests.UCMachineCloseness

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal

/-- A machine that draws one value from `p` at its first query and answers every query with it. -/
def drawOnce {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Option X
  init := pure none
  handle _ := fun s =>
    match s with
    | none => do
      let x ← ProbOracleComp.sample p
      pure (x, some x)
    | some x => pure (x, some x)

/-- The remaining budget of `drawOnce`: `ε` before the draw and `0` after it. -/
def drawBudget {X : Type} (ε : ℝ≥0∞) : Option X → ℝ≥0∞
  | none => ε
  | some _ => 0

/-- Replacing the sampler of `drawOnce` by an `ε`-close one moves the run of every program by at
most `ε`, however many queries the program makes. -/
theorem closeTo_eval_run_drawOnce {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) (prog : ProbOracleComp (fun _ : Unit => X) α) :
    CloseTo ((drawOnce p₁).run prog).eval ((drawOnce p₂).run prog).eval ε := by
  refine Machine.closeTo_eval_run (drawOnce p₁) (drawOnce p₂) (fun s₁ s₂ => s₁ = s₂)
    (drawBudget ε) ε prog (fun k₁ k₂ hk => ?_) fun q s₁ s₂ k₁ k₂ hR hk => ?_
  · simp only [drawOnce, ProbComp.eval_pure]
    erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
    exact hk none none rfl
  · subst hR
    cases s₁ with
    | none =>
      simp only [drawOnce, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure]
      erw [_root_.PMF.bind_bind, _root_.PMF.bind_bind]
      have h := CloseTo.bind (δ := 0)
        (f := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₁).State)).bind k₁)
        (g := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₂).State)).bind k₂) hp
        fun x _ => by
          erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
          exact hk x (some x) (some x) rfl
      exact h.mono (by simp only [add_zero, drawBudget, le_refl])
    | some x =>
      simp only [drawOnce, StateT.run, Machine.closeEval_pure]
      erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
      exact hk x (some x) (some x) rfl

end CslibFrontierTests.UCMachineCloseness

/-!
## Concrete heterogeneous budgets, adaptive closeness, and sharpness separations

Private boundary and sharpness checks for `Cslib.Crypto.Protocols.UC.DistributedConcrete`,
`Cslib.Crypto.Protocols.UC.adaptiveRouter_isBounded`, and
`Cslib.OracleComp.isCostBounded_pi_sum`:

1. Tight heterogeneous call budgets (`1 < 3` via `toMachine_isBounded_tight`,
   `adaptiveRouter_isBounded`, and `OracleComp.isCostBounded_pi_sum`).
2. Multi-term `< 1` static regime (`7 / 32 < 1`), private-coin-free `ProbOracleComp.sample` query
   bound alongside total-call `relayNetAdv`, and tight `1 / 8` init sharpness (`not_of_lt`).
3. Snapshot-adaptive `< 1` closeness across distinct `PartyState` / `NetState` types
   (`paddedBiasProto` vs `distCorruptFlipProto`).
4. Static corruption-boundary and `.static`-vs-`.adaptive` `onCorrupt` necessity separations
   (`Game.IndistinguishableWithin.not_of_lt`).
-/

namespace CslibFrontierTests.Crypto.UCDistributedConcreteBounds

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private theorem card_filter_val_lt (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).card = w := by
  have heq : (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).image Fin.val =
      Finset.range w := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrv⟩ => hrv ▸ hr, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private theorem eval_biasCoin_true (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval true =
      (w : ℝ≥0∞) / D := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hD,
    PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  rw [card_filter_val_lt w D hD hw]

private theorem advantage_pmf_eq_of_true_pure_false (p : PMF Bool) (w D : ℕ)
    (htrue : p true = (w : ℝ≥0∞) / D) :
    Game.advantage p (PMF.pure false) = (w : ℝ≥0) / D := by
  rw [Game.advantage, Game.succProbability, Game.succProbability, htrue]
  have htnn0 : (0 : ℝ≥0∞).toNNReal = 0 := rfl
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, htnn0,
    ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, nnDist]
  ext
  change dist ((w : ℝ≥0) / D) 0 = _
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero, abs_eq_self]
  positivity

private theorem closeTo_biasCoin_false (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    CloseTo
      ((ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval)
      (pure false : ProbComp Bool).eval ((w : ℝ≥0∞) / D) := by
  have hadv := le_of_eq (advantage_pmf_eq_of_true_pure_false _ w D (eval_biasCoin_true w D hD hw))
  simpa [ENNReal.coe_div (by positivity : (D : ℝ≥0) ≠ 0)] using
    Game.closeTo_iff_advantage_le.mpr hadv

private theorem isQueryBounded_ite_unifFin {n : ℕ} {α : Type} (i i₀ : Fin n) (k : ℕ)
    (f : Fin (k + 1) → α) (base : α) :
    OracleComp.IsQueryBounded
      (if i = i₀ then ProbComp.unifFin k >>= fun r => pure (f r) else pure base)
      (if i = i₀ then 1 else 0) := by
  by_cases hi : i = i₀
  · simp only [hi, ↓reduceIte]
    exact ((OracleComp.IsCostBounded.query k).bind fun _ => .pure _ 0).mono (by simp)
  · simp only [hi, ↓reduceIte]
    exact .pure _ 0

private def distBitProto (n : ℕ) (i₀ : Fin n) (b : Bool) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i := pure (if i = i₀ then b else false)
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

private def distBiasInitProto (n : ℕ) (i₀ : Fin n) (w D : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))
    else pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

private def noisyStepProto (n : ℕ) (i₀ : Fin n) : DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Bool
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1))
    else pure false
  initNet _ := ProbComp.unifFin 15 >>= fun r => pure (decide (r.val < 1))
  onInput _ _ _ := fun (ps, ns) =>
    ProbComp.unifFin 31 >>= fun r => pure (some (ps || decide (r.val < 1)), (ps, ns))
  onNet _ _ := fun ns => ProbComp.unifFin 31 >>= fun _ => pure ((), ns)

private def distCorruptFlipProto (n : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := !ps

private def paddedBiasProto : DistributedProtocol 3 Unit Bool Unit Unit where
  PartyState := Bool × Unit
  NetState := Unit × Bool
  initParty _ i :=
    if i = (0 : Fin 3) then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1), ())
    else pure (false, ())
  initNet _ := pure ((), true)
  onInput _ _ _ := fun (ps, ns) => pure (some ps.1, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := (!ps.1, ())

private def distHonestProbeEnv {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => (fun r => r.getD false) <$>
    ProbOracleComp.query (spec := execSpec n Unit Bool AdvQ AdvR) (.inl (i₀, ()))

private def distCorruptProbeEnv {n : ℕ} (i₀ : Fin n) :
    Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => (fun r => match r with | .inl (some b) => b | _ => false) <$>
    ProbOracleComp.query
      (spec := execSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
      (.inr (.inl (i₀, ())))

private def distCorruptQueryEnv {n : ℕ} (i₀ : Fin n) :
    AdaptiveEnvironment n Unit Bool (AdaptiveNetQ n Unit Unit) (AdaptiveNetR Bool Unit Bool) :=
  fun _ _ => (fun r => match r with | .corrupt (some rep) => rep.current | _ => false) <$>
    ProbOracleComp.query
      (spec := adaptiveExecSpec n Unit Bool (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Bool Unit Bool))
      (.inr (.corrupt i₀))

private def relayNetAdv : ExecAdversary 3 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q =>
        StateT.lift ((fun r => match r with | .inr v => v | .inl _ => ()) <$>
          ProbOracleComp.query
            (spec := netSpec (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit)) (.inr q)) }

private theorem relayNetAdv_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (relayNetAdv κ C).IsBounded 1 := by
  refine ⟨.pure _ 1, fun q _ => ?_⟩
  dsimp only [relayNetAdv, StateT.lift, StateT.run]
  rw [bind_pure_comp, Functor.map_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-! ### 1. Tight heterogeneous call budgets (`1 < 3`) -/

example (κ : ℕ) :
    DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 < 3 ∧
      OracleComp.IsCostBounded (spec := fun _ : Unit => Unit) (fun _ : Unit => (1 : ℕ))
        (OracleComp.pi fun i : Fin 3 =>
          if i = 0 then OracleComp.query () else pure ()) 1 ∧
      ((distBiasInitProto 3 0 1 8).toMachine κ).IsBounded 1 ∧
      (adaptiveRouter .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1}).IsBounded 1 := by
  have hpi := OracleComp.isCostBounded_pi_sum
    (spec := fun _ : Unit => Unit) (cost := fun _ : Unit => (1 : ℕ))
    (programs := fun i : Fin 3 => if i = 0 then OracleComp.query () else pure ())
    (c := fun i : Fin 3 => if i = 0 then 1 else 0)
    (fun i => by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.query ()
      · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 0)
  rw [show (∑ i : Fin 3, if i = (0 : Fin 3) then 1 else 0) = 1 by decide] at hpi
  have hB : DistributedProtocol.distMachineBound
      (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 := rfl
  have hM1 := (distBiasInitProto 3 0 1 8).toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => decide (r.val < 1)) false)
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hM2 := paddedBiasProto.toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => (decide (r.val < 1), ())) (false, ()))
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hR := adaptiveRouter_isBounded .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1} hM2
  rw [hB] at hM1 hR
  exact ⟨by decide, hpi, hM1, hR⟩

/-! ### 2. Private-coin-free external queries vs total-call `relayNetAdv` and `< 1` regime -/

private theorem biasInit_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo (((distBiasInitProto 3 0 1 8).initParty κ i).eval.map id)
      ((distBitProto 3 0 false).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  rw [PMF.map_id]
  dsimp only [distBiasInitProto, distBitProto]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    simpa using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp only [hi, ↓reduceIte, ENNReal.coe_zero]
    exact CloseTo.refl _

example (κ : ℕ) :
    CloseTo
        ((corruptRouter {1} ((distBiasInitProto 3 0 1 8).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((corruptRouter {1} ((distBitProto 3 0 false).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((1 : ℝ≥0∞) / 8) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (distBiasInitProto 3 0 1 8).toProtocol)
        (ucDummyGame (distBitProto 3 0 false).toProtocol)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
          OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hN0 : ∀ κ', CloseTo (((distBiasInitProto 3 0 1 8).initNet κ').eval.map (id : Unit → Unit))
      ((distBitProto 3 0 false).initNet κ').eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ => by
    simp [distBiasInitProto, distBitProto]
  have hIn0 : ∀ κ' i x ps ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onInput κ' i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (id : Bool → Bool) (id : Unit → Unit))))
      (((distBitProto 3 0 false).onInput κ' i x).run (ps, ns)).eval ((0 : ℝ≥0) : ℝ≥0∞) :=
    fun _ _ _ _ _ => by simp [distBiasInitProto, distBitProto, StateT.run]
  have hNet0 : ∀ κ' q ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onNet κ' q).run ns).eval.map (Prod.map id (id : Unit → Unit)))
      (((distBitProto 3 0 false).onNet κ' q).run ns).eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ _ _ => by
    simp [distBiasInitProto, distBitProto, StateT.run]
  have hq : (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
      (fun r => r.getD false) <$> ProbOracleComp.query
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (.inl (0, ()))).IsQueryBounded 1 := by
    have h1 : (ProbOracleComp.sample
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (ProbComp.unifFin 3)).IsQueryBounded 0 := ProbOracleComp.IsQueryBounded.sample _
    exact (h1.bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (by simp)
  have hrun := DistributedProtocol.closeTo_eval_corruptRouter_run_of_isQueryBounded
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id {1} κ (εN := 0) (ε := 0)
    (biasInit_party_close κ)
    (fun _ => by simp [distBiasInitProto, distBitProto])
    (fun _ _ _ _ => by
      simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
        Prod.map_apply, id_eq]
      exact CloseTo.refl _)
    (fun _ _ => by
      simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map]
      exact CloseTo.refl _) hq
  have hd := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have ha := DistributedProtocol.indistinguishableWithin_toProtocol_of_adversary
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id relayNetAdv
    (qA := fun _ => 1) relayNetAdv_isBounded
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
      OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have hsumE : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by simp [Fin.sum_univ_three]
  simp only [hsumE, add_zero, mul_zero] at hrun
  refine ⟨hrun, fun κ' r t hW => ?_, fun κ' r t hW => ?_⟩
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      hd κ' r t hW
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      ha κ' r t hW

example :
    Game.advantage
        (ucDummyGame (noisyStepProto 3 0).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
        (ucDummyGame (distBitProto 3 0 false).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0) ≤
        (7 : ℝ≥0) / 32 ∧
      (7 : ℝ≥0) / 32 < 1 := by
  have hNoise := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ℕ) (noisyStepProto 3 0) (distBitProto 3 0 false) id (fun _ => ())
    (Within := fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
    (qZ := fun _ q => q) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0)
    (εN := fun _ => (1 : ℝ≥0) / 16) (ε := fun _ => (1 : ℝ≥0) / 32)
    (fun _ i => by
      dsimp only [noisyStepProto, distBitProto]; rw [PMF.map_id]
      by_cases hi : i = 0
      · simpa [hi] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
      · simp [hi])
    (fun _ => by
      dsimp only [noisyStepProto, distBitProto]
      simpa [PMF.pure_map] using
        (closeTo_biasCoin_false 1 16 (by decide) (by decide)).map (fun _ => ()))
    (fun _ _ _ (ps : Bool) (ns : Bool) => by
      dsimp only [noisyStepProto, distBitProto, StateT.run, Prod.map, Function.comp_def]
      have h32 := (closeTo_biasCoin_false 1 32 (by decide) (by decide)).map
        (fun b : Bool => (some (ps || b), (ps, ())))
      simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.map_comp, Function.comp_def, Prod.map, Bool.or_false, id_eq] using h32)
    (fun _ _ (ns : Bool) => by
      have h0 : CloseTo
          (((((noisyStepProto 3 0).onNet 0 ()).run ns).eval.map (Prod.map id (fun _ => ()))) :
            PMF (Unit × Unit))
          (PMF.pure ((), ())) 0 := by
        simp only [noisyStepProto, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_const, PMF.pure_map, Prod.map_apply, id_eq]
        exact CloseTo.refl _
      exact CloseTo.mono h0 zero_le)
  have hStep : (Finset.univ.sum fun i : Fin 3 => if i = 0 then (1 : ℝ≥0) / 8 else 0) +
      (1 : ℝ≥0) / 16 + (1 : ℕ) * ((1 : ℝ≥0) / 32) = (7 : ℝ≥0) / 32 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_one, one_mul]
    norm_num
  exact ⟨hStep ▸ hNoise 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)), by norm_num⟩

/-! ### 3. Snapshot-adaptive `< 1` closeness across distinct state types -/

private theorem paddedBias_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo ((paddedBiasProto.initParty κ i).eval.map (Prod.fst : Bool × Unit → Bool))
      ((distCorruptFlipProto 3).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [paddedBiasProto, distCorruptFlipProto]
  by_cases hi : i = 0
  · simpa [hi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp [hi]

example (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    CloseTo
        ((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).init.eval.map
          (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
            (Prod.fst : Unit × Bool → Unit)))
        (adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).init.eval
        ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        ((Machine.closeEval
          (((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            { inner := { parties := fun _ => (false, ()), net := ((), true) }
              corrupted := {1}, trace := fun _ => [(false, ())] })).map
          (Prod.map (mapAdaptiveResp (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit)
              (NetR := Unit) (Prod.fst : Bool × Unit → Bool) (.inr (.corrupt 0)))
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit))))
        (Machine.closeEval
          (((adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit)
              { inner := { parties := fun _ => (false, ()), net := ((), true) }
                corrupted := {1}, trace := fun _ => [(false, ())] })))
        0 ∧
      CloseTo
        (adaptiveExec mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1}))
          (distCorruptQueryEnv 0) κ z).eval
        (adaptiveExec mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit)
          (distCorruptQueryEnv 0) κ z).eval
        ((1 : ℝ≥0∞) / 8) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit))
        (adaptiveWorld mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1})))
        (fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
          (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      AdaptiveEmulatesDummyWithin mode ((distCorruptFlipProto 3).toAdaptive mem)
        (paddedBiasProto.toAdaptive mem) 1 (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hN : ∀ κ', CloseTo ((paddedBiasProto.initNet κ').eval.map (Prod.fst : Unit × Bool → Unit))
      ((distCorruptFlipProto 3).initNet κ').eval 0 := fun _ => by
    simp [paddedBiasProto, distCorruptFlipProto]
  have hIn : ∀ κ' i x ps ns, CloseTo
      (((paddedBiasProto.onInput κ' i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit))))
      (((distCorruptFlipProto 3).onInput κ' i x).run (ps.1, ns.1)).eval 0 :=
    fun _ _ _ (ps : Bool × Unit) (ns : Unit × Bool) => by
      simp only [paddedBiasProto, distCorruptFlipProto, StateT.run, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, id_eq]
      exact CloseTo.refl _
  have hNet : ∀ κ' q ns, CloseTo
      (((paddedBiasProto.onNet κ' q).run ns).eval.map
        (Prod.map id (Prod.fst : Unit × Bool → Unit)))
      (((distCorruptFlipProto 3).onNet κ' q).run ns.1).eval 0 := fun _ _ _ => by
    simp [paddedBiasProto, distCorruptFlipProto, StateT.run]
  have hinit := DistributedProtocol.closeTo_adaptiveRouter_init
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ)
  have hstep := DistributedProtocol.closeTo_closeEval_adaptiveRouter_handle
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (hIn κ) (hNet κ) (.inr (.corrupt 0))
    { inner := { parties := fun _ => (false, ()), net := ((), true) }
      corrupted := {1}, trace := fun _ => [(false, ())] }
  have hexec := DistributedProtocol.closeTo_eval_adaptiveExec_mapViewSim
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem (fun _ => {1}) κ
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ) (hIn κ) (hNet κ)
    (distCorruptQueryEnv 0) z ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
  have hind := DistributedProtocol.indistinguishableWithin_toAdaptive_mapViewSim
    (Resource := ULift ℕ) paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem
    (fun _ => {1})
    (Within := fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hemu := DistributedProtocol.adaptiveEmulatesDummyWithin_toAdaptive
    (distCorruptFlipProto 3) paddedBiasProto Prod.fst Prod.fst mode mem
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hsumN (m : ℝ≥0) : (∑ i : Fin 3, if i = 0 then (1 : ℝ≥0) / 8 else 0) + 0 + m * 0 =
      (1 : ℝ≥0) / 8 := by simp
  have hsumE : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by simp [Fin.sum_univ_three]
  simp only [hsumE, add_zero, mul_zero] at hinit hexec
  refine ⟨hinit, hstep, hexec, fun κ' r t hW => ?_, fun C₀ => ?_⟩
  · exact hsumN _ ▸ hind κ' r t hW
  · rcases hemu C₀ with ⟨S, hS, hAdv⟩
    exact ⟨S, hS, fun Z pZ hZ κ' z' => hsumN _ ▸ hAdv Z pZ hZ κ' z'⟩

/-! ### 4. Sharpness, corruption-boundary, and `onCorrupt` separations (`not_of_lt`) -/

private theorem eval_exec_echo_honest {n : ℕ} {AdvQ AdvR : Type}
    (initP : Fin n → ProbComp Bool)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin n)) (i₀ : Fin n)
    (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ => initP,
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns) }
    (exec P.toProtocol A C (distHonestProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure false else (initP i₀).eval := by
  intro P
  rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hlink : (absorbAdversary C A (distHonestProbeEnv i₀) κ z) =
      ProbOracleComp.sample (A κ C).init >>= fun _ =>
        (fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ())) := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, distHonestProbeEnv]
    refine bind_congr fun sA => ?_
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (fun r : Option Bool => r.getD false) id <$>
      ((fun a => (a, sA)) <$> ProbOracleComp.query
        (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
        (.inl (i₀, ())))) = _
    rw [Functor.map_map, Functor.map_map]; rfl
  rw [hlink]
  have hrun (s : (corruptRouter C (P.toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        (ProbOracleComp.sample (A κ C).init >>= fun _ =>
          (fun r => r.getD false) <$> ProbOracleComp.query
            (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
            (.inl (i₀, ()))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
      Machine.closeEval_sample, PMF.map_bind]
    have hq : (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        ((fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ()))) s)).map Prod.fst =
        PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
      rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
      by_cases hi : i₀ ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi]
        dsimp only [StateT.run]
        erw [Machine.closeEval_pure, PMF.pure_map]; simp only [hi, ↓reduceIte]; rfl
      · rw [corruptRouter_handle_inl_of_notMem C _ hi]
        dsimp only [P, DistributedProtocol.toMachine, StateT.run]
        simp only [ProbOracleComp.sample_pure]
        erw [Machine.closeEval_pure, PMF.pure_map]; simp only [hi, ↓reduceIte]; rfl
    simp only [hq, PMF.bind_const]
  refine (congrArg (PMF.bind _) (funext hrun)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, P, DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte, PMF.bind_const]
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).symm.trans
      (PMF.piFin_map_eval (fun i => (initP i).eval) i₀)

private theorem eval_exec_distBitProto_corrupt_dummy {n : ℕ} (i₀ : Fin n) (b : Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (distBitProto n i₀ b).toProtocol (dummyAdversary n _ _) C
      (distCorruptProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure b else PMF.pure false := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptProbeEnv]
  have hstep (s : (corruptRouter C ((distBitProto n i₀ b).toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C ((distBitProto n i₀ b).toMachine κ)).runFrom
        ((fun r => match r with | .inl (some v) => v | _ => false) <$>
          ProbOracleComp.query (.inr (.inl (i₀, ())))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then s.parties i₀ else false) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    by_cases hi : i₀ ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      dsimp only [distBitProto, DistributedProtocol.toMachine, StateT.map, Functor.map, StateT.run]
      simp only [hi, ↓reduceIte, ProbOracleComp.sample_pure, bind_pure_comp, Functor.map_map]
      erw [Machine.closeEval_pure, PMF.pure_map]; rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      dsimp only [StateT.run]
      erw [Machine.closeEval_pure, PMF.pure_map]; simp [hi]
  refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, distBitProto,
    DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).trans
      (by simpa only [↓reduceIte] using
        PMF.piFin_map_eval (fun i : Fin n => PMF.pure (if i = i₀ then b else false)) i₀)
  · simp only [hi, ↓reduceIte, PMF.bind_const]

private theorem applyInitialCorruptions_empty {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState n P.PartyState P.NetState) :
    (P.toAdaptive mem).applyInitialCorruptions κ ∅ s = s := by
  have hfold : ∀ (l : List (Fin n)) (s : ((P.toAdaptive mem).machine κ).State),
      l.foldl (fun acc i => if i ∈ (∅ : Finset (Fin n)) then
        (P.toAdaptive mem).onCorrupt κ i acc else acc) s = s := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro s; rw [List.foldl_cons]; simp only [Finset.notMem_empty, ↓reduceIte]; exact ih s
  exact hfold (List.finRange n) s

private theorem eval_adaptiveExec_corruptQuery_on {n : ℕ} (i₀ : Fin n) (mem : PartyMemory)
    (initP : Fin n → Bool) (hinit : initP i₀ = false) (onC : Bool → Bool) (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ i => pure (initP i),
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns),
        onCorrupt := fun _ _ => onC }
    (adaptiveExec .adaptive (P.toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv i₀) κ z).eval = PMF.pure (onC false) := by
  intro P
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptQueryEnv]
  have hpi : (PMF.piFin fun i : Fin n => PMF.pure (initP i)) = PMF.pure initP := by
    ext v; rw [PMF.piFin_apply, PMF.pure_apply]
    by_cases hv : v = initP
    · subst hv; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      simp only [hv, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [PMF.pure_apply, hi]
  let s₀ : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State :=
    AdaptiveRouterState.mk (DistributedState.mk initP ()) ∅ (fun i => [initP i])
  have hinit_eval : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).init.eval = PMF.pure s₀ := by
    have h0 := applyInitialCorruptions_empty P mem κ (DistributedState.mk initP ())
    dsimp only [adaptiveRouter, DistributedProtocol.toAdaptive, P, DistributedProtocol.toMachine]
      at h0 ⊢
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_pi_eq_piFin, hpi]
    rw [h0]; rfl
  have hstep (s : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State)
      (hinner : s.inner = DistributedState.mk initP ()) (hc : s.corrupted = ∅) :
      (Machine.closeEval ((adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).runFrom
        (ProbOracleComp.query (spec := adaptiveProtocolSpec n Unit Bool Unit Unit P.PartyState)
          (Sum.inr (AdaptiveNetQ.corrupt i₀))) s)).map Prod.fst =
        PMF.pure (.corrupt (some
          { current := onC false,
            history := if mem = .nonErasing then some (s.trace i₀) else none })) := by
    have hc' : i₀ ∉ s.corrupted := by simp [hc]
    have hs : s.inner.parties i₀ = false := by rw [hinner]; exact hinit
    rw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, AdaptiveProtocol.corruptionReport,
      DistributedProtocol.toAdaptive, StateT.run, P]
    simp only [hc', ↓reduceIte, hs]
    erw [Machine.closeEval_pure, PMF.pure_map]
    simp only [Function.update_self]
  erw [hinit_eval, PMF.pure_bind]
  have hfst : ∀ {α β γ : Type} (f : α → γ),
      Prod.fst ∘ Prod.map f (id : β → β) = f ∘ Prod.fst := fun _ => funext fun ⟨_, _⟩ => rfl
  rw [Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, hfst, ← PMF.map_comp]
  erw [hstep s₀ rfl rfl, PMF.pure_map]

example (κ : ℕ) (z : List Bool) :
    advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = 1 ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (distBitProto 3 1 true).toProtocol)
        (ucDummyGame (distBitProto 3 1 false).toProtocol)
        (fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hmem1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hHon (b : Bool) (i : Fin 3) (k z') :
      (exec (distBitProto 3 i b).toProtocol relayNetAdv {1} (distHonestProbeEnv i) k z').eval =
        if i ∈ ({1} : Finset (Fin 3)) then PMF.pure false else PMF.pure b := by
    simpa [distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = i then b else false))
        relayNetAdv {1} i k z'
  have hAdvHon0 (k z') :
      advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = 1 := by
    rw [advantage, hHon, hHon]; simp [hnot0, Game.advantage, Game.succProbability]
  have hAdvHon1 : advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
      relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 := by
    rw [advantage, hHon, hHon]; simp [hmem1]
  have hAdvCor1 (k z') :
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) k z' = 1 := by
    rw [advantage, eval_exec_distBitProto_corrupt_dummy, eval_exec_distBitProto_corrupt_dummy]
    simp [hmem1, Game.advantage, Game.succProbability]
  have hlt1 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 0 true).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvHon0 0 []]; norm_num
  have hlt2 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucDummyGame (distBitProto 3 1 true).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0)
      (ucDummyGame (distBitProto 3 1 false).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 1 true).toProtocol
      (distBitProto 3 1 false).toProtocol (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1}
      (distCorruptProbeEnv 1) 0 []
    rw [hAdvCor1 0 []]; norm_num
  exact ⟨hAdvHon0 κ z, hAdvHon1,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt1,
    hAdvCor1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distCorruptProbeEnv 1, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt2⟩

example (κ : ℕ) (z : List Bool) :
    advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = (1 : ℝ≥0) / 8 ∧
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 2) κ z).eval = PMF.pure false ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 16) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hnot2 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hHon0 (k z') :
      (exec (distBitProto 3 0 false).toProtocol relayNetAdv {1} (distHonestProbeEnv 0) k z').eval =
        PMF.pure false := by
    simpa [hnot0, distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = 0 then false else false))
        relayNetAdv {1} 0 k z'
  have hBias0 (k z') :
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
          (distHonestProbeEnv 0) k z').eval true = (1 : ℝ≥0∞) / 8 := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty k i)
      relayNetAdv {1} 0 k z'
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 0) k z').eval = _ at h
    rw [h]; dsimp only [distBiasInitProto]; simp only [hnot0, ↓reduceIte]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_biasCoin_true 1 8 (by decide) (by decide)
  have hAdvBias (k z') :
      advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = (1 : ℝ≥0) / 8 := by
    rw [advantage, hHon0 k z']
    simpa only [Nat.cast_one, Nat.cast_ofNat] using advantage_pmf_eq_of_true_pure_false
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 0) k z').eval 1 8 (by simpa using hBias0 k z')
  have hIso : (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = PMF.pure false := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty κ i)
      relayNetAdv {1} 2 κ z
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = _ at h
    rw [h]; simp [hnot2, hne20, distBiasInitProto, ProbComp.eval_pure]
  have hlt : ((1 : ℝ≥0) / 16) < Game.advantage
      (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 16) < advantage (distBiasInitProto 3 0 1 8).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvBias 0 []]; norm_num
  exact ⟨hAdvBias κ z, hIso,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt⟩

example (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z ∧
      adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (distCorruptQueryEnv 0) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (fun κ q (t : AdaptiveTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hstat : adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z := by
    have hR : adaptiveRouter .static ((distCorruptFlipProto 3).toAdaptive mem) κ ∅ =
        adaptiveRouter .static ((distBitProto 3 0 false).toAdaptive mem) κ ∅ := by
      dsimp only [adaptiveRouter]; congr 1
    exact congrArg (fun R => ((liftAdaptiveAdversary _).comp R).run (distCorruptQueryEnv 0 κ z)) hR
  have h1 (k z') : adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
      ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv 0) k z' = 1 := by
    have he1 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem (fun _ => false) rfl (!·) k z'
    have he2 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem
      (fun i => if i = 0 then false else false) (by simp) id k z'
    dsimp only [adaptiveAdvantage]
    erw [he1, he2]
    simp [Game.advantage, Game.succProbability]
  have hlt : ((1 : ℝ≥0) / 2) < Game.advantage
      (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0)
      (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < adaptiveAdvantage _ _ _ _ _ _ 0 []
    rw [h1 0 []]; norm_num
  exact ⟨hstat, h1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨distCorruptQueryEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt⟩

end CslibFrontierTests.Crypto.UCDistributedConcreteBounds

/-!
## Concrete UC machine-linking query-budget algebra and sharpness tests

Consolidated tests exercising `CslibFrontier.Crypto.Protocols.UC.LinkingConcrete` through
ordinary `import` (`0` new non-private test exports, `0` `import all`), covering:

1. Tight `max t 1` lifting, `liftLeft_id` / `liftLeft_comp` / `link_liftRight_liftRightProgram`,
   `link_comp_assoc` / `run_comp_assoc` / `run_id_comp`, `IsExtQueryBounded`, and `LinkMapsWithin`.
2. State-map transport (`eval_run_map_state`, `comp_right_eval_run_map_state`) and `0`-query
   private-coin invariance (`eval_run_eq_of_isQueryBounded_zero`).
3. Concrete `< 1` closeness-through-linking (`3 / 8 < 1` at `qZ = 2`) and `machineWinGame`
   transfers.
4. Sharpness separation 1 (`qM = 3`, `qZ = 2`, `qM * qZ = 6`): exact `0` advantage below `6`
   queries (`k = 5`) vs exact `advantage = 1` at `(qM = 3, qZ = 2)` refuting `1 / 2`.
5. Sharpness separation 2 (`1`-query state isolation vs `2`-query stateful leakage): exact `0`
   advantage at `1` query vs exact `advantage = 1` at `2` queries refuting `1 / 2`.
-/

section

namespace CslibFrontierTests.Crypto.ConcreteUcLinking

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private abbrev BitSpec : Unit → Type := fun _ => Bool

private noncomputable abbrev eps16 : ℝ≥0 := (16 : ℝ≥0)⁻¹

private def constFalseMachine (ι : Type) : Machine OracleSpec.empty (fun _ : ι => Bool) where
  State := Unit
  init := pure ()
  handle _ := fun s => pure (false, s)

private def repeatQuery : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool
  | 0 => pure false
  | k + 1 => do
    let b ← ProbOracleComp.query ()
    let rest ← repeatQuery k
    pure (b || rest)

private def repeatMachine (qM : ℕ) :
    Machine (fun _ : Unit => Bool) (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ := StateT.lift (repeatQuery qM)

private def repeatCaller (qZ : ℕ) : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool :=
  fun _ => repeatQuery qZ

private def thresholdMachine (N : ℕ) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := ℕ
  init := pure 0
  handle _ := fun s => pure (decide (N ≤ s + 1), s + 1)

private theorem repeatQuery_isQueryBounded (k : ℕ) :
    OracleComp.IsQueryBounded (repeatQuery k) k := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure false 0
  | succ k ih =>
    have h : OracleComp.IsQueryBounded (repeatQuery (k + 1)) (1 + (k + 0)) :=
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (fun _ : Unit => Bool)) (Sum.inr ())).bind fun b =>
          ih.bind fun rest => OracleComp.IsCostBounded.pure (b || rest) 0
    simpa [Nat.add_comm] using h

private theorem repeatMachine_isBounded (qM : ℕ) : (repeatMachine qM).IsBounded qM := by
  refine ⟨OracleComp.IsCostBounded.pure () qM, fun _ s => ?_⟩
  change OracleComp.IsQueryBounded ((StateT.lift (repeatQuery qM)).run s) qM
  rw [StateT.run_lift, bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (repeatQuery_isQueryBounded qM)

private theorem repeatMachine_isExtQueryBounded (qM : ℕ) :
    (repeatMachine qM).IsExtQueryBounded qM :=
  (repeatMachine_isBounded qM).isExtQueryBounded

private theorem repeatCaller_withinCalls (qZ κ : ℕ) : machineWithinCalls κ qZ (repeatCaller qZ) :=
  repeatQuery_isQueryBounded qZ

private theorem repeatCaller_withinQueries (qZ κ : ℕ) :
    machineWithinQueries κ qZ (repeatCaller qZ) :=
  machineWithinCalls_imp_queries (repeatCaller_withinCalls qZ κ)

private theorem fst_map_runFrom_thresholdMachine_eq_constFalse {α : Type} (N : ℕ)
    {prog : ProbOracleComp (fun _ : Unit => Bool) α} {k : ℕ}
    (hk : ProbOracleComp.IsQueryBounded prog k) (s : ℕ) (hs : s + k < N) :
    Prod.fst <$> (thresholdMachine N).runFrom prog s =
      Prod.fst <$> (constFalseMachine Unit).runFrom prog () := by
  induction hk generalizing s with
  | pure a n =>
    uc_norm
  | liftBind q cont n _ ih =>
    rcases q with m | ⟨⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hs
      uc_norm
      refine (congrArg (· >>= _) (Machine.runFrom_query_inl (thresholdMachine N) m s)).trans ?_
      refine Eq.trans ?_
        (congrArg (· >>= _) (Machine.runFrom_query_inl (constFalseMachine Unit) m ())).symm
      rw [bind_map_left, bind_map_left]
      exact bind_congr fun a => ih a s hs
    · simp only [Sum.elim_inr] at hs
      have hfalse : decide (N ≤ s + 1) = false := decide_eq_false (by omega)
      have hthr : ((thresholdMachine N).handle ()).run (s : (thresholdMachine N).State) =
          pure (false, s + 1) := by
        change pure (decide (N ≤ s + 1), s + 1) = pure (false, s + 1)
        rw [hfalse]
      refine (congrArg (Prod.fst <$> ·)
        (Machine.runFrom_query_bind_of_pure (thresholdMachine N) hthr cont)).trans ?_
      refine Eq.trans ?_
        (congrArg (Prod.fst <$> ·)
          (Machine.runFrom_query_bind_of_pure (constFalseMachine Unit) rfl cont)).symm
      exact ih false (s + 1) (by omega)

private theorem run_thresholdMachine_eq_constFalse {α : Type} {N k : ℕ} (hkN : k < N)
    {prog : ProbOracleComp (fun _ : Unit => Bool) α}
    (hk : ProbOracleComp.IsQueryBounded prog k) :
    (thresholdMachine N).run prog = (constFalseMachine Unit).run prog := by
  simp only [Machine.run, Machine.link, thresholdMachine, constFalseMachine,
    ProbOracleComp.sample_pure, pure_bind]
  exact congrArg Machine.closeProgram
    (fst_map_runFrom_thresholdMachine_eq_constFalse N hk 0 (by omega))

private theorem indistinguishableWithin_constFalse_threshold (N : ℕ) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => constFalseMachine Unit))
      (machineLinkGame (fun _ => thresholdMachine N))
      (fun κ (k : Fin N) D => machineWithinQueries κ k.val D) (fun _ _ => 0) := by
  intro κ k D hD
  have hrun := run_thresholdMachine_eq_constFalse k.isLt hD
  simp only [machineLinkGame, hrun, Game.advantage_self, le_refl]

private theorem runFrom_constFalse_repeatQuery (k : ℕ) :
    (constFalseMachine Unit).runFrom (repeatQuery k) () = pure (false, ()) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatQuery]
    refine (Machine.runFrom_query_bind_of_pure (constFalseMachine Unit) rfl _).trans ?_
    rw [Machine.runFrom_bind]
    refine (congrArg (· >>= _) ih).trans ?_
    uc_norm

private theorem or_decide_threshold (N s a b : ℕ) :
    (decide (0 < a ∧ N ≤ s + a) || decide (0 < b ∧ N ≤ s + a + b)) =
      decide (0 < a + b ∧ N ≤ s + (a + b)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem runFrom_thresholdMachine_repeatQuery (N k s : ℕ) :
    (thresholdMachine N).runFrom (repeatQuery k) s =
      pure (decide (0 < k ∧ N ≤ s + k), s + k) := by
  induction k generalizing s with
  | zero =>
    simp only [repeatQuery, lt_self_iff_false, false_and, decide_false, Nat.add_zero]
    rfl
  | succ k ih =>
    simp only [repeatQuery]
    refine (Machine.runFrom_query_bind_of_pure (thresholdMachine N) rfl _).trans ?_
    rw [Machine.runFrom_bind]
    refine (congrArg (· >>= _) (ih (s + 1))).trans ?_
    uc_norm
    have hbool := or_decide_threshold N s 1 k
    simp only [Nat.zero_lt_one, true_and] at hbool
    change pure (decide (N ≤ s + 1) || decide (0 < k ∧ N ≤ s + 1 + k), s + 1 + k) = _
    rw [hbool, show s + 1 + k = s + (1 + k) by omega, show 1 + k = k + 1 by omega]

private theorem runFrom_comp_repeatMachine_constFalse (qM qZ : ℕ) :
    ((repeatMachine qM).comp (constFalseMachine Unit)).runFrom (repeatQuery qZ) ((), ()) =
      pure (false, ((), ())) := by
  induction qZ with
  | zero => rfl
  | succ qZ ih =>
    simp only [repeatQuery]
    have hstep : (((repeatMachine qM).comp (constFalseMachine Unit)).handle ()).run
        (((), ()) : ((repeatMachine qM).comp (constFalseMachine Unit)).State) =
        pure (false, ((), ())) := by
      change Equiv.prodAssoc _ _ _ <$>
        (constFalseMachine Unit).runFrom ((StateT.lift (repeatQuery qM)).run ()) () = _
      rw [StateT.run_lift, bind_pure_comp]
      uc_norm [runFrom_constFalse_repeatQuery]
    refine (Machine.runFrom_query_bind_of_pure
        ((repeatMachine qM).comp (constFalseMachine Unit)) hstep _).trans ?_
    rw [Machine.runFrom_bind]
    refine (congrArg (· >>= _) ih).trans ?_
    uc_norm

private theorem runFrom_comp_repeatMachine_thresholdMachine (N qM qZ s : ℕ) :
    ((repeatMachine qM).comp (thresholdMachine N)).runFrom (repeatQuery qZ) ((), s) =
      pure (decide (0 < qM * qZ ∧ N ≤ s + qM * qZ), ((), s + qM * qZ)) := by
  induction qZ generalizing s with
  | zero =>
    simp only [repeatQuery, Nat.mul_zero, lt_self_iff_false, false_and, decide_false, Nat.add_zero]
    rfl
  | succ qZ ih =>
    simp only [repeatQuery]
    have hstep : (((repeatMachine qM).comp (thresholdMachine N)).handle ()).run
        (((), s) : ((repeatMachine qM).comp (thresholdMachine N)).State) =
        pure (decide (0 < qM ∧ N ≤ s + qM), ((), s + qM)) := by
      change Equiv.prodAssoc _ _ _ <$>
        (thresholdMachine N).runFrom ((StateT.lift (repeatQuery qM)).run ()) s = _
      rw [StateT.run_lift, bind_pure_comp]
      uc_norm [runFrom_thresholdMachine_repeatQuery]
    refine (Machine.runFrom_query_bind_of_pure
        ((repeatMachine qM).comp (thresholdMachine N)) hstep _).trans ?_
    rw [Machine.runFrom_bind]
    refine (congrArg (· >>= _) (ih (s + qM))).trans ?_
    uc_norm
    have hadd : qM + qM * qZ = qM * (qZ + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    change pure (decide (0 < qM ∧ N ≤ s + qM) || decide (0 < qM * qZ ∧ N ≤ s + qM + qM * qZ),
      ((), s + qM + qM * qZ)) = _
    rw [or_decide_threshold N s qM (qM * qZ), hadd, Nat.add_assoc, hadd]

private theorem advantage_repeat_constFalse_threshold {qM qZ : ℕ} (hqM : 0 < qM) (hqZ : 0 < qZ)
    (κ : ℕ) :
    Game.advantage
      (machineLinkGame (fun _ => (repeatMachine qM).comp (constFalseMachine Unit))
        (repeatCaller qZ) κ)
      (machineLinkGame (fun _ => (repeatMachine qM).comp (thresholdMachine (qM * qZ)))
        (repeatCaller qZ) κ) = 1 := by
  have hzero : machineLinkGame (fun _ => (repeatMachine qM).comp (constFalseMachine Unit))
      (repeatCaller qZ) κ = PMF.pure false := by
    rw [machineLinkGame, Machine.eval_run_of_init_pure _ _ (s₀ := ((), ())) rfl, repeatCaller]
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
      (runFrom_comp_repeatMachine_constFalse qM qZ)).trans ?_
    uc_norm
  have hthr : machineLinkGame (fun _ => (repeatMachine qM).comp (thresholdMachine (qM * qZ)))
      (repeatCaller qZ) κ = PMF.pure true := by
    have hpos : 0 < qM * qZ := Nat.mul_pos hqM hqZ
    rw [machineLinkGame, Machine.eval_run_of_init_pure _ _ (s₀ := ((), (0 : ℕ))) rfl, repeatCaller]
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
      (runFrom_comp_repeatMachine_thresholdMachine (qM * qZ) qM qZ 0)).trans ?_
    simp only [hpos, Nat.zero_add, le_refl, and_self, decide_true]
    uc_norm
  rw [hzero, hthr]
  exact Game.advantage_pure_of_ne (by decide)

private def statefulLatchMachine : Machine OracleSpec.empty (fun _ : Bool => Bool) where
  State := Bool
  init := pure false
  handle b := fun s => pure (s, s || b)

private def statefulLatchFrom (s₀ : Bool) : Machine OracleSpec.empty (fun _ : Bool => Bool) where
  State := Bool
  init := pure s₀
  handle b := fun s => pure (s, s || b)

private def twoQueryLatchCaller : ℕ → ProbOracleComp (fun _ : Bool => Bool) Bool :=
  fun _ => do
    let _ ← ProbOracleComp.query true
    ProbOracleComp.query false

private theorem twoQueryLatchCaller_withinCalls (κ : ℕ) :
    machineWithinCalls κ 2 twoQueryLatchCaller := by
  have h : OracleComp.IsQueryBounded (twoQueryLatchCaller κ) (1 + 1) :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr true)).bind fun _ =>
      OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (spec := probOracleSpec (fun _ : Bool => Bool)) (Sum.inr false)
  exact h

private theorem twoQueryLatchCaller_withinQueries (κ : ℕ) :
    machineWithinQueries κ 2 twoQueryLatchCaller :=
  machineWithinCalls_imp_queries (twoQueryLatchCaller_withinCalls κ)

private theorem eval_run_statefulLatch_eq_constFalse_aux {α : Type}
    {prog : ProbOracleComp (fun _ : Bool => Bool) α} {k : ℕ}
    (hk : ProbOracleComp.IsQueryBounded prog k) (hk1 : k ≤ 1) :
    (statefulLatchMachine.run prog).eval = ((constFalseMachine Bool).run prog).eval := by
  induction hk with
  | pure a n =>
    simp only [Machine.run, Machine.link, statefulLatchMachine, constFalseMachine]
    uc_norm
  | liftBind q cont n hcont ih =>
    rcases q with m | b
    · simp only [Sum.elim_inl, Nat.add_zero] at hk1
      rw [Machine.eval_run_of_init_pure _ _ (s₀ := false) rfl,
        Machine.eval_run_of_init_pure _ _ (s₀ := ()) rfl]
      change PMF.map Prod.fst (Machine.closeEval (statefulLatchMachine.runFrom
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) false)) =
        PMF.map Prod.fst (Machine.closeEval ((constFalseMachine Bool).runFrom
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) ()))
      uc_norm
      refine congrArg (ProbComp.unifFin m).eval.bind (funext fun a => ?_)
      have hsub := ih a hk1
      rwa [Machine.eval_run_of_init_pure _ _ (s₀ := false) rfl,
        Machine.eval_run_of_init_pure _ _ (s₀ := ()) rfl] at hsub
    · simp only [Sum.elim_inr] at hk1
      have hn0 : n = 0 := by omega
      subst hn0
      rw [Machine.eval_run_of_init_pure _ _ (s₀ := false) rfl,
        Machine.eval_run_of_init_pure _ _ (s₀ := ()) rfl]
      change PMF.map Prod.fst (Machine.closeEval
          (statefulLatchMachine.runFrom (ProbOracleComp.query b >>= cont) false)) =
        PMF.map Prod.fst (Machine.closeEval
          ((constFalseMachine Bool).runFrom (ProbOracleComp.query b >>= cont) ()))
      uc_norm [statefulLatchMachine, constFalseMachine, StateT.run]
      have heq := Machine.eval_run_eq_of_isQueryBounded_zero (statefulLatchFrom b)
        (constFalseMachine Bool) (hcont false)
      rw [Machine.eval_run_of_init_pure _ _ (s₀ := b) rfl,
        Machine.eval_run_of_init_pure _ _ (s₀ := ()) rfl] at heq
      exact heq

private theorem eval_run_statefulLatch_eq_constFalse_of_one {α : Type}
    {prog : ProbOracleComp (fun _ : Bool => Bool) α}
    (h1 : ProbOracleComp.IsQueryBounded prog 1) :
    (statefulLatchMachine.run prog).eval = ((constFalseMachine Bool).run prog).eval :=
  eval_run_statefulLatch_eq_constFalse_aux h1 le_rfl

private theorem indistinguishableWithin_constFalse_statefulLatch :
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => constFalseMachine Bool))
      (machineLinkGame (fun _ => statefulLatchMachine))
      (fun κ (k : Fin 2) D => machineWithinQueries κ k.val D) (fun _ _ => 0) := by
  intro κ k D hD
  have h1 : ProbOracleComp.IsQueryBounded (D κ) 1 := hD.mono (Nat.le_of_lt_succ k.isLt)
  have hev := eval_run_statefulLatch_eq_constFalse_of_one h1
  simp only [machineLinkGame, hev, Game.advantage_self, le_refl]

private theorem advantage_twoQuery_constFalse_statefulLatch (κ : ℕ) :
    Game.advantage
      (machineLinkGame (fun _ => constFalseMachine Bool) twoQueryLatchCaller κ)
      (machineLinkGame (fun _ => statefulLatchMachine) twoQueryLatchCaller κ) = 1 := by
  have hstateless : machineLinkGame (fun _ => constFalseMachine Bool) twoQueryLatchCaller κ =
      PMF.pure false := by
    rw [machineLinkGame, Machine.eval_run_of_init_pure _ _ (s₀ := ()) rfl, twoQueryLatchCaller]
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
      (Machine.runFrom_query_bind_of_pure (constFalseMachine Bool) rfl _)).trans ?_
    have h2 : (constFalseMachine Bool).runFrom (ProbOracleComp.query false) () =
        pure (false, ()) :=
      Machine.runFrom_query (constFalseMachine Bool) false ()
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p)) h2).trans ?_
    uc_norm
  have hstateful : machineLinkGame (fun _ => statefulLatchMachine) twoQueryLatchCaller κ =
      PMF.pure true := by
    rw [machineLinkGame, Machine.eval_run_of_init_pure _ _ (s₀ := false) rfl, twoQueryLatchCaller]
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p))
      (Machine.runFrom_query_bind_of_pure statefulLatchMachine rfl _)).trans ?_
    have h2 : statefulLatchMachine.runFrom (ProbOracleComp.query false) true =
        pure (true, true) :=
      Machine.runFrom_query statefulLatchMachine false true
    refine (congrArg (fun p => PMF.map Prod.fst (Machine.closeEval p)) h2).trans ?_
    uc_norm
  rw [hstateless, hstateful]
  exact Game.advantage_pure_of_ne (by decide)

/-! ### 1. Tight `max t 1` lifting, associativity, and multiplicative `qM * qZ` budgets -/

example :
    ((Machine.liftLeft BitSpec (repeatMachine 3)).IsBounded 3) ∧
    ((Machine.liftRight BitSpec (repeatMachine 3)).IsBounded 3) ∧
    ((Machine.liftLeft BitSpec (repeatMachine 0)).IsExtQueryBounded 1) ∧
    ((Machine.liftRight BitSpec (repeatMachine 0)).IsExtQueryBounded 1) ∧
    (Machine.id BitSpec).IsExtQueryBounded 1 ∧
    (Machine.id BitSpec).IsExtQueryBounded 2 ∧
    (((repeatMachine 3).comp (repeatMachine 2)).IsExtQueryBounded 6) ∧
    ProbOracleComp.IsQueryBounded
      ((Machine.liftLeft BitSpec (repeatMachine 3)).link
        (Machine.liftLeftProgram BitSpec (repeatQuery 2))) 6 ∧
    OracleComp.IsQueryBounded
      ((Machine.liftRight BitSpec (repeatMachine 3)).link
        (Machine.liftRightProgram BitSpec (repeatQuery 2))) (3 + 2 * (3 + 1)) ∧
    (Machine.liftLeft BitSpec (Machine.id BitSpec) = Machine.id (BitSpec ⊕ₒ BitSpec)) ∧
    (Machine.liftLeft BitSpec ((repeatMachine 2).comp (repeatMachine 3)) =
      (Machine.liftLeft BitSpec (repeatMachine 2)).comp
        (Machine.liftLeft BitSpec (repeatMachine 3))) ∧
    ((((repeatMachine 2).comp (repeatMachine 3)).comp (constFalseMachine Unit)).run
        (repeatQuery 2) =
      ((repeatMachine 2).comp ((repeatMachine 3).comp (constFalseMachine Unit))).run
        (repeatQuery 2)) ∧
    (((Machine.id BitSpec).comp (constFalseMachine Unit)).run (repeatQuery 2) =
      (constFalseMachine Unit).run (repeatQuery 2)) ∧
    Machine.LinkMapsWithin (α := Bool) (fun _ => Machine.id BitSpec)
      machineWithinQueries machineWithinQueries (fun _ qZ => qZ) ∧
    Machine.LinkMapsWithin (α := Bool) (fun _ => (repeatMachine 2).comp (repeatMachine 3))
      machineWithinQueries machineWithinQueries (fun _ qZ => 3 * (2 * qZ)) ∧
    Machine.LinkMapsWithin (α := Bool) (fun _ => repeatMachine 3)
      machineWithinCalls machineWithinCalls (fun _ qZ => 3 + qZ * (3 + 1)) := by
  have hq2 : ProbOracleComp.IsQueryBounded (repeatQuery 2) 2 := repeatCaller_withinQueries 2 0
  have hqA := Machine.LinkMapsWithin.queries (α := Bool) (A := fun _ => repeatMachine 2)
    (fun _ => repeatMachine_isExtQueryBounded 2)
  have hqB := Machine.LinkMapsWithin.queries (α := Bool) (A := fun _ => repeatMachine 3)
    (fun _ => repeatMachine_isExtQueryBounded 3)
  refine ⟨?_, ?_, ?_, ?_, Machine.isExtQueryBounded_id BitSpec,
    (Machine.isExtQueryBounded_id BitSpec).mono (by decide),
    (repeatMachine_isExtQueryBounded 3).comp (repeatMachine_isExtQueryBounded 2), ?_, ?_,
    Machine.liftLeft_id BitSpec, Machine.liftLeft_comp BitSpec _ _,
    Machine.run_comp_assoc _ _ _ _, Machine.run_id_comp _ _,
    Machine.LinkMapsWithin.id machineWithinQueries, hqA.comp hqB,
    Machine.LinkMapsWithin.calls (fun _ => repeatMachine_isBounded 3)⟩
  · simpa using Machine.isBounded_liftLeft BitSpec (repeatMachine_isBounded 3)
  · simpa using Machine.isBounded_liftRight_max BitSpec (repeatMachine_isBounded 3)
  · simpa using Machine.isExtQueryBounded_liftLeft BitSpec (repeatMachine_isExtQueryBounded 0)
  · simpa using Machine.isExtQueryBounded_liftRight BitSpec (repeatMachine_isExtQueryBounded 0)
  · rw [Machine.link_liftLeft_liftLeftProgram]
    exact Machine.isExtQueryBounded_liftLeftProgram BitSpec
      (Machine.isExtQueryBounded_link (repeatMachine_isExtQueryBounded 3) hq2)
  · rw [Machine.link_liftRight_liftRightProgram]
    exact Machine.isQueryBounded_liftRightProgram BitSpec
      (Machine.isQueryBounded_link (repeatMachine_isBounded 3) (repeatCaller_withinCalls 2 0))

/-! ### 2. State-map transport and `0`-query private-coin invariance -/

private def shiftedThresholdMachine (N : ℕ) : Machine OracleSpec.empty BitSpec where
  State := ℕ
  init := pure 1
  handle _ := fun s => pure (decide (N ≤ s), s + 1)

private def taggedRepeatMachine (qM : ℕ) : Machine BitSpec BitSpec where
  State := Bool
  init := pure false
  handle _ := StateT.lift (repeatQuery qM)

example :
    let coinProg : ProbOracleComp BitSpec Bool :=
      ProbOracleComp.sample ((fun x : Fin 2 => decide (x.val = 0)) <$> ProbComp.unifFin 1)
    (((shiftedThresholdMachine 6).run (repeatQuery 6)).eval =
      ((thresholdMachine 6).run (repeatQuery 6)).eval) ∧
    ((((repeatMachine 2).comp (thresholdMachine 6)).run (repeatQuery 3)).eval =
      (((taggedRepeatMachine 2).comp (thresholdMachine 6)).run (repeatQuery 3)).eval) ∧
    (taggedRepeatMachine 2).IsExtQueryBounded 2 ∧
    (((constFalseMachine Unit).run coinProg).eval = ((thresholdMachine 1).run coinProg).eval) := by
  have hshiftInit : (shiftedThresholdMachine 6).init.eval =
      (thresholdMachine 6).init.eval.map (fun s : ℕ => s + 1) := by
    change PMF.pure 1 = PMF.map (fun s : ℕ => s + 1) (PMF.pure 0)
    rw [PMF.pure_map]
  have htagInit : (repeatMachine 2).init.eval =
      (taggedRepeatMachine 2).init.eval.map (fun _ : Bool => ()) := by
    change PMF.pure () = PMF.map (fun _ : Bool => ()) (PMF.pure false)
    rw [PMF.pure_map]
  have htagStep : ∀ q (s : Bool), ((repeatMachine 2).handle q).run () =
      Prod.map _root_.id (fun _ : Bool => ()) <$> ((taggedRepeatMachine 2).handle q).run s := by
    intro q s
    change (StateT.lift (repeatQuery 2)).run () =
      Prod.map _root_.id (fun _ : Bool => ()) <$> (StateT.lift (repeatQuery 2)).run s
    simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
    rfl
  have htagB : (taggedRepeatMachine 2).IsBounded 2 := by
    refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 2), fun _ (s : Bool) => ?_⟩
    have hrun : ((taggedRepeatMachine 2).handle ()).run s =
        (fun a => (a, s)) <$> repeatQuery 2 :=
      (StateT.run_lift (repeatQuery 2) s).trans (bind_pure_comp _ _)
    exact (congrArg (fun x => OracleComp.IsQueryBounded x 2) hrun).mpr
      ((OracleComp.isCostBounded_map_iff (fun a => (a, s)) (repeatQuery 2) 2).mpr
        (repeatQuery_isQueryBounded 2))
  exact ⟨Machine.eval_run_map_state (shiftedThresholdMachine 6) (thresholdMachine 6)
      (fun s : ℕ => s + 1) hshiftInit (fun _ _ => rfl) (repeatQuery 6),
    Machine.comp_right_eval_run_map_state (repeatMachine 2) (taggedRepeatMachine 2)
      (thresholdMachine 6) (fun _ : Bool => ()) htagInit htagStep (repeatQuery 3),
    htagB.isExtQueryBounded,
    Machine.eval_run_eq_of_isQueryBounded_zero (constFalseMachine Unit) (thresholdMachine 1)
      (ProbOracleComp.IsQueryBounded.sample _)⟩

/-! ### 3. Concrete closeness-through-linking transfers in a `< 1` error regime -/

private def sampleHit16 : ProbComp Bool :=
  (fun x : Fin 16 => decide (x.val = 0)) <$> ProbComp.unifFin 15

private theorem closeTo_sampleHit16_false :
    CloseTo sampleHit16.eval (PMF.pure false) (eps16 : ℝ≥0∞) := by
  rw [Game.closeTo_iff_advantage_le]
  have hval : sampleHit16.eval true = (16 : ℝ≥0∞)⁻¹ := by
    simp only [sampleHit16, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
    have htsum : ∑' a : Fin 16, (if true = decide (a.val = 0) then (16 : ℝ≥0∞)⁻¹ else 0) =
        ∑' a : Fin 16, (if a = 0 then (16 : ℝ≥0∞)⁻¹ else 0) := by
      refine tsum_congr fun a => ?_
      by_cases ha : a = 0
      · subst ha
        simp
      · have hne : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
        simp [ha, hne]
    rw [htsum, tsum_ite_eq]
  rw [Game.advantage_pure_false]
  change (sampleHit16.eval true).toNNReal ≤ eps16
  rw [hval]
  ennreal_to_nnreal
  rfl

private def flagHit16Machine : Machine OracleSpec.empty BitSpec where
  State := Bool
  init := pure false
  handle _ := fun s => do
    let b ← ProbOracleComp.sample sampleHit16
    pure (b, s || b)

private def constFlagMachine {ι : Type} {spec : ι → Type} (ans : (q : ι) → spec q) :
    Machine OracleSpec.empty spec where
  State := Bool
  init := pure false
  handle q := fun s => pure (ans q, s)

private def unitFalseAns : (q : Unit) → BitSpec q
  | () => false

private abbrev flagNeverMachine : Machine OracleSpec.empty BitSpec :=
  constFlagMachine unitFalseAns

private theorem closeTo_flagHit16_handle (q : Unit) (s : Bool) :
    CloseTo
      ((Machine.closeEval ((flagHit16Machine.handle q).run s)).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval ((flagNeverMachine.handle q).run s)) (eps16 : ℝ≥0∞) := by
  have h1 : (Machine.closeEval ((flagHit16Machine.handle q).run s)).map
      (Prod.map _root_.id _root_.id) = sampleHit16.eval.map fun b => (b, s || b) := by
    change (Machine.closeEval (ProbOracleComp.sample sampleHit16 >>= fun b =>
      pure (b, s || b))).map (Prod.map _root_.id _root_.id) = _
    uc_norm
  have h2 : Machine.closeEval ((flagNeverMachine.handle q).run s) =
      (PMF.pure false).map fun b => (b, s || b) := by
    change Machine.closeEval (pure (false, s)) = _
    rw [Machine.closeEval_pure, PMF.pure_map]
    simp
  exact (congrArg₂ (fun μ ν => CloseTo μ ν (eps16 : ℝ≥0∞)) h1 h2).mpr
    (closeTo_sampleHit16_false.map fun b => (b, s || b))

private theorem indistinguishableWithin_flagHit16 :
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => flagHit16Machine))
      (machineLinkGame (fun _ => flagNeverMachine))
      machineWithinQueries (fun _ qZ => (qZ : ℝ≥0) * eps16) := by
  have h := Machine.indistinguishableWithin_run
    (fun _ => flagHit16Machine) (fun _ => flagNeverMachine) (fun _ => _root_.id)
    (δ := fun _ => 0) (ε := fun _ => eps16)
    (fun _ => by
      change CloseTo (PMF.map _root_.id (PMF.pure false)) (PMF.pure false) 0
      rw [PMF.map_id]
      exact CloseTo.refl _)
    (fun _ q s => closeTo_flagHit16_handle q s)
  exact fun κ qZ D hD => by simpa only [machineLinkGame, zero_add] using h κ qZ D hD

private theorem closeEval_runFrom_constFlag_snd {ι : Type} {spec : ι → Type}
    (ans : (q : ι) → spec q) (prog : ProbOracleComp spec Unit) :
    (Machine.closeEval ((constFlagMachine ans).runFrom prog false)).map Prod.snd =
      PMF.pure false := by
  induction prog using OracleComp.induction with
  | pure a =>
    uc_norm
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | e
    · uc_norm
      refine (congrArg (fun p => (Machine.closeEval p).bind fun a =>
          PMF.map Prod.snd (Machine.closeEval ((constFlagMachine ans).runFrom (cont a.1) a.2)))
        (Machine.runFrom_query_inl (constFlagMachine ans) m false)).trans ?_
      rw [Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
      exact (congrArg (ProbComp.unifFin m).eval.bind (funext ih)).trans (PMF.bind_const _ _)
    · refine (congrArg (fun p => (Machine.closeEval p).map Prod.snd)
        (Machine.runFrom_query_bind_of_pure (constFlagMachine ans) rfl cont)).trans ?_
      exact ih (ans e)

private theorem succWithin_of_closeTo_constFlag {ι : Type} {spec : ι → Type}
    (ans : (q : ι) → spec q) (M : Machine OracleSpec.empty spec)
    (rep : M.State → Bool) (s₀ : M.State) (hinit : M.init.eval = PMF.pure s₀)
    (hrep : rep s₀ = false)
    (hstep : ∀ q s, CloseTo
      ((Machine.closeEval ((M.handle q).run s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((constFlagMachine ans).handle q).run (rep s))) (eps16 : ℝ≥0∞)) :
    Game.SuccWithin
      (machineWinGame (fun _ => M) (fun _ (_ : Unit) s => rep s))
      machineWithinQueries (fun _ qZ => (qZ : ℝ≥0) * eps16) := by
  intro κ qZ D hD
  have hclose := Machine.closeTo_closeEval_runFrom_of_isQueryBounded
    M (constFlagMachine ans) rep (ε := (eps16 : ℝ≥0∞)) hstep hD s₀
  have hmap := hclose.map Prod.snd
  rw [PMF.map_comp] at hmap
  have hrhs : (Machine.closeEval ((constFlagMachine ans).runFrom (D κ) (rep s₀))).map Prod.snd =
      PMF.pure false := by
    rw [hrep]
    exact closeEval_runFrom_constFlag_snd ans (D κ)
  rw [hrhs] at hmap
  have hwin : CloseTo
      (machineWinGame (fun _ => M) (fun _ (_ : Unit) s => rep s) D κ)
      (PMF.pure false) ((qZ : ℝ≥0∞) * (eps16 : ℝ≥0∞)) := by
    simp only [machineWinGame, hinit, PMF.pure_bind]
    exact hmap
  have hwin' : CloseTo
      (machineWinGame (fun _ => M) (fun _ (_ : Unit) s => rep s) D κ)
      (PMF.pure false) ((((qZ : ℝ≥0) * eps16) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    exact hwin
  have hadv := Game.closeTo_iff_advantage_le.mp hwin'
  simpa only [Game.advantage_pure_false] using hadv

private theorem succWithin_flagHit16 :
    Game.SuccWithin
      (machineWinGame (fun _ => flagHit16Machine) (fun _ (_ : Unit) s => s))
      machineWithinQueries (fun _ qZ => (qZ : ℝ≥0) * eps16) :=
  succWithin_of_closeTo_constFlag unitFalseAns flagHit16Machine (fun s => s) false
    (ProbComp.eval_pure false) rfl closeTo_flagHit16_handle

private def twoQueryUnitCaller : ℕ → ProbOracleComp BitSpec Unit :=
  fun _ => (fun _ => ()) <$> repeatQuery 2

private theorem twoQueryUnitCaller_withinQueries (κ : ℕ) :
    machineWithinQueries κ 2 twoQueryUnitCaller :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (repeatCaller_withinQueries 2 κ)

private def invFlagHit16Machine : Machine OracleSpec.empty BitSpec where
  State := Bool
  init := pure true
  handle _ := fun s => do
    let b ← ProbOracleComp.sample sampleHit16
    pure (b, !((!s) || b))

private def leftFlagMachine : Machine OracleSpec.empty (BitSpec ⊕ₒ BitSpec) where
  State := Bool
  init := pure false
  handle
    | .inl () => fun s => do
      let b ← ProbOracleComp.sample sampleHit16
      pure (b, s || b)
    | .inr () => fun s => pure (false, s)

private def pairFalseAns : (q : Unit ⊕ Unit) → (BitSpec ⊕ₒ BitSpec) q
  | .inl () => false
  | .inr () => false

private abbrev leftNeverMachine : Machine OracleSpec.empty (BitSpec ⊕ₒ BitSpec) :=
  constFlagMachine pairFalseAns

private theorem closeTo_leftFlag_handle (q : Unit ⊕ Unit) (s : Bool) :
    CloseTo
      ((Machine.closeEval ((leftFlagMachine.handle q).run s)).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval ((leftNeverMachine.handle q).run s)) (eps16 : ℝ≥0∞) := by
  cases q with
  | inl u =>
    exact closeTo_flagHit16_handle u s
  | inr u =>
    change CloseTo ((Machine.closeEval (pure (false, s))).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval (pure (false, s))) (eps16 : ℝ≥0∞)
    rw [Machine.closeEval_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le

example (κ : ℕ) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagHit16Machine))
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagNeverMachine))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) ∧
    Game.advantage
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagHit16Machine) (repeatCaller 2) κ)
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagNeverMachine) (repeatCaller 2) κ) ≤
      3 / 8 ∧
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagHit16Machine))
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagNeverMachine))
      machineWithinCalls (fun _ qZ => ((3 + qZ * 4 : ℕ) : ℝ≥0) * eps16) := by
  have hcomp : Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagHit16Machine))
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagNeverMachine))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) := by
    have h := indistinguishableWithin_comp_of_closeTo_handle
      (fun _ => repeatMachine 3) (fun _ => flagHit16Machine) (fun _ => flagNeverMachine)
      (fun _ => _root_.id) (qM := fun _ => 3) (δ := fun _ => 0) (ε := fun _ => eps16)
      (fun _ => repeatMachine_isExtQueryBounded 3)
      (fun _ => by
        change CloseTo (PMF.map _root_.id (PMF.pure false)) (PMF.pure false) 0
        rw [PMF.map_id]
        exact CloseTo.refl _)
      (fun _ q s => closeTo_flagHit16_handle q s)
    simpa only [zero_add] using h
  have hcaller : Game.advantage
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagHit16Machine) (repeatCaller 2) κ)
      (machineLinkGame (fun _ => (repeatMachine 3).comp flagNeverMachine) (repeatCaller 2) κ) ≤
      3 / 8 := by
    have h := hcomp κ 2 (repeatCaller 2) (repeatCaller_withinQueries 2 κ)
    dsimp only at h
    have hval : ((3 * 2 : ℕ) : ℝ≥0) * eps16 = 3 / 8 := by norm_num [eps16]
    rwa [hval] at h
  have hflagC : Game.IndistinguishableWithin
      (machineLinkGame (fun _ => flagHit16Machine)) (machineLinkGame (fun _ => flagNeverMachine))
      machineWithinCalls (fun _ qZ => (qZ : ℝ≥0) * eps16) :=
    indistinguishableWithin_flagHit16.of_within (fun _ qZ => qZ)
      fun _ _ _ h => machineWithinCalls_imp_queries h
  exact ⟨indistinguishableWithin_comp (P₁ := fun _ => flagHit16Machine)
      (P₂ := fun _ => flagNeverMachine) (fun _ => repeatMachine 3)
      indistinguishableWithin_flagHit16 (fun _ qZ => 3 * qZ)
      (Machine.LinkMapsWithin.queries (fun _ => repeatMachine_isExtQueryBounded 3)),
    hcaller, indistinguishableWithin_comp_calls (fun _ => repeatMachine 3)
      (fun _ => repeatMachine_isBounded 3) hflagC⟩

example :
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (Machine.liftLeft BitSpec (repeatMachine 3)).comp
        leftFlagMachine))
      (machineLinkGame (fun _ => (Machine.liftLeft BitSpec (repeatMachine 3)).comp
        leftNeverMachine))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) ∧
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (Machine.liftRight BitSpec (repeatMachine 3)).comp
        leftFlagMachine))
      (machineLinkGame (fun _ => (Machine.liftRight BitSpec (repeatMachine 3)).comp
        leftNeverMachine))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) ∧
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (Machine.liftLeft BitSpec (repeatMachine 3)).comp
        leftFlagMachine))
      (machineLinkGame (fun _ => (Machine.liftLeft BitSpec (repeatMachine 3)).comp
        leftNeverMachine))
      machineWithinCalls (fun _ qZ => ((3 + qZ * 4 : ℕ) : ℝ≥0) * eps16) ∧
    Game.IndistinguishableWithin
      (machineLinkGame (fun _ => (Machine.liftRight BitSpec (repeatMachine 3)).comp
        leftFlagMachine))
      (machineLinkGame (fun _ => (Machine.liftRight BitSpec (repeatMachine 3)).comp
        leftNeverMachine))
      machineWithinCalls (fun _ qZ => ((3 + qZ * 4 : ℕ) : ℝ≥0) * eps16) := by
  have hbaseQ : Game.IndistinguishableWithin
      (machineLinkGame (fun _ => leftFlagMachine)) (machineLinkGame (fun _ => leftNeverMachine))
      machineWithinQueries (fun _ qZ => (qZ : ℝ≥0) * eps16) := by
    have h := Machine.indistinguishableWithin_run
      (fun _ => leftFlagMachine) (fun _ => leftNeverMachine) (fun _ => _root_.id)
      (δ := fun _ => 0) (ε := fun _ => eps16)
      (fun _ => by
        change CloseTo (PMF.map _root_.id (PMF.pure false)) (PMF.pure false) 0
        rw [PMF.map_id]
        exact CloseTo.refl _)
      (fun _ q s => closeTo_leftFlag_handle q s)
    exact fun κ' qZ D hD => by simpa only [machineLinkGame, zero_add] using h κ' qZ D hD
  have hbaseC : Game.IndistinguishableWithin
      (machineLinkGame (fun _ => leftFlagMachine)) (machineLinkGame (fun _ => leftNeverMachine))
      machineWithinCalls (fun _ qZ => (qZ : ℝ≥0) * eps16) :=
    hbaseQ.of_within (fun _ qZ => qZ) fun _ _ _ h => machineWithinCalls_imp_queries h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using indistinguishableWithin_comp_queries
      (fun _ => Machine.liftLeft BitSpec (repeatMachine 3))
      (fun _ => Machine.isExtQueryBounded_liftLeft BitSpec (repeatMachine_isExtQueryBounded 3))
      hbaseQ
  · simpa using indistinguishableWithin_comp_queries
      (fun _ => Machine.liftRight BitSpec (repeatMachine 3))
      (fun _ => Machine.isExtQueryBounded_liftRight BitSpec (repeatMachine_isExtQueryBounded 3))
      hbaseQ
  · simpa using indistinguishableWithin_comp_calls
      (fun _ => Machine.liftLeft BitSpec (repeatMachine 3))
      (fun _ => Machine.isBounded_liftLeft BitSpec (repeatMachine_isBounded 3)) hbaseC
  · simpa using indistinguishableWithin_comp_calls
      (fun _ => Machine.liftRight BitSpec (repeatMachine 3))
      (fun _ => Machine.isBounded_liftRight_max BitSpec (repeatMachine_isBounded 3)) hbaseC

example (κ : ℕ) :
    Game.succProbability
      (machineWinGame (fun _ => (repeatMachine 3).comp flagHit16Machine)
        (fun _ (_ : Unit) s => s.2) twoQueryUnitCaller κ) ≤ 3 / 8 ∧
    Game.SuccWithin
      (machineWinGame (fun _ => (repeatMachine 3).comp flagHit16Machine)
        (fun _ (_ : Unit) s => s.2))
      machineWithinCalls (fun _ qZ => ((3 + qZ * (3 + 1) : ℕ) : ℝ≥0) * eps16) ∧
    Game.SuccWithin
      (machineWinGame (fun _ => (Machine.liftLeft BitSpec (repeatMachine 3)).comp leftFlagMachine)
        (fun _ (_ : Unit) s => s.2))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) ∧
    Game.SuccWithin
      (machineWinGame (fun _ => (Machine.liftRight BitSpec (repeatMachine 3)).comp leftFlagMachine)
        (fun _ (_ : Unit) s => s.2))
      machineWithinQueries (fun _ qZ => ((3 * qZ : ℕ) : ℝ≥0) * eps16) ∧
    (machineWinGame (fun _ => ((repeatMachine 2).comp (repeatMachine 3)).comp flagHit16Machine)
        (fun _ (_ : Unit) s => s.2) twoQueryUnitCaller 0 =
      machineWinGame (fun _ => (repeatMachine 2).comp ((repeatMachine 3).comp flagHit16Machine))
        (fun _ (_ : Unit) ⟨_, _, sP⟩ => sP) twoQueryUnitCaller 0) ∧
    (machineWinGame (fun _ => invFlagHit16Machine) (fun _ (_ : Unit) s => !s)
        twoQueryUnitCaller 0 =
      machineWinGame (fun _ => flagHit16Machine) (fun _ (_ : Unit) s => !(Bool.not s))
        twoQueryUnitCaller 0) := by
  have hcalls :=
    succWithin_flagHit16.of_within (TargetWithin := machineWithinCalls) (fun _ qZ => qZ)
      fun _ _ _ h => machineWithinCalls_imp_queries h
  have hq :=
    succWithin_comp (P := fun _ => flagHit16Machine) (fun _ => repeatMachine 3)
      (fun _ (_ : Unit) s => s) succWithin_flagHit16 (fun _ qZ => 3 * qZ)
      (Machine.LinkMapsWithin.queries (fun _ => (repeatMachine_isBounded 3).isExtQueryBounded))
  have hsucc : Game.succProbability
      (machineWinGame (fun _ => (repeatMachine 3).comp flagHit16Machine)
        (fun _ (_ : Unit) s => s.2) twoQueryUnitCaller κ) ≤ 3 / 8 := by
    have h := hq κ 2 twoQueryUnitCaller (twoQueryUnitCaller_withinQueries κ)
    dsimp only at h
    have hval : ((3 * 2 : ℕ) : ℝ≥0) * eps16 = 3 / 8 := by norm_num [eps16]
    rwa [hval] at h
  have hleftBase : Game.SuccWithin
      (machineWinGame (fun _ => leftFlagMachine) (fun _ (_ : Unit) s => s))
      machineWithinQueries (fun _ qZ => (qZ : ℝ≥0) * eps16) :=
    succWithin_of_closeTo_constFlag pairFalseAns leftFlagMachine (fun s => s) false
      (ProbComp.eval_pure false) rfl closeTo_leftFlag_handle
  have hinvInit : invFlagHit16Machine.init.eval = flagHit16Machine.init.eval.map Bool.not := by
    change PMF.pure true = PMF.map Bool.not (PMF.pure false)
    rw [PMF.pure_map]
    rfl
  have hinvStep : ∀ q (s : Bool),
      (invFlagHit16Machine.handle q).run (Bool.not s) =
        Prod.map _root_.id Bool.not <$> (flagHit16Machine.handle q).run s := by
    intro q s
    change ProbOracleComp.sample sampleHit16 >>= (fun b => pure (b, !((!(!s)) || b))) =
      Prod.map _root_.id Bool.not <$>
        (ProbOracleComp.sample sampleHit16 >>= fun b => pure (b, s || b))
    rw [map_bind]
    refine bind_congr fun b => ?_
    simp only [map_pure, Prod.map_apply, id_eq]
    cases s <;> rfl
  refine ⟨hsucc,
    succWithin_comp_calls (P := fun _ => flagHit16Machine) (fun _ => repeatMachine 3)
      (fun _ (_ : Unit) s => s) (fun _ => repeatMachine_isBounded 3) hcalls,
    ?_, ?_,
    machineWinGame_comp_assoc (fun _ => repeatMachine 2) (fun _ => repeatMachine 3)
      (fun _ => flagHit16Machine) (fun _ (_ : Unit) s => s) twoQueryUnitCaller 0,
    machineWinGame_map_state (fun _ => invFlagHit16Machine) (fun _ => flagHit16Machine)
      (fun _ => Bool.not) (fun _ => hinvInit) (fun _ q s => hinvStep q s)
      (fun _ (_ : Unit) s => !s) twoQueryUnitCaller 0⟩
  · simpa using succWithin_comp_queries (fun _ => Machine.liftLeft BitSpec (repeatMachine 3)) _
      (fun _ => Machine.isExtQueryBounded_liftLeft BitSpec (repeatMachine_isExtQueryBounded 3))
      hleftBase
  · simpa using succWithin_comp_queries (fun _ => Machine.liftRight BitSpec (repeatMachine 3)) _
      (fun _ => Machine.isExtQueryBounded_liftRight BitSpec (repeatMachine_isExtQueryBounded 3))
      hleftBase

/-! ### 4. Sharpness separation 1: multiplicative `qM * qZ` tightness (`3 * 2 = 6`) -/

example (κ : ℕ) :
    (∀ D : ℕ → ProbOracleComp BitSpec Bool, machineWithinQueries κ 5 D →
      Game.advantage (machineLinkGame (fun _ => constFalseMachine Unit) D κ)
        (machineLinkGame (fun _ => thresholdMachine 6) D κ) = 0) ∧
    ((thresholdMachine 6).run (repeatQuery 5) = (constFalseMachine Unit).run (repeatQuery 5)) ∧
    ¬ Game.IndistinguishableWithin
        (machineLinkGame (fun _ => (repeatMachine 3).comp (constFalseMachine Unit)))
        (machineLinkGame (fun _ => (repeatMachine 3).comp (thresholdMachine 6)))
        machineWithinQueries (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin
        (machineLinkGame (fun _ => (repeatMachine 3).comp (constFalseMachine Unit)))
        (machineLinkGame (fun _ => (repeatMachine 3).comp (thresholdMachine 6)))
        machineWithinCalls (fun _ _ => 1 / 2) := by
  have hadv : Game.advantage
      (machineLinkGame (fun _ => (repeatMachine 3).comp (constFalseMachine Unit))
        (repeatCaller 2) κ)
      (machineLinkGame (fun _ => (repeatMachine 3).comp (thresholdMachine 6))
        (repeatCaller 2) κ) =
      1 := advantage_repeat_constFalse_threshold (by decide : 0 < 3) (by decide : 0 < 2) κ
  have hlt : (1 / 2 : ℝ≥0) <
      Game.advantage
        (machineLinkGame (fun _ => (repeatMachine 3).comp (constFalseMachine Unit))
          (repeatCaller 2) κ)
        (machineLinkGame (fun _ => (repeatMachine 3).comp (thresholdMachine 6))
          (repeatCaller 2) κ) := by
    rw [hadv]
    norm_num
  have hq5 : ProbOracleComp.IsQueryBounded (repeatQuery 5) 5 :=
    repeatCaller_withinQueries 5 0
  refine ⟨fun D hD => le_antisymm
      (indistinguishableWithin_constFalse_threshold 6 κ ⟨5, by decide⟩ D hD) zero_le,
    run_thresholdMachine_eq_constFalse (by decide : 5 < 6) hq5,
    Game.IndistinguishableWithin.not_of_lt κ 2 (repeatCaller 2)
      (repeatCaller_withinQueries 2 κ) hlt,
    Game.IndistinguishableWithin.not_of_lt κ 2 (repeatCaller 2)
      (repeatCaller_withinCalls 2 κ) hlt⟩

/-! ### 5. Sharpness separation 2: `1`-query state isolation vs `2`-query stateful leakage -/

example (κ : ℕ) :
    (∀ D : ℕ → ProbOracleComp (fun _ : Bool => Bool) Bool, machineWithinQueries κ 1 D →
      Game.advantage (machineLinkGame (fun _ => constFalseMachine Bool) D κ)
        (machineLinkGame (fun _ => statefulLatchMachine) D κ) = 0) ∧
    ((statefulLatchMachine.run (ProbOracleComp.query true)).eval =
      ((constFalseMachine Bool).run (ProbOracleComp.query true)).eval) ∧
    ¬ Game.IndistinguishableWithin
        (machineLinkGame (fun _ => constFalseMachine Bool))
        (machineLinkGame (fun _ => statefulLatchMachine))
        machineWithinQueries (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin
        (machineLinkGame (fun _ => constFalseMachine Bool))
        (machineLinkGame (fun _ => statefulLatchMachine))
        machineWithinCalls (fun _ _ => 1 / 2) := by
  have hlt : (1 / 2 : ℝ≥0) <
      Game.advantage
        (machineLinkGame (fun _ => constFalseMachine Bool) twoQueryLatchCaller κ)
        (machineLinkGame (fun _ => statefulLatchMachine) twoQueryLatchCaller κ) := by
    rw [advantage_twoQuery_constFalse_statefulLatch κ]
    norm_num
  refine ⟨fun D hD => le_antisymm
      (indistinguishableWithin_constFalse_statefulLatch κ ⟨1, by decide⟩ D hD) zero_le,
    eval_run_statefulLatch_eq_constFalse_of_one (ProbOracleComp.IsQueryBounded.query true),
    Game.IndistinguishableWithin.not_of_lt κ 2 twoQueryLatchCaller
      (twoQueryLatchCaller_withinQueries κ) hlt,
    Game.IndistinguishableWithin.not_of_lt κ 2 twoQueryLatchCaller
      (twoQueryLatchCaller_withinCalls κ) hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcLinking

end

/-!
## Per-party write-once activation histories (`DistributedWriteOnce`)

External `module`-client witnesses for `CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnce`:

1. **Boundary and tight heterogeneous budgets:** `0`-party / `0`-call protocol (`n = 0`, `p = 0`)
   and tight heterogeneous `1 < 2` bound on `P_msg` (`toWriteOnceAdaptive_isBounded`,
   `toWriteOnceAdaptive_polyBounded`, `withInitRecord_polyBounded`), plus `recordInitCoins`
   sequencing (`recordInitCoins_pure`, `recordInitCoins_unifFin`, `recordInitCoins_bind`,
   `fst_map_recordInitCoins`, `isQueryBounded_recordInitCoins`).
2. **Per-party `initParty` coin capture and erasure resistance:**
   `mem_support_toWriteOnceAdaptive_init_iff` and a concrete protocol whose `onCorrupt` erases
   local state while `toWriteOnceAdaptive .nonErasing` preserves `initRecord` (`initState` and
   `initCoins`) and `toWriteOnceAdaptive .erasing` hides it.
3. **Concrete separation vs `DistributedProtocol.toAdaptive .nonErasing`:** under
   `toAdaptive .nonErasing`, activating party `1` and querying `.net` changes party `0`'s
   corruption report history length (`1 ≠ 3`, leaking cross-party/network activation count),
   whereas under `toWriteOnceAdaptive .nonErasing`, party `0`'s full `CorruptionReport` (`current`,
   `initRecord`, `tape = some []`, `history = none`) is strictly invariant while party `0`'s own
   activations append to `tapes 0` only (`mem_support_toWriteOnceAdaptive_handle_input`,
   `mem_support_toWriteOnceAdaptive_handle_net`,
   `adaptiveRouter_toWriteOnceAdaptive_monotone`,
   `adaptiveRouter_toWriteOnceAdaptive_party_eq`).
4. **Execution equivalence, static compatibility, and emulation bridges:** exercises
   `projectDistributedWriteOnceNetR`, `dropDistributedWriteOnceNetR`,
   `liftDistributedWriteOnceErasingNetR`, `adaptiveExec_toWriteOnceAdaptive_project`,
   `adaptiveExec_toWriteOnceAdaptive_erasing`, `adaptiveExec_toWriteOnceAdaptive_erasing_eq`,
   `exec_toWriteOnceAdaptive_toStatic`, `exec_toWriteOnceAdaptive_toStatic_of_onCorrupt_eq`,
   `AdaptiveEmulatesWithin.of_distributedWriteOnce`, `AdaptiveEmulates.of_distributedWriteOnce`,
   `AdaptiveEmulatesWithin.toWriteOnceAdaptive_erasing_iff`, and
   `AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff`.
-/

namespace CslibFrontierTests.Crypto.UCDistributedWriteOnce

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open CslibFrontierTests.Crypto.UCDistributedProtocol (MsgIn P_msg P_msg_polyBounded P_corruptMark)

private def zeroPartyProto : DistributedProtocol 0 Unit Unit Unit Unit where
  PartyState := Unit
  NetState := Unit
  initParty _ i := i.elim0
  initNet _ := pure ()
  onInput _ i _ := i.elim0
  onNet _ _ := fun s => pure ((), s)

private def eraseInitCoinProto : DistributedProtocol 2 Bool Bool Unit Bool where
  PartyState := Option Bool
  NetState := Bool
  initParty _ i :=
    if i = 0 then do
      let c ← ProbComp.unifFin 1
      pure (some (decide (c = 0)))
    else pure (some false)
  initNet _ := pure false
  onInput _ i x := fun (ps, ns) =>
    if i = 0 then do
      let c ← ProbComp.unifFin 1
      let b := xor x (decide (c = 0))
      pure (some b, (some b, ns))
    else pure (ps, (some x, x))
  onNet _ _ := fun ns => pure (ns, !ns)
  onCorrupt _ _ _ := none

/-! ### 1. Boundary budgets (`n = 0`, `p = 0`), tight `1 < 2` bound, and `recordInitCoins` -/

example (κ : ℕ) (mem : PartyMemory) :
    ((zeroPartyProto.toWriteOnceAdaptive mem).machine κ).IsBounded 0 ∧
      (zeroPartyProto.toWriteOnceAdaptive mem).PolyBounded (Polynomial.C 0 * 0 + 0 + 0 + 0) ∧
      ((P_msg.toWriteOnceAdaptive mem).machine κ).IsBounded 1 ∧
      P_msg.withInitRecord.PolyBounded 1 0 0 0 ∧
      (P_msg.toWriteOnceAdaptive mem).PolyBounded (Polynomial.C 2 * 1 + 0 + 0 + 0) ∧
      recordInitCoins (pure true) = pure (true, []) ∧
      recordInitCoins (ProbComp.unifFin 1) =
        (fun r => (r, [⟨1, r⟩])) <$> ProbComp.unifFin 1 ∧
      recordInitCoins (P_msg.initParty κ 0) =
        (ProbComp.unifFin 1 >>= fun c => pure (some (decide (c = 0)), [⟨1, c⟩])) ∧
      Prod.fst <$> recordInitCoins (P_msg.initParty κ 0) = P_msg.initParty κ 0 ∧
      (recordInitCoins (P_msg.initParty κ 0)).IsQueryBounded 1 := by
  have hZeroPB : zeroPartyProto.PolyBounded 0 0 0 0 :=
    { initParty := fun _ i => i.elim0
      initNet := fun _ => by simpa [zeroPartyProto] using OracleComp.IsCostBounded.pure () 0
      onInput := fun _ i => i.elim0
      onNet := fun _ _ _ => by simpa [zeroPartyProto, StateT.run] using
        OracleComp.IsCostBounded.pure _ 0 }
  have hZeroB : ((zeroPartyProto.toWriteOnceAdaptive mem).machine κ).IsBounded 0 := by
    simpa using zeroPartyProto.toWriteOnceAdaptive_isBounded mem
      (bInitP := fun i => i.elim0) (bInitN := 0) (bIn := 0) (bNet := 0)
      (fun i => i.elim0) (OracleComp.IsCostBounded.pure () 0)
      (fun i => i.elim0) (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
  have hMsgTight : ((P_msg.toWriteOnceAdaptive mem).machine κ).IsBounded 1 := by
    have h := P_msg.toWriteOnceAdaptive_isBounded mem (κ := κ)
      (bInitP := fun i : Fin 2 => if i = 0 then 1 else 0) (bInitN := 0) (bIn := 0) (bNet := 0)
      (fun i => by
        by_cases hi : i = 0
        · simp only [P_msg, hi, ↓reduceIte]
          exact (OracleComp.IsCostBounded.query 1).bind fun _ => OracleComp.IsCostBounded.pure _ 0
        · simp only [P_msg, hi, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ 0)
      (OracleComp.IsCostBounded.pure _ 0)
      (fun _ inp _ _ => by cases inp <;> exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    have hbound : max ((∑ i : Fin 2, if i = (0 : Fin 2) then 1 else 0) + 0) (max 0 0) = 1 := by
      decide
    rwa [hbound] at h
  have hRec0 : recordInitCoins (P_msg.initParty κ 0) =
      (ProbComp.unifFin 1 >>= fun c => pure (some (decide (c = 0)), [⟨1, c⟩])) := by
    dsimp only [P_msg]
    simp only [↓reduceIte, recordInitCoins_bind, recordInitCoins_unifFin, recordInitCoins_pure,
      bind_map_left, pure_bind, List.append_nil]
  refine ⟨hZeroB, DistributedProtocol.toWriteOnceAdaptive_polyBounded hZeroPB mem, hMsgTight,
    DistributedProtocol.withInitRecord_polyBounded P_msg_polyBounded,
    DistributedProtocol.toWriteOnceAdaptive_polyBounded P_msg_polyBounded mem,
    recordInitCoins_pure true, recordInitCoins_unifFin 1, hRec0,
    fst_map_recordInitCoins (P_msg.initParty κ 0),
    isQueryBounded_recordInitCoins (by simpa using P_msg_polyBounded.initParty κ 0)⟩

/-! ### 2. Per-party `initParty` coin capture and erasure resistance -/

example (κ : ℕ) (mem : PartyMemory)
    (s : WriteOnceState (DistributedState 2 (InitLoggedState (Option Bool)) (Option Bool))
      MsgIn Bool (Option Bool) 2)
    (hs : s ∈ (ProbComp.eval ((P_msg.toWriteOnceAdaptive mem).machine κ).init).support) :
    (∃ c : Fin 2,
      s.inner.parties 0 =
        { state := some (decide (c = 0))
          initRecord := { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] } }) ∧
      s.inner.parties 1 = { state := none, initRecord := { initState := none, initCoins := [] } } ∧
      s.inner.net = none ∧ s.tapes = fun _ => [] := by
  rw [P_msg.mem_support_toWriteOnceAdaptive_init_iff] at hs
  obtain ⟨hparties, hnet, htapes⟩ := hs
  have h0 := hparties 0
  have h1 := hparties 1
  have hRec0 : recordInitCoins (P_msg.initParty κ 0) =
      (ProbComp.unifFin 1 >>= fun c => pure (some (decide (c = 0)), [⟨1, c⟩])) := by
    dsimp only [P_msg]
    simp only [↓reduceIte, recordInitCoins_bind, recordInitCoins_unifFin, recordInitCoins_pure,
      bind_map_left, pure_bind, List.append_nil]
  rw [hRec0, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h0
  obtain ⟨c, _, hc⟩ := h0.1
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  rcases hpi0 : s.inner.parties 0 with ⟨st0, ⟨ist0, ic0⟩⟩
  rw [hpi0] at hc h0
  dsimp only at hc h0
  rcases Prod.mk.inj hc with ⟨hst0, hic0⟩
  have hist0 : ist0 = st0 := h0.2
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [P_msg, hne, ↓reduceIte, recordInitCoins_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at h1 hnet
  rcases hpi1 : s.inner.parties 1 with ⟨st1, ⟨ist1, ic1⟩⟩
  rw [hpi1] at h1
  dsimp only at h1
  rcases h1 with ⟨hc1, hist1⟩
  rcases Prod.mk.inj hc1 with ⟨hst1, hic1⟩
  refine ⟨⟨c, ?_⟩, ?_, hnet, htapes⟩
  · rw [hist0, hst0, hic0]
  · rw [hist1, hst1, hic1]

/-! ### 3. Concrete separation: `toAdaptive .nonErasing` vs `toWriteOnceAdaptive .nonErasing` -/

private def sepAdaptiveInitRS (c : Fin 2) :
    (adaptiveRouter .adaptive (eraseInitCoinProto.toAdaptive .nonErasing) 0 ∅).State :=
  let s₀ : DistributedState 2 (Option Bool) Bool :=
    { parties := fun i => if i = 0 then some (decide (c = 0)) else some false, net := false }
  { inner := s₀, corrupted := ∅, trace := fun i => [s₀.parties i] }

private def sepWriteOnceInitRS (mem : PartyMemory) (κ : ℕ) (c : Fin 2) :
    (adaptiveRouter .adaptive (eraseInitCoinProto.toWriteOnceAdaptive mem) κ ∅).State :=
  let rec0 : PartyInitRecord (Option Bool) :=
    { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] }
  let rec1 : PartyInitRecord (Option Bool) :=
    { initState := some false, initCoins := [] }
  let s₀ : WriteOnceState (DistributedState 2 (InitLoggedState (Option Bool)) Bool)
      Bool Bool (Option Bool) 2 :=
    { inner :=
        { parties := fun i =>
            if i = 0 then { state := some (decide (c = 0)), initRecord := rec0 }
            else { state := some false, initRecord := rec1 }
          net := false }
      tapes := fun _ => [] }
  { inner := s₀
    corrupted := ∅
    trace := fun i => [(eraseInitCoinProto.toWriteOnceAdaptive mem).view κ i s₀] }

/-- `sepWriteOnceInitRS mem κ c` is a genuine supported initial state of
`eraseInitCoinProto.toWriteOnceAdaptive mem` (exercising `mem_support_toWriteOnceAdaptive_init_iff`
in the `.mpr` direction). -/
example (mem : PartyMemory) (κ : ℕ) (c : Fin 2) :
    (sepWriteOnceInitRS mem κ c).inner ∈
      (ProbComp.eval ((eraseInitCoinProto.toWriteOnceAdaptive mem).machine κ).init).support := by
  refine (eraseInitCoinProto.mem_support_toWriteOnceAdaptive_init_iff mem κ _).mpr ⟨fun i => ?_, ?_,
    rfl⟩
  · by_cases hi : i = 0
    · subst hi
      refine ⟨?_, ?_⟩
      · have hRec : recordInitCoins (eraseInitCoinProto.initParty κ 0) =
            (ProbComp.unifFin 1 >>= fun c' => pure (some (decide (c' = 0)), [⟨1, c'⟩])) := by
          dsimp only [eraseInitCoinProto]
          simp only [↓reduceIte, recordInitCoins_bind, recordInitCoins_unifFin,
            recordInitCoins_pure, bind_map_left, pure_bind, List.append_nil]
        have hmem : ((some (decide (c = 0)), [⟨1, c⟩]) :
              Option Bool × OracleComp.Transcript unifSpec) ∈
            (ProbComp.eval (ProbComp.unifFin 1 >>= fun c' =>
              pure (some (decide (c' = 0)), [⟨1, c'⟩]))).support := by
          rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
          refine ⟨c, ?_, ?_⟩
          · rw [ProbComp.eval_unifFin, PMF.mem_support_iff,
              Probability.PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero]
            exact ENNReal.natCast_ne_top _
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
        exact hRec.symm ▸ hmem
      · simp only [sepWriteOnceInitRS, ↓reduceIte]
        rfl
    · refine ⟨?_, ?_⟩
      · simp only [sepWriteOnceInitRS, hi, ↓reduceIte]
        have hRec : recordInitCoins (eraseInitCoinProto.initParty κ i) =
            pure ((some false, []) : Option Bool × OracleComp.Transcript unifSpec) := by
          dsimp only [eraseInitCoinProto]
          simp only [hi, ↓reduceIte, recordInitCoins_pure]
        have hmem : ((some false, []) : Option Bool × OracleComp.Transcript unifSpec) ∈
            (ProbComp.eval (pure ((some false, []) :
              Option Bool × OracleComp.Transcript unifSpec))).support := by
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
        exact hRec.symm ▸ hmem
      · simp only [sepWriteOnceInitRS, hi, ↓reduceIte]
        rfl
  · have hmem : false ∈ (ProbComp.eval (pure false)).support := by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]
    exact hmem

private def progOtherAndNet {View : Type} :
    ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Bool View) Unit := do
  let _ ← ProbOracleComp.query (.inl (.party (1 : Fin 2) true))
  let _ ← ProbOracleComp.query (.inr (.net ()))
  pure ()

private theorem progOtherAndNet_queriesSatisfy {View : Type} :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q =>
        (∀ x : Bool, q ≠ .inl (.party (0 : Fin 2) x)) ∧ q ≠ .inr (.corrupt (0 : Fin 2)))
      (progOtherAndNet (View := View)) := by
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query ?_) fun _ =>
    OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query ?_) fun _ =>
      OracleComp.QueriesSatisfy.pure _
  · exact ⟨(fun _ h => by simp at h), by simp⟩
  · exact ⟨(fun _ h => by simp at h), by simp⟩

private theorem sepWriteOnce_progOtherAndNet (mem : PartyMemory) (c : Fin 2) :
    Prod.fst <$> (adaptiveRouter .adaptive (eraseInitCoinProto.toWriteOnceAdaptive mem) 0 ∅).runFrom
        (progOtherAndNet >>= fun _ => ProbOracleComp.query (Sum.inr (.corrupt 0)))
        (sepWriteOnceInitRS mem 0 c) =
      pure (.corrupt (some
        { current :=
            { current := none
              initRecord :=
                if mem = .nonErasing then
                  some { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] }
                else none
              tape := if mem = .nonErasing then some [] else none }
          history := none })) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp only [progOtherAndNet]
  simp only [bind_assoc, Machine.runFrom_bind, Machine.runFrom_query, pure_bind]
  dsimp only [adaptiveRouter, eraseInitCoinProto, DistributedProtocol.toWriteOnceAdaptive,
    DistributedProtocol.withInitRecord, DistributedProtocol.toAdaptive,
    DistributedProtocol.toMachine, AdaptiveProtocol.withWriteOnce,
    AdaptiveProtocol.recordSnapshot, AdaptiveProtocol.corruptionReport,
    sepWriteOnceInitRS, recordCoins, StateT.run]
  simp only [Finset.notMem_empty, h10, h01, reduceCtorEq, ↓reduceIte, ProbOracleComp.sample_pure,
    recordCoinsFrom_pure, pure_bind, Function.update_self, map_pure]
  rfl

/-- Concrete two-party separation witness:
1. Under `eraseInitCoinProto.toAdaptive .nonErasing`, corrupting party `0` directly gives snapshot
   history length `1`, while activating party `1` and querying `.net` before corrupting party `0`
   gives snapshot history length `3` (`3 ≠ 1`, leaking cross-party and network activation counts).
2. Under `eraseInitCoinProto.toWriteOnceAdaptive .nonErasing`, activating party `1` and querying
   `.net` leaves party `0`'s full `CorruptionReport` strictly invariant (`history = none`,
   `tape = some []`, `initRecord = some { initState := some (decide (c = 0)), initCoins := ... }`
   surviving `onCorrupt`'s state erasure `current = none`), and under `.erasing` hides both
   `initRecord` and `tape`. -/
example (c : Fin 2) :
    let PA := eraseInitCoinProto.toAdaptive .nonErasing
    let RA := adaptiveRouter .adaptive PA 0 ∅
    let PWO := eraseInitCoinProto.toWriteOnceAdaptive .nonErasing
    let RWO := adaptiveRouter .adaptive PWO 0 ∅
    let PWOE := eraseInitCoinProto.toWriteOnceAdaptive .erasing
    let RWOE := adaptiveRouter .adaptive PWOE 0 ∅
    (Prod.fst <$> RA.runFrom (ProbOracleComp.query (Sum.inr (.corrupt 0))) (sepAdaptiveInitRS c) =
      pure (.corrupt (some { current := none, history := some [some (decide (c = 0))] }))) ∧
    (Prod.fst <$> RA.runFrom (progOtherAndNet >>= fun _ =>
          ProbOracleComp.query (Sum.inr (.corrupt 0))) (sepAdaptiveInitRS c) =
      pure (.corrupt (some
        { current := none
          history := some
            [some (decide (c = 0)), some (decide (c = 0)), some (decide (c = 0))] }))) ∧
    (Prod.fst <$> RWO.runFrom (ProbOracleComp.query (Sum.inr (.corrupt 0)))
        (sepWriteOnceInitRS .nonErasing 0 c) =
      Prod.fst <$> RWO.runFrom
        (progOtherAndNet >>= fun _ => ProbOracleComp.query (Sum.inr (.corrupt 0)))
        (sepWriteOnceInitRS .nonErasing 0 c)) ∧
    (Prod.fst <$> RWO.runFrom
        (progOtherAndNet >>= fun _ => ProbOracleComp.query (Sum.inr (.corrupt 0)))
        (sepWriteOnceInitRS .nonErasing 0 c) =
      pure (.corrupt (some
        { current :=
            { current := none
              initRecord := some { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] }
              tape := some [] }
          history := none }))) ∧
    (Prod.fst <$> RWOE.runFrom
        (progOtherAndNet >>= fun _ => ProbOracleComp.query (Sum.inr (.corrupt 0)))
        (sepWriteOnceInitRS .erasing 0 c) =
      pure (.corrupt (some
        { current := { current := none, initRecord := none, tape := none }
          history := none }))) := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hwo0 : Prod.fst <$> (adaptiveRouter .adaptive
        (eraseInitCoinProto.toWriteOnceAdaptive .nonErasing) 0 ∅).runFrom
        (ProbOracleComp.query (Sum.inr (.corrupt 0))) (sepWriteOnceInitRS .nonErasing 0 c) =
      pure (.corrupt (some
        { current :=
            { current := none
              initRecord := some { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] }
              tape := some [] }
          history := none })) := by
    rw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, eraseInitCoinProto, DistributedProtocol.toWriteOnceAdaptive,
      DistributedProtocol.withInitRecord, DistributedProtocol.toAdaptive,
      AdaptiveProtocol.withWriteOnce, AdaptiveProtocol.corruptionReport,
      sepWriteOnceInitRS, StateT.run]
    simp only [Finset.notMem_empty, reduceCtorEq, ↓reduceIte, Function.update_self, map_pure]
  have hwo1 := sepWriteOnce_progOtherAndNet .nonErasing c
  simp only [↓reduceIte] at hwo1
  have hwoe := sepWriteOnce_progOtherAndNet .erasing c
  simp only [reduceCtorEq, ↓reduceIte] at hwoe
  refine ⟨?_, ?_, hwo0.trans hwo1.symm, hwo1, hwoe⟩
  · rw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, eraseInitCoinProto, DistributedProtocol.toAdaptive,
      AdaptiveProtocol.corruptionReport, sepAdaptiveInitRS, StateT.run]
    simp only [Finset.notMem_empty, ↓reduceIte, Function.update_self, map_pure]
  · dsimp only [progOtherAndNet]
    simp only [bind_assoc, Machine.runFrom_bind, Machine.runFrom_query, pure_bind]
    dsimp only [adaptiveRouter, eraseInitCoinProto, DistributedProtocol.toAdaptive,
      DistributedProtocol.toMachine, AdaptiveProtocol.recordSnapshot,
      AdaptiveProtocol.corruptionReport, sepAdaptiveInitRS, StateT.run]
    simp only [Finset.notMem_empty, h10, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind,
      Function.update_self, map_pure]
    rfl

/-- Exercises the generic single-step, monotonicity, and isolation theorems of
`DistributedWriteOnce` on `eraseInitCoinProto`, including party `0`'s own coin-drawing activation
appending to `tapes 0` only and leaving `tapes 1` and `initRecord` untouched. -/
example (mem : PartyMemory) (κ : ℕ) (c : Fin 2)
    {out₀ : Option Bool}
    {s₁ : WriteOnceState (DistributedState 2 (InitLoggedState (Option Bool)) Bool)
      Bool Bool (Option Bool) 2}
    (hstep0 : (out₀, s₁) ∈ (Machine.closeEval
      ((((eraseInitCoinProto.toWriteOnceAdaptive mem).machine κ).handle (.inl (0, true))).run
        (sepWriteOnceInitRS mem κ c).inner)).support)
    {netR : Bool}
    {s₂ : WriteOnceState (DistributedState 2 (InitLoggedState (Option Bool)) Bool)
      Bool Bool (Option Bool) 2}
    (hnet : (netR, s₂) ∈ (Machine.closeEval
      ((((eraseInitCoinProto.toWriteOnceAdaptive mem).machine κ).handle (.inr ())).run s₁)).support)
    {u : Unit}
    {rs' : AdaptiveRouterState
      (WriteOnceState (DistributedState 2 (InitLoggedState (Option Bool)) Bool)
        Bool Bool (Option Bool) 2)
      (DistributedWriteOnceView Bool Bool (Option Bool)) 2}
    (hrun : (u, rs') ∈ (Machine.closeEval
      ((adaptiveRouter .adaptive (eraseInitCoinProto.toWriteOnceAdaptive mem) κ ∅).runFrom
        progOtherAndNet (sepWriteOnceInitRS mem κ c))).support) :
    ((sepWriteOnceInitRS mem κ c).inner.TapePrefix s₁ ∧
      (∃ r, s₁.tapes 0 = [r] ∧ r.input = true ∧ r.output = out₀ ∧
        r.postView = (s₁.inner.parties 0).state) ∧
      s₁.tapes 1 = [] ∧
      (s₁.inner.parties 0).initRecord =
        { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] }) ∧
    (s₂.tapes = s₁.tapes ∧ s₂.inner.parties = s₁.inner.parties) ∧
    ((sepWriteOnceInitRS mem κ c).inner.TapePrefix rs'.inner ∧
      (rs'.inner.inner.parties 0).initRecord =
        { initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] } ∧
      (0 : Fin 2) ∉ rs'.corrupted ∧
      rs'.inner.tapes 0 = [] ∧
      (eraseInitCoinProto.toWriteOnceAdaptive mem).corruptionReport κ 0 rs' =
        (eraseInitCoinProto.toWriteOnceAdaptive mem).corruptionReport κ 0
          (sepWriteOnceInitRS mem κ c)) := by
  have hi0 := eraseInitCoinProto.mem_support_toWriteOnceAdaptive_handle_input mem κ 0
    true (sepWriteOnceInitRS mem κ c).inner hstep0
  have hn := eraseInitCoinProto.mem_support_toWriteOnceAdaptive_handle_net mem κ () s₁ hnet
  have hm := eraseInitCoinProto.adaptiveRouter_toWriteOnceAdaptive_monotone
    .adaptive mem κ ∅ progOtherAndNet (sepWriteOnceInitRS mem κ c) hrun
  have hiso := eraseInitCoinProto.adaptiveRouter_toWriteOnceAdaptive_party_eq
    .adaptive mem κ ∅ 0 progOtherAndNet progOtherAndNet_queriesSatisfy
    (sepWriteOnceInitRS mem κ c)
    (by simp only [sepWriteOnceInitRS, Finset.notMem_empty, not_false_eq_true]) hrun
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := hi0.2.1
  have hrec0 : ((sepWriteOnceInitRS mem κ c).inner.inner.parties 0).initRecord =
      ({ initState := some (decide (c = 0)), initCoins := [⟨1, c⟩] } :
        PartyInitRecord (Option Bool)) := by
    simp only [sepWriteOnceInitRS, ↓reduceIte]
    rfl
  exact ⟨⟨hi0.1, ⟨r, hr1, hr2, hr3, hr4⟩,
      (hi0.2.2.1 1 (by decide)).1, (hi0.2.2.2 0).trans hrec0⟩,
    hn, ⟨hm.1, (hm.2.1 0).trans hrec0, hiso.1, hiso.2.2.1, hiso.2.2.2⟩⟩

/-! ### 4. Execution equivalence, static compatibility, and adaptive emulation bridges -/

example (mode : CorruptionMode) (mem : PartyMemory)
    (A_base : AdaptiveAdversary 2 MsgIn Bool Unit (Option Bool) (Option Bool) Unit Unit)
    (A_wo : AdaptiveAdversary 2 MsgIn Bool Unit (Option Bool)
      (DistributedWriteOnceView MsgIn Bool (Option Bool)) Unit Unit)
    (A_stat : ExecAdversary 2 MsgIn Bool Unit (Option Bool) Unit Unit)
    (A_mark : ExecAdversary 2 MsgIn Bool Unit Bool Unit Unit)
    (C : Finset (Fin 2)) (Z_a : AdaptiveEnvironment 2 MsgIn Bool Unit Unit)
    (Z_s : Environment 2 MsgIn Bool Unit Unit) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (P_msg.toWriteOnceAdaptive mem)
        (mapNetRAdversary projectDistributedWriteOnceNetR A_base) Z_a κ z =
      adaptiveExec mode (P_msg.toAdaptive .erasing) A_base Z_a κ z ∧
    adaptiveExec mode (P_msg.toWriteOnceAdaptive .nonErasing)
        (mapNetRAdversary dropDistributedWriteOnceNetR A_wo) Z_a κ z =
      adaptiveExec mode (P_msg.toWriteOnceAdaptive .erasing) A_wo Z_a κ z ∧
    adaptiveExec mode (P_msg.toWriteOnceAdaptive .erasing) A_wo Z_a κ z =
      adaptiveExec mode (P_msg.toAdaptive .erasing)
        (mapNetRAdversary liftDistributedWriteOnceErasingNetR A_wo) Z_a κ z ∧
    exec (P_corruptMark.toWriteOnceAdaptive mem).toStatic A_mark C Z_s κ z =
      exec (P_corruptMark.toAdaptive .erasing).toStatic A_mark C Z_s κ z ∧
    exec (P_corruptMark.toWriteOnceAdaptive mem).toStatic A_mark ∅ Z_s κ z =
      exec P_corruptMark.toProtocol A_mark ∅ Z_s κ z ∧
    exec (P_msg.toWriteOnceAdaptive mem).toStatic A_stat C Z_s κ z =
      exec P_msg.toProtocol A_stat C Z_s κ z ∧
    AdaptiveEmulatesWithin mode (P_msg.toWriteOnceAdaptive .erasing) (P_msg.toAdaptive .erasing)
      Polynomial.X (fun _ _ _ => 0) ∧
    AdaptiveEmulates mode (P_msg.toWriteOnceAdaptive .erasing) (P_msg.toAdaptive .erasing) ∧
    AdaptiveEmulatesWithin mode (P_msg.toAdaptive .erasing) (P_msg.toWriteOnceAdaptive .nonErasing)
      Polynomial.X (fun _ _ _ => 0) ∧
    AdaptiveEmulates mode (P_msg.toAdaptive .erasing) (P_msg.toWriteOnceAdaptive .nonErasing) ∧
    ((P_msg.toWriteOnceAdaptive mem).corruptionReport κ 0
        { inner :=
            { inner :=
                { parties := fun _ =>
                    { state := none, initRecord := { initState := none, initCoins := [] } }
                  net := none }
              tapes := fun _ => [] }
          corrupted := ∅, trace := fun _ => [] }).history = none ∧
    ((P_msg.toWriteOnceAdaptive .nonErasing).corruptionReport κ 0
        { inner :=
            { inner :=
                { parties := fun _ =>
                    { state := some true
                      initRecord := { initState := some true, initCoins := [] } }
                  net := none }
              tapes := fun _ => [] }
          corrupted := ∅, trace := fun _ => [] }).current =
      { current := some true
        initRecord := some { initState := some true, initCoins := [] }
        tape := some [] } :=
  ⟨adaptiveExec_toWriteOnceAdaptive_project mode P_msg mem A_base Z_a κ z,
   adaptiveExec_toWriteOnceAdaptive_erasing mode P_msg A_wo Z_a κ z,
   adaptiveExec_toWriteOnceAdaptive_erasing_eq mode P_msg A_wo Z_a κ z,
   P_corruptMark.exec_toWriteOnceAdaptive_toStatic mem A_mark C Z_s κ z,
   P_corruptMark.exec_toWriteOnceAdaptive_toStatic_of_onCorrupt_eq mem A_mark ∅ Z_s κ z
     (fun _ hi _ => absurd hi (Finset.notMem_empty _)),
   P_msg.exec_toWriteOnceAdaptive_toStatic_of_onCorrupt_eq mem A_stat C Z_s κ z
     (fun _ _ _ => rfl),
   AdaptiveEmulatesWithin.toWriteOnceAdaptive_erasing_iff.mpr
     (AdaptiveEmulatesWithin.refl mode (P_msg.toAdaptive .erasing)),
   AdaptiveEmulates.toWriteOnceAdaptive_erasing_iff.mpr
     (AdaptiveEmulates.refl mode (P_msg.toAdaptive .erasing)),
   AdaptiveEmulatesWithin.of_distributedWriteOnce
     (AdaptiveEmulatesWithin.refl mode (P_msg.toWriteOnceAdaptive .nonErasing)),
   AdaptiveEmulates.of_distributedWriteOnce
     (AdaptiveEmulates.refl mode (P_msg.toWriteOnceAdaptive .nonErasing)),
   P_msg.toWriteOnceAdaptive_corruptionReport_history mem κ 0 _,
   (P_msg.toWriteOnceAdaptive_corruptionReport_current .nonErasing κ 0 _).trans
     (by simp only [↓reduceIte])⟩

end CslibFrontierTests.Crypto.UCDistributedWriteOnce
