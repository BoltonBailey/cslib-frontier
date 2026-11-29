/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Adaptive

/-!
# Tests for adaptive corruptions in the UC execution

Exercises `CslibFrontier.Crypto.Protocols.UC.Adaptive` on a concrete two-party coin-flipping
protocol `P_coin`, ideal functionality `F_coin` (`F_coin_toStatic_eq`), and corruption-tracking
`F_corrTrack`:

* Router unit tests checking `.static` vs `.adaptive`, `.nonErasing` vs `.erasing`, and `.status`.
* Concrete `corruptAdv` witness (`PolyBounded`, `.status` reports `{0, 1}` in `.adaptive` mode),
  a reply-dependent adaptive corruption witness (`replyCorruptAdv`, `replyCorrupt_adaptiveExec`)
  that corrupts party `0` or party `1` depending on the polled coin and checks `.status` and the
  reported state, and a `.corrupt` branch check for `adaptiveExec_static_eq_adaptive_of_noCorrupt`
  (`corruptPre_static_eq_adaptive`).
* Static embedding checks (`static_embedding_check`, `staticCheckEnv_toAdaptive_polyBounded`,
  `static_adaptive_embedding_check`) via `AdaptiveAdversary.ofStatic` and `Environment.toAdaptive`.
* Ideal-functionality corruption tracking (`P_corrTrack_toStatic_eq`, `F_corrTrack_midRun_corrupt`).
-/

namespace CslibFrontierTests.Crypto.UCAdaptive

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open OracleComp (sumHandler)
open scoped NNReal

/-! ### Concrete two-party coin protocol and functionality -/

/-- Party inputs for the two-party coin protocol. -/
inductive CoinIn : Type
  | go
  | erase
  | poll
  deriving DecidableEq

/-- State of the two-party coin protocol and functionality. -/
structure CoinState where
  party0 : Option Bool
  delivered1 : Option Bool
  deriving DecidableEq

/-- Concrete two-party coin-flipping protocol with configurable memory (`erasing` vs `nonErasing`).
Party `0` samples a uniform bit on `.go` and erases its local view on `.erase`; party `1` reads the
delivered bit on `.poll`. -/
def P_coin (mem : PartyMemory) : AdaptiveProtocol 2 CoinIn Bool Unit Unit (Option Bool) where
  machine _ := {
    State := CoinState
    init := pure { party0 := none, delivered1 := none }
    handle
      | .inl (i, .go) => fun s =>
          if i.val = 0 ∧ s.party0.isNone && s.delivered1.isNone then do
            let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
            let b := decide (c = 0)
            pure (none, { party0 := some b, delivered1 := some b })
          else pure (none, s)
      | .inl (i, .erase) => fun s =>
          pure (none, if i.val = 0 then { s with party0 := none } else s)
      | .inl (i, .poll) => fun s =>
          pure (if i.val = 1 then s.delivered1 else none, s)
      | .inr () => fun s => pure ((), s) }
  view _ i s := if i.val = 0 then s.party0 else s.delivered1
  onCorrupt _ _ s := s
  memory := mem

/-- Ideal coin-flipping functionality matching `P_coin`. -/
@[reducible] def F_coin : IdealFunctionality 2 CoinIn Bool Unit Unit where
  State := CoinState
  init _ _ := pure { party0 := none, delivered1 := none }
  onInput
    | i, .go => fun s =>
        if i.val = 0 ∧ s.party0.isNone && s.delivered1.isNone then do
          let c ← ProbComp.unifFin 1
          let b := decide (c = 0)
          pure (none, { party0 := some b, delivered1 := some b })
        else pure (none, s)
    | i, .erase => fun s =>
        pure (none, if i.val = 0 then { s with party0 := none } else s)
    | i, .poll => fun s =>
        pure (if i.val = 1 then s.delivered1 else none, s)
  onBackdoor _ s := pure ((), s)

/-- Local state-leakage view map `reveal` for `F_coin`: party `0` exposes `party0` until `.erase`,
and party `1` exposes its delivered output `delivered1`. -/
def coinReveal (_ : ℕ) (s : F_coin.State) (i : Fin 2) : Option Bool :=
  if i.val = 0 then s.party0 else s.delivered1

theorem F_coin_toStatic_eq :
    (F_coin.toAdaptive coinReveal).toStatic = F_coin.toProtocol :=
  F_coin.toStatic_toAdaptive_of_initIndep _ fun _ _ => rfl

/-! ### Router unit tests on explicit states -/

private def coinInitRS (C₀ : Finset (Fin 2)) :
    AdaptiveRouterState CoinState (Option Bool) 2 :=
  { inner := { party0 := none, delivered1 := none }
    corrupted := C₀
    trace := fun _ => [none] }

private theorem router_static_ignores_corrupt_one :
    ((adaptiveRouter .static (P_coin .erasing) 0 {0}).handle (.inr (.corrupt 1))).run
        (coinInitRS {0}) = pure (.corrupt none, coinInitRS {0}) := rfl

private theorem router_static_reports_corrupt_zero :
    ((adaptiveRouter .static (P_coin .erasing) 0 {0}).handle (.inr (.corrupt 0))).run
        (coinInitRS {0}) =
      pure (.corrupt (some { current := none, history := none }), coinInitRS {0}) := rfl

private theorem router_adaptive_corrupts_one_mid_run (b : Bool) :
    let sMid : AdaptiveRouterState CoinState (Option Bool) 2 :=
      ⟨{ party0 := some b, delivered1 := some b }, ∅, fun _ => [none, some b]⟩
    ((adaptiveRouter .adaptive (P_coin .erasing) 0 ∅).handle (.inr (.corrupt 1))).run sMid =
      pure (.corrupt (some { current := some b, history := none }),
        { sMid with corrupted := {1} }) := by
  intro sMid; simp [adaptiveRouter, P_coin, AdaptiveProtocol.corruptionReport, StateT.run, sMid]

private theorem router_nonErasing_vs_erasing_trace (b : Bool) :
    let sGo := (P_coin .nonErasing).recordSnapshot 0 { party0 := some b, delivered1 := some b }
      ∅ (fun _ => [none])
    let sEraseNon := (P_coin .nonErasing).recordSnapshot 0 { party0 := none, delivered1 := some b }
      ∅ sGo.trace
    let sEraseEr := (P_coin .erasing).recordSnapshot 0 { party0 := none, delivered1 := some b }
      ∅ sGo.trace
    (P_coin .nonErasing).corruptionReport 0 0 sEraseNon =
        { current := none, history := some [none, some b, none] } ∧
      (P_coin .erasing).corruptionReport 0 0 sEraseEr =
        { current := none, history := none } := by
  intro sGo sEraseNon sEraseEr
  simp [AdaptiveProtocol.corruptionReport, AdaptiveProtocol.recordSnapshot, P_coin, sEraseNon,
    sEraseEr, sGo]

private theorem router_status_returns_corrupted :
    ((adaptiveRouter .adaptive (P_coin .erasing) 0 ∅).handle (.inl .status)).run
        (coinInitRS {0}) =
      pure (({0} : Finset (Fin 2)), coinInitRS {0}) := by
  simp [adaptiveRouter, StateT.run]; rfl

/-! ### Concrete adversary and status check -/

/-- A concrete adaptive adversary that initially corrupts party `1` and forwards `.corrupt` queries
to `adaptiveRouter`. -/
def corruptAdv :
    AdaptiveAdversary 2 CoinIn Bool Unit Unit (Option Bool)
      (Fin 2) (AdaptiveNetR Bool Unit (Option Bool)) where
  initial _ := {1}
  machine _ := {
    State := Unit
    init := pure ()
    handle i _ := do
      let r ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 2 CoinIn Unit) (AdaptiveNetR Bool Unit (Option Bool)))
        (.corrupt i)
      pure (r, ()) }

theorem corruptAdv_polyBounded : corruptAdv.PolyBounded 1 := fun κ => by
  refine ⟨?_, fun i _ => ?_⟩
  · change (pure () : ProbComp Unit).IsQueryBounded (Polynomial.eval κ 1)
    simp only [Polynomial.eval_one]
    exact OracleComp.IsCostBounded.pure _ 1
  · simp only [Polynomial.eval_one, corruptAdv, StateT.run]
    exact OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Environment that instructs `corruptAdv` to corrupt `0` and checks `.status = {0, 1}`. -/
def corruptCheckEnv :
    AdaptiveEnvironment 2 CoinIn Bool (Fin 2) (AdaptiveNetR Bool Unit (Option Bool)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool (Fin 2) (AdaptiveNetR Bool Unit (Option Bool)))
      (.inr 0)
    let C : Finset (Fin 2) ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool (Fin 2) (AdaptiveNetR Bool Unit (Option Bool)))
      (.inl .status)
    pure (decide (C = ({0, 1} : Finset (Fin 2))))

private theorem corruptCheckEnv_eval_eq (mode : CorruptionMode) (κ : ℕ) (z : List Bool)
    (C' : Finset (Fin 2)) (rep : Option (CorruptionReport (Option Bool)))
    (hcor : ((adaptiveRouter mode (P_coin .erasing) κ {1}).handle (.inr (.corrupt 0))).run
        ⟨{ party0 := none, delivered1 := none }, {1}, fun _ => [none]⟩ =
      pure (.corrupt rep, ⟨{ party0 := none, delivered1 := none }, C', fun _ => [none]⟩)) :
    (adaptiveExec mode (P_coin .erasing) corruptAdv corruptCheckEnv κ z).eval
      (decide (C' = ({0, 1} : Finset (Fin 2)))) = 1 := by
  let A := liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
    (corruptAdv.machine κ)
  let M := adaptiveRouter mode (P_coin .erasing) κ (corruptAdv.initial κ)
  let sInit : AdaptiveRouterState CoinState (Option Bool) 2 :=
    ⟨{ party0 := none, delivered1 := none }, {1}, fun _ => [none]⟩
  have hMinit : M.init = pure sInit := by
    simp only [M, sInit, adaptiveRouter, P_coin, AdaptiveProtocol.applyInitialCorruptions,
      corruptAdv, pure_bind]
    congr 1; congr 1; funext i; fin_cases i <;> rfl
  have hrunA : A.runFrom (corruptCheckEnv κ z) () =
      ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (.inr (.corrupt 0)) >>= fun _ =>
      ProbOracleComp.query (.inl .status) >>= fun (C : Finset (Fin 2)) =>
      pure (decide (C = ({0, 1} : Finset (Fin 2))), ()) := by
    dsimp only [corruptCheckEnv]
    erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A), StateT.run_lift]
    dsimp only [A, liftAdaptiveAdversary, corruptAdv]; simp only [bind_assoc, pure_bind]
    exact bind_congr fun _ => by
      erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A)]
      simp only [Machine.runFrom_pure]; rfl
  rw [adaptiveExec, Machine.run]
  change (Machine.closeProgram do
    let s ← ProbOracleComp.sample (A.comp M).init
    Prod.fst <$> (A.comp M).runFrom (corruptCheckEnv κ z) s).eval
      (decide (C' = ({0, 1} : Finset (Fin 2)))) = 1
  rw [Machine.comp_init]
  erw [hMinit, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_comp (A := A) (P := M), hrunA,
    Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M), map_bind, hcor, map_pure]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure]

theorem corruptAdv_adaptiveExec_status (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (P_coin .erasing) corruptAdv corruptCheckEnv κ z).eval true = 1 := by
  have h := corruptCheckEnv_eval_eq .adaptive κ z {0, 1}
    (some { current := none, history := none }) <| by
    have hnot : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [adaptiveRouter, StateT.run, P_coin, hnot, ↓reduceIte,
      AdaptiveProtocol.corruptionReport]; rfl
  simpa using h

/-! ### Reply-dependent adaptive corruption witness -/

/-- Adaptive adversary with empty initial corruptions that chooses which party to corrupt based on
a coin reply supplied by the environment: `true` corrupts party `0`, while `false` corrupts party
`1`. -/
def replyCorruptAdv :
    AdaptiveAdversary 2 CoinIn Bool Unit Unit (Option Bool)
      Bool (AdaptiveNetR Bool Unit (Option Bool)) where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle b _ := do
      let r ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 2 CoinIn Unit) (AdaptiveNetR Bool Unit (Option Bool)))
        (.corrupt (if b then 0 else 1))
      pure (r, ()) }

/-- Environment that triggers `(0, .go)` to sample a coin, erases party `0`'s view via
`(0, .erase)`, reads the coin via `(1, .poll)`, rejects a dropped `none` reply with `false`, and
on `some b` forwards `b` to `replyCorruptAdv` so it adaptively corrupts party `0` (on `true`) or
party `1` (on `false`), queries `.status`, and evaluates `check`. -/
def replyCorruptEnv
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool) :
    AdaptiveEnvironment 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)))
      (.inl (.party 0 .go))
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)))
      (.inl (.party 0 .erase))
    let polled ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)))
      (.inl (.party 1 .poll))
    match polled with
    | none => pure false
    | some b =>
      let rep ← ProbOracleComp.query
        (spec := adaptiveExecSpec 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)))
        (.inr b)
      let C ← ProbOracleComp.query
        (spec := adaptiveExecSpec 2 CoinIn Bool Bool (AdaptiveNetR Bool Unit (Option Bool)))
        (.inl .status)
      pure (check b rep C)

private def replyCorruptTail
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool) (κ : ℕ) :
    ProbOracleComp (adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
      (Bool × (liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
        (replyCorruptAdv.machine κ)).State) :=
  ProbOracleComp.query
      (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
      (.inl (.party 0 .erase)) >>= fun _ =>
  ProbOracleComp.query
      (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
      (.inl (.party 1 .poll)) >>= fun (polled : Option Bool) =>
  match polled with
  | none => pure (false, ())
  | some b =>
    ProbOracleComp.query
        (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
        (.inr (.corrupt (if b then 0 else 1))) >>=
      fun (rep : AdaptiveNetR Bool Unit (Option Bool)) =>
    ProbOracleComp.query
        (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
        (.inl .status) >>= fun (C : Finset (Fin 2)) =>
    pure (check b rep C, ())

private theorem replyCorrupt_runA
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool)
    (κ : ℕ) (z : List Bool) :
    (liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
        (replyCorruptAdv.machine κ)).runFrom (replyCorruptEnv check κ z) () =
      ProbOracleComp.query
        (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
        (.inl (.party 0 .go)) >>= fun _ => replyCorruptTail check κ := by
  let A := liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
    (replyCorruptAdv.machine κ)
  let sA : A.State := ()
  have hA_inl (q : AdaptivePartyQ 2 CoinIn)
      (k : adaptivePartySpec 2 CoinIn Bool q →
        ProbOracleComp (adaptiveExecSpec 2 CoinIn Bool Bool
          (AdaptiveNetR Bool Unit (Option Bool))) Bool) :
      A.runFrom (ProbOracleComp.query
          (spec := adaptiveExecSpec 2 CoinIn Bool Bool
            (AdaptiveNetR Bool Unit (Option Bool))) (.inl q) >>= k) sA =
        ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool)) (.inl q) >>=
          fun r => A.runFrom (k r) sA := by
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    have hstep : (A.handle (.inl q)).run sA =
        (fun r => (r, sA)) <$> ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool)) (.inl q) := by
      dsimp only [A, sA, liftAdaptiveAdversary, Machine.liftRight, replyCorruptAdv, StateT.lift,
        StateT.run]
      simp only [bind_pure_comp]
    rw [hstep, bind_map_left]
  have hA_inr (b : Bool)
      (k : AdaptiveNetR Bool Unit (Option Bool) →
        ProbOracleComp (adaptiveExecSpec 2 CoinIn Bool Bool
          (AdaptiveNetR Bool Unit (Option Bool))) Bool) :
      A.runFrom (ProbOracleComp.query
          (spec := adaptiveExecSpec 2 CoinIn Bool Bool
            (AdaptiveNetR Bool Unit (Option Bool))) (.inr b) >>= k) sA =
        ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (.inr (.corrupt (if b then 0 else 1))) >>= fun r => A.runFrom (k r) sA := by
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    have hstep : (A.handle (.inr b)).run sA =
        (fun r => (r, sA)) <$> ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (.inr (.corrupt (if b then 0 else 1))) := by
      dsimp only [A, sA, liftAdaptiveAdversary, Machine.liftRight, replyCorruptAdv, liftAdaptiveNet,
        Machine.liftRightProgram, StateT.run]
      simp only [bind_pure_comp, OracleComp.interpret_map]
      rfl
    rw [hstep, bind_map_left]
  dsimp only [replyCorruptEnv, replyCorruptTail]
  rw [hA_inl]
  refine bind_congr fun _ => ?_
  rw [hA_inl]
  refine bind_congr fun _ => ?_
  rw [hA_inl]
  refine bind_congr fun polled => ?_
  cases polled with
  | none => exact Machine.runFrom_pure _ _ _
  | some b =>
    rw [hA_inr]
    refine bind_congr fun rep => ?_
    rw [hA_inl]
    exact bind_congr fun _ => Machine.runFrom_pure _ _ _

private def replyCorruptMidState (κ : ℕ) (b : Bool) (tr : Fin 2 → List (Option Bool)) :
    (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).State :=
  ⟨{ party0 := some b, delivered1 := some b }, ∅, tr⟩

private theorem replyCorrupt_tail
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool)
    (κ : ℕ) (b : Bool) (tr : Fin 2 → List (Option Bool)) :
    Prod.fst <$> (Equiv.prodAssoc Bool
        (liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
          (replyCorruptAdv.machine κ)).State
        (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).State <$>
      (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).runFrom
        (replyCorruptTail check κ) (replyCorruptMidState κ b tr)) =
      pure (check b (.corrupt (some { current := if b then none else some false, history := none }))
        (if b then {0} else {1})) := by
  let A := liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
    (replyCorruptAdv.machine κ)
  let sA : A.State := ()
  let M := adaptiveRouter .adaptive (P_coin .erasing) κ ∅
  let sM (st : CoinState) (C : Finset (Fin 2)) (tr : Fin 2 → List (Option Bool)) : M.State :=
    ⟨st, C, tr⟩
  have hM_step {q : AdaptivePartyQ 2 CoinIn ⊕ AdaptiveNetQ 2 CoinIn Unit}
      {r : adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool) q} {s s' : M.State}
      (h : (M.handle q).run s = pure (r, s'))
      (k : adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool) q →
        ProbOracleComp (adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (Bool × A.State)) :
      M.runFrom (ProbOracleComp.query q >>= k) s = M.runFrom (k r) s' :=
    (Machine.runFrom_bind M _ _ s).trans <|
      (congrArg (· >>= fun x => M.runFrom (k x.1) x.2)
        ((Machine.runFrom_query M q s).trans h)).trans (pure_bind _ _)
  have hM_erase (b : Bool) (tr : Fin 2 → List (Option Bool)) :
      (M.handle (.inl (.party 0 .erase))).run
          (sM { party0 := some b, delivered1 := some b } ∅ tr) =
        pure ((none : Option Bool), sM { party0 := none, delivered1 := some b } ∅
          (fun j => tr j ++ [if j.val = 0 then none else some b])) := by
    simp only [M, sM, adaptiveRouter, P_coin, StateT.run, Finset.notMem_empty, ↓reduceIte,
      Fin.val_zero, pure_bind, AdaptiveProtocol.recordSnapshot]
    rfl
  have hM_poll (b : Bool) (tr : Fin 2 → List (Option Bool)) :
      (M.handle (.inl (.party 1 .poll))).run
          (sM { party0 := none, delivered1 := some b } ∅ tr) =
        pure ((some b : Option Bool), sM { party0 := none, delivered1 := some b } ∅
          (fun j => tr j ++ [if j.val = 0 then none else some b])) := by
    simp only [M, sM, adaptiveRouter, P_coin, StateT.run, Finset.notMem_empty, ↓reduceIte,
      Fin.val_one, pure_bind, AdaptiveProtocol.recordSnapshot]
    rfl
  have hM_corrupt0 (b : Bool) (tr : Fin 2 → List (Option Bool)) :
      (M.handle (.inr (.corrupt 0))).run
          (sM { party0 := none, delivered1 := some b } ∅ tr) =
        pure ((.corrupt (some { current := none, history := none }) :
            AdaptiveNetR Bool Unit (Option Bool)),
          sM { party0 := none, delivered1 := some b } {0} tr) := by
    simp only [M, sM, adaptiveRouter, P_coin, StateT.run, Finset.notMem_empty, ↓reduceIte,
      AdaptiveProtocol.corruptionReport, Fin.val_zero]
    rfl
  have hM_corrupt1 (b : Bool) (tr : Fin 2 → List (Option Bool)) :
      (M.handle (.inr (.corrupt 1))).run
          (sM { party0 := none, delivered1 := some b } ∅ tr) =
        pure ((.corrupt (some { current := some b, history := none }) :
            AdaptiveNetR Bool Unit (Option Bool)),
          sM { party0 := none, delivered1 := some b } {1} tr) := by
    simp only [M, sM, adaptiveRouter, P_coin, StateT.run, Finset.notMem_empty, ↓reduceIte,
      AdaptiveProtocol.corruptionReport, Fin.val_one, Nat.one_ne_zero]
    rfl
  have hM_status (st : CoinState) (C : Finset (Fin 2)) (tr : Fin 2 → List (Option Bool)) :
      (M.handle (.inl .status)).run (sM st C tr) = pure (C, sM st C tr) := rfl
  cases b
  · dsimp only [replyCorruptMidState]
    have hrun : M.runFrom (replyCorruptTail check κ)
        (sM { party0 := some false, delivered1 := some false } ∅ tr) =
        pure ((check false (.corrupt (some { current := some false, history := none })) {1}, sA),
          sM { party0 := none, delivered1 := some false } {1}
            (fun j => (tr j ++ [if j.val = 0 then none else some false]) ++
              [if j.val = 0 then none else some false])) :=
      (hM_step (hM_erase false tr) _).trans <|
        (hM_step (hM_poll false _) _).trans <|
        (hM_step (hM_corrupt1 false _) _).trans <|
        (hM_step (hM_status _ _ _) _).trans <|
        Machine.runFrom_pure _ _ _
    rw [hrun]
    simp only [map_pure, Equiv.prodAssoc_apply, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [replyCorruptMidState]
    have hrun : M.runFrom (replyCorruptTail check κ)
        (sM { party0 := some true, delivered1 := some true } ∅ tr) =
        pure ((check true (.corrupt (some { current := none, history := none })) {0}, sA),
          sM { party0 := none, delivered1 := some true } {0}
            (fun j => (tr j ++ [if j.val = 0 then none else some true]) ++
              [if j.val = 0 then none else some true])) :=
      (hM_step (hM_erase true tr) _).trans <|
        (hM_step (hM_poll true _) _).trans <|
        (hM_step (hM_corrupt0 true _) _).trans <|
        (hM_step (hM_status _ _ _) _).trans <|
        Machine.runFrom_pure _ _ _
    rw [hrun]
    simp only [map_pure, Equiv.prodAssoc_apply, ↓reduceIte]

private def replyCorruptInitState (κ : ℕ) :
    (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).State :=
  ⟨{ party0 := none, delivered1 := none }, ∅, fun _ => [none]⟩

private theorem replyCorrupt_Minit (κ : ℕ) :
    (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).init = pure (replyCorruptInitState κ) := by
  have hfold : ∀ s : CoinState,
      List.foldl (fun acc (_ : Fin 2) => acc) s (List.finRange 2) = s := fun _ => rfl
  simp only [replyCorruptInitState, adaptiveRouter, P_coin,
    AdaptiveProtocol.applyInitialCorruptions, Finset.notMem_empty, ↓reduceIte, hfold, pure_bind]
  congr 1; congr 1; funext i; fin_cases i <;> rfl

private theorem replyCorrupt_Mgo
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool) (κ : ℕ) :
    (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).runFrom
        (ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (.inl (.party 0 .go)) >>= fun _ => replyCorruptTail check κ)
        (replyCorruptInitState κ) =
      ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun c =>
        (adaptiveRouter .adaptive (P_coin .erasing) κ ∅).runFrom (replyCorruptTail check κ)
          (replyCorruptMidState κ (decide (c = 0)) (fun _ => [none, some (decide (c = 0))])) := by
  let M := adaptiveRouter .adaptive (P_coin .erasing) κ ∅
  rw [Machine.runFrom_bind, Machine.runFrom_query]
  have hstep : (M.handle (.inl (.party 0 .go))).run (replyCorruptInitState κ) =
      (fun c : Fin 2 =>
        ((none : Option Bool),
          replyCorruptMidState κ (decide (c = 0)) (fun _ => [none, some (decide (c = 0))]))) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
    simp only [M, replyCorruptInitState, replyCorruptMidState, adaptiveRouter, P_coin, StateT.run,
      Finset.notMem_empty, ↓reduceIte, Fin.val_zero, Option.isNone_none, Bool.and_self, and_self,
      bind_pure_comp, Functor.map_map, AdaptiveProtocol.recordSnapshot, ite_self]
    rfl
  exact (congrArg (· >>= fun x => M.runFrom (replyCorruptTail check κ) x.2) hstep).trans
    (bind_map_left _ _ _)

private theorem replyCorruptEnv_eq
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool)
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive (P_coin .erasing) replyCorruptAdv (replyCorruptEnv check) κ z =
      (ProbComp.unifFin 1 >>= fun c =>
        pure (check (decide (c = 0))
          (.corrupt (some ⟨if decide (c = 0) then none else some false, none⟩))
          (if decide (c = 0) then {0} else {1}))) := by
  let A := liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool)
    (replyCorruptAdv.machine κ)
  let sA : A.State := ()
  let M := adaptiveRouter .adaptive (P_coin .erasing) κ ∅
  rw [adaptiveExec, Machine.run]
  change Machine.closeProgram (do
    let s ← ProbOracleComp.sample (A.comp M).init
    Prod.fst <$> (A.comp M).runFrom (replyCorruptEnv check κ z) s) = _
  let sAM : (A.comp M).State := (sA, replyCorruptInitState κ)
  have hinit : (A.comp M).init = pure sAM := by
    rw [Machine.comp_init, replyCorrupt_Minit κ]
    have hinitA : A.init = pure sA := rfl
    rw [hinitA]
    simp only [pure_bind]
    rfl
  rw [hinit, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [sAM]
  rw [Machine.runFrom_comp, replyCorrupt_runA check κ z, replyCorrupt_Mgo check κ, map_bind]
  change Machine.closeProgram ((Prod.fst : Bool × A.State × M.State → Bool) <$> _) = _
  rw [map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample]
  refine bind_congr fun c => ?_
  rw [replyCorrupt_tail check κ (decide (c = 0)) _, Machine.closeProgram_pure]

private theorem replyCorruptEnv_eval
    (check : Bool → AdaptiveNetR Bool Unit (Option Bool) → Finset (Fin 2) → Bool)
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (P_coin .erasing) replyCorruptAdv (replyCorruptEnv check) κ z).eval
        true =
      (if check true (.corrupt (some { current := none, history := none })) {0} then 1 else 0) *
          (1 / 2) +
        (if check false (.corrupt (some { current := some false, history := none })) {1}
          then 1 else 0) * (1 / 2) := by
  rw [replyCorruptEnv_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [decide_true, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, decide_false,
    PMF.pure_apply, Probability.PMF.uniformOfFintype_apply, ↓reduceIte, Bool.false_eq_true,
    Fintype.card_fin, one_div]
  cases check true (.corrupt (some { current := none, history := none })) {0} <;>
    cases check false (.corrupt (some { current := some false, history := none })) {1} <;>
    simp

/-- In `.adaptive` mode, `replyCorruptAdv` corrupts party `0` (reporting erased view `none` and
status `{0}`) when the polled coin is `true`, and party `1` (reporting retained view `some false`
and status `{1}`) when the polled coin is `false`. Both branches occur with probability `1 / 2`,
and the joint status-and-report check succeeds with probability `1`. -/
theorem replyCorrupt_adaptiveExec (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (P_coin .erasing) replyCorruptAdv
        (replyCorruptEnv fun b rep C =>
          if b then
            decide (C = ({0} : Finset (Fin 2)) ∧
              rep = .corrupt (some { current := none, history := none }))
          else
            decide (C = ({1} : Finset (Fin 2)) ∧
              rep = .corrupt (some { current := some false, history := none })))
        κ z).eval true = 1 ∧
      (adaptiveExec .adaptive (P_coin .erasing) replyCorruptAdv
        (replyCorruptEnv fun _ rep C =>
          decide (C = ({0} : Finset (Fin 2)) ∧
            rep = .corrupt (some { current := none, history := none })))
        κ z).eval true = 1 / 2 ∧
      (adaptiveExec .adaptive (P_coin .erasing) replyCorruptAdv
        (replyCorruptEnv fun _ rep C =>
          decide (C = ({1} : Finset (Fin 2)) ∧
            rep = .corrupt (some { current := some false, history := none })))
        κ z).eval true = 1 / 2 := by
  have hne : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [replyCorruptEnv_eval]
    simp only [and_self, decide_true, Bool.false_eq_true, ↓reduceIte, one_mul, ENNReal.add_halves]
  · rw [replyCorruptEnv_eval]
    simp only [and_self, decide_true, ↓reduceIte, one_mul, hne.symm, false_and, decide_false,
      Bool.false_eq_true, zero_mul, add_zero]
  · rw [replyCorruptEnv_eval]
    simp only [and_self, decide_true, ↓reduceIte, one_mul, hne, false_and, decide_false,
      Bool.false_eq_true, zero_mul, zero_add]

/-- Adversary that initially corrupts `{1}` and sends only `.corrupt 1` (`NoNewCorrupt`). -/
def corruptPreAdv :
    AdaptiveAdversary 2 CoinIn Bool Unit Unit (Option Bool)
      Unit (AdaptiveNetR Bool Unit (Option Bool)) where
  initial _ := {1}
  machine _ := {
    State := Unit
    init := pure ()
    handle _ _ := do
      let r ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 2 CoinIn Unit) (AdaptiveNetR Bool Unit (Option Bool)))
        (.corrupt 1)
      pure (r, ()) }

/-- Environment querying `corruptPreAdv` and checking that `.corrupt 1` returns `some _`. -/
def corruptPreEnv :
    AdaptiveEnvironment 2 CoinIn Bool Unit (AdaptiveNetR Bool Unit (Option Bool)) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 CoinIn Bool Unit (AdaptiveNetR Bool Unit (Option Bool)))
      (.inr ())
    pure (match r with | .corrupt (some rep) => rep.current == none | _ => false)

theorem corruptPre_static_eq_adaptive (κ : ℕ) (z : List Bool) :
    adaptiveExec .static (P_coin .erasing) corruptPreAdv corruptPreEnv κ z =
      adaptiveExec .adaptive (P_coin .erasing) corruptPreAdv corruptPreEnv κ z ∧
      (adaptiveExec .adaptive (P_coin .erasing) corruptPreAdv corruptPreEnv κ z).eval true = 1 := by
  have hno : corruptPreAdv.NoNewCorrupt := fun _ _ _ => by
    dsimp only [corruptPreAdv, StateT.run]
    exact .bind (.query (by decide)) fun _ => .pure _
  refine ⟨adaptiveExec_static_eq_adaptive_of_noCorrupt _ _ hno _ κ z, ?_⟩
  let A := liftAdaptiveAdversary (n := 2) (In := CoinIn) (Out := Bool) (corruptPreAdv.machine κ)
  let M := adaptiveRouter .adaptive (P_coin .erasing) κ (corruptPreAdv.initial κ)
  let sInit : AdaptiveRouterState CoinState (Option Bool) 2 :=
    ⟨{ party0 := none, delivered1 := none }, {1}, fun _ => [none]⟩
  have hMinit : M.init = pure sInit := by
    simp only [M, sInit, adaptiveRouter, P_coin, AdaptiveProtocol.applyInitialCorruptions,
      corruptPreAdv, pure_bind]
    congr 1; congr 1; funext i; fin_cases i <;> rfl
  have hrunA : A.runFrom (corruptPreEnv κ z) () =
      ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 CoinIn Bool Unit Unit (Option Bool))
          (.inr (.corrupt 1)) >>= fun r =>
      pure (match r with | .corrupt (some rep) => rep.current == none | _ => false, ()) := by
    dsimp only [corruptPreEnv]
    erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A)]
    dsimp only [A, liftAdaptiveAdversary, Machine.liftRight, corruptPreAdv, liftAdaptiveNet,
      Machine.liftRightProgram, StateT.run]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, bind_assoc, pure_bind]
    exact bind_congr fun _ => by erw [Machine.runFrom_pure (M := A)]; rfl
  have hmem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hcor : (M.handle (.inr (.corrupt 1))).run sInit =
      pure (.corrupt (some { current := none, history := none }), sInit) := by
    simp only [M, sInit, adaptiveRouter, StateT.run, hmem, ↓reduceIte,
      AdaptiveProtocol.corruptionReport]
    rfl
  rw [adaptiveExec, Machine.run]
  change (Machine.closeProgram (ProbOracleComp.sample (A.comp M).init >>= fun s =>
    Prod.fst <$> (A.comp M).runFrom (corruptPreEnv κ z) s)).eval true = 1
  rw [Machine.comp_init]
  erw [hMinit, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_comp (A := A) (P := M), hrunA,
    Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M), map_bind, hcor, pure_bind,
    Machine.runFrom_pure (M := M), map_pure, Equiv.prodAssoc_apply]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure]

/-! ### Static embedding check on `n = 2` with `C = {1}` -/

/-- A fixed static adversary for `n = 2` that polls corrupted party `1`. -/
def staticPollOneAdv : ExecAdversary 2 CoinIn Bool Unit Unit Unit (Option Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ _ := do
      let out ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 CoinIn Unit) (RoutedNetR Bool Unit))
        (.inl (1, .poll))
      let res := match out with
        | .inl o => o
        | .inr () => none
      pure (res, ()) }

/-- Environment for the static embedding check: activates honest `(0, .go)`, asks the adversary to
poll `(1, .poll)`, and outputs `decide (res = some true)`. -/
def staticCheckEnv : Environment 2 CoinIn Bool Unit (Option Bool) := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 CoinIn Bool Unit (Option Bool)) (.inl (0, .go))
  let res ← ProbOracleComp.query (spec := execSpec 2 CoinIn Bool Unit (Option Bool)) (.inr ())
  pure (decide (res = some true))

theorem static_embedding_check (κ : ℕ) (z : List Bool) :
    adaptiveExec .static (P_coin .erasing)
        (AdaptiveAdversary.ofStatic staticPollOneAdv (fun _ => {1}))
        staticCheckEnv.toAdaptive κ z =
      exec (P_coin .erasing).toStatic staticPollOneAdv {1} staticCheckEnv κ z ∧
      (adaptiveExec .static (P_coin .erasing)
          (AdaptiveAdversary.ofStatic staticPollOneAdv (fun _ => {1}))
          staticCheckEnv.toAdaptive κ z).eval true = 1 / 2 := by
  refine ⟨adaptiveExec_static_ofStatic (P_coin .erasing) staticPollOneAdv
    (fun _ => {1}) staticCheckEnv κ z, ?_⟩
  rw [adaptiveExec_static_ofStatic]
  have hnot : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hmem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hfold : ∀ s : CoinState,
      List.foldl (fun acc (_ : Fin 2) => acc) s (List.finRange 2) = s := fun _ => rfl
  let A := liftAdversary (n := 2) (In := CoinIn) (Out := Bool) (staticPollOneAdv κ {1})
  let M := corruptRouter {1} ((P_coin .erasing).toStatic κ {1})
  have hrunA : A.runFrom (staticCheckEnv κ z) () =
      ProbOracleComp.query (.inl (0, .go)) >>= fun _ =>
      ProbOracleComp.query
          (spec := partySpec 2 CoinIn Bool ⊕ₒ
            netSpec (RoutedNetQ 2 CoinIn Unit) (RoutedNetR Bool Unit))
          (.inr (.inl (1, CoinIn.poll))) >>= fun out =>
      pure (decide ((match out with | .inl o => o | .inr () => none) = some true), ()) := by
    dsimp only [staticCheckEnv]
    erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A), StateT.run_lift]
    dsimp only [A, liftAdversary, staticPollOneAdv]; simp only [bind_assoc, pure_bind]
    exact bind_congr fun _ => by
      erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A)]
      dsimp only [A, liftAdversary, Machine.liftRight, staticPollOneAdv, liftNet,
        Machine.liftRightProgram, StateT.run]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, bind_assoc, pure_bind]
      exact bind_congr fun _ => by erw [Machine.runFrom_pure (M := A)]; rfl
  change (Machine.closeProgram (ProbOracleComp.sample (A.comp M).init >>= fun s =>
    Prod.fst <$> (A.comp M).runFrom (staticCheckEnv κ z) s)).eval true = 1 / 2
  have hinitM : M.init = pure ({ party0 := none, delivered1 := none } : CoinState) := by
    simp only [M, corruptRouter, AdaptiveProtocol.toStatic,
      AdaptiveProtocol.applyInitialCorruptions, P_coin, ite_self, hfold, map_pure]
  have hM0 : (M.handle (.inl (0, .go))).run ({ party0 := none, delivered1 := none } : CoinState) =
      (fun c : Fin 2 =>
        (none, { party0 := some (decide (c = 0)), delivered1 := some (decide (c = 0)) })) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1) := by
    simp only [M, corruptRouter, AdaptiveProtocol.toStatic, P_coin, StateT.run, hnot,
      ↓reduceIte, Fin.val_zero, Option.isNone_none, Bool.and_self, and_self, bind_pure_comp]
  have hM1 (s : CoinState) : (M.handle (.inr (.inl (1, .poll)))).run s =
      pure (.inl s.delivered1, s) := by
    simp only [M, corruptRouter, routeNet, AdaptiveProtocol.toStatic, P_coin, hmem, ↓reduceIte,
      StateT.run, Fin.val_one]; rfl
  have htail (b' : Bool) : Prod.fst <$> (Equiv.prodAssoc Bool A.State M.State <$> M.runFrom
      (ProbOracleComp.query
          (spec := partySpec 2 CoinIn Bool ⊕ₒ
            netSpec (RoutedNetQ 2 CoinIn Unit) (RoutedNetR Bool Unit))
          (.inr (.inl (1, CoinIn.poll))) >>= fun out =>
        pure (decide ((match out with | .inl o => o | .inr () => none) = some true), ()))
      ({ party0 := some b', delivered1 := some b' } : CoinState)) = pure (decide (b' = true)) := by
    erw [Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M), hM1, pure_bind,
      Machine.runFrom_pure (M := M)]
    simp only [map_pure, Equiv.prodAssoc_apply, Option.some.injEq]
  rw [Machine.comp_init]; have hinitA : A.init = pure () := rfl
  erw [hinitM, hinitA, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_comp (A := A) (P := M),
    hrunA, Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M), map_bind, hM0,
    map_bind, bind_map_left]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, ProbComp.eval_unifFin]
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  erw [htail (decide ((0 : Fin 2) = 0)), htail (decide ((1 : Fin 2) = 0))]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_apply,
    Probability.PMF.uniformOfFintype, one_div]

theorem staticCheckEnv_polyBounded : staticCheckEnv.PolyBounded 2 := fun κ _ => by
  simp only [Polynomial.eval_ofNat]
  change (staticCheckEnv κ _).IsQueryBounded 2
  unfold staticCheckEnv
  exact OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

theorem staticCheckEnv_toAdaptive_polyBounded : staticCheckEnv.toAdaptive.PolyBounded 2 :=
  staticCheckEnv_polyBounded.toAdaptive

theorem static_adaptive_embedding_check (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive (P_coin .erasing)
        (AdaptiveAdversary.ofStatic staticPollOneAdv (fun _ => {1}))
        staticCheckEnv.toAdaptive κ z =
      exec (P_coin .erasing).toStatic staticPollOneAdv {1} staticCheckEnv κ z ∧
      (adaptiveExec .adaptive (P_coin .erasing)
          (AdaptiveAdversary.ofStatic staticPollOneAdv (fun _ => {1}))
          staticCheckEnv.toAdaptive κ z).eval true = 1 / 2 := by
  refine ⟨adaptiveExec_adaptive_ofStatic (P_coin .erasing) staticPollOneAdv
    (fun _ => {1}) staticCheckEnv κ z, ?_⟩
  rw [adaptiveExec_adaptive_ofStatic, ← (static_embedding_check κ z).1]
  exact (static_embedding_check κ z).2

/-! ### Ideal-functionality corruption notification check (`Canetti2020`, pp. 28:73–74) -/

/-- Ideal functionality whose state tracks its corrupted party set (`C`-dependent `init`, backdoor
readout). -/
def F_corrTrack : IdealFunctionality 2 Unit Unit Unit (Finset (Fin 2)) where
  State := Finset (Fin 2)
  init _ C := pure C
  onInput _ _ := pure none
  onBackdoor _ := get

/-- Embedding `F_corrTrack` with `onCorrupt := insert` recovers `F_corrTrack.toProtocol` via
`toStatic` and records mid-run corruptions in `F`'s state. -/
def P_corrTrack : AdaptiveProtocol 2 Unit Unit Unit (Finset (Fin 2)) (Finset (Fin 2)) :=
  F_corrTrack.toAdaptive (fun _ s _ => s) fun _ i s =>
    insert (α := Fin 2) (γ := Finset (Fin 2)) i s

theorem P_corrTrack_toStatic_eq :
    P_corrTrack.toStatic = F_corrTrack.toProtocol := by
  refine F_corrTrack.toStatic_toAdaptive _ _ fun κ C => ?_
  dsimp only [IdealFunctionality.toAdaptive, F_corrTrack]
  erw [map_pure]
  apply congrArg pure
  ext j
  have hfr : List.finRange 2 = [0, 1] := rfl
  dsimp only [AdaptiveProtocol.applyInitialCorruptions]
  rw [hfr]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    fin_cases j <;> simp [h0, h1]

theorem F_corrTrack_midRun_corrupt (κ : ℕ) (z : List Bool) :
    let corrTrackAdv :
        AdaptiveAdversary 2 Unit Unit Unit (Finset (Fin 2)) (Finset (Fin 2))
          (Fin 2 ⊕ Unit) (AdaptiveNetR Unit (Finset (Fin 2)) (Finset (Fin 2))) :=
      { initial := fun _ => ∅
        machine := fun _ =>
          { State := Unit
            init := pure ()
            handle
              | .inl i => fun _ => ProbOracleComp.query (.corrupt i) >>= fun r => pure (r, ())
              | .inr () => fun _ => ProbOracleComp.query (.net ()) >>= fun r => pure (r, ()) } }
    let Z : AdaptiveEnvironment 2 Unit Unit
        (Fin 2 ⊕ Unit) (AdaptiveNetR Unit (Finset (Fin 2)) (Finset (Fin 2))) :=
      fun _ _ => do
        let _ ← ProbOracleComp.query
          (spec := adaptiveExecSpec 2 Unit Unit (Fin 2 ⊕ Unit)
            (AdaptiveNetR Unit (Finset (Fin 2)) (Finset (Fin 2)))) (.inr (.inl 1))
        let res ← ProbOracleComp.query
          (spec := adaptiveExecSpec 2 Unit Unit (Fin 2 ⊕ Unit)
            (AdaptiveNetR Unit (Finset (Fin 2)) (Finset (Fin 2)))) (.inr (.inr ()))
        pure (decide (res = .net {1}))
    (adaptiveExec .adaptive P_corrTrack corrTrackAdv Z κ z).eval true = 1 := by
  intro corrTrackAdv Z
  let A := liftAdaptiveAdversary (n := 2) (In := Unit) (Out := Unit) (corrTrackAdv.machine κ)
  let M := adaptiveRouter .adaptive P_corrTrack κ ∅
  have hfold : List.foldl (fun acc (_ : Fin 2) => acc) (∅ : Finset (Fin 2)) (List.finRange 2) = ∅ :=
    rfl
  have hMinit : M.init = pure ({ inner := ∅, corrupted := ∅, trace := fun _ => [∅] } :
      AdaptiveRouterState (Finset (Fin 2)) (Finset (Fin 2)) 2) := by
    simp only [M, adaptiveRouter, P_corrTrack, IdealFunctionality.toAdaptive, F_corrTrack,
      AdaptiveProtocol.applyInitialCorruptions, Finset.notMem_empty, ↓reduceIte, hfold, pure_bind]
  have hrunA : A.runFrom (Z κ z) () =
      ProbOracleComp.query (.inr (.corrupt 1)) >>= fun _ =>
      ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 Unit Unit Unit (Finset (Fin 2)) (Finset (Fin 2)))
          (.inr (.net ())) >>= fun res => pure (decide (res = .net {1}), ()) := by
    dsimp only [Z]
    erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A)]
    dsimp only [A, liftAdaptiveAdversary, Machine.liftRight, corrTrackAdv, liftAdaptiveNet,
      Machine.liftRightProgram, StateT.run]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, bind_assoc, pure_bind]
    exact bind_congr fun _ => by
      erw [Machine.runFrom_bind (M := A), Machine.runFrom_query (M := A)]
      simp only [Machine.runFrom_pure]; rfl
  rw [adaptiveExec, Machine.run]
  change (Machine.closeProgram do
    let s ← ProbOracleComp.sample (A.comp M).init
    Prod.fst <$> (A.comp M).runFrom (Z κ z) s).eval true = 1
  rw [Machine.comp_init]
  erw [hMinit, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_comp (A := A) (P := M), hrunA,
    Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M)]
  dsimp only [M, adaptiveRouter, StateT.run, P_corrTrack, IdealFunctionality.toAdaptive,
    F_corrTrack]
  simp only [Finset.notMem_empty, ↓reduceIte, pure_bind]
  erw [Machine.runFrom_bind (M := M), Machine.runFrom_query (M := M)]
  dsimp only [M, adaptiveRouter, StateT.run, P_corrTrack, IdealFunctionality.toAdaptive,
    F_corrTrack, get, getThe, MonadStateOf.get, StateT.get]
  erw [pure_bind, pure_bind, Machine.runFrom_pure, map_pure, Equiv.prodAssoc_apply]
  have hins : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = {1} := by decide
  simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_apply, hins,
    decide_true, ↓reduceIte]

end CslibFrontierTests.Crypto.UCAdaptive
