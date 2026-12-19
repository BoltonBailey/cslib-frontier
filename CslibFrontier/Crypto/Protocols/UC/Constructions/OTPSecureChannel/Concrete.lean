/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete security, composition, and completeness for the one-time-pad secure channel

Library infrastructure (no cited theorem) expressing call-bounded security, `(fke, fauth)`
composition, honest-run completeness, and message-domain separation for the one-time-pad secure
channel `padHybridProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean`) over
`Cslib.Crypto.Game.IndistinguishableWithin` and the call budgets of
`CslibFrontier/Crypto/Protocols/UC/ConcreteCalls.lean`.

## Model and scope

* All theorems live in the statistical, unbounded-local-computation, fixed-two-party,
  static-corruption, pull-only UC port model of this library (#6043, #11047) and inherit the scope
  notes of `CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`. They do not claim Canetti's
  polynomial-time or dynamic-session UC.
* The standalone realization `padHybrid_indistinguishableWithin` has error `0` for every adversary,
  every static corruption set, and every resource class `Within`, including query-unbounded
  environments.
* The composition theorems replace both subroutines by concrete realizations `π 0` and `π 1` with
  additive error `ε 0 + ε 1` under `ucWithinCalls`. They instantiate
  `composeHetFamily_dummy_indistinguishableWithin` from
  `CslibFrontier/Crypto/Protocols/UC/MultiSessionConcrete.lean`, so every budget (`qπ`, `qKey`,
  `qCt`, `qD`, `qA`) is an arbitrary function `ℕ → ℕ`, not necessarily a polynomial, and the hop
  budget is `ucSessionHopBound 2 qZ 2 (qπ κ) (qKey κ) (qD κ)`.
* Honest-run completeness (`succProbability_padHybrid_honestDeliver_eq_one`) and the exact
  message-domain separation (`advantage_padHybrid_domainMismatch_eq_one`, against every simulator)
  hold for `padHybridProtocol P` itself.

## Main definitions

* `Cslib.Crypto.Protocols.UC.padHonestDeliverEnv`: `6`-query honest-delivery environment.

## Main results

* `Cslib.Crypto.Protocols.UC.padHybrid_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.padHybrid_realizesWithin`: concrete realizations of `fsmt` with error
  `0`.
* `Cslib.Crypto.Protocols.UC.padComposeSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.padCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.padCompose_indistinguishableWithin`: call budget of the composed
  simulator and concrete `(fke, fauth)` composition under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.succProbability_padHybrid_honestDeliver_eq_one`: honest-run
  completeness for every `PadScheme` and valid message.
* `Cslib.Crypto.Protocols.UC.advantage_padHybrid_domainMismatch_eq_one`: advantage `1` against a
  secure channel whose message domain rejects a message the pad accepts.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: framework and realization notions.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: secure channels from key exchange and authenticated communication.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal ENNReal Cslib.Crypto.Protocols.UC

/-! ### 1. Concrete realization of `fsmt` -/

/-- Unconditional concrete general-adversary `Game.IndistinguishableWithin` realization of `fsmt`
by `padHybridProtocol P` with simulator `compSim (padSim P) A` and exact `0` error across all
corruption sets, arbitrary `{Resource : Type*}`, and arbitrary `{Within}`. -/
theorem padHybrid_indistinguishableWithin (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool) Q R → Prop} :
    Game.IndistinguishableWithin
      (ucGame (padHybridProtocol P) A)
      (ucGame (fsmt P.msgDom).toProtocol (compSim (padSim P) A))
      Within (fun _ _ => 0) := fun κ _ test _ => by
  have heq : (exec (padHybridProtocol P) A test.corrupted test.env κ test.aux).eval =
      (exec (fsmt P.msgDom).toProtocol (compSim (padSim P) A)
        test.corrupted test.env κ test.aux).eval :=
    (congrArg ProbComp.eval (exec_eq_exec_dummy _ A test.corrupted test.env κ test.aux)).trans
      ((eval_exec_pad_eq P test.corrupted (absorbAdversary test.corrupted A test.env) κ
        test.aux).trans
        (congrArg ProbComp.eval
          (exec_compSim _ (padSim P) A test.corrupted test.env κ test.aux)).symm)
  rw [ucGame, ucGame, heq, Game.advantage_self]

/-- Concrete polynomial-budget UC realization `RealizesWithin` of `fsmt P.msgDom` by
`padHybridProtocol P` with explicit simulator overhead `compSimPoly (p + 6)` and exact `0` error.
-/
theorem padHybrid_realizesWithin (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) :
    RealizesWithin (padHybridProtocol P) (fsmt P.msgDom) (compSimPoly (p + 6))
      (fun _ _ _ => 0) := by
  have h : EmulatesDummyWithin (padHybridProtocol P) (fsmt P.msgDom).toProtocol
      (p + 6) (fun _ _ => 0) :=
    ⟨padSim P, padSim_polyBounded P p hct, fun C Z _ _ κ z => by
      change Game.advantage
        (exec (padHybridProtocol P) (dummyAdversary 2 _ _) C Z κ z).eval
        (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval ≤ 0
      rw [eval_exec_pad_eq, Game.advantage_self]⟩
  exact h.emulatesWithin

/-! ### 2. Concrete `(fke, fauth)` composition -/

/-- Call budget of the composed `(fke, fauth)`-to-`fsmt` simulator
`compSim (padSim P) (hetMultiHybridSim S)` at a single security parameter and corruption set: if
the ciphertext sampler makes at most `qCt` calls and each subroutine simulator at most `qD`, the
composed simulator makes at most `ucCompSimBound (qCt + 6) (ucMultiSimBound 2 qD)`. -/
theorem padComposeSim_isBounded (P : PadScheme) {NQ NR : Fin 2 → Type}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {κ qCt qD : ℕ} {C : Finset (Fin 2)} (hct : (P.ctGen κ).IsQueryBounded qCt)
    (hS : ∀ j, (S j κ C).IsBounded qD) :
    ((compSim (padSim P) (hetMultiHybridSim S)) κ C).IsBounded
      (ucCompSimBound (qCt + 6) (ucMultiSimBound 2 qD)) := by
  have hM : ((hetMultiHybridSim (In := SmtInput) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
      S) κ C).IsBounded (ucMultiSimBound 2 qD) := by
    rw [hetMultiHybridSim_eq_pkg]
    exact pkgMultiHybridSim_isBounded_at _ _ hS
  exact hM.comp (padSimWith_isBounded P P.ctGen hct C)

/-- Concrete dummy-adversary `(fke, fauth)` composition for `padProtocol P`: replacing `fke`
(session `0`) and `fauth` (session `1`) by concrete realizations `(π j, S j, ε j)` under
`ucWithinCalls` realizes `fsmt P.msgDom` with simulator `compSim (padSim P) (hetMultiHybridSim S)`
and error `∑ j, ε j κ hop`, where `hop = ucSessionHopBound 2 qZ 2 (qπ κ) (qKey κ) (qD κ)`, for
arbitrary schedules `qπ qKey qD : ℕ → ℕ` and environment budget `qZ`. -/
theorem padCompose_dummy_indistinguishableWithin (P : PadScheme) {NQ NR : Fin 2 → Type}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {qπ qKey qD : ℕ → ℕ} {ε : Fin 2 → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (qKey κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (hReal : ∀ j, Game.IndistinguishableWithin
      (ucDummyGame (π j)) (ucGame (padSubProtocols P j) (S j)) ucWithinCalls (ε j)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeHetFamily (padProtocol P) π))
      (ucGame (fsmt P.msgDom).toProtocol (compSim (padSim P) (hetMultiHybridSim S)))
      ucWithinCalls
      (fun κ qZ => ∑ j : Fin 2, ε j κ (ucSessionHopBound 2 qZ 2 (qπ κ) (qKey κ) (qD κ))) :=
  (((composeHetFamily_dummy_indistinguishableWithin (ρ := padProtocol P) (qρ := fun _ => 2)
      (fun κ C => by simpa only [Polynomial.eval_ofNat] using padProtocol_polyBounded P κ C) hπ
      (fun j κ C => (padSubProtocols_isBounded P (hkey κ) C j).mono (by split_ifs <;> simp))
      hS hReal).2.trans (padHybrid_indistinguishableWithin P (hetMultiHybridSim S))).mono
    fun _ _ => (add_zero _).le)

/-- General-adversary concrete `(fke, fauth)` composition for `padProtocol P`: an adversary `A` of
call budget `qA κ` compiles via `compSim` to a simulator of budget
`ucCompSimBound (ucCompSimBound (qCt κ + 6) (ucMultiSimBound 2 (qD κ))) (qA κ)`, and the error of
`padCompose_dummy_indistinguishableWithin` holds at the absorbed environment budget
`ucAbsorbBound qZ (qA κ)`, for arbitrary `qπ qKey qCt qD qA : ℕ → ℕ`. -/
theorem padCompose_indistinguishableWithin (P : PadScheme) {NQ NR : Fin 2 → Type} {Q R : Type}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {qπ qKey qCt qD qA : ℕ → ℕ} {ε : Fin 2 → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (qKey κ))
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (qCt κ))
    (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (hReal : ∀ j, Game.IndistinguishableWithin
      (ucDummyGame (π j)) (ucGame (padSubProtocols P j) (S j)) ucWithinCalls (ε j))
    (A : ExecAdversary 2 SmtInput (List Bool)
      (HetMultiNetQ 2 Unit fun j => RoutedNetQ 2 (padSubIn j) (NQ j))
      (Unit ⊕ ((j : Fin 2) × RoutedNetR (padSubOut j) (NR j))) Q R)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (compSim (padSim P) (hetMultiHybridSim S)) A) κ C).IsBounded
        (ucCompSimBound (ucCompSimBound (qCt κ + 6) (ucMultiSimBound 2 (qD κ))) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeHetFamily (padProtocol P) π) A)
        (ucGame (fsmt P.msgDom).toProtocol
          (compSim (compSim (padSim P) (hetMultiHybridSim S)) A))
        ucWithinCalls
        (fun κ qZ => ∑ j : Fin 2,
          ε j κ (ucSessionHopBound 2 (ucAbsorbBound qZ (qA κ)) 2 (qπ κ) (qKey κ) (qD κ))) :=
  compSim_indistinguishableWithin
    (fun κ C => padComposeSim_isBounded P (hct κ) fun j => hS j κ C)
    (padCompose_dummy_indistinguishableWithin P hπ hkey hS hReal) A hA

/-! ### 3. Honest-run completeness and message-domain mismatch -/

/-- `6`-query honest-delivery environment for `padHybridProtocol`: submits `m` at sender `0`,
delivers key `0`, activates sender `0`, delivers key `1`, releases the ciphertext on `fauth`,
polls receiver `1`, and checks whether `some m` was received. -/
@[expose] def padHonestDeliverEnv (m : List Bool) :
    Environment 2 SmtInput (List Bool) PadRealQ PadRealR := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.send m)
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
  let _ ← queryParty (0 : Fin 2) .recv
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
  let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
  let out ← queryParty (1 : Fin 2) .recv
  pure (decide (out = some m))

/-- `padHonestDeliverEnv m` makes at most `6` calls under `ucWithinCalls`. -/
theorem padHonestDeliverEnv_withinCalls (m : List Bool) (C : Finset (Fin 2)) (z : List Bool)
    (κ : ℕ) : ucWithinCalls κ 6 ⟨C, padHonestDeliverEnv m, z⟩ := by
  dsimp only [ucWithinCalls, padHonestDeliverEnv]
  refine OracleComp.IsCostBounded.mono ?_ (show 1 + (1 + (1 + (1 + (1 + (1 + 0))))) ≤ 6 by omega)
  repeat refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

private noncomputable def padIdealRun (P : PadScheme) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) α)
    (st : PadSimState × SmtState) : PMF α :=
  (Machine.closeEval ((padIdealMachine P P.ctGen κ ∅).runFrom prog st)).map Prod.fst

@[local simp]
private theorem padIdealRun_pure (P : PadScheme) (κ : ℕ) {α : Type} (a : α)
    (st : PadSimState × SmtState) :
    padIdealRun P κ (pure a) st = PMF.pure a := by
  dsimp only [padIdealRun]
  uc_norm

private theorem padIdealRun_stepIn (P : PadScheme) (κ : ℕ) (i : Fin 2) (x : SmtInput)
    {s : PadSimState} {f : SmtState}
    {k : Option (List Bool) →
      ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool} :
    padIdealRun P κ (queryParty i x >>= k) (s, f) =
      padIdealRun P κ (k (SmtState.input P.msgDom i x f).1)
        (s, (SmtState.input P.msgDom i x f).2) := by
  dsimp only [padIdealRun]
  uc_norm [queryParty]
  refine (congrArg (fun p => (Machine.closeEval p).bind _)
    (padIdealMachine_handle_inl_of_notMem P P.ctGen κ ∅ (Finset.notMem_empty i) x s f)).trans ?_
  uc_norm

private theorem padIdealRun_stepNet (P : PadScheme) (κ : ℕ) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) {s : PadSimState} {f : SmtState}
    {k : PadRealR → ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool} :
    padIdealRun P κ (queryAdv (.inr (.sub j a)) >>= k) (s, f) =
      (if padDraws ∅ (s, f) then P.ctGen κ else pure []).eval.bind fun c =>
        padIdealRun P κ (k (.inr (.inr ⟨j, (padIdealNet P κ ∅ c j a (s, f)).1⟩)))
          (padIdealNet P κ ∅ c j a (s, f)).2 := by
  dsimp only [padIdealRun]
  uc_norm [queryAdv]
  refine (congrArg (fun p : PMF (PadRealR × (PadSimState × SmtState)) =>
      p.bind fun y => padIdealRun P κ (k y.1) y.2)
    (padIdealMachine_handle_net P P.ctGen κ ∅ j a s f)).trans ?_
  rw [PMF.bind_map]
  rfl

/-- **General honest-run completeness:** for every `PadScheme` `P`, security parameter `κ`, and
valid message `m` (`P.msgDom κ m = true`), `padHonestDeliverEnv m` delivers `some m` to receiver
`1` with probability `1`. -/
theorem succProbability_padHybrid_honestDeliver_eq_one (P : PadScheme) (κ : ℕ) (m : List Bool)
    (hm : P.msgDom κ m = true) (z : List Bool) :
    Game.succProbability (ucDummyGame (padHybridProtocol P) ⟨∅, padHonestDeliverEnv m, z⟩ κ) =
      1 := by
  have hrun : (exec (padHybridProtocol P) (dummyAdversary 2 _ _)
      ∅ (padHonestDeliverEnv m) κ z).eval = PMF.pure true := by
    rw [eval_exec_pad_eq]
    have hlink : (exec (fsmt P.msgDom).toProtocol (padSim P) ∅ (padHonestDeliverEnv m) κ z).eval =
        padIdealRun P κ (padHonestDeliverEnv m κ z)
          (PadSimState.initial κ ∅, { secParam := κ }) := by
      dsimp only [exec, padIdealRun, Machine.run, Machine.link]
      uc_norm [padIdealMachine_init]
    rw [hlink]
    dsimp only [padHonestDeliverEnv]
    simp only [padIdealRun_stepIn, padIdealRun_stepNet, otp_channel_simps, SmtState.input,
      PadSimState.initial, PadSimState.due, hm, Finset.notMem_empty, not_false_eq_true,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      Option.isNone_none, Option.isSome_some, ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
    simp [otp_channel_simps, P.ctGen_dom κ c hc]
  rw [ucDummyGame, ucGame, hrun, Game.succProbability, PMF.pure_apply]
  simp

private theorem fsmt_empty_msg_ne_of_mem_support (dom' : ℕ → List Bool → Bool)
    {AdvQ AdvR α : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    {m : List Bool} (hrej : dom' κ m = false)
    (prog : ProbOracleComp (execSpec 2 SmtInput (List Bool) AdvQ AdvR) α)
    (st₀ : (execMachine (fsmt dom').toProtocol S κ ∅).State)
    (h₀ : st₀.2.secParam = κ ∧ st₀.2.msg ≠ some m)
    {res : α × (execMachine (fsmt dom').toProtocol S κ ∅).State}
    (hres : res ∈ (Machine.closeEval
      ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom prog st₀)).support) :
    res.2.2.secParam = κ ∧ res.2.2.msg ≠ some m := by
  refine execMachine_invariant_of_mem_support_runFrom (fsmt dom').toProtocol S κ ∅
    (fun (a b : SmtState) =>
      a.secParam = κ ∧ a.msg ≠ some m → b.secParam = κ ∧ b.msg ≠ some m)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fun q₀ s r hr ⟨hκ, hne⟩ => ?_) prog st₀ hres h₀
  obtain ⟨κ', fm, fa, fl, fr, fd⟩ := s
  rcases q₀ with ⟨i, x⟩ | b
  · obtain rfl : r = SmtState.input dom' i x _ := (PMF.mem_support_pure_iff _ _).mp hr
    by_cases hi : i = 0 <;> rcases x with m' | _ <;> cases fm <;> cases fa <;>
      (try cases hd : dom' κ' m') <;> simp_all [SmtState.input] <;> grind
  · obtain rfl : r = SmtState.backdoor b _ := (PMF.mem_support_pure_iff _ _).mp hr
    cases b <;> cases fl <;> simp_all [SmtState.backdoor]

/-- **Message-domain mismatch separation:** if `P` admits `m` (`P.msgDom κ m = true`) while `dom'`
rejects it (`dom' κ m = false`, for example an off-by-one message length), then
`padHonestDeliverEnv m` distinguishes `padHybridProtocol P` from `fsmt dom'` with advantage exactly
`1` against **every** simulator `S`. Composes directly with
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_padHybrid_domainMismatch_eq_one (P : PadScheme)
    (dom' : ℕ → List Bool → Bool) (κ : ℕ) (m : List Bool)
    (hm : P.msgDom κ m = true) (hrej : dom' κ m = false)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR)
    (z : List Bool) :
    Game.advantage
      (ucDummyGame (padHybridProtocol P) ⟨∅, padHonestDeliverEnv m, z⟩ κ)
      (ucGame (fsmt dom').toProtocol S ⟨∅, padHonestDeliverEnv m, z⟩ κ) = 1 := by
  have hrun : ∀ st₀ ∈ (execMachine (fsmt dom').toProtocol S κ ∅).init.eval.support,
      ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
        (padHonestDeliverEnv m κ z) st₀)).support, y.1 = false := by
    rintro ⟨sS, f₀⟩ hst₀ y hy
    obtain rfl : f₀ = { secParam := κ } :=
      (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hst₀).2
    let prefixProg : ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) PadRealR :=
      do
        let _ ← queryParty (0 : Fin 2) (.send m)
        let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
        let _ ← queryParty (0 : Fin 2) .recv
        let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
        queryAdv (.inr (.sub 1 (.inr .release)))
    have hbind : Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
        (padHonestDeliverEnv m κ z) (sS, { secParam := κ })) =
      (Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom prefixProg
        (sS, { secParam := κ }))).bind fun x =>
          Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
            (queryParty (1 : Fin 2) .recv >>= fun out => pure (decide (out = some m))) x.2) :=
      (congrArg Machine.closeEval (Machine.runFrom_bind _ prefixProg _ _)).trans
        (Machine.closeEval_bind _ _)
    rw [hbind] at hy
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have hinv := fsmt_empty_msg_ne_of_mem_support dom' S κ hrej _ _ ⟨rfl, by simp⟩ hx
    have hq : Machine.closeEval ((execMachine (fsmt dom').toProtocol S κ ∅).runFrom
        (queryParty (1 : Fin 2) .recv >>= fun out => pure (decide (out = some m))) x.2) =
      PMF.pure (decide ((SmtState.input dom' 1 .recv x.2.2).1 = some m),
        (x.2.1, (SmtState.input dom' 1 .recv x.2.2).2)) := by
      uc_norm [queryParty]
      refine (congrArg (fun p => (Machine.closeEval p).bind _)
        (execMachine_handle_inl_of_notMem (fsmt dom').toProtocol S κ ∅
          (Finset.notMem_empty (1 : Fin 2)) .recv x.2)).trans ?_
      uc_norm [fsmt, IdealFunctionality.toProtocol, StateT.run]
    rw [hq] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    simp only [SmtState.input, decide_eq_false_iff_not]
    split_ifs <;> simp [hinv.2]
  have hideal : (exec (fsmt dom').toProtocol S ∅ (padHonestDeliverEnv m) κ z).eval true = 0 := by
    rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
    rintro ⟨st₀, hst₀, hmem⟩
    obtain ⟨y, hy, hy1⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact Bool.noConfusion (hy1.symm.trans (hrun st₀ hst₀ y hy))
  rw [Game.advantage, succProbability_padHybrid_honestDeliver_eq_one P κ m hm z, ucGame,
    Game.succProbability, hideal]
  simp

end Cslib.Crypto.Protocols.UC
