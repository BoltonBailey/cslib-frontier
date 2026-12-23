/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.LocalSecurity
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Bridging Global-Setup UC to Local-Setup UC

This module bridges global-setup UC (`CslibFrontier.Crypto.Protocols.UC.GlobalSetup`) to plain
local-setup UC (`CslibFrontier.Crypto.Protocols.UC.Emulation`,
`CslibFrontier.Crypto.Protocols.UC.DummyAdversary`) for an arbitrary polynomially call-bounded
global setup `G : GlobalSetup GSpec` in this library's call-bounded, fixed-`n`-party,
static-corruption port model:

* `localizeSetup G π` closes a global-setup protocol `π` against a private local copy of `G` (not
  exposed directly to the environment or adversary).
* `localizeAdv G S` internalizes a global-setup simulator `S`'s `GSpec` queries against a private
  local copy of `G`, preserving polynomial call budgets with tight overhead `pS * (pG + 1) + pG`.
* Reusing the setup-oblivious embeddings `Ambient.adversary GSpec` and `Ambient.environment GSpec`
  from `CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local`, global-setup execution matches plain
  localized execution verbatim in the real world (`globalExec_extend`) and in output distribution
  for any plain protocol `φ.toGlobalProtocol` or ideal functionality `F`
  (`eval_globalExec_toGlobalProtocol_extendEnv`, `eval_globalExec_ideal_extendEnv`).
* Whenever `G.PolyBounded pG`, global-setup emulation of `φ.toGlobalProtocol` — and in particular
  global-setup realization (`GRealizesWithin` / `GRealizes`) of any ideal functionality `F` —
  implies plain-UC emulation/realization of `localizeSetup G π` with the exact same distinguishing
  error and simulator call overhead `g * (pG + 1) + pG`.

## Model and scope

* All definitions and theorems in this module are original library infrastructure in the
  statistical, call-bounded, fixed-`n`-party, static-corruption port model (`#6043`), where budgets
  (`Machine.IsBounded`, `PolyBounded`) count oracle calls and private samples per activation and
  leave local computation unbounded. No equivalence to polynomial-time interactive Turing machine
  GUC/EUC is claimed.
* Together with the non-programmability separations in
  `CslibFrontier.Crypto.Protocols.UC.GlobalSetup` (`localCoinProto_realizes_indepCoinFunc` vs.
  `not_gRealizes_coinSetup`) and
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete`,
  `GRealizesWithin.localize` and `GRealizes.localize` witness that shared global-setup UC
  realization is strictly stronger than local-setup plain UC realization
  (`strict_hierarchy_coinSetup`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalSetup.PolyBounded`: polynomial call-count bound on a global
  setup's initialization and activations.
* `Cslib.Crypto.Protocols.UC.Protocol.toGlobalProtocol`: viewing a plain protocol as a global-setup
  protocol making no `GSpec` queries.
* `Cslib.Crypto.Protocols.UC.localizeSetup`: closing a global-setup protocol against a private
  local copy of `G`.
* `Cslib.Crypto.Protocols.UC.localizeAdv`: internalizing a global-setup adversary/simulator's
  `GSpec` queries against a private copy of `G`.

## Main results

* `Cslib.Crypto.Protocols.UC.toGlobalProtocol_ideal`: lifting `F.toProtocol` agrees with
  `F.toGlobalProtocol`.
* `Cslib.Crypto.Protocols.UC.localizeSetup_polyBounded`,
  `Cslib.Crypto.Protocols.UC.localizeAdv_polyBounded`: tight call-budget bounds
  `pπ * (pG + 1) + pG` and `pS * (pG + 1) + pG` for localized protocols and simulators.
* `Cslib.Crypto.Protocols.UC.globalExec_extend`: exact program equality between executing
  `(π, Ambient.adversary GSpec A, Ambient.environment GSpec Z)` with shared `G` and executing
  `(localizeSetup G π, A, Z)` in plain UC.
* `Cslib.Crypto.Protocols.UC.eval_globalExec_toGlobalProtocol_extendEnv`,
  `Cslib.Crypto.Protocols.UC.eval_globalExec_ideal_extendEnv`,
  `Cslib.Crypto.Protocols.UC.gAdvantage_extend_toGlobalProtocol`: exact output-distribution and
  advantage equalities internalizing `G` into `localizeAdv G S` for any plain protocol or ideal
  functionality.
* `Cslib.Crypto.Protocols.UC.GEmulatesWithin.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GEmulatesDummyWithin.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GEmulates.localize_toGlobalProtocol`,
  `Cslib.Crypto.Protocols.UC.GRealizesWithin.localize`,
  `Cslib.Crypto.Protocols.UC.GRealizes.localize`: global-setup emulation/realization implies
  local-setup plain UC emulation/realization under `G.PolyBounded pG`.
* `Cslib.Crypto.Protocols.UC.coinSetup_polyBounded`,
  `Cslib.Crypto.Protocols.UC.strict_hierarchy_coinSetup`: concrete `coinSetup` localization and
  strict hierarchy between global-setup and local-setup UC realization.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ BackQ BackR AdvQ AdvR α : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Global setup budgets, protocol lifting, and setup localization -/

/-- Polynomial oracle-call-count bound on a global setup: initialization and every activation of
`G κ` make at most `p.eval κ` calls (counting private random samples). -/
@[expose] def GlobalSetup.PolyBounded {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (p : Polynomial ℕ) : Prop :=
  ∀ κ, (G κ).IsBounded (p.eval κ)

/-- View a plain `Protocol` (which makes no setup queries) as a `GlobalProtocol` over `GSpec`. -/
@[expose] def Protocol.toGlobalProtocol (φ : Protocol n In Out NetQ NetR) :
    GlobalProtocol n In Out NetQ NetR GSpec :=
  fun κ C => {
    State := (φ κ C).State
    init := (φ κ C).init
    handle q s :=
      ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec)
        (fun e => e.elim) (((φ κ C).handle q).run s) }

/-- Lifting an ideal functionality's plain protocol agrees with
`IdealFunctionality.toGlobalProtocol`. -/
theorem toGlobalProtocol_ideal (F : IdealFunctionality n In Out BackQ BackR) :
    F.toProtocol.toGlobalProtocol (GSpec := GSpec) = F.toGlobalProtocol := by
  funext κ C
  refine congrArg (Machine.mk F.State (F.init κ C)) (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, x⟩ | q <;> exact ProbOracleComp.simulate_sample _ _

/-- Close a global-setup protocol `π` against a private local copy of `G` (not exposed directly to
the environment or adversary), producing an ordinary plain-UC `Protocol`. -/
@[expose] def localizeSetup (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec) : Protocol n In Out NetQ NetR :=
  fun κ C => (π κ C).comp (G κ)

/-- Pass left-port queries through unchanged while answering right-port `GSpec` queries with a
private closed machine `M`. -/
private def passLeft {ιL ιG : Type} (L : ιL → Type) {GSpec : ιG → Type}
    (M : Machine OracleSpec.empty GSpec) : Machine L (L ⊕ₒ GSpec) where
  State := M.State
  init := M.init
  handle
    | .inl q => StateT.lift (ProbOracleComp.query (spec := L) q)
    | .inr g => fun s =>
        ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := L)
          (fun e => e.elim) ((M.handle g).run s)

/-- Internalize a global-setup adversary/simulator `S` into a plain-UC adversary by answering `S`'s
`GSpec` queries with a private local copy of `G`. -/
def localizeAdv (G : GlobalSetup GSpec) (S : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec) :
    Adversary n AdvQ AdvR NetQ NetR :=
  fun κ C => (S κ C).comp (passLeft (netSpec NetQ NetR) (G κ))

/-! ### Budgets for localization -/

/-- Closing a bounded global-setup protocol against a bounded global setup yields a bounded plain
protocol. -/
theorem localizeSetup_polyBounded {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {pG pπ : Polynomial ℕ}
    (hG : G.PolyBounded pG) (hπ : π.PolyBounded pπ) :
    (localizeSetup G π).PolyBounded (pπ * (pG + 1) + pG) := fun κ C => by
  simp only [localizeSetup, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (hπ κ C).comp (hG κ)

/-- Internalizing a global-setup simulator with budget `pS` over a global setup with budget `pG`
gives a plain adversary with budget `pS * (pG + 1) + pG`. -/
theorem localizeAdv_polyBounded {G : GlobalSetup GSpec}
    {S : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec} {pG pS : Polynomial ℕ}
    (hG : G.PolyBounded pG) (hS : S.PolyBounded pS) :
    (localizeAdv G S).PolyBounded (pS * (pG + 1) + pG) := fun κ C => by
  have hP : ∀ (q : ℕ ⊕ (NetQ ⊕ ιG)) (s : (G κ).State),
      OracleComp.IsQueryBounded (((passLeft (netSpec NetQ NetR) (G κ)).handler q).run s)
        (pG.eval κ + 1) := by
    rintro (k | nq | g) s
    · dsimp only [passLeft, Machine.handler, OracleComp.sumHandler]
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k)).mono (by omega))
    · exact (ProbOracleComp.isQueryBounded_run_lift_query nq s).mono (by omega)
    · exact (ProbOracleComp.isQueryBounded_simulate_withSamples (fun e => e.elim)
        ((hG κ).2 g s)).mono (Nat.le_succ _)
  simp only [localizeAdv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  refine ⟨((hG κ).1.bind fun _ => (hS κ C).1.bind fun _ => .pure _ 0).mono (by
      rw [mul_add, mul_one]
      omega), fun q ⟨sS, sG⟩ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.run_interpret hP
      (((hS κ C).2 q sS).isCostBounded_mul_of_forall_le fun _ => le_rfl) sG)).mono
      (Nat.le_add_right _ _)⟩

/-! ### Real-world and ideal-world execution equalities -/

/-- Exact program equality (real world): running a global-setup protocol `π` with an embedded plain
adversary and embedded plain environment against `G` equals running `localizeSetup G π` in plain
UC. -/
theorem globalExec_extend (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    GlobalExec G π (Ambient.adversary GSpec A) C (Ambient.environment GSpec Z) κ z =
      exec (localizeSetup G π) A C Z κ z := by
  unfold GlobalExec gExecMachine Ambient.adversary Ambient.environment
    exec execMachine localizeSetup
  rw [Machine.run_comp, Machine.link_comp, Ambient.lift, Ambient.share, corruptRouter_comp,
    Machine.run_comp, Machine.run_comp]

private theorem runFrom_simulate_empty (M : Machine OracleSpec.empty GSpec)
    (p : ProbOracleComp OracleSpec.empty α) (s : M.State) :
    M.runFrom (ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec)
      (fun e => e.elim) p) s = (fun a => (a, s)) <$> p := by
  rw [Machine.simulate_closed, Machine.runFrom_sample, Machine.sample_closeProgram]

private theorem routeCorrupt_toGlobalProtocol_handle (φ : Protocol n In Out NetQ NetR)
    (C : Finset (Fin n)) (κ : ℕ) (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : (φ κ C).State) :
    ((routeCorrupt C (φ.toGlobalProtocol (GSpec := GSpec) κ C)).handle q).run s =
      ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := GSpec) (fun e => e.elim)
        (((corruptRouter C (φ κ C)).handle q).run s) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
  case inr.inr =>
    simp only [routeCorrupt, corruptRouter, routeNet, Protocol.toGlobalProtocol, StateT.run_map,
      ProbOracleComp.simulate_map]
    rfl
  all_goals
    by_cases hi : i ∈ C <;>
      simp only [routeCorrupt, corruptRouter, routeNet, Protocol.toGlobalProtocol, hi, ↓reduceIte,
        StateT.run_map, StateT.run_pure, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_pure]
    rfl

/-- Restrict a closed machine exporting `E ⊕ₒ GSpec` to its left export `E`. -/
private def restrictExecMachine {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty (E ⊕ₒ GSpec)) : Machine OracleSpec.empty E where
  State := M.State
  init := M.init
  handle q := M.handle (.inl q)

private theorem run_simulate_extra_eq_restrict {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty (E ⊕ₒ GSpec)) (Z : ProbOracleComp E α) :
    M.run (ProbOracleComp.simulate (Ambient.extra GSpec) Z) = (restrictExecMachine M).run Z :=
  congrArg Machine.closeProgram ((Machine.link_simulate_left M (restrictExecMachine M) _root_.id
    (Ambient.extra GSpec) ProbOracleComp.query (id_map _).symm (fun q s => by
      rw [ProbOracleComp.simulate_query_self]
      exact (Machine.runFrom_query M (.inl q) s).trans (id_map _).symm) Z).trans
    (ProbOracleComp.simulate_query_self _))

private abbrev restrictNetWithG {NQ NR : Type}
    (R : Machine GSpec (protocolSpec n In Out NQ NR ⊕ₒ GSpec)) :
    Machine GSpec (netSpec NQ NR ⊕ₒ GSpec) where
  State := R.State
  init := R.init
  handle
    | .inl nq => R.handle (.inl (.inr nq))
    | .inr g => R.handle (.inr g)

private theorem runFrom_liftNetWithG {NQ NR : Type}
    (R : Machine GSpec (protocolSpec n In Out NQ NR ⊕ₒ GSpec))
    (prog : ProbOracleComp (netSpec NQ NR ⊕ₒ GSpec) α) (s : R.State) :
    R.runFrom (liftNetWithG prog) s = (restrictNetWithG R).runFrom prog s := by
  simp only [Machine.runFrom, liftNetWithG, OracleComp.interpret_interpret]
  congr 2
  funext q
  rcases q with k | nq | g <;>
    simp only [OracleComp.sumHandler, ProbOracleComp.query, OracleComp.interpret_query] <;> rfl

private abbrev restrictNet {NQ NR : Type}
    (K : Machine OracleSpec.empty (protocolSpec n In Out NQ NR)) :
    Machine OracleSpec.empty (netSpec NQ NR) where
  State := K.State
  init := K.init
  handle nq := K.handle (.inr nq)

private theorem runFrom_liftNet {NQ NR : Type}
    (K : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    (prog : ProbOracleComp (netSpec NQ NR) α) (s : K.State) :
    K.runFrom (liftNet prog) s = (restrictNet K).runFrom prog s := by
  simp only [Machine.runFrom, liftNet, Machine.liftRightProgram, OracleComp.interpret_interpret]
  congr 2
  funext q
  rcases q with k | nq <;>
    simp only [OracleComp.sumHandler, ProbOracleComp.query, OracleComp.interpret_query] <;> rfl

private theorem runFrom_comp_swap {NQ NR : Type}
    (R : Machine GSpec (netSpec NQ NR ⊕ₒ GSpec))
    (K : Machine OracleSpec.empty (netSpec NQ NR))
    (G₀ : Machine OracleSpec.empty GSpec) (fΦ : K.State → R.State)
    (hR_net : ∀ nq s, (R.handle (.inl nq)).run (fΦ s) =
      Prod.map _root_.id fΦ <$> ProbOracleComp.simulate (spec := OracleSpec.empty)
        (spec' := GSpec) (fun e => e.elim) ((K.handle nq).run s))
    (hR_g : ∀ g s, (R.handle (.inr g)).run s = (·, s) <$> ProbOracleComp.query (spec := GSpec) g)
    (prog : ProbOracleComp (netSpec NQ NR ⊕ₒ GSpec) α) (sG : G₀.State) (sΦ : K.State) :
    (R.comp G₀).runFrom prog (fΦ sΦ, sG) =
      Prod.map _root_.id (fun (tG, tΦ) => (fΦ tΦ, tG)) <$>
        ((passLeft (netSpec NQ NR) G₀).comp K).runFrom prog (sG, sΦ) := by
  refine Machine.runFrom_map_state (R.comp G₀) ((passLeft (netSpec NQ NR) G₀).comp K)
    (fun (tG, tΦ) => (fΦ tΦ, tG)) ?_ prog (sG, sΦ)
  rintro (nq | g) ⟨tG, tΦ⟩
  · dsimp only [passLeft] at tG
    change Equiv.prodAssoc _ _ _ <$> G₀.runFrom ((R.handle (.inl nq)).run (fΦ tΦ)) tG =
      Prod.map _root_.id _ <$> (Equiv.prodAssoc _ _ _ <$>
        K.runFrom ((StateT.lift (ProbOracleComp.query (spec := netSpec NQ NR) nq)).run tG) tΦ)
    rw [hR_net, StateT.run_lift, bind_pure_comp, Machine.runFrom_map G₀, runFrom_simulate_empty,
      Machine.runFrom_map K, Machine.runFrom_query K]
    simp only [OracleSpec.sum, Functor.map_map]
    rfl
  · dsimp only [passLeft] at tG
    change Equiv.prodAssoc _ _ _ <$> G₀.runFrom ((R.handle (.inr g)).run (fΦ tΦ)) tG =
      Prod.map _root_.id _ <$> (Equiv.prodAssoc _ _ _ <$>
        K.runFrom (ProbOracleComp.simulate (spec := OracleSpec.empty) (spec' := netSpec NQ NR)
          (fun e => e.elim) ((G₀.handle g).run tG)) tΦ)
    rw [hR_g, Machine.runFrom_map G₀, Machine.runFrom_query G₀, runFrom_simulate_empty]
    simp only [OracleSpec.sum, Functor.map_map]
    rfl

/-- Exact output-distribution equality (ideal / plain-target world): executing any plain protocol
`φ.toGlobalProtocol` with global simulator `S` against an embedded plain environment
`Ambient.environment GSpec Z` has the exact same output law as executing `φ` with `localizeAdv G S`
against `Z` in plain UC. -/
theorem eval_globalExec_toGlobalProtocol_extendEnv (G : GlobalSetup GSpec)
    (φ : Protocol n In Out NetQ NetR)
    (S : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (GlobalExec G (φ.toGlobalProtocol (GSpec := GSpec)) S C
        (Ambient.environment GSpec Z) κ z).eval =
      (exec φ (localizeAdv G S) C Z κ z).eval := by
  rw [GlobalExec, Ambient.environment, run_simulate_extra_eq_restrict, exec]
  let R := shareRight (routeCorrupt C (φ.toGlobalProtocol (GSpec := GSpec) κ C))
  let K := corruptRouter C (φ κ C)
  let P := passLeft (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (G κ)
  let fΦ : K.State → R.State := _root_.id
  let swapState :
      ((S κ C).State × P.State) × K.State → ((S κ C).State × R.State) × (G κ).State :=
    fun ((sS, sG), sΦ) => ((sS, fΦ sΦ), sG)
  refine Machine.eval_run_map_state
    (restrictExecMachine (gExecMachine G (φ.toGlobalProtocol (GSpec := GSpec)) S κ C))
    (execMachine φ (localizeAdv G S) κ C) swapState ?_ ?_ (Z κ z)
  · dsimp only [restrictExecMachine, gExecMachine, execMachine, localizeAdv, passLeft,
      Machine.comp, gLiftAdversary, shareRight, routeCorrupt, Protocol.toGlobalProtocol,
      liftAdversary, Machine.liftRight, corruptRouter, swapState, fΦ]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
    exact PMF.bind_comm _ _ _
  · rintro (⟨i, x⟩ | a) ⟨⟨sS, sG⟩, sΦ⟩
    · dsimp only [P, passLeft] at sG
      change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$> R.runFrom
          ((StateT.lift (ProbOracleComp.query (spec := protocolSpec _ _ _ _ _ ⊕ₒ GSpec)
            (.inl (.inl (i, x))))).run sS) (fΦ sΦ)) sG =
        Prod.map _root_.id swapState <$> (Equiv.prodAssoc _ _ _ <$> K.runFrom
          ((StateT.lift (ProbOracleComp.query (spec := protocolSpec _ _ _ _ _)
            (.inl (i, x)))).run (sS, sG)) sΦ)
      rw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map R, Machine.runFrom_query R]
      have hhi : (R.handle (.inl (.inl (i, x)))).run (fΦ sΦ) =
          Prod.map _root_.id fΦ <$> ProbOracleComp.simulate (spec := OracleSpec.empty)
            (spec' := GSpec) (fun e => e.elim) ((K.handle (.inl (i, x))).run sΦ) :=
        (routeCorrupt_toGlobalProtocol_handle (GSpec := GSpec) φ C κ (.inl (i, x)) sΦ).trans
          (id_map _).symm
      rw [hhi, Functor.map_map, Functor.map_map, Machine.runFrom_map (G κ), runFrom_simulate_empty,
        StateT.run_lift, bind_pure_comp, Machine.runFrom_map K, Machine.runFrom_query K]
      simp only [Functor.map_map]
      rfl
    · dsimp only [P, passLeft] at sG
      have hswap := runFrom_comp_swap (restrictNetWithG R) (restrictNet K) (G κ) fΦ
        (fun nq s => (routeCorrupt_toGlobalProtocol_handle (GSpec := GSpec) φ C κ (.inr nq) s).trans
          (id_map _).symm)
        (fun g s => (StateT.run_lift _ s).trans (bind_pure_comp _ _))
        (((S κ C).handle a).run sS) sG sΦ
      have hswap' := congrArg ((fun ((r, sS'), (sΦ', sG')) => (r, (sS', sΦ'), sG')) <$> ·)
        ((Machine.runFrom_comp (restrictNetWithG R) (G κ) _ _ _).symm.trans
          (hswap.trans (congrArg _ (Machine.runFrom_comp P (restrictNet K) _ _ _))))
      change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$>
          R.runFrom (liftNetWithG (((S κ C).handle a).run sS)) (fΦ sΦ)) sG =
        Prod.map _root_.id swapState <$> (Equiv.prodAssoc _ _ _ <$> K.runFrom
          (liftNet (Equiv.prodAssoc _ _ _ <$> P.runFrom (((S κ C).handle a).run sS) sG)) sΦ)
      rw [Machine.runFrom_map (G κ), runFrom_liftNetWithG, liftNet, Machine.liftRightProgram_map,
        Machine.runFrom_map K, ← liftNet, runFrom_liftNet]
      dsimp only [Machine.comp] at hswap'
      simpa only [Functor.map_map, Equiv.prodAssoc_apply, Prod.map, id_eq, swapState] using hswap'

/-- Exact output-distribution equality for any ideal functionality `F`: executing
`F.toGlobalProtocol` with global simulator `S` against `Ambient.environment GSpec Z` has the same
output law as executing `F.toProtocol` with `localizeAdv G S` against `Z`. -/
theorem eval_globalExec_ideal_extendEnv (G : GlobalSetup GSpec)
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : GlobalExecAdversary n In Out BackQ BackR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (GlobalExec G F.toGlobalProtocol S C (Ambient.environment GSpec Z) κ z).eval =
      (exec F.toProtocol (localizeAdv G S) C Z κ z).eval :=
  toGlobalProtocol_ideal (GSpec := GSpec) F ▸
    eval_globalExec_toGlobalProtocol_extendEnv G F.toProtocol S C Z κ z

/-- Advantage bridge between global-setup execution with `Ambient.adversary` /
`Ambient.environment` and localized plain-UC execution with `localizeSetup` / `localizeAdv`. -/
theorem gAdvantage_extend_toGlobalProtocol (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec) (φ : Protocol n In Out NetQ₂ NetR₂)
    (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    gAdvantage G π (φ.toGlobalProtocol (GSpec := GSpec)) (Ambient.adversary GSpec A) S C
        (Ambient.environment GSpec Z) κ z =
      advantage (localizeSetup G π) φ A (localizeAdv G S) C Z κ z := by
  rw [gAdvantage, advantage, globalExec_extend, eval_globalExec_toGlobalProtocol_extendEnv]

/-! ### Global-setup to local-setup UC security bridges -/

private theorem simPolyBound_localizeAdv {g pG pA pS : Polynomial ℕ}
    (hSim : SimPolyBound g pA pS) :
    SimPolyBound (g * (pG + 1) + pG) pA (pS * (pG + 1) + pG) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  have hG : pG.eval κ ≤ pG.eval (κ + pA.eval κ) := pG.eval_mono (Nat.le_add_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul (hSim κ) (Nat.add_le_add_right hG 1)) hG

/-- Concrete global-setup emulation of a plain protocol `φ.toGlobalProtocol` implies plain-UC
emulation of `φ` by `localizeSetup G π`, preserving the exact distinguishing error `ε` with
simulator overhead `g * (pG + 1) + pG`, in this library's call-bounded static-corruption port
model. -/
theorem GEmulatesWithin.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG) (h : GEmulatesWithin G π (φ.toGlobalProtocol (GSpec := GSpec)) g ε) :
    EmulatesWithin (localizeSetup G π) φ (g * (pG + 1) + pG) ε := fun AdvQ AdvR A pA hA =>
  let ⟨S, pS, hS, hSim, hadv⟩ :=
    h AdvQ AdvR (Ambient.adversary GSpec A) pA ((Ambient.adversary_polyBounded GSpec A pA).mpr hA)
  ⟨localizeAdv G S, pS * (pG + 1) + pG, localizeAdv_polyBounded hG hS,
    simPolyBound_localizeAdv hSim, fun C Z pZ hZ κ z =>
      (gAdvantage_extend_toGlobalProtocol G π φ A S C Z κ z).symm ▸
        hadv C (Ambient.environment GSpec Z) pZ
          ((Ambient.environment_polyBounded GSpec Z pZ).mpr hZ) κ z⟩

/-- Concrete global-setup dummy-adversary emulation of `φ.toGlobalProtocol` implies plain-UC
dummy-adversary emulation of `φ` by `localizeSetup G π`, with simulator budget `pD * (pG + 1) + pG`
and identical error `ε`, in this library's call-bounded static-corruption port model. -/
theorem GEmulatesDummyWithin.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG)
    (h : GEmulatesDummyWithin G π (φ.toGlobalProtocol (GSpec := GSpec)) pD ε) :
    EmulatesDummyWithin (localizeSetup G π) φ (pD * (pG + 1) + pG) ε :=
  let ⟨S, hS, hadv⟩ := h
  ⟨localizeAdv G S, localizeAdv_polyBounded hG hS, fun C Z pZ hZ κ z => by
    rw [← gAdvantage_extend_toGlobalProtocol G π φ (dummyAdversary n _ _) S C Z κ z,
      Ambient.adversary_dummyAdversary]
    exact hadv C (Ambient.environment GSpec Z) pZ
      ((Ambient.environment_polyBounded GSpec Z pZ).mpr hZ) κ z⟩

/-- Asymptotic global-setup emulation of a plain protocol `φ.toGlobalProtocol` implies plain-UC
emulation of `φ` by `localizeSetup G π` whenever `G` is polynomially call-bounded, in this
library's call-bounded static-corruption port model. -/
theorem GEmulates.localize_toGlobalProtocol {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec} {φ : Protocol n In Out NetQ₂ NetR₂}
    {pG : Polynomial ℕ} (hG : G.PolyBounded pG)
    (h : GEmulates G π (φ.toGlobalProtocol (GSpec := GSpec))) :
    Emulates (localizeSetup G π) φ := fun AdvQ AdvR A pA hA =>
  let ⟨S, pS, hS, hadv⟩ :=
    h AdvQ AdvR (Ambient.adversary GSpec A) pA ((Ambient.adversary_polyBounded GSpec A pA).mpr hA)
  ⟨localizeAdv G S, pS * (pG + 1) + pG, localizeAdv_polyBounded hG hS, fun pZ =>
    let ⟨ν, hν, hbound⟩ := hadv pZ
    ⟨ν, hν, fun C Z hZ κ z => (gAdvantage_extend_toGlobalProtocol G π φ A S C Z κ z).symm ▸
      hbound C (Ambient.environment GSpec Z)
        ((Ambient.environment_polyBounded GSpec Z pZ).mpr hZ) κ z⟩⟩

/-- Concrete global-setup realization of an ideal functionality `F` implies plain-UC realization of
`F` by `localizeSetup G π`, with simulator overhead `g * (pG + 1) + pG` and identical error `ε`,
in this library's call-bounded static-corruption port model. -/
theorem GRealizesWithin.localize {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {F : IdealFunctionality n In Out BackQ BackR}
    {pG g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hG : G.PolyBounded pG) (h : GRealizesWithin G π F g ε) :
    RealizesWithin (localizeSetup G π) F (g * (pG + 1) + pG) ε := by
  rw [GRealizesWithin, ← toGlobalProtocol_ideal (GSpec := GSpec) F] at h
  exact h.localize_toGlobalProtocol hG

/-- Asymptotic global-setup realization of an ideal functionality `F` implies plain-UC realization
of `F` by `localizeSetup G π` whenever `G` is polynomially call-bounded, in this library's
call-bounded static-corruption port model. -/
theorem GRealizes.localize {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ NetR GSpec} {F : IdealFunctionality n In Out BackQ BackR}
    {pG : Polynomial ℕ} (hG : G.PolyBounded pG) (h : GRealizes G π F) :
    Realizes (localizeSetup G π) F := by
  rw [GRealizes, ← toGlobalProtocol_ideal (GSpec := GSpec) F] at h
  exact h.localize_toGlobalProtocol hG

/-! ### Strict hierarchy witness (`coinSetup`) -/

/-- The one-bit global coin setup makes at most `1` call at initialization and `0` calls per
activation. -/
theorem coinSetup_polyBounded : coinSetup.PolyBounded 1 := fun _ =>
  (Polynomial.eval_one (R := ℕ) (x := _)).symm ▸
    ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _),
      fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩

private def localizeCoinSim :
    Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Bool) :=
  fun _ C => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, _) =>
        if i ∈ C then
          StateT.lift ((fun
            | .inr b => .inl (some b)
            | .inl o => .inl o) <$>
            ProbOracleComp.query (spec := netSpec (RoutedNetQ 1 Unit Unit)
              (RoutedNetR Bool Bool)) (.inr ()))
        else pure (.inl none)
      | .inr _ => pure (.inr ()) }

private theorem localizeCoinSim_polyBounded : localizeCoinSim.PolyBounded 1 := fun _ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | ⟨_⟩
  · dsimp only [localizeCoinSim]
    split_ifs
    · exact ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s
    · exact OracleComp.IsCostBounded.pure _ 1
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Localizing `coinReaderProto` against `coinSetup` UC-realizes `indepCoinFunc` (obtained via
zero-error dummy emulation). -/
private theorem localizeSetup_coinReaderProto_realizes_indepCoinFunc :
    Realizes (localizeSetup coinSetup coinReaderProto) indepCoinFunc := by
  refine (EmulatesDummyWithin.emulatesWithin
      (π := localizeSetup coinSetup coinReaderProto) (φ := indepCoinFunc.toProtocol)
      (ε := fun _ _ => 0)
      ⟨localizeCoinSim, localizeCoinSim_polyBounded, fun C Z _ _ κ z => ?_⟩).emulates
    fun _ _ => negligible_zero
  rw [advantage, exec_dummyAdversary, exec]
  let M₁ := corruptRouter C (localizeSetup coinSetup coinReaderProto κ C)
  let M₂ := execMachine indepCoinFunc.toProtocol localizeCoinSim κ C
  let f : M₂.State → M₁.State := fun s => (PUnit.unit, s.2)
  have hinit : f <$> M₂.init = M₁.init := by
    dsimp only [f, M₁, M₂, execMachine, Machine.comp, corruptRouter, localizeSetup,
      coinReaderProto, coinSetup, indepCoinFunc, IdealFunctionality.toProtocol, liftAdversary,
      Machine.liftRight, localizeCoinSim]
    simp only [map_bind, bind_map_left, pure_bind]
    rfl
  have hstep : ∀ q s, (M₁.handle q).run (f s) = Prod.map _root_.id f <$> (M₂.handle q).run s := by
    intro q ⟨sA, b⟩
    rcases q with ⟨i, _⟩ | (⟨i, _⟩ | ⟨_⟩)
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      by_cases h0 : (0 : Fin 1) ∈ C <;>
        uc_norm [f, M₁, M₂, corruptRouter, execMachine, Machine.comp, liftAdversary,
          Machine.liftRight, localizeSetup, coinReaderProto, coinSetup, indepCoinFunc,
          IdealFunctionality.toProtocol, h0, ↓reduceIte, StateT.run, StateT.lift, StateT.pure,
          StateT.map, bind_pure_comp, Equiv.prodAssoc_apply]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      by_cases h0 : (0 : Fin 1) ∈ C <;>
        uc_norm [f, M₁, M₂, corruptRouter, routeNet, execMachine, Machine.comp, liftAdversary,
          Machine.liftRight, localizeSetup, coinReaderProto, coinSetup, indepCoinFunc,
          IdealFunctionality.toProtocol, localizeCoinSim, h0, ↓reduceIte, StateT.run, StateT.lift,
          StateT.pure, StateT.map, bind_pure_comp, Equiv.prodAssoc_apply]
    · uc_norm [f, M₁, M₂, corruptRouter, routeNet, execMachine, Machine.comp, liftAdversary,
        Machine.liftRight, localizeSetup, coinReaderProto, localizeCoinSim, StateT.run,
        StateT.lift, StateT.pure, StateT.map, Equiv.prodAssoc_apply]
  rw [Machine.eval_run_map_state M₁ M₂ f (by rw [← hinit, ProbComp.eval_map]) hstep (Z κ z),
    Game.advantage_self]

/-- Strict hierarchy between global-setup and local-setup UC realization in this library's
call-bounded static-corruption port model: every `coinSetup`-global realization localizes to a
plain-UC realization, whereas `coinReaderProto` realizes `indepCoinFunc` after localization yet
strictly fails to realize `indepCoinFunc` against shared `coinSetup`. -/
theorem strict_hierarchy_coinSetup :
    (∀ {m : ℕ} {X Y U V BQ BR : Type}
      {π : GlobalProtocol m X Y U V (netSpec Unit Bool)}
      {F : IdealFunctionality m X Y BQ BR},
      GRealizes coinSetup π F → Realizes (localizeSetup coinSetup π) F) ∧
      Realizes (localizeSetup coinSetup coinReaderProto) indepCoinFunc ∧
      ¬ GRealizes coinSetup coinReaderProto indepCoinFunc :=
  ⟨fun h => h.localize coinSetup_polyBounded,
    localizeSetup_coinReaderProto_realizes_indepCoinFunc,
    not_gRealizes_coinSetup⟩

end Cslib.Crypto.Protocols.UC
