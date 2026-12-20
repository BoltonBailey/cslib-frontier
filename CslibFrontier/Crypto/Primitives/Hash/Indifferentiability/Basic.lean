/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.PMF.WeightedCoupling

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Ring


/-!
# Indifferentiability Framework

This module defines the indifferentiability framework between a real construction `(C^P, P)` built
from an ideal primitive `P` and an ideal functionality with a stateful simulator `(F, S^F)` (after
[MaurerRennerHolenstein2004]; single-stage composition is tracked separately in `#3673`).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers `D` and simulators `S` are
  arbitrary probabilistic oracle programs; security guarantees are purely information-theoretic
  against query budgets (`IndiffDistinguisher.CostBounded`, `IndiffSimulator.QueryBounded`) with no
  computational runtime bounds on `D` or `S`.
* **`IndiffSimulator.QueryBounded`:** `S.QueryBounded qS` bounds the number of ideal-functionality
  `F`-queries made **per `P`-call** `S.sim p s` (ignoring private coins).
* **Citation status (unregistered framework step):** `[MaurerRennerHolenstein2004]` is cited as
  background from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not
  inspected locally, so no internal theorem, section, or page locators or `CslibFrontierResults/`
  registrations are claimed here (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.IndiffSpec`: the disjoint sum `(fun _ : HQuery => HDigest) ⊕ₒ
  (fun _ : PQuery => PResp)` of the public hash interface and the underlying primitive interface.
* `Cslib.Crypto.IndiffOracle`: a stateful probabilistic oracle with an initial state distribution,
  covering both eagerly sampled finite primitives (`indiffEagerUniformFunc`) and lazy
  infinite-domain random oracles (`indiffLazyUniformRO`).
* `Cslib.Crypto.IndiffConstruction`, `Cslib.Crypto.IndiffSimulator`,
  `Cslib.Crypto.IndiffDistinguisher`: constructions, stateful simulators querying `F`, and adaptive
  distinguishers with private randomness.
* `Cslib.Crypto.indiffRealGame`, `Cslib.Crypto.indiffIdealGame`, `Cslib.Crypto.indiffAdvantage`
  (and unfolding lemma `Cslib.Crypto.indiffAdvantage_eq`): real and ideal execution games and
  the indifferentiability distinguishing advantage.

## Main results

* `Cslib.Crypto.indiffRealGame_eagerOracle`: simplifies `indiffRealGame` against an eager
  ideal oracle to sampling `impl ← μ` and running `indiffRealFixed`.
* `Cslib.Crypto.indiffCoupledFrom_map_fst`, `Cslib.Crypto.indiffCoupled_bad_le`,
  `Cslib.Crypto.indiffCoupled_weighted`, `Cslib.Crypto.indiffAdvantage_le_of_coupled`:
  shared two-phase coupling marginal, quadratic bad-event, weighted consistency, and
  indifferentiability advantage lemmas reused across prefix-free Merkle–Damgård and Sponge.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Indifferentiability interfaces, oracles, constructions, and simulators -/

/-- The combined oracle specification exposed to an indifferentiability distinguisher: left
queries (`HQuery → HDigest`) address the hash interface (`C^P` or `F`), while right queries
(`PQuery → PResp`) address the primitive interface (`P` or `S^F`). -/
abbrev IndiffSpec (HQuery HDigest PQuery PResp : Type) : OracleSpec (HQuery ⊕ PQuery) :=
  (fun _ : HQuery => HDigest) ⊕ₒ (fun _ : PQuery => PResp)

/-- A stateful probabilistic oracle with an initial state distribution, covering both eagerly
sampled finite ideal primitives and lazily sampled random oracles on infinite domains. -/
structure IndiffOracle (Query Resp : Type) where
  /-- Internal state carrier. -/
  State : Type
  /-- Distribution of the initial state. -/
  init : PMF State
  /-- Stateful query handler. -/
  answer : Query → StateT State PMF Resp

/-- An oracle construction `C` answering each hash query in `HQuery` via queries to a primitive
`PQuery → PResp`. -/
abbrev IndiffConstruction (HQuery HDigest PQuery PResp : Type) :=
  HQuery → OracleComp (fun _ : PQuery => PResp) HDigest

/-- A stateful probabilistic simulator `S` answering primitive queries in `PQuery` with oracle
access to the ideal functionality `F : HQuery → HDigest`. -/
structure IndiffSimulator (HQuery HDigest PQuery PResp : Type) where
  /-- Internal simulator state. -/
  State : Type
  /-- Initial simulator state. -/
  init : State
  /-- Stateful simulator handler with private coins and oracle access to `F`. -/
  sim : PQuery → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) PResp

/-- An adaptive indifferentiability distinguisher with private randomness querying `IndiffSpec`. -/
abbrev IndiffDistinguisher (HQuery HDigest PQuery PResp : Type) :=
  ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool

/-- Query the left (hash / ideal functionality) interface of `IndiffSpec`. -/
@[expose] def indiffQueryH {HQuery HDigest PQuery PResp : Type} (x : HQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) HDigest :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inl x)

/-- Query the right (primitive / simulator) interface of `IndiffSpec`. -/
@[expose] def indiffQueryP {HQuery HDigest PQuery PResp : Type} (p : PQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) PResp :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inr p)

/-- Per-call query budget predicate for a simulator: every call `S.sim p s` makes at most `qS`
queries to the ideal functionality `F` (ignoring private coin draws). -/
@[expose] def IndiffSimulator.QueryBounded {HQuery HDigest PQuery PResp : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp) (qS : ℕ) : Prop :=
  ∀ p s, ProbOracleComp.IsQueryBounded (S.sim p s) qS

/-- Query budget predicate on a distinguisher's external calls (`HQuery ⊕ PQuery`), assigning zero
cost to private uniform draws. -/
@[expose] def IndiffDistinguisher.CostBounded {HQuery HDigest PQuery PResp : Type}
    (cost : HQuery ⊕ PQuery → ℕ)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) (Q : ℕ) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 0) cost) D Q

/-! ### Standard ideal oracles -/

/-- Eagerly sampled ideal primitive drawn from `μ` and answered deterministically by `eval`. -/
@[expose] noncomputable def indiffEagerOracle {Impl Query Resp : Type}
    (μ : PMF Impl) (eval : Impl → Query → Resp) : IndiffOracle Query Resp where
  State := Impl
  init := μ
  answer q impl := PMF.pure (eval impl q, impl)

/-- Eagerly sampled uniformly random function `f : Query → Resp`. -/
@[expose] noncomputable def indiffEagerUniformFunc (Query Resp : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Resp] [Nonempty Resp] :
    IndiffOracle Query Resp :=
  indiffEagerOracle (PMF.uniformOfFintype (Query → Resp)) (fun f q => f q)

/-- Lazily sampled uniformly random oracle `F : Query → Resp` (valid on infinite `Query`). -/
@[expose] noncomputable def indiffLazyUniformRO (Query Resp : Type)
    [DecidableEq Query] [Fintype Resp] [Nonempty Resp] : IndiffOracle Query Resp where
  State := RandomOracle.Cache (fun _ : Query => Resp)
  init := PMF.pure (fun _ => none)
  answer := RandomOracle.answer (fun _ => PMF.uniformOfFintype Resp)

/-! ### Real and ideal indifferentiability games -/

/-- Stateful handler for the real world `(C^P, P)` on state `P.State`. -/
@[expose] noncomputable def indiffRealHandler {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT P.State PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler (fun x => interpret P.answer (C x)) P.answer)

/-- Real indifferentiability game: run distinguisher `D` against `(C^P, P)`. -/
@[expose] noncomputable def indiffRealGame {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  P.init.bind fun s₀ => ((interpret (indiffRealHandler C P) D).run s₀).map Prod.fst

/-- Run `D` against a fixed deterministic primitive `eval` in the real world. -/
@[expose] noncomputable def indiffRealFixed {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (eval : PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  interpret (sumHandler ProbComp.unifOracle
    (sumHandler (fun x => interpret (fun p => PMF.pure (eval p)) (C x))
      (fun p => PMF.pure (eval p)))) D

/-- On an eager ideal primitive `indiffEagerOracle μ eval`, `indiffRealGame` samples `impl ← μ`
and runs `D` (with its private uniform coins) against the deterministic primitive `eval impl`. -/
theorem indiffRealGame_eagerOracle {Impl HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffRealGame C (indiffEagerOracle μ eval) D =
      μ.bind (fun impl => indiffRealFixed C (eval impl) D) := by
  unfold indiffRealGame indiffRealFixed
  dsimp only [indiffEagerOracle]
  congr 1
  funext impl
  let h : (q : ℕ ⊕ (HQuery ⊕ PQuery)) → Impl →
      PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
    fun q s => sumHandler ProbComp.unifOracle
      (sumHandler (fun x => interpret (fun p => PMF.pure (eval s p)) (C x))
        (fun p => PMF.pure (eval s p))) q
  have hro : indiffRealHandler C (indiffEagerOracle μ eval) =
      fun q (s : Impl) => (fun a => (a, s)) <$> h q s := by
    funext q s
    rcases q with n | (x | p)
    · simp only [indiffRealHandler, h, sumHandler, StateT.lift, bind_pure_comp]; rfl
    · have h1 := run_interpret_readOnly (fun p (s : Impl) => PMF.pure (eval s p)) (C x) s
      have h2 : (fun (p : PQuery) (s : Impl) => (fun a => (a, s)) <$> PMF.pure (eval s p)) =
          (fun p (s : Impl) => PMF.pure (eval s p, s)) :=
        funext fun p => funext fun s => PMF.pure_map (fun a => (a, s)) (eval s p)
      rw [h2] at h1
      exact h1
    · exact (PMF.pure_map (fun a => (a, s)) (eval s p)).symm
  have hstep : (interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl =
      (fun a => (a, impl)) <$> interpret (fun q => h q impl) D :=
    (congrArg (fun f => (interpret (m := StateT Impl PMF) f D).run impl) hro).trans
      (run_interpret_readOnly h D impl)
  change ((interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl).map Prod.fst = _
  rw [hstep]
  change ((interpret (fun q => h q impl) D).map (·, impl)).map Prod.fst = _
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Stateful handler for the ideal world `(F, S^F)` on joint state `F.State × S.State`. -/
@[expose] noncomputable def indiffIdealHandler {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT (F.State × S.State) PMF
        (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler
      (fun x st => (F.answer x st.1).map fun (y, f') => (y, (f', st.2)))
      (fun p st =>
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
          (S.sim p st.2)).run st.1).map fun ((r, s'), f') => (r, (f', s'))))

/-- Ideal indifferentiability game: run distinguisher `D` against `(F, S^F)`. -/
@[expose] noncomputable def indiffIdealGame {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  F.init.bind fun f₀ =>
    ((interpret (indiffIdealHandler F S) D).run (f₀, S.init)).map Prod.fst

/-- Indifferentiability distinguishing advantage `|Pr[Real = true] - Pr[Ideal = true]|`,
defined as the real coercion of `Cslib.Crypto.Game.advantage`. -/
@[expose] noncomputable def indiffAdvantage {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : ℝ :=
  (Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) : ℝ)

/-- Expand `indiffAdvantage` as `|Pr[Real = true] - Pr[Ideal = true]|`. -/
theorem indiffAdvantage_eq {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffAdvantage C P F S D =
      |(indiffRealGame C P D true).toReal - (indiffIdealGame F S D true).toReal| := by
  rw [indiffAdvantage, Game.coe_advantage]
  rfl

/-! ### Shared two-phase coupling machinery -/

/-- Marginalizing the first component after a Phase 2 completion that preserves `out` recovers
the Phase 1 output marginal. -/
theorem indiffCoupledFrom_map_fst {α β σ : Type}
    (phase1 : PMF (α × σ)) (phase2 : σ → PMF (β × σ)) :
    (phase1.bind fun (out, st₁) => (phase2 st₁).map fun (_, st₂) => (out, st₂)).map Prod.fst =
      phase1.map Prod.fst := by
  rw [PMF.map_bind]
  have hconst : (fun x : α × σ => ((phase2 x.2).map fun (_, st₂) => (x.1, st₂)).map Prod.fst) =
      fun x => PMF.pure x.1 := funext fun x => by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  rw [hconst]
  rfl

/-- Monotonicity of `(bad, table, cacheF)` across a two-phase coupled execution when preserved by
every Phase 1 handler transition and by Phase 2. -/
theorem indiffCoupledFrom_mono {HQuery HDigest PQuery PResp σ α β : Type}
    (handler : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (phase2 : σ → PMF (Unit × σ))
    (bad : σ → Bool) (table : σ → List α) (cacheF : σ → List β)
    (hstep : ∀ q s a s', (a, s') ∈ (handler q s).support →
      (bad s = true → bad s' = true) ∧
        (∀ e ∈ table s, e ∈ table s') ∧ (∀ e ∈ cacheF s, e ∈ cacheF s'))
    (hphase2 : ∀ s x, x ∈ (phase2 s).support →
      (bad s = true → bad x.2 = true) ∧
        (∀ e ∈ table s, e ∈ table x.2) ∧ (∀ e ∈ cacheF s, e ∈ cacheF x.2))
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) (s0 st' : σ) (b : Bool)
    (hmem : (b, st') ∈ (((interpret handler D).run s0).bind fun (out, st₁) =>
      (phase2 st₁).map fun (_, st₂) => (out, st₂)).support) :
    (bad s0 = true → bad st' = true) ∧
      (∀ e ∈ table s0, e ∈ table st') ∧ (∀ e ∈ cacheF s0, e ∈ cacheF st') := by
  rw [PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨out, st₁⟩, h1, h2⟩ := hmem
  rw [PMF.mem_support_map_iff] at h2
  obtain ⟨⟨_, st₂⟩, h2, heq⟩ := h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have h1m := run_interpret_invariant handler
    (fun s => (bad s0 = true → bad s = true) ∧
      (∀ e ∈ table s0, e ∈ table s) ∧ (∀ e ∈ cacheF s0, e ∈ cacheF s))
    (fun q s hs a s' hp =>
      let h := hstep q s a s' hp
      ⟨fun hb => h.1 (hs.1 hb), fun e he => h.2.1 e (hs.2.1 e he),
        fun e he => h.2.2 e (hs.2.2 e he)⟩)
    D s0 ⟨id, fun _ h => h, fun _ h => h⟩ out st₁ h1
  have h2m := hphase2 st₁ ((), st₂) h2
  exact ⟨fun hb => h2m.1 (h1m.1 hb), fun e he => h2m.2.1 e (h1m.2.1 e he),
    fun e he => h2m.2.2 e (h1m.2.2 e he)⟩

/-- Phase 1 good-invariant extraction for a two-phase coupled execution: any supported terminal
state with `bad = false` comes from a Phase 1 intermediate state with `bad = false` satisfying
any `bad = false`-guarded Phase 1 invariant `Inv`. -/
theorem indiffCoupledFrom_good_phase1 {HQuery HDigest PQuery PResp σ : Type}
    (handler : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (phase2 : σ → PMF (Unit × σ)) (bad : σ → Bool) (Inv : σ → Prop)
    (hstep_bad : ∀ q s a s', (a, s') ∈ (handler q s).support → bad s = true → bad s' = true)
    (hphase2_bad : ∀ s x, x ∈ (phase2 s).support → bad s = true → bad x.2 = true)
    (hstep_inv : ∀ q s a s', (a, s') ∈ (handler q s).support →
      bad s = false → Inv s → bad s' = false → Inv s')
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) {s0 st : σ} {b : Bool}
    (hinit : Inv s0)
    (hmem : (b, st) ∈ (((interpret handler D).run s0).bind fun (out, st₁) =>
      (phase2 st₁).map fun (_, st₂) => (out, st₂)).support)
    (hbad : bad st = false) :
    ∃ st₁, (b, st₁) ∈ ((interpret handler D).run s0).support ∧
      ((), st) ∈ (phase2 st₁).support ∧ bad st₁ = false ∧ Inv st₁ := by
  rw [PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨out, st₁⟩, h1, h2⟩ := hmem
  rw [PMF.mem_support_map_iff] at h2
  obtain ⟨⟨_, st₂⟩, h2, heq⟩ := h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hb1 : bad st₁ = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion ((hphase2_bad st₁ ((), st₂) h2 hb).symm.trans hbad)
  refine ⟨st₁, h1, h2, hb1, (run_interpret_invariant handler (fun s => bad s = false → Inv s)
    (fun q s hs a s' hp hs' =>
      let hsb : bad s = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hstep_bad q s a s' hp hb).symm.trans hs')
      hstep_inv q s a s' hp hsb (hs hsb) hs')
    D s0 (fun _ => hinit) out st₁ h1) hb1⟩

/-- Uniform draw collision bound against `initVal` and two projections of an association
table `T`. -/
theorem toOuterMeasure_uniformOfFintype_touched_le {α β γ V : Type}
    [Fintype V] [Nonempty V]
    (initVal : V) (proj₁ proj₂ : α → V) (T : List α)
    (out : V → β) (F : V → γ) (bad : γ → Prop)
    (hbad : ∀ v, bad (F v) → v = initVal ∨ ∃ p ∈ T, proj₁ p = v ∨ proj₂ p = v) :
    ((PMF.uniformOfFintype V).map fun v => (out v, F v)).toOuterMeasure {x | bad x.2} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  have hsub : (Finset.univ.filter fun v : V => v ∈ (fun v => (out v, F v)) ⁻¹' {x | bad x.2}) ⊆
      ({initVal} ∪ (T.map proj₁).toFinset) ∪ (T.map proj₂).toFinset := by
    intro v hv
    rcases hbad v (Finset.mem_filter.mp hv).2 with rfl | ⟨p, hp, rfl | rfl⟩
    · simp
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ({initVal} ∪ (T.map proj₁).toFinset) (T.map proj₂).toFinset
  have h3 := Finset.card_union_le {initVal} (T.map proj₁).toFinset
  have h4 : (T.map proj₁).toFinset.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have h5 : (T.map proj₂).toFinset.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  simp only [Finset.card_singleton] at h3
  exact_mod_cast (show _ ≤ 2 * T.length + 1 by omega)

/-- Two-phase quadratic bad-event bound for coupled indifferentiability executions whose `H` calls
defer `hCost m` work to Phase 2 and whose `P` calls incur per-step collision probability
`(2 * tableLen + 1) * δ` while growing `tableLen` by at most `1`. -/
theorem indiffCoupled_bad_le {HQuery HDigest PQuery PResp σ : Type}
    (hCost : HQuery → ℕ)
    (handler : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (phase2 : List HQuery → StateT σ PMF Unit)
    (bad : σ → Bool) (tableLen : σ → ℕ) (hQueries : σ → List HQuery) (δ : ℝ≥0∞)
    (hunif : ∀ n, handler (.inl n) = StateT.lift (ProbComp.unifOracle n))
    (hH_bad : ∀ m st, bad st = false →
      (handler (.inr (.inl m)) st).toOuterMeasure {x | bad x.2 = true} = 0)
    (hH_grow : ∀ m st, bad st = false → ∀ y ∈ (handler (.inr (.inl m)) st).support,
      tableLen y.2 ≤ tableLen st ∧ hQueries y.2 = m :: hQueries st)
    (hP_bad : ∀ p st, bad st = false →
      (handler (.inr (.inr p)) st).toOuterMeasure {x | bad x.2 = true} ≤
        (2 * tableLen st + 1 : ℕ) * δ)
    (hP_grow : ∀ p st, bad st = false → ∀ y ∈ (handler (.inr (.inr p)) st).support,
      tableLen y.2 ≤ tableLen st + 1 ∧ hQueries y.2 = hQueries st)
    (hP2_bad : ∀ ms st, bad st = false →
      ((phase2 ms).run st).toOuterMeasure {x | bad x.2 = true} ≤
        ((ms.map hCost).sum * (2 * tableLen st + (ms.map hCost).sum) : ℕ) * δ)
    {D : IndiffDistinguisher HQuery HDigest PQuery PResp} {Q : ℕ}
    (hQ : D.CostBounded (fun | .inl m => hCost m | .inr _ => 1) Q)
    (st : σ) (hs : bad st = false) :
    (((interpret handler D).run st).bind fun (out, st₁) =>
        ((phase2 (hQueries st₁)).run st₁).map fun (_, st₂) => (out, st₂)).toOuterMeasure
        {x | bad x.2 = true} ≤
      ((Q + ((hQueries st).map hCost).sum) *
        (2 * tableLen st + Q + ((hQueries st).map hCost).sum) : ℕ) * δ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [run_interpret_pure, pmf_norm, PMF.toOuterMeasure_map_apply]
    exact (hP2_bad (hQueries st) st hs).trans (by gcongr <;> omega)
  | liftBind q cont a _ ih =>
    simp only [run_interpret_bind, run_interpret_query, pmf_norm]
    set L : ℕ := ((hQueries st).map hCost).sum
    rcases q with n | (m | p)
    · simp only [hunif, StateT.lift, Sum.elim_inl, Nat.add_zero, pmf_norm]
      refine (Probability.PMF.toOuterMeasure_bind_le_add (ProbComp.unifOracle n) _ ∅ _ _
        fun i _ _ => ih i st hs).trans_eq (by simp [L])
    · refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {x | bad x.2 = true} _ _
        fun y hmem hy => ?_).trans_eq (by rw [hH_bad m st hs, zero_add])
      obtain ⟨ht, hq⟩ := hH_grow m st hs y hmem
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
      rw [hq, List.map_cons, List.sum_cons]
      have halg : (a + (hCost m + L)) * (2 * tableLen st + a + (hCost m + L)) =
          (a + hCost m + L) * (2 * tableLen st + (a + hCost m) + L) := by ring
      calc
        _ ≤ ((a + (hCost m + L)) * (2 * tableLen st + a + (hCost m + L)) : ℕ) * δ := by gcongr
        _ = _ := by rw [halg]; rfl
    · set M' : ℕ := (a + L) * (2 * (tableLen st + 1) + a + L)
      have halg : (2 * tableLen st + 1) + M' =
          (a + 1 + L) * (2 * tableLen st + (a + 1) + L) := by dsimp [M']; ring
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {x | bad x.2 = true} _
        ((M' : ℝ≥0∞) * δ) fun y hmem hy => ?_).trans
          ((add_le_add (hP_bad p st hs) le_rfl).trans
            (by rw [← add_mul, ← Nat.cast_add, halg]; rfl))
      obtain ⟨ht, hq⟩ := hP_grow p st hs y hmem
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
      rw [hq]
      simp only [M']
      gcongr

open scoped Classical in
/-- Two-phase weighted consistency tower for coupled indifferentiability executions: by induction
on the distinguisher `D`, the final weighted support sum over consistent states yielding `b` is
bounded by `indiffRealFixed C eval D b * stepW st`. -/
theorem indiffCoupled_weighted {HQuery HDigest PQuery PResp σ : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (eval : PQuery → PResp) (evalH : HQuery → HDigest)
    (hC : ∀ m, interpret (fun p => PMF.pure (eval p)) (C m) = PMF.pure (evalH m))
    (handler : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (phase2 : σ → PMF (Unit × σ))
    (Consistent : σ → Prop) (finalW stepW : σ → ℝ≥0∞)
    (ValidQ : HQuery ⊕ PQuery → Prop)
    (hunif : ∀ n, handler (.inl n) = StateT.lift (ProbComp.unifOracle n))
    (hphase2 : ∀ st, Consistent st →
      Probability.PMF.weightedSupportSum (phase2 st) (fun x => Consistent x.2)
        (fun x => finalW x.2) ≤ stepW st)
    (hback : ∀ q' st, Consistent st → ValidQ q' →
      ∀ y1 y2, (y1, y2) ∈ (handler (.inr q') st).support →
      ∀ (cont : IndiffSpec HQuery HDigest PQuery PResp q' →
          IndiffDistinguisher HQuery HDigest PQuery PResp) (b : Bool) x2,
        (b, x2) ∈ (((interpret handler (cont y1)).run y2).bind fun (out, st₁) =>
          (phase2 st₁).map fun (_, st₂) => (out, st₂)).support →
        Consistent x2 →
        Consistent y2 ∧
          y1 = Sum.casesOn (motive := IndiffSpec HQuery HDigest PQuery PResp) q' evalH eval)
    (hstep : ∀ q' st, Consistent st → ValidQ q' →
      ∀ (c : ℝ≥0∞) (g : IndiffSpec HQuery HDigest PQuery PResp q' × σ → ℝ≥0∞),
        (∀ y ∈ (handler (.inr q') st).support, Consistent y.2 →
          y.1 = Sum.casesOn (motive := IndiffSpec HQuery HDigest PQuery PResp) q' evalH eval →
          g y ≤ c * stepW y.2) →
        Probability.PMF.weightedSupportSum (handler (.inr q') st)
          (fun y => Consistent y.2 ∧
            y.1 = Sum.casesOn (motive := IndiffSpec HQuery HDigest PQuery PResp) q' evalH eval)
          g ≤ c * stepW st)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp)
    (hD : QueriesSatisfy (Sum.elim (fun _ => True) ValidQ) D)
    (b : Bool) (st : σ) (hc : Consistent st) :
    Probability.PMF.weightedSupportSum
        (((interpret handler D).run st).bind fun (out, st₁) =>
          (phase2 st₁).map fun (_, st₂) => (out, st₂))
        (fun x => x.1 = b ∧ Consistent x.2) (fun x => finalW x.2) ≤
      indiffRealFixed C eval D b * stepW st := by
  induction D using OracleComp.induction generalizing st with
  | pure a =>
    unfold indiffRealFixed
    simp only [interp_norm, pmf_norm, Probability.PMF.weightedSupportSum_map]
    by_cases hab : b = a
    · subst hab
      rw [PMF.pure_apply_self, one_mul]
      exact (Probability.PMF.weightedSupportSum_mono (fun _ _ h => h.2)
        (fun _ _ _ => le_rfl)).trans (hphase2 st hc)
    · rw [PMF.pure_apply_of_ne _ _ hab, zero_mul]
      exact le_of_eq (tsum_eq_zero_iff.mpr fun x => by
        split_ifs with h
        · exact absurd h.1.symm hab
        · exact mul_zero _)
  | query_bind q cont ih =>
    have hqD := QueriesSatisfy.liftBind_iff.mp hD
    rw [PFunctor.FreeM.bind_eq_bind]
    have heq : (((interpret handler (query q >>= cont)).run st).bind fun (out, st₁) =>
          (phase2 st₁).map fun (_, st₂) => (out, st₂)) =
        (handler q st).bind fun y =>
          ((interpret handler (cont y.1)).run y.2).bind fun (out, st₁) =>
            (phase2 st₁).map fun (_, st₂) => (out, st₂) := by
      simp only [interp_norm, pmf_norm]
      rfl
    rw [heq]
    rcases q with n | q'
    · have hreal : indiffRealFixed C eval
          (Bind.bind (m := ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp))
            (OracleComp.query (.inl n)) cont) b =
          ((ProbComp.unifOracle n).bind fun i => indiffRealFixed C eval (cont i)) b := by
        simp only [indiffRealFixed, interp_norm, pmf_norm]
      have hst : handler (.inl n) st = (ProbComp.unifOracle n).map (·, st) := by
        simp only [hunif, StateT.lift, pmf_norm, PMF.map]
      rw [hreal, hst, PMF.bind_map]
      refine (Probability.PMF.weightedSupportSum_bind_le (ProbComp.unifOracle n) _
        (fun _ => True) _ _ (fun i => indiffRealFixed C eval (cont i) b * stepW st)
        (fun _ _ _ _ _ => trivial) (fun i _ _ => ih i (hqD.2 i) st hc)).trans ?_
      rw [Probability.PMF.weightedSupportSum_univ_eq, PMF.bind_apply, ← ENNReal.tsum_mul_right]
      exact le_of_eq (tsum_congr fun i => by rw [mul_assoc])
    · let ans : IndiffSpec HQuery HDigest PQuery PResp q' :=
        Sum.casesOn (motive := IndiffSpec HQuery HDigest PQuery PResp) q' evalH eval
      have hreal : indiffRealFixed C eval
          (Bind.bind (m := ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp))
            (OracleComp.query (.inr q')) cont) b =
          indiffRealFixed C eval (cont ans) b := by
        cases q' <;> simp only [indiffRealFixed, ans, interp_norm, pmf_norm, hC]
      rw [hreal]
      refine (Probability.PMF.weightedSupportSum_bind_le (handler (.inr q') st) _
        (fun y => Consistent y.2 ∧ y.1 = ans) _ _
        (fun y => indiffRealFixed C eval (cont y.1) b * stepW y.2)
        (fun ⟨y1, y2⟩ hy ⟨xb, x2⟩ hx hxcons => by
          rcases hxcons with ⟨rfl, hxcons⟩
          exact hback q' st hc hqD.1 y1 y2 hy cont xb x2 hx hxcons)
        (fun y _ hy => ih y.1 (hqD.2 y.1) y.2 hy.1)).trans ?_
      exact hstep q' st hc hqD.1 (indiffRealFixed C eval (cont ans) b)
        (fun y => indiffRealFixed C eval (cont y.1) b * stepW y.2) fun y _ _ hy1 => by
          rw [hy1]

open scoped Classical in
/-- Derive the `Q² / card` indifferentiability bound from a coupled execution `pCoupled` whose
marginal matches the ideal game, whose good supported states extend with weight `w`, and whose
weighted sum is dominated by `indiffRealFixed`. -/
theorem indiffAdvantage_le_of_coupled {Impl HQuery HDigest PQuery PResp σ : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (F : IndiffOracle HQuery HDigest) (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp)
    (pCoupled : PMF (Bool × σ)) (bad : σ → Prop) (agrees Consistent : Impl → σ → Prop)
    (w : σ → ℝ≥0∞) {Q card : ℕ} (hcard : 0 < card)
    (hmarg : pCoupled.map Prod.fst = indiffIdealGame F S D)
    (hext : ∀ b s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hcons : ∀ b s f, (b, s) ∈ pCoupled.support → ¬bad s → agrees f s → Consistent f s)
    (hweight : ∀ f b,
      Probability.PMF.weightedSupportSum pCoupled (fun x => x.1 = b ∧ Consistent f x.2)
        (fun x => w x.2) ≤ indiffRealFixed C (eval f) D b)
    (hbad : pCoupled.toOuterMeasure {x | bad x.2} ≤ ((Q ^ 2 : ℕ) : ℝ≥0∞) * (card : ℝ≥0∞)⁻¹) :
    indiffAdvantage C (indiffEagerOracle μ eval) F S D ≤ (Q : ℝ) ^ 2 / card := by
  rw [indiffAdvantage_eq, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤
        (μ.bind fun f => indiffRealFixed C (eval f) D) b := by
    refine Probability.PMF.toOuterMeasure_good_le_of_weighted μ
      (fun f => indiffRealFixed C (eval f) D) pCoupled bad agrees w b (hext b) fun f => ?_
    refine le_trans ?_ (hweight f b)
    unfold Probability.PMF.weightedSupportSum
    rw [tsum_prod', tsum_eq_single b]
    · refine tsum_le_tsum fun s => ?_
      by_cases hsupp : (b, s) ∈ pCoupled.support
      · split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨rfl, hcons b s f hsupp h1.1 h1.2⟩ h2
        · exact zero_le
        · exact zero_le
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
    · intro c hc
      exact tsum_eq_zero_iff.mpr fun s => by simp [hc]
  have hdiff := Probability.PMF.abs_sub_le_of_good_le _ _ pCoupled bad hmarg hdom
  have hc0 : (card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  ennreal_to_real at hbad
  push_cast at hbad
  rw [← div_eq_mul_inv] at hbad
  exact hdiff.trans hbad

end Cslib.Crypto
