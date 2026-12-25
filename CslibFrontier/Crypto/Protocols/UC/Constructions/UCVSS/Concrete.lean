/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Realize
import CslibFrontier.Crypto.Protocols.UC.Functionality.VSSConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete UC Security of Feldman VSS (`UCVSS`)

This module proves both the constant `1 / 2` impossibility against `fvssHiding` and the exact
`0`-error realization of `fvssCommitted` for `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) in the statistical,
call-bounded, static-corruption, pull-only UC execution model (`ConcreteCalls.lean`, `#6043`,
`#11047`):

* **Originality:** The concrete `4`-call distinguisher against `fvssHiding` and the concrete
  `0`-error realization/composition theorems against `fvssCommitted` (via `vssSim` in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Realize.lean`) are new formalizations in
  this library for the call-bounded UC framework (`ConcreteCalls`), using the Shamir
  interpolation-in-the-exponent and linearity identities of [BonehShoup2023] (Section 22.1.1,
  Lemma 22.1 and Corollary 22.2, pp. 928-929, and Section 22.5.2, pp. 977-978) and complementing
  [Canetti2020], Feldman's VSS scheme [Feldman1987], and [Shamir1979]. Call budgets count external
  oracle queries and private random samples only; local computation and message sizes remain
  unbounded.

## Model and scope

* **Statistical, call-bounded port model (`#6043`, `#11047`).** Participants have unbounded local
  computation; computational polynomial-time execution remains open in `#11047`.
  Corruptions `C : Finset (Fin n)` are static, party counts `n` and single-session structure are
  fixed, and message delivery is pull-only.
* **Constant `1 / 2` separation against `fvssHiding`:** because `vssProtocol` publicly broadcasts
  Feldman commitment `s • g` on `commitBcast` during `stepDealer`, the `4`-call `2`-secret
  environment `commitLeakEnv` distinguishes `vssProtocol` from `(fvssHiding, S)` with exact
  advantage `1 / 2` for every simulator `S`, refuting `Game.IndistinguishableWithin`,
  `UC.EmulatesDummyWithin`, `UC.RealizesWithin`, and `UC.Realizes` of `fvssHiding`.
* **Exact `0`-error realization of `fvssCommitted` and early-open limitation (`#11047`):** positive
  UC emulation of `vssProtocol` targets `fvssCommitted` using the `2`-call dummy simulator `vssSim`
  (`compSim (vssSim ...) A` uses at most `3 * qA + 2` calls and
  `compSim (hybridSim (vssSim ...)) A` uses at most `4 * qA + 3` calls per outer query for any
  `qA`-bounded adversary `A`, following from `vssSim_isBounded` via `Machine.IsBounded.comp` and
  `hybridSim_isBounded_at`). Because `fvssCommitted`
  leaks `s • g` and over a field with `g ≠ 0` scalar multiplication `s ↦ s • g` is injective, the
  leakage `s • g` determines `s` in this unbounded-computation statistical model, so these
  theorems establish UC agreement, binding, and correct reconstruction rather than statistical
  secrecy of `s`. Moreover, `fvssCommitted` in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean` flips `honestOpen := true`
  (unlocking `openedSecret` and `.deliverOpen`) on the **first single honest `.openReq`** after
  `.deliverDeal` without tracking a threshold `t` in the functionality itself, giving full
  `(n, t)`-threshold privacy (no leakage beyond `s • g`, which uniquely determines `s` when
  `g ≠ 0` in this unbounded-computation statistical model) during dealing and at maximal
  corruption `C.card = t`, and strictly weaker partial-reconstruction privacy when `C.card < t`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakTest`: `4`-call Feldman commitment-leakage
  distinguisher against `fvssHiding`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.ucWithinCalls_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv_polyBounded`: constant `4`-call budgets for
  `commitLeakEnv` and `commitLeakTest`.
* `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_vssProtocol_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_fvssHiding_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.advantage_vssProtocol_fvssHiding_commitLeakTest`: exact `1`
  vs. `1 / 2` success probabilities and exact `1 / 2` distinguishing advantage for
  `commitLeakTest` against any simulator.
* `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_indistinguishableWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_emulatesDummyWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizesWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizes_fvssHiding`: concrete and asymptotic
  impossibility of realizing `fvssHiding` when `g ≠ 0`.
* `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compSim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_threshold_indistinguishableWithin`:
  concrete `0`-error UC realization and single-session composition for `vssProtocol` against
  `fvssCommitted`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 22.1.1, Lemma 22.1 and Corollary 22.2 (pp. 928-929), and
  Section 22.5.2 (pp. 977-978).
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret Sharing*][Feldman1987],
  pp. 427-438.
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Constant `1 / 2` separation between `vssProtocol` and `fvssHiding` -/

section HidingImpossibility

/-- Post-deal query suffix of `commitLeakEnv` checking `C_vec 0 = g`. -/
private def commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) :
    ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))) Bool := do
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  return match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false

/-- Four-call UC distinguisher against `fvssHiding` (`C = ∅`): samples a uniform coin `b`, deals
`if b then 1 else 0` to `dealer`, activates `stepDealer`, reads the Feldman commitment vector on
`commitB .poll`, and guesses whether `C_vec 0 = g` matches `b`. -/
@[expose] def commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) := fun _ _ => do
  let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (k.val = 0)
  let _ ← queryParty dealer (.deal (if b then 1 else 0))
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  let pred : Bool := match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false
  return decide (pred = b)

/-- Concrete `UCTest` bundling `C = ∅`, `commitLeakEnv`, and empty auxiliary input. -/
@[expose] def commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    UCTest n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) where
  corrupted := ∅
  env := commitLeakEnv n dealer F G t g
  aux := []

private theorem isCostBounded_commitLeakEnv {n : ℕ} {F G : Type} {t : ℕ}
    (cost : (ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) → ℕ)
    (h1 : ∀ x, cost x ≤ 1) [Field F] [DecidableEq G] (dealer : Fin n) (g : G) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsCostBounded cost (commitLeakEnv n dealer F G t g κ z) 4 := by
  have hq (q : ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) :
      OracleComp.IsCostBounded (spec := probOracleSpec (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)))) cost (OracleComp.query q) 1 :=
    (OracleComp.IsCostBounded.query q).mono (h1 q)
  dsimp only [commitLeakEnv, queryParty, queryAdv, ProbOracleComp.sample, ProbComp.unifFin,
    ProbOracleComp.query]
  rw [OracleComp.substitute_query]
  exact (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `commitLeakTest` satisfies `ucWithinCalls κ 4` for every `κ`. -/
theorem ucWithinCalls_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) :
    ucWithinCalls κ 4 (commitLeakTest n dealer F G t g) :=
  isCostBounded_commitLeakEnv (fun _ => 1) (fun _ => le_rfl) dealer g κ []

/-- `commitLeakEnv` has constant polynomial budget `Polynomial.C 4`. -/
theorem commitLeakEnv_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) :
    (commitLeakEnv n dealer F G t g).PolyBounded (Polynomial.C 4) := fun κ z => by
  rw [Polynomial.eval_C]
  exact isCostBounded_commitLeakEnv _ (fun x => by cases x <;> decide) dealer g κ z

private theorem eval_vssProtocol_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) :
    ucDummyGame (vssProtocol n dealer F G params g codec)
      (commitLeakTest n dealer F G params.threshold g) κ = PMF.pure true := by
  let stN₀ := VSSNetState.init n dealer F G params.threshold κ ∅
  let P := corruptRouter (∅ : Finset (Fin n)) (vssProtocol n dealer F G params g codec κ ∅)
  let s₀ : P.State := (({} : VSSHybridState n F G params), stN₀)
  dsimp only [ucDummyGame, ucGame, commitLeakTest]
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure P _ (ProbComp.eval_pure s₀)]
  dsimp only [commitLeakEnv]
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  drop_uniform with k
  set b : Bool := decide (k.val = 0)
  set s : F := if b then 1 else 0
  let st₁ : P.State := (({ dealerInput := some s } : VSSHybridState n F G params), stN₀)
  let st₂ (r : Shamir.Randomness params) : P.State :=
    stepDealerWithRand dealer params g codec r s { dealerInput := some s } stN₀
  have hp1 : Machine.closeEval ((P.handle (.inl (dealer, .deal s))).run s₀) =
      PMF.pure (none, st₁) :=
    (closeEval_real_party dealer params g codec κ ∅ dealer (.deal s) {} stN₀).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte, decide_true, Option.isNone_none, Bool.not_false,
        Bool.and_self, st₁]
      rfl)
  have hp2 : Machine.closeEval ((P.handle (.inr (.inr (.inl .stepDealer)))).run st₁) =
      PMF.map (fun r => (Sum.inr (Sum.inl VSSHybridNetR.ack), st₂ r))
        (ProbComp.uniform (Shamir.Randomness params)).eval :=
    (closeEval_real_stepDealer dealer params g codec κ ∅
      ({ dealerInput := some s } : VSSHybridState n F G params) stN₀).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte, Bool.false_eq_true, st₂]
      rfl)
  have hp3 (r : Shamir.Randomness params) :
      Machine.closeEval ((P.handle (.inr (.inr (.inr (.inr (.commitB .poll)))))).run (st₂ r)) =
      PMF.pure (.inr (.inr (.inr (.commitR
        (.status (some (Shamir.Feldman.commit params g r s)) none ∅)))), st₂ r) :=
    (closeEval_real_subNet dealer params g codec κ ∅ (.inr (.commitB .poll))
      (st₂ r).1 (st₂ r).2).trans (by
      change PMF.pure (Sum.inr (Sum.inr (Sum.inr (VSSNetBackR.commitR
        (.status (st₂ r).2.commitBcast.submitted (st₂ r).2.commitBcast.outcome
          (st₂ r).2.commitBcast.delivered)))), st₂ r) = _
      simp [st₂, stepDealerWithRand, stN₀, VSSNetState.init, VSSNetState.onInput,
        BroadcastState.onInput])
  have hres (r : Shamir.Randomness params) :
      decide (decide (Shamir.Feldman.commit params g r s 0 = g) = b) = true := by
    change decide (decide ((s • g) = g) = b) = true
    cases hb : b <;> simp [s, hb, zero_smul, one_smul, hg.symm]
  uc_norm [hp1, hp2]
  drop_uniform with r
  uc_norm [hp3 r, hres r]

/-- On `vssProtocol` with `g ≠ 0` and `C = ∅`, `commitLeakTest` succeeds with probability `1`. -/
theorem succProbability_vssProtocol_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 := by
  simp [eval_vssProtocol_commitLeakTest n dealer F G params hg codec κ, Game.succProbability]

private theorem queriesSatisfy_commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) (f : Bool → Bool) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq ∅) (f <$> commitLeakPredProg n F G t g) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  dsimp only [ProbOracleComp.QueriesSatisfy, commitLeakPredProg, queryAdv, ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
    (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono le_rfl).mono le_rfl <;>
    exact (OracleComp.IsCostBounded.query _).mono
      (by split_ifs with h <;> first | exact le_rfl | exact False.elim (h trivial))

private theorem eval_exec_map {n : ℕ} {In Out NQ NR AQ AR : Type}
    (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR AQ AR)
    (C : Finset (Fin n)) (Z : Environment n In Out AQ AR) (f : Bool → Bool)
    (κ : ℕ) (z : List Bool) :
    (exec π A C (fun k w => f <$> Z k w) κ z).eval =
      (exec π A C Z κ z).eval.map f := by
  dsimp only [exec, Machine.run, Machine.link]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.runFrom_map,
    Functor.map_map, Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
    PMF.map_comp]
  rfl

private theorem eval_fvssHiding_commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    ∃ μ : PMF Bool,
      ucGame (fvssHiding n dealer F).toProtocol S (commitLeakTest n dealer F G t g) κ =
        μ.bind fun pred =>
          (ProbComp.unifFin 1).eval.map fun k => decide (pred = decide (k.val = 0)) := by
  let predEnv : Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) :=
    fun _ _ => commitLeakPredProg n F G t g
  let μ : PMF Bool :=
    (exec (fvssHiding n dealer F).toProtocol S ∅
      (vssDealEnv dealer (fun _ => (0 : F)) predEnv) κ []).eval
  refine ⟨μ, ?_⟩
  dsimp only [ucGame, commitLeakTest, commitLeakEnv, exec]
  rw [Machine.eval_run_sample_bind]
  trans ((ProbComp.unifFin 1).eval.bind fun k =>
      μ.map fun pred => decide (pred = decide (k.val = 0)))
  · refine congrArg (PMF.bind (ProbComp.unifFin 1).eval) (funext fun k => ?_)
    let f : Bool → Bool := fun pred => decide (pred = decide (k.val = 0))
    refine (congrArg
      (fun p => ((execMachine (fvssHiding n dealer F).toProtocol S κ ∅).run p).eval)
      (show _ = vssDealEnv dealer (fun _ => if decide (k.val = 0) then (1 : F) else 0)
          (fun _ _ => f <$> commitLeakPredProg n F G t g) κ [] by
        simp only [vssDealEnv, commitLeakPredProg, f, map_bind, map_pure]
        rfl)).trans ?_
    change (exec (fvssHiding n dealer F).toProtocol S ∅
      (vssDealEnv dealer (fun _ => if decide (k.val = 0) then (1 : F) else 0)
        (fun _ _ => f <$> commitLeakPredProg n F G t g)) κ []).eval = μ.map f
    rw [exec_fvss_dealEnv_eq dealer (fun (_ : F) => ()) S (s₁ := fun _ => (0 : F))
      (fun _ _ => f <$> commitLeakPredProg n F G t g) κ []
      (queriesSatisfy_commitLeakPredProg n F G t g f) (fun _ => rfl)]
    have hmap :
        vssDealEnv dealer (fun _ => (0 : F)) (fun _ _ => f <$> commitLeakPredProg n F G t g) =
          fun k' w' => f <$> vssDealEnv dealer (fun _ => (0 : F)) predEnv k' w' := by
      funext k' w'
      simp only [vssDealEnv, predEnv, map_bind]
    rw [hmap, eval_exec_map]
  · pmf_swap

/-- Against `fvssHiding` with `C = ∅`, EVERY simulator `S` succeeds in `commitLeakTest` with
probability `1 / 2`. -/
theorem succProbability_fvssHiding_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    Game.succProbability
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G t g) κ) = 1 / 2 := by
  obtain ⟨μ, heval⟩ := eval_fvssHiding_commitLeakEnv n dealer F G t g S κ
  have hunif (pred : Bool) :
      ((ProbComp.unifFin 1).eval.map (fun k =>
        decide (pred = decide (k.val = 0)))) true = (1 : ENNReal) / 2 := by
    rw [PMF.map_apply, ProbComp.eval_unifFin, tsum_fintype, Fin.sum_univ_two]
    cases pred <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [← NNReal.coe_inj, Game.coe_succProbability, heval, PMF.bind_apply]
  simp_rw [hunif]
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

section FixedParams

variable (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F] [AddCommGroup G]
  [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0)
  (codec : ShareCodec F)

include hg

/-- `commitLeakTest` achieves distinguishing advantage `1 / 2` between `vssProtocol` and
`(fvssHiding, S)` for EVERY simulator `S` when `g ≠ 0`. -/
theorem advantage_vssProtocol_fvssHiding_commitLeakTest
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit))) (κ : ℕ) :
    Game.advantage
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ)
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 / 2 := by
  rw [← NNReal.coe_inj, Game.coe_advantage,
    succProbability_vssProtocol_commitLeakTest n dealer F G params hg codec κ,
    succProbability_fvssHiding_commitLeakTest n dealer F G params.threshold g S κ]
  norm_num

/-- `vssProtocol` is not concretely indistinguishable from `(fvssHiding, S)` under `ucWithinCalls`
for any error bound `< 1 / 2` at `qZ = 4` (for ANY simulator `S`, even without query bounds). -/
theorem not_vssProtocol_indistinguishableWithin_fvssHiding
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (ε : ℕ → ℕ → ℝ≥0) (κ : ℕ) (hgap : ε κ 4 < 1 / 2) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (vssProtocol n dealer F G params g codec))
        (ucGame (fvssHiding n dealer F).toProtocol S) ucWithinCalls ε := by
  intro h
  have hle := h κ 4 (commitLeakTest n dealer F G params.threshold g)
    (ucWithinCalls_commitLeakTest n dealer F G params.threshold g κ)
  rw [advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete impossibility against the dummy adversary: `vssProtocol` does not emulate
`fvssHiding` within any `(pD, ε)` with `ε (Polynomial.C 4) κ < 1 / 2`. -/
theorem not_vssProtocol_emulatesDummyWithin_fvssHiding (pD : Polynomial ℕ)
    (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hgap : ε (Polynomial.C 4) κ < 1 / 2) :
    ¬ EmulatesDummyWithin (vssProtocol n dealer F G params g codec)
        (fvssHiding n dealer F).toProtocol pD ε := fun h =>
  let ⟨S, _, hInd⟩ := emulatesDummyWithin_to_game h
  not_vssProtocol_indistinguishableWithin_fvssHiding n dealer F G params hg codec S
    (fun κ qZ => ε (Polynomial.C qZ) κ) κ hgap hInd

/-- Concrete impossibility of realizing `fvssHiding`: `vssProtocol` does not UC-realize
`fvssHiding` within any `(gBound, ε)` having `ε 1 (Polynomial.C 4) κ < 1 / 2`. -/
theorem not_vssProtocol_realizesWithin_fvssHiding (gBound : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε 1 (Polynomial.C 4) κ < 1 / 2) :
    ¬ RealizesWithin (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) gBound ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_vssProtocol_emulatesDummyWithin_fvssHiding n dealer F G params hg codec pD (ε 1) κ hgap hd

/-- Asymptotic impossibility of realizing `fvssHiding` (for every `n ≥ 1`, `dealer : Fin n`, and
nonzero `g ≠ 0`). -/
theorem not_vssProtocol_realizes_fvssHiding :
    ¬ Realizes (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim (Polynomial.C 4)
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  obtain ⟨κ, hκ⟩ :=
    ((by simpa using hν_neg 0 : Filter.Tendsto ν Filter.atTop (nhds 0)).eventually_lt_const
      hhalf).exists
  have hle := hν ∅ (commitLeakEnv n dealer F G params.threshold g)
    (commitLeakEnv_polyBounded n dealer F G params.threshold g) κ []
  have heq : advantage (vssProtocol n dealer F G params g codec)
      (fvssHiding n dealer F).toProtocol (dummyAdversary n _ _) S ∅
      (commitLeakEnv n dealer F G params.threshold g) κ [] = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ
  rw [heq] at hle
  exact not_lt_of_ge hle hκ

end FixedParams

end HidingImpossibility

section CommittedRealization

variable (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F] [AddCommGroup G]
  [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0)
  (codec : ShareCodec F)

include hg

/-! ### 2. Concrete UC realization and composition for `fvssCommitted` -/

/-- **Concrete `0`-error UC realization of `fvssCommitted` (dummy adversary):** in the statistical,
call-bounded, static-corruption, pull-only UC model, `vssProtocol` is identically distributed to
`(fvssCommitted, vssSim)` against every dummy-adversary environment (even call-unbounded) whenever
`dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold` and
`dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n`. Note that `fvssCommitted`
unlocks `openedSecret` on the first single honest `.openReq` after `.deliverDeal`, giving full
threshold privacy (no leakage beyond `s • g`, which uniquely determines `s` when `g ≠ 0`) during
dealing and at `test.corrupted.card = params.threshold` while being weaker on partial openings
when `test.corrupted.card < params.threshold`. -/
theorem vssProtocol_dummy_indistinguishableWithin {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucDummyGame (vssProtocol n dealer F G params g codec))
      (ucGame (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) := by
  intro κ _ test ⟨hC, hSum⟩
  have heq : ucDummyGame (vssProtocol n dealer F G params g codec) test κ =
      ucGame (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) test κ := by
    simp only [ucDummyGame, ucGame, exec_dummyAdversary]
    exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ test.corrupted hC hSum
      (test.env κ test.aux)
  simp [Game.advantage, heq]

/-- **Concrete `0`-error black-box UC realization of `fvssCommitted`:** for every adversary `A`
(even call-unbounded), `compSim (vssSim ...) A` achieves exact `0` distinguishing advantage against
every environment whenever `dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold` and
`dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n`; note that `fvssCommitted`
unlocks `openedSecret` on the first single honest `.openReq` after `.deliverDeal` (tight during
dealing and at `test.corrupted.card = params.threshold`, weaker when
`test.corrupted.card < params.threshold`). -/
theorem vssProtocol_compSim_indistinguishableWithin {AdvQ AdvR : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (vssProtocol n dealer F G params g codec) A)
      (ucGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer (ResourceSub := Resource) (mapRes := fun _ r => r)
    (ε := fun _ _ => 0) A (fun _ _ _ h => h)
    (vssProtocol_dummy_indistinguishableWithin n dealer F G params hg codec)

/-- **Concrete `0`-error single-session UC composition with `vssProtocol`:** replacing
`vssProtocol` by `fvssCommitted.toProtocol` inside any hybrid protocol `ρ` incurs `0` distinguishing
error against every adversary `A` and environment whenever `test.corrupted` satisfies the
honest/corrupt dealer admissibility bounds (note `fvssCommitted` unlocks `openedSecret` on the
first single honest `.openReq` after `.deliverDeal`: tight during dealing and at
`test.corrupted.card = params.threshold`, weaker when `test.corrupted.card < params.threshold`). -/
theorem vssProtocol_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR (VSSInput F) (VSSOutput F))
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (NetR ⊕ RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρ (vssProtocol n dealer F G params g codec)) A)
      (ucGame (UC.compose ρ (fvssCommitted n dealer F G g).toProtocol)
        (compSim (hybridSim (vssSim n dealer F G params g codec)) A))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_transfer (ResourceSub := Resource) (mapRes := fun _ r => r)
    (ε := fun _ _ => 0) A (fun _ _ _ h => h)
    (vssProtocol_dummy_indistinguishableWithin n dealer F G params hg codec)

/-- **Honest-majority (`2 * t < n`) `0`-error UC realization:** when `2 * params.threshold < n`,
every static corruption set with `test.corrupted.card ≤ params.threshold` is admissible regardless
of whether `dealer ∈ test.corrupted` (note `fvssCommitted` unlocks `openedSecret` on the first
single honest `.openReq` after `.deliverDeal`: tight during dealing and at
`test.corrupted.card = params.threshold`, weaker when `test.corrupted.card < params.threshold`). -/
theorem vssProtocol_threshold_indistinguishableWithin (h2t : 2 * params.threshold < n)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F) (VSSFullNetQ n F G params.threshold)
      (VSSFullNetR n F G params.threshold) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (vssProtocol n dealer F G params g codec) A)
      (ucGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A))
      (fun (_ : ℕ) (_ : Resource) test => test.corrupted.card ≤ params.threshold)
      (fun _ _ => 0) :=
  fun κ r test hC => vssProtocol_compSim_indistinguishableWithin n dealer F G params hg codec A κ r
    test ⟨fun _ => hC, fun _ => by omega⟩

end CommittedRealization

end Cslib.Crypto.Protocols.UC.UCVSS
