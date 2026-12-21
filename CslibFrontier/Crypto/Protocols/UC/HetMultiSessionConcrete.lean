/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bool

/-!
# Heterogeneous OR-Hybrid Sharpness for Multi-Session UC

This module is **original library infrastructure** complementing
`CslibFrontier.Crypto.Protocols.UC.MultiSession` (and sibling
`CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete`, where the concrete `composeHetFamily_*`
composition bounds live): a unified OR-hybrid sharpness family (`coinOutputProto`,
`falseInitProto`, `orMultiHybrid`), a single `1`-party Boolean OR-hybrid witness shared with
`CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete` and tested by the one-call environment
`askOnceEnv` of `CslibFrontier.Crypto.Protocols.UC.CompositionConcrete`. Each session samples an
arbitrary coin `coin j : ProbComp Bool` (in particular rational coins
`ProbComp.bernoulliRat (w j / N)`), satisfies `EmulatesDummyWithin` against `falseInitProto` with
error `(coin j).eval true`, composes under `EmulatesDummyWithin.composeFamily` to upper bound
`∑ j, (coin j).eval true`, attains exact multi-session advantage
`1 - ∏ j, (1 - (coin j).eval true)` against **every** simulator `S`, satisfies Bonferroni
bracketing via `Cslib.ForMathlib.MvPolynomial.one_sub_sum_le_prod_one_sub` and
`Cslib.ForMathlib.MvPolynomial.prod_one_sub_le_one_sub_sum_add_sum_mul`, and refutes every sub-unit
factor `c < 1`
on the composed sum bound for arbitrary nonnegative rational weight profiles `w` with a positive
entry (`∃ j₀, 0 < w j₀`).

## Model and scope

* **Statistical, call-bounded, fixed-`m`, static-corruption port model (#6043, #11047, #4088).**
  All results inherit `MultiSession`'s `composeFamily` execution semantics (built atop
  `HetMultiSession`: static-corruption, pull-only, fixed-`n`-party, fixed-`m`-session execution
  with unbounded local computation and message lengths); PPT ITMs and dynamic session spawning
  remain open (#5293, #11047).
* **Call counting.** Both `OracleComp.IsQueryBounded` (`ucWithinCalls`) and `Machine.IsBounded`
  charge `1` per external oracle query and `1` per private random sample.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinOutputProto`, `Cslib.Crypto.Protocols.UC.falseInitProto`,
  `Cslib.Crypto.Protocols.UC.orMultiHybrid`: concrete OR-hybrid protocols shared across
  heterogeneous and homogeneous sharpness results.

## Main results

* `Cslib.Crypto.Protocols.UC.coinOutputProto_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.coinOutputProto_emulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.composeFamily_coinOutput_emulatesDummyWithin`: single-session
  `coinOutputProto` error upper bound and its composed `EmulatesDummyWithin` upper bound.
* `Cslib.Crypto.Protocols.UC.advantage_composeFamily_coinOutput_eq`,
  `Cslib.Crypto.Protocols.UC.bonferroni_le_advantage_coinOutput`,
  `Cslib.Crypto.Protocols.UC.not_composeFamily_sum_factor_lt`: exact heterogeneous OR-hybrid
  advantage, Bonferroni bracketing, and refutation of any sub-unit factor `c < 1` on the
  composed sum bound.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Sections 6.1 and 6.3 (Theorem 22, Corollaries 23–24, pp. 28:58–28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 70 (for the composition upper bound
  `EmulatesDummyWithin.composeFamily` instantiated here; the OR-hybrid lower-bound witness family
  is original library infrastructure).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.advantage_parFinDep_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Cslib.ForMathlib.MvPolynomial
  (one_sub_sum_le_prod_one_sub prod_one_sub_le_one_sub_sum_add_sum_mul)
open scoped ENNReal NNReal

/-! ### Unified OR-hybrid sharpness family -/

/-- `1`-party protocol sampling `coin : ProbComp Bool` at initialization and returning it on
every honest party activation, for any input type `In` and network query type `NQ`. -/
@[expose] noncomputable def coinOutputProto {In NQ : Type} (coin : ProbComp Bool) :
    Protocol 1 In Bool NQ Unit :=
  fun _ _ =>
    { State := Bool
      init := coin
      handle := fun q b => match q with
        | .inl _ => pure (some b, b)
        | .inr _ => pure ((), b) }

/-- Ideal reference protocol returning `false` on every honest party activation, for any party
input type `In` and network query type `NQ`. -/
@[expose] noncomputable def falseInitProto {In NQ : Type} : Protocol 1 In Bool NQ Unit :=
  coinOutputProto (pure false)

private def readSubSessionBit {m : ℕ} (j : Fin m) :
    ProbOracleComp (multiPartySpec m 1 Unit Bool) Bool :=
  (Option.getD · false) <$> ProbOracleComp.query (spec := multiPartySpec m 1 Unit Bool) ⟨j, 0, ()⟩

/-- Multi-session hybrid calling party `0` of all `m` subroutine sessions in order and returning
their Boolean OR. -/
def orMultiHybrid (m : ℕ) : MultiHybridProtocol m 1 Unit Bool Unit Unit Unit Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q _ => match q with
        | .inl _ => (fun b => (some b, ())) <$>
            ((List.finRange m).foldlM
              (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false)
        | .inr _ => pure ((), ()) }

/-- `coinOutputProto coin` uses at most `b` initialization coins (when `coin` has query budget
`b`) and `0` calls per activation. -/
theorem coinOutputProto_isBounded {In NQ : Type} {coin : ProbComp Bool} {b : ℕ}
    (hcoin : OracleComp.IsQueryBounded coin b) (κ : ℕ) (C : Finset (Fin 1)) :
    (coinOutputProto (In := In) (NQ := NQ) coin κ C).IsBounded b :=
  ⟨hcoin, fun q _ => by
    rcases q with p | u <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le b)⟩

/-- `falseInitProto` makes `0` queries and draws `0` private coins. -/
theorem falseInitProto_isBounded {In NQ : Type} (κ : ℕ) (C : Finset (Fin 1)) :
    (falseInitProto (In := In) (NQ := NQ) κ C).IsBounded 0 :=
  coinOutputProto_isBounded (OracleComp.IsCostBounded.pure false 0) κ C

/-- `orMultiHybrid m` makes at most `m` subroutine party queries per activation. -/
theorem orMultiHybrid_isBounded (m κ : ℕ) (C : Finset (Fin 1)) :
    (orMultiHybrid m κ C).IsBounded m := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le m), fun q _ => ?_⟩
  rcases q with p | u
  · dsimp only [orMultiHybrid, StateT.run]
    have hread (j : Fin m) : OracleComp.IsQueryBounded (readSubSessionBit j) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    have hfold : OracleComp.IsQueryBounded
        ((List.finRange m).foldlM
          (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false)
        ((List.finRange m).length * 1) :=
      OracleComp.IsCostBounded.foldlM
        (fun _ j => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hread j)) false _
    rw [List.length_finRange, Nat.mul_one] at hfold
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hfold
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le m)

private theorem closeTo_coin_pure_false (coin : ProbComp Bool) :
    CloseTo coin.eval (PMF.pure false) (((coin.eval true).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_pure_iff]
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [hcompl, PMF.toOuterMeasure_apply_singleton, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]

/-- **Single-session `coinOutputProto` error upper bound**: for every `coin : ProbComp Bool`,
`coinOutputProto coin` and `falseInitProto` are `dummyAdversary`-indistinguishable (at every
query bound) with error `(coin.eval true).toNNReal`. -/
theorem coinOutputProto_dummy_indistinguishableWithin {In NQ : Type} (coin : ProbComp Bool) :
    Game.IndistinguishableWithin
      (ucDummyGame (coinOutputProto (In := In) (NQ := NQ) coin))
      (ucGame (falseInitProto (In := In) (NQ := NQ)) (dummyAdversary 1 _ _))
      ucWithinCalls
      (fun _ _ => (coin.eval true).toNNReal) := by
  intro κ _ test _
  simp only [ucDummyGame, ucGame, exec_dummyAdversary]
  rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  change Game.advantage
      (coin.eval.bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted
              (coinOutputProto (In := In) (NQ := NQ) coin κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst)
      ((PMF.pure false).bind fun s =>
        (ProbOracleComp.runWith
          (fun q st => Machine.closeEval
            (((corruptRouter test.corrupted
              (coinOutputProto (In := In) (NQ := NQ) (pure false) κ test.corrupted)).handle
              q).run st))
          (test.env κ test.aux) s).map Prod.fst) ≤
      (coin.eval true).toNNReal
  exact Game.advantage_bind_le_of_closeTo (closeTo_coin_pure_false coin) _

/-- Single-session `EmulatesDummyWithin` certificate for `coinOutputProto coin` against
`falseInitProto`, with concrete simulator budget `1` and error `(coin.eval true).toNNReal`. -/
theorem coinOutputProto_emulatesDummyWithin {In NQ : Type} (coin : ProbComp Bool) :
    EmulatesDummyWithin (coinOutputProto (In := In) (NQ := NQ) coin)
      (falseInitProto (In := In) (NQ := NQ)) 1 (fun _ _ => (coin.eval true).toNNReal) :=
  ⟨dummyAdversary 1 _ _, dummyAdversary_polyBounded 1 _ _, fun C Z pZ hZ κ z =>
    coinOutputProto_dummy_indistinguishableWithin coin κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩

/-- **Composed OR-hybrid upper bound via `EmulatesDummyWithin.composeFamily`**: whenever each
session coin `coin j` uses at most `b` initialization calls, `composeFamily (orMultiHybrid m)`
emulates the all-`false` ideal family with `EmulatesDummyWithin` additive union-bound error
`∑ j : Fin m, ((coin j).eval true).toNNReal`. -/
theorem composeFamily_coinOutput_emulatesDummyWithin {m b : ℕ} (coin : Fin m → ProbComp Bool)
    (hcoin : ∀ j, OracleComp.IsQueryBounded (coin j) b) :
    EmulatesDummyWithin
      (composeFamily (orMultiHybrid m) fun j => coinOutputProto (In := Unit) (NQ := Unit) (coin j))
      (composeFamily (orMultiHybrid m) fun _ => falseInitProto (In := Unit) (NQ := Unit))
      (Polynomial.C m + 1)
      (fun _ _ => ∑ j : Fin m, ((coin j).eval true).toNNReal) :=
  mul_one (Polynomial.C (m : ℕ)) ▸
    EmulatesDummyWithin.composeFamily (pρ := Polynomial.C m) (pπ := Polynomial.C b) (pφ := 0)
      (pD := 1)
      (fun κ C => (orMultiHybrid_isBounded m κ C).mono (by simp))
      (fun j κ C => (coinOutputProto_isBounded (hcoin j) κ C).mono (by simp))
      (fun _ κ C => (falseInitProto_isBounded κ C).mono (by simp))
      fun j => coinOutputProto_emulatesDummyWithin (coin j)

private theorem closeEval_runFrom_foldlM_sessionRouter {m : ℕ} (coin : Fin m → ProbComp Bool)
    (κ : ℕ) (l : List (Fin m)) (acc : Bool) (s : Fin m → Bool) :
    Machine.closeEval
        ((sessionRouter (∅ : Finset (Fin 1)) fun j =>
            coinOutputProto (In := Unit) (NQ := Unit) (coin j) κ ∅).runFrom
          (liftMultiParty (NQ := RoutedNetQ 1 Unit Unit) (NR := RoutedNetR Bool Unit)
            (l.foldlM (fun a j => (fun b => a || b) <$> readSubSessionBit j) acc))
          s) =
      PMF.pure (acc || l.any (fun j => s j), s) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, liftMultiParty_pure, List.any_nil, Bool.or_false]
    rfl
  | cons j js ih =>
    let st : (sessionRouter (∅ : Finset (Fin 1)) fun j =>
        coinOutputProto (In := Unit) (NQ := Unit) (coin j) κ ∅).State := s
    have hstep : Machine.closeEval (((corruptRouter (∅ : Finset (Fin 1))
        (coinOutputProto (In := Unit) (NQ := Unit) (coin j) κ ∅)).handle
          (.inl ((0 : Fin 1), ()))).run (st j)) = PMF.pure (some (s j), st j) := by
      rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]
      exact Machine.closeEval_pure (some (s j), st j)
    rw [List.foldlM_cons, readSubSessionBit]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine (closeEval_runFrom_sessionRouter_liftMultiParty_query_pure (∅ : Finset (Fin 1))
      (fun j => coinOutputProto (coin j) κ ∅) ⟨j, 0, ()⟩ st (some (s j)) (st j) _ hstep).trans
      ?_
    simp only [Function.comp_apply, Option.getD_some, pure_bind]
    rw [Function.update_eq_self j st, List.any_cons, ← Bool.or_assoc]
    exact ih (acc || s j)

private theorem eval_exec_composeFamily_orMultiHybrid (m : ℕ) (coin : Fin m → ProbComp Bool)
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    (exec (composeFamily (orMultiHybrid m) fun j => coinOutputProto (NQ := Unit) (coin j)) S ∅
        askOnceEnv κ []).eval =
      (PMF.piFin fun j : Fin m => (coin j).eval).map
        fun s => decide (∃ j : Fin m, s j = true) := by
  rw [eval_exec_askOnceEnv_eq_dummy, exec_composeFamily_dummy]
  let wrap := pkgMultiHybridWrap (NQ := fun _ => RoutedNetQ 1 Unit Unit)
    (NR := fun _ => RoutedNetR Bool Unit) (multiReplyPkg m Bool Unit).inj (orMultiHybrid m κ ∅)
  let prog := (List.finRange m).foldlM
    (fun acc j => (fun b => acc || b) <$> readSubSessionBit j) false
  have habs_prog : absorbMultiHybrid ∅ (orMultiHybrid m) askOnceEnv κ [] =
      liftMultiParty (NQ := RoutedNetQ 1 Unit Unit) (NR := RoutedNetR Bool Unit) prog := by
    dsimp only [absorbMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, askOnceEnv]
    have hinner : (fun s : (routeCorrupt (∅ : Finset (Fin 1)) wrap).State =>
        Prod.fst <$> (routeCorrupt (∅ : Finset (Fin 1)) wrap).runFrom
          ((fun o : Option Bool => o.getD false) <$>
            ProbOracleComp.query (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))
          s) = fun _ =>
            liftMultiParty (NQ := RoutedNetQ 1 Unit Unit) (NR := RoutedNetR Bool Unit) prog := by
      funext s
      have hrc := routeCorrupt_handle_inl (∅ : Finset (Fin 1)) wrap (0 : Fin 1) () s
      rw [Machine.runFrom_map, Machine.runFrom_query, hrc]
      simp only [Finset.notMem_empty, ↓reduceIte]
      change Prod.fst <$> (Prod.map (fun o : Option Bool => o.getD false) _root_.id <$>
        liftHetMultiParty ((fun b : Bool => (some b, ())) <$> prog)) = _
      rw [liftHetMultiParty_map]
      uc_norm [Option.getD_some]
    rw [hinner, show (routeCorrupt (∅ : Finset (Fin 1)) wrap).init = pure () from rfl]
    uc_norm
  rw [habs_prog, Machine.eval_run_eq_bind_closeEval]
  have hinit : (sessionRouter (∅ : Finset (Fin 1)) fun j =>
      coinOutputProto (In := Unit) (NQ := Unit) (coin j) κ ∅).init.eval =
      PMF.piFin fun j : Fin m => (coin j).eval :=
    ProbComp.eval_pi_eq_piFin _
  rw [hinit, ← PMF.bind_pure_comp]
  refine congrArg (PMF.piFin fun j : Fin m => (coin j).eval).bind
    (funext fun s : Fin m → Bool => ?_)
  have hany : (List.finRange m).any (fun j => s j) = decide (∃ j : Fin m, s j = true) :=
    Bool.eq_iff_iff.mpr (by simp)
  dsimp only [prog]
  uc_norm [closeEval_runFrom_foldlM_sessionRouter, Bool.false_or, hany]

/-- **Exact heterogeneous OR-hybrid advantage (`= 1 - ∏ j, (1 - (coin j).eval true)`):** against
**every** (possibly unbounded) simulator `S`, `askOnceEnv` distinguishes
`composeFamily (orMultiHybrid m) (fun j => coinOutputProto (coin j))` with the dummy adversary
from `composeFamily (orMultiHybrid m) (fun _ => falseInitProto)` with `S` at every `κ` with exact
advantage `1 - ∏ j : Fin m, (1 - ((coin j).eval true).toNNReal)`. -/
theorem advantage_composeFamily_coinOutput_eq {m : ℕ} (coin : Fin m → ProbComp Bool)
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid m) fun j =>
            coinOutputProto (NQ := Unit) (coin j))
          ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (composeFamily (orMultiHybrid m) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ κ) =
      1 - ∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) := by
  have hreal :
      ucDummyGame (composeFamily (orMultiHybrid m) fun j => coinOutputProto (NQ := Unit) (coin j))
        ⟨∅, askOnceEnv, []⟩ κ =
        (PMF.piFin fun j : Fin m => (coin j).eval).map
          fun s => decide (∃ j : Fin m, s j = true) :=
    eval_exec_composeFamily_orMultiHybrid m coin (dummyAdversary 1 _ _) κ
  have hideal :
      ucGame (composeFamily (orMultiHybrid m) fun _ => falseInitProto) S
        ⟨∅, askOnceEnv, []⟩ κ =
        PMF.pure false := by
    rw [ucGame]
    have hfeq : (fun _ : Fin m => (falseInitProto (In := Unit) (NQ := Unit))) =
        fun _ => coinOutputProto (pure false) := rfl
    rw [hfeq, eval_exec_composeFamily_orMultiHybrid m (fun _ => pure false) S κ]
    have hconst : (PMF.piFin fun _ : Fin m => PMF.pure false) = PMF.pure fun _ => false := by
      ext f
      rw [PMF.piFin_apply, PMF.pure_apply]
      split_ifs with hf
      · subst hf; simp [PMF.pure_apply]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hf
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [PMF.pure_apply, hj])
    rw [ProbComp.eval_pure, hconst, PMF.pure_map]
    simp
  have hfalse :
      (ucDummyGame (composeFamily (orMultiHybrid m) fun j => coinOutputProto (NQ := Unit) (coin j))
        ⟨∅, askOnceEnv, []⟩ κ) false =
          ((∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, PMF.map_apply]
    refine (tsum_eq_single (fun _ : Fin m => false) ?_).trans ?_
    · intro s hs
      have hex : ∃ j : Fin m, s j = true := by
        by_contra hnone
        push Not at hnone
        exact hs (funext fun j => Bool.eq_false_iff.mpr (hnone j))
      simp [hex]
    · have hcond : (false = decide (∃ j : Fin m, (fun _ : Fin m => false) j = true)) = True :=
        eq_true (by simp)
      have hcoe_prod :
          ((∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) : ℝ≥0) : ℝ≥0∞) =
            ∏ j : Fin m, (((1 - ((coin j).eval true).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
        simp
      rw [hcond, ite_true, PMF.piFin_apply, hcoe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsum := Probability.PMF.apply_true_add_apply_false (coin j).eval
      rw [add_comm] at hsum
      have hsub := ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top (coin j).eval true) hsum
      rwa [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  have htrue :
      (ucDummyGame (composeFamily (orMultiHybrid m) fun j => coinOutputProto (NQ := Unit) (coin j))
        ⟨∅, askOnceEnv, []⟩ κ) true =
          (((1 - ∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) : ℝ≥0) : ℝ≥0∞)) := by
    have hsum := Probability.PMF.apply_true_add_apply_false
      (ucDummyGame (composeFamily (orMultiHybrid m) fun j => coinOutputProto (NQ := Unit) (coin j))
        ⟨∅, askOnceEnv, []⟩ κ)
    rw [hfalse] at hsum
    have hsub := ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum
    simpa only [← ENNReal.coe_one, ← ENNReal.coe_sub] using hsub
  rw [hideal, Game.advantage_pure_false, Game.succProbability, htrue, ENNReal.toNNReal_coe]

/-- **Bonferroni additive union-bound bracketing:** the exact composed OR-hybrid advantage lies
between `(∑ j, ε j) - ∑ i, ∑ j ∈ Finset.Ioi i, ε i * ε j` and `∑ j, ε j`, where
`ε j = ((coin j).eval true).toNNReal`. -/
theorem bonferroni_le_advantage_coinOutput {m : ℕ} (coin : Fin m → ProbComp Bool)
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    let ε : Fin m → ℝ := fun j => (((coin j).eval true).toNNReal : ℝ)
    (∑ j : Fin m, ε j) - ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ε i * ε j ≤
      (Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid m) fun j =>
            coinOutputProto (NQ := Unit) (coin j))
          ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (composeFamily (orMultiHybrid m) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ κ) : ℝ) ∧
      (Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid m) fun j =>
            coinOutputProto (NQ := Unit) (coin j))
          ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (composeFamily (orMultiHybrid m) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ κ) : ℝ) ≤ ∑ j : Fin m, ε j := by
  intro ε
  rw [advantage_composeFamily_coinOutput_eq coin S κ]
  have hp0 : ∀ j, 0 ≤ ε j := fun j => NNReal.coe_nonneg _
  have hp1 : ∀ j, ε j ≤ 1 := fun j => by
    exact_mod_cast Game.succProbability_le_one (coin j).eval
  have hprod_le1 : ∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) ≤ 1 :=
    Finset.prod_le_one fun _ _ => tsub_le_self
  have hcoe : ((1 - ∏ j : Fin m, (1 - ((coin j).eval true).toNNReal) : ℝ≥0) : ℝ) =
      1 - ∏ j : Fin m, (1 - ε j) := by
    rw [NNReal.coe_sub hprod_le1, NNReal.coe_one, NNReal.coe_prod]
    refine congrArg (1 - ·) (Finset.prod_congr rfl fun j _ => ?_)
    have hj : ((coin j).eval true).toNNReal ≤ 1 := Game.succProbability_le_one _
    simp [ε, NNReal.coe_sub hj]
  have hL := one_sub_sum_le_prod_one_sub Finset.univ ε
    (fun j _ => hp0 j) (fun j _ => hp1 j)
  have hR := prod_one_sub_le_one_sub_sum_add_sum_mul ε hp0 hp1
  rw [hcoe]
  exact ⟨by linarith, by linarith⟩

/-- **Sharpness of the heterogeneous additive union bound:** for any nonnegative rational weight
profile `w : Fin m → ℚ` with `∃ j₀, 0 < w j₀` and any factor `c < 1`, there exist `N > 0`
and per-session coins `coin j = ProbComp.bernoulliRat (w j / N)` (`0 ≤ w j / N ≤ 1`) such that
each single session realizes `falseInitProto` with `EmulatesDummyWithin` error `ε j = w j / N`
(yielding composed `EmulatesDummyWithin` bound `∑ j, ε j` via
`composeFamily_coinOutput_emulatesDummyWithin`), yet NO simulator `S` can achieve multi-session
`Game.IndistinguishableWithin` error `c * ∑ j, ε j`. -/
theorem not_composeFamily_sum_factor_lt {m : ℕ} (w : Fin m → ℚ) (hw0 : ∀ j, 0 ≤ w j)
    (hwpos : ∃ j₀, 0 < w j₀) {c : ℝ≥0} (hc : c < 1) :
    ∃ N : ℕ, 0 < N ∧ (∀ j, w j / N ≤ 1) ∧
      let coin : Fin m → ProbComp Bool := fun j => ProbComp.bernoulliRat (w j / N)
      let ε : Fin m → ℝ≥0 := fun j => ((coin j).eval true).toNNReal
      (∀ j, ((ε j : ℝ) = (w j : ℝ) / N) ∧
        EmulatesDummyWithin (coinOutputProto (In := Unit) (NQ := Unit) (coin j))
          (falseInitProto (In := Unit) (NQ := Unit)) 1 (fun _ _ => ε j)) ∧
      EmulatesDummyWithin
        (composeFamily (orMultiHybrid m) fun j =>
          coinOutputProto (In := Unit) (NQ := Unit) (coin j))
        (composeFamily (orMultiHybrid m) fun _ => falseInitProto (In := Unit) (NQ := Unit))
        (Polynomial.C m + 1) (fun _ _ => ∑ j : Fin m, ε j) ∧
      ∀ S : ExecAdversary 1 Unit Bool
          (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit))
          (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (MultiNetQ m Unit (RoutedNetQ 1 Unit Unit)))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
        ¬ Game.IndistinguishableWithin
            (ucDummyGame (composeFamily (orMultiHybrid m) fun j =>
                coinOutputProto (NQ := Unit) (coin j)))
            (ucGame (composeFamily (orMultiHybrid m) fun _ => falseInitProto) S)
            ucWithinCalls (fun _ _ => c * ∑ j : Fin m, ε j) := by
  let S_w : ℝ := ∑ j : Fin m, (w j : ℝ)
  let P_w : ℝ := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, (w i : ℝ) * (w j : ℝ)
  have hSw_pos : 0 < S_w := by
    obtain ⟨j₀, hj₀⟩ := hwpos
    exact Finset.sum_pos' (fun j _ => by exact_mod_cast hw0 j)
      ⟨j₀, Finset.mem_univ j₀, by exact_mod_cast hj₀⟩
  have hgap : (0 : ℝ) < (1 - (c : ℝ)) * S_w :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hc)) hSw_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (max S_w (P_w / ((1 - (c : ℝ)) * S_w))))
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hNSw : S_w < N :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt
  have hNP : P_w / ((1 - (c : ℝ)) * S_w) < N :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_gt
  have hN_pos : 0 < N := by exact_mod_cast zero_lt_one.trans hN1
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hw_le : ∀ j, w j / N ≤ 1 := fun j => by
    rw [div_le_one (by exact_mod_cast hN_pos)]
    have hj_le_Sw : (w j : ℝ) ≤ S_w :=
      Finset.single_le_sum (fun i _ => (by exact_mod_cast hw0 i : (0 : ℝ) ≤ w i))
        (Finset.mem_univ j)
    exact_mod_cast (hj_le_Sw.trans hNSw.le)
  have hcoin_real : ∀ j,
      (((ProbComp.bernoulliRat (w j / N)).eval true).toNNReal : ℝ) = (w j : ℝ) / N := fun j => by
    have h0 : 0 ≤ w j / N := div_nonneg (hw0 j) (Nat.cast_nonneg N)
    calc (((ProbComp.bernoulliRat (w j / N)).eval true).toNNReal : ℝ)
        = ((ProbComp.bernoulliRat (w j / N)).eval true).toReal := rfl
      _ = (w j : ℝ) / N := by
          simpa only [Rat.cast_div, Rat.cast_natCast] using
            ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc h0 (hw_le j)
  refine ⟨N, hN_pos, hw_le, fun j => ⟨hcoin_real j, coinOutputProto_emulatesDummyWithin _⟩,
    composeFamily_coinOutput_emulatesDummyWithin _
      (fun j => ProbComp.isQueryBounded_bernoulliRat _),
    fun S hInd => ?_⟩
  have hle := hInd 0 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls 0)
  have hbon := (bonferroni_le_advantage_coinOutput
    (fun j => ProbComp.bernoulliRat (w j / N)) S 0).1
  have hle_real := NNReal.coe_le_coe.mpr hle
  simp only [NNReal.coe_mul, NNReal.coe_sum, hcoin_real] at hle_real
  simp only [hcoin_real] at hbon
  have hsum_eq : ∑ j : Fin m, (w j : ℝ) / N = S_w / N := by
    rw [← Finset.sum_div]
  have hprod_eq : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ((w i : ℝ) / N) * ((w j : ℝ) / N) =
      P_w / (N : ℝ) ^ 2 := by
    simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div]
    rfl
  rw [hsum_eq] at hbon hle_real
  rw [hprod_eq] at hbon
  have hmul : P_w < (1 - (c : ℝ)) * S_w * N := by
    linarith [(div_lt_iff₀ hgap).mp hNP]
  have hdiff : (1 - (c : ℝ)) * (S_w / N) ≤ P_w / (N : ℝ) ^ 2 := by linarith
  have hmul_le : (1 - (c : ℝ)) * S_w * N ≤ P_w := by
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_real
    have hmul2 := mul_le_mul_of_nonneg_right hdiff hN2.le
    rw [div_mul_cancel₀ _ hN2.ne'] at hmul2
    nlinarith [show (1 - (c : ℝ)) * (S_w / N) * (N : ℝ) ^ 2 = (1 - (c : ℝ)) * S_w * N by
      field_simp]
  linarith

end Cslib.Crypto.Protocols.UC
