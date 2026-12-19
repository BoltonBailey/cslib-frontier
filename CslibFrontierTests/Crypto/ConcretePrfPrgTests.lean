/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.DualLPN.Concrete
import CslibFrontier.Crypto.Computational.GGM.Concrete
import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Concrete
import CslibFrontier.Crypto.Computational.KeyExchange.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
import CslibFrontier.Crypto.Computational.WeakPRF.Concrete
import CslibFrontier.Crypto.Game.StageControl
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Primitives.PRG.Nisan.Concrete
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Concrete
import CslibFrontier.Crypto.Primitives.PRG.Parallel.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum

/-!
# Concrete GGM PRF, PRF circuit lower bound, Nisan–Wigderson PRG, and DHKE control tests

Consolidated concrete boundary witnesses for GGM multi-key PRFs, PRF circuit lower bounds,
Nisan–Wigderson PRGs, and finite-control `PolyControlBudget` DHKE–CDH non-vacuity.
-/

set_option linter.privateModule false

/-! ## ConcreteGGMMultiKeyPRF -/

section ConcreteGGMMultiKeyPRFSection

namespace Cslib.Tests.ConcreteGGMMultiKeyPRF

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

/-! ### 1. Non-vacuous `Game.WithinQueries` multi-key witness (`xorMaskPRF`) -/

private def xorMaskPRF (key query : List Bool) : List Bool :=
  List.zipWith Bool.xor key query

private theorem xorMaskPRF_length (key query : List Bool) (h : query.length = key.length) :
    (xorMaskPRF key query).length = key.length := by
  simp [xorMaskPRF, h]

private theorem interpret_zero_pmf {α : Type}
    (o₁ o₂ : Unit × List Bool → PMF (List Bool)) (c : FunctionOracleComp Unit α)
    {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₁) c =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂) c := by
  induction hc with
  | pure _ _ => rfl
  | liftBind q _ m _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr)
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem interpret_zero_state_pmf {σ α : Type}
    (o₁ : Unit × List Bool → StateT σ PMF (List Bool))
    (o₂ : Unit × List Bool → PMF (List Bool))
    (c : FunctionOracleComp Unit α) {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) o₁) c).run s).map
        Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂) c := by
  induction hc generalizing s with
  | pure _ _ => simp
  | liftBind q _ m _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr) s
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem eval_prfReal_xorMask_eq_lazy (n : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) {r : ℕ} (hr : r ≤ 1) (hc : prog.IsQueryBounded r) :
    (BitString.uniformList n).bind (fun key =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (prfOracle xorMaskPRF n key req.2)))
        prog) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req => lazyRandomFunctionOracle n n req.2))
        prog).run (fun _ => none)).map Prod.fst := by
  induction hc with
  | pure a _ =>
    simp [PMF.monad_pure_eq_pure, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr)
    | inr req =>
      rcases req with ⟨⟨⟩, query⟩
      have hm0 : m = 0 := by
        simp only [Sum.elim_inr] at hr
        omega
      let dummy : Unit × List Bool → PMF (List Bool) := fun _ => PMF.pure []
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, PMF.map_bind, PMF.monad_bind_eq_bind, PMF.pure_bind]
      have hlhs : (BitString.uniformList n).bind (fun key =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            (fun r => PMF.pure (prfOracle xorMaskPRF n key r.2)))
            (cont (prfOracle xorMaskPRF n key query))) =
          (BitString.uniformList n).bind (fun key =>
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
              (cont (prfOracle xorMaskPRF n key query))) := by
        refine congrArg (PMF.bind _) (funext fun key => ?_)
        exact interpret_zero_pmf _ dummy (cont _) hm0 (hcont _)
      have hrhs : ∀ p : List Bool × RandomOracle.Cache (fun _ : BitString n => BitString n),
          ((OracleComp.interpret (OracleComp.sumHandler
            (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun r => lazyRandomFunctionOracle n n r.2)) (cont p.1)).run p.2).map Prod.fst =
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy) (cont p.1) :=
        fun p => interpret_zero_state_pmf _ dummy (cont p.1) hm0 (hcont p.1) p.2
      rw [hlhs]
      simp_rw [hrhs]
      by_cases hlen : query.length = n
      · have hlhsXor : (BitString.uniformList n).bind (fun key =>
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
              (cont (prfOracle xorMaskPRF n key query))) =
            (BitString.uniformList n).bind (fun reply =>
              OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
                (cont reply)) := by
          simp only [prfOracle, hlen, ↓reduceIte, xorMaskPRF]
          rw [← hlen]
          conv_rhs => rw [← BitString.uniformList_map_zipWith_xor query, PMF.bind_map]
          rfl
        have hlazy : (lazyRandomFunctionOracle n n query).run (fun _ => none) =
            (PMF.uniformOfFintype (BitString n)).map
              (fun w => (List.ofFn w,
                Function.update (fun _ : BitString n => (none : Option (BitString n)))
                  (BitString.ofList n query) (some w))) := by
          simp only [StateT.run, lazyRandomFunctionOracle, randomFunctionQuery, hlen, ↓reduceIte,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          rw [RandomOracle.answer_of_none _ _ _ rfl, PMF.map_comp]
          rfl
        rw [hlhsXor, hlazy, PMF.bind_map, BitString.uniformList, PMF.bind_map]
        rfl
      · simp only [prfOracle, hlen, ↓reduceIte, PMF.bind_const, StateT.run,
          lazyRandomFunctionOracle, randomFunctionQuery, ProbOracleComp.runWith_pure,
          PMF.pure_bind]

private theorem xorMaskPRF_withinQueries :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id xorMaskPRF a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) := by
  intro n q adversary hq
  by_cases hq1 : q ≤ 1
  · simp only [hq1, ↓reduceIte]
    have heq : ProbComp.eval (prfRealGame id xorMaskPRF adversary n) =
        ProbComp.eval (prfIdealGame id id adversary n) := by
      simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, prfIdealGame_eq_lazy,
        ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.interpret_pure_eq_eval_run]
      exact eval_prfReal_xorMask_eq_lazy n (adversary n []) hq1 hq
    rw [heq, Game.advantage_self]
  · simp only [hq1, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- Propagating the `1`-query `xorMaskPRF` bound to `t = 4` keys via
`advantage_prfMultiRealGame_prfMultiIdealGame_le` and `isQueryBounded_prfMultiReduction` gives
exact `0` (`< 1`) multi-key advantage for every `1`-query adversary. -/
private theorem test_multiKey_xorMask_oneQuery_advantage_zero
    (n : ℕ) (adversary : MultiKeyDistinguisher 4) (hq : (adversary n []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval (prfMultiRealGame xorMaskPRF 4 adversary n))
        (ProbComp.eval (prfMultiIdealGame 4 adversary n)) = 0 := by
  refine le_antisymm ?_ bot_le
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le xorMaskPRF_length adversary n).trans ?_
  calc ∑ j ∈ Finset.range 4,
        Game.advantage
          (ProbComp.eval (prfRealGame id xorMaskPRF (prfMultiReduction xorMaskPRF 4 j adversary) n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction xorMaskPRF 4 j adversary) n))
      ≤ ∑ _j ∈ Finset.range 4, (0 : ℝ≥0) := Finset.sum_le_sum fun j _ => by
        simpa using xorMaskPRF_withinQueries n 1 (prfMultiReduction xorMaskPRF 4 j adversary)
          (isQueryBounded_prfMultiReduction xorMaskPRF 4 j n 1 adversary [] hq)
    _ = 0 := by simp

/-- Explicit `2`-query distinguisher querying `0^n` and `1^n` and checking bitwise complement. -/
private def twoQueryXorTester : OracleDistinguisher := fun n _ => do
  let y₀ ← ProbOracleComp.query ((), List.replicate n false)
  let y₁ ← ProbOracleComp.query ((), List.replicate n true)
  pure (decide (y₁ = y₀.map (! ·)))

private theorem isQueryBounded_twoQueryXorTester (n : ℕ) :
    Game.WithinQueries n 2 twoQueryXorTester :=
  (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query ((), List.replicate n true)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- At `n = 2`, `twoQueryXorTester` breaks `xorMaskPRF` in `2` queries with advantage `3 / 4`
(refuting `Game.WithinQueries` for any error `≤ 1 / 2`, where a `t ≥ 2` multi-key bound
`t * ε ≥ 1` would be vacuous). -/
private theorem test_xorMask_twoQuery_attack_at_two :
    Game.advantage (ProbComp.eval (prfRealGame id xorMaskPRF twoQueryXorTester 2))
        (ProbComp.eval (prfIdealGame id id twoQueryXorTester 2)) = 3 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun a n => ProbComp.eval (prfRealGame id xorMaskPRF a n))
        (fun a n => ProbComp.eval (prfIdealGame id id a n))
        Game.WithinQueries (fun _ _ => 1 / 2) := by
  have hreal : ProbComp.eval (prfRealGame id xorMaskPRF twoQueryXorTester 2) = PMF.pure true := by
    have hchk : ∀ key : List Bool, key.length = 2 →
        xorMaskPRF key (List.replicate 2 true) =
          (xorMaskPRF key (List.replicate 2 false)).map (! ·) := by
      intro key hk
      rcases key with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> simp_all [xorMaskPRF]
    simp only [prfRealGame, twoQueryXorTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pure_bind, prfOracle, List.length_replicate, ↓reduceIte, id_eq,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, BitString.uniformList,
      PMF.bind_map, Function.comp_def]
    simp only [hchk (List.ofFn _) List.length_ofFn, decide_true, PMF.bind_const]
  have hideal : Game.succProbability (ProbComp.eval (prfIdealGame id id twoQueryXorTester 2)) =
      (4 : ℝ≥0)⁻¹ := by
    let x₀ : BitString 2 := BitString.ofList 2 [false, false]
    let x₁ : BitString 2 := BitString.ofList 2 [true, true]
    have hne : x₀ ≠ x₁ := by decide
    let e : Bool ↪ BitString 2 :=
      ⟨fun b => if b then x₁ else x₀, fun a b hab => by
        cases a <;> cases b <;> simp_all [hne.symm]⟩
    have hemb := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString 2) e
    have hpred : ∀ (table : BitString 2 → BitString 2),
        decide (List.ofFn (table x₁) = (List.ofFn (table x₀)).map (! ·)) =
          decide ((fun i => !(table x₀ i)) = table x₁) := fun table => by
      simp only [decide_eq_decide, List.map_ofFn, List.ofFn_injective.eq_iff]
      exact eq_comm
    have heval : ProbComp.eval (prfIdealGame id id twoQueryXorTester 2) =
        (PMF.uniformOfFintype (BitString 2)).bind fun a =>
          (PMF.uniformOfFintype (BitString 2)).bind fun b =>
            PMF.pure (decide ((fun i => !(a i)) = b)) := by
      simp only [prfIdealGame, twoQueryXorTester, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, randomFunctionOracle,
        List.length_replicate, ↓reduceIte, id_eq, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      have h1 : (fun table : BitString 2 → BitString 2 =>
          PMF.pure (decide (List.ofFn (table x₁) = (List.ofFn (table x₀)).map (! ·)))) =
          (fun g : Bool → BitString 2 => PMF.pure (decide ((fun i => !(g false i)) = g true))) ∘
            (fun table (b : Bool) => table (e b)) := by
        funext table
        exact congrArg PMF.pure (hpred table)
      rw [show BitString.ofList 2 (List.replicate 2 true) = x₁ from rfl,
        show BitString.ofList 2 (List.replicate 2 false) = x₀ from rfl,
        h1, ← PMF.bind_map, hemb,
        ← Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.boolArrowEquivProd (BitString 2)).symm]
      simp only [Equiv.boolArrowEquivProd_symm_apply, Bool.false_eq_true, ↓reduceIte]
    unfold Game.succProbability
    rw [heval, PMF.bind_apply]
    simp only [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hadv : Game.advantage (ProbComp.eval (prfRealGame id xorMaskPRF twoQueryXorTester 2))
      (ProbComp.eval (prfIdealGame id id twoQueryXorTester 2)) = 3 / 4 := by
    rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]
    exact tsub_eq_of_eq_add (by norm_num)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 2 2 twoQueryXorTester
    (isQueryBounded_twoQueryXorTester 2) ?_⟩
  rw [hadv]
  norm_num

/-! ### 2. Non-vacuity and double-hybrid checks (`constZeroGen`, `constZeroPRF`) -/

private def constZeroGen (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length) false

private def zeroQueryTester : OracleDistinguisher := fun n _ => do
  let reply ← ProbOracleComp.query ((), List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfReal_constZeroGen_true (n : ℕ) :
    ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester n) true = 1 := by
  have heval1 : ∀ (m : ℕ) (seed : List Bool),
      GGM.eval constZeroGen seed (List.replicate (m + 1) false) =
        List.replicate seed.length false := by
    intro m
    induction m with
    | zero =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons]
      simp [GGM.eval, GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
    | succ m ih =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons, ih]
      simp [GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
  simp only [prfRealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind, prfOracle, List.length_replicate, ↓reduceIte, id_eq]
  simp_rw [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [_root_.PMF.bind_apply]
  have hterm : ∀ key : List Bool, (BitString.uniformList n) key *
      _root_.PMF.pure (decide (GGM.eval constZeroGen key (List.replicate n false) =
        List.replicate n false)) true = (BitString.uniformList n) key := by
    intro key
    by_cases hk : key ∈ (BitString.uniformList n).support
    · have hlen := BitString.length_of_mem_support_uniformList hk
      cases n with
      | zero =>
        simp only [List.length_eq_zero_iff] at hlen
        subst hlen
        simp [GGM.eval]
      | succ m =>
        rw [heval1 m key, hlen]
        simp
    · rw [_root_.PMF.mem_support_iff, not_not] at hk
      simp [hk]
  rw [tsum_congr hterm, _root_.PMF.tsum_coe]

private theorem eval_singlePoint_eq_uniform {n : ℕ} (q0 : BitString n) :
    (Probability.PMF.uniformOfFintype (BitString n → BitString n)).map (fun f => f q0) =
      Probability.PMF.uniformOfFintype (BitString n) := by
  let e : Unit ↪ BitString n := ⟨fun _ => q0, fun _ _ _ => rfl⟩
  have hemb := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString n) e
  have heq : (fun f : BitString n → BitString n => f q0) =
      ⇑(Equiv.funUnique Unit (BitString n)) ∘ (fun f (i : Unit) => f (e i)) := rfl
  rw [heq, ← _root_.PMF.map_comp, hemb, Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.funUnique Unit (BitString n))]

private theorem prfIdeal_zeroQueryTester_true (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame id id zeroQueryTester n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let q0 : BitString n := BitString.ofList n (List.replicate n false)
  let zeroWord : BitString n := fun _ => false
  have hcheck : ∀ w : BitString n,
      decide (List.ofFn w = List.replicate n false) = decide (w = zeroWord) := by
    intro w
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h
      funext i
      simpa using congrArg (fun l => l.getD i.val false) h
    · intro h
      rw [h]
      simp
  have heval : ProbComp.eval (prfIdealGame id id zeroQueryTester n) =
      (Probability.PMF.uniformOfFintype (BitString n)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfIdealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pure_bind, randomFunctionOracle, List.length_replicate, ↓reduceIte,
      id_eq, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hcomp : (fun f : BitString n → BitString n =>
        _root_.PMF.pure (decide (List.ofFn (f (BitString.ofList n (List.replicate n false))) =
          List.replicate n false))) =
        _root_.PMF.pure ∘ ((fun w : BitString n =>
          decide (List.ofFn w = List.replicate n false)) ∘ (fun f => f q0)) := rfl
    rw [hcomp, _root_.PMF.bind_pure_comp, ← _root_.PMF.map_comp, eval_singlePoint_eq_uniform q0]
    congr 1 with w : 1
    exact hcheck w
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check: `constZeroGen` achieves concrete advantage `1 / 2` with `1` query at
`n = 1`. -/
private theorem not_constZeroGen_ggm_at_one :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1))
      (ProbComp.eval (prfIdealGame id id zeroQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have h1 : ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1) =
      _root_.PMF.pure true := by
    ext b
    cases b
    · simp only [_root_.PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
      have ht := prfReal_constZeroGen_true 1
      have hsum := _root_.PMF.tsum_coe (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen)
        zeroQueryTester 1))
      rw [tsum_bool, ht] at hsum
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    · simpa [_root_.PMF.pure_apply] using prfReal_constZeroGen_true 1
  have h2 := prfIdeal_zeroQueryTester_true 1
  rw [h1, Game.advantage_pure_true_left, Game.failProbability_eq, h2]
  exact tsub_eq_of_eq_add (by norm_num)

/-- Applying `GGM.advantage_le_doubleHybrid` at `n = 1, q = 1` together with
`not_constZeroGen_ggm_at_one` shows `GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1`
attains PRG advantage at least `1 / 2`. -/
private theorem test_constZeroGen_doubleHybrid_splice_ge :
    (2 : ℝ≥0)⁻¹ ≤ Game.advantage
      (ProbComp.eval (prgRealGame constZeroGen
        (GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1) 1))
      (ProbComp.eval (prgIdealGame (fun m => 2 * m)
        (GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1) 1)) := by
  have hq : (zeroQueryTester 1 []).IsQueryBounded 1 := by
    unfold zeroQueryTester
    exact (ProbOracleComp.IsQueryBounded.query ((), List.replicate 1 false)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hdb := GGM.advantage_le_doubleHybrid constZeroGen zeroQueryTester 1 1 hq
  rw [not_constZeroGen_ggm_at_one] at hdb
  simpa using hdb

example (m : ℕ) (challenge : List Bool) :
    GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1 m challenge =
      spliceTest (BitString.sampleList (2 * m)) (constZeroGen <$> BitString.sampleList m)
        0 0 (GGM.sampleGame constZeroGen zeroQueryTester m 0) challenge :=
  rfl

example (aux : List Bool) :
    (prfMultiReduction xorMaskPRF 4 0
      (fun (_ : ℕ) (a : List Bool) => do
        let reply ← ProbOracleComp.query ((⟨0, by decide⟩ : Fin 4), a)
        pure (decide (reply = a))) 1 aux).IsQueryBounded 1 := by
  let adv : MultiKeyDistinguisher 4 := fun _ a => do
    let reply ← ProbOracleComp.query ((⟨0, by decide⟩ : Fin 4), a)
    pure (decide (reply = a))
  refine isQueryBounded_prfMultiReduction xorMaskPRF 4 0 1 1 adv aux ?_
  exact (ProbOracleComp.IsQueryBounded.query ((⟨0, by decide⟩ : Fin 4), aux)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private def constZeroPRF (_ query : List Bool) : List Bool :=
  List.replicate query.length false

private def zeroMultiQueryTester : MultiKeyDistinguisher 3 := fun n _ => do
  let reply ← ProbOracleComp.query (⟨0, by decide⟩, List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfIdeal_zeroMultiQueryTester_true :
    Game.succProbability (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) =
      (2 : ℝ≥0)⁻¹ := by
  let q0 : BitString 1 := BitString.ofList 1 [false]
  let zeroWord : BitString 1 := fun _ => false
  have heval : ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1) =
      (Probability.PMF.uniformOfFintype (BitString 1)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfMultiIdealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, randomFunctionOracle,
      List.length_replicate, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [show (fun x : Fin 3 → BitString 1 → BitString 1 =>
        _root_.PMF.pure (decide (List.ofFn (x ⟨0, by decide⟩
          (BitString.ofList 1 (List.replicate 1 false))) = List.replicate 1 false))) =
        _root_.PMF.pure ∘ (fun x : Fin 3 → BitString 1 → BitString 1 =>
          decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) from rfl,
      _root_.PMF.bind_pure_comp]
    let e0 : Unit ↪ Fin 3 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
    have h0 := Probability.PMF.uniformOfFintype_pi_map_comp_embedding
      (α := BitString 1 → BitString 1) e0
    have hproj : (Probability.PMF.uniformOfFintype (Fin 3 → BitString 1 → BitString 1)).map
        (fun x => x ⟨0, by decide⟩ q0) = Probability.PMF.uniformOfFintype (BitString 1) := by
      have h1 : (fun x : Fin 3 → BitString 1 → BitString 1 => x ⟨0, by decide⟩ q0) =
          ((fun w : BitString 1 → BitString 1 => w q0) ∘
            ⇑(Equiv.funUnique Unit (BitString 1 → BitString 1))) ∘
            (fun x (i : Unit) => x (e0 i)) := rfl
      rw [h1, ← _root_.PMF.map_comp, h0, ← _root_.PMF.map_comp,
        Probability.PMF.uniformOfFintype_map_equiv
          (Equiv.funUnique Unit (BitString 1 → BitString 1)),
        eval_singlePoint_eq_uniform q0]
    have hcomp : (fun x : Fin 3 → BitString 1 → BitString 1 =>
        decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) =
        (fun w : BitString 1 => decide (List.ofFn w = [false])) ∘
          (fun x => x ⟨0, by decide⟩ q0) := rfl
    rw [hcomp, ← _root_.PMF.map_comp, hproj]
    congr 1 with w : 1
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h; funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]
      simpa using congrArg (fun l => l.getD 0 false) h
    · intro h; rw [h]; simp
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check for multi-key PRF: `constZeroPRF` achieves distinguishing advantage
`1 / 2` with `1` query at `n = 1` across `t = 3` keys. -/
private theorem not_constZeroPRF_multiKey_at_one :
    Game.advantage (ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1))
      (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1) =
      _root_.PMF.pure true := by
    simp only [prfMultiRealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, prfOracle,
      List.length_replicate, ↓reduceIte, constZeroPRF]
    ext b
    cases b <;> simp [_root_.PMF.tsum_coe]
  have hideal := prfIdeal_zeroMultiQueryTester_true
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]
  exact tsub_eq_of_eq_add (by norm_num)

end Cslib.Tests.ConcreteGGMMultiKeyPRF

end ConcreteGGMMultiKeyPRFSection

/-! ## ConcretePrfCircuitLowerBound -/

section ConcretePrfCircuitLowerBoundSection

namespace CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound

open Cslib Cslib.Crypto Cslib.Circuits Cslib.Probability
open scoped NNReal

private def proj0Circuit2 : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input 0⟩

private theorem proj0Circuit2_computes :
    proj0Circuit2.Computes fullInterpretation
      (single (fun x : BitString 2 => x ⟨0, by decide⟩)) := by
  intro x
  funext j
  fin_cases j
  simp only [Circuit.eval, proj0Circuit2, Program.trace, Function.comp_apply, Wire.elim_input,
    single]
  rfl

private theorem proj0Circuit2_hasIsolatedVar : proj0Circuit2.HasIsolatedVar := by
  refine ⟨1, ?_, ?_⟩
  · rfl
  · intro h
    rw [Circuit.outputsFinset, Finset.mem_image] at h
    obtain ⟨j, -, hj⟩ := h
    exact absurd (congrArg Fin.val (Wire.input.inj hj)) (by decide)

/-- `zeroInputDistinguisher false` genuinely rejects an empty oracle reply `[]`. -/
private theorem test_zeroInputDistinguisher_rejects_empty :
    ProbComp.eval ((zeroInputDistinguisher false 2 []).run fun _ => pure []) =
      PMF.pure false := by
  simp only [zeroInputDistinguisher, ProbOracleComp.run, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, map_pure, List.take_nil, List.headD_nil,
    Bool.not_false, ProbComp.eval_pure]
  rfl

/-- Concrete `1`-query `Game.WithinQueries` ideal probability (`1 / 2`), advantage (`1 / 2`), and
refutation against the constant-`false` ensemble using `zeroInputDistinguisher false`. -/
private theorem test_zeroInputDistinguisher_constFalse :
    let d : ∀ n, PMF (BitString n → Bool) := fun _ => PMF.pure (fun _ => false)
    Game.WithinQueries 2 1 (zeroInputDistinguisher false) ∧
      Game.succProbability (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      Game.advantage (booleanPRFRealGame d (zeroInputDistinguisher false) 2)
          (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame d) booleanPRFIdealGame
          Game.WithinQueries (fun _ _ => 1 / 4) := by
  intro d
  have hconst : ∀ f ∈ (d 2).support,
      f (BitString.ofList 2 (List.replicate 2 false)) = false := by
    intro f hf
    dsimp only [d] at hf
    rw [PMF.support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  have hw : Game.WithinQueries 2 1 (zeroInputDistinguisher false) :=
    isQueryBounded_zeroInputDistinguisher false 2 []
  have hadv := advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half false hconst
  refine ⟨hw, succProbability_booleanPRFIdealGame_zeroInputDistinguisher false 2, hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 2 1 (zeroInputDistinguisher false) hw ?_
  rw [hadv]
  norm_num

/-- Concrete `Game.WithinQueries` separation (`q = 2 * 2 ^ 2 = 8`) at `n = 2` for the
first-coordinate projection via `isolatedVarDistinguisher`. -/
private theorem test_isolatedVarDistinguisher_proj0 :
    let proj0 : ∀ n, BitString n → Bool :=
      fun n => if h : 0 < n then fun x => x ⟨0, h⟩ else fun _ => false
    Game.WithinQueries 2 (2 * 2 ^ 2) isolatedVarDistinguisher ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame fun k => PMF.pure (proj0 k))
          booleanPRFIdealGame Game.WithinQueries (fun _ _ => 1 / 4) := by
  intro proj0
  have hcomp : proj0Circuit2.Computes fullInterpretation (single (proj0 2)) := by
    have heq : proj0 2 = fun x : BitString 2 => x ⟨0, by decide⟩ := by
      funext x
      simp only [proj0, Nat.ofNat_pos, ↓reduceDIte]
    rw [heq]
    exact proj0Circuit2_computes
  refine ⟨isQueryBounded_isolatedVarDistinguisher 2 [],
    not_indistinguishableWithin_withinQueries_booleanPRF_of_hasIsolatedVar (n := 2) (by decide)
      (fun f hf => ?_) (by norm_num)⟩
  rw [PMF.support_pure, Set.mem_singleton_iff] at hf
  rw [hf]
  exact ⟨proj0Circuit2, hcomp, proj0Circuit2_hasIsolatedVar⟩

/-- Non-vacuous finite-`n` `B₂`-circuit gate lower bound at the threshold `n = 62`: for the
uniform Boolean ensemble (`0` advantage under `Game.WithinQueries`), the slack falls strictly below
`1`, yielding a `62`-bit function needing at least `2 * 62 - 2 = 122` gates. -/
private theorem test_complexity_lower_bound_n62 :
    ∃ f : BitString 62 → Bool,
      2 * 62 - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) := by
  have hsec : Game.IndistinguishableWithin
      (booleanPRFRealGame fun n => PMF.uniformOfFintype (BooleanFunction n))
      booleanPRFIdealGame Game.WithinQueries (fun _ _ => 0) := fun _ _ _ _ => by
    simp only [booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self, le_refl]
  obtain ⟨f, -, hle⟩ := exists_mem_support_two_mul_sub_two_le_complexity_withinQueries hsec
    (n := 62) (by decide) (by norm_num)
  exact ⟨f, hle⟩

/-- Non-vacuous finite-`n` failure bounds at `n = 62`: both
`prob_complexity_lt_two_mul_sub_two_le_withinQueries` (at `ε = 1 / 100`) and the unconditional
`prob_complexity_lt_two_mul_sub_two_le_advantage` yield concrete bounds strictly `< 1` on the
uniform `62`-bit Boolean ensemble. -/
private theorem test_n62_withinQueries_and_advantage_lt_one :
    let D := fun n => PMF.uniformOfFintype (BooleanFunction n)
    let p := ((PMF.map
      (fun f : BooleanFunction 62 =>
        decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * 62 - 2))
      (D 62)) true).toNNReal
    (p ≤ (1 / 100 : ℝ≥0) + (1 / 100 : ℝ≥0) +
        ((62 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 62 +
          (62 : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ 62 + (7 / 8 : ℝ≥0) ^ 62)) ∧
      ((1 / 100 : ℝ≥0) + (1 / 100 : ℝ≥0) +
        ((62 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 62 +
          (62 : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ 62 + (7 / 8 : ℝ≥0) ^ 62))) < 1) ∧
    (p ≤ Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher 62)
            (booleanPRFIdealGame isolatedVarDistinguisher 62) +
          Game.advantage (booleanPRFRealGame D criticalPathDistinguisher 62)
            (booleanPRFIdealGame criticalPathDistinguisher 62) +
          ((62 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 62 +
            (62 : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ 62 + (7 / 8 : ℝ≥0) ^ 62)) ∧
      Game.advantage (booleanPRFRealGame D isolatedVarDistinguisher 62)
            (booleanPRFIdealGame isolatedVarDistinguisher 62) +
          Game.advantage (booleanPRFRealGame D criticalPathDistinguisher 62)
            (booleanPRFIdealGame criticalPathDistinguisher 62) +
          ((62 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 62 +
            (62 : ℝ≥0) ^ 2 * ((1 / 2 : ℝ≥0) ^ 62 + (7 / 8 : ℝ≥0) ^ 62)) < 1) := by
  intro D p
  have hunif : Game.IndistinguishableWithin (booleanPRFRealGame D) booleanPRFIdealGame
      Game.WithinQueries (fun _ _ => (1 / 100 : ℝ≥0)) := fun _ _ _ _ => by
    simp only [D, booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self, zero_le]
  refine ⟨⟨prob_complexity_lt_two_mul_sub_two_le_withinQueries hunif (by decide), by norm_num⟩,
    ⟨prob_complexity_lt_two_mul_sub_two_le_advantage D (by decide), ?_⟩⟩
  simp only [D, booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self, zero_add]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound

end ConcretePrfCircuitLowerBoundSection

/-! ## ConcretePrgNisanNw -/

section ConcretePrgNisanNwSection

namespace CslibFrontierTests.Crypto.ConcretePrgNisanNw

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.PRG Finset
open scoped NNReal

/-! ### 1. Nisan concrete bounds and width-`2` / support breaks -/

/-- `k = 0` boundary: `bitGenerator 2 0` fools all read-once tests with `0` advantage. -/
private theorem nisan_k0_zero_error :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        (Nisan.bitGenerator 2 0).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ _ => (0 : ℝ≥0)) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 2) (fun _ => 0)
  refine h.mono ?_
  intro m w
  simp

/-- Concrete `bitGenerator` instantiation at `n = 4, k = 2` (`(2 ^ 2 - 1) * w / 8`). -/
private theorem nisan_bitGenerator_4_2 :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        (Nisan.bitGenerator 4 2).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ w => (3 * w : ℝ≥0) / 8) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 4) (fun _ => 2)
  refine h.mono ?_
  intro m w
  have hsq : NNReal.sqrt (2 ^ 4 : ℝ≥0) = 4 := by
    rw [← NNReal.coe_inj]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  rw [← NNReal.coe_le_coe]
  push_cast [hsq, NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 ^ 2 by norm_num)]
  norm_num

/-- `bitGenerator 1 2` is broken with exact advantage `1 / 4` by a width-`2` read-once program,
refuting `ε = 1 / 5`. -/
private theorem nisan_bitGenerator_1_2_width2_break :
    (Nisan.bitGenerator 1 2).advantage (Nisan.firstFourParityAdv (2 ^ 2 * 1)) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          (Nisan.bitGenerator 1 2).realExperiment (A m))
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          Generator.idealExperiment (A m))
        (fun m (w : ℕ) A => IsReadOnceTest w (A m))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hadv := Nisan.advantage_bitGenerator_one_firstFourParity (k := 2) (by decide)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 2
    (fun m => Nisan.firstFourParityAdv (2 ^ 2 * 1))
    (Nisan.isReadOnceTest_firstFourParityAdv _) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-! ### 2. Nisan–Wigderson concrete designs, attacks, and non-vacuous fooling witnesses -/

/-- Explicit `(4, 2, 1, 6)` combinatorial stretching design: all six `2`-subsets of `Fin 4`
have pairwise intersection size at most `1`. -/
private def design4216 : NisanWigderson.Design 4 2 1 6 where
  block
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}
    | ⟨2, _⟩ => {0, 3}
    | ⟨3, _⟩ => {1, 2}
    | ⟨4, _⟩ => {1, 3}
    | ⟨5, _⟩ => {2, 3}
  card_block i := by fin_cases i <;> decide
  card_inter_le {i j} hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Degenerate repeated-block `(2, 2, 2, 2)` design where blocks `0` and `1` coincide. -/
private def designDup : NisanWigderson.Design 2 2 2 2 where
  block _ := {0, 1}
  card_block _ := by decide
  card_inter_le _ := by decide

/-- Biased `2`-bit predicate `x ↦ x 0 && x 1` (`dens = 1 / 4`). -/
private def fAnd : BooleanFunction 2 := fun x => x 0 && x 1

/-- Balanced `2`-bit predicate `x ↦ x 0` (`dens = 1 / 2`). -/
private def fBal : BooleanFunction 2 := fun x => x 0

/-- `0`-gate projection bias break: `nwWireTest` distinguishes `generator design4216 fAnd` with
exact advantage `1 / 4`, refuting `ε = 1 / 5` at `S = 0`. -/
private theorem nw_wire_bias_break :
    (NisanWigderson.generator design4216 fAnd).advantage (NisanWigderson.nwWireTest 6 0) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          (NisanWigderson.generator design4216 fAnd).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          Generator.idealExperiment (A j))
        (fun j (S : ℕ) A => IsCircuitTest S (A j))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hdens : (Finset.dens {x : Fin 2 → Bool | fAnd x = true} : ℝ) = 1 / 4 := by
    rw [Finset.dens_eq_card_div_card]
    have hcard : #{x : Fin 2 → Bool | fAnd x = true} = 1 := by decide
    have htot : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard, htot]
    norm_num
  have hadv : (NisanWigderson.generator design4216 fAnd).advantage
      (NisanWigderson.nwWireTest 6 0) = 1 / 4 := by
    rw [NisanWigderson.advantage_nwGenerator_nwWireTest, hdens]
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => NisanWigderson.nwWireTest 6 0) (NisanWigderson.isCircuitTest_nwWireTest 6 0) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-- `5`-gate block-equality break: even with balanced `fBal`, coinciding blocks in `designDup`
yield exact advantage `1 / 2`, refuting `ε = 1 / 3` at `S = 5`. -/
private theorem nw_block_eq_break :
    (NisanWigderson.generator designDup fBal).advantage
        (NisanWigderson.nwBlockEqTest 2 0 1) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          (NisanWigderson.generator designDup fBal).realExperiment (A r))
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          Generator.idealExperiment (A r))
        (fun r (S : ℕ) A => IsCircuitTest S (A r))
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hadv := NisanWigderson.advantage_nwGenerator_nwBlockEqTest_of_block_eq
    designDup fBal (i := 0) (j := 1) (by decide) rfl
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 5
    (fun _ => NisanWigderson.nwBlockEqTest 2 0 1)
    (NisanWigderson.isCircuitTest_nwBlockEqTest 2 0 1) ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

/-- Non-vacuous stretching Nisan–Wigderson circuit-fooling witness (`ℓ = 640000 < m = 640001`,
`n = 400`, `a = 3`, fooling sizes `≤ 1000` and `≤ 2000` with error `1 / 10`), constructed
unconditionally from `Design.nonempty_four_mul_sq` and `exists_forall_complexity_le_card_agree_lt`
via both `nwGenerator_indistinguishableWithin` and
`nwGenerator_averageCaseHard_indistinguishableWithin`. -/
private theorem nw_stretching_fooling_witness :
    ∃ (D : NisanWigderson.Design (4 * 400 ^ 2) 400 3 (4 * 400 ^ 2 + 1))
      (f : BooleanFunction 400),
      Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          (NisanWigderson.generator D f).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ 1000 ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 10 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          (NisanWigderson.generator D f).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (BitString (4 * 400 ^ 2 + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ 2000 ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 10 : ℝ≥0)) := by
  obtain ⟨D0⟩ := NisanWigderson.Design.nonempty_four_mul_sq 400 4
  let D : NisanWigderson.Design (4 * 400 ^ 2) 400 3 (4 * 400 ^ 2 + 1) :=
    D0.subfamily (Fin.castLEEmb (by decide))
  obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt (n := 400) le_rfl
  have hS_pow : (2 ^ 40 : ℝ) ≤ S := by
    rw [show ((400 : ℕ) : ℝ) / 10 = (40 : ℕ) by norm_num, Real.rpow_natCast] at hS
    exact hS
  have hS_nat : 2 ^ 40 ≤ S := by exact_mod_cast hS_pow
  have hneed1 : 1000 + 1 + (4 * 400 ^ 2 + 1) * (2 ^ 3 * (2 * 3 + 3) + 1) + 1 ≤ S := by omega
  have hneed2 : 2000 + 1 + (4 * 400 ^ 2 + 1) * (2 ^ 3 * (2 * 3 + 3) + 1) + 1 ≤ S := by omega
  have hslack : ((4 * 400 ^ 2 + 1 : ℕ) : ℝ) < ((1 / 10 : ℝ≥0) : ℝ) * S := by
    have : (10 * (4 * 400 ^ 2 + 1) : ℝ) < S := by
      exact_mod_cast (by omega : 10 * (4 * 400 ^ 2 + 1) < S)
    push_cast
    linarith
  have h1 := NisanWigderson.nwGenerator_indistinguishableWithin (fun _ => D) (fun _ => f)
    (fun _ => 1000) (fun _ => (1 / 10 : ℝ≥0)) fun _ _ g hg => by
      refine (hf g (hg.trans hneed1)).le.trans ?_
      have hspos : (0 : ℝ) < S := by positivity
      have hmpos : (0 : ℝ) < (4 * 400 ^ 2 + 1 : ℕ) := by positivity
      rw [add_le_add_iff_left, div_le_div_iff₀ hspos hmpos]
      simpa using hslack.le
  have h2 := NisanWigderson.nwGenerator_averageCaseHard_indistinguishableWithin
    (fun _ => D) (fun _ => f) (fun _ => 2000) (fun _ => (1 / 10 : ℝ≥0))
    (fun _ _ => (Cslib.Circuits.Boolean.isAverageCaseHard_iff_of_pos (by omega)).2 fun g hg =>
      (hf g hg).le)
    (fun _ _ => hneed2) (fun _ => hslack.le)
  exact ⟨D, f, h1, h2⟩

private theorem table_poly_lt_exp (c k : ℕ) :
    c * (10 * 2 ^ (k + c + 10) + k + (k + 1) + 1) ^ c < 2 ^ (2 ^ (k + c + 10)) := by
  let t := k + c + 10
  have hquad : ∀ y : ℕ, y * (y + 15) < 2 ^ (y + 10) := fun y => by
    induction y with
    | zero => norm_num
    | succ y ih =>
      have hy : 2 * y + 16 < 2 ^ (y + 10) := by
        have hlt := Nat.lt_two_pow_self (n := y)
        calc 2 * y + 16 ≤ 2 * 2 ^ y + 16 := by omega
          _ < 2 ^ 10 * 2 ^ y := by nlinarith [Nat.one_le_two_pow (n := y)]
          _ = 2 ^ (y + 10) := by rw [← pow_add, add_comm]
      rw [pow_succ']
      nlinarith
  have hk : k + 1 ≤ 2 ^ t := by
    refine (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_right (by omega) ?_)
    dsimp [t]
    omega
  have harg : 10 * 2 ^ t + k + (k + 1) + 1 ≤ 2 ^ (t + 4) := by
    rw [show 2 ^ (t + 4) = 16 * 2 ^ t by rw [pow_add, mul_comm]; norm_num]
    omega
  have hpoly : c * (10 * 2 ^ t + k + (k + 1) + 1) ^ c ≤ 2 ^ (c * (t + 5)) := by
    calc c * (10 * 2 ^ t + k + (k + 1) + 1) ^ c
        ≤ 2 ^ c * (2 ^ (t + 4)) ^ c :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left harg c)
      _ = 2 ^ (c * (t + 5)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hexp : c * (t + 5) < 2 ^ t := by
    dsimp only [t]
    exact (Nat.mul_le_mul (Nat.le_add_left c k) (le_of_eq (by omega))).trans_lt (hquad (k + c))
  exact hpoly.trans_lt (Nat.pow_lt_pow_right (by omega) hexp)

/-- Non-vacuous instantiation of `tableGenerator_indistinguishableWithin_one_sixth` using a hard
truth-table family above any polynomial circuit threshold. -/
private theorem tableGenerator_one_sixth_witness :
    ∃ (n : ℕ → ℕ) (f : ∀ k, BooleanFunction (n k)),
      Game.IndistinguishableWithin
        (fun (A : ∀ k, PRG.Adversary (BitString (k + 1))) k =>
          (Generator.mk (NisanWigderson.tableGenerator (n k) k (k + 1) (f k))).realExperiment (A k))
        (fun (A : ∀ k, PRG.Adversary (BitString (k + 1))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ k ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  obtain ⟨c, hc⟩ := NisanWigderson.tableGenerator_indistinguishableWithin_one_sixth
  let n : ℕ → ℕ := fun k => 10 * 2 ^ (k + c + 10)
  have hex : ∀ k, ∃ f : BooleanFunction (n k),
      c * (n k + k + (k + 1) + 1) ^ c < complexity interpretation (single f) := fun k => by
    have hn400 : 400 ≤ n k := (by norm_num : 400 ≤ 10 * 2 ^ 10).trans
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt hn400
    have hSn : 2 ^ 2 ^ (k + c + 10) ≤ S := by
      have hdiv : ((n k : ℝ) / 10) = ((2 ^ (k + c + 10) : ℕ) : ℝ) := by
        simp only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        ring
      rw [hdiv, Real.rpow_natCast] at hS
      exact_mod_cast hS
    have hS2 : 2 ≤ S := (Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow).trans hSn
    have hSlt : S < complexity interpretation (single f) := by
      by_contra! hle
      have hag := hf f hle
      rw [show (#{x : BitString (n k) | f x = f x} : ℝ) / 2 ^ n k = 1 by simp [BitString]] at hag
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ S by exact_mod_cast hS2)]
    exact ⟨f, ((table_poly_lt_exp c k).trans_le hSn).trans hSlt⟩
  choose f hf using hex
  exact ⟨n, f, hc n id (fun k => k + 1) f fun k _ => hf k⟩

/-! ### 3. Parallel PRG composition bounds and amplification breaks -/

/-- Simple non-uniform PRG mapping `b : Bool` to `(b, b)`. -/
private def pairRepeat : Generator Bool (Bool × Bool) :=
  ⟨fun b => (b, b)⟩

/-- Equality test on `Bool × Bool`: true for `(false, false)` and `(true, true)`. -/
private def eqBoolTest (p : Bool × Bool) : Bool :=
  decide (p.1 = p.2)

private theorem ideal_eqBoolTest :
    (Generator.idealExperiment (fun x => PMF.pure (eqBoolTest x)) true).toReal = 1 / 2 := by
  rw [Generator.toReal_idealExperiment_pure, Finset.dens_eq_card_div_card]
  have hc : #{x : Bool × Bool | eqBoolTest x = true} = 2 := by decide
  have ht : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hc, ht]
  norm_num

/-- `n = 0` boundary: `pairRepeat.parallel 0` has `0` distinguishing advantage on the constant
`true` test. -/
private theorem parallel_zero_pairRepeat_const :
    (pairRepeat.parallel 0).advantage (fun _ => PMF.pure true) = 0 := by
  have h := Generator.parallel_zero_indistinguishableWithin (fun _ => pairRepeat)
    (fun _ (_ : Unit) _ => True) 0 () (fun _ _ => PMF.pure true) trivial
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at h
  exact le_antisymm h (abs_nonneg _)

/-- Single-copy and `n = 2` coordinate-`1` projection / `n = 1` all-pass checks (`1 / 2`). -/
private theorem parallel_proj_and_allPass :
    pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 ∧
      (pairRepeat.parallel 2).advantage
          (Generator.parallelProjAdv (1 : Fin 2) (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 ∧
      (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) = 1 / 2 := by
  have hsingle : pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 := by
    rw [Generator.advantage, Generator.toReal_realExperiment_pure, ideal_eqBoolTest]
    have h1 : (Finset.dens {s : Bool | eqBoolTest (pairRepeat s) = true} : ℝ) = 1 := by
      rw [Finset.dens_eq_card_div_card]
      have hc : #{s : Bool | eqBoolTest (pairRepeat s) = true} = 2 := by decide
      have ht : Fintype.card Bool = 2 := by decide
      rw [hc, ht]
      norm_num
    rw [h1]
    norm_num
  have hproj : (pairRepeat.parallel 2).advantage
      (Generator.parallelProjAdv (1 : Fin 2) (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 := by
    rw [Generator.advantage_parallel_proj_eq, hsingle]
  have hall : (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) =
      1 / 2 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 1 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num)]
    norm_num
  exact ⟨hsingle, hproj, hall⟩

/-- `n = 3` conjunction amplification on `pairRepeat`: exact advantage `1 - (1 / 2) ^ 3 = 7 / 8`,
refuting `ε = 3 / 4`. -/
private theorem parallel_three_amplification_break {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) → Prop)
    {r : Resource}
    (hw : Within 0 r (fun _ => Generator.parallelAllPassAdv 3 eqBoolTest)) :
    (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) = 7 / 8 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) k =>
          (pairRepeat.parallel 3).realExperiment (A k))
        (fun (A : ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) k =>
          Generator.idealExperiment (A k))
        Within (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hadv : (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) =
      7 / 8 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 3 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num)]
    norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 r
    (fun _ => Generator.parallelAllPassAdv 3 eqBoolTest) hw ?_⟩
  rw [← NNReal.coe_lt_coe, ← Generator.advantage_eq_game, hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrgNisanNw

end ConcretePrgNisanNwSection

/-! ## ConcretePrpDhkeOt -/

section ConcretePrpDhkeOtSection

namespace CslibFrontierTests.Crypto.ConcretePrpDhkeOt

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### 2. Input-reading finite-control witness, concrete refutation, and DHKE transfer -/

/-- Input-reading finite-control CDH adversary echoing the left public element `gX`. -/
private def leftPublicCDH (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ _ gX _ => pure gX

private theorem isPPT_leftPublicCDH (F : PrimeOrderGroupFamily) : (leftPublicCDH F).IsPPT :=
  (F.encCDHInput_leftPublic_polyTime .id').isPPTOn.congr fun x => by
    simp [leftPublicCDH, ProbComp.eval_pure]

private def prime7 : PrimeDesc := ⟨7, by decide⟩

/-- Distinct inputs yield distinct output distributions under `leftPublicCDH`. -/
example :
    ProbComp.eval (leftPublicCDH primeFields 0 prime7 (1 : ZMod 7) (0 : ZMod 7)) ≠
      ProbComp.eval (leftPublicCDH primeFields 0 prime7 (2 : ZMod 7) (0 : ZMod 7)) := by
  intro h
  dsimp only [leftPublicCDH] at h
  change ProbComp.eval (pure (1 : ZMod 7)) = ProbComp.eval (pure (2 : ZMod 7)) at h
  rw [ProbComp.eval_pure, ProbComp.eval_pure] at h
  have h1 := congrArg (fun p : PMF (ZMod 7) => p 1) h
  have hne : (1 : ZMod 7) ≠ 2 := by decide
  simp [PMF.pure_apply, hne] at h1

/-- Positive finite-control witness (`PolyControlBudget`): `leftPublicCDH` and its converted key
guesser satisfy `WithinCDHPolyTime` and `WithinDHKeyGuessPolyTime` (with `.mono` monotonicity) at
a constant `PolyControlBudget`, while `states = 0` rejects both. -/
example (F : PrimeOrderGroupFamily) :
    ∃ r : PolyControlBudget,
      (∀ n, F.WithinCDHPolyTime n r (leftPublicCDH F)) ∧
      (∀ n, F.WithinDHKeyGuessPolyTime n r (F.cdhToDHKeyGuesser (leftPublicCDH F))) ∧
      (∀ n, F.WithinCDHPolyTime n ⟨r.tapes + 1, r.states + 1, r.coeff + 1, r.degree + 1⟩
        (leftPublicCDH F)) ∧
      ¬ F.WithinCDHPolyTime 0 ⟨r.tapes, 0, r.coeff, r.degree⟩ (leftPublicCDH F) := by
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH F).exists_withinCDHPolyTime
  refine ⟨r, hr, fun n => withinDHKeyGuessPolyTime_cdhToDHKeyGuesser (hr n), fun n => ?_, ?_⟩
  · exact (hr n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  · exact WithinCDHPolyTime.not_within_zero_states

/-- Concrete `primeFields` (`p = 7`) CDH refutation using input-reading `leftPublicCDH` (wins on
`b = 1` for every `a`, so success probability `≥ 1 / 7 > 1 / 8`). -/
example :
    ¬ Game.SuccWithin (primeFields.cdhGame fun _ => PMF.pure prime7)
        primeFields.WithinCDHPolyTime fun _ _ => 1 / 8 := by
  intro h
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH primeFields).exists_withinCDHPolyTime
  have hadv := h 0 r (leftPublicCDH primeFields) (hr 0)
  have hge : (1 / 7 : ℝ≥0) ≤
      Game.succProbability ((primeFields.cdhGame fun _ => PMF.pure prime7)
        (leftPublicCDH primeFields) 0) := by
    rw [Game.succProbability]
    have h7 : (1 / 7 : ℝ≥0) ≤ ((7 : ENNReal)⁻¹).toNNReal := by
      simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div, le_refl]
    refine h7.trans (ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_)
    have : NeZero (primeFields.order prime7) := ⟨by decide⟩
    rw [PrimeOrderGroupFamily.cdhGame, Game.withSetup_pure, Cslib.Crypto.cdhExperiment]
    simp only [leftPublicCDH, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind, PMF.bind_apply]
    have hsum : ((7 : ENNReal)⁻¹ : ENNReal) =
        ∑' _ : ZMod (primeFields.order prime7), (7 : ENNReal)⁻¹ * (7 : ENNReal)⁻¹ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card]
      have hord : primeFields.order prime7 = 7 := rfl
      rw [hord, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hsum]
    refine tsum_le_tsum fun a => ?_
    have hord : primeFields.order prime7 = 7 := rfl
    have ha : (PMF.uniformOfFintype (ZMod (primeFields.order prime7))) a = (7 : ENNReal)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ZMod.card, hord, Nat.cast_ofNat]
    rw [ha]
    gcongr
    refine le_trans ?_ (le_tsum _ (1 : ZMod (primeFields.order prime7)))
    have heq : a • (1 : ZMod ↑prime7) = (a * 1) • (1 : ZMod ↑prime7) := by rw [mul_one]
    have hdec : ∀ (d : Decidable (a • (1 : ZMod ↑prime7) = (a * 1) • (1 : ZMod ↑prime7))),
        @decide _ d = true := fun _ => decide_eq_true heq
    rw [hdec, PMF.pure_apply]
    simp only [↓reduceIte, mul_one]
    have hp7 : (↑prime7 : ℕ) = 7 := rfl
    have huni : (PMF.uniformOfFintype (ZMod ↑prime7)) 1 = (7 : ENNReal)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ZMod.card, hp7, Nat.cast_ofNat]
    rw [huni]
  have hlt : (1 / 8 : ℝ≥0) < (1 / 7 : ℝ≥0) := by norm_num
  exact hlt.not_ge (hge.trans hadv)

/-- Evaluating `dhKeyExchangeProb_succWithin_of_cdh` on input-reading `leftPublicCDH` at a concrete
`PolyControlBudget` (`n = 3`, additive sampling loss `2 / 2 ^ 3 = 1 / 4 < 1`). -/
example {ε : ℕ → PolyControlBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (primeFields.cdhGame fun _ => PMF.pure prime7)
      primeFields.WithinCDHPolyTime ε) :
    ∃ r : PolyControlBudget,
      Game.succProbability
          ((primeFields.dhKeyExchangeProb fun _ => PMF.pure prime7).anonKEGame
            (primeFields.cdhToDHKeyGuesser (leftPublicCDH primeFields)) 3) ≤
        ε 3 r + 2 / 2 ^ 3 ∧ (2 : ℝ≥0) / 2 ^ 3 < 1 := by
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH primeFields).exists_withinCDHPolyTime
  refine ⟨r, ?_, by norm_num⟩
  convert primeFields.dhKeyExchangeProb_succWithin_of_cdh (fun _ => PMF.pure prime7) hcdh 3 r
    (primeFields.cdhToDHKeyGuesser (leftPublicCDH primeFields))
    (withinDHKeyGuessPolyTime_cdhToDHKeyGuesser (hr 3))


end CslibFrontierTests.Crypto.ConcretePrpDhkeOt

end ConcretePrpDhkeOtSection

/-! ## ConcreteStageControlLfsr -/

section ConcreteStageControlLfsrSection

namespace CslibFrontierTests.Crypto.ConcreteStageControlLfsr

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def tapsConst (_ : ℕ) : List Bool := [true, false, true]

private def lenPlus1 (n : ℕ) : ℕ := n + 1

private theorem hlenPlus1_poly : PolynomiallyBounded lenPlus1 := by
  unfold lenPlus1
  exact PolynomiallyBounded.id.add (.const 1)

private theorem hg_tapsConst :
    ComputableInPolyTime (LFSR.wordGenerator tapsConst lenPlus1) encBits encBits := by
  have htaps : ComputableInPolyTime tapsConst encUnary encBits := by
    unfold tapsConst
    exact ComputableInPolyTime.const [true, false, true]
  have hlen : ComputableInPolyTime lenPlus1 encUnary encUnary := by
    unfold lenPlus1
    fun_prop
  exact LFSR.computableInPolyTime_wordGenerator htaps hlen

example :
    ¬ Game.WithinControlTimeUpTo encBool lenPlus1 0 ⟨1, 0, 10⟩
      (LFSR.rerunDistinguisher tapsConst lenPlus1) :=
  Game.not_withinControlTimeUpTo_zero_states

example :
    ∃ budget : ℕ → StageControlBudget,
      StageControlBudget.IsPolynomial budget ∧
      ∀ n, Game.WithinControlTimeUpTo encBool lenPlus1 n
        ⟨(budget n).tapes + 1, (budget n).states + 1, (budget n).steps + 1⟩
        (LFSR.rerunDistinguisher tapsConst lenPlus1) := by
  obtain ⟨budget, hpoly, hw⟩ := Game.exists_polyControlSchedule_of_isPPT
    (LFSR.isPPT_rerunDistinguisher hg_tapsConst) hlenPlus1_poly
  exact ⟨budget, hpoly, fun n => (hw n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinControlTimeUpTo encBool lenPlus1)
        (fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n) := by
  refine LFSR.not_indistinguishableWithin_wordGenerator hg_tapsConst
    fun tapes states T hT => ?_
  have hbound : PolynomiallyBounded (fun n => states * 3 ^ tapes + T n) :=
    (PolynomiallyBounded.const (states * 3 ^ tapes)).add hT
  have hneg :
      Filter.Tendsto (fun n => (((states * 3 ^ tapes + T n : ℕ) : ℝ≥0) / 2 ^ n : ℝ))
        Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, zero_mul] using
      (negligible_iff_coe.mp hbound.negligible_div_two_pow 0)
  obtain ⟨n, hn⟩ := (hneg.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  refine ⟨n, Nat.lt_succ_self n, ?_⟩
  exact_mod_cast hn

end CslibFrontierTests.Crypto.ConcreteStageControlLfsr

end ConcreteStageControlLfsrSection

/-! ## ConcreteRoKdf -/

section ConcreteRoKdfSection

namespace CslibFrontierTests.Crypto.ConcreteRoKdf

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.KeyDerivation Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped NNReal

example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ q => q * (1 / 2 ^ 8 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ _ => 1 / 17) ∧
    (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 8) (fun _ => 16))
      (fun _ => encBitString 8)).IsPPT (fun _ => encBitString 8) := by
  refine ⟨indistinguishableWithin_wordRO_of_guess
      (fun _ q => (OracleCodec.bitString (8 + 8)).decodeQuery ((), q))
      (fun _ => encBitString 128)
      (fun _ => uniformOfFintype (BitString (8 + 8)))
      (fun _ => Fin.take 8 (Nat.le_add_right 8 8)) (fun _ _ A _ =>
        guessAdvantage_uniformOfFintype_take_le 8 8 (A _)), ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 16
      (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 8) (fun _ => 16))
        (fun _ => encBitString 8))
      (fun x _ => by
        simpa only [length_bitStringSuffixWordCandidates] using
          isQueryBounded_candScanWordDistinguisher
            (bitStringSuffixWordCandidates (fun _ => 8) (fun _ => 16))
            (fun _ => encBitString 8) 0 x (encBitString 128 _)) ?_
    have hge := roAdvantage_bitStringSuffix_candScan_ge
      (fun _ => 8) (fun _ => 8) (fun _ => 128) (fun _ => 16) (n := 0) (by decide)
    rw [← NNReal.coe_lt_coe]
    refine hge.trans_lt' ?_
    norm_num
  · exact isPPT_bitStringSuffix_candScan (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.const 16)

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 1
    (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 0) (fun _ => 1))
      (fun _ => encBitString 8))
    (fun x _ => by
      simpa only [length_bitStringSuffixWordCandidates] using
        isQueryBounded_candScanWordDistinguisher
          (bitStringSuffixWordCandidates (fun _ => 0) (fun _ => 1))
          (fun _ => encBitString 8) 0 x (encBitString 128 _)) ?_
  have hge := roAdvantage_bitStringSuffix_candScan_ge
    (fun _ => 8) (fun _ => 0) (fun _ => 128) (fun _ => 1) (n := 0) (by decide)
  rw [← NNReal.coe_lt_coe]
  refine hge.trans_lt' ?_
  norm_num

end CslibFrontierTests.Crypto.ConcreteRoKdf

end ConcreteRoKdfSection

/-! ## ConcreteWeakPRF -/

section ConcreteWeakPRFSection

namespace CslibFrontierTests.Crypto.ConcreteWeakPRF

open Cslib Cslib.Crypto Cslib.Tests.ConcreteGGMMultiKeyPRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Non-vacuous `Game.WithinQueries` weak-PRF transfer on `xorMaskPRF` (and `zeroPatch xorMaskPRF`
at `n = 3, Q = 1` with advantage bound `1 / 8 < 1`), alongside separate strict oracle-PPT
preservation (`isOraclePPT_weakToPrfDistinguisher`). -/
example :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame xorMaskPRF adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) ∧
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch xorMaskPRF) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Game.WithinQueries (fun n q => (q : ℝ≥0) / 2 ^ n + (if q ≤ 1 then 0 else 1)) ∧
    (((1 : ℕ) : ℝ≥0) / 2 ^ 3 + (if (1 : ℕ) ≤ 1 then (0 : ℝ≥0) else 1) = 1 / 8 ∧
      (1 / 8 : ℝ≥0) < 1) ∧
    (∀ adv, IsOraclePPT encBool adv → IsOraclePPT encBool (weakToPrfDistinguisher adv)) := by
  have hweak := weakPrf_indistinguishableWithin_withinQueries_of_prf
    xorMaskPRF_length xorMaskPRF_withinQueries
  refine ⟨hweak,
    weakPrf_zeroPatch_indistinguishableWithin (Q := fun _ q => q) (fun _ _ _ hq => hq) hweak,
    ⟨by norm_num, by norm_num⟩, fun _ => isOraclePPT_weakToPrfDistinguisher⟩

/-- Certified `1`-query PPT PRF distinguisher (`7 / 8` advantage at `n = 3`) and `0`-query MAC
forger separating `zeroPatch (fun _ x => x)` from `Game.WithinQueries` security below `7 / 8` and
`1`. -/
example :
    (zeroPatchPrfDistinguisher 4 []).IsQueryBounded 1 ∧
    (zeroForger 4 []).IsQueryBounded 0 ∧
    IsOraclePPT encBool zeroPatchPrfDistinguisher ∧
    Game.advantage (ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x))
        zeroPatchPrfDistinguisher 3))
      (ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher 3)) = (7 / 8 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x)) adv k))
        (fun adv k => ProbComp.eval (prfIdealGame id id adv k))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (fun adv k => ProbComp.eval ((prfMAC (zeroPatch (fun _ x => x))
          (computableInPolyTime_zeroPatch (by fun_prop))).eufCmaGame adv k))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isQueryBounded_zeroPatchPrfDistinguisher 4 [], isQueryBounded_zeroForger 4 [],
    isOraclePPT_zeroPatchPrfDistinguisher, ?_, ?_, ?_⟩
  · rw [advantage_prf_zeroPatch_eq, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  · refine not_prf_zeroPatch_indistinguishableWithin (fun _ x => x) (n := 3) (r := 1)
      (isQueryBounded_zeroPatchPrfDistinguisher 3 []) ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  · exact not_eufCma_prfMAC_zeroPatch_succWithin
      (computableInPolyTime_zeroPatch (by fun_prop)) (n := 3) (r := 0)
      (isQueryBounded_zeroForger 3 []) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteWeakPRF

end ConcreteWeakPRFSection

/-! ## DualLPNConcrete -/

section DualLPNConcreteSection

namespace CslibFrontierTests.Crypto.DualLPNConcrete

open Cslib Cslib.Crypto Cslib.Crypto.RegularCode Cslib.Probability
open Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- 2-bit repetition regular code `x ↦ [x.headD false, x.headD false]`: non-trivial parity check
`[true, true]`, stretches `1` offset bit into `2` syndrome bits (low-entropy sparse image), and
truncating to `1` bit yields `uniformList 1`. -/
private def evenWeightCode : RegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 2
  column _ _ w := [w.headD false, w.headD false]

/-- 1-bit all-zero regular code (`blocks = 1`, `blockDepth = 1`, `length = 1`). -/
private def zero1Code : RegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column _ _ _ := [false]

private theorem isEfficient_evenWeightCode : evenWeightCode.IsEfficient where
  blocks := by unfold RegularCode.blocks evenWeightCode; realize_ppt
  blockDepth := by unfold RegularCode.blockDepth evenWeightCode; realize_ppt
  length := by unfold RegularCode.length evenWeightCode; realize_ppt
  column := by unfold RegularCode.column evenWeightCode; realize_ppt

private theorem isEfficient_zero1Code : zero1Code.IsEfficient where
  blocks := by unfold RegularCode.blocks zero1Code; realize_ppt
  blockDepth := by unfold RegularCode.blockDepth zero1Code; realize_ppt
  length := by unfold RegularCode.length zero1Code; realize_ppt
  column := by unfold RegularCode.column zero1Code; realize_ppt

private theorem eval_syndromeSample_evenWeight_truncate (n : ℕ) :
    ProbComp.eval ((evenWeightCode.truncate (fun _ => 1)).syndromeSample n) =
      BitString.uniformList 1 := by
  have hsyn : ∀ x ∈ (BitString.uniformList 1).support,
      (evenWeightCode.truncate (fun _ => 1)).syndrome n [x] = x := by
    intro x hx
    have hlen : x.length = 1 := BitString.length_of_mem_support_uniformList hx
    rcases x with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp at hlen
    · cases b <;> rfl
    · simp at hlen
  have hrep : ProbComp.eval (OracleComp.replicate 1 (BitString.sampleList 1)) =
      (BitString.uniformList 1).map (fun x => [x]) := by
    simp [OracleComp.replicate_succ, OracleComp.replicate_zero, map_pure, bind_pure_comp,
      ProbComp.eval_map, BitString.eval_sampleList]
  change ProbComp.eval (do
      let offsets ← OracleComp.replicate 1 (BitString.sampleList 1)
      return (evenWeightCode.truncate (fun _ => 1)).syndrome n offsets) =
    BitString.uniformList 1
  rw [ProbComp.eval_bind, hrep, PMF.bind_map]
  simp only [Function.comp_def, ProbComp.eval_pure]
  change (BitString.uniformList 1).bind
      (fun x => PMF.pure ((evenWeightCode.truncate (fun _ => 1)).syndrome n [x])) =
    BitString.uniformList 1
  calc
    (BitString.uniformList 1).bind
        (fun x => PMF.pure ((evenWeightCode.truncate (fun _ => 1)).syndrome n [x])) =
        (BitString.uniformList 1).bind PMF.pure := by
        refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
        rw [hsyn x hx]
    _ = BitString.uniformList 1 := PMF.bind_pure _

private theorem dualLPN_evenWeight_truncate :
    (evenWeightCode.truncate (fun _ => 1)).DualLPN := by
  intro adversary _
  have hzero : (fun n => Game.advantage
      (distinguishingGame
        (ProbComp.eval ((evenWeightCode.truncate (fun _ => 1)).syndromeSample n))
        (adversary n))
      (distinguishingGame
        (BitString.uniformList ((evenWeightCode.truncate (fun _ => 1)).length n))
        (adversary n))) = fun _ => 0 := by
    funext n
    rw [eval_syndromeSample_evenWeight_truncate n]
    exact Game.advantage_self _
  rw [hzero]
  exact negligible_zero

private theorem indistinguishableWithin_evenWeight_truncate (ε : ℕ → ControlProfile → ℝ≥0) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        (ProbComp.eval ((evenWeightCode.truncate (fun _ => 1)).syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame
        (BitString.uniformList ((evenWeightCode.truncate (fun _ => 1)).length n)) (adversary n))
      WithinDistinguisherControl ε := by
  intro n B adversary _
  dsimp only
  rw [eval_syndromeSample_evenWeight_truncate n]
  change Game.advantage
      (distinguishingGame (BitString.uniformList 1) (adversary n))
      (distinguishingGame (BitString.uniformList 1) (adversary n)) ≤ ε n B
  rw [Game.advantage_self]
  exact zero_le

/-- Constant parity-check vector `[true, true]` orthogonal to `evenWeightCode`. -/
private def evenCheck : ℕ → List Bool := fun _ => [true, true]

/-- Positive concrete `DualLPN` closures under truncation, independent block appending, and
polynomial-many (`k n = n + 1`) multi-sample direct sum. -/
example : ((evenWeightCode.truncate (fun _ => 1)).truncate (fun _ => 0)).DualLPN :=
  DualLPN.truncate dualLPN_evenWeight_truncate (by fun_prop)
    (Filter.Eventually.of_forall fun _ => Nat.zero_le _)

example : ((evenWeightCode.truncate (fun _ => 1)).appendBlocks zero1Code).DualLPN :=
  DualLPN.appendBlocks dualLPN_evenWeight_truncate isEfficient_zero1Code
    (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => le_rfl)

example : (evenWeightCode.truncate (fun _ => 1)).MultiDualLPN (fun n => n + 1) :=
  DualLPN.multiDualLPN dualLPN_evenWeight_truncate
    (isEfficient_evenWeightCode.truncate (by fun_prop)) (by fun_prop)

/-- Non-vacuous `< 1` finite-control multi-sample `DualLPN` witness on the exact-uniform
truncated code `evenWeightCode.truncate (fun _ => 1)` (`advantage = 0`, `t * d = m = 1`) via
`exists_indistinguishableWithin_multiDualLPN` (`k _ = 2`, `dyadicSize 2 = 4`, concrete bound
`≤ 4 * (1 / 16) = 1 / 4 < 1`). -/
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (let ε : ℕ → ControlProfile → ℝ≥0 := fun _ B =>
        if B.tapes ≤ 1 then (1 / 32 : ℝ≥0) else (1 / 16 : ℝ≥0)
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          (ProbComp.eval
            ((evenWeightCode.truncate (fun _ => 1)).multiSyndromeSample (fun _ => 2) n))
          (adversary n))
        (fun adversary n => distinguishingGame
          (ProbComp.eval (multiUniformSample (evenWeightCode.truncate (fun _ => 1)).length
            (fun _ => 2) n)) (adversary n))
        WithinDistinguisherControl
        (fun n B => (dyadicSize 2 : ℝ≥0) * ε n (oneCallControlProfile kGlue sGlue c d B)) ∧
      ∀ B : ControlProfile,
        (dyadicSize 2 : ℝ≥0) * ε 0 (oneCallControlProfile kGlue sGlue c d B) < 1) := by
  let ε : ℕ → ControlProfile → ℝ≥0 := fun _ B =>
    if B.tapes ≤ 1 then (1 / 32 : ℝ≥0) else (1 / 16 : ℝ≥0)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_indistinguishableWithin_multiDualLPN
    (isEfficient_evenWeightCode.truncate (m' := fun _ => 1) (by fun_prop)) (k := fun _ => 2)
    (by fun_prop)
  have hlog : Nat.log 2 2 = 1 := by decide
  refine ⟨kGlue, sGlue, c, d, hc, hd, hwrap (indistinguishableWithin_evenWeight_truncate ε),
    fun B => ?_⟩
  simp only [dyadicSize, hlog]
  split_ifs <;> norm_num

/-- Checked input-reading `WithinDistinguisherControl` witness and parity-check refutations
(`1 / 2` advantage, concrete `ε = 1 / 3 < 1 / 2` and asymptotic `¬ DualLPN`) against
`evenWeightCode`. -/
example :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinDistinguisherControl n B (parityCheckDistinguisher evenCheck)) ∧
      ProbComp.eval (parityCheckDistinguisher evenCheck 0 [true, true]) true ≠
        ProbComp.eval (parityCheckDistinguisher evenCheck 0 [true, false]) true ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame (ProbComp.eval (evenWeightCode.syndromeSample n))
          (adversary n))
        (fun adversary n => distinguishingGame (BitString.uniformList (evenWeightCode.length n))
          (adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (∀ n, Game.advantage
        (distinguishingGame (ProbComp.eval (evenWeightCode.syndromeSample n))
          (parityCheckDistinguisher evenCheck n))
        (distinguishingGame (BitString.uniformList (evenWeightCode.length n))
          (parityCheckDistinguisher evenCheck n)) = 1 / 2) ∧
    ¬ evenWeightCode.DualLPN := by
  have hv : ComputableInPolyTime evenCheck encUnary encBits := by
    unfold evenCheck
    fun_prop
  obtain ⟨B, hBpoly, hB⟩ := exists_withinDistinguisherControl_parityCheck hv
  have hv_len : ∀ n, (evenCheck n).length ≤ evenWeightCode.length n := fun _ => by
    simp [evenCheck, evenWeightCode]
  have hv_ne : ∀ n, true ∈ evenCheck n := fun _ => by simp [evenCheck]
  have horth : ∀ n, ∀ j < evenWeightCode.blocks n, ∀ x : List Bool,
      x.length = evenWeightCode.blockDepth n →
      BitString.listDot (evenCheck n) (evenWeightCode.column n j x) = false := by
    intro _ _ _ x _
    unfold evenCheck RegularCode.column evenWeightCode
    cases x.headD false <;> simp [BitString.listDot]
  refine ⟨⟨B, hBpoly, hB, ?_,
      not_indistinguishableWithin_dualLPN_of_parityCheck (hv_len 0) (hv_ne 0) (horth 0) (hB 0)
        (by norm_num)⟩,
    fun n => advantage_parityCheckDistinguisher_eq_half evenWeightCode evenCheck n (hv_len n)
      (hv_ne n) (horth n),
    not_dualLPN_of_parityCheck hv
      (Filter.Frequently.of_forall fun n => ⟨hv_len n, hv_ne n, horth n⟩)⟩
  simp [parityCheckDistinguisher_apply, evenCheck, BitString.listDot]

/-- Concrete finite-control and asymptotic low-entropy refutations (`1 * 1 + 1 ≤ 2`) against
`evenWeightCode`. -/
example :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      WithinDistinguisherControl 0 B (bruteForceDistinguisher evenWeightCode) ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame (ProbComp.eval (evenWeightCode.syndromeSample n))
          (adversary n))
        (fun adversary n => distinguishingGame (BitString.uniformList (evenWeightCode.length n))
          (adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    ¬ evenWeightCode.DualLPN := by
  have hpoly : PolynomiallyBounded fun n =>
      2 ^ (evenWeightCode.blocks n * evenWeightCode.blockDepth n) := by
    simpa [evenWeightCode] using PolynomiallyBounded.const 2
  obtain ⟨B, hBpoly, hB⟩ :=
    exists_withinDistinguisherControl_bruteForce isEfficient_evenWeightCode hpoly
  refine ⟨⟨B, hBpoly, hB 0, not_indistinguishableWithin_dualLPN_of_compression (hB 0) ?_⟩,
    not_dualLPN_of_compression isEfficient_evenWeightCode hpoly
      (Filter.Frequently.of_forall fun _ => by simp [evenWeightCode])⟩
  have hhalf :
      ((2 : ℝ≥0) ^ (evenWeightCode.blocks 0 * evenWeightCode.blockDepth 0)) /
        ((2 : ℝ≥0) ^ (evenWeightCode.length 0)) ≤ 1 := by
    simp only [evenWeightCode]
    norm_num
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub hhalf]
  simp only [evenWeightCode]
  norm_num

end CslibFrontierTests.Crypto.DualLPNConcrete

end DualLPNConcreteSection
