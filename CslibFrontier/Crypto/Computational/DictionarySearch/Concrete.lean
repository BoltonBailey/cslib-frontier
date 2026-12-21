/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DictionarySearch
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Query Bounds and Tightness for Dictionary Search

Resource-indexed concrete `Game.SuccWithin` bounds, query-count sharpness, batch-search query
lower bounds, and random-oracle inversion upper bounds built on
`CslibFrontier.Crypto.Computational.DictionarySearch`. This module measures oracle calls only via
`OracleComp.IsQueryBounded` / `WithinDictQueries`; no machine-time or constant-time bound is
claimed. The `roDictInversionGame`, `succProbability_roDictInversionGame_le`, and
`roDictInversionGame_succWithin` bounds are original/folklore query-bounded ROM statements not
proved in `[BonehShoup2023]`, §§18.3.1.2–18.3.1.3.

## Main definitions

* `Cslib.Crypto.dictionaryOracleInversionGame`: weak-secret inversion experiment evaluated against a
  deterministic oracle adversary.
* `Cslib.Crypto.WithinDictQueries`: challenge-uniform deterministic oracle query budget `q`.
* `Cslib.Crypto.dictionaryOracleInverter`: `dictionaryPreimageSearch` lifted to an oracle
  adversary.
* `Cslib.Crypto.roDictInversionGame`: random-oracle inversion experiment for deterministic oracle
  adversaries against a uniform random function `H : X n → Y n`.

## Main results

* `Cslib.Crypto.withinDictQueries_dictionaryOracleInverter`,
  `Cslib.Crypto.not_withinDictQueries_dictionaryOracleInverter_of_lt`: exact `(D n).length` query
  budget and strict sharpness when `Y n` is nontrivial.
* `Cslib.Crypto.succProbability_dictionaryOracleInversionGame_ge`,
  `Cslib.Crypto.not_dictionaryOracleInversionGame_succWithin_lt`: concrete weak-secret inversion
  lower bound `(μ n).toOuterMeasure {pw | pw ∈ D n}` for `dictionaryOracleInverter` and conditional
  `Game.SuccWithin` refutation over restricted caller-supplied `Within`.
* `Cslib.Crypto.not_isQueryBounded_mapM_dictionaryPreimageSearch`: batch-search lower bound showing
  that `F₂.mapM` of separate preimage searches (`(18.1)`) requires `F₂.length * D.length` queries
  when `Y` is nontrivial, complementing `isQueryBounded_dictionaryBatchSearch` (`D.length`,
  `(18.3)`) and `isQueryBounded_mapM_dictionaryPreimageSearch`.
* `Cslib.Crypto.succProbability_roDictInversionGame_le`,
  `Cslib.Crypto.roDictInversionGame_succWithin`: for any deterministic `q`-query adversary
  `WithinDictQueries n q A`, if input point mass `(μ n).toOuterMeasure {pw | input n pw = x}` is at
  most `B_x n`, random-oracle inversion succeeds with probability at most
  `((q + 1 : ℕ) : ℝ≥0) * B_x n + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  18.3.1.2–18.3.1.3 (pp. 721–723), offline dictionary searches `(18.1)`–`(18.3)`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Query-bounded oracle dictionary inversion and exact `|D|` sharpness -/

section DeterministicOracle

/-- Oracle-evaluated inversion game for weak-secret family `μ`, hash family `H`, derived input
`input`, and deterministic oracle adversary `A`. Because `H` is fixed outside `Game.SuccWithin`, any
query-only or size-unbounded predicate `Within` (such as `WithinDictQueries` or runtime predicates
without machine/program-size bounds as in `#5285`) collapses `Game.SuccWithin` unconditionally to
`∀ n r, 1 ≤ ε n r` via a classical or hardwired `0`-query inverse of `H`. -/
@[expose] noncomputable def dictionaryOracleInversionGame {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  inversionExperiment (μ n) (fun pw => H n (input n pw))
    (fun vk => PMF.pure ((A n vk).evalPure (H n)))

/-- At parameter `n`, every challenge query `vk` of oracle adversary `A` uses at most `q` oracle
queries on every execution path. -/
@[expose] def WithinDictQueries {P X Y : ℕ → Type}
    (n q : ℕ) (A : ∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) : Prop :=
  ∀ vk : Y n, (A n vk).IsQueryBounded q

/-- Preimage dictionary search lifted to a query-bounded oracle inverter returning `default` on
`none`. -/
@[expose] def dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n : ℕ) (vk : Y n) :
    OracleComp (fun _ : X n => Y n) (P n) :=
  (Option.getD · default) <$> dictionaryPreimageSearch (input n) vk (D n)

/-- `dictionaryOracleInverter` fits inside any query budget `q ≥ (D n).length`. -/
theorem withinDictQueries_dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n q : ℕ) (hq : (D n).length ≤ q) :
    WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := fun vk =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_dictionarySearch (input n) (fun y => decide (y = vk)) (D n))).mono hq

/-- Whenever `Y n` is nontrivial, no budget `q < (D n).length` bounds `dictionaryOracleInverter`. -/
theorem not_withinDictQueries_dictionaryOracleInverter_of_lt {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) {n q : ℕ} [Nontrivial (Y n)]
    (hq : q < (D n).length) :
    ¬ WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := by
  intro hw
  obtain ⟨vk, y₀, hne⟩ := exists_pair_ne (Y n)
  exact not_isQueryBounded_dictionarySearch (y₀ := y₀) (decide_eq_false hne.symm) hq
    ((OracleComp.isCostBounded_map_iff (cost := fun _ => 1) _ _ _).mp (hw vk))

/-- `dictionaryOracleInverter` wins `dictionaryOracleInversionGame` with probability at least
`(μ n).toOuterMeasure {pw | pw ∈ D n}`. -/
theorem succProbability_dictionaryOracleInversionGame_ge {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (D : ∀ n, List (P n)) (n : ℕ) :
    ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal ≤
      Game.succProbability
        (dictionaryOracleInversionGame μ H input (dictionaryOracleInverter input D) n) := by
  have hfun : (fun vk => PMF.pure ((dictionaryOracleInverter input D n vk).evalPure (H n))) =
      dictionaryInverter (H n) (input n) (D n) :=
    funext fun vk => by
      simp [dictionaryOracleInverter, OracleComp.evalPure_map, dictionaryInverter_apply]
  ennreal_to_nnreal [Game.succProbability, dictionaryOracleInversionGame, hfun] using
    le_inversionExperiment_dictionaryInverter (μ n) (H n) (input n) (D n)

/-- Conditional `Game.SuccWithin` refutation over a restricted caller-supplied class `Within`
admitting `dictionaryOracleInverter input D` at `(n, r)`: no bound below `μ {pw | pw ∈ D n}`
holds. Do not instantiate `Within` with a query-only or size-unbounded class (such as
`WithinDictQueries` or `#5285`-unbounded time predicates), since fixing `H` outside
`Game.SuccWithin` collapses `Game.SuccWithin` unconditionally to `∀ n r, 1 ≤ ε n r` via a
classical/hardwired `0`-query inverse of `H`. -/
theorem not_dictionaryOracleInversionGame_succWithin_lt {P X Y : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n) (D : ∀ n, List (P n))
    (Within : ℕ → Resource → (∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (dictionaryOracleInverter input D))
    (hε : ε n r < ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal) :
    ¬ Game.SuccWithin (dictionaryOracleInversionGame μ H input) Within ε :=
  Game.SuccWithin.not_of_lt n r (dictionaryOracleInverter input D) hw
    (hε.trans_le (succProbability_dictionaryOracleInversionGame_ge μ H input D n))

private theorem dictionarySearch_bind_isQueryBounded {P X Y α : Type}
    {input : P → X} {accept : Y → Bool} {D : List P}
    {cont : Option P → OracleComp (fun _ : X => Y) α} {y₀ : Y} (hy : accept y₀ = false) {n : ℕ}
    (h : (dictionarySearch input accept D >>= cont).IsQueryBounded n) :
    D.length ≤ n ∧ (cont none).IsQueryBounded (n - D.length) := by
  induction D generalizing n with
  | nil =>
    have hev := evalPure_dictionarySearch (fun _ : X => y₀) input accept []
    have h0 := isQueryBounded_dictionarySearch input accept ([] : List P)
    generalize dictionarySearch input accept [] = p at h h0 hev
    cases h0 with
    | pure _ _ =>
      rw [OracleComp.evalPure_pure, List.find?_nil] at hev
      simpa [hev] using h
  | cons w ws ih =>
    obtain ⟨hn, hcont⟩ :=
      OracleComp.IsCostBounded.liftBind_iff.mp (by rwa [dictionarySearch_cons, bind_assoc] at h)
    obtain ⟨hws, hrest⟩ := ih (by
      simpa only [PFunctor.FreeM.pure_bind, hy, Bool.false_eq_true, ↓reduceIte] using hcont y₀)
    exact ⟨by simp only [List.length_cons]; omega,
      by simpa only [List.length_cons, Nat.sub_add_eq, Nat.add_comm ws.length 1] using hrest⟩

/-- Query lower bound for separate dictionary searches (`(18.1)` vs `(18.3)` in
[BonehShoup2023], §18.3.1.3): when `Y` is nontrivial, running `dictionaryPreimageSearch` across all
entries of `F₂` cannot fit in any query budget `q < F₂.length * D.length` (whereas
`dictionaryBatchSearch` takes at most `D.length` queries via
`isQueryBounded_dictionaryBatchSearch`). -/
theorem not_isQueryBounded_mapM_dictionaryPreimageSearch {P X Y E : Type}
    [DecidableEq Y] [Nontrivial Y] (D : List P)
    (inputOf : E → P → X) (vkOf : E → Y) (F₂ : List E) {q : ℕ}
    (hq : q < F₂.length * D.length) :
    ¬ OracleComp.IsQueryBounded
        (F₂.mapM fun e => dictionaryPreimageSearch (inputOf e) (vkOf e) D) q := by
  induction F₂ generalizing q with
  | nil => simp at hq
  | cons e es ih =>
    intro hb
    rw [List.mapM_cons] at hb
    obtain ⟨y₀, hy₀⟩ := exists_ne (vkOf e)
    obtain ⟨hd, hrest⟩ := dictionarySearch_bind_isQueryBounded (y₀ := y₀) (decide_eq_false hy₀) hb
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hq
    exact ih (q := q - D.length) (by omega)
      ((OracleComp.isCostBounded_map_iff (cost := fun _ => 1) _ _ _).mp
        (by simpa only [bind_pure_comp] using hrest))

end DeterministicOracle

/-! ### Random-oracle `q`-query inversion upper bound (`Game.SuccWithin`) -/

section RandomOracleBound

/-- Random-oracle inversion game: draw a uniform hash function `H ← uniformOfFintype (X n → Y n)`
and challenge deterministic oracle adversary `A n` against weak-secret distribution `μ n`. -/
@[expose] noncomputable def roDictInversionGame {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  (uniformOfFintype (X n → Y n)).bind fun H =>
    inversionExperiment (μ n) (fun pw => H (input n pw))
      (fun vk => PMF.pure ((A n vk).evalPure H))

private theorem eager_evalPure_hit_target_le {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (prog : OracleComp (fun _ : X => Y) P) (q : ℕ) (hq : prog.IsQueryBounded q) :
    ((uniformOfFintype (X → Y)).map fun H => decide (H (input (prog.evalPure H)) = y₀)) true ≤
      ((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  let finish (w : P) : OracleComp (fun _ : X => Y) Bool :=
    (fun y => decide (y = y₀)) <$> OracleComp.query (input w)
  rw [show ((uniformOfFintype (X → Y)).map fun H => decide (H (input (prog.evalPure H)) = y₀)) =
      ((OracleComp.interpret (RandomOracle.answer fun _ => uniformOfFintype Y)
        (prog >>= finish)).run fun _ => none).map Prod.fst from by
    rw [← RandomOracle.uniform_interpret_eq_lazy (prog >>= finish)]
    simp only [PMF.map, PMF.monad_bind_eq_bind, Function.comp_def]
    congr 1 with H : 1
    rw [← OracleComp.evalWith_eq_interpret, OracleComp.evalWith_pure_oracle]
    simp only [finish, OracleComp.evalPure_bind, OracleComp.evalPure_map, OracleComp.evalPure_query]
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)]
  have hrun {p : OracleComp (fun _ : X => Y) P} {k : ℕ} (hk : p.IsQueryBounded k)
      (c : RandomOracle.Cache (fun _ : X => Y)) (hc : ∀ x, c x ≠ some y₀) :
      (((OracleComp.interpret (RandomOracle.answer fun _ => uniformOfFintype Y)
        (p >>= finish)).run c).map Prod.fst) true ≤ ((k + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
    induction hk generalizing c with
    | pure w n =>
      simp only [pure_bind, finish, OracleComp.interpret_map, OracleComp.interpret_query,
        StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
      dsimp only [StateT.run]
      cases hcx : c (input w) with
      | some v =>
        simp [RandomOracle.answer_of_some _ c _ v hcx, show v ≠ y₀ from fun h => hc _ (h ▸ hcx)]
      | none =>
        rw [RandomOracle.answer_of_none _ c _ hcx, PMF.map_comp]
        simpa only [Function.comp_def, PMF.map_decide_eq_apply_true, uniformOfFintype_apply,
          div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_right
          (Nat.one_le_cast.mpr (Nat.succ_pos n) : (1 : ℝ≥0∞) ≤ (n + 1 : ℕ)) zero_le
    | liftBind x cont n _ ih =>
      rw [bind_assoc, OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      dsimp only [StateT.run]
      cases hcx : c x with
      | some v =>
        rw [RandomOracle.answer_of_some _ c x v hcx, PMF.pure_bind]
        exact (ih v c hc).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.le_succ _)) _)
      | none =>
        rw [RandomOracle.answer_of_none _ c x hcx, PMF.bind_map, PMF.bind_apply]
        refine (PMF.tsum_mul_le_card_mul_add (uniformOfFintype Y)
          (fun _ => le_of_eq (uniformOfFintype_apply _)) {y₀}
          (B := ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y) fun v => ?_).trans_eq
          (by simp [div_eq_mul_inv, add_mul, add_comm])
        by_cases hv : v = y₀
        · simpa only [hv, Finset.mem_singleton, ↓reduceIte] using
            (PMF.coe_le_one _ _).trans le_self_add
        · simpa only [Finset.mem_singleton, hv, ↓reduceIte, zero_add, Function.comp_def,
            StateT.run] using ih v _ fun x' => by by_cases hxx : x' = x <;> simp [hxx, hv, hc]
  exact hrun hq (fun _ => none) (by simp)

private theorem roDictInversion_pointwise_hit_le {P X Y : Type} [DecidableEq X] [DecidableEq Y]
    (μ : PMF P) (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P)
    {q : ℕ} {B_x : ℝ≥0} (hB : ∀ x, μ.toOuterMeasure {pw | input pw = x} ≤ B_x)
    (hw : ∀ y₀, (A y₀).IsQueryBounded q) (H' : X → Y) (y₀ : Y) :
    (μ.bind fun pw => PMF.pure (Function.update H' (input pw) y₀
        (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) true ≤
      (PMF.pure (decide (H' (input ((A y₀).evalPure H')) = y₀))) true +
        ((q + 1 : ℕ) : ℝ≥0∞) * B_x := by
  by_cases hhit : H' (input ((A y₀).evalPure H')) = y₀
  · simp only [hhit, decide_true, PMF.pure_apply_self]
    exact (PMF.coe_le_one _ _).trans le_self_add
  · simp only [hhit, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
    refine (PMF.bind_pure_decide_apply_true μ _).trans_le <|
      (μ.toOuterMeasure.mono fun pw hpw => by_contra fun hnot => hhit ?_).trans <|
        (PMF.toOuterMeasure_mem_list_le μ input hB
          (input ((A y₀).evalPure H') :: OracleComp.queriesWith H' (A y₀))).trans <|
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.succ_le_succ ((hw y₀).length_queriesWith_le H'))) zero_le
    simp only [Set.mem_ofPred_eq, List.mem_cons, not_or] at hnot hpw
    have heval := (OracleComp.interpret_id_congr H' (Function.update H' (input pw) y₀) (A y₀)
      fun q' hq' => Function.update_of_ne
        (show q' ≠ input pw from fun h => hnot.2 (h ▸ hq')) y₀ H').1
    rwa [show (A y₀).evalPure (Function.update H' (input pw) y₀) = (A y₀).evalPure H' from heval,
      Function.update_of_ne (Ne.symm hnot.1)] at hpw

/-- Random-oracle inversion bound: against a uniform random function
`H ← uniformOfFintype (X n → Y n)` and input distribution `μ n` whose maximum per-input point mass
`(μ n).toOuterMeasure {pw | input n pw = x}` is at most `B_x`, any deterministic `q`-query oracle
adversary `WithinDictQueries n q A` succeeds in `roDictInversionGame` with probability at most
`((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`. -/
theorem succProbability_roDictInversionGame_le {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n))
    (n q : ℕ) (B_x : ℝ≥0)
    (hB : ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x)
    (hw : WithinDictQueries n q A) :
    Game.succProbability (roDictInversionGame μ input A n) ≤
      ((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) := by
  have hrhs : (roDictInversionGame μ input A n) true ≤
      ((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card (Y n) + ((q + 1 : ℕ) : ℝ≥0∞) * B_x := by
    simp only [roDictInversionGame, inversionExperiment, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [PMF.bind_comm]
    have hstep (pw : P n) := PMF.bind_uniformOfFintype_update (input n pw)
      (fun H => PMF.pure (H (input n ((A n (H (input n pw))).evalPure H)) == H (input n pw)))
    simp only [hstep, Function.update_self]
    rw [show ((μ n).bind _) = ((uniformOfFintype (Y n)).bind fun y₀ =>
        (uniformOfFintype (X n → Y n)).bind fun H' => (μ n).bind fun pw => _) from by pmf_swap]
    exact PMF.bind_apply_le_on_support _ fun y₀ _ =>
      (PMF.bind_apply_le_add_const_on_support _ true fun H' _ =>
        roDictInversion_pointwise_hit_le (μ n) (input n) (A n) hB hw H' y₀).trans
        (add_le_add (eager_evalPure_hit_target_le (input n) y₀ (A n y₀) q (hw y₀)) le_rfl)
  ennreal_to_nnreal [Game.succProbability, add_comm] using hrhs

/-- Random-oracle inversion upper bound in `Game.SuccWithin` for deterministic oracle adversaries
satisfying `WithinDictQueries`. -/
theorem roDictInversionGame_succWithin {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n) (B_x : ℕ → ℝ≥0)
    (hB : ∀ n, ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x n) :
    Game.SuccWithin (roDictInversionGame (P := P) (X := X) (Y := Y) μ input)
      (WithinDictQueries (P := P) (X := X) (Y := Y))
      (fun n q => ((q + 1 : ℕ) : ℝ≥0) * B_x n +
        ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0)) :=
  fun n q _ hw => succProbability_roDictInversionGame_le μ input _ n q (B_x n) (hB n) hw

end RandomOracleBound

end Cslib.Crypto
