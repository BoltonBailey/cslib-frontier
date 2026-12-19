/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible

/-!
# Concrete random-oracle PRF bounds and key-search attacks

Packages the query-bounded random-oracle-model PRF bounds from
`CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel` into `Game.IndistinguishableWithin`,
connects them to asymptotic `Game.Indistinguishable`, and constructs concrete distinguishing attacks
over arbitrary `{Within}` resource predicates.

* **Concrete bounds:** `ROWithinQueries` and `ROWithinFamilyQueries` are `abbrev` adapters currying
  `ROAdversary.IsOracleQueryBounded` into `Game.IndistinguishableWithin`'s
  `(ℕ → ℕ → Adversary → Prop)` signature. `roPrependKey_indistinguishableWithin`,
  `roPrependKey_indistinguishableWithin_family`, and
  `roPrependKey_keyAppend_indistinguishableWithin` express `min 1 (Q / |Key|)` bounds, and
  `roPrependKey_indistinguishable_of_queryBounded` bridges to asymptotic `Game.Indistinguishable`
  via `Game.IndistinguishableWithin.indistinguishable`.
* **Sharp key-search / query-exhaustion attack:** `roKeySearchDistinguisher encode x₀ keys` is an
  `@[expose]` `keys.length`-RO-query distinguisher that queries `F(x₀)` once (`0` RO queries) and
  probes `O(encode k x₀)` for `k ∈ keys`. Under `Function.Injective fun k => encode k x₀` and
  `keys.Nodup`, its advantage is `(|keys| / |Key|) * (1 - |T|⁻¹) ^ |keys|`
  (`roAdvantage_roKeySearchDistinguisher`), refuting `Game.IndistinguishableWithin` over arbitrary
  `{Within}` for any strictly smaller error surface.
* **Zero-query collapse attack:** `roCollapseDistinguisher x₀ x₁` is an `@[expose]` `0`-RO-query
  distinguisher probing `F(x₀)` and `F(x₁)`. For arbitrary `encode` and `x₀ ≠ x₁`, its advantage
  is `(|{k | encode k x₀ = encode k x₁}| / |Key|) * (1 - |T|⁻¹)`
  (`roAdvantage_roCollapseDistinguisher`), giving nonzero advantage even when a single key fails
  input-injectivity.

## Main definitions

* `Cslib.Crypto.PRF.ROWithinQueries`: `abbrev` adapter for `ROAdversary.IsOracleQueryBounded`.
* `Cslib.Crypto.PRF.ROWithinFamilyQueries`: security-parameter-indexed `abbrev` query predicate.
* `Cslib.Crypto.PRF.roKeySearchDistinguisher`: exposed `keys.length`-RO-query key-search
  distinguisher (`1` `F`-query, `|keys|` `O`-queries).
* `Cslib.Crypto.PRF.roCollapseDistinguisher`: exposed `0`-RO-query non-injectivity distinguisher
  (`2` `F`-queries, `0` `O`-queries).

## Main results

* `Cslib.Crypto.PRF.roPrependKey_indistinguishableWithin`,
  `Cslib.Crypto.PRF.roPrependKey_keyAppend_indistinguishableWithin`,
  `Cslib.Crypto.PRF.roPrependKey_indistinguishableWithin_family`: clamped `min 1 (Q / |Key|)`
  concrete bounds in `Game.IndistinguishableWithin`.
* `Cslib.Crypto.PRF.roPrependKey_indistinguishable_of_queryBounded`: asymptotic
  `Game.Indistinguishable` corollary for polynomially RO-query-bounded adversaries.
* `Cslib.Crypto.PRF.roWithinQueries_roKeySearchDistinguisher`,
  `Cslib.Crypto.PRF.roWithinQueries_roCollapseDistinguisher`: exact RO query budgets.
* `Cslib.Crypto.PRF.roAdvantage_roKeySearchDistinguisher`,
  `Cslib.Crypto.PRF.not_roPrependKey_indistinguishableWithin_of_keySearch`: exact key-search
  advantage and concrete `IndistinguishableWithin` refutation over arbitrary `{Within}`.
* `Cslib.Crypto.PRF.roAdvantage_roCollapseDistinguisher`,
  `Cslib.Crypto.PRF.not_roPrependKey_indistinguishableWithin_of_collapse`: exact collapse advantage
  and concrete `IndistinguishableWithin` refutation over arbitrary `{Within}`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.10.2, Theorem 8.9.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Query-bounded concrete security for `prependKey` -/

/-- Random-oracle-only query budget `Q` (ignoring `F`-queries) for a fixed `ROAdversary`, curried
to match `Game.IndistinguishableWithin`'s `(ℕ → Resource → Adversary → Prop)` signature. -/
abbrev ROWithinQueries {X Y M T : Type} (_n Q : ℕ)
    (A : ROAdversary X Y M T) : Prop :=
  A.IsOracleQueryBounded Q

/-- Security-parameter-indexed random-oracle query budget `Q` for an `ROAdversary` family,
curried to match `Game.IndistinguishableWithin`'s signature. -/
abbrev ROWithinFamilyQueries {X Y M T : ℕ → Type} (n Q : ℕ)
    (A : ∀ n, ROAdversary (X n) (Y n) (M n) (T n)) : Prop :=
  (A n).IsOracleQueryBounded Q

/-- Concrete `Game.IndistinguishableWithin` bound `min 1 (Q / |Key|)` for `prependKey encode`
under `ROWithinQueries` ([BonehShoup2023], Section 8.10.2, Theorem 8.9). -/
theorem roPrependKey_indistinguishableWithin
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary X T M T) _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries
      (fun _ Q => min 1 ((Q : ℝ≥0) / (Fintype.card Key : ℝ≥0))) :=
  fun _ _ _ hQ =>
    le_min (Game.advantage_le_one _ _) (NNReal.coe_le_coe.mp (roAdvantage_prependKey_le hencode hQ))

/-- Concrete `Game.IndistinguishableWithin` bound specialized to `keyAppend κ L`. -/
theorem roPrependKey_keyAppend_indistinguishableWithin
    {T : Type} [Fintype T] [Nonempty T] (κ L : ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary (BitString.shortWords L) T (BitString.shortWords (κ + L)) T) _ =>
        ProbComp.eval (roRealExperiment (prependKey (keyAppend κ L)) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries
      (fun _ Q => min 1 ((Q : ℝ≥0) / (2 : ℝ≥0) ^ κ)) :=
  fun _ _ _ hQ =>
    le_min (Game.advantage_le_one _ _)
      (NNReal.coe_le_coe.mp (by
        simpa using roAdvantage_prependKey_keyAppend_le (T := T) κ L hQ))

/-- Security-parameter-indexed concrete `Game.IndistinguishableWithin` bound for
`prependKey (encode n)` under `ROWithinFamilyQueries`. -/
theorem roPrependKey_indistinguishableWithin_family
    {Key X M T : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    {encode : ∀ n, Key n → X n → M n} (hencode : ∀ n, Function.Injective2 (encode n)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ n, ROAdversary (X n) (T n) (M n) (T n)) n =>
        ProbComp.eval (roRealExperiment (prependKey (encode n)) (A n)))
      (fun A n => ProbComp.eval (roIdealExperiment (A n)))
      ROWithinFamilyQueries
      (fun n Q => min 1 ((Q : ℝ≥0) / (Fintype.card (Key n) : ℝ≥0))) :=
  fun n _ _ hQ =>
    le_min (Game.advantage_le_one _ _)
      (NNReal.coe_le_coe.mp (roAdvantage_prependKey_le (hencode n) hQ))

/-- Concrete-to-asymptotic bridge: via `Game.IndistinguishableWithin.indistinguishable`, if every
adversary in `Admissible` obeys a polynomially bounded `ROWithinFamilyQueries` schedule and
`1 / |Key n|` is negligible, then `roRealExperiment (prependKey (encode n))` and
`roIdealExperiment` are asymptotically `Game.Indistinguishable`. -/
theorem roPrependKey_indistinguishable_of_queryBounded
    {Key X M T : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    {encode : ∀ n, Key n → X n → M n} (hencode : ∀ n, Function.Injective2 (encode n))
    (hkey : Negligible fun n => (Fintype.card (Key n) : ℝ≥0)⁻¹)
    {Admissible : (∀ n, ROAdversary (X n) (T n) (M n) (T n)) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, ROWithinFamilyQueries n (Q n) A) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (roRealExperiment (prependKey (encode n)) (A n)))
      (fun A n => ProbComp.eval (roIdealExperiment (A n)))
      Admissible := by
  refine (roPrependKey_indistinguishableWithin_family hencode).indistinguishable
    PolynomiallyBounded
    (fun A hA => let ⟨Q, hQ, hw⟩ := hsched A hA; ⟨Q, hQ, Filter.Eventually.of_forall hw⟩)
    fun Q hQ => ?_
  negligible using fun n => min_le_right _ _

/-! ### Sharp key-search / query-exhaustion and zero-query collapse attacks -/

/-- `keys.length`-RO-query key-search distinguisher: makes one free `F(x₀)` query and scans
`O(encode k x₀)` for `k ∈ keys`, matching `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length`. -/
@[expose] def roKeySearchDistinguisher {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) : ROAdversary X T M T := (do
  let y ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inl x₀)
  keys.anyM fun k => do
    let t ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inr (encode k x₀))
    pure (decide (t = y)) : ProbOracleComp (ROSpec X T M T) Bool)

/-- `roKeySearchDistinguisher` has exact random-oracle query budget `keys.length`. -/
theorem roWithinQueries_roKeySearchDistinguisher
    {Key X M : Type} (T : Type) [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) (n : ℕ) :
    ROWithinQueries n keys.length (roKeySearchDistinguisher (T := T) encode x₀ keys) := by
  rw [ROWithinQueries, ROAdversary.IsOracleQueryBounded, roKeySearchDistinguisher]
  have hq := ProbOracleComp.isCostBounded_query (spec := ROSpec X T M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₀)
  have hloop : ∀ y : T, IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (keys.anyM fun k => do
        let t ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inr (encode k x₀))
        pure (decide (t = y))) (keys.length * 1) := fun y =>
    IsCostBounded.anyM fun k _ => by
      have hk := ProbOracleComp.isCostBounded_query (spec := ROSpec X T M T)
        (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr (encode k x₀))
      simpa using hk.bind fun t => IsCostBounded.pure (decide (t = y)) 0
  simpa using hq.bind hloop

private theorem interpret_anyM_keySearch
    {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (g : X → T) (O : M → T) (y : T) :
    ∀ keys : List Key,
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (OracleComp.sumHandler (fun x => PMF.pure (g x)) (fun m => PMF.pure (O m))))
        (keys.anyM fun k => do
          let t ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inr (encode k x₀))
          pure (decide (t = y))) =
        PMF.pure (decide (∃ k ∈ keys, O (encode k x₀) = y))
  | [] => by simp
  | k :: rest => by
    have ih := interpret_anyM_keySearch encode x₀ g O y rest
    rw [List.anyM_cons, OracleComp.interpret_bind, OracleComp.interpret_bind,
      ProbOracleComp.query, OracleComp.interpret_query]
    dsimp only [OracleComp.sumHandler]
    simp only [pmf_norm, OracleComp.interpret_pure]
    by_cases h : O (encode k x₀) = y
    · simp [h]
    · simpa [h] using ih

private theorem interpret_roKeySearchDistinguisher
    {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) (g : X → T) (O : M → T) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun x => PMF.pure (g x)) (fun m => PMF.pure (O m))))
      (roKeySearchDistinguisher encode x₀ keys) =
      PMF.pure (decide (∃ i : Fin keys.length, O (encode keys[i] x₀) = g x₀)) := by
  unfold roKeySearchDistinguisher
  rw [OracleComp.interpret_bind, ProbOracleComp.query, OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  change PMF.bind (PMF.pure (g x₀)) _ = _
  rw [PMF.pure_bind, interpret_anyM_keySearch]
  exact congrArg PMF.pure (decide_eq_decide.mpr
    ⟨fun ⟨k, hk, heq⟩ =>
      let ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hk
      ⟨⟨i, hi⟩, hget ▸ heq⟩,
     fun ⟨i, heq⟩ => ⟨keys[i], List.getElem_mem i.isLt, heq⟩⟩)

private theorem iid_exists_eq_prob {T : Type} [Fintype T] [Nonempty T] [DecidableEq T]
    (k : ℕ) (y : T) :
    ((PMF.uniformOfFintype (Fin k → T)).bind fun v =>
      PMF.pure (decide (∃ i : Fin k, v i = y))) true =
      1 - (1 - (Fintype.card T : ℝ≥0∞)⁻¹) ^ k := by
  rw [← PMF.iid_uniformOfFintype, PMF.bind_pure_decide_apply_true]
  have hset : {v : Fin k → T | ∃ i, v i = y} = {v : Fin k → T | ∃ i, v i ∈ ({y} : Set T)} := by
    ext v
    simp
  rw [hset, PMF.toOuterMeasure_iid_exists, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

private theorem uniform_embedding_exists_eq_prob
    {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    {k : ℕ} (e : Fin k ↪ M) (y : T) :
    ((PMF.uniformOfFintype (M → T)).bind fun O =>
      PMF.pure (decide (∃ i : Fin k, O (e i) = y))) true =
      1 - (1 - (Fintype.card T : ℝ≥0∞)⁻¹) ^ k := by
  rw [← iid_exists_eq_prob k y, ← PMF.uniformOfFintype_pi_map_comp_embedding e, PMF.bind_map]
  rfl

private theorem uniform_embedding_miss_eq_prob
    {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    {k : ℕ} (e : Fin k ↪ M) {mStar : M} (hm : ∀ i, e i ≠ mStar) :
    ((PMF.uniformOfFintype (M → T)).bind fun O =>
      PMF.pure (decide (∃ i : Fin k, O (e i) = O mStar))) true =
      1 - (1 - (Fintype.card T : ℝ≥0∞)⁻¹) ^ k := by
  let e' : Fin (k + 1) ↪ M := ⟨Fin.cons mStar e, fun a b =>
    Fin.cases (fun b => Fin.cases (fun _ => rfl) (fun j h => absurd h.symm (hm j)) b)
      (fun i b => Fin.cases (fun h => absurd h (hm i))
        (fun j h => congrArg Fin.succ (e.injective h)) b) a b⟩
  have hpull :
      ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (∃ i : Fin k, O (e i) = O mStar))) =
      (PMF.uniformOfFintype (Fin (k + 1) → T)).bind fun v =>
        PMF.pure (decide (∃ i : Fin k, v i.succ = v 0)) := by
    rw [← PMF.uniformOfFintype_pi_map_comp_embedding e', PMF.bind_map]
    rfl
  rw [hpull, ← PMF.iid_uniformOfFintype, PMF.iid]
  simp only [pmf_norm, Fin.cons_succ, Fin.cons_zero]
  exact PMF.bind_apply_of_forall _ fun y => by
    simpa [PMF.iid_uniformOfFintype] using iid_exists_eq_prob k y

private theorem eval_roIdeal_roKeySearchDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype X] [DecidableEq X]
    {encode : Key → X → M} {x₀ : X} {keys : List Key}
    (e : Fin keys.length ↪ M) (he : ∀ i, e i = encode keys[i] x₀) :
    ProbComp.eval (roIdealExperiment (roKeySearchDistinguisher (T := T) encode x₀ keys)) true =
      1 - (1 - (Fintype.card T : ℝ≥0∞)⁻¹) ^ keys.length := by
  rw [eval_roIdealExperiment]
  simp_rw [interpret_roKeySearchDistinguisher, PMF.bind_comm (PMF.uniformOfFintype (M → T))]
  exact PMF.bind_apply_of_forall _ fun f => by
    simpa [he] using uniform_embedding_exists_eq_prob e (f x₀)

private theorem advantage_uniform_bind_ite {Key : Type*} [Fintype Key] [Nonempty Key]
    [DecidableEq Key] (ideal : PMF Bool) (f : Key → PMF Bool) (S : Finset Key) (p : ℝ≥0∞)
    (hideal : ideal true = p) (hp : p ≤ 1) (hf : ∀ k, f k true = if k ∈ S then 1 else p) :
    (Game.advantage ((PMF.uniformOfFintype Key).bind f) ideal : ℝ) =
      ((S.card : ℝ) / (Fintype.card Key : ℝ)) * (1 - p.toReal) := by
  have hreal : ((PMF.uniformOfFintype Key).bind f) true =
      (S.card : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
        ((Fintype.card Key - S.card : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ * p := by
    rw [PMF.bind_apply, tsum_fintype, ← Finset.sum_add_sum_compl S]
    have hhit : (∑ k ∈ S, (PMF.uniformOfFintype Key) k * f k true) =
        (S.card : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
      calc _ = ∑ _k ∈ S, (Fintype.card Key : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun k hk => by simp [PMF.uniformOfFintype_apply, hf, hk]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmiss : (∑ k ∈ Sᶜ, (PMF.uniformOfFintype Key) k * f k true) =
        ((Fintype.card Key - S.card : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ * p := by
      calc _ = ∑ _k ∈ Sᶜ, (Fintype.card Key : ℝ≥0∞)⁻¹ * p :=
            Finset.sum_congr rfl fun k hk => by
              simp [PMF.uniformOfFintype_apply, hf, Finset.mem_compl.mp hk]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, mul_assoc]
    rw [hhit, hmiss]
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hcard : (Fintype.card Key : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp_real : p.toReal ≤ 1 := by ennreal_to_real using hp
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal]
  ennreal_to_real
  rw [Nat.cast_sub (Finset.card_le_univ S)]
  have hsub : ((S.card : ℝ) * (Fintype.card Key : ℝ)⁻¹ +
        ((Fintype.card Key : ℝ) - (S.card : ℝ)) * (Fintype.card Key : ℝ)⁻¹ * p.toReal) -
      p.toReal = ((S.card : ℝ) / (Fintype.card Key : ℝ)) * (1 - p.toReal) := by
    field_simp
    ring
  rw [hsub, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp_real))]

/-- **Exact key-search / query-exhaustion theorem:** under `Function.Injective fun k => encode k x₀`
and `keys.Nodup`, the `keys.length`-RO-query distinguisher `roKeySearchDistinguisher encode x₀ keys`
achieves exact advantage `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length`. -/
theorem roAdvantage_roKeySearchDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (x₀ : X) (hencode : Function.Injective fun k => encode k x₀)
    {keys : List Key} (hnd : keys.Nodup) :
    (Game.advantage
      (ProbComp.eval (roRealExperiment (prependKey encode)
        (roKeySearchDistinguisher (T := T) encode x₀ keys)))
      (ProbComp.eval (roIdealExperiment
        (roKeySearchDistinguisher (T := T) encode x₀ keys))) : ℝ) =
      ((keys.length : ℝ) / (Fintype.card Key : ℝ)) *
        (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length := by
  classical
  let e : Fin keys.length ↪ M := ⟨fun i => encode keys[i] x₀, fun i j hij => by
    have hk : keys[i] = keys[j] := hencode hij
    exact Fin.ext (List.Nodup.getElem_inj_iff hnd |>.mp hk)⟩
  have he : ∀ i, e i = encode keys[i] x₀ := fun _ => rfl
  let p_miss : ℝ≥0∞ := 1 - (1 - (Fintype.card T : ℝ≥0∞)⁻¹) ^ keys.length
  have hterm : ∀ kStar : Key,
      ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (∃ i : Fin keys.length, O (encode keys[i] x₀) = O (encode kStar x₀))))
        true = if kStar ∈ keys.toFinset then 1 else p_miss := by
    intro kStar
    split_ifs with hk
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hk)
      have hex : ∀ O : M → T,
          decide (∃ j : Fin keys.length, O (encode keys[j] x₀) = O (encode kStar x₀)) = true :=
        fun O => decide_eq_true ⟨⟨i, hi⟩, congrArg (fun k => O (encode k x₀)) hget⟩
      simp_rw [hex]
      simp [PMF.bind_const]
    · have hmStar : ∀ i : Fin keys.length, e i ≠ encode kStar x₀ := fun i h =>
        hk (List.mem_toFinset.mpr (hencode (he i ▸ h) ▸ List.getElem_mem i.isLt))
      simpa [p_miss, he] using uniform_embedding_miss_eq_prob (T := T) e hmStar
  have hp_toReal : 1 - p_miss.toReal = (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length := by
    have hT_le : (Fintype.card T : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
    dsimp [p_miss]
    ennreal_to_real
    ring
  rw [eval_roRealExperiment]
  simp_rw [interpret_roKeySearchDistinguisher, prependKey_apply,
    PMF.bind_comm (PMF.uniformOfFintype (M → T))]
  rw [advantage_uniform_bind_ite _ _ keys.toFinset p_miss
    (eval_roIdeal_roKeySearchDistinguisher e he) tsub_le_self hterm,
    List.toFinset_card_of_nodup hnd, hp_toReal]

/-- Concrete refutation over arbitrary `{Within}` via `roKeySearchDistinguisher`: any error bound
strictly below `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length` fails
`Game.IndistinguishableWithin`. -/
theorem not_roPrependKey_indistinguishableWithin_of_keySearch
    {Key X M T : Type} {Resource : Type*} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (x₀ : X) (hencode : Function.Injective fun k => encode k x₀)
    {keys : List Key} (hnd : keys.Nodup)
    {Within : ℕ → Resource → ROAdversary X T M T → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (roKeySearchDistinguisher encode x₀ keys) ∧
      (ε n r : ℝ) < ((keys.length : ℝ) / (Fintype.card Key : ℝ)) *
        (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
        (fun A _ => ProbComp.eval (roIdealExperiment A))
        Within ε := by
  have ⟨n, r, hw, hlt⟩ := hadm
  rw [← roAdvantage_roKeySearchDistinguisher (T := T) x₀ hencode hnd, NNReal.coe_lt_coe] at hlt
  exact Game.IndistinguishableWithin.not_of_lt n r _ hw hlt

/-- `0`-RO-query collision distinguisher probing `F(x₀)` and `F(x₁)`. -/
@[expose] def roCollapseDistinguisher {X Y M T : Type} [DecidableEq Y] (x₀ x₁ : X) :
    ROAdversary X Y M T := (do
  let y₀ ← ProbOracleComp.query (spec := ROSpec X Y M T) (Sum.inl x₀)
  let y₁ ← ProbOracleComp.query (spec := ROSpec X Y M T) (Sum.inl x₁)
  pure (decide (y₀ = y₁)) : ProbOracleComp (ROSpec X Y M T) Bool)

/-- `roCollapseDistinguisher` makes zero random-oracle queries. -/
theorem roWithinQueries_roCollapseDistinguisher
    {X : Type} (Y M T : Type) [DecidableEq Y] (x₀ x₁ : X) (n : ℕ) :
    ROWithinQueries n 0 (roCollapseDistinguisher (M := M) (T := T) (Y := Y) x₀ x₁) := by
  rw [ROWithinQueries, ROAdversary.IsOracleQueryBounded, roCollapseDistinguisher]
  have hq0 := ProbOracleComp.isCostBounded_query (spec := ROSpec X Y M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₀)
  have hq1 := ProbOracleComp.isCostBounded_query (spec := ROSpec X Y M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₁)
  simpa using hq0.bind fun _ => hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem interpret_roCollapseDistinguisher
    {X M T : Type} [DecidableEq T] (x₀ x₁ : X) (g : X → T) (O : M → T) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun x => PMF.pure (g x)) (fun m => PMF.pure (O m))))
      (roCollapseDistinguisher (M := M) (T := T) (Y := T) x₀ x₁) =
      PMF.pure (decide (g x₀ = g x₁)) := by
  rw [roCollapseDistinguisher, OracleComp.interpret_bind, ProbOracleComp.query,
    OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  simp [ProbOracleComp.query]

/-- **Exact zero-query non-injectivity advantage:** for arbitrary `encode : Key → X → M` and
`x₀ ≠ x₁`, let `coll := {k | encode k x₀ = encode k x₁}`. The `0`-RO-query distinguisher
`roCollapseDistinguisher x₀ x₁` achieves exact advantage `(coll.card / |Key|) * (1 - |T|⁻¹)`,
showing nonzero advantage whenever any single key collides on `(x₀, x₁)`. -/
theorem roAdvantage_roCollapseDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    let coll := Finset.univ.filter fun k : Key => encode k x₀ = encode k x₁
    (Game.advantage
      (ProbComp.eval (roRealExperiment (prependKey encode)
        (roCollapseDistinguisher (Y := T) (M := M) (T := T) x₀ x₁)))
      (ProbComp.eval (roIdealExperiment
        (roCollapseDistinguisher (Y := T) (M := M) (T := T) x₀ x₁))) : ℝ) =
      ((coll.card : ℝ) / (Fintype.card Key : ℝ)) * (1 - (Fintype.card T : ℝ)⁻¹) := by
  classical
  intro coll
  have hideal : ProbComp.eval (roIdealExperiment
      (roCollapseDistinguisher (M := M) (T := T) (Y := T) x₀ x₁)) true =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
    rw [eval_roIdealExperiment]
    simp_rw [interpret_roCollapseDistinguisher, PMF.bind_const]
    exact PMF.eval_uniformOfFintype_pi_eq_pair hne
  have hterm : ∀ kStar : Key,
      ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (O (encode kStar x₀) = O (encode kStar x₁)))) true =
        if kStar ∈ coll then 1 else (Fintype.card T : ℝ≥0∞)⁻¹ := by
    intro kStar
    split_ifs with hk
    · simp [(Finset.mem_filter.mp hk).2, PMF.bind_const]
    · exact PMF.eval_uniformOfFintype_pi_eq_pair
        (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hT_le : (Fintype.card T : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  have hT_ne : (Fintype.card T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_roRealExperiment]
  simp_rw [interpret_roCollapseDistinguisher, prependKey_apply,
    PMF.bind_comm (PMF.uniformOfFintype (M → T))]
  rw [advantage_uniform_bind_ite _ _ coll (Fintype.card T : ℝ≥0∞)⁻¹ hideal hT_le hterm]
  ennreal_to_real

/-- Concrete zero-query non-injectivity refutation over arbitrary `{Within}` via
`roCollapseDistinguisher`. -/
theorem not_roPrependKey_indistinguishableWithin_of_collapse
    {Key X M T : Type} {Resource : Type*} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    {Within : ℕ → Resource → ROAdversary X T M T → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (roCollapseDistinguisher x₀ x₁) ∧
      (ε n r : ℝ) <
        (((Finset.univ.filter fun k : Key => encode k x₀ = encode k x₁).card : ℝ) /
          (Fintype.card Key : ℝ)) * (1 - (Fintype.card T : ℝ)⁻¹)) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
        (fun A _ => ProbComp.eval (roIdealExperiment A))
        Within ε := by
  have ⟨n, r, hw, hlt⟩ := hadm
  rw [← roAdvantage_roCollapseDistinguisher (encode := encode) hne, NNReal.coe_lt_coe] at hlt
  exact Game.IndistinguishableWithin.not_of_lt n r _ hw hlt

end Cslib.Crypto.PRF
