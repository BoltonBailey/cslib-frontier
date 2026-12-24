/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Two-Query Key-Enumeration Collapse for Query-Only PRF Games

`Game.WithinQueries` bounds oracle query counts without bounding Turing-machine runtime or
finite-control description size (`#4088`, `#5285`, `#5293`, `#640`). For fixed `n`-bit keys,
exhaustively checking whether some `n`-bit key matches two distinct observed replies suffices to
distinguish any keyed family from a uniform random function with advantage at least
`1 - 1 / 2 ^ n`:

* **Single-key PRF (`prfRealGame inLen family` vs `prfIdealGame inLen id`):** for any input-width
  schedule `inLen : ℕ → ℕ` with `1 ≤ inLen n` and output width `id`, querying `0^(inLen n)` and
  `1^(inLen n)` gives distinguishing advantage at least `1 - 1 / 2 ^ n` for every `family`
  (`Cslib.Crypto.PRF.advantage_prfTwoQueryKeyEnumDist_ge`), refuting every `Game.WithinQueries`
  bound `εPRF n q < 1 - 1 / 2 ^ n` whenever `2 ≤ q`
  (`Cslib.Crypto.PRF.not_prf_indistinguishableWithin_queries_of_lt`).
* **Constant-count multi-key PRF (`prfMultiRealGame family t` vs `prfMultiIdealGame t`):** for
  every `0 < t`, running the same `2`-query test on channel `⟨0, ht⟩` gives distinguishing
  advantage at least `1 - 1 / 2 ^ n` for every `family` and `n`
  (`Cslib.Crypto.PRF.advantage_prfMultiTwoQueryKeyEnumDist_ge`), refuting every `Game.WithinQueries`
  bound `εMulti n q < 1 - 1 / 2 ^ n` whenever `2 ≤ q`
  (`Cslib.Crypto.PRF.not_prfMulti_indistinguishableWithin_queries_of_lt`).

## Main definitions

* `Cslib.Crypto.PRF.prfTwoQueryKeyEnumDist`: `2`-query single-key PRF key-enumeration distinguisher
  for arbitrary input width `inLen`.
* `Cslib.Crypto.PRF.prfMultiTwoQueryKeyEnumDist`: `2`-query `t`-sender multi-key PRF
  key-enumeration distinguisher on channel `⟨0, ht⟩`.

## Main results

* `Cslib.Crypto.PRF.withinQueries_prfTwoQueryKeyEnumDist`,
  `Cslib.Crypto.PRF.advantage_prfTwoQueryKeyEnumDist_ge`,
  `Cslib.Crypto.PRF.not_prf_indistinguishableWithin_queries_of_lt`: `2`-query `1 - 1 / 2 ^ n`
  key-enumeration lower bound and `Game.WithinQueries` impossibility for single-key PRFs.
* `Cslib.Crypto.PRF.withinQueries_prfMultiTwoQueryKeyEnumDist`,
  `Cslib.Crypto.PRF.advantage_prfMultiTwoQueryKeyEnumDist_ge`,
  `Cslib.Crypto.PRF.not_prfMulti_indistinguishableWithin_queries_of_lt`: `2`-query `1 - 1 / 2 ^ n`
  key-enumeration lower bound and `Game.WithinQueries` impossibility for multi-key PRFs.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal NNReal

/-- Channel-parametric `2`-query PRF key-enumeration distinguisher querying `0^(inLen n)` and
`1^(inLen n)` on channel `ch` and deciding whether some `n`-bit key produces both observed replies
under `family`. -/
private noncomputable def prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool) :
    ℕ → List Bool → FunctionOracleComp K Bool :=
  fun n _ => do
    let y₀ ← ProbOracleComp.query (ch, List.replicate (inLen n) false)
    let y₁ ← ProbOracleComp.query (ch, List.replicate (inLen n) true)
    return decide (∃ k : BitString n,
      family (List.ofFn k) (List.replicate (inLen n) false) = y₀ ∧
      family (List.ofFn k) (List.replicate (inLen n) true) = y₁)

/-- `2`-query single-key PRF key-enumeration distinguisher querying `0^(inLen n)` and `1^(inLen n)`
and deciding whether some `n`-bit key produces both observed replies under `family`. -/
noncomputable def prfTwoQueryKeyEnumDist (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) : OracleDistinguisher :=
  prfChannelTwoQueryKeyEnumDist () inLen family

/-- `2`-query `t`-sender multi-key PRF key-enumeration distinguisher querying `0ⁿ` and `1ⁿ` on
sender channel `⟨0, ht⟩`. -/
noncomputable def prfMultiTwoQueryKeyEnumDist
    (family : List Bool → List Bool → List Bool) {t : ℕ} (ht : 0 < t) :
    MultiKeyDistinguisher t :=
  prfChannelTwoQueryKeyEnumDist ⟨0, ht⟩ id family

private theorem withinQueries_prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfChannelTwoQueryKeyEnumDist ch inLen family) :=
  (((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega))

/-- `prfTwoQueryKeyEnumDist inLen family` satisfies `Game.WithinQueries n q` whenever `2 ≤ q`. -/
theorem withinQueries_prfTwoQueryKeyEnumDist (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfTwoQueryKeyEnumDist inLen family) :=
  withinQueries_prfChannelTwoQueryKeyEnumDist () inLen family hq

/-- `prfMultiTwoQueryKeyEnumDist family ht` satisfies `Game.WithinQueries n q` whenever
`2 ≤ q`. -/
theorem withinQueries_prfMultiTwoQueryKeyEnumDist
    (family : List Bool → List Bool → List Bool) {t : ℕ} (ht : 0 < t) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfMultiTwoQueryKeyEnumDist family ht) :=
  withinQueries_prfChannelTwoQueryKeyEnumDist (⟨0, ht⟩ : Fin t) id family hq

private theorem eval_real_prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool) (n : ℕ) (μ : PMF (List Bool))
    (keyOf : K → List Bool → List Bool)
    (hlen : ∀ w ∈ μ.support, (keyOf ch w).length = n) :
    (μ.bind fun w =>
      ProbComp.eval ((prfChannelTwoQueryKeyEnumDist ch inLen family n []).run fun req =>
        pure (prfOracle family (inLen n) (keyOf req.1 w) req.2))) = PMF.pure true := by
  simp only [prfChannelTwoQueryKeyEnumDist, ProbOracleComp.eval_run, interp_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w hw => ?_).trans
    (PMF.bind_const _ _)
  have hex : ∃ k : BitString n,
      family (List.ofFn k) (List.replicate (inLen n) false) =
        prfOracle family (inLen n) (keyOf ch w) (List.replicate (inLen n) false) ∧
      family (List.ofFn k) (List.replicate (inLen n) true) =
        prfOracle family (inLen n) (keyOf ch w) (List.replicate (inLen n) true) :=
    ⟨BitString.ofList n (keyOf ch w),
      by simp [prfOracle, BitString.ofFn_ofList (hlen w hw)],
      by simp [prfOracle, BitString.ofFn_ofList (hlen w hw)]⟩
  rw [decide_eq_true hex]

private theorem succProbability_prfIdealGame_prfTwoQueryKeyEnumDist_le (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hin : 1 ≤ inLen n) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame inLen id (prfTwoQueryKeyEnumDist inLen family) n)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  classical
  rw [Game.succProbability_le_iff_apply_true_le]
  let q₀ : BitString (inLen n) := BitString.ofList (inLen n) (List.replicate (inLen n) false)
  let q₁ : BitString (inLen n) := BitString.ofList (inLen n) (List.replicate (inLen n) true)
  have hne : q₀ ≠ q₁ := fun heq => by
    have h0 : 0 < inLen n := hin
    simpa [q₀, q₁, BitString.ofList, h0] using congrFun heq ⟨0, hin⟩
  let P : BitString n → BitString n → Bool := fun v₀ v₁ =>
    decide (∃ k : BitString n,
      family (List.ofFn k) (List.replicate (inLen n) false) = List.ofFn v₀ ∧
      family (List.ofFn k) (List.replicate (inLen n) true) = List.ofFn v₁)
  have heval : ProbComp.eval (prfIdealGame inLen id (prfTwoQueryKeyEnumDist inLen family) n) =
      (PMF.uniformOfFintype (BitString n × BitString n)).map (fun p => P p.1 p.2) := by
    calc ProbComp.eval (prfIdealGame inLen id (prfTwoQueryKeyEnumDist inLen family) n)
        = (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).bind (fun table =>
            ProbComp.eval (pure (P (table q₀) (table q₁)))) := by
          simp only [prfIdealGame, id_eq, prfTwoQueryKeyEnumDist,
            prfChannelTwoQueryKeyEnumDist, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbOracleComp.eval_run, interp_norm, pmf_norm, randomFunctionOracle,
            List.length_replicate, ↓reduceIte, ProbComp.eval_pure]
          rfl
      _ = (PMF.uniformOfFintype (BitString n)).bind (fun v₀ =>
            (PMF.uniformOfFintype (BitString n)).map (fun v₁ => P v₀ v₁)) := by
          simpa only [ProbComp.eval_pure, PMF.map, Function.comp_def] using
            eval_ideal_two q₀ q₁ hne (fun v₀ v₁ => pure (P v₀ v₁))
      _ = (PMF.uniformOfFintype (BitString n × BitString n)).map (fun p => P p.1 p.2) :=
          PMF.uniformOfFintype_bind_map P
  let S : Finset (BitString n × BitString n) :=
    Finset.univ.image fun k : BitString n =>
      (BitString.ofList n (family (List.ofFn k) (List.replicate (inLen n) false)),
       BitString.ofList n (family (List.ofFn k) (List.replicate (inLen n) true)))
  rw [heval, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype]
  have hsub : (Finset.univ.filter fun p : BitString n × BitString n =>
      p ∈ (fun p => P p.1 p.2) ⁻¹' {true}) ⊆ S := fun ⟨v₀, v₁⟩ hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff, P, decide_eq_true_eq] at hp
    obtain ⟨k, h₀, h₁⟩ := hp
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
      rw [h₀, h₁, BitString.ofList_ofFn, BitString.ofList_ofFn]⟩
  have hcard : ((Finset.univ.filter fun p : BitString n × BitString n =>
      p ∈ (fun p => P p.1 p.2) ⁻¹' {true}).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  have hne0 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have hnet : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc _ ≤ (2 : ℝ≥0∞) ^ n * (Fintype.card (BitString n × BitString n) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        simp only [Fintype.card_prod, BitString, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.mul_inv (Or.inl hne0) (Or.inl hnet), ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 hnet, one_mul, one_div,
          ENNReal.coe_inv (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
          ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **Single-key `2`-query PRF key-enumeration lower bound:** for every input-width schedule
`inLen`, every `family`, and every `n : ℕ` with `1 ≤ inLen n`, `prfTwoQueryKeyEnumDist inLen family`
achieves distinguishing advantage at least `1 - 1 / 2 ^ n` between `prfRealGame inLen family`
(`n`-bit keys) and `prfIdealGame inLen id`. Consequently, any `Game.WithinQueries` PRF bound `εPRF`
forces `1 - 1 / 2 ^ n ≤ εPRF n q` and `1 ≤ εPRF n q + 1 / 2 ^ n` for all `2 ≤ q`. -/
theorem advantage_prfTwoQueryKeyEnumDist_ge (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hin : 1 ≤ inLen n) :
    1 - (1 : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (ProbComp.eval (prfRealGame inLen family (prfTwoQueryKeyEnumDist inLen family) n))
        (ProbComp.eval (prfIdealGame inLen id (prfTwoQueryKeyEnumDist inLen family) n)) := by
  have hreal :
      ProbComp.eval (prfRealGame inLen family (prfTwoQueryKeyEnumDist inLen family) n) =
        PMF.pure true := by
    simpa only [prfRealGame, prfTwoQueryKeyEnumDist, ProbComp.eval_bind,
      BitString.eval_sampleList] using
      eval_real_prfChannelTwoQueryKeyEnumDist () inLen family n (BitString.uniformList n)
        (fun _ w => w) fun _ hw => BitString.length_of_mem_support_uniformList hw
  exact Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability])
    (succProbability_prfIdealGame_prfTwoQueryKeyEnumDist_le inLen family hin)

/-- **Single-key `Game.WithinQueries` `2`-query impossibility:** for every `inLen`, `family`, `n`
with `1 ≤ inLen n`, and `2 ≤ q`, no `Game.WithinQueries` PRF bound strictly below `1 - 1 / 2 ^ n`
holds for `prfRealGame inLen family` against `prfIdealGame inLen id`. -/
theorem not_prf_indistinguishableWithin_queries_of_lt (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n q : ℕ} (hin : 1 ≤ inLen n) (hq : 2 ≤ q)
    {εPRF : ℕ → ℕ → ℝ≥0} (hε : εPRF n q < 1 - (1 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prfRealGame inLen family D m))
        (fun D m => ProbComp.eval (prfIdealGame inLen id D m))
        Game.WithinQueries εPRF :=
  Game.IndistinguishableWithin.not_of_lt n q (prfTwoQueryKeyEnumDist inLen family)
    (withinQueries_prfTwoQueryKeyEnumDist inLen family hq)
    (hε.trans_le (advantage_prfTwoQueryKeyEnumDist_ge inLen family hin))

/-- **Multi-key `2`-query PRF key-enumeration lower bound:** for every `family`, `0 < t`, and
`n : ℕ`, `prfMultiTwoQueryKeyEnumDist family ht` achieves distinguishing advantage at least
`1 - 1 / 2 ^ n` between `prfMultiRealGame family t` (`n`-bit key block per sender) and
`prfMultiIdealGame t`. Consequently, any `Game.WithinQueries` multi-key PRF bound `εMulti` forces
`1 - 1 / 2 ^ n ≤ εMulti n q` and `1 ≤ εMulti n q + 1 / 2 ^ n` for all `2 ≤ q`. -/
theorem advantage_prfMultiTwoQueryKeyEnumDist_ge
    (family : List Bool → List Bool → List Bool) {t : ℕ} (ht : 0 < t) (n : ℕ) :
    1 - (1 : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (ProbComp.eval (prfMultiRealGame family t (prfMultiTwoQueryKeyEnumDist family ht) n))
        (ProbComp.eval (prfMultiIdealGame t (prfMultiTwoQueryKeyEnumDist family ht) n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hreal :
        ProbComp.eval (prfMultiRealGame family t (prfMultiTwoQueryKeyEnumDist family ht) n) =
          PMF.pure true := by
      simpa only [prfMultiRealGame, prfMultiTwoQueryKeyEnumDist, id_eq, ProbComp.eval_bind,
        BitString.eval_sampleList] using
        eval_real_prfChannelTwoQueryKeyEnumDist (⟨0, ht⟩ : Fin t) id family n
          (BitString.uniformList (t * n)) (fun i w => keyBlock n i.val w) fun _ hw =>
            length_keyBlock (BitString.length_of_mem_support_uniformList hw) ht
    have hideal :
        ProbComp.eval (prfMultiIdealGame t (prfMultiTwoQueryKeyEnumDist family ht) n) =
          ProbComp.eval (prfIdealGame id id (prfTwoQueryKeyEnumDist id family) n) := by
      have hmap := PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : Fin t => BitString n → BitString n) ⟨0, ht⟩
      simp only [prfMultiIdealGame, prfIdealGame, id_eq, prfMultiTwoQueryKeyEnumDist,
        prfTwoQueryKeyEnumDist, prfChannelTwoQueryKeyEnumDist, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbOracleComp.eval_run, interp_norm, pmf_norm]
      rw [← hmap, PMF.bind_map]
      rfl
    rw [hideal]
    exact Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability])
      (succProbability_prfIdealGame_prfTwoQueryKeyEnumDist_le id family hn)

/-- **Multi-key `Game.WithinQueries` `2`-query impossibility:** for every `family`, `0 < t`, `n`,
and `2 ≤ q`, no `Game.WithinQueries` multi-key PRF bound strictly below `1 - 1 / 2 ^ n` holds for
`prfMultiRealGame family t` against `prfMultiIdealGame t`. -/
theorem not_prfMulti_indistinguishableWithin_queries_of_lt
    (family : List Bool → List Bool → List Bool) {t n q : ℕ} (ht : 0 < t) (hq : 2 ≤ q)
    {εMulti : ℕ → ℕ → ℝ≥0} (hε : εMulti n q < 1 - (1 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prfMultiRealGame family t D m))
        (fun D m => ProbComp.eval (prfMultiIdealGame t D m))
        Game.WithinQueries εMulti :=
  Game.IndistinguishableWithin.not_of_lt n q (prfMultiTwoQueryKeyEnumDist family ht)
    (withinQueries_prfMultiTwoQueryKeyEnumDist family ht hq)
    (hε.trans_le (advantage_prfMultiTwoQueryKeyEnumDist_ge family ht n))

end Cslib.Crypto.PRF
