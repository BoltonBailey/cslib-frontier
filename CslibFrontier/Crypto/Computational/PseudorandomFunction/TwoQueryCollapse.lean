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
# Two-Query Key-Enumeration Collapse for Query-Only PRF and PRP Games

`Game.WithinQueries` bounds oracle query counts without bounding Turing-machine runtime or
finite-control description size (`#4088`, `#5285`, `#5293`, `#640`). For finite key spaces,
exhaustively checking whether some `keyLen n`-bit key matches two distinct observed replies on
`0^(inLen n)` and `1^(inLen n)` suffices to distinguish any keyed family `eval n` from a uniform
random function with ideal-PRF acceptance probability at most
`2 ^ keyLen n / (2 ^ outLen n * 2 ^ outLen n)`:

* **Generalized core (`twoQueryKeyEnumDist`):** parameterized over arbitrary
  `(keyLen inLen outLen : ℕ → ℕ)` and `(eval : ℕ → List Bool → List Bool → List Bool)`, providing
  the `2`-query bound (`Cslib.Crypto.PRF.isQueryBounded_twoQueryKeyEnumDist`), real-game unit
  acceptance (`Cslib.Crypto.PRF.eval_real_twoQueryKeyEnumDist`), and ideal-PRF upper bound
  `2 ^ keyLen n / (2 ^ outLen n * 2 ^ outLen n)` whenever `1 ≤ inLen n`
  (`Cslib.Crypto.PRF.succProbability_prfIdealGame_twoQueryKeyEnumDist_le`). Both single-key PRFs
  and `BlockCipher` PRP bounds
  (`CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete`) delegate to this shared
  core.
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

* `Cslib.Crypto.PRF.twoQueryKeyEnumDist`: generalized `2`-query key-enumeration distinguisher for
  arbitrary `(keyLen, inLen)` and keyed evaluator `eval`.
* `Cslib.Crypto.PRF.prfTwoQueryKeyEnumDist`: `2`-query single-key PRF key-enumeration distinguisher
  for arbitrary input width `inLen`.
* `Cslib.Crypto.PRF.prfMultiTwoQueryKeyEnumDist`: `2`-query `t`-sender multi-key PRF
  key-enumeration distinguisher on channel `⟨0, ht⟩`.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_twoQueryKeyEnumDist`,
  `Cslib.Crypto.PRF.eval_real_twoQueryKeyEnumDist`,
  `Cslib.Crypto.PRF.succProbability_prfIdealGame_twoQueryKeyEnumDist_le`: generalized `2`-query
  count, real-game acceptance, and `2 ^ keyLen n / (2 ^ outLen n * 2 ^ outLen n)` ideal-PRF upper
  bound.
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

/-- Channel-parametric `2`-query key-enumeration distinguisher querying `0^(inLen n)` and
`1^(inLen n)` on channel `ch` and deciding whether some `keyLen n`-bit key produces both observed
replies under `eval n`. -/
private noncomputable def prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (keyLen inLen : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → List Bool) :
    ℕ → List Bool → FunctionOracleComp K Bool :=
  fun n _ => do
    let y₀ ← ProbOracleComp.query (ch, List.replicate (inLen n) false)
    let y₁ ← ProbOracleComp.query (ch, List.replicate (inLen n) true)
    return decide (∃ k : BitString (keyLen n),
      eval n (List.ofFn k) (List.replicate (inLen n) false) = y₀ ∧
      eval n (List.ofFn k) (List.replicate (inLen n) true) = y₁)

/-- Generalized `2`-query key-enumeration distinguisher querying `0^(inLen n)` and `1^(inLen n)`
and deciding whether some `keyLen n`-bit key produces both observed replies under `eval n`. -/
noncomputable def twoQueryKeyEnumDist (keyLen inLen : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → List Bool) : OracleDistinguisher :=
  prfChannelTwoQueryKeyEnumDist () keyLen inLen eval

/-- `2`-query single-key PRF key-enumeration distinguisher querying `0^(inLen n)` and `1^(inLen n)`
and deciding whether some `n`-bit key produces both observed replies under `family`. -/
noncomputable def prfTwoQueryKeyEnumDist (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) : OracleDistinguisher :=
  twoQueryKeyEnumDist id inLen (fun _ => family)

/-- `2`-query `t`-sender multi-key PRF key-enumeration distinguisher querying `0ⁿ` and `1ⁿ` on
sender channel `⟨0, ht⟩`. -/
noncomputable def prfMultiTwoQueryKeyEnumDist
    (family : List Bool → List Bool → List Bool) {t : ℕ} (ht : 0 < t) :
    MultiKeyDistinguisher t :=
  prfChannelTwoQueryKeyEnumDist ⟨0, ht⟩ id id (fun _ => family)

private theorem isQueryBounded_prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (keyLen inLen : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (aux : List Bool) :
    (prfChannelTwoQueryKeyEnumDist ch keyLen inLen eval n aux).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- `twoQueryKeyEnumDist keyLen inLen eval` makes at most `2` external queries on every input
`(n, aux)`. -/
theorem isQueryBounded_twoQueryKeyEnumDist (keyLen inLen : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → List Bool) (n : ℕ) (aux : List Bool) :
    (twoQueryKeyEnumDist keyLen inLen eval n aux).IsQueryBounded 2 :=
  isQueryBounded_prfChannelTwoQueryKeyEnumDist () keyLen inLen eval n aux

/-- `prfTwoQueryKeyEnumDist inLen family` satisfies `Game.WithinQueries n q` whenever `2 ≤ q`. -/
theorem withinQueries_prfTwoQueryKeyEnumDist (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfTwoQueryKeyEnumDist inLen family) :=
  (isQueryBounded_twoQueryKeyEnumDist id inLen (fun _ => family) n []).mono hq

/-- `prfMultiTwoQueryKeyEnumDist family ht` satisfies `Game.WithinQueries n q` whenever
`2 ≤ q`. -/
theorem withinQueries_prfMultiTwoQueryKeyEnumDist
    (family : List Bool → List Bool → List Bool) {t : ℕ} (ht : 0 < t) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (prfMultiTwoQueryKeyEnumDist family ht) :=
  (isQueryBounded_prfChannelTwoQueryKeyEnumDist (⟨0, ht⟩ : Fin t) id id
    (fun _ => family) n []).mono hq

private theorem eval_real_prfChannelTwoQueryKeyEnumDist {K : Type} (ch : K)
    (keyLen inLen : ℕ → ℕ) (eval : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (μ : PMF (List Bool)) (keyOf : K → List Bool → List Bool)
    (hlen : ∀ w ∈ μ.support, (keyOf ch w).length = keyLen n) :
    (μ.bind fun w =>
      ProbComp.eval ((prfChannelTwoQueryKeyEnumDist ch keyLen inLen eval n []).run fun req =>
        pure (prfOracle (eval n) (inLen n) (keyOf req.1 w) req.2))) = PMF.pure true := by
  simp only [prfChannelTwoQueryKeyEnumDist, ProbOracleComp.eval_run, interp_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w hw => ?_).trans
    (PMF.bind_const _ _)
  have hex : ∃ k : BitString (keyLen n),
      eval n (List.ofFn k) (List.replicate (inLen n) false) =
        prfOracle (eval n) (inLen n) (keyOf ch w) (List.replicate (inLen n) false) ∧
      eval n (List.ofFn k) (List.replicate (inLen n) true) =
        prfOracle (eval n) (inLen n) (keyOf ch w) (List.replicate (inLen n) true) :=
    ⟨BitString.ofList (keyLen n) (keyOf ch w),
      by simp [prfOracle, BitString.ofFn_ofList (hlen w hw)],
      by simp [prfOracle, BitString.ofFn_ofList (hlen w hw)]⟩
  rw [decide_eq_true hex]

/-- `twoQueryKeyEnumDist keyLen inLen eval` accepts with probability `1` against a uniform
`keyLen n`-bit key and `prfOracle (eval n) (inLen n)`. -/
theorem eval_real_twoQueryKeyEnumDist (keyLen inLen : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (do
      let key ← BitString.sampleList (keyLen n)
      (twoQueryKeyEnumDist keyLen inLen eval n []).run fun req =>
        pure (prfOracle (eval n) (inLen n) key req.2)) = PMF.pure true := by
  simpa only [twoQueryKeyEnumDist, ProbComp.eval_bind, BitString.eval_sampleList] using
    eval_real_prfChannelTwoQueryKeyEnumDist () keyLen inLen eval n
      (BitString.uniformList (keyLen n)) (fun _ w => w) fun _ hw =>
        BitString.length_of_mem_support_uniformList hw

/-- In the ideal PRF game `prfIdealGame inLen outLen`, `twoQueryKeyEnumDist keyLen inLen eval`
accepts with probability at most `2 ^ keyLen n / (2 ^ outLen n * 2 ^ outLen n)` whenever
`1 ≤ inLen n`. -/
theorem succProbability_prfIdealGame_twoQueryKeyEnumDist_le (keyLen inLen outLen : ℕ → ℕ)
    (eval : ℕ → List Bool → List Bool → List Bool) {n : ℕ} (hin : 1 ≤ inLen n) :
    Game.succProbability
        (ProbComp.eval
          (prfIdealGame inLen outLen (twoQueryKeyEnumDist keyLen inLen eval) n)) ≤
      (2 : ℝ≥0) ^ keyLen n / ((2 : ℝ≥0) ^ outLen n * (2 : ℝ≥0) ^ outLen n) := by
  classical
  rw [Game.succProbability_le_iff_apply_true_le]
  let q₀ : BitString (inLen n) := BitString.ofList (inLen n) (List.replicate (inLen n) false)
  let q₁ : BitString (inLen n) := BitString.ofList (inLen n) (List.replicate (inLen n) true)
  have hne : q₀ ≠ q₁ := fun heq => by
    have h0 : 0 < inLen n := hin
    simpa [q₀, q₁, BitString.ofList, h0] using congrFun heq ⟨0, hin⟩
  let P : BitString (outLen n) → BitString (outLen n) → Bool := fun v₀ v₁ =>
    decide (∃ k : BitString (keyLen n),
      eval n (List.ofFn k) (List.replicate (inLen n) false) = List.ofFn v₀ ∧
      eval n (List.ofFn k) (List.replicate (inLen n) true) = List.ofFn v₁)
  have heval :
      ProbComp.eval (prfIdealGame inLen outLen (twoQueryKeyEnumDist keyLen inLen eval) n) =
        (PMF.uniformOfFintype (BitString (outLen n) × BitString (outLen n))).map
          (fun p => P p.1 p.2) := by
    calc ProbComp.eval (prfIdealGame inLen outLen (twoQueryKeyEnumDist keyLen inLen eval) n)
        = (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind (fun table =>
            ProbComp.eval (pure (P (table q₀) (table q₁)))) := by
          simp only [prfIdealGame, twoQueryKeyEnumDist, prfChannelTwoQueryKeyEnumDist,
            ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run, interp_norm,
            pmf_norm, randomFunctionOracle, List.length_replicate, ↓reduceIte, ProbComp.eval_pure]
          rfl
      _ = (PMF.uniformOfFintype (BitString (outLen n))).bind (fun v₀ =>
            (PMF.uniformOfFintype (BitString (outLen n))).map (fun v₁ => P v₀ v₁)) := by
          simpa only [ProbComp.eval_pure, PMF.map, Function.comp_def] using
            eval_ideal_two q₀ q₁ hne (fun v₀ v₁ => pure (P v₀ v₁))
      _ = (PMF.uniformOfFintype (BitString (outLen n) × BitString (outLen n))).map
            (fun p => P p.1 p.2) :=
          PMF.uniformOfFintype_bind_map P
  let S : Finset (BitString (outLen n) × BitString (outLen n)) :=
    Finset.univ.image fun k : BitString (keyLen n) =>
      (BitString.ofList (outLen n) (eval n (List.ofFn k) (List.replicate (inLen n) false)),
       BitString.ofList (outLen n) (eval n (List.ofFn k) (List.replicate (inLen n) true)))
  rw [heval, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype]
  have hsub : (Finset.univ.filter fun p : BitString (outLen n) × BitString (outLen n) =>
      p ∈ (fun p => P p.1 p.2) ⁻¹' {true}) ⊆ S := fun ⟨v₀, v₁⟩ hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff, P, decide_eq_true_eq] at hp
    obtain ⟨k, h₀, h₁⟩ := hp
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
      rw [h₀, h₁, BitString.ofList_ofFn, BitString.ofList_ofFn]⟩
  have hcard : ((Finset.univ.filter fun p : BitString (outLen n) × BitString (outLen n) =>
      p ∈ (fun p => P p.1 p.2) ⁻¹' {true}).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ keyLen n := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  calc _ ≤ (2 : ℝ≥0∞) ^ keyLen n *
        (Fintype.card (BitString (outLen n) × BitString (outLen n)) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (((2 : ℝ≥0) ^ keyLen n /
          ((2 : ℝ≥0) ^ outLen n * (2 : ℝ≥0) ^ outLen n) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by positivity), ENNReal.div_eq_inv_mul, mul_comm]
        simp [BitString]

private theorem succProbability_prfIdealGame_prfTwoQueryKeyEnumDist_le (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hin : 1 ≤ inLen n) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame inLen id (prfTwoQueryKeyEnumDist inLen family) n)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  have h := succProbability_prfIdealGame_twoQueryKeyEnumDist_le id inLen id (fun _ => family) hin
  rwa [id_eq, div_mul_eq_div_div, div_self (by positivity)] at h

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
        PMF.pure true :=
    eval_real_twoQueryKeyEnumDist id inLen (fun _ => family) n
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
        eval_real_prfChannelTwoQueryKeyEnumDist (⟨0, ht⟩ : Fin t) id id (fun _ => family) n
          (BitString.uniformList (t * n)) (fun i w => keyBlock n i.val w) fun _ hw =>
            length_keyBlock (BitString.length_of_mem_support_uniformList hw) ht
    have hideal :
        ProbComp.eval (prfMultiIdealGame t (prfMultiTwoQueryKeyEnumDist family ht) n) =
          ProbComp.eval (prfIdealGame id id (prfTwoQueryKeyEnumDist id family) n) := by
      have hmap := PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : Fin t => BitString n → BitString n) ⟨0, ht⟩
      simp only [prfMultiIdealGame, prfIdealGame, id_eq, prfMultiTwoQueryKeyEnumDist,
        prfTwoQueryKeyEnumDist, twoQueryKeyEnumDist, prfChannelTwoQueryKeyEnumDist,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run, interp_norm, pmf_norm]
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
