/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.MerklePuzzles
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Real-or-Random Security and Tightness Bounds for Merkle Puzzles

This file contains **unregistered milestones** toward
https://github.com/cslib-community/cslib-frontier/issues/13735 (`#4088`; no `CslibFrontierResults`
registry entry). It lifts `merklePuzzles`
(`CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.MerklePuzzles` — the
random-oracle-model tag/key birthday-collision variant, distinct from Merkle 1978's symmetric-cipher
puzzle construction) into concrete `Game.IndistinguishableWithin` statements, dyadic asymptotic
recovery, and exact key-prefix advantage, sharpness, and `q^2`-query break refutations in the
**query-only (computationally unbounded)** random-oracle model.

Because the random oracle `H` is sampled uniformly inside `merkleRealGame` and `merkleIdealGame`
rather than passed directly to the eavesdropper, the query-only adversary class
`WithinMerkleQueries` avoids the hardwired-trie collapse (`#5285`).

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.WithinMerkleQueries`: input-uniform query-bound
  predicate for transcript-aware Merkle-Puzzles eavesdroppers.
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleKeyPrefixEve`: `min t N`-query key-prefix
  eavesdropper used for exact sharpness and quadratic break refutations.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_within`: concrete
  `Game.IndistinguishableWithin` ROR bound `(t : ℝ≥0) / (N n : ℝ≥0)` under `WithinMerkleQueries`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_indistinguishable_dyadic`:
  asymptotic `Game.Indistinguishable` recovery for adversary families admitting eventually
  `PolynomiallyBounded` schedules when `∀ᶠ n, 2 ^ n ≤ N n` (note: `N n ≤ q n ^ 2` is not
  assumed; constant honest agreement `≥ 1 / 2` requires exponential honest queries
  `q n ≥ 2 ^ (n / 2)`).
* `Cslib.Crypto.KeyExchange.RandomOracle.isQueryBounded_merkleKeyPrefixEve`,
  `Cslib.Crypto.KeyExchange.RandomOracle.withinMerkleQueries_merkleKeyPrefixEve`: query-bound and
  `WithinMerkleQueries` admissibility certificates for `merkleKeyPrefixEve`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_advantage_merkleKeyPrefixEve`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_sharp`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_fullRead_advantage_ge`,
  `Cslib.Crypto.KeyExchange.RandomOracle.not_merklePuzzles_eav_ror_within_of_lt`, and
  `Cslib.Crypto.KeyExchange.RandomOracle.not_merklePuzzles_eav_ror_quad_break`: exact advantage
  identity, `t / (2 * N)` rate sharpness, `15 / 16` full-table key-read advantage and `q^2`-query
  `Game.IndistinguishableWithin.not_of_lt` refutations.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. C. Merkle, *Secure communications over insecure channels*][Merkle1978], Communications of
  the ACM, 21(4):294–299, 1978, doi:10.1145/359460.359473.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Concrete Query-Bounded Security -/

/-- Input-uniform query admissibility for Merkle-Puzzles eavesdroppers: at parameter `n`, `eve n`
makes at most `t` queries on every `(transcript, key)` input. This class is purely query-bounded
(no runtime constraint) and avoids the `#5285` hardwired-oracle issue because `H` is sampled inside
`merkleRealGame` and `merkleIdealGame`. -/
@[expose] def WithinMerkleQueries (N q : ℕ → ℕ) (Digest : ℕ → Type) (n t : ℕ)
    (eve : (n : ℕ) → List (MerkleMsg (q n) (Digest n)) → Digest n →
      ProbOracleComp (ROSpec (Fin (N n) × Bool) (Digest n)) Bool) : Prop :=
  ∀ T k, (eve n T k).IsQueryBounded t

/-- Concrete `Game.IndistinguishableWithin` real-or-random security for a family of Merkle Puzzles
instances against `WithinMerkleQueries` eavesdroppers. -/
theorem merklePuzzles_eav_ror_within (N q : ℕ → ℕ) [∀ n, NeZero (q n)] (hle : ∀ n, q n ≤ N n)
    (Digest : ℕ → Type) [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Nonempty (Digest n)] :
    Game.IndistinguishableWithin
      (fun eve n => merkleRealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (fun eve n => merkleIdealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (WithinMerkleQueries N q Digest) (fun n t => (t : ℝ≥0) / (N n : ℝ≥0)) := by
  intro n t _eve ht
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast]
  exact merklePuzzles_eav_ror_le (hle n) _ t ht

/-- **Dyadic asymptotic recovery:** whenever `∀ᶠ n, 2 ^ n ≤ N n`, every adversary family admitted
by `hsched` via an eventually `PolynomiallyBounded` query schedule has negligible distinguishing
advantage between `merkleRealGame` and `merkleIdealGame`. (Here `N n ≤ q n ^ 2` is not assumed;
polynomial `q n` gives honest agreement at most `q n ^ 2 / 2 ^ n + 1 / |Digest n|`, while
constant agreement `≥ 1 / 2` requires exponential honest queries `q n ≥ 2 ^ (n / 2)`.) -/
theorem merklePuzzles_eav_indistinguishable_dyadic (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (hdyad : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ N n) (Digest : ℕ → Type)
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {Admissible : ((n : ℕ) → List (MerkleMsg (q n) (Digest n)) → Digest n →
      ProbOracleComp (ROSpec (Fin (N n) × Bool) (Digest n)) Bool) → Prop}
    (hsched : ∀ eve, Admissible eve →
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
        ∀ᶠ n in Filter.atTop, WithinMerkleQueries N q Digest n (T n) eve) :
    Game.Indistinguishable
      (fun eve n => merkleRealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (fun eve n => merkleIdealGame (N n) (q n) (hle n) (Digest n) (eve n))
      Admissible := by
  refine (merklePuzzles_eav_ror_within N q hle Digest).indistinguishable
    PolynomiallyBounded hsched fun T hT => ?_
  refine negligible_of_eventually_le (Cslib.PolynomiallyBounded.negligible_div_two_pow hT)
    (hdyad.mono fun n hn => ?_)
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by positivity) n
  have hleN : ((2 : ℝ≥0) ^ n) ≤ (N n : ℝ≥0) := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2pos hleN

/-! ### Sharpness and Quadratic Query-Break Refutations (`merkleKeyPrefixEve`) -/

/-- Concrete `min t N`-query eavesdropper that ignores the transcript, queries `H (i, true)` for
every `i < min t N`, and returns `true` iff the candidate key `k` appears among those values. -/
noncomputable def merkleKeyPrefixEve (N q t : ℕ) (Digest : Type) [DecidableEq Digest]
    (_T : List (MerkleMsg q Digest)) (k : Digest) :
    ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool := do
  let vals ← OracleComp.pi fun i : Fin (min t N) =>
    ProbOracleComp.query ((Fin.castLE (min_le_right t N) i, true) : Fin N × Bool)
  return decide (∃ i : Fin (min t N), vals i = k)

/-- `merkleKeyPrefixEve` makes at most `min t N` oracle queries on every input `(T, k)`. -/
theorem isQueryBounded_merkleKeyPrefixEve (N q t : ℕ) (Digest : Type) [DecidableEq Digest]
    (T : List (MerkleMsg q Digest)) (k : Digest) :
    (merkleKeyPrefixEve N q t Digest T k).IsQueryBounded (min t N) := by
  unfold merkleKeyPrefixEve
  simpa only [Nat.add_zero] using (ProbOracleComp.isQueryBounded_pi_query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Family-level `WithinMerkleQueries` admissibility certificate for `merkleKeyPrefixEve`. -/
theorem withinMerkleQueries_merkleKeyPrefixEve (N q t : ℕ → ℕ) (Digest : ℕ → Type)
    [∀ n, DecidableEq (Digest n)] (n : ℕ) :
    WithinMerkleQueries N q Digest n (t n)
      (fun n => merkleKeyPrefixEve (N n) (q n) (t n) (Digest n)) :=
  fun T k => (isQueryBounded_merkleKeyPrefixEve (N n) (q n) (t n) (Digest n) T k).mono
    (min_le_left _ _)

private theorem eval_run_merkleKeyPrefixEve {N q t : ℕ} {Digest : Type} [DecidableEq Digest]
    (H : Fin N × Bool → Digest) (T : List (MerkleMsg q Digest)) (k : Digest) :
    ProbComp.eval ((merkleKeyPrefixEve N q t Digest T k).run fun q' => pure (H q')) =
      PMF.pure (decide (∃ i : Fin (min t N), H (Fin.castLE (min_le_right t N) i, true) = k)) := by
  simp only [merkleKeyPrefixEve, ProbOracleComp.run_bind, ProbOracleComp.run_pi_query,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem prob_prefix_hit_const_eq {N m : ℕ} (hm : m ≤ N) {Digest : Type}
    [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] (k : Digest) :
    ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        PMF.pure (decide (∃ i : Fin m, hKey (Fin.castLE hm i) = k))) true =
      1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ m := by
  classical
  rw [Cslib.Probability.PMF.bind_pure_decide_apply_true,
    ← Cslib.Probability.PMF.iid_uniformOfFintype]
  have hpre : {hKey : Fin N → Digest | ∃ i : Fin m, hKey (Fin.castLE hm i) = k} =
      (fun hKey (i : Fin m) => hKey (Fin.castLE hm i)) ⁻¹'
        {v : Fin m → Digest | ∃ i, v i ∈ ({k} : Set Digest)} :=
    Set.ext fun _ => by simp
  rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.iid_map_castLE _ hm,
    Cslib.Probability.PMF.toOuterMeasure_iid_exists, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

private theorem real_inner_merkleKeyPrefixEve {N t : ℕ}
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (iStar : Fin N) :
    ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        PMF.pure (decide (∃ i : Fin (min t N),
          hKey (Fin.castLE (min_le_right t N) i) = hKey iStar))) true =
      if iStar.val < min t N then 1
      else 1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ min t N := by
  split_ifs with hlt
  · refine Cslib.Probability.PMF.bind_apply_of_forall _ fun hKey => ?_
    simp [show ∃ i : Fin (min t N), hKey (Fin.castLE (min_le_right t N) i) = hKey iStar from
      ⟨⟨iStar.val, hlt⟩, rfl⟩]
  · rw [Cslib.Probability.PMF.bind_uniformOfFintype_update iStar]
    refine Cslib.Probability.PMF.bind_apply_of_forall _ fun kRand => ?_
    have heq : (fun hKey : Fin N → Digest => PMF.pure (decide (∃ i : Fin (min t N),
        Function.update hKey iStar kRand (Fin.castLE (min_le_right t N) i) =
          Function.update hKey iStar kRand iStar))) =
        (fun hKey => PMF.pure (decide (∃ i : Fin (min t N),
          hKey (Fin.castLE (min_le_right t N) i) = kRand))) := by
      funext hKey
      have hne : ∀ i : Fin (min t N), Fin.castLE (min_le_right t N) i ≠ iStar :=
        fun i h => hlt (h ▸ i.isLt)
      simp only [Function.update_self]
      exact congrArg PMF.pure (decide_eq_decide.mpr (exists_congr fun i =>
        by rw [Function.update_of_ne (hne i)]))
    rw [heq]
    exact prob_prefix_hit_const_eq (min_le_right t N) kRand

private theorem merkleRealGame_merkleKeyPrefixEve_prob {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true).toReal =
      (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) +
        (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N * (((min t N : ℕ) : ℝ) / (N : ℝ)) := by
  classical
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  let m := min t N
  let qMiss : ℝ≥0∞ := (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ m
  let pHit : ℝ≥0∞ := 1 - qMiss
  have hqMiss_le : qMiss ≤ 1 := pow_le_one tsub_le_self m
  have hreal_sum :
      merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true =
        pHit + qMiss * (((m : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) := by
    rw [merkleRealGame_eq_of_keyOnly hle _
      (fun hKey k => PMF.pure (decide (∃ i : Fin m, hKey (Fin.castLE (min_le_right t N) i) = k)))
      fun H T k => eval_run_merkleKeyPrefixEve H T k, PMF.bind_apply, tsum_fintype]
    calc ∑ iStar : Fin N, (PMF.uniformOfFintype (Fin N)) iStar *
          ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            PMF.pure (decide (∃ i : Fin m,
              hKey (Fin.castLE (min_le_right t N) i) = hKey iStar))) true =
          ∑ iStar : Fin N, (N : ℝ≥0∞)⁻¹ * (pHit + if iStar.val < m then qMiss else 0) :=
        Finset.sum_congr rfl fun iStar _ => by
          rw [PMF.uniformOfFintype_apply, Fintype.card_fin, real_inner_merkleKeyPrefixEve]
          split_ifs
          · simp only [pHit, tsub_add_cancel_of_le hqMiss_le, mul_one]
          · simp [pHit, qMiss, m]
      _ = pHit + qMiss * (((m : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) := by
        have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (N : ℝ≥0∞) (N : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
        congr 1
        simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
        rw [min_eq_right (min_le_right t N), ENNReal.div_eq_inv_mul]
        ring
  rw [hreal_sum]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hD1 : (Fintype.card Digest : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  dsimp only [m, pHit, qMiss]
  ennreal_to_real

private theorem merkleIdealGame_merkleKeyPrefixEve_prob {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true).toReal =
      1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N := by
  have hfull : merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true =
      1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ min t N := by
    rw [merkleIdealGame_eq_of_keyOnly hle _
      (fun hKey k => PMF.pure (decide (∃ i : Fin (min t N),
        hKey (Fin.castLE (min_le_right t N) i) = k)))
      fun H T k => eval_run_merkleKeyPrefixEve H T k, PMF.bind_comm]
    exact Cslib.Probability.PMF.bind_apply_of_forall _ fun kRand =>
      prob_prefix_hit_const_eq (min_le_right t N) kRand
  rw [hfull]
  have hD1 : (Fintype.card Digest : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  ennreal_to_real

/-- **Exact advantage identity for `merkleKeyPrefixEve`:** querying the first `min t N` key-oracle
entries achieves exact ROR distinguishing advantage `(min t N / N) * (1 - |Digest|⁻¹) ^ (min t N)`
against `merklePuzzles`. -/
theorem merklePuzzles_advantage_merkleKeyPrefixEve {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest)) =
      (((min t N : ℕ) : ℝ≥0) / (N : ℝ≥0)) *
        (1 - (Fintype.card Digest : ℝ≥0)⁻¹) ^ min t N := by
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, merkleRealGame_merkleKeyPrefixEve_prob hle,
    merkleIdealGame_merkleKeyPrefixEve_prob hle]
  have hdiff : (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) +
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N * (((min t N : ℕ) : ℝ) / (N : ℝ)) -
      (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) =
      (((min t N : ℕ) : ℝ) / (N : ℝ)) * (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N := by ring
  have hD1 : (Fintype.card Digest : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hD1_nn : (Fintype.card Digest : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hnn : 0 ≤ (((min t N : ℕ) : ℝ) / (N : ℝ)) *
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N :=
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hD1) _)
  rw [hdiff, abs_of_nonneg hnn]
  simp [NNReal.coe_sub hD1_nn]

private theorem bernoulli_inv_card_le (Digest : Type) [Fintype Digest] [Nonempty Digest] (m : ℕ) :
    1 - (m : ℝ) / Fintype.card Digest ≤ (1 - (Fintype.card Digest : ℝ)⁻¹) ^ m := by
  have hD1 : (Fintype.card Digest : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hb := one_add_mul_le_pow (a := -(Fintype.card Digest : ℝ)⁻¹) (by linarith [hD1]) m
  linarith [show (1 + -(Fintype.card Digest : ℝ)⁻¹) ^ m =
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ m by ring_nf,
    show 1 + (m : ℝ) * -(Fintype.card Digest : ℝ)⁻¹ =
      1 - (m : ℝ) / Fintype.card Digest by ring]

private theorem advantage_merkleKeyPrefixEve_ge_linear {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] (t k : ℕ)
    (hk : 0 < k) (hkD : k * min t N ≤ Fintype.card Digest) :
    (((min t N : ℕ) : ℝ≥0) / (N : ℝ≥0)) * (1 - (k : ℝ≥0)⁻¹) ≤
      Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest)) := by
  rw [merklePuzzles_advantage_merkleKeyPrefixEve hle, ← NNReal.coe_le_coe]
  have hDpos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hD1_nn : (Fintype.card Digest : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hk1_nn : (k : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hkd : ((min t N : ℕ) : ℝ) / Fintype.card Digest ≤ (k : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hDpos hkpos]
    exact_mod_cast (by linarith [hkD] : min t N * k ≤ 1 * Fintype.card Digest)
  have hber : 1 - (k : ℝ)⁻¹ ≤ (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N := by
    linarith [bernoulli_inv_card_le Digest (min t N)]
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_sub hk1_nn, NNReal.coe_sub hD1_nn, NNReal.coe_one, NNReal.coe_inv]
  exact mul_le_mul_of_nonneg_left hber (by positivity)

/-- **Sharpness of `merklePuzzles_eav_ror_le`:** for every `t ≤ N` with `2 * t ≤ |Digest|`,
`merkleKeyPrefixEve` achieves distinguishing advantage at least `t / (2 * N)`, matching the
`t / N` upper bound up to a constant factor of `2`. -/
theorem merklePuzzles_eav_ror_sharp {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (htN : t ≤ N) (htD : 2 * t ≤ Fintype.card Digest) :
    (t : ℝ≥0) / (2 * (N : ℝ≥0)) ≤
      Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest)) := by
  have h := advantage_merkleKeyPrefixEve_ge_linear hle t 2 (by decide)
    (by simpa [min_eq_left htN] using htD)
  simpa only [min_eq_left htN, div_eq_mul_inv, Nat.cast_ofNat,
    show (1 - (2 : ℝ≥0)⁻¹) = (2 : ℝ≥0)⁻¹ from tsub_eq_of_eq_add (by norm_num),
    mul_inv, mul_assoc, mul_comm (2 : ℝ≥0)⁻¹] using h

/-- **Full-table key-read break:** when `16 * N ≤ |Digest|`, reading all `N` key-oracle entries
with `merkleKeyPrefixEve N q N Digest` achieves distinguishing advantage at least `15 / 16`. -/
theorem merklePuzzles_fullRead_advantage_ge {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * N ≤ Fintype.card Digest) :
    (15 : ℝ≥0) / 16 ≤
      Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q N Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q N Digest)) := by
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le (NeZero.pos q) hle).ne'
  have h := advantage_merkleKeyPrefixEve_ge_linear hle N 16 (by decide)
    (by simpa [min_self] using hdig)
  simpa only [min_self, div_self hN0, one_mul, Nat.cast_ofNat,
    show (1 - (16 : ℝ≥0)⁻¹) = (15 : ℝ≥0) / 16 from tsub_eq_of_eq_add (by norm_num)] using h

/-- Concrete `Game.IndistinguishableWithin.not_of_lt` refutation: any claimed concrete error
bound strictly smaller than `merkleKeyPrefixEve`'s exact advantage fails `WithinMerkleQueries`
indistinguishability. -/
theorem not_merklePuzzles_eav_ror_within_of_lt (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (Digest : ℕ → Type) [∀ n, Fintype (Digest n)]
    [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {ε : ℕ → ℕ → ℝ≥0} (n t : ℕ)
    (hlt : ε n t < (((min t (N n) : ℕ) : ℝ≥0) / (N n : ℝ≥0)) *
      (1 - (Fintype.card (Digest n) : ℝ≥0)⁻¹) ^ min t (N n)) :
    ¬ Game.IndistinguishableWithin
        (fun eve k => merkleRealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (fun eve k => merkleIdealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (WithinMerkleQueries N q Digest) ε :=
  Game.IndistinguishableWithin.not_of_lt n t
    (fun k => merkleKeyPrefixEve (N k) (q k) t (Digest k))
    (withinMerkleQueries_merkleKeyPrefixEve N q (fun _ => t) Digest n)
    (hlt.trans_eq (merklePuzzles_advantage_merkleKeyPrefixEve (hle n)).symm)

/-- Concrete refutation of ROR security at `q n ^ 2` queries: whenever `N n ≤ q n ^ 2` and
`16 * N n ≤ |Digest n|` at some `n`, no bound `ε` with `ε n (q n ^ 2) < 15 / 16` can hold under
`WithinMerkleQueries`. -/
theorem not_merklePuzzles_eav_ror_quad_break (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (Digest : ℕ → Type) [∀ n, Fintype (Digest n)]
    [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {ε : ℕ → ℕ → ℝ≥0} (n : ℕ) (hsq : N n ≤ q n ^ 2)
    (hdig : 16 * N n ≤ Fintype.card (Digest n)) (hlt : ε n (q n ^ 2) < 15 / 16) :
    ¬ Game.IndistinguishableWithin
        (fun eve k => merkleRealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (fun eve k => merkleIdealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (WithinMerkleQueries N q Digest) ε := by
  refine not_merklePuzzles_eav_ror_within_of_lt N q hle Digest n (q n ^ 2) ?_
  have hN0 : (N n : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le (NeZero.pos (q n)) (hle n)).ne'
  have hfull := merklePuzzles_fullRead_advantage_ge (hle n) hdig
  rw [merklePuzzles_advantage_merkleKeyPrefixEve (hle n), min_self, div_self hN0, one_mul] at hfull
  simpa only [min_eq_right hsq, div_self hN0, one_mul] using lt_of_lt_of_le hlt hfull

end Cslib.Crypto.KeyExchange.RandomOracle
