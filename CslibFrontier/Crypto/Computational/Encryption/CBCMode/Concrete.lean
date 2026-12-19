/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete CPA security, query bounds, and separations for random-IV CBC mode

This module equips both the typed CBC experiments
(`CslibFrontier/Crypto/Computational/Encryption/CBCMode.lean`) and the word-level uniform
`BlockCipher.cbcEncrypt` cipher
(`CslibFrontier/Crypto/Computational/Encryption/CBCMode/Uniform.lean`) with query-only
`Game.IndistinguishableWithin` security bounds, `< 1` parameter-regime criteria, and original
concrete breaks and IV-collision lower bounds.

## Model and scope

* `CBCBlockWithin` bounds typed `BlockModeAdversary` block costs (`OracleComp.IsCostBounded
  (blockModeCost (ℓ n))`), and `CBCWithinQueries` bounds word-level query count and encoded request
  bit length `(Q, L)`.
* **Query-only bounds (not computational Theorem 5.4 or `(5.22)`):**
  `cbcCpaGame_prf_indistinguishableWithin`, `cbcCpaGame_prp_indistinguishableWithin`, and
  `BlockCipher.cbcEncrypt_indistinguishableWithin_queries` quantify over computationally unbounded
  query-bounded adversaries (`Game.WithinQueries`) and attach no polynomial-time certificate to
  the constructed reductions (`#4088`, `#5285`). Under `Game.WithinQueries`, short-key
  computational ciphers (`keyLen = blockLen = n`) cannot satisfy small `εPRP n q` for `q ≥ 2`,
  though information-theoretically `q`-query-secure families realize `< 1` regimes via
  `cbcConcreteError_lt_one_of_bounds`. Moreover, `cbcConcreteError` charges `Q * L` encoded request
  **bits** (not blocks), with `L / w` dividing encoded pair length by `w = E.blockLen n` (see
  `CslibFrontier/Crypto/Computational/Encryption/CBCMode/Uniform.lean`). Computational
  finite-control / runtime-bounded concrete CBC transfers remain open under `#4088` and `#5285`;
  asymptotic uniform strict oracle-PPT CPA security (`BlockCipher.PRP.indcpa_cbcEncrypt`) is proved
  in `CslibFrontier/Crypto/Computational/Encryption/CBCMode/Uniform.lean`.
* **Query-predicate limitations (`#5285`):** `CBCWithinQueries` and `Game.WithinQueries` leave
  running time, control-state count, work-tape count `k`, and encoded description size unbounded.
* **Original breaks and collision lower bounds:** `cbcTwoBlockIdBlockAdversary`,
  `cbcIVCollisionBlockAdversary`, `cbcIdBlockCipher`, `cbcTwoBlockIdWordAttack`, and
  `cbcTwoQueryCollisionAttack` are original non-vacuity and IV-collision witnesses rather than
  results from [BonehShoup2023]. `advantage_cbcCpaGame_ivCollision_eq` proves a linear-in-`q`
  first-query-anchor collision lower bound `1 - (1 - 2 ^ -(n + 1)) ^ q` (matching
  `4 * K.choose 2 / 2 ^ (n + 1)` up to factor `4` only at `q = 1, K = 2`, not the
  `Ω(q² / 2 ^ (n + 1))` birthday bound), and `inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack`
  proves the universal `2`-query `1`-block lower bound `2 ^ -(E.blockLen n)` at
  `(2, 3 * E.blockLen n + 1)` (sitting below `4 * (6 * w + 2).choose 2 / 2 ^ w`). Composing any of
  `advantage_cbcCpaGame_id_eq_one`, `advantage_cbcCpaGame_ivCollision_eq`,
  `advantage_cbcEncrypt_cbcIdBlockCipher_eq_one`, or
  `inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack` with
  `Game.IndistinguishableWithin.not_of_lt` yields direct `¬ Game.IndistinguishableWithin`
  refutations.

## Main definitions

* `Cslib.Crypto.CBCBlockWithin`, `Cslib.Crypto.CBCWithinQueries`: typed block-cost and word-level
  `(queries, bit-length)` resource predicates.
* `Cslib.Crypto.cbcCollisionError`, `Cslib.Crypto.cbcConcreteError`: concrete `(4 * choose K 2) /
  2 ^ w` collision term and combined PRP + collision error.
* `Cslib.Crypto.cbcTwoBlockIdBlockAdversary`, `Cslib.Crypto.cbcIVCollisionBlockAdversary`:
  typed `= 1` identity break and `1 - (1 - 2 ^ -(n + 1)) ^ q` universal permutation IV-collision
  distinguisher.
* `Cslib.Crypto.cbcIdBlockCipher`, `Cslib.Crypto.cbcTwoBlockIdWordAttack`,
  `Cslib.Crypto.cbcTwoQueryCollisionAttack`: word-level `= 1` identity break and universal `2`-query
  `2 ^ -(E.blockLen n)` IV-collision distinguisher (`IsOraclePPT`).

## Main results

* `Cslib.Crypto.cbcRandomFunction_indistinguishableWithin`,
  `Cslib.Crypto.cbcRandomPermutation_indistinguishableWithin`,
  `Cslib.Crypto.cbcCpaGame_prf_indistinguishableWithin`,
  `Cslib.Crypto.cbcCpaGame_prp_indistinguishableWithin`: concrete query-only typed CBC CPA bounds.
* `Cslib.Crypto.cbcConcreteError_lt_one_of_bounds`,
  `Cslib.Crypto.cbcCollisionError_le_two_mul_sq`: `< 1` regime criteria and `(5.22)` quadratic
  domination.
* `Cslib.Crypto.BlockCipher.cbcEncrypt_indistinguishableWithin_queries`:
  query-only `CBCWithinQueries` transfer.
* `Cslib.Crypto.advantage_cbcCpaGame_id_eq_one`,
  `Cslib.Crypto.advantage_cbcCpaGame_ivCollision_eq`,
  `Cslib.Crypto.advantage_cbcEncrypt_cbcIdBlockCipher_eq_one`,
  `Cslib.Crypto.inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack`: concrete non-vacuity and
  IV-collision lower bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.3 and equation (5.22) (printed pp. 194–199) for the underlying CBC collision bound
  and PRP reduction structure; all query-only `Game.IndistinguishableWithin` transfers, `< 1`
  criteria, breaks, and IV-collision lower bounds here are original.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Typed `BlockModeAdversary` concrete security bounds -/

/-- Block-cost resource predicate for typed CBC mode adversaries: at block length `n`, the
adversary's queries ask at most `K` blocks in total under cap `ℓ n`. -/
@[expose] def CBCBlockWithin (ℓ : ℕ → ℕ) (n K : ℕ)
    (adversary : (m : ℕ) → BlockModeAdversary m) : Prop :=
  OracleComp.IsCostBounded (blockModeCost (ℓ n)) (adversary n) K

/-- Concrete left-or-right CPA security of typed CBC mode with a uniform random block function
(`2 * K.choose 2 / 2 ^ n`). -/
theorem cbcRandomFunction_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun f : BitString n → BitString n => f) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun f : BitString n → BitString n => f) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_cbcCpaGame_randomFunction_le (ℓ n) hA

/-- Concrete left-or-right CPA security of typed CBC mode with a uniform random block permutation
(`4 * K.choose 2 / 2 ^ n`). -/
theorem cbcRandomPermutation_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_cbcCpaGame_randomPermutation_le (ℓ n) hA

/-- **Query-only** concrete keyed PRF-to-CBC reduction in `Game.IndistinguishableWithin`: any
`K`-query PRF bound `εPRF n K` (for computationally unbounded adversaries, with no running-time
certificate on the reduction) implies typed CBC CPA security with error
`2 * εPRF n K + 2 * K.choose 2 / 2 ^ n`. -/
theorem cbcCpaGame_prf_indistinguishableWithin {Key : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (F : (n : ℕ) → Key n → BitString n → BitString n) (ℓ : ℕ → ℕ) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRF.realExperiment (F n) R))
        (ProbComp.eval (PRF.idealExperiment R)) ≤ εPRF n K) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (F n) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (F n) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * εPRF n K + 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  have hle := advantage_cbcCpaGame_prf_le (F n) (ℓ n) hA
  have h0 := hPRF n K (cbcReduction (ℓ n) false (A n)) (isQueryBounded_cbcReduction (ℓ n) false hA)
  have h1 := hPRF n K (cbcReduction (ℓ n) true (A n)) (isQueryBounded_cbcReduction (ℓ n) true hA)
  simp only [PRF.advantage] at hle
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-- **Query-only** concrete keyed PRP-to-CBC reduction in `Game.IndistinguishableWithin`: any
`K`-query PRP bound `εPRP n K` (for computationally unbounded adversaries, with no running-time
certificate on the reduction) implies typed CBC CPA security with error
`2 * εPRP n K + 4 * K.choose 2 / 2 ^ n`. -/
theorem cbcCpaGame_prp_indistinguishableWithin {Key : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (E : (n : ℕ) → Key n → Equiv.Perm (BitString n)) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRP.realExperiment (E n) R))
        (ProbComp.eval (PRP.idealExperiment R)) ≤ εPRP n K) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun k => ⇑(E n k)) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun k => ⇑(E n k)) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * εPRP n K + 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  have hle := advantage_cbcCpaGame_le (E n) (ℓ n) hA
  have h0 := hPRP n K (cbcReduction (ℓ n) false (A n)) (isQueryBounded_cbcReduction (ℓ n) false hA)
  have h1 := hPRP n K (cbcReduction (ℓ n) true (A n)) (isQueryBounded_cbcReduction (ℓ n) true hA)
  simp only [PRP.advantage] at hle
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-! ### 2. Concrete `< 1` parameter regimes and `(5.22)` upper bound -/

/-- Concrete CBC birthday/PRP-switching collision error `4 * K.choose 2 / 2 ^ w` (`ℝ≥0`). -/
@[expose] noncomputable def cbcCollisionError (K w : ℕ) : ℝ≥0 :=
  4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ w)

/-- Combined concrete CBC CPA error bound `2 * εPRP + 4 * ((Q * L).choose 2) / 2 ^ w`. -/
@[expose] noncomputable def cbcConcreteError (εPRP : ℝ≥0) (Q L w : ℕ) : ℝ≥0 :=
  2 * εPRP + cbcCollisionError (Q * L) w

/-- Quadratic domination toward [BonehShoup2023], (5.22):
`cbcCollisionError K w ≤ 2 * (K ^ 2 / 2 ^ w)` since `2 * K.choose 2 ≤ K ^ 2`. -/
theorem cbcCollisionError_le_two_mul_sq (K w : ℕ) :
    cbcCollisionError K w ≤ 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ w) := by
  have hchoose : 2 * K.choose 2 ≤ K ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    nlinarith [Nat.sub_le K 1]
  rw [cbcCollisionError, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg zero_le _)
  exact_mod_cast (by omega : 4 * K.choose 2 ≤ 2 * K ^ 2)

/-- Sufficient `< 1` condition for `cbcConcreteError`: `εPRP < 1 / 4` and `8 * (Q * L).choose 2 <
2 ^ w` imply `cbcConcreteError εPRP Q L w < 1`. -/
theorem cbcConcreteError_lt_one_of_bounds {εPRP : ℝ≥0} {Q L w : ℕ}
    (hε : εPRP < 1 / 4) (hcol : 8 * (Q * L).choose 2 < 2 ^ w) :
    cbcConcreteError εPRP Q L w < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ w := pow_pos (by norm_num) w
  have h2 : (cbcCollisionError (Q * L) w : ℝ) < 1 / 2 := by
    rw [cbcCollisionError, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_ofNat, NNReal.coe_natCast, mul_div_assoc', div_lt_iff₀ hpos]
    have hlt : (4 * (Q * L).choose 2 : ℝ) * 2 < (2 : ℝ) ^ w := by
      exact_mod_cast (by omega : 4 * (Q * L).choose 2 * 2 < 2 ^ w)
    linarith
  rw [cbcConcreteError, ← NNReal.coe_lt_coe]
  push_cast
  cast_linarith

/-! ### 3. Word-level resource predicate and query-bounded transfer -/

/-- Word-level `(Q, L)` resource bound for CBC CPA adversaries: at parameter `n`, `(adversary n [])`
makes at most `r.1` encryption-oracle queries and every request word has encoded length at most
`r.2` bits. -/
@[expose] def CBCWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun req => req.2.length ≤ r.2

/-- **Word-level query-only concrete CBC CPA security** (counterpart to `advantage_cbcEncrypt_le`,
not computational Theorem 5.4 or `(5.22)`): if `E` satisfies a `q`-query PRP bound `εPRP n q` under
`Game.WithinQueries` (computationally unbounded adversaries), every `(Q, L)`-bounded CPA adversary
has advantage against `E.cbcEncrypt` at most
`2 * εPRP n (Q * (L / E.blockLen n)) + 4 * ((Q * L).choose 2) / 2 ^ E.blockLen n`. Short-key
computational ciphers cannot satisfy small `εPRP` for `q ≥ 2` under `Game.WithinQueries`, and
`cbcConcreteError` charges `Q * L` encoded request bits rather than block count. -/
theorem BlockCipher.cbcEncrypt_indistinguishableWithin_queries (E : BlockCipher)
    {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.prpRealGame A n))
      (fun A n => ProbComp.eval (prpIdealGame E.blockLen A n))
      Game.WithinQueries εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A false n))
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A true n))
      CBCWithinQueries
      (fun n r => cbcConcreteError (εPRP n (r.1 * (r.2 / E.blockLen n))) r.1 r.2
        (E.blockLen n)) := by
  intro n r adversary ⟨hQ, hL⟩
  have hle := E.advantage_cbcEncrypt_le adversary hQ hL
  have h0 := hPRP n (r.1 * (r.2 / E.blockLen n)) (E.cbcToPrpDistinguisher adversary false)
    (E.isQueryBounded_cbcToPrpDistinguisher adversary false hQ hL)
  have h1 := hPRP n (r.1 * (r.2 / E.blockLen n)) (E.cbcToPrpDistinguisher adversary true)
    (E.isQueryBounded_cbcToPrpDistinguisher adversary true hQ hL)
  dsimp only
  rw [cbcConcreteError, cbcCollisionError, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-! ### 4. Original concrete breaks, IV-collision lower bounds, and non-vacuity -/

private theorem allOnes_ne_zero (n : ℕ) : (fun _ : Fin (n + 1) => true) ≠ 0 := fun h =>
  Bool.false_ne_true (congrFun h 0).symm

/-- Original typed `2`-block CPA adversary breaking identity-function CBC mode (`f = id`) with
advantage `1`: queries `([0, 0], [0, fun _ => true])` and tests ciphertext-block equality. -/
def cbcTwoBlockIdBlockAdversary : (n : ℕ) → BlockModeAdversary n
  | 0 => pure false
  | n + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0, 0], [0, fun _ => true])
    return match ans.2 with | [c₁, c₂] => decide (c₁ = c₂) | _ => false

/-- `cbcTwoBlockIdBlockAdversary (n + 1)` asks `2` blocks (`CBCBlockWithin (fun _ => 2) (n + 1) 2`).
-/
theorem isCostBounded_cbcTwoBlockIdBlockAdversary (n : ℕ) :
    CBCBlockWithin (fun _ => 2) (n + 1) 2 cbcTwoBlockIdBlockAdversary := by
  dsimp only [CBCBlockWithin, cbcTwoBlockIdBlockAdversary]
  refine (ProbOracleComp.isCostBounded_query_bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [blockModeBlocks]

/-- Against the identity block function, `cbcTwoBlockIdBlockAdversary (n + 1)` has CPA advantage
exactly `1`. -/
theorem advantage_cbcCpaGame_id_eq_one (n : ℕ) :
    Game.advantage
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 false
        (cbcTwoBlockIdBlockAdversary (n + 1)))
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 true
        (cbcTwoBlockIdBlockAdversary (n + 1))) = 1 := by
  have hbit (b : Bool) :
      cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 b
        (cbcTwoBlockIdBlockAdversary (n + 1)) = PMF.pure (!b) := by
    rw [cbcCpaGame, blockModeCpaExperiment]
    simp only [cbcTwoBlockIdBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    cases b <;> simp [allOnes_ne_zero]
  rw [hbit false, hbit true]
  simp [Game.succProbability]

private def cbcIVCollisionLoop (n : ℕ) (iv₀ c₀ : BitString (n + 1)) :
    ℕ → BlockModeAdversary (n + 1)
  | 0 => pure false
  | q + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0], [fun _ => true])
    if ans.1 == iv₀ && ans.2 == [c₀] then pure true else cbcIVCollisionLoop n iv₀ c₀ q

/-- Original typed universal `(1 + q)`-query IV-collision distinguisher against CBC mode: records
`(iv₀, c₀)` on `([0], [0])` and compares against `q` subsequent queries `([0], [fun _ => true])`.
-/
def cbcIVCollisionBlockAdversary (q : ℕ) : (n : ℕ) → BlockModeAdversary n
  | 0 => pure false
  | n + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0], [0])
    match ans.2 with
    | [c₀] => cbcIVCollisionLoop n ans.1 c₀ q
    | _ => pure false

/-- `cbcIVCollisionBlockAdversary q (n + 1)` asks at most `1 + q` blocks under block cap `1`. -/
theorem isCostBounded_cbcIVCollisionBlockAdversary (q n : ℕ) :
    CBCBlockWithin (fun _ => 1) (n + 1) (1 + q) (cbcIVCollisionBlockAdversary q) := by
  have hloop (iv₀ c₀ : BitString (n + 1)) (k : ℕ) :
      OracleComp.IsCostBounded (blockModeCost 1) (cbcIVCollisionLoop n iv₀ c₀ k) k := by
    induction k with
    | zero => exact OracleComp.IsCostBounded.pure false 0
    | succ k ih =>
      dsimp only [cbcIVCollisionLoop]
      refine (ProbOracleComp.isCostBounded_query_bind (n := k) fun ans => ?_).mono ?_
      · split_ifs
        · exact OracleComp.IsCostBounded.pure true k
        · exact ih
      · simp [blockModeBlocks]
  dsimp only [CBCBlockWithin, cbcIVCollisionBlockAdversary]
  refine (ProbOracleComp.isCostBounded_query_bind (n := q) fun ans => ?_).mono ?_
  · cases ans.2 with
    | nil => exact OracleComp.IsCostBounded.pure false q
    | cons c₀ tl =>
      cases tl with
      | nil => exact hloop ans.1 c₀ q
      | cons _ _ => exact OracleComp.IsCostBounded.pure false q
  · simp [blockModeBlocks]

private theorem eval_cbcIVCollisionLoop_true {n : ℕ} {f : BitString (n + 1) → BitString (n + 1)}
    (hinj : Function.Injective f) (iv₀ : BitString (n + 1)) (q : ℕ) :
    ProbComp.eval ((cbcIVCollisionLoop n iv₀ (f iv₀) q).run
      (blockModeOracle (cbcEncryptBlocks f) 1 true)) = PMF.pure false := by
  induction q with
  | zero => simp [cbcIVCollisionLoop]
  | succ q ih =>
    simp only [cbcIVCollisionLoop, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, show blockModeSelect (n := n + 1) 1 true ([0], [fun _ => true]) =
        [fun _ => true] by simp [blockModeSelect], cbcEncryptBlocks, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ => ?_
    by_cases heq : iv = iv₀
    · have hne : f (iv₀ + fun _ => true) ≠ f iv₀ := fun hf =>
        allOnes_ne_zero n (by simpa [BitString.add_self] using congrArg (iv₀ + ·) (hinj hf))
      simp only [heq, beq_self_eq_true, Bool.true_and, beq_iff_eq, List.cons.injEq, eq_self,
        and_true, hne, ↓reduceIte, ih]
    · simp only [beq_false_of_ne heq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

private theorem eval_cbcIVCollisionLoop_false_apply_false {n : ℕ}
    (f : BitString (n + 1) → BitString (n + 1)) (iv₀ : BitString (n + 1)) (q : ℕ) :
    (ProbComp.eval ((cbcIVCollisionLoop n iv₀ (f iv₀) q).run
      (blockModeOracle (cbcEncryptBlocks f) 1 false))) false =
      (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞) := by
  induction q with
  | zero => simp [cbcIVCollisionLoop]
  | succ q ih =>
    have hsel : blockModeSelect (n := n + 1) 1 false ([0], [fun _ => true]) = [0] := by
      simp [blockModeSelect]
    let p : ℝ≥0∞ := (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞)
    let u : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (n + 1))⁻¹
    have hterm : ∀ iv : BitString (n + 1),
        u * ((if (iv == iv₀ && ([f iv] == [f iv₀])) = true then pure true
            else cbcIVCollisionLoop n iv₀ (f iv₀) q).run
              (blockModeOracle (cbcEncryptBlocks f) 1 false)).eval false =
        if iv ≠ iv₀ then u * p else 0 := fun iv => by
      by_cases heq : iv = iv₀ <;> simp [heq, ih, u, p, ProbOracleComp.run_pure]
    have hne : (2 : ℝ≥0∞) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [cbcIVCollisionLoop, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_apply, PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [tsum_congr hterm, tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, BitString.card, nsmul_eq_mul, ← mul_assoc,
      ENNReal.natCast_sub (2 ^ (n + 1)) 1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hne),
      ENNReal.mul_inv_cancel hne (by finiteness), one_mul]
    have h1u : 1 - u = (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
      simp [u, ENNReal.coe_sub, ENNReal.coe_inv (pow_ne_zero (n + 1) two_ne_zero)]
    rw [h1u]
    dsimp only [p]
    rw [← ENNReal.coe_mul, mul_comm, ← pow_succ]

/-- **Original typed IV-collision lower bound** (`1 - (1 - 2 ^ -(n + 1)) ^ q`): against any keyed
permutation `E : Key → Equiv.Perm (BitString (n + 1))`, `cbcIVCollisionBlockAdversary q (n + 1)`
outputs `true` with probability `0` under `bit = true` and `1 - (1 - 2 ^ -(n + 1)) ^ q` under
`bit = false` (linear in `q`, matching `4 * K.choose 2 / 2 ^ (n + 1)` up to factor `4` at
`q = 1, K = 2`, rather than the quadratic birthday bound). -/
theorem advantage_cbcCpaGame_ivCollision_eq {Key : Type} [Fintype Key] [Nonempty Key] {n : ℕ}
    (E : Key → Equiv.Perm (BitString (n + 1))) (q : ℕ) :
    Game.advantage
      (cbcCpaGame (fun k => ⇑(E k)) 1 false (cbcIVCollisionBlockAdversary q (n + 1)))
      (cbcCpaGame (fun k => ⇑(E k)) 1 true (cbcIVCollisionBlockAdversary q (n + 1))) =
      1 - (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q := by
  have hsel (b : Bool) : blockModeSelect (n := n + 1) 1 b ([0], [0]) = [0] := by
    simp [blockModeSelect]
  have h1 : cbcCpaGame (fun k => ⇑(E k)) 1 true (cbcIVCollisionBlockAdversary q (n + 1)) =
      PMF.pure false := by
    rw [cbcCpaGame, blockModeCpaExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
    simp only [cbcIVCollisionBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel true, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ =>
      eval_cbcIVCollisionLoop_true (E k).injective iv q
  have h0f : (cbcCpaGame (fun k => ⇑(E k)) 1 false
      (cbcIVCollisionBlockAdversary q (n + 1))) false =
      (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞) := by
    rw [cbcCpaGame, blockModeCpaExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_of_forall _ fun k => ?_
    simp only [cbcIVCollisionBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel false, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact Probability.PMF.bind_apply_of_forall _ fun iv =>
      eval_cbcIVCollisionLoop_false_apply_false (fun x => E k x) iv q
  rw [h1, Game.advantage_pure_false,
    eq_tsub_of_add_eq (Game.succProbability_add_failProbability _),
    Game.failProbability, h0f, ENNReal.toNNReal_coe]

/-- The identity `BlockCipher` (`keyLen = id`, `blockLen = id`, `encrypt _ _ x = x`,
`decrypt _ _ y = y`), used to witness `= 1` word-level non-vacuity of the `PRP` hypothesis. -/
@[expose] def cbcIdBlockCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  encrypt _ _ x := x
  decrypt _ _ y := y
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ _ hx := hx
  length_decrypt _ _ _ _ hy := hy
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

/-- Original word-level `1`-query, `2`-block CPA distinguisher against `cbcIdBlockCipher`:
queries `(0^{2n}, 0^n ++ 1^n)` and tests whether the two ciphertext blocks after the IV match. -/
def cbcTwoBlockIdWordAttack : OracleDistinguisher :=
  fun n _ =>
    (fun reply => (reply.drop n).take n == reply.drop (2 * n)) <$>
      (List.take (3 * n) <$> ProbOracleComp.query
        ((), encProd encBits encBits
          (List.replicate (2 * n) false,
           List.replicate n false ++ List.replicate n true)))

/-- `cbcTwoBlockIdWordAttack` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_cbcTwoBlockIdWordAttack : IsOraclePPT encBool cbcTwoBlockIdWordAttack := by
  unfold cbcTwoBlockIdWordAttack
  realize_ppt

private theorem encProd_twoBlock_length (n : ℕ) :
    (encProd encBits encBits
      (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true)).length =
      6 * n + 1 := by
  enc_len [List.length_replicate]

/-- `cbcTwoBlockIdWordAttack` satisfies `CBCWithinQueries n (1, 6 * n + 1)`. -/
theorem cbcWithinQueries_twoBlockIdWordAttack (n : ℕ) :
    CBCWithinQueries n (1, 6 * n + 1) cbcTwoBlockIdWordAttack := by
  refine ⟨?_, ?_⟩
  · unfold cbcTwoBlockIdWordAttack ProbOracleComp.IsQueryBounded
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · unfold cbcTwoBlockIdWordAttack ProbOracleComp.QueriesSatisfy
    rw [OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [encProd_twoBlock_length])

private theorem cbcWordBody_id_twoBlocks {n : ℕ} (hn : 0 < n) (k : List Bool)
    {iv m₁ m₂ : List Bool} (hiv : iv.length = n) (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) :
    cbcWordBody (fun _ x => x) n k iv (m₁ ++ m₂) =
      List.zipWith xor iv m₁ ++ List.zipWith xor (List.zipWith xor iv m₁) m₂ := by
  have h1 : BitString.listRows 1 n m₂ = [m₂] := by
    simpa [BitString.listRows] using BitString.listRows_succ_append 0 n hm₂ []
  have hdiv : (m₁ ++ m₂).length / n = 2 := by
    simp [hm₁, hm₂, ← Nat.two_mul, Nat.mul_div_cancel 2 hn]
  have h2 : BitString.listRows ((m₁ ++ m₂).length / n) n (m₁ ++ m₂) = [m₁, m₂] := by
    rw [hdiv, BitString.listRows_succ_append 1 n hm₁ m₂, h1]
  unfold cbcWordBody
  rw [h2]
  have l1 : (List.zipWith xor iv m₁).length = n := by simp [hiv, hm₁]
  have l2 : (List.zipWith xor (List.zipWith xor iv m₁) m₂).length = n := by simp [l1, hm₂]
  simp only [List.foldl_cons, List.foldl_nil, List.take_of_length_le l1.le,
    List.take_of_length_le l2.le, List.nil_append]

/-- Against `cbcIdBlockCipher`, `cbcTwoBlockIdWordAttack` achieves CPA advantage exactly `1` at
every `n + 1 ≥ 1`. -/
theorem advantage_cbcEncrypt_cbcIdBlockCipher_eq_one (n : ℕ) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
        (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
        cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack false (n + 1)))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
        (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
        cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack true (n + 1))) = 1 := by
  let w := n + 1
  have hval : blockPairValid w (List.replicate (2 * w) false)
      (List.replicate w false ++ List.replicate w true) = true := by
    simp [blockPairValid, Nat.two_mul, Nat.add_mod_right]
  have hbit (b : Bool) : ProbComp.eval (symmetricCPAGameOn
      (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
      (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
      cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack b w) = PMF.pure (!b) := by
    simp only [symmetricCPAGameOn, cbcIdBlockCipher, cbcTwoBlockIdWordAttack,
      id_eq, symmetricCPAReplyOn_encProd, hval, ↓reduceIte, ProbOracleComp.run_map,
      ProbOracleComp.run_query, BlockCipher.cbcEncrypt, ivModeEncrypt, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList, Function.comp_def,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
    have hivLen : iv.length = w := BitString.length_of_mem_support_uniformList hiv
    have hif : (if b = true then List.replicate w false ++ List.replicate w true
        else List.replicate (2 * w) false) = List.replicate w false ++ List.replicate w b := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.two_mul, List.replicate_add]
      · rfl
    have hzf : List.zipWith xor iv (List.replicate w false) = iv := by
      simpa only [hivLen] using BitString.zipWith_xor_replicate_false_right iv
    let c2 := List.zipWith xor iv (List.replicate w b)
    have hc2 : c2.length = w := by simp [c2, hivLen]
    have hbody : cbcWordBody (fun _ x => x) w k iv
        (List.replicate w false ++ List.replicate w b) = iv ++ c2 := by
      rw [cbcWordBody_id_twoBlocks (Nat.succ_pos n) k hivLen List.length_replicate
        List.length_replicate, hzf]
    rw [hif, hbody]
    have ht3 : (iv ++ (iv ++ c2)).take (3 * w) = iv ++ (iv ++ c2) :=
      List.take_of_length_le (by simp [hivLen, hc2]; omega)
    have hd1 : ((iv ++ (iv ++ c2)).drop w).take w = iv := by
      rw [← hivLen, List.drop_left, List.take_left]
    have hd2 : (iv ++ (iv ++ c2)).drop (2 * w) = c2 := by
      rw [Nat.two_mul, ← List.drop_drop, ← hivLen, List.drop_left, List.drop_left]
    rw [ht3, hd1, hd2]
    cases b
    · simp [c2, hzf]
    · have hivne : iv ≠ [] := List.ne_nil_of_length_pos (hivLen ▸ Nat.succ_pos n)
      have hne : iv ≠ c2 := by
        simpa only [c2, hivLen] using (BitString.zipWith_xor_replicate_true_ne_right iv hivne).symm
      simp [beq_false_of_ne hne]
  rw [hbit false, hbit true]
  simp [Game.succProbability]

/-- Original word-level `2`-query `1`-block CBC collision distinguisher for an arbitrary
`BlockCipher E`: queries `(0^w, 0^w)` and `(0^w, 1^w)` (`w = E.blockLen n`) and checks reply
equality. -/
def cbcTwoQueryCollisionAttack (E : BlockCipher) : OracleDistinguisher :=
  fun n _ =>
    let w := E.blockLen n
    let m0 := List.replicate w false
    let m1 := List.replicate w true
    do
      let r₁ ← List.take (2 * w) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m0))
      let r₂ ← List.take (2 * w) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
      return decide (r₁ = r₂)

/-- `cbcTwoQueryCollisionAttack E` is uniform strict oracle PPT for every `BlockCipher E`. -/
theorem isOraclePPT_cbcTwoQueryCollisionAttack (E : BlockCipher) :
    IsOraclePPT encBool (cbcTwoQueryCollisionAttack E) := by
  unfold cbcTwoQueryCollisionAttack
  realize_ppt

/-- Request length bound of `cbcTwoQueryCollisionAttack E`:
`CBCWithinQueries n (2, 3 * E.blockLen n + 1)`. -/
theorem cbcWithinQueries_twoQueryCollisionAttack (E : BlockCipher) (n : ℕ) :
    CBCWithinQueries n (2, 3 * E.blockLen n + 1) (cbcTwoQueryCollisionAttack E) := by
  have hl (b : Bool) : (encProd encBits encBits
      (List.replicate (E.blockLen n) false, List.replicate (E.blockLen n) b)).length =
      3 * E.blockLen n + 1 := by
    enc_len [List.length_replicate]
  refine ⟨?_, ?_⟩
  · unfold cbcTwoQueryCollisionAttack
    exact ProbOracleComp.isCostBounded_query_map_bind fun _ =>
      ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · unfold cbcTwoQueryCollisionAttack ProbOracleComp.QueriesSatisfy
    refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
      OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [hl false])
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [hl true])

private theorem cbcWordBody_oneBlock (encFamily : List Bool → List Bool → List Bool)
    {w : ℕ} (hw : 0 < w) {k iv m : List Bool} (hm : m.length = w) :
    cbcWordBody encFamily w k iv m = (encFamily k (List.zipWith xor iv m)).take w := by
  have hdiv : m.length / w = 1 := by rw [hm, Nat.div_self hw]
  have h1 : BitString.listRows 1 w m = [m] := by
    simpa [BitString.listRows] using BitString.listRows_succ_append 0 w hm []
  unfold cbcWordBody
  rw [hdiv, h1]
  simp

private theorem blockPairValid_replicate (w : ℕ) (b : Bool) :
    blockPairValid w (List.replicate w false) (List.replicate w b) = true := by
  simp [blockPairValid]

private theorem eval_cbcTwoQueryCollisionAttack_true (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) :
    ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) true n) = PMF.pure false := by
  let w := E.blockLen n
  simp only [symmetricCPAGameOn, cbcTwoQueryCollisionAttack, symmetricCPAReplyOn_encProd,
    blockPairValid_replicate, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, BlockCipher.cbcEncrypt, ivModeEncrypt,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv1 hiv1 =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv2 hiv2 => ?_
  have hkLen : k.length = E.keyLen n := BitString.length_of_mem_support_uniformList hk
  have hl1 : iv1.length = w := BitString.length_of_mem_support_uniformList hiv1
  have hl2 : iv2.length = w := BitString.length_of_mem_support_uniformList hiv2
  have hzf : List.zipWith xor iv1 (List.replicate w false) = iv1 := by
    simpa only [hl1] using BitString.zipWith_xor_replicate_false_right iv1
  have hx1 : (List.zipWith xor iv2 (List.replicate w true)).length = w := by simp [hl2]
  have he1 : (E.encrypt n k iv1).length = w := E.length_encrypt n k iv1 hkLen hl1
  have he2 : (E.encrypt n k (List.zipWith xor iv2 (List.replicate w true))).length = w :=
    E.length_encrypt n k _ hkLen hx1
  rw [cbcWordBody_oneBlock _ hw List.length_replicate, hzf, List.take_of_length_le he1.le,
    List.take_of_length_le (by simp [hl1, he1]; omega),
    cbcWordBody_oneBlock _ hw List.length_replicate, List.take_of_length_le he2.le,
    List.take_of_length_le (by simp [hl2, he2]; omega)]
  have hne : iv1 ++ E.encrypt n k iv1 ≠
      iv2 ++ E.encrypt n k (List.zipWith xor iv2 (List.replicate w true)) := by
    intro heq
    obtain ⟨hiv_eq, he_eq⟩ := List.append_inj heq (hl1.trans hl2.symm)
    have hdec := congrArg (E.decrypt n k) he_eq
    rw [E.decrypt_encrypt n k iv1 hkLen hl1, E.decrypt_encrypt n k _ hkLen hx1, hiv_eq] at hdec
    exact (BitString.zipWith_xor_replicate_true_ne_right iv2
      (List.ne_nil_of_length_pos (hl2 ▸ hw))).symm (by simpa only [hl2] using hdec)
  simp [hne]

/-- **Original universal word-level `2`-query CBC IV-collision lower bound**: for every `BlockCipher
E` and every `n` with `0 < E.blockLen n`, `cbcTwoQueryCollisionAttack E` achieves CPA advantage at
least `((2 : ℝ≥0) ^ E.blockLen n)⁻¹` at `(2, 3 * E.blockLen n + 1)` (sitting below the
query-only upper bound `4 * (6 * w + 2).choose 2 / 2 ^ w`). -/
theorem inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) :
    ((2 : ℝ≥0) ^ E.blockLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m))
          E.cbcEncrypt (cbcTwoQueryCollisionAttack E) false n))
        (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m))
          E.cbcEncrypt (cbcTwoQueryCollisionAttack E) true n)) := by
  let w := E.blockLen n
  have hfalse : ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) false n) =
      (BitString.uniformList (E.keyLen n)).bind fun k =>
        (BitString.uniformList w).bind fun iv1 =>
          (BitString.uniformList w).bind fun iv2 =>
            PMF.pure (decide (
              (iv1 ++ (cbcWordBody (E.encrypt n) w k iv1 (List.replicate w false))).take (2 * w) =
              (iv2 ++ (cbcWordBody (E.encrypt n) w k iv2
                (List.replicate w false))).take (2 * w))) := by
    dsimp only [w]
    simp only [symmetricCPAGameOn, cbcTwoQueryCollisionAttack, symmetricCPAReplyOn_encProd,
      blockPairValid_replicate, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      BlockCipher.cbcEncrypt, ivModeEncrypt, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, BitString.eval_sampleList, Function.comp_def, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind]
  rw [eval_cbcTwoQueryCollisionAttack_true E hw, Game.advantage_pure_false, hfalse]
  refine Game.le_succProbability_bind_of_support _ _ fun k _ => ?_
  refine Game.le_succProbability_bind_of_support _ _ fun iv1 hiv1 => ?_
  have hl1 : iv1.length = w := BitString.length_of_mem_support_uniformList hiv1
  rw [← ENNReal.coe_le_coe, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ iv1)
  simp [w, BitString.uniformList_apply, hl1]

end Cslib.Crypto
