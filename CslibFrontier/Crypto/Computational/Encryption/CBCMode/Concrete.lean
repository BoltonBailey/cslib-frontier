/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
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
      (fun n K => 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := fun _ _ _ hA =>
  NNReal.coe_le_coe.mp <| by cast_linarith [advantage_cbcCpaGame_randomFunction_le (ℓ _) hA]

/-- Concrete left-or-right CPA security of typed CBC mode with a uniform random block permutation
(`4 * K.choose 2 / 2 ^ n`). -/
theorem cbcRandomPermutation_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := fun _ _ _ hA =>
  NNReal.coe_le_coe.mp <| by cast_linarith [advantage_cbcCpaGame_randomPermutation_le (ℓ _) hA]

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
      (fun n K => 2 * εPRF n K + 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := fun n K A hA =>
  NNReal.coe_le_coe.mp <| by
    have hle := advantage_cbcCpaGame_prf_le (F n) (ℓ n) hA
    dsimp only [PRF.advantage] at hle
    cast_linarith [hle, hPRF n K _ (isQueryBounded_cbcReduction (ℓ n) false hA),
      hPRF n K _ (isQueryBounded_cbcReduction (ℓ n) true hA)]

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
      (fun n K => 2 * εPRP n K + 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := fun n K A hA =>
  NNReal.coe_le_coe.mp <| by
    have hle := advantage_cbcCpaGame_le (E n) (ℓ n) hA
    dsimp only [PRP.advantage] at hle
    cast_linarith [hle, hPRP n K _ (isQueryBounded_cbcReduction (ℓ n) false hA),
      hPRP n K _ (isQueryBounded_cbcReduction (ℓ n) true hA)]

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
  rw [cbcCollisionError, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg zero_le _)
  exact_mod_cast (by
    nlinarith [Nat.choose_two_right K ▸ Nat.mul_div_le (K * (K - 1)) 2,
      Nat.mul_le_mul_left K (Nat.sub_le K 1)] : 4 * K.choose 2 ≤ 2 * K ^ 2)

/-- Sufficient `< 1` condition for `cbcConcreteError`: `εPRP < 1 / 4` and `8 * (Q * L).choose 2 <
2 ^ w` imply `cbcConcreteError εPRP Q L w < 1`. -/
theorem cbcConcreteError_lt_one_of_bounds {εPRP : ℝ≥0} {Q L w : ℕ}
    (hε : εPRP < 1 / 4) (hcol : 8 * (Q * L).choose 2 < 2 ^ w) :
    cbcConcreteError εPRP Q L w < 1 := by
  have hcol' : cbcCollisionError (Q * L) w < 1 / 2 := by
    rw [cbcCollisionError, mul_div_assoc', div_lt_iff₀ (by positivity)]
    exact NNReal.coe_lt_coe.mp (by cast_linarith)
  exact NNReal.coe_lt_coe.mp (by simp only [cbcConcreteError]; cast_linarith)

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
        (E.blockLen n)) := fun n r adversary ⟨hQ, hL⟩ =>
  NNReal.coe_le_coe.mp <| by
    dsimp only [cbcConcreteError, cbcCollisionError]
    cast_linarith [E.advantage_cbcEncrypt_le adversary hQ hL,
      hPRP n _ _ (E.isQueryBounded_cbcToPrpDistinguisher adversary false hQ hL),
      hPRP n _ _ (E.isQueryBounded_cbcToPrpDistinguisher adversary true hQ hL)]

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
    CBCBlockWithin (fun _ => 2) (n + 1) 2 cbcTwoBlockIdBlockAdversary :=
  (ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono (by simp [blockModeBlocks])

/-- Against the identity block function, `cbcTwoBlockIdBlockAdversary (n + 1)` has CPA advantage
exactly `1`. -/
theorem advantage_cbcCpaGame_id_eq_one (n : ℕ) :
    Game.advantage
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 false
        (cbcTwoBlockIdBlockAdversary (n + 1)))
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 true
        (cbcTwoBlockIdBlockAdversary (n + 1))) = 1 := by
  have hbit (b : Bool) : cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 b
      (cbcTwoBlockIdBlockAdversary (n + 1)) = PMF.pure (!b) := by
    cases b <;> simp [cbcCpaGame, blockModeCpaExperiment, cbcTwoBlockIdBlockAdversary,
      blockModeOracle, blockModeSelect, runWith_norm, pmf_norm, allOnes_ne_zero, PMF.bind_const,
      Probability.PMF.map_eq_pure_iff]
  rw [hbit false, hbit true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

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
    | zero => exact .pure false 0
    | succ k ih =>
      refine (ProbOracleComp.isCostBounded_query_bind (n := k) fun _ => ?_).mono
        (by simp [blockModeBlocks])
      split_ifs <;> [exact .pure true k; exact ih]
  refine (ProbOracleComp.isCostBounded_query_bind (n := q) fun ans => ?_).mono
    (by simp [blockModeBlocks])
  rcases ans.2 with _ | ⟨c₀, _ | _⟩ <;>
    [exact .pure false q; exact hloop ans.1 c₀ q; exact .pure false q]

private theorem eval_cbcIVCollisionLoop_succ {n : ℕ}
    (f : BitString (n + 1) → BitString (n + 1)) (b : Bool) (iv₀ : BitString (n + 1)) (q : ℕ) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (fun r => ProbComp.eval (blockModeOracle (cbcEncryptBlocks f) 1 b r)))
      (cbcIVCollisionLoop n iv₀ (f iv₀) (q + 1)) =
    (PMF.uniformOfFintype (BitString (n + 1))).bind fun iv =>
      if iv = iv₀ ∧ f (iv + if b then (fun _ => true) else (0 : BitString (n + 1))) = f iv₀ then
        PMF.pure true
      else OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          (fun r => ProbComp.eval (blockModeOracle (cbcEncryptBlocks f) 1 b r)))
        (cbcIVCollisionLoop n iv₀ (f iv₀) q) := by
  rw [cbcIVCollisionLoop, OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query,
    blockModeOracle, show blockModeSelect (n := n + 1) 1 b ([0], [fun _ => true]) =
      [if b then (fun _ => true) else 0] by cases b <;> simp [blockModeSelect]]
  simp only [cbcEncryptBlocks, pmf_norm, ProbComp.eval_uniform, Bool.and_eq_true, beq_iff_eq,
    List.cons.injEq, and_true, apply_ite (OracleComp.evalWith _), runWith_norm]

private theorem eval_cbcIVCollisionLoop_true {n : ℕ} {f : BitString (n + 1) → BitString (n + 1)}
    (hinj : Function.Injective f) (iv₀ : BitString (n + 1)) (q : ℕ) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => ProbComp.eval (blockModeOracle (cbcEncryptBlocks f) 1 true q)))
      (cbcIVCollisionLoop n iv₀ (f iv₀) q) = PMF.pure false := by
  induction q with
  | zero => simp [cbcIVCollisionLoop, runWith_norm]
  | succ q ih =>
    rw [eval_cbcIVCollisionLoop_succ]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ => ?_
    have hne : f (iv₀ + fun _ => true) ≠ f iv₀ := fun hf =>
      allOnes_ne_zero n (by simpa [BitString.add_self] using congrArg (iv₀ + ·) (hinj hf))
    by_cases heq : iv = iv₀ <;> simp [heq, hne, ih]

private theorem eval_cbcIVCollisionLoop_false_apply_false {n : ℕ}
    (f : BitString (n + 1) → BitString (n + 1)) (iv₀ : BitString (n + 1)) (q : ℕ) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => ProbComp.eval (blockModeOracle (cbcEncryptBlocks f) 1 false q)))
      (cbcIVCollisionLoop n iv₀ (f iv₀) q) false =
      (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞) := by
  induction q with
  | zero => simp [cbcIVCollisionLoop, runWith_norm]
  | succ q ih =>
    rw [eval_cbcIVCollisionLoop_succ, PMF.bind_apply, tsum_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ iv₀),
      Finset.sum_eq_card_nsmul (b := ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
          (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞))
        fun iv hiv => by simp [Finset.ne_of_mem_erase hiv, ih, PMF.uniformOfFintype_apply]]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, and_self, PMF.pure_apply, mul_zero,
      zero_add, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card,
      nsmul_eq_mul]
    ennreal_to_nnreal
    rw [Nat.cast_tsub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← mul_assoc, tsub_mul, one_mul,
      mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_comm, ← pow_succ]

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
  have hgame (b : Bool) :
      cbcCpaGame (fun k => ⇑(E k)) 1 b (cbcIVCollisionBlockAdversary q (n + 1)) =
      (PMF.uniformOfFintype Key).bind fun k =>
        (PMF.uniformOfFintype (BitString (n + 1))).bind fun iv =>
          OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
            (fun q => ProbComp.eval (blockModeOracle (cbcEncryptBlocks (E k)) 1 b q)))
            (cbcIVCollisionLoop n iv (E k iv) q) := by
    simp only [cbcCpaGame, blockModeCpaExperiment, cbcIVCollisionBlockAdversary,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run_eq_evalWith,
      OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query]
    refine congrArg _ (funext fun k => ?_)
    rw [blockModeOracle, show blockModeSelect (n := n + 1) 1 b ([0], [0]) = [0] by
      simp [blockModeSelect]]
    simp only [cbcEncryptBlocks, add_zero, pmf_norm, ProbComp.eval_uniform]
  rw [hgame true,
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ =>
        eval_cbcIVCollisionLoop_true (E k).injective iv q,
    Game.advantage_pure_false, eq_tsub_of_add_eq (Game.succProbability_add_failProbability _),
    Game.failProbability, hgame false,
    Probability.PMF.bind_apply_of_forall _ fun k =>
      Probability.PMF.bind_apply_of_forall _ fun iv =>
        eval_cbcIVCollisionLoop_false_apply_false (E k) iv q,
    ENNReal.toNNReal_coe]

/-- The identity `BlockCipher` (`keyLen = id`, `blockLen = id`, `encrypt _ _ x = x`,
`decrypt _ _ y = y`), used to witness `= 1` word-level non-vacuity of the `PRP` hypothesis. -/
@[expose] def cbcIdBlockCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := by fun_prop
  blockLen_polyTime := by fun_prop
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

/-- `cbcTwoBlockIdWordAttack` satisfies `CBCWithinQueries n (1, 6 * n + 1)`. -/
theorem cbcWithinQueries_twoBlockIdWordAttack (n : ℕ) :
    CBCWithinQueries n (1, 6 * n + 1) cbcTwoBlockIdWordAttack := by
  simp only [CBCWithinQueries, cbcTwoBlockIdWordAttack, ProbOracleComp.IsQueryBounded,
    ProbOracleComp.QueriesSatisfy, OracleComp.isCostBounded_map_iff,
    OracleComp.queriesSatisfy_map_iff]
  exact ⟨ProbOracleComp.IsQueryBounded.query _,
    ProbOracleComp.QueriesSatisfy.query (by dsimp only; enc_len)⟩

private theorem cbcWordBody_id_twoBlocks {n : ℕ} (hn : 0 < n) (k : List Bool)
    {iv m₁ m₂ : List Bool} (hiv : iv.length = n) (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) :
    cbcWordBody (fun _ x => x) n k iv (m₁ ++ m₂) =
      List.zipWith xor iv m₁ ++ List.zipWith xor (List.zipWith xor iv m₁) m₂ := by
  have hdiv : (m₁ ++ m₂).length / n = 2 := by
    simp [hm₁, hm₂, ← Nat.two_mul, Nat.mul_div_cancel 2 hn]
  rw [cbcWordBody, hdiv, BitString.listRows_succ_append 1 n hm₁ m₂,
    show BitString.listRows 1 n m₂ = [m₂] by
      simpa [BitString.listRows] using BitString.listRows_succ_append 0 n hm₂ []]
  simp [List.take_of_length_le, hiv, hm₁, hm₂]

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
  have hbit (b : Bool) : ProbComp.eval (symmetricCPAGameOn
      (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
      (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
      cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack b (n + 1)) = PMF.pure (!b) := by
    simp only [symmetricCPAGameOn, cbcIdBlockCipher, cbcTwoBlockIdWordAttack, id_eq,
      symmetricCPAReplyOn_encProd, blockPairValid, List.length_append, List.length_replicate,
      Nat.two_mul, beq_self_eq_true, Nat.add_mod_right, Nat.mod_self, Bool.and_self, ↓reduceIte,
      BlockCipher.cbcEncrypt, ivModeEncrypt, BitString.eval_sampleList, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
    have hivLen := BitString.length_of_mem_support_uniformList hiv
    have hzf : List.zipWith xor iv (List.replicate (n + 1) false) = iv := by
      simpa only [hivLen] using BitString.zipWith_xor_replicate_false_right iv
    rw [show (if b = true then List.replicate (n + 1) false ++ List.replicate (n + 1) true
        else List.replicate (n + 1 + (n + 1)) false) =
        List.replicate (n + 1) false ++ List.replicate (n + 1) b by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_add],
      cbcWordBody_id_twoBlocks (Nat.succ_pos n) k hivLen List.length_replicate
        List.length_replicate, hzf,
      List.take_of_length_le (i := 3 * (n + 1)) (by simp [hivLen]; omega),
      ← hivLen, List.drop_left, List.take_left, ← List.drop_drop, List.drop_left, List.drop_left]
    cases b
    · simp [hzf]
    · simp only [Nat.succ_eq_add_one, ← hivLen, beq_false_of_ne
        (BitString.zipWith_xor_replicate_true_ne_right iv
          (List.ne_nil_of_length_pos (hivLen ▸ Nat.succ_pos n))).symm, Bool.not_true]
  rw [hbit false, hbit true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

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
  refine ⟨ProbOracleComp.isCostBounded_query_map_bind fun _ =>
    ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0, ?_⟩
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
    OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
  all_goals
    rw [OracleComp.queriesSatisfy_map_iff]
    exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; enc_len)

private theorem cbcWordBody_oneBlock (encFamily : List Bool → List Bool → List Bool)
    {w : ℕ} (hw : 0 < w) {k iv m : List Bool} (hm : m.length = w) :
    cbcWordBody encFamily w k iv m = (encFamily k (List.zipWith xor iv m)).take w := by
  rw [cbcWordBody, hm, Nat.div_self hw,
    show BitString.listRows 1 w m = [m] by
      simpa [BitString.listRows] using BitString.listRows_succ_append 0 w hm []]
  simp

private theorem blockPairValid_replicate (w : ℕ) (b : Bool) :
    blockPairValid w (List.replicate w false) (List.replicate w b) = true := by
  simp [blockPairValid]

private theorem eval_cbcTwoQueryCollisionAttack (E : BlockCipher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) bit n) =
    (BitString.uniformList (E.keyLen n)).bind fun k =>
      (BitString.uniformList (E.blockLen n)).bind fun iv1 =>
        (BitString.uniformList (E.blockLen n)).bind fun iv2 =>
          PMF.pure (decide (
            (iv1 ++ cbcWordBody (E.encrypt n) (E.blockLen n) k iv1
              (List.replicate (E.blockLen n) false)).take (2 * E.blockLen n) =
            (iv2 ++ cbcWordBody (E.encrypt n) (E.blockLen n) k iv2
              (List.replicate (E.blockLen n) bit)).take (2 * E.blockLen n))) := by
  cases bit <;>
    simp only [symmetricCPAGameOn, cbcTwoQueryCollisionAttack, symmetricCPAReplyOn_encProd,
      blockPairValid_replicate, Bool.false_eq_true, ↓reduceIte, BlockCipher.cbcEncrypt,
      ivModeEncrypt, BitString.eval_sampleList, runWith_norm, pmf_norm]

private theorem eval_cbcTwoQueryCollisionAttack_true (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) :
    ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) true n) = PMF.pure false := by
  rw [eval_cbcTwoQueryCollisionAttack]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv1 hiv1 =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv2 hiv2 => ?_
  have hkL := BitString.length_of_mem_support_uniformList hk
  have hl1 := BitString.length_of_mem_support_uniformList hiv1
  have hl2 := BitString.length_of_mem_support_uniformList hiv2
  have he (iv : List Bool) (b : Bool) (hiv : iv.length = E.blockLen n) :
      (iv ++ cbcWordBody (E.encrypt n) (E.blockLen n) k iv
          (List.replicate (E.blockLen n) b)).take (2 * E.blockLen n) =
        iv ++ E.encrypt n k (List.zipWith xor iv (List.replicate (E.blockLen n) b)) := by
    have hl := E.length_encrypt n k (List.zipWith xor iv (List.replicate (E.blockLen n) b))
      hkL (by simp [hiv])
    rw [cbcWordBody_oneBlock _ hw List.length_replicate, List.take_of_length_le hl.le,
      List.take_of_length_le (by simp [hiv, hl]; omega)]
  rw [he iv1 false hl1, he iv2 true hl2]
  refine congrArg PMF.pure (decide_eq_false fun heq => ?_)
  obtain ⟨rfl, he'⟩ := List.append_inj heq (hl1.trans hl2.symm)
  have hdec := congrArg (E.decrypt n k) he'
  rw [E.decrypt_encrypt n k _ hkL (by simp [hl1]),
    E.decrypt_encrypt n k _ hkL (by simp [hl1]), ← hl1,
    BitString.zipWith_xor_replicate_false_right] at hdec
  exact (BitString.zipWith_xor_replicate_true_ne_right iv1
    (List.ne_nil_of_length_pos (hl1 ▸ hw))).symm hdec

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
  rw [eval_cbcTwoQueryCollisionAttack_true E hw, Game.advantage_pure_false,
    eval_cbcTwoQueryCollisionAttack]
  refine Game.le_succProbability_bind_of_support _ _ fun k _ =>
    Game.le_succProbability_bind_of_support _ _ fun iv1 hiv1 => ?_
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ iv1)
  simp [BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hiv1]

end Cslib.Crypto
