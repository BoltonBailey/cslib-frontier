/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.CPA
public import CslibFrontier.Crypto.Computational.Encryption.CTRMode
public import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Uniform
public import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PPT

/-!
# Query-Only Concrete Security, Sharpness, and Counterexamples for Counter Mode

Provides query-only / information-theoretic `Game.IndistinguishableWithin` bounds for typed
block-mode counter encryption (`Cslib.Crypto.ctrCpaGame` under `Cslib.Crypto.BlockModeWithinCost`),
together with original exact-advantage sharpness and necessary-condition break theorems for both
typed `Cslib.Crypto.ctrCpaGame` and uniform word-level counter mode (`Cslib.Crypto.ctrWordEncrypt`).

The positive bounds here are strictly query-only / information-theoretic typed `ctrCpaGame` bounds
(not computational [KatzLindell2020] Theorem 3.33 or [BonehShoup2023] Theorem 5.3 / (5.14)'s
`2 Q² ℓ / N`, because running time and encoded description-size bounds are omitted, tracked in #5285
and #5293, and no positive word-level `IndistinguishableWithin` bound is proved here; see
`Cslib.Crypto.advantage_ctrWordCPAGame_le` and
`Cslib.Crypto.PseudorandomFunction.indcpa_ctrWordEncrypt` in
`CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean`). In
`ctrCpaGame_ctrModCounter_indistinguishableWithin_queries`, `hPRF` quantifies over
**time-unbounded** `K`-query typed `PRF.Adversary`s: it is satisfiable on ideal `id`
or `K`-wise independent hash families (`εPRF = 0`), but unsatisfiable below `1 - 2⁻ⁿ` for any
`n`-bit-keyed family `F : BitString n → BitString n → BitString n` at `n ≥ 1, K ≥ 2` (since an
unbounded `2`-query distinguisher can test membership of `(f 0, f 1)` in `{(F k 0, F k 1) | k}`).

All attack, tightness, and degenerate-counter/family results below are original counterexamples:

* **Modular counter wrap-around (`ℓ n = 2 ^ n + 1` blocks, exact advantage `1`):**
  * Typed `ctrTypedWrapAroundAdversary` shows sharpness of the `2 ^ n`-block cap for intra-query
    distinctness and single-query `< 1` security (`ℓ = K = 2 ^ n + 1`, where `2 * K² / 2ⁿ > 1`;
    for `K ≤ 2 ^ n`, `ctrModCounter` cannot wrap even when `ℓ > 2 ^ n`), achieving advantage `1` at
    `1 ≤ n` for every `Key` and `F` (including ideal random functions).
  * Word-level `ctrWrapAroundAdversary` achieves exact advantage `1` at `1 ≤ n` against every
    length-preserving `n`-bit-keyed `family` using `1` query of `2 ^ n + 1` blocks (encoded
    request length `3 * ((2 ^ n + 1) * n) + 1` bits, NOT `L > 2 ^ n` bits, and not `IsOraclePPT`).
* **Two-query IV-collision tightness (`Q = 2`, `1`-block queries, exact advantage `2⁻ⁿ`):**
  `ctrTypedTwoQueryCollisionAdversary` (at `K = 2`, arbitrary `counter`, `1 ≤ ℓ`) and the strict
  oracle-PPT `SymmetricCipher.detCPAAdversary (fun n => 2 * n)` (`Q = 2`, encoded request length
  `3 * n + 1` bits) achieve exact advantage `((2 : ℝ≥0) ^ n)⁻¹` at `1 ≤ n` against every `F` and
  every length-preserving `n`-bit-keyed `family`. At `K = 2` this is `8` times below
  `2 * K² / 2ⁿ = 8 / 2ⁿ` (and `8 * (3 * n + 1)²` below `advantage_ctrWordCPAGame_le`), with no
  `Ω(Q² / 2ⁿ)` scaling in `Q`.
* **Necessary-condition breaks (exact advantage `1` at `1 ≤ n`):**
  * `ctrZeroKeystreamFamily` (a length-preserving non-PRF) is broken with advantage `1` by the
    `1`-query PPT distinguisher `ctrZeroBlockAdversary`, refuting `SymmetricINDCPAOn` and showing
    that the PRF premise in `indcpa_ctrWordEncrypt` cannot be dropped.
  * `ctrConstCounter` (`fun _ _ => 0`, violating both `hintra` and `hiv` simultaneously) is broken
    with advantage `1` for every `F` by a single `2`-block query (`ctrRepeatBlockAdversary`).

## Main definitions

* `Cslib.Crypto.ctrTypedWrapAroundAdversary`: original `1`-query `(2 ^ n + 1)`-block typed
  wrap-around distinguisher.
* `Cslib.Crypto.ctrWrapAroundAdversary`: original `1`-query `(2 ^ n + 1)`-block word-level
  wrap-around distinguisher (exponential length, not `IsOraclePPT`).
* `Cslib.Crypto.ctrTypedTwoQueryCollisionAdversary`: original `2`-query `1`-block typed IV-collision
  distinguisher.
* `Cslib.Crypto.ctrZeroKeystreamFamily`: length-preserving all-zero keyed family witnessing
  necessity of the PRF premise.
* `Cslib.Crypto.ctrZeroBlockAdversary`: original `1`-query PPT distinguisher against
  `ctrZeroKeystreamFamily`.
* `Cslib.Crypto.ctrConstCounter`: degenerate constant-zero counter schedule violating `hintra` and
  `hiv` simultaneously.
* `Cslib.Crypto.ctrRepeatBlockAdversary`: original `1`-query `2`-block distinguisher against
  `ctrConstCounter`.

## Main results

* `Cslib.Crypto.ctrCpaGame_randomFunction_indistinguishableWithin`: query-only typed random-function
  CTR `Game.IndistinguishableWithin` bound (`if ℓ n ≤ 2 ^ n then 2 * K² / 2ⁿ else 1`).
* `Cslib.Crypto.ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin`: specialization to
  `ctrModCounter`.
* `Cslib.Crypto.ctrCpaGame_ctrModCounter_indistinguishableWithin_queries`: query-only typed
  keyed-PRF transfer (`if ℓ n ≤ 2 ^ n then 2 * εPRF n K + 2 * K² / 2ⁿ else 1`).
* `Cslib.Crypto.ctrWordCounter_two_pow`, `Cslib.Crypto.ctrModCounter_two_pow`: `2 ^ n`-period
  wrap-around identities.
* `Cslib.Crypto.isCostBounded_ctrTypedWrapAroundAdversary`,
  `Cslib.Crypto.advantage_ctrCpaGame_ctrTypedWrapAroundAdversary_eq_one`: typed `(2 ^ n + 1)`-block
  cost certificate and exact-advantage `1` break at `1 ≤ n`.
* `Cslib.Crypto.isQueryBounded_ctrWrapAroundAdversary`,
  `Cslib.Crypto.queriesSatisfy_ctrWrapAroundAdversary`,
  `Cslib.Crypto.advantage_ctrWordCPAGame_ctrWrapAroundAdversary_eq_one`: word-level wrap-around
  query/length certificates and exact-advantage `1` break at `1 ≤ n` for length-preserving
  families.
* `Cslib.Crypto.isCostBounded_ctrTypedTwoQueryCollisionAdversary`,
  `Cslib.Crypto.advantage_ctrCpaGame_ctrTypedTwoQueryCollisionAdversary_eq`: typed `2`-query
  cost certificate and exact advantage `((2 : ℝ≥0) ^ n)⁻¹` at `1 ≤ n, 1 ≤ ℓ` for any `counter`.
* `Cslib.Crypto.isQueryBounded_detCPAAdversary`, `Cslib.Crypto.queriesSatisfy_detCPAAdversary`,
  `Cslib.Crypto.advantage_ctrWordCPAGame_detCPAAdversary_eq`: query/length certificates for
  `SymmetricCipher.detCPAAdversary` and exact advantage `((2 : ℝ≥0) ^ n)⁻¹` in `ctrWordEncrypt` at
  `1 ≤ n` for length-preserving families.
* `Cslib.Crypto.length_ctrZeroKeystreamFamily`, `Cslib.Crypto.isOraclePPT_ctrZeroBlockAdversary`,
  `Cslib.Crypto.isQueryBounded_ctrZeroBlockAdversary`,
  `Cslib.Crypto.queriesSatisfy_ctrZeroBlockAdversary`,
  `Cslib.Crypto.advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one`,
  `Cslib.Crypto.not_symmetricINDCPAOn_ctrWordEncrypt_constZero`: PRF-necessity certificates, exact
  advantage `1` break at `1 ≤ n`, and `¬ SymmetricINDCPAOn` refutation.
* `Cslib.Crypto.isCostBounded_ctrRepeatBlockAdversary`,
  `Cslib.Crypto.advantage_ctrCpaGame_ctrConstCounter_eq_one`: broken-counter cost certificate and
  exact advantage `1` break at `1 ≤ n`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 3.6.3 (Figure 3.9, Theorem 3.33; locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.2 (Theorem 5.3, (5.14), printed pp. 189–191).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Query-Only Typed Block-Mode Concrete Bounds -/

section TypedBlockModeConcrete

/-- **Query-only typed random-function CTR bound:** against a uniform random function and any
counter schedule satisfying intra-query distinctness and per-offset IV injectivity whenever
`ℓ n ≤ 2 ^ n`, any adversary encrypting at most `K` blocks across queries of at most `ℓ n` blocks
has advantage at most `2 * (K ^ 2 / 2 ^ n)` when `ℓ n ≤ 2 ^ n` (and trivially `≤ 1` otherwise). -/
theorem ctrCpaGame_randomFunction_indistinguishableWithin (ℓ : ℕ → ℕ)
    (counter : ∀ n, BitString n → ℕ → BitString n)
    (hintra : ∀ n, ℓ n ≤ 2 ^ n →
      ∀ iv i j, i < ℓ n → j < ℓ n → i ≠ j → counter n iv i ≠ counter n iv j)
    (hiv : ∀ n, ℓ n ≤ 2 ^ n → ∀ i, i < ℓ n → Function.Injective (fun iv => counter n iv i)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame (counter n) (fun f : BitString n → BitString n => f) (ℓ n) false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame (counter n) (fun f : BitString n → BitString n => f) (ℓ n) true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K => if ℓ n ≤ 2 ^ n then 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) := by
  intro n K A hcost
  dsimp only
  split_ifs with hℓ
  · exact NNReal.coe_le_coe.mp <| by
      cast_linarith [advantage_ctrCpaGame_randomFunction_le (counter n) (ℓ n) hcost
        (hintra n hℓ) (hiv n hℓ)]
  · exact Game.advantage_le_one _ _

/-- **Query-only typed modular CTR random-function bound:** for `ctrModCounter` and queries of at
most `ℓ n` blocks, any `K`-block adversary has random-function distinguishing advantage at most
`2 * (K ^ 2 / 2 ^ n)` whenever `ℓ n ≤ 2 ^ n` (and trivially `≤ 1` otherwise; for `K ≤ 2 ^ n`,
`ctrModCounter` cannot wrap regardless of `ℓ n`, while for `K > 2 ^ n`, `2 * K ^ 2 / 2 ^ n > 1`). -/
theorem ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (fun f : BitString n → BitString n => f) (ℓ n) false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (fun f : BitString n → BitString n => f) (ℓ n) true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K => if ℓ n ≤ 2 ^ n then 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) :=
  ctrCpaGame_randomFunction_indistinguishableWithin ℓ (fun _ => ctrModCounter)
    (fun _ hℓ iv _ _ hi hj hij => ctrModCounter_injOn hℓ iv hi hj hij)
    (fun _ _ i _ => ctrModCounter_injective_left i)

/-- **Query-only typed modular CTR keyed-PRF transfer:** if `F` is concretely `εPRF`-bounded
against computationally unbounded (time-unbounded) `K`-query typed PRF distinguishers, then modular
CTR mode with `ℓ n`-block queries is concretely `BlockModeWithinCost ℓ`-indistinguishable with error
`if ℓ n ≤ 2 ^ n then 2 * εPRF n K + 2 * (K ^ 2 / 2 ^ n) else 1`. This is a query-only transfer
(not computational Theorem 3.33 / Theorem 5.3 / (5.14)); for `n`-bit-keyed `F` with `n ≥ 1, K ≥ 2`,
`hPRF` cannot hold with `εPRF < 1 - 2⁻ⁿ`. -/
theorem ctrCpaGame_ctrModCounter_indistinguishableWithin_queries (ℓ : ℕ → ℕ)
    (Key : ℕ → Type) [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (F : ∀ n, Key n → BitString n → BitString n) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : ∀ n K (B : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded B K → PRF.advantage (F n) B ≤ εPRF n K) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (F n) (ℓ n) false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (F n) (ℓ n) true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K =>
        if ℓ n ≤ 2 ^ n then 2 * εPRF n K + 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) := by
  intro n K A hcost
  dsimp only
  split_ifs with hℓ
  · exact NNReal.coe_le_coe.mp <| by
      cast_linarith [advantage_ctrCpaGame_ctrModCounter_le (F n) hℓ hcost,
        hPRF n K _ (isQueryBounded_ctrReduction ctrModCounter (ℓ n) false hcost),
        hPRF n K _ (isQueryBounded_ctrReduction ctrModCounter (ℓ n) true hcost)]
  · exact Game.advantage_le_one _ _

end TypedBlockModeConcrete

/-! ### Shared Concrete Attack Helpers -/

section AttackHelpers

private theorem zero_ne_allOnes {n : ℕ} (hn : 1 ≤ n) :
    (0 : BitString n) ≠ fun _ => true := fun h =>
  Bool.false_ne_true (congrFun h ⟨0, hn⟩)

private def ctrTypedFirstLastAdversary (k n : ℕ) : BlockModeAdversary n := do
  let ans ← ProbOracleComp.query (spec := BlockModeSpec n)
    (List.replicate (k + 1) (0 : BitString n),
      List.replicate k (0 : BitString n) ++ [fun _ => true])
  return decide (ans.2.head? = ans.2.getLast?)

private theorem isCostBounded_ctrTypedFirstLastAdversary (k n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost (k + 1)) (ctrTypedFirstLastAdversary k n) (k + 1) :=
  (ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono (by simp [blockModeBlocks])

private theorem eval_ctrTypedFirstLastAdversary_eq {k n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (counter : BitString n → ℕ → BitString n)
    (F : Key → BitString n → BitString n) (hn : 1 ≤ n) (hkPos : 1 ≤ k)
    (hrepeat : ∀ iv : BitString n, counter iv k = counter iv 0) (b : Bool) :
    ctrCpaGame counter F (k + 1) b (ctrTypedFirstLastAdversary k n) = PMF.pure (!b) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [ctrCpaGame, blockModeCpaExperiment, ctrTypedFirstLastAdversary, blockModeOracle,
    blockModeSelect, List.length_replicate, List.length_append, List.length_singleton, le_refl,
    and_self, ↓reduceIte, runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun key _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ => ?_
  cases b <;> simp [ctrEncryptBlocks, ctrMaskBlocks, List.head?_eq_getElem?,
    List.getLast?_eq_getElem?, hrepeat iv, (zero_ne_allOnes hn).symm]

end AttackHelpers

/-! ### Section 2: Modular Counter Wrap-Around Attack (`ℓ n = 2 ^ n + 1`, Exact Advantage `1`) -/

section ModularWrapAroundAttack

/-- Modular counter wrap-around for word CTR: offset `2 ^ n` repeats offset `0`. -/
theorem ctrWordCounter_two_pow (n : ℕ) (iv : List Bool) :
    ctrWordCounter n iv (2 ^ n) = ctrWordCounter n iv 0 := by
  simp only [ctrWordCounter]
  rw [← BitString.lowBits_mod_two_pow n (BitString.lsbValue iv + 2 ^ n), Nat.add_mod_right,
    add_zero, BitString.lowBits_mod_two_pow]

/-- Modular counter wrap-around for typed CTR: `ctrModCounter iv (2 ^ n) = ctrModCounter iv 0`. -/
theorem ctrModCounter_two_pow (n : ℕ) (iv : BitString n) :
    ctrModCounter iv (2 ^ n) = ctrModCounter iv 0 := by
  simp [ctrModCounter, Nat.add_mod_right]

/-- Original `1`-query typed block-mode distinguisher sending `2 ^ n + 1` blocks (`0^(2^n+1)` vs
`0^(2^n) ++ [allOnes]`) and checking whether ciphertext blocks `0` and `2 ^ n` coincide. -/
def ctrTypedWrapAroundAdversary (n : ℕ) : BlockModeAdversary n :=
  ctrTypedFirstLastAdversary (2 ^ n) n

/-- `ctrTypedWrapAroundAdversary n` costs at most `2 ^ n + 1` blocks under
`blockModeCost (2 ^ n + 1)`. -/
theorem isCostBounded_ctrTypedWrapAroundAdversary (n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost (2 ^ n + 1)) (ctrTypedWrapAroundAdversary n)
      (2 ^ n + 1) :=
  isCostBounded_ctrTypedFirstLastAdversary (2 ^ n) n

/-- **Sharpness of the `2 ^ n`-block cap for intra-query distinctness / `< 1` single-query typed
CTR security:** for `1 ≤ n` and any key space / function family `F` (including ideal random
functions), `ctrTypedWrapAroundAdversary n` achieves exact advantage `1` at `ℓ = K = 2 ^ n + 1`.
(At `K = 2 ^ n + 1`, the upper bound `2 * K ^ 2 / 2 ^ n` already exceeds `1`, while for
`K ≤ 2 ^ n` modular CTR cannot wrap even when `ℓ > 2 ^ n`.) -/
theorem advantage_ctrCpaGame_ctrTypedWrapAroundAdversary_eq_one {n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    Game.advantage (ctrCpaGame ctrModCounter F (2 ^ n + 1) false (ctrTypedWrapAroundAdversary n))
        (ctrCpaGame ctrModCounter F (2 ^ n + 1) true (ctrTypedWrapAroundAdversary n)) = 1 := by
  have heval := eval_ctrTypedFirstLastAdversary_eq ctrModCounter F hn (Nat.two_pow_pos n)
    (ctrModCounter_two_pow n)
  rw [ctrTypedWrapAroundAdversary, heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- Original `1`-query word-level wrap-around distinguisher for `ctrWordEncrypt`: requests
`m₀ = 0^((2 ^ n + 1) * n)` vs `m₁ = 0^(2 ^ n * n) ++ 1^n` (`2 ^ n + 1` blocks; exponential request
length, not `IsOraclePPT`) and checks whether ciphertext block `0` equals block `2 ^ n`. -/
def ctrWrapAroundAdversary : OracleDistinguisher :=
  fun n _ =>
    let m0 := List.replicate ((2 ^ n + 1) * n) false
    let m1 := List.replicate (2 ^ n * n) false ++ List.replicate n true
    (fun reply =>
        (reply.drop n).take n == (reply.drop ((2 ^ n + 1) * n)).take n) <$>
      ProbOracleComp.query ((), encProd encBits encBits (m0, m1))

/-- `ctrWrapAroundAdversary` makes at most `1` CPA oracle query. -/
theorem isQueryBounded_ctrWrapAroundAdversary (n : ℕ) (aux : List Bool) :
    (ctrWrapAroundAdversary n aux).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Encoded query length bound for `ctrWrapAroundAdversary` (`3 * ((2 ^ n + 1) * n) + 1` bits). -/
theorem queriesSatisfy_ctrWrapAroundAdversary (n : ℕ) (aux : List Bool) :
    (ctrWrapAroundAdversary n aux).QueriesSatisfy fun request =>
      request.2.length ≤ 3 * ((2 ^ n + 1) * n) + 1 :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
    ProbOracleComp.QueriesSatisfy.query (by dsimp only; enc_len [Nat.succ_mul])

private theorem ctrWrapAround_reply_decide
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool} (hkLen : k.length = n) (hivLen : iv.length = n)
    (bit : Bool) :
    let m := List.replicate (2 ^ n * n) false ++ List.replicate n bit
    let reply := iv ++ List.zipWith xor (ctrWordKeystream family n k iv (m.length / n)) m
    ((reply.drop n).take n == (reply.drop ((2 ^ n + 1) * n)).take n) = !bit := by
  intro m reply
  let f0 := family k (ctrWordCounter n iv 0)
  have hf0 : f0.length = n :=
    (hlen k _ ((length_ctrWordCounter n iv 0).trans hkLen.symm)).trans hkLen
  have hdiv : m.length / n = 2 ^ n + 1 := by
    rw [show m.length = (2 ^ n + 1) * n by simp [m, Nat.add_mul], Nat.mul_div_left _ hn]
  have hle : n ≤ 2 ^ n * n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos n)
  rw [show (reply.drop n).take n = f0 by
      rw [show reply.drop n = _ from List.drop_left' hivLen, hdiv, List.take_zipWith,
        ctrWordKeystream, Nat.add_comm, List.range_add, List.flatMap_append, List.range_one,
        List.flatMap_singleton, List.take_left' hf0,
        List.take_append_of_le_length (by simp [hle]), List.take_replicate,
        Nat.min_eq_left hle, ← hf0, BitString.zipWith_xor_replicate_false_right],
    show (reply.drop ((2 ^ n + 1) * n)).take n =
        List.zipWith xor f0 (List.replicate f0.length bit) by
      rw [show (2 ^ n + 1) * n = iv.length + 2 ^ n * n by simp [hivLen, Nat.add_mul, Nat.add_comm],
        ← List.drop_drop, List.drop_left, hdiv, List.drop_zipWith, List.take_zipWith,
        ctrWordKeystream, List.range_succ, List.flatMap_append,
        List.drop_left' (by
          simpa [ctrWordKeystream] using length_ctrWordKeystream hlen hkLen iv (2 ^ n)),
        List.flatMap_singleton, ctrWordCounter_two_pow, List.take_of_length_le hf0.le,
        show m.drop (2 ^ n * n) = List.replicate n bit from List.drop_left' (by simp),
        List.take_replicate, Nat.min_self, hf0]]
  cases bit
  · simp [BitString.zipWith_xor_replicate_false_right]
  · simpa [beq_eq_false_iff_ne] using
      (BitString.zipWith_xor_replicate_true_ne_right f0 (List.ne_nil_of_length_pos (hf0 ▸ hn))).symm

private theorem eval_ctrWrapAroundAdversary_eq
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary bit n) = PMF.pure (!bit) := by
  simp only [symmetricCPAGameOn, ctrWrapAroundAdversary, symmetricCPAReplyOn_encProd,
    show blockPairValid n (List.replicate ((2 ^ n + 1) * n) false)
      (List.replicate (2 ^ n * n) false ++ List.replicate n true) = true by
        simp [blockPairValid, Nat.add_mul],
    ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt, BitString.eval_sampleList,
    runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
  rw [show (if bit then List.replicate (2 ^ n * n) false ++ List.replicate n true
        else List.replicate ((2 ^ n + 1) * n) false) =
      List.replicate (2 ^ n * n) false ++ List.replicate n bit by
        cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mul, one_mul,
          List.replicate_add]]
  exact congrArg PMF.pure (ctrWrapAround_reply_decide hlen hn
    (BitString.length_of_mem_support_uniformList hk)
    (BitString.length_of_mem_support_uniformList hiv) bit)

/-- **Word-level `(2 ^ n + 1)`-block wrap-around break:** for `1 ≤ n` (`2 ^ n + 1` blocks, encoded
request length `3 * ((2 ^ n + 1) * n) + 1` bits) and every length-preserving `n`-bit-keyed function
`family`, `ctrWrapAroundAdversary` achieves exact CPA advantage `1`. (Because it issues an
exponential-length query rather than running in `IsOraclePPT`, and `3 * ((2 ^ n + 1) * n) + 1 >
2 ^ n`, this does not claim sharpness at `L > 2 ^ n` encoded bits.) -/
theorem advantage_ctrWordCPAGame_ctrWrapAroundAdversary_eq_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary true n)) = 1 := by
  rw [eval_ctrWrapAroundAdversary_eq hlen hn false, eval_ctrWrapAroundAdversary_eq hlen hn true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end ModularWrapAroundAttack

/-! ### Section 3: Two-Query IV-Collision Tightness (`2⁻ⁿ` Lower Bound) -/

section TwoQueryIVCollision

/-- Original `2`-query typed block-mode distinguisher sending `([0], [allOnes])` then `([0], [0])`,
and checking whether the two replies coincide. -/
def ctrTypedTwoQueryCollisionAdversary (n : ℕ) : BlockModeAdversary n := do
  let ans₁ ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [fun _ => true])
  let ans₂ ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [0])
  return decide (ans₁ = ans₂)

/-- `ctrTypedTwoQueryCollisionAdversary n` costs at most `2` blocks under `blockModeCost ℓ`. -/
theorem isCostBounded_ctrTypedTwoQueryCollisionAdversary (ℓ n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost ℓ) (ctrTypedTwoQueryCollisionAdversary n) 2 := by
  unfold ctrTypedTwoQueryCollisionAdversary
  exact ((OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0).mono
    (by simp only [blockModeCost, blockModeBlocks, Sum.elim_inr]; split_ifs <;> simp)

private theorem ctrTypedTwoQuery_eval_false {n ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (counter : BitString n → ℕ → BitString n) (F : Key → BitString n → BitString n)
    (hℓ : 1 ≤ ℓ) :
    ctrCpaGame counter F ℓ false (ctrTypedTwoQueryCollisionAdversary n) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp only [ctrCpaGame, blockModeCpaExperiment, ctrTypedTwoQueryCollisionAdversary,
    blockModeOracle, blockModeSelect, List.length_singleton, hℓ, and_self, Bool.false_eq_true,
    ↓reduceIte, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  refine Probability.PMF.bind_apply_of_forall _ fun k =>
    Probability.PMF.bind_apply_of_forall _ fun iv₁ => ?_
  have hdec (iv₂ : BitString n) :
      decide ((iv₁, ctrEncryptBlocks (F k) counter iv₁ [0]) =
        (iv₂, ctrEncryptBlocks (F k) counter iv₂ [0])) = decide (iv₁ = iv₂) := by
    by_cases h : iv₁ = iv₂ <;> simp [h]
  simp only [hdec, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem ctrTypedTwoQuery_eval_true {n ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (counter : BitString n → ℕ → BitString n) (F : Key → BitString n → BitString n)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    ctrCpaGame counter F ℓ true (ctrTypedTwoQueryCollisionAdversary n) = PMF.pure false := by
  simp only [ctrCpaGame, blockModeCpaExperiment, ctrTypedTwoQueryCollisionAdversary,
    blockModeOracle, blockModeSelect, List.length_singleton, hℓ, and_self, ↓reduceIte,
    runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₂ _ => ?_
  by_cases h : iv₁ = iv₂ <;> simp [h, ctrEncryptBlocks, ctrMaskBlocks, (zero_ne_allOnes hn).symm]

/-- **Original typed `2`-query IV-collision exact advantage:** for `1 ≤ n`, `1 ≤ ℓ`, and ANY
counter schedule `counter`, key space `Key`, and function family `F` (including ideal uniform random
functions), `ctrTypedTwoQueryCollisionAdversary n` achieves exact advantage `((2 : ℝ≥0) ^ n)⁻¹` at
total cost `K = 2` (`8` times below `2 * K ^ 2 / 2 ^ n = 8 / 2 ^ n`, with no `Ω(Q² / 2 ^ n)`
scaling in `Q`). -/
theorem advantage_ctrCpaGame_ctrTypedTwoQueryCollisionAdversary_eq {n ℓ : ℕ} {Key : Type}
    [Fintype Key] [Nonempty Key] (counter : BitString n → ℕ → BitString n)
    (F : Key → BitString n → BitString n) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    Game.advantage
      (ctrCpaGame counter F ℓ false (ctrTypedTwoQueryCollisionAdversary n))
      (ctrCpaGame counter F ℓ true (ctrTypedTwoQueryCollisionAdversary n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [ctrTypedTwoQuery_eval_true counter F hn hℓ, Game.advantage_pure_false, Game.succProbability,
    ctrTypedTwoQuery_eval_false counter F hℓ]
  ennreal_to_nnreal

/-- `SymmetricCipher.detCPAAdversary ctBound` makes at most `2` CPA oracle queries. -/
theorem isQueryBounded_detCPAAdversary (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (SymmetricCipher.detCPAAdversary ctBound n aux).IsQueryBounded 2 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ =>
    ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- Every CPA request made by `SymmetricCipher.detCPAAdversary ctBound` has encoded length at most
`3 * n + 1` bits. -/
theorem queriesSatisfy_detCPAAdversary (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (SymmetricCipher.detCPAAdversary ctBound n aux).QueriesSatisfy fun request =>
      request.2.length ≤ 3 * n + 1 := by
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
    OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
  all_goals
    rw [OracleComp.queriesSatisfy_map_iff]
    exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; enc_len)

private theorem eval_detCPAAdversary_ctrWordEncrypt
    (family : List Bool → List Bool → List Bool) (bit : Bool) (n : ℕ) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) (SymmetricCipher.detCPAAdversary (fun m => 2 * m)) bit n) =
      (BitString.uniformList n).bind fun k =>
        (BitString.uniformList n).bind fun iv₁ =>
          (BitString.uniformList n).bind fun iv₂ =>
            PMF.pure (
              (iv₁ ++ List.zipWith xor (ctrWordKeystream family n k iv₁
                ((if bit then List.replicate n true else List.replicate n false).length / n))
                (if bit then List.replicate n true else List.replicate n false)).take (2 * n) ==
              (iv₂ ++ List.zipWith xor (ctrWordKeystream family n k iv₂
                ((List.replicate n false).length / n))
                (List.replicate n false)).take (2 * n)) := by
  simp only [symmetricCPAGameOn, SymmetricCipher.detCPAAdversary, symmetricCPAReplyOn_encProd,
    blockPairValid, List.length_replicate, beq_self_eq_true, Nat.mod_self, Bool.and_self,
    ↓reduceIte, ite_self, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt,
    BitString.eval_sampleList, runWith_norm, pmf_norm]

private theorem take_n_eq_left_of_take_two_mul_eq {iv₁ xs₁ iv₂ xs₂ : List Bool} {n : ℕ}
    (hiv₁ : iv₁.length = n) (hiv₂ : iv₂.length = n)
    (heq : (iv₁ ++ xs₁).take (2 * n) = (iv₂ ++ xs₂).take (2 * n)) : iv₁ = iv₂ := by
  have htake := congrArg (List.take n) heq
  simpa only [List.take_take, Nat.min_eq_left (by omega : n ≤ 2 * n),
    List.take_left' hiv₁, List.take_left' hiv₂] using htake

private theorem succProbability_detCPAAdversary_false
    (family : List Bool → List Bool → List Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) (SymmetricCipher.detCPAAdversary (fun m => 2 * m)) false n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_detCPAAdversary_ctrWordEncrypt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Game.succProbability_bind_eq_of_support _ fun k _ =>
    Game.succProbability_bind_eq_of_support _ fun iv₁ hiv₁ => ?_
  rw [Probability.PMF.bind_congr_on_support _ _ (fun iv₂ => PMF.pure (decide (iv₁ = iv₂)))
      fun iv₂ hiv₂ => congrArg PMF.pure <| Bool.eq_iff_iff.mpr <| by
        simp only [beq_iff_eq, decide_eq_true_eq]
        exact ⟨take_n_eq_left_of_take_two_mul_eq
          (BitString.length_of_mem_support_uniformList hiv₁)
          (BitString.length_of_mem_support_uniformList hiv₂), fun h => h ▸ rfl⟩,
    Game.succProbability, Probability.PMF.bind_pure_decide_eq_apply_true,
    BitString.uniformList_apply, ite_eq_left (BitString.length_of_mem_support_uniformList hiv₁)]
  ennreal_to_nnreal

private theorem eval_detCPAAdversary_true {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) (SymmetricCipher.detCPAAdversary (fun m => 2 * m)) true n) =
      PMF.pure false := by
  rw [eval_detCPAAdversary_ctrWordEncrypt]
  simp only [↓reduceIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₁ hiv₁ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₂ hiv₂ =>
        congrArg PMF.pure (beq_eq_false_iff_ne.mpr fun heq => ?_)
  have hkL := BitString.length_of_mem_support_uniformList hk
  have hl1 := BitString.length_of_mem_support_uniformList hiv₁
  obtain rfl := take_n_eq_left_of_take_two_mul_eq hl1
    (BitString.length_of_mem_support_uniformList hiv₂) heq
  simp only [List.length_replicate, Nat.div_self hn, ctrWordKeystream, List.range_one,
    List.flatMap_singleton] at heq
  set f0 := family k (ctrWordCounter n iv₁ 0)
  have hfL : f0.length = n :=
    (hlen k _ ((length_ctrWordCounter n iv₁ 0).trans hkL.symm)).trans hkL
  rw [List.take_of_length_le (by simp [hl1, hfL]; omega),
    List.take_of_length_le (by simp [hl1, hfL]; omega), ← hfL,
    List.append_cancel_left_eq, BitString.zipWith_xor_replicate_false_right] at heq
  exact BitString.zipWith_xor_replicate_true_ne_right f0 (List.ne_nil_of_length_pos (by omega)) heq

/-- **Original word-level `2`-query IV-collision exact advantage:** for `1 ≤ n` and every
length-preserving `n`-bit-keyed function `family`, the strict oracle-PPT `2`-query distinguisher
`SymmetricCipher.detCPAAdversary (fun n => 2 * n)` (`isOraclePPT_detCPAAdversary`) achieves exact
CPA advantage `((2 : ℝ≥0) ^ n)⁻¹` (`8` times below `2 * K ^ 2 / 2 ^ n = 8 / 2 ^ n` at `K = 2` and
`8 * (3 * n + 1) ^ 2` times below `advantage_ctrWordCPAGame_le`, with no `Ω(Q² / 2 ^ n)` scaling in
`Q`). -/
theorem advantage_ctrWordCPAGame_detCPAAdversary_eq
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) (SymmetricCipher.detCPAAdversary (fun m => 2 * m)) false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) (SymmetricCipher.detCPAAdversary (fun m => 2 * m)) true n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_detCPAAdversary_true hlen hn, Game.advantage_pure_false,
    succProbability_detCPAAdversary_false]

end TwoQueryIVCollision

/-! ### Section 4: Non-PRF and Broken-Counter Necessary-Condition Breaks -/

section NecessaryConditionBreaks

/-- Degenerate all-zero keyed family (length-preserving, not pseudorandom), witnessing that the PRF
premise in `PseudorandomFunction.indcpa_ctrWordEncrypt` cannot be dropped. -/
@[expose] def ctrZeroKeystreamFamily (_ query : List Bool) : List Bool :=
  List.replicate query.length false

/-- `ctrZeroKeystreamFamily` preserves input length. -/
theorem length_ctrZeroKeystreamFamily (key query : List Bool)
    (h : query.length = key.length) : (ctrZeroKeystreamFamily key query).length = key.length := by
  simp [ctrZeroKeystreamFamily, h]

/-- Original `1`-query distinguisher sending `(0^n, 1^n)` and testing whether the first ciphertext
block's head bit is `false`. -/
def ctrZeroBlockAdversary : OracleDistinguisher :=
  fun n _ =>
    (fun reply => (reply.drop n).head? == some false) <$>
      (List.take (2 * n) <$>
        ProbOracleComp.query ((), encProd encBits encBits
          (List.replicate n false, List.replicate n true)))

/-- `ctrZeroBlockAdversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ctrZeroBlockAdversary : IsOraclePPT encBool ctrZeroBlockAdversary := by
  unfold ctrZeroBlockAdversary
  ppt

/-- `ctrZeroBlockAdversary` makes at most `1` CPA oracle query. -/
theorem isQueryBounded_ctrZeroBlockAdversary (n : ℕ) (aux : List Bool) :
    (ctrZeroBlockAdversary n aux).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Every request of `ctrZeroBlockAdversary` has encoded length at most `3 * n + 1` bits. -/
theorem queriesSatisfy_ctrZeroBlockAdversary (n : ℕ) (aux : List Bool) :
    (ctrZeroBlockAdversary n aux).QueriesSatisfy fun request => request.2.length ≤ 3 * n + 1 :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
    (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
      ProbOracleComp.QueriesSatisfy.query (by dsimp only; enc_len)

private theorem eval_ctrZeroBlockAdversary_eq {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary bit n) =
      PMF.pure (!bit) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [symmetricCPAGameOn, ctrZeroBlockAdversary, symmetricCPAReplyOn_encProd,
    blockPairValid, List.length_replicate, beq_self_eq_true, Nat.mod_self, Bool.and_self,
    ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt, BitString.eval_sampleList,
    runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
  have hivL := BitString.length_of_mem_support_uniformList hiv
  cases bit <;>
    simp [Nat.div_self hn, ctrWordKeystream, ctrZeroKeystreamFamily, length_ctrWordCounter, hivL,
      List.replicate_succ]

/-- Against `ctrZeroKeystreamFamily`, `ctrZeroBlockAdversary` achieves exact CPA advantage `1`
for every `1 ≤ n`. -/
theorem advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary true n)) = 1 := by
  rw [eval_ctrZeroBlockAdversary_eq hn false, eval_ctrZeroBlockAdversary_eq hn true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- **Original PRF-necessity refutation:** `ctrWordEncrypt ctrZeroKeystreamFamily` fails asymptotic
`SymmetricINDCPAOn`, showing that the PRF premise cannot be dropped from
`PseudorandomFunction.indcpa_ctrWordEncrypt` (without claiming CPA security implies
`PseudorandomFunction`). -/
theorem not_symmetricINDCPAOn_ctrWordEncrypt_constZero :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) := fun hind =>
  not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn =>
      advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one hn⟩)
    (hind ctrZeroBlockAdversary isOraclePPT_ctrZeroBlockAdversary)

/-- Degenerate constant-zero counter schedule, violating both intra-query distinctness (`hintra`)
and per-offset IV injectivity (`hiv`) simultaneously. -/
def ctrConstCounter {n : ℕ} : BitString n → ℕ → BitString n := fun _ _ => 0

/-- Original `1`-query `2`-block adversary testing equality of the two ciphertext blocks. -/
def ctrRepeatBlockAdversary (n : ℕ) : BlockModeAdversary n :=
  ctrTypedFirstLastAdversary 1 n

/-- `ctrRepeatBlockAdversary n` costs at most `2` blocks under `blockModeCost 2`. -/
theorem isCostBounded_ctrRepeatBlockAdversary (n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost 2) (ctrRepeatBlockAdversary n) 2 :=
  isCostBounded_ctrTypedFirstLastAdversary 1 n

/-- **Original broken-counter refutation:** under `ctrConstCounter` (violating both `hintra` and
`hiv` simultaneously), every keyed function `F` (even an ideal uniform random function) suffers
exact CPA advantage `1` in a single `2`-block query at every `1 ≤ n`. -/
theorem advantage_ctrCpaGame_ctrConstCounter_eq_one {n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    Game.advantage (ctrCpaGame ctrConstCounter F 2 false (ctrRepeatBlockAdversary n))
        (ctrCpaGame ctrConstCounter F 2 true (ctrRepeatBlockAdversary n)) = 1 := by
  have heval := eval_ctrTypedFirstLastAdversary_eq (k := 1) ctrConstCounter F hn le_rfl
    (fun _ => rfl)
  rw [ctrRepeatBlockAdversary, heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end NecessaryConditionBreaks

end Cslib.Crypto
