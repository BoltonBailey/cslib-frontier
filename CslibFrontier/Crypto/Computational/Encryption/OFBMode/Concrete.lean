/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.OFBMode
public import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security Helper, Query-Only Transfer, and Refutations for OFB Mode

Provides the `ℝ≥0` chain-collision helper `ofbBlockCollisionError`, explicit `IsQueryBounded` upper
bounds on `ofbKeystreamQueries` and `ofbToPrfDistinguisher`, a query-only concrete transfer
(`ofbWord_indistinguishableWithin_queries`), original concrete breaks and a fixed-point lower bound
for the typed block-level OFB experiment (`Cslib.Crypto.ofbCpaGame`), and explicit uniform
word-level `= 1` attacks refuting `SymmetricINDCPAOn` for `Cslib.Crypto.ofbWordEncrypt`:

* **Typed block-level collision term and witnesses:** `ofbBlockCollisionError n K ℓ` packages the
  chain-collision upper bound `2 * K * (K + ℓ) / 2 ^ n` in `ℝ≥0` matching
  `advantage_ofbCpaGame_randomFunction_le` and `advantage_ofbCpaGame_le` in
  `CslibFrontier/Crypto/Computational/Encryption/OFBMode.lean`. Every fixed block function
  `g : BitString n → BitString n` (`Unit`-keyed) is broken with exact advantage `1`
  (`advantage_ofbCpaGame_knownFunction_eq_one`). Against a uniform random function `f`, the
  `2`-block fixed-point distinguisher `ofbFixedPointAdversary n` achieves exact advantage
  `((2 : ℝ≥0) ^ n)⁻¹` whenever `1 ≤ n` and `2 ≤ ℓ`
  (`advantage_ofbCpaGame_randomFunction_fixedPoint_eq`), giving a non-zero fixed-point lower bound
  that shows random-function OFB collision loss cannot vanish below `2⁻ⁿ`.
* **Word-level query bounds and query-only `Game.IndistinguishableWithin` transfer:** proves
  explicit oracle-query upper bounds on `ofbKeystreamQueries`
  (`isQueryBounded_ofbKeystreamQueries`) and on `ofbToPrfDistinguisher`
  (`isQueryBounded_ofbToPrfDistinguisher`), defines the query-and-block
  budget predicate `OFBWithinQueries`, and derives the query-only concrete transfer
  `ofbWord_indistinguishableWithin_queries` (via `advantage_ofbWordCPAGame_le`) with error
  `2 * εPRF n (r.1 * r.2) + ofbBlockCollisionError n (r.1 * r.2) r.2`.
  **Regime boundary (`Q * B ≥ 2`, tracked in `#4088` and `#5285`):** `OFBWithinQueries` and
  `Game.WithinQueries` bound only oracle query counts and message block counts without charging
  running time or adversary description size. Because `prfRealGame id family` draws an `n`-bit
  key, for every `family`, `n ≥ 1`, and `q ≥ 2`, querying `(0^n, 1^n)` and testing membership in
  the at-most-`2^n`-element range `{(family k 0^n, family k 1^n) | k ∈ {0, 1}^n}` forces
  `εPRF n q ≥ 1 - 2⁻ⁿ ≥ 1 / 2`, so `2 * εPRF n (Q * B) ≥ 1` whenever `Q * B ≥ 2` (and at
  `n = 0, Q * B ≥ 1`, `ofbBlockCollisionError 0 (Q * B) B ≥ 4`; at `Q = B = 1, n ≤ 2`,
  `4 / 2^n ≥ 1`).
  Thus the query-only output bound is strictly below `1` only for `Q * B = 0` or `(Q, B) = (1, 1)`
  with `n ≥ 3`. Computational finite-control runtime/description-size bounds remain open under
  `#4088` and `#5285`; the asymptotic uniform strict oracle-PPT `SymmetricINDCPAOn` theorem
  (`PseudorandomFunction.indcpa_ofbWordEncrypt`) lives in
  `CslibFrontier/Crypto/Computational/Encryption/OFBMode/Uniform.lean`.
* **Word-level concrete breaks (`= 1`):** explicit uniform strict oracle-PPT `1`-query attackers
  achieving exact advantage `1` against both the constant-zero family
  `fun key _ => List.replicate key.length false` (`1` block) and the XOR involution family
  `List.zipWith xor` (`2` blocks, canceling the key across two OFB chain steps despite `1`-query
  PRF perfection), refuting `SymmetricINDCPAOn` (`not_symmetricINDCPAOn_ofbWordEncrypt_constZero`,
  `not_symmetricINDCPAOn_ofbWordEncrypt_xor`).

## Main definitions

* `Cslib.Crypto.ofbBlockCollisionError`: OFB chain-collision upper bound `2 * K * (K + ℓ) / 2 ^ n`
  in `ℝ≥0`.
* `Cslib.Crypto.ofbKnownFunctionAdversary`, `Cslib.Crypto.ofbFixedPointAdversary`: block-level
  fixed-function (`= 1`) and random-function fixed-point (`= 2⁻ⁿ`) witnesses.
* `Cslib.Crypto.OFBWithinQueries`: concrete `(Q, B)` query-count and per-request block-count
  budget for word-level OFB CPA adversaries.
* `Cslib.Crypto.ofbWordSingleBlockAdversary`, `Cslib.Crypto.ofbWordTwoBlockInvolutionAdversary`:
  explicit word-level concrete break witnesses.

## Main results

* `Cslib.Crypto.isCostBounded_ofbKnownFunctionAdversary`,
  `Cslib.Crypto.advantage_ofbCpaGame_knownFunction_eq_one`,
  `Cslib.Crypto.isCostBounded_ofbFixedPointAdversary`,
  `Cslib.Crypto.advantage_ofbCpaGame_randomFunction_fixedPoint_eq`: block-level fixed-function
  break and non-zero random-function fixed-point lower bound.
* `Cslib.Crypto.isQueryBounded_ofbKeystreamQueries`,
  `Cslib.Crypto.isQueryBounded_ofbToPrfDistinguisher`,
  `Cslib.Crypto.ofbWord_indistinguishableWithin_queries`: word-level query upper bounds and
  query-only concrete transfer.
* `Cslib.Crypto.isOraclePPT_ofbWordSingleBlockAdversary`,
  `Cslib.Crypto.ofbWithinQueries_ofbWordSingleBlockAdversary`,
  `Cslib.Crypto.advantage_ofbWordCPAGame_constZero_eq_one`,
  `Cslib.Crypto.not_symmetricINDCPAOn_ofbWordEncrypt_constZero`,
  `Cslib.Crypto.isOraclePPT_ofbWordTwoBlockInvolutionAdversary`,
  `Cslib.Crypto.ofbWithinQueries_ofbWordTwoBlockInvolutionAdversary`,
  `Cslib.Crypto.advantage_ofbWordCPAGame_xorWordFamily_eq_one`,
  `Cslib.Crypto.not_symmetricINDCPAOn_ofbWordEncrypt_xor`: word-level adversary certificates and
  `= 1` refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2, pp. 181–182) and Exercise 5.15(b) (p. 212), which states no
  concrete bound; the concrete attacks and fixed-point lower bound here are original.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem bitString_add_one_ne_self {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    x + 1 ≠ x := by
  intro h
  have h1 : (1 : BitString n) = 0 := by
    simpa [add_comm] using congrArg (· + x) h
  have h0 := congrFun h1 ⟨0, hn⟩
  simp at h0

/-! ### Block-level collision term, fixed-function break, and fixed-point lower bound -/

/-- Block-level OFB chain-collision upper bound `2 * K * (K + ℓ) / 2 ^ n` in `ℝ≥0` for total
query-block budget `K` and per-query block cap `ℓ`. -/
@[expose] noncomputable def ofbBlockCollisionError (n K ℓ : ℕ) : ℝ≥0 :=
  2 * ((K : ℝ≥0) * (K + ℓ)) / 2 ^ n

/-- One-query `1`-block distinguisher against OFB instantiated with a known block function `g`:
queries `([0], [1])`, gets `(iv, cs)`, and checks whether the first ciphertext block equals
`g iv + 1`. -/
def ofbKnownFunctionAdversary {n : ℕ} (g : BitString n → BitString n) :
    BlockModeAdversary n := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [1])
  return decide (r.2.head? = some (g r.1 + 1))

/-- `ofbKnownFunctionAdversary g` satisfies `IsCostBounded (blockModeCost ℓ) 1` for every `ℓ`
(inadmissible `ℓ = 0` queries incur cost `0`). -/
theorem isCostBounded_ofbKnownFunctionAdversary {n ℓ : ℕ}
    (g : BitString n → BitString n) :
    OracleComp.IsCostBounded (blockModeCost ℓ) (ofbKnownFunctionAdversary g) 1 := by
  unfold ofbKnownFunctionAdversary ProbOracleComp.query
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ([0], [1])))
      fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  by_cases h : 1 ≤ ℓ <;> simp [blockModeCost, blockModeBlocks, h]

private theorem eval_ofbCpaGame_knownFunction {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) (b : Bool) :
    ofbCpaGame (fun _ : Unit => g) ℓ b (ofbKnownFunctionAdversary g) = PMF.pure b := by
  simp only [ofbCpaGame, blockModeCpaExperiment, ofbKnownFunctionAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure, blockModeSelect,
    List.length_singleton, hℓ, and_self, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ofbEncryptBlocks, ofbChain, List.length_singleton,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.head?_cons, Option.some.injEq,
      add_zero]
    have hfn : (fun iv : BitString n => PMF.pure (decide (g iv = g iv + 1))) =
        fun _ => PMF.pure false := by
      funext iv
      simp [(bitString_add_one_ne_self hn (g iv)).symm]
    rw [hfn, PMF.bind_const]
  · simp [ofbEncryptBlocks, ofbChain, PMF.bind_const]

/-- **Exact `= 1` fixed-function break:** for every `1 ≤ n`, `1 ≤ ℓ`, and fixed `g`,
`ofbKnownFunctionAdversary g` breaks `ofbCpaGame (fun _ : Unit => g) ℓ` with advantage `1`. -/
theorem advantage_ofbCpaGame_knownFunction_eq_one {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) :
    Game.advantage
        (ofbCpaGame (fun _ : Unit => g) ℓ false (ofbKnownFunctionAdversary g))
        (ofbCpaGame (fun _ : Unit => g) ℓ true (ofbKnownFunctionAdversary g)) = 1 := by
  rw [eval_ofbCpaGame_knownFunction hn hℓ g false,
    eval_ofbCpaGame_knownFunction hn hℓ g true]
  exact Game.advantage_pure_of_ne (by decide)

/-- One-query `2`-block fixed-point distinguisher against random-function OFB: queries
`([0, 0], [0, 1])`, gets `(iv, [c₀, c₁])`, and checks whether `c₀ = iv` and `c₁ = iv`. Under
a random function `f`, this holds if and only if `f iv = iv` when `b = false` (probability `2⁻ⁿ`)
and never holds when `b = true` (`1 ≤ n`). -/
def ofbFixedPointAdversary (n : ℕ) : BlockModeAdversary n := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec n) ([0, 0], [0, 1])
  return match r.2 with
    | [c₀, c₁] => decide (c₀ = r.1 ∧ c₁ = r.1)
    | _ => false

/-- `ofbFixedPointAdversary n` satisfies `IsCostBounded (blockModeCost ℓ) 2` for every `ℓ`
(inadmissible `ℓ < 2` queries incur cost `0`). -/
theorem isCostBounded_ofbFixedPointAdversary {n ℓ : ℕ} :
    OracleComp.IsCostBounded (blockModeCost ℓ) (ofbFixedPointAdversary n) 2 := by
  unfold ofbFixedPointAdversary ProbOracleComp.query
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ([0, 0], [0, 1])))
      fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  by_cases h : 2 ≤ ℓ <;> simp [blockModeCost, blockModeBlocks, h]

private theorem eval_ofbCpaGame_fixedPoint_true {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true (ofbFixedPointAdversary n) =
      PMF.pure false := by
  simp only [ofbCpaGame, blockModeCpaExperiment, ofbFixedPointAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure,
    blockModeSelect, List.length_cons, List.length_nil, hℓ, and_self,
    ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ofbEncryptBlocks, ofbChain, List.zipWith_cons_cons, List.zipWith_nil_left,
    add_zero]
  have hfalse : ∀ (f : BitString n → BitString n) (iv : BitString n),
      decide (f iv = iv ∧ f (f iv) + 1 = iv) = false := by
    intro f iv
    rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    rw [h1, h1] at h2
    exact bitString_add_one_ne_self hn iv h2
  have hfn : ∀ f : BitString n → BitString n,
      (fun iv : BitString n =>
        PMF.pure (decide (f iv = iv) && decide (f (f iv) + 1 = iv))) =
      fun _ => PMF.pure false := fun f => by
    funext iv
    simpa [Bool.decide_and] using congrArg PMF.pure (hfalse f iv)
  simp [hfn, PMF.bind_const]

private theorem eval_ofbCpaGame_fixedPoint_false_true {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false
        (ofbFixedPointAdversary n)) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hdec : ∀ (f : BitString n → BitString n) (iv : BitString n),
      decide (f iv = iv ∧ f (f iv) = iv) = decide (iv = f iv) := by
    intro f iv
    by_cases h : f iv = iv
    · simp [h]
    · simp [h, Ne.symm h]
  have heq :
      ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false (ofbFixedPointAdversary n) =
        (PMF.uniformOfFintype (BitString n)).bind fun iv =>
          (PMF.uniformOfFintype (BitString n → BitString n)).bind fun f =>
            PMF.pure (decide (iv = f iv)) := by
    rw [PMF.bind_comm]
    simp only [ofbCpaGame, blockModeCpaExperiment, ofbFixedPointAdversary,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure,
      blockModeSelect, List.length_cons, List.length_nil, hℓ, and_self,
      ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      ofbEncryptBlocks, ofbChain, List.zipWith_cons_cons, List.zipWith_nil_left,
      add_zero, Bool.false_eq_true, hdec]
  rw [heq]
  refine Probability.PMF.bind_apply_of_forall _ fun iv => ?_
  rw [Probability.PMF.eval_uniformOfFintype_pi_eq_const, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Random-function non-zero fixed-point lower bound (`= 2⁻ⁿ`):** for `1 ≤ n` and `2 ≤ ℓ`,
`ofbFixedPointAdversary n` achieves exact advantage `((2 : ℝ≥0) ^ n)⁻¹` against OFB mode
even when instantiated with a truly uniform random function, witnessing that the random-function
collision loss cannot vanish below `2⁻ⁿ`. -/
theorem advantage_ofbCpaGame_randomFunction_fixedPoint_eq {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    Game.advantage
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false
          (ofbFixedPointAdversary n))
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true
          (ofbFixedPointAdversary n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_ofbCpaGame_fixedPoint_true hn hℓ, Game.advantage_pure_false, Game.succProbability,
    eval_ofbCpaGame_fixedPoint_false_true hℓ]
  ennreal_to_nnreal

/-! ### Word-level query upper bounds and query-only concrete transfer -/

/-- Explicit oracle-query upper bound: `ofbKeystreamQueries n iv blocks` makes at most `blocks`
external oracle queries. -/
theorem isQueryBounded_ofbKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) :
    (ofbKeystreamQueries n iv blocks).IsQueryBounded blocks := by
  unfold ofbKeystreamQueries
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have h := OracleComp.IsCostBounded.iterate (step := ofbKeystreamStep n)
    (fun st => by
      unfold ofbKeystreamStep
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)))
    blocks (iv, [])
  rwa [Nat.mul_one] at h

/-- Explicit query-budget upper bound of `ofbToPrfDistinguisher`: if `adversary n []` makes at
most `Q` CPA requests and every admissible request has left message at most `B` blocks
(`m₀.length / n ≤ B`), then `ofbToPrfDistinguisher adversary bit n aux` makes at most `Q * B`
PRF oracle queries. -/
theorem isQueryBounded_ofbToPrfDistinguisher {adversary : OracleDistinguisher}
    (bit : Bool) (aux : List Bool) {n Q B : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hB : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        (undelimit request.2).length / n ≤ B) :
    ((ofbToPrfDistinguisher adversary bit) n aux).IsQueryBounded (Q * B) :=
  isQueryBounded_ivStreamToPrfDistinguisher (isQueryBounded_ofbKeystreamQueries n) bit aux hQ hB

/-- Concrete `(Q, B)` query-and-block resource predicate for word-level OFB CPA adversaries on
empty auxiliary input `[]`: at security parameter `n`, `adversary n []` makes at most `Q`
encryption queries and every query (including inadmissible ones) has left message containing at
most `B` `n`-bit blocks (`(undelimit request.2).length / n ≤ B`, which is vacuous at `n = 0`
under Lean's `x / 0 = 0` while `blockPairValid 0` already admits only `([], [])`). -/
@[expose] def OFBWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ r.2

/-- **Query-bounded concrete security transfer for word-level OFB (query-only, no running-time
bound):** against a function family whose `q`-query PRF advantage is at most `εPRF n q` under
`Game.WithinQueries`, every word-level OFB adversary within `OFBWithinQueries n (Q, B)` has CPA
advantage at most `2 * εPRF n (Q * B) + ofbBlockCollisionError n (Q * B) B`. Because
`isQueryBounded_ofbToPrfDistinguisher` certifies the reduction's query count internally, no
reduction-admissibility hypothesis is required. `OFBWithinQueries` bounds only queries and
blocks without charging running time or description size (`#4088`, `#5285`), so the combined bound
`2 * εPRF n (Q * B) + ofbBlockCollisionError n (Q * B) B` can be `< 1` only for `Q * B = 0` or
`(Q, B) = (1, 1)` with `n ≥ 3`; uniform strict oracle-PPT `SymmetricINDCPAOn` security lives in
`PseudorandomFunction.indcpa_ofbWordEncrypt`. -/
theorem ofbWord_indistinguishableWithin_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary false n))
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary true n))
      OFBWithinQueries
      (fun n r => 2 * εPRF n (r.1 * r.2) + ofbBlockCollisionError n (r.1 * r.2) r.2) := by
  intro n r adversary hadv
  have hle :
      Game.advantage
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt family) adversary false n))
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt family) adversary true n)) ≤
        Game.advantage
            (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
            (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n)) +
          Game.advantage
            (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n))
            (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) +
          ofbBlockCollisionError n (r.1 * r.2) r.2 := by
    apply NNReal.coe_le_coe.mp
    have h := advantage_ofbWordCPAGame_le hlen adversary hadv.1 hadv.2
    dsimp only [ofbBlockCollisionError]
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_mul]
    exact h.trans_eq (by ring)
  have hB : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        (undelimit request.2).length / n ≤ r.2 :=
    hadv.2.mono fun _ h _ => h
  have h0 := hPRF n (r.1 * r.2) (ofbToPrfDistinguisher adversary false)
    (isQueryBounded_ofbToPrfDistinguisher false [] hadv.1 hB)
  have h1 := hPRF n (r.1 * r.2) (ofbToPrfDistinguisher adversary true)
    (isQueryBounded_ofbToPrfDistinguisher true [] hadv.1 hB)
  calc
    Game.advantage _ _
        ≤ _ := hle
    _ ≤ εPRF n (r.1 * r.2) + εPRF n (r.1 * r.2) + ofbBlockCollisionError n (r.1 * r.2) r.2 := by
        gcongr
    _ = 2 * εPRF n (r.1 * r.2) + ofbBlockCollisionError n (r.1 * r.2) r.2 := by ring

/-! ### Word-level concrete breaks (`= 1`) -/

/-- Uniform `1`-query, `1`-block CPA adversary submitting `(0^n, 1^n)`, truncating the ciphertext
reply to `2 * n` bits (`List.take (2 * n)`), and returning bit `n` (`false` when short or
`n = 0`). -/
def ofbWordSingleBlockAdversary : OracleDistinguisher :=
  fun n _ => do
    let ct ← List.take (2 * n) <$> ProbOracleComp.query ((), encProd encBits encBits
      (List.replicate n false, List.replicate n true))
    return (ct.drop n).headD false

/-- `ofbWordSingleBlockAdversary` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ofbWordSingleBlockAdversary :
    IsOraclePPT encBool ofbWordSingleBlockAdversary := by
  have _ : ComputableInPolyTime (fun n : ℕ =>
      encProd encBits encBits (List.replicate n false, List.replicate n true))
      encUnary encBits := by
    realize_ppt
  realize_ppt [ofbWordSingleBlockAdversary]

/-- `ofbWordSingleBlockAdversary` satisfies `OFBWithinQueries n (1, 1)` for every `n`. -/
theorem ofbWithinQueries_ofbWordSingleBlockAdversary (n : ℕ) :
    OFBWithinQueries n (1, 1) ofbWordSingleBlockAdversary := by
  refine ⟨?_, ?_⟩
  · unfold ofbWordSingleBlockAdversary
    exact OracleComp.IsCostBounded.bind
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · unfold ofbWordSingleBlockAdversary
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => OracleComp.QueriesSatisfy.pure _
    simpa only [undelimit_encProd_encBits, List.length_replicate] using
      Nat.div_le_of_le_mul (Nat.mul_one n).ge

private theorem ofbWordKeystream_constZero {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool}
    (hk : k.length = n) :
    ofbWordKeystream (fun key _ => List.replicate key.length false) n k iv (n / n) =
      List.replicate n false := by
  have hstep : ∀ st : List Bool × List Bool,
      ofbWordStep (fun key _ => List.replicate key.length false) n k st =
        (List.replicate n false, st.2 ++ List.replicate n false) := by
    intro st
    simp [ofbWordStep, hk]
  rw [Nat.div_self hn]
  simp [ofbWordKeystream, hstep]

private theorem eval_symmetricCPAGameOn_constZero {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
      (ofbWordEncrypt fun key _ => List.replicate key.length false)
      ofbWordSingleBlockAdversary b n) = PMF.pure b := by
  have hvalid : blockPairValid n (List.replicate n false) (List.replicate n true) = true := by
    simp [blockPairValid]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure b)]
  simp only [symmetricCPAGameOn, ofbWordSingleBlockAdversary, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, symmetricCPAReplyOn_encProd, hvalid, ↓reduceIte,
    ProbOracleComp.run_pure, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [ofbWordEncrypt, ivStreamEncrypt, ivModeEncrypt, ProbComp.eval_map,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, pmf_norm]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure b)]
  refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
  have hivlen : iv.length = n := BitString.length_of_mem_support_uniformList hiv
  have hzb : List.zipWith xor (List.replicate n false) (List.replicate n b) =
      List.replicate n b := by
    simpa only [List.length_replicate] using
      BitString.zipWith_xor_replicate_false_left (List.replicate n b)
  have hif : (if b = true then List.replicate n true else List.replicate n false) =
      List.replicate n b := by
    cases b <;> rfl
  rw [hif, List.length_replicate, ofbWordKeystream_constZero hn hklen, hzb,
    List.take_of_length_le (by simp [hivlen, two_mul]),
    List.drop_append_of_le_length hivlen.symm.le, List.drop_of_length_le hivlen.le,
    List.nil_append]
  cases n with
  | zero => omega
  | succ m => cases b <;> simp [List.replicate_succ]

private theorem not_symmetricINDCPAOn_of_eq_one
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)} {adv : OracleDistinguisher}
    (hppt : IsOraclePPT encBool adv)
    (h1 : ∀ n, 1 ≤ n → Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        encrypt adv false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        encrypt adv true n)) = 1) :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList encrypt := fun h =>
  not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, h1⟩) (h adv hppt)

/-- **Exact `= 1` constant-zero break:** for every `1 ≤ n`, `ofbWordSingleBlockAdversary`
breaks `ofbWordEncrypt (fun key _ => List.replicate key.length false)` with exact CPA advantage
`1`. -/
theorem advantage_ofbWordCPAGame_constZero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt fun key _ => List.replicate key.length false)
          ofbWordSingleBlockAdversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt fun key _ => List.replicate key.length false)
          ofbWordSingleBlockAdversary true n)) = 1 := by
  rw [eval_symmetricCPAGameOn_constZero hn false, eval_symmetricCPAGameOn_constZero hn true]
  exact Game.advantage_pure_of_ne (by decide)

/-- Refutes asymptotic `SymmetricINDCPAOn` security of
`ofbWordEncrypt (fun key _ => List.replicate key.length false)`. -/
theorem not_symmetricINDCPAOn_ofbWordEncrypt_constZero :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ofbWordEncrypt fun key _ => List.replicate key.length false) :=
  not_symmetricINDCPAOn_of_eq_one isOraclePPT_ofbWordSingleBlockAdversary
    fun _ hn => advantage_ofbWordCPAGame_constZero_eq_one hn

/-- Uniform `1`-query, `2`-block involution adversary against `ofbWordEncrypt (List.zipWith xor)`:
submits `(0^n ++ 0^n, 0^n ++ 1^n)`, truncates the reply to `3 * n` bits (`List.take (3 * n)`), and
compares the initial value `ct.take n` with the second ciphertext block `ct.drop (2 * n)`. -/
def ofbWordTwoBlockInvolutionAdversary : OracleDistinguisher :=
  fun n _ => do
    let ct ← List.take (3 * n) <$> ProbOracleComp.query ((), encProd encBits encBits
      (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true))
    return (ct.take n == ct.drop (2 * n))

/-- `ofbWordTwoBlockInvolutionAdversary` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ofbWordTwoBlockInvolutionAdversary :
    IsOraclePPT encBool ofbWordTwoBlockInvolutionAdversary := by
  have _ : ComputableInPolyTime (fun n : ℕ =>
      encProd encBits encBits
        (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true))
      encUnary encBits := by
    realize_ppt
  realize_ppt [ofbWordTwoBlockInvolutionAdversary]

/-- `ofbWordTwoBlockInvolutionAdversary` satisfies `OFBWithinQueries n (1, 2)` for every `n`. -/
theorem ofbWithinQueries_ofbWordTwoBlockInvolutionAdversary (n : ℕ) :
    OFBWithinQueries n (1, 2) ofbWordTwoBlockInvolutionAdversary := by
  refine ⟨?_, ?_⟩
  · unfold ofbWordTwoBlockInvolutionAdversary
    exact OracleComp.IsCostBounded.bind
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · unfold ofbWordTwoBlockInvolutionAdversary
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => OracleComp.QueriesSatisfy.pure _
    simpa only [undelimit_encProd_encBits, List.length_replicate] using
      Nat.div_le_of_le_mul (Nat.mul_comm 2 n).le

private theorem ofbWordKeystream_xorWordFamily {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool}
    (hk : k.length = n) (hiv : iv.length = n) :
    ofbWordKeystream (List.zipWith xor) n k iv ((2 * n) / n) = List.zipWith xor k iv ++ iv := by
  have h1 : (List.zipWith xor k iv).length = n := by simp [hk, hiv]
  have hcancel : List.zipWith xor k (List.zipWith xor k iv) = iv :=
    BitString.zipWith_xor_self_left k iv (hk.trans hiv.symm)
  rw [Nat.mul_div_left 2 hn]
  simp only [ofbWordKeystream, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    ofbWordStep, List.nil_append]
  rw [List.take_of_length_le h1.le, hcancel, List.take_of_length_le hiv.le]

private theorem eval_symmetricCPAGameOn_xorWordFamily {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
      (ofbWordEncrypt (List.zipWith xor)) ofbWordTwoBlockInvolutionAdversary b n) =
      PMF.pure (!b) := by
  have hvalid : blockPairValid n (List.replicate (2 * n) false)
      (List.replicate n false ++ List.replicate n true) = true := by
    simp [blockPairValid, two_mul]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure (!b))]
  simp only [symmetricCPAGameOn, ofbWordTwoBlockInvolutionAdversary, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, symmetricCPAReplyOn_encProd, hvalid, ↓reduceIte,
    ProbOracleComp.run_pure, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [ofbWordEncrypt, ivStreamEncrypt, ivModeEncrypt, ProbComp.eval_map,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, pmf_norm]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure (!b))]
  refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
  have hivlen : iv.length = n := BitString.length_of_mem_support_uniformList hiv
  have hx1len : (List.zipWith xor k iv).length = n := by simp [hklen, hivlen]
  set c₂ := List.zipWith xor iv (List.replicate n b)
  have hif : (if b = true then List.replicate n false ++ List.replicate n true
      else List.replicate (2 * n) false) =
      List.replicate n false ++ List.replicate n b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, two_mul, List.replicate_add]
    · rfl
  have hmsglen : (List.replicate n false ++ List.replicate n b).length = 2 * n := by
    simp [two_mul]
  have hlen3 : (iv ++ (List.zipWith xor k iv ++ c₂)).length ≤ 3 * n := by
    simp only [c₂, List.length_append, List.length_zipWith, List.length_replicate, hivlen, hx1len,
      min_self]
    omega
  have htake : (iv ++ (List.zipWith xor k iv ++ c₂)).take n = iv := by
    rw [← hivlen, List.take_left]
  have hdrop : (iv ++ (List.zipWith xor k iv ++ c₂)).drop (2 * n) = c₂ := by
    rw [two_mul, ← List.drop_drop, ← hivlen, List.drop_left, hivlen, ← hx1len, List.drop_left]
  rw [hif, hmsglen, ofbWordKeystream_xorWordFamily hn hklen hivlen,
    List.zipWith_append (by simp [hx1len]),
    show List.zipWith xor (List.zipWith xor k iv) (List.replicate n false) =
      List.zipWith xor k iv by
      simpa only [hx1len, List.length_replicate] using
        BitString.zipWith_xor_replicate_false_right (List.zipWith xor k iv)]
  change PMF.pure ((List.take (3 * n) (iv ++ (List.zipWith xor k iv ++ c₂))).take n ==
    (List.take (3 * n) (iv ++ (List.zipWith xor k iv ++ c₂))).drop (2 * n)) = PMF.pure (!b)
  rw [List.take_of_length_le hlen3, htake, hdrop]
  cases b
  · have hc₂eq : c₂ = iv := by
      simpa only [c₂, hivlen, List.length_replicate] using
        BitString.zipWith_xor_replicate_false_right iv
    simp [hc₂eq]
  · have hivne : iv ≠ [] := by intro h; simp [h] at hivlen; omega
    have hc₂ne : iv ≠ c₂ := by
      simpa only [c₂, hivlen, List.length_replicate] using
        (BitString.zipWith_xor_replicate_true_ne_right iv hivne).symm
    simp [beq_eq_false_iff_ne.mpr hc₂ne]

/-- **Exact `= 1` two-block OFB involution break:** for every `1 ≤ n`,
`ofbWordTwoBlockInvolutionAdversary` breaks `ofbWordEncrypt (List.zipWith xor)` with exact CPA
advantage `1`. -/
theorem advantage_ofbWordCPAGame_xorWordFamily_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt (List.zipWith xor)) ofbWordTwoBlockInvolutionAdversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt (List.zipWith xor)) ofbWordTwoBlockInvolutionAdversary true n)) = 1 := by
  rw [eval_symmetricCPAGameOn_xorWordFamily hn false,
    eval_symmetricCPAGameOn_xorWordFamily hn true]
  exact Game.advantage_pure_of_ne (by decide)

/-- Refutes asymptotic `SymmetricINDCPAOn` security of `ofbWordEncrypt (List.zipWith xor)`. -/
theorem not_symmetricINDCPAOn_ofbWordEncrypt_xor :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ofbWordEncrypt (List.zipWith xor)) :=
  not_symmetricINDCPAOn_of_eq_one isOraclePPT_ofbWordTwoBlockInvolutionAdversary
    fun _ hn => advantage_ofbWordCPAGame_xorWordFamily_eq_one hn

end Cslib.Crypto
