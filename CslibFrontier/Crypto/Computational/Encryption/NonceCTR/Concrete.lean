/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Finite
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Query-only concrete transfer for nonce-based counter mode

Provides a query-only / information-theoretic concrete `Game.IndistinguishableWithin` transfer for
`Cslib.Crypto.nonceCTRCipher` over an arbitrary key-length schedule `keyLen : ℕ → ℕ`.

This is **not** the computational Theorem 5.6 of [BonehShoup2023] (which lives in
`Cslib.Crypto.PseudorandomFunction.indcpa_nonceCTR` in
`CslibFrontier/Crypto/Computational/Encryption/NonceCTR.lean`): `NonceCTRWithinQueries` and
`Game.WithinQueries` bound oracle query counts and message block counts without charging running
time or adversary description size (finite-control computational oracle bounds remain tracked in
`#5285`).

**Key-length barrier under `Game.WithinQueries`:** when keys are locked to `n` bits (`keyLen = id`,
i.e., `prfRealGame id family`), an unbounded `2`-query key-enumeration distinguisher querying `0^n`
and `1^n` forces `εPRF n q ≥ 1 - 1 / 2 ^ n ≥ 1 / 2` for every `family`, every `n ≥ 1`, and every
`q ≥ 2`, collapsing `2 * εPRF n (r.1 * r.2) ≥ 1` on every multi-query or multi-block budget
`r.1 * r.2 ≥ 2` (leaving `< 1` only for `n = 0`, `r.1 * r.2 = 0`, or `r = (1, 1)`). Parameterizing
`nonceCTR_indistinguishableWithin_queries` over `keyLen : ℕ → ℕ` (with `BitString.sampleList
(keyLen n)` and `PRF.realExperiment`) lifts this barrier so information-theoretically `k`-wise
independent families (such as `3`-wise independent Boolean affine hashing with `keyLen n =
n * n + n`) achieve `εPRF n q = 0` and exact `0 < 1` CPA bounds on multi-query and multi-block
budgets `2 ≤ r.1 * r.2 ≤ k`.

* `nonceCTR_indistinguishableWithin_queries`: if the `keyLen n`-bit-keyed finite family induced by
  `family` at block width `n` is `Game.IndistinguishableWithin`-secure against `q`-query word
  distinguishers with error `εPRF n q`, then every CPA adversary making at most `r.1` queries, each
  with a left message of at most `r.2` blocks, has advantage at most `2 * εPRF n (r.1 * r.2)`
  against `nonceCTRCipher` keyed by `BitString.sampleList (keyLen n)`. The query count of the
  reduction is proved (`isQueryBounded_nonceCTRToPRF`), so the statement takes no hypothesis about
  the reduction.

The counter-overlap attack on the unscaled variant refutes every query-bounded bound below `1`:
compose `Game.IndistinguishableWithin.not_of_lt` with
`nonceCTRWithinQueries_unscaledNonceCTRAdversary` and
`advantage_cpaExperiment_unscaledNonceCTRAdversary`.

## Main definitions

* `Cslib.Crypto.NonceCTRWithinQueries`: at most `r.1` CPA queries, each decodable query having a
  left message of at most `r.2` blocks of `n` bits.

## Main results

* `Cslib.Crypto.nonceCTR_indistinguishableWithin_queries`
* `Cslib.Crypto.nonceCTRWithinQueries_unscaledNonceCTRAdversary`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed p. 202) and Section 5.5.2 (Theorem 5.6 and (5.32), printed
  pp. 203-204), for the underlying nonce-CTR construction and exact reduction identity; the
  key-length-generalized query-only `Game.IndistinguishableWithin` transfer here is original.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-- Query-count and block-count resource bound for CPA adversaries against nonce-based counter
mode: at parameter `n`, the adversary makes at most `r.1` CPA queries on empty auxiliary input, and
the left message of every decodable query has at most `r.2` blocks of `n` bits (at `n = 0`,
`pair.msg₀.length / 0 = 0 ≤ r.2` while `blockPairValid 0` admits only `([], [])`). -/
@[expose] def NonceCTRWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => ∀ pair d nonce,
      NonceCipher.unitCPACodec.decodeQuery request = some (pair, d, nonce) →
        pair.msg₀.length / n ≤ r.2

private theorem eval_realExperiment_keyLen
    {family : List Bool → List Bool → List Bool} {keyLen : ℕ → ℕ}
    (hlen : ∀ n key query, key.length = keyLen n → query.length = n →
      (family key query).length = n)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (PRF.realExperiment
        (fun (k : BitString (keyLen n)) (x : BitString n) =>
          BitString.ofList n (family (List.ofFn k) (List.ofFn x)))
        ((OracleCodec.bitString n).adapt (A n []))) =
      ProbComp.eval (do
        let key ← BitString.sampleList (keyLen n)
        (A n []).run fun req => pure (prfOracle family n key req.2)) := by
  simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, OracleCodec.run_adapt,
    functionOracle_bitString, Function.comp_def, randomFunctionOracle_keyed (hlen n)]

/-- **Query-only concrete transfer for nonce-based counter mode** (information-theoretic /
query-bounded, not the computational Theorem 5.6 of [BonehShoup2023], which lives in
`Cslib.Crypto.PseudorandomFunction.indcpa_nonceCTR`; finite-control computational oracle bounds
are tracked in `#5285`). For any key-length schedule `keyLen : ℕ → ℕ` and word family `family`
mapping `n`-bit inputs to `n`-bit outputs under `keyLen n`-bit keys, if the `keyLen n`-bit-keyed
PRF experiment has `q`-query advantage at most `εPRF n q` against word distinguishers under
`Game.WithinQueries`, then every CPA adversary in `NonceCTRWithinQueries n r` has advantage at most
`2 * εPRF n (r.1 * r.2)` against `nonceCTRCipher` keyed by `BitString.sampleList (keyLen n)`.

At `keyLen = id` (`n`-bit keys), exhaustive key enumeration forces `εPRF n q ≥ 1 - 1 / 2 ^ n` for
all `n ≥ 1` and `q ≥ 2`, making `2 * εPRF n (r.1 * r.2) ≥ 1` on every multi-query or multi-block
budget `r.1 * r.2 ≥ 2`; choosing `keyLen n > n` admits `k`-wise independent families with
`εPRF n q = 0` and exact `0 < 1` CPA bounds on `2 ≤ r.1 * r.2 ≤ k`. -/
theorem nonceCTR_indistinguishableWithin_queries
    (family : List Bool → List Bool → List Bool)
    (keyLen : ℕ → ℕ)
    (hlen : ∀ n key query, key.length = keyLen n → query.length = n →
      (family key query).length = n)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (PRF.realExperiment
        (fun (k : BitString (keyLen n)) (x : BitString n) =>
          BitString.ofList n (family (List.ofFn k) (List.ofFn x)))
        ((OracleCodec.bitString n).adapt (adversary n []))))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList (keyLen n)) (nonceCTRValid nonceLen n)
        (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList (keyLen n)) (nonceCTRValid nonceLen n)
        (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      NonceCTRWithinQueries (fun n r => 2 * εPRF n (r.1 * r.2)) := by
  intro n r adversary hadv
  rw [advantage_cpaExperiment_nonceCTRCipher_eq_two_mul_of_keyGen
      (fun k hk query hq => hlen n k query
        (BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hk)) hq)
      (hs n) adversary,
    ← eval_realExperiment_keyLen hlen]
  exact mul_le_mul_of_nonneg_left (hPRF n _ (nonceCTRToPRF nonceLen adversary)
    (isQueryBounded_nonceCTRToPRF nonceLen [] hadv.1 hadv.2)) zero_le

/-- `unscaledNonceCTRAdversary` satisfies `NonceCTRWithinQueries n (2, 2)` for every `n`: it makes
at most `2` CPA queries, each with a `2 * n`-bit left message (`≤ 2` blocks of `n` bits). -/
theorem nonceCTRWithinQueries_unscaledNonceCTRAdversary (n : ℕ) :
    NonceCTRWithinQueries n (2, 2) unscaledNonceCTRAdversary := by
  refine ⟨isQueryBounded_unscaledNonceCTRAdversary n [], ?_⟩
  dsimp only [unscaledNonceCTRAdversary]
  refine OracleComp.QueriesSatisfy.bind
    ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
    fun _ => OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => .pure _
  all_goals
    intro pair d nonce h
    change NonceCipher.unitCPACodec.decodeQuery
      (NonceCipher.unitCPACodec.encodeQuery (⟨_, _⟩, (), _)) = some (pair, d, nonce) at h
    rw [OracleCodec.decodeQuery_encodeQuery] at h
    cases h
    simpa only [List.length_replicate] using Nat.div_le_of_le_mul (Nat.mul_comm 2 n).le

end Cslib.Crypto
