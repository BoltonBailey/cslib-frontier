/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Computational.NaorReingold
public import CslibFrontier.Crypto.Computational.DiffieHellman.Order
public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.UniversalHash.MultiSample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational security of the Naor–Reingold PRF from DDH

This module completes the efficient lazy-sampling Decisional Diffie–Hellman (`DDH`) reduction and
the universal-hash bit-string pseudorandom-function bridge for the Naor–Reingold PRF over a
`PrimeOrderGroupFamily` ([BonehShoup2023], Section 10.11, Exercises 10.4, 10.8, 10.11, pp. 424–426,
and Section 4.10, Exercise 4.18, p. 172; [NaorReingold2004], Section 4.1, Construction 4.1,
Theorem 4.1, Lemma 4.2, Construction 4.2, Theorem 4.3, and Remark 4.2):

1. **Inverse-order bound from `DDH`:** `DDH.negligible_expected_inv_order`, imported from
   `CslibFrontier.Crypto.Computational.DiffieHellman.Order`, makes the setup-averaged inverse group
   order negligible; it bounds the hashed-PRF error terms below.
2. **Word-level adaptive group-PRF games and lazy-sampling `IsOraclePPT` DDH reduction:**
   `naorReingoldFrontierOracle` memoizes `ddhFixedUWordRerandomize` only on the `k`-bit prefixes
   queried by an `OracleDistinguisher` and evaluates the remaining suffix via
   `naorReingoldWordSuffix`. Choosing `k ← sampleDyadicIndex (inLen n)` yields the uniform strict
   PPT DDH distinguisher `naorReingoldToDDHDistinguisher`, proving both quantitative single-
   distinguisher bounds and asymptotic security under `F.DDH setup` alone: for the keys drawn with
   the fair-coin sampler `sampleNaorReingoldExp` (`DDH.negligible_naorReingoldProbGame`), through
   the ideal-sampling step with exactly uniform keys (`DDH.negligible_naorReingoldWordGame_ideal`).
3. **Universal-hash bit-string Naor–Reingold PRF (after [NaorReingold2004], not checked):**
   composing `naorReingoldWordEval` with `linearHashKDF` under a public universal-hash seed
   (`F.withSeed` and `F.seededSetup`) maps a uniform group element to an `outLen n`-bit string
   that is jointly close to uniform with the public seed, with error bounded by the Leftover Hash
   Lemma; a multi-query Leftover Hash Lemma bound via `IsTwoUniversal.leftover_hash_pi` yields
   adaptive bit-string PRF security for exponents drawn with the fair-coin sampler
   (`DDH.negligible_naorReingoldHashedProbGame`), through the ideal-key-sampling steps with exactly
   uniform exponents (`DDH.negligible_naorReingoldHashedGame_ideal`,
   `DDH.negligible_naorReingoldHashedGame_ideal_const`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.sampleNaorReingoldExp`: executable modular exponent sampler
  with statistical slack `n + (F.encDesc d).length`.
* `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldWordRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldProbRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldWordIdealGame`: setup-parameterized word-level
  adaptive Naor–Reingold group-PRF experiments.
* `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldFrontierOracle`: memoized prefix DDH
  rerandomization followed by `naorReingoldWordSuffix`.
* `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldDescToDDHDistinguisher`: single-challenge
  uniform strict PPT DDH distinguisher constructed from an adaptive PRF distinguisher that reads the
  group parameters; `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldToDDHDistinguisher` is its
  instance for an `OracleDistinguisher`, which reads them encoded.
* `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldHashedWordEval`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldHashedRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldHashedProbRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldHashedGroupIdealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldHashedIdealGame`: universal-hash bit-string
  Naor–Reingold evaluation and setup-parameterized PRF experiments.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_naorReingoldDescToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_naorReingoldToDDHDistinguisher`: uniform strict PPT
  certificates for both distinguishers from any oracle PPT distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_naorReingoldProbRealGame_wordRealGame_le`:
  modular-sampling bound between the fair-coin and the exactly uniform keys of the group-PRF.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_naorReingoldProbGame`: asymptotic adaptive
  security of the Naor–Reingold group-PRF with fair-coin keys under `F.DDH setup`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_naorReingoldHashedWordEval`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_naorReingoldHashedIdeal_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedProbGame`: polynomial-time
  evaluation, multi-query Leftover Hash Lemma bound, and asymptotic bit-string PRF security with
  fair-coin exponents.

## Ideal-sampling steps

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_naorReingoldWordGame_ideal`: asymptotic
  security for `naorReingoldWordRealGame`, whose keys are drawn exactly uniformly. Consumed by
  `DDH.negligible_naorReingoldProbGame` and `CslibFrontier/Crypto/Protocols/OPRF/FIPR/PRF.lean`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedGame_ideal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedGame_ideal_const`:
  asymptotic security of the hashed bit-string PRF for `naorReingoldHashedRealGame`, whose
  exponents are drawn exactly uniformly. `DDH.negligible_naorReingoldHashedProbGame` consumes the
  first, and `CslibFrontier/Crypto/Computational/NaorReingold/PRF.lean` consumes both.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.10 (Exercise 4.18, p. 172) and Section 10.11
  (Exercises 10.4, 10.8, and 10.11, pp. 424–426).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Construction 4.1, Theorem 4.1, Lemma 4.2,
  Construction 4.2, Theorem 4.3, and Remark 4.2); locators not checked.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.PMF Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (F : PrimeOrderGroupFamily)

private instance carrier_finite (F : PrimeOrderGroupFamily) (d : F.Desc) : Finite (F.Carrier d) :=
  Finite.of_surjective _ (F.smul_generator_surjective d)

/-! ### Word-level Naor–Reingold group-PRF games and prefix hybrids -/

/-- Sample a nearly-uniform modular exponent modulo `F.order d` via `F.sampleExp` with
`n + (F.encDesc d).length` statistical slack bits so that the statistical error
`1 / 2 ^ (n + |encDesc d|)` offsets polynomial query counts depending on `|encDesc d|`
(original). -/
@[expose] noncomputable def sampleNaorReingoldExp (n : ℕ) (d : F.Desc) : ProbComp ℕ :=
  F.sampleExp (n + (F.encDesc d).length) d

/-- Every value supported by `sampleNaorReingoldExp` is strictly less than `F.order d`. -/
theorem lt_order_of_mem_support_sampleNaorReingoldExp {n : ℕ} {d : F.Desc} {v : ℕ}
    (hv : v ∈ (ProbComp.eval (F.sampleNaorReingoldExp n d)).support) :
    v < F.order d := by
  simp only [sampleNaorReingoldExp, sampleExp, ProbComp.eval_sampleModNat,
    PMF.mem_support_map_iff] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact Nat.mod_lt _ (F.prime_order d).pos

/-- Projected to `ZMod (F.order d)`, `sampleNaorReingoldExp n d` has law
`F.sampleModZModLaw (n + (F.encDesc d).length) d`. -/
theorem map_natCast_eval_sampleNaorReingoldExp (n : ℕ) (d : F.Desc) :
    (ProbComp.eval (F.sampleNaorReingoldExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)) =
      F.sampleModZModLaw (n + (F.encDesc d).length) d := by
  simp only [sampleNaorReingoldExp, sampleExp, sampleModZModLaw, encNat_apply,
    ← Nat.size_eq_bits_len]
  rw [Nat.add_comm (n + (F.encDesc d).length)]

/-- `sampleNaorReingoldExp` is uniform strict PPT in `(n, d)`. -/
@[fun_prop]
theorem isPPTOn_sampleNaorReingoldExp {α : Type} {input : α ↪ List Bool}
    {param : α → ℕ} {desc : α → F.Desc}
    (hparam : ComputableInPolyTime param input encUnary)
    (hdesc : ComputableInPolyTime desc input F.encDesc) :
    IsPPTOn input encNat (fun a => F.sampleNaorReingoldExp (param a) (desc a)) := by
  fun_prop [sampleNaorReingoldExp]

/-- Deterministic word-level oracle wrapper encoding `fn : BitString m → F.Carrier d` on valid
`m`-bit queries and returning `[]` on malformed queries. -/
@[expose] def naorReingoldFunctionOracle (d : F.Desc) {m : ℕ} (fn : BitString m → F.Carrier d)
    (query : List Bool) : List Bool :=
  if query.length = m then F.encode d (fn (BitString.ofList m query)) else []

/-- Run a randomized word-level oracle program against `naorReingoldFunctionOracle d fn`. -/
private noncomputable def naorReingoldWordRun (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (prog : FunctionOracleComp Unit Bool) (fn : BitString m → F.Carrier d) : PMF Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldFunctionOracle d fn request.2))
    prog

/-- Setup-parameterized real Naor–Reingold group-PRF game with exact uniform `ZMod (F.order d)`
exponents ([BonehShoup2023], Exercise 10.4, p. 424; [NaorReingold2004], Construction 4.1 &
Theorem 4.1). -/
@[expose] noncomputable def naorReingoldWordRealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α₀ ← PMF.uniformOfFintype (ZMod (F.order d))
  let α ← PMF.uniformOfFintype (Fin (inLen n) → ZMod (F.order d))
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldFunctionOracle d (F.naorReingoldEval d α₀ α) request.2))
    (adversary n (F.encDesc d))

/-- Setup-parameterized executable Naor–Reingold group-PRF real game sampling modular exponents via
`sampleNaorReingoldExp` (original). -/
@[expose] noncomputable def naorReingoldProbRealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  ProbComp.eval (do
    let α₀ ← F.sampleNaorReingoldExp n d
    let αs ← OracleComp.replicate (inLen n) (F.sampleNaorReingoldExp n d)
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun request =>
        pure (if request.2.length = inLen n then
          F.naorReingoldWordEval d α₀ αs request.2 else []))
      (adversary n (F.encDesc d)))

/-- Setup-parameterized ideal random group-function game against `OracleDistinguisher`
([BonehShoup2023], Exercise 10.4, p. 424; [NaorReingold2004], Theorem 4.1). -/
@[expose] noncomputable def naorReingoldWordIdealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let B ← PMF.uniformOfFintype (BitString (inLen n) → ZMod (F.order d))
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldFunctionOracle d (fun x => B x • F.generator d) request.2))
    (adversary n (F.encDesc d))

private noncomputable def naorReingoldWordHybridAt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m k : ℕ) (prog : FunctionOracleComp Unit Bool) : Game := do
  let B ← PMF.uniformOfFintype (BitString k → ZMod (F.order d))
  let α ← PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  naorReingoldWordRun F d prog fun x => F.naorReingoldHybridEval d k B α x

private noncomputable def naorReingoldWordLevelTest (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (k : ℕ) (hk : k < m) (prog : FunctionOracleComp Unit Bool) :
    F.Carrier d → (BitString k → F.Carrier d × F.Carrier d) → PMF Bool :=
  fun _ T => (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun α =>
    naorReingoldWordRun F d prog (F.naorReingoldTableEval d k hk T α)

/-! ### Lazy-sampling frontier oracle and `IsOraclePPT` DDH distinguisher -/

/-- Association-list cache mapping queried `k`-bit prefixes to encoded group-element pairs. -/
abbrev NaorReingoldCache := List (List Bool × (List Bool × List Bool))

/-- Encoding of `NaorReingoldCache`. -/
@[expose] def naorReingoldCacheEncoding : NaorReingoldCache ↪ List Bool :=
  encList (encProd encBits (encProd encBits encBits))

/-- Executable rerandomized pair sampler for `naorReingoldFrontierOracle`: draw two exponents via
`sampleNaorReingoldExp` and apply `ddhFixedUWordRerandomize`. -/
@[expose] noncomputable def sampleNaorReingoldPair (n : ℕ) (d : F.Desc) (u v w : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let σ ← F.sampleNaorReingoldExp n d
  let τ ← F.sampleNaorReingoldExp n d
  return F.ddhFixedUWordRerandomize d u v w σ τ

/-- Stateful level-`k` frontier oracle for Naor–Reingold ([BonehShoup2023], Exercises 10.4(b) &
4.18(b); [NaorReingold2004], Theorem 4.1): on a valid `m`-bit query, memoize a freshly
rerandomized DDH pair on `query.take k`, select the `query[k]` child, and evaluate the remaining
suffix with `naorReingoldWordSuffix`. Malformed queries return `[]` without modifying the cache. -/
@[expose] noncomputable def naorReingoldFrontierOracle (n m k : ℕ) (d : F.Desc) (u v w : List Bool)
    (αs : List ℕ) (query : List Bool) : StateT NaorReingoldCache ProbComp (List Bool) :=
  fun cache =>
    if query.length = m then do
      let (vw, cache') ← memoize (fun _ : List Bool => F.sampleNaorReingoldPair n d u v w)
        (query.take k) cache
      let child := if query.getD k false then vw.2 else vw.1
      return (F.naorReingoldWordSuffix d child αs (query.drop (k + 1)), cache')
    else pure ([], cache)

/-- Single-challenge uniform strict PPT DDH distinguisher constructed from an adaptive PRF
distinguisher `adv` that reads the group parameters directly: sample a hybrid level
`k ← sampleDyadicIndex (inLen n)`, draw suffix exponents `αs`, and run `adv n d` against
`naorReingoldFrontierOracle`, given the encodings of the three DDH elements, from an empty cache
([BonehShoup2023], Exercises 10.4(b) & 10.11; [NaorReingold2004], Theorem 4.1). -/
@[expose] noncomputable def naorReingoldDescToDDHDistinguisher (inLen : ℕ → ℕ)
    (adv : ℕ → F.Desc → FunctionOracleComp Unit Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let m := inLen n
    let k ← ProbComp.sampleDyadicIndex m
    if k < m then do
      let αs ← OracleComp.replicate (m - (k + 1)) (F.sampleNaorReingoldExp n d)
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
          (fun request => F.naorReingoldFrontierOracle n m k d
            (F.encode d u) (F.encode d v) (F.encode d w) αs request.2))
        (adv n d)).run []
    else pure false

/-- `naorReingoldDescToDDHDistinguisher` for an `OracleDistinguisher`, which reads the encoded
group parameters `F.encDesc d`. -/
@[expose] noncomputable def naorReingoldToDDHDistinguisher (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) : F.DDHDistinguisher :=
  F.naorReingoldDescToDDHDistinguisher inLen fun n d => adversary n (F.encDesc d)

/-- Uniform strict PPT evaluation of `naorReingoldFrontierOracle`. -/
theorem isPPTOn_naorReingoldFrontierOracle {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {param m k : α → ℕ} {desc : α → F.Desc} {u v w : α → List Bool}
    {αs : α → List ℕ} {query : α → List Bool} {cache : α → NaorReingoldCache}
    (hparam : ComputableInPolyTime param input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hk : ComputableInPolyTime k input encUnary)
    (hdesc : ComputableInPolyTime desc input F.encDesc)
    (hu : ComputableInPolyTime u input encBits)
    (hv : ComputableInPolyTime v input encBits)
    (hw : ComputableInPolyTime w input encBits)
    (hαs : ComputableInPolyTime αs input (encList encNat))
    (hquery : ComputableInPolyTime query input encBits)
    (hcache : ComputableInPolyTime cache input naorReingoldCacheEncoding) :
    IsPPTOn input (encProd encBits naorReingoldCacheEncoding)
      (fun a => F.naorReingoldFrontierOracle (param a) (m a) (k a) (desc a)
        (u a) (v a) (w a) (αs a) (query a) (cache a)) := by
  have _ := F.computableInPolyTime_naorReingoldWordSuffix
  realize_ppt [naorReingoldFrontierOracle, sampleNaorReingoldPair, naorReingoldCacheEncoding]

attribute [local fun_prop] isPPTOn_naorReingoldFrontierOracle

/-- Single-query cache invariant and output/cache growth bound for `naorReingoldFrontierOracle`. -/
theorem naorReingoldFrontierOracle_preserve (F : PrimeOrderGroupFamily) {cE eE : ℕ}
    (hE : ∀ (d : F.Desc) (x : F.Carrier d),
      (F.encode d x).length ≤ cE * ((F.encDesc d).length + 1) ^ eE)
    (n m k : ℕ) (d : F.Desc) (u v w : F.Carrier d) (αs : List ℕ) (query : List Bool)
    (cache : NaorReingoldCache) (result : List Bool × NaorReingoldCache)
    (hcache : ∀ entry ∈ cache, ∃ x₁ x₂ : F.Carrier d, entry.2 = (F.encode d x₁, F.encode d x₂))
    (hresult : result ∈ (ProbComp.eval (F.naorReingoldFrontierOracle n m k d
      (F.encode d u) (F.encode d v) (F.encode d w) αs query cache)).support) :
    (∀ entry ∈ result.2, ∃ x₁ x₂ : F.Carrier d, entry.2 = (F.encode d x₁, F.encode d x₂)) ∧
      result.1.length ≤ cE * ((F.encDesc d).length + 1) ^ eE ∧
      (naorReingoldCacheEncoding result.2).length ≤ (naorReingoldCacheEncoding cache).length +
        (4 * query.length + 6 * (cE * ((F.encDesc d).length + 1) ^ eE) + 7) := by
  let elemBound : ℕ := cE * ((F.encDesc d).length + 1) ^ eE
  unfold naorReingoldFrontierOracle at hresult
  by_cases hq : query.length = m
  · simp only [hq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize]
      at hresult
    supp_cases hresult with ⟨⟨vw, cache'⟩, hvw, rfl⟩
    let dist : List Bool → PMF (List Bool × List Bool) := fun _ =>
      ProbComp.eval (F.sampleNaorReingoldPair n d (F.encode d u) (F.encode d v) (F.encode d w))
    have hpair_enc : ∀ vw ∈ (dist (query.take k)).support,
        ∃ x₁ x₂ : F.Carrier d, vw = (F.encode d x₁, F.encode d x₂) := by
      rintro vw0 hvw0
      dsimp only [dist, sampleNaorReingoldPair] at hvw0
      supp_cases hvw0 with ⟨σ, _, τ, _, rfl⟩
      exact ⟨_, _, F.ddhFixedUWordRerandomize_encode _ _ _ _ σ τ⟩
    obtain ⟨⟨x₁, x₂, hvw_eq⟩, hcache'⟩ := RandomOracle.memoize_invariant dist
      (fun _ vw => ∃ x₁ x₂ : F.Carrier d, vw = (F.encode d x₁, F.encode d x₂))
      (query.take k) cache hcache hpair_enc (vw, cache') hvw
    have hgrowth := memoize_cache_growth_le encBits (encProd encBits encBits) dist
      (query.take k) cache (3 * elemBound + 2)
      (fun val hval => by
        obtain ⟨y₁, y₂, rfl⟩ := hpair_enc val hval
        simp only [length_encProd, encBits_apply, elemBound]
        have := hE d y₁
        have := hE d y₂
        omega)
      (vw, cache') hvw
    refine ⟨hcache', ?_, ?_⟩
    · dsimp only at hvw_eq
      rw [hvw_eq]
      cases query.getD k false <;> simp [F.naorReingoldWordSuffix_encode, hE]
    · dsimp only [naorReingoldCacheEncoding, encMemoCache, encBits_apply, elemBound] at hgrowth ⊢
      rw [List.length_take] at hgrowth
      lia
  · simp only [hq, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    subst result
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- **`naorReingoldDescToDDHDistinguisher` is uniform strict PPT** whenever `inLen` is computable
in polynomial time in unary and `adv` is oracle PPT on the security parameter and group
parameters. -/
theorem isPPT_naorReingoldDescToDDHDistinguisher
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adv : ℕ → F.Desc → FunctionOracleComp Unit Bool}
    (hadv : IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => adv p.1 p.2)) :
    (naorReingoldDescToDDHDistinguisher F inLen adv).IsPPT := by
  obtain ⟨cE, eE, hE⟩ := F.exists_length_encode_le
  let callerEnc : ((F.DDHInput × ℕ) × List ℕ) ↪ List Bool :=
    encProd (encProd F.encDDHInput encUnary) (encList encNat)
  let resources (caller : (F.DDHInput × ℕ) × List ℕ) (query : List Bool) : ℕ :=
    4 * query.length + 6 * (cE * ((F.encDesc caller.1.1.groupParameters).length + 1) ^ eE) + 7
  have hrun : IsPPTOn callerEnc (encProd encBool naorReingoldCacheEncoding)
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifFin r))
            (fun request => F.naorReingoldFrontierOracle caller.1.1.secParam
              (inLen caller.1.1.secParam) caller.1.2 caller.1.1.groupParameters
              (F.encode caller.1.1.groupParameters caller.1.1.leftPublic)
              (F.encode caller.1.1.groupParameters caller.1.1.rightPublic)
              (F.encode caller.1.1.groupParameters caller.1.1.candidateShared)
              caller.2 request.2))
          (adv caller.1.1.secParam caller.1.1.groupParameters)).run []) := by
    refine hadv.isPPTOn_runState (operationEncoding := encFinEnum Unit)
      (prepare := fun caller : (F.DDHInput × ℕ) × List ℕ =>
        (caller.1.1.secParam, caller.1.1.groupParameters))
      (resources := resources) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun caller cache => ∀ entry ∈ cache,
        ∃ x₁ x₂ : F.Carrier caller.1.1.groupParameters,
          entry.2 = (F.encode caller.1.1.groupParameters x₁,
            F.encode caller.1.1.groupParameters x₂))
      (by simp) (by dsimp only [resources]; fun_prop) ?_
    intro caller request cache hcache result hresult
    obtain ⟨hcache', hlen, hgrowth⟩ := F.naorReingoldFrontierOracle_preserve hE
      caller.1.1.secParam (inLen caller.1.1.secParam) caller.1.2 caller.1.1.groupParameters
      caller.1.1.leftPublic caller.1.1.rightPublic caller.1.1.candidateShared
      caller.2 request.2 cache result hcache hresult
    exact ⟨hcache', hlen.trans (by dsimp only [resources]; lia), hgrowth⟩
  dsimp only [callerEnc] at hrun
  realize_ppt [DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, naorReingoldDescToDDHDistinguisher]

private theorem isOraclePPTOn_adversary_encDesc {F : PrimeOrderGroupFamily}
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encProd encUnary F.encDesc) encBool
      (fun p => adversary p.1 (F.encDesc p.2)) :=
  hadversary.on.preprocess (prepare := fun p : ℕ × F.Desc => (p.1, F.encDesc p.2)) (by fun_prop)

/-- **`naorReingoldToDDHDistinguisher` is uniform strict PPT** whenever `inLen` is computable in
polynomial time in unary and `adversary` satisfies `IsOraclePPT encBool` ([BonehShoup2023],
Exercise 10.4(b); [NaorReingold2004], Theorem 4.1). -/
theorem isPPT_naorReingoldToDDHDistinguisher {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    (F.naorReingoldToDDHDistinguisher inLen adversary).IsPPT :=
  isPPT_naorReingoldDescToDDHDistinguisher F hinLen (isOraclePPTOn_adversary_encDesc hadversary)

/-! ### Quantitative and asymptotic DDH security of the Naor–Reingold group-PRF -/

private theorem closeTo_sampleModZModLaw (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      (F.sampleModZModLaw (n + (F.encDesc d).length) d)
      ((1 / (2 : ℝ≥0) ^ (n + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) :=
  closeTo_of_dist_le (by simpa using F.dist_sampleModZModLaw_le _ d)

private theorem eval_sampleNaorReingoldExp_eq_map_val (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    ProbComp.eval (F.sampleNaorReingoldExp n d) =
      (F.sampleModZModLaw (n + (F.encDesc d).length) d).map ZMod.val := by
  rw [← F.map_natCast_eval_sampleNaorReingoldExp n d, PMF.map_comp]
  symm
  refine (map_congr_on_support _ _ id fun x hx => ?_).trans (PMF.map_id _)
  dsimp only [Function.comp_apply, id_eq]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (F.lt_order_of_mem_support_sampleNaorReingoldExp hx)]

private theorem eval_replicate_sampleNaorReingoldExp_eq_iid (F : PrimeOrderGroupFamily)
    (n count : ℕ) (d : F.Desc) :
    ProbComp.eval (OracleComp.replicate count (F.sampleNaorReingoldExp n d)) =
      (PMF.iid (F.sampleModZModLaw (n + (F.encDesc d).length) d) count).map
        (fun s => List.ofFn fun j => (s j).val) := by
  rw [ProbComp.eval_replicate_iid, eval_sampleNaorReingoldExp_eq_map_val, PMF.iid_map, PMF.map_comp]
  rfl

private noncomputable def frontierLevelWithExpLaw (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m k : ℕ) (prog : FunctionOracleComp Unit Bool) (u v w : List Bool)
    (expLaw : PMF (ZMod (F.order d))) : PMF Bool :=
  (PMF.iid expLaw (m - (k + 1))).bind fun suffix =>
    (ProbOracleComp.runWith (fun request cache =>
      if request.2.length = m then
        (memoize (fun _ : List Bool => expLaw.bind fun σ => expLaw.map fun τ =>
            F.ddhFixedUWordRerandomize d u v w σ.val τ.val) (request.2.take k) cache).map
          fun vw => (F.naorReingoldWordSuffix d
            (if request.2.getD k false then vw.1.2 else vw.1.1)
            (List.ofFn fun j => (suffix j).val) (request.2.drop (k + 1)), vw.2)
      else PMF.pure ([], cache)) prog []).map Prod.fst

private theorem interpret_wordFiltered_eq_memoize_map {K V S : Type} [Fintype K] [Finite V]
    (keyMap : K ↪ List Bool) (valMap : V → S) (distK : K → PMF V)
    (sample' : List Bool → PMF S) (hsample : ∀ k : K, sample' (keyMap k) = (distK k).map valMap)
    {m : ℕ} (extractKey : List Bool → K) (extractRaw : List Bool → List Bool)
    (hkey : ∀ {xs : List Bool}, xs.length = m → keyMap (extractKey xs) = extractRaw xs)
    (post : List Bool → S → List Bool) (prog : FunctionOracleComp Unit Bool) :
    ((PMF.pi distK).bind fun T =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (if request.2.length = m then post request.2 (valMap (T (extractKey request.2)))
            else []))
        prog) =
    (ProbOracleComp.runWith (fun (request : Unit × List Bool) (cache : List (List Bool × S)) =>
      if request.2.length = m then
        (memoize sample' (extractRaw request.2) cache).map fun res => (post request.2 res.1, res.2)
      else PMF.pure ([], cache)) prog []).map Prod.fst := by
  classical
  let adapter (xs : List Bool) : ProbOracleComp (fun _ : K => S) (List Bool) :=
    if xs.length = m then post xs <$> ProbOracleComp.query (extractKey xs) else pure []
  have h := RandomOracle.interpret_prob_eq_memoize_map keyMap valMap distK sample' hsample
    (ProbOracleComp.simulate (fun request : Unit × List Bool => adapter request.2) prog)
  have heager (T : K → V) (xs : List Bool) :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun key => PMF.pure (valMap (T key)))
        (adapter xs) =
      PMF.pure (if xs.length = m then post xs (valMap (T (extractKey xs))) else []) := by
    by_cases hq : xs.length = m <;>
      simp [adapter, hq, OracleComp.interpret_map, ProbOracleComp.interpret_query, pmf_norm]
  have hstep (xs : List Bool) :
      OracleComp.interpret
        (OracleComp.sumHandler (fun r => StateT.lift (ProbComp.unifOracle r))
          fun key => memoize sample' (keyMap key))
        (adapter xs) = fun cache =>
        if xs.length = m then
          (memoize sample' (extractRaw xs) cache).map fun res => (post xs res.1, res.2)
        else PMF.pure ([], cache) := by
    funext cache
    by_cases hq : xs.length = m
    · simp only [adapter, hq, ↓reduceIte, OracleComp.interpret_map, ProbOracleComp.interpret_query,
        hkey hq]
      rfl
    · simp only [adapter, hq, ↓reduceIte, OracleComp.interpret_pure]
      rfl
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simpa only [ProbOracleComp.interpret_simulate, heager, hstep, PMF.monad_bind_eq_bind] using h

private theorem frontierLevelWithExpLaw_uniform_eq_multi (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (k : ℕ) (hk : k < m) (prog : FunctionOracleComp Unit Bool) (u₀ v₀ w₀ : F.Carrier d) :
    frontierLevelWithExpLaw F d m k prog (F.encode d u₀) (F.encode d v₀) (F.encode d w₀)
      (PMF.uniformOfFintype (ZMod (F.order d))) =
      (F.multiDDHRerandomizeLaw d (BitString k) u₀ v₀ w₀).bind
        (naorReingoldWordLevelTest F d k hk prog u₀) := by
  let valMap := Prod.map (F.encode d) (F.encode d)
  let μ := PMF.uniformOfFintype (ZMod (F.order d))
  have hpairLaw : (μ.bind fun σ => μ.map fun τ =>
        F.ddhFixedUWordRerandomize d (F.encode d u₀) (F.encode d v₀) (F.encode d w₀) σ.val τ.val) =
      (F.ddhFixedURerandomizeLaw d u₀ v₀ w₀).map valMap := by
    simp only [μ, ddhFixedURerandomizeLaw, pmf_norm, PMF.map, valMap, Prod.map,
      F.ddhFixedUWordRerandomize_encode, ZMod.natCast_zmod_val]
  have hpi : PMF.pi (fun _ : BitString k => F.ddhFixedURerandomizeLaw d u₀ v₀ w₀) =
      F.multiDDHRerandomizeLaw d (BitString k) u₀ v₀ w₀ := by
    rw [show F.ddhFixedURerandomizeLaw d u₀ v₀ w₀ =
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map
          fun p => F.ddhFixedURerandomize d u₀ v₀ w₀ p.1 p.2 by
      simpa only [ddhFixedURerandomizeLaw, pmf_norm, ← PMF.bind_pure_comp] using
        PMF.uniformOfFintype_bind_map (F.ddhFixedURerandomize d u₀ v₀ w₀),
      PMF.pi_map, PMF.pi_uniformOfFintype, multiDDHRerandomizeLaw]
  let e : Fin (k + 1) ⊕ Fin (m - (k + 1)) ≃ Fin m :=
    (finSumFinEquiv (m := k + 1) (n := m - (k + 1))).trans (finCongr (Nat.add_sub_of_le hk))
  let emb : Fin (m - (k + 1)) ↪ Fin m := ⟨fun j => e (.inr j), e.injective.comp Sum.inr_injective⟩
  unfold frontierLevelWithExpLaw naorReingoldWordLevelTest
  rw [hpairLaw, iid_uniformOfFintype, ← PMF.uniformOfFintype_pi_map_comp_embedding emb,
    PMF.bind_map]
  symm
  pmf_swap with α
  rw [← hpi]
  refine Eq.trans ?_ (interpret_wordFiltered_eq_memoize_map (m := m)
    ⟨List.ofFn, List.ofFn_injective⟩ valMap
    (fun _ : BitString k => F.ddhFixedURerandomizeLaw d u₀ v₀ w₀)
    (fun _ => (F.ddhFixedURerandomizeLaw d u₀ v₀ w₀).map valMap) (fun _ => rfl)
    (fun xs => BitString.zeroExtend (d' := k) (BitString.ofList m xs)) (fun xs => xs.take k)
    (fun {xs} hxs => List.ext_getElem (by simp [hxs, Nat.min_eq_left hk.le]) fun i h₁ _ => by
      simp only [Function.Embedding.coeFn_mk, List.length_ofFn] at h₁
      simp [BitString.zeroExtend, show i < m by omega, BitString.ofList,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < xs.length by omega)])
    (fun xs vw => F.naorReingoldWordSuffix d (if xs.getD k false then vw.2 else vw.1)
      (List.ofFn fun j => (α (emb j)).val) (xs.drop (k + 1))) prog)
  congr 1 with T : 1
  dsimp only [naorReingoldWordRun]
  congr 1 with q : 1
  rcases q with _ | ⟨_, xs⟩
  · rfl
  · dsimp only [OracleComp.sumHandler, naorReingoldFunctionOracle]
    by_cases hq : xs.length = m
    · simp only [hq, ↓reduceIte, valMap, Prod.map, ← apply_ite (F.encode d),
        naorReingoldWordSuffix, F.smul_encode, naorReingoldTableEval]
      congr 3
      rw [naorReingoldProdNat_cast, Nat.cast_one, one_mul,
        show (List.ofFn fun j => (α (emb j)).val).zip (xs.drop (k + 1)) =
          List.ofFn fun j : Fin (m - (k + 1)) =>
            ((α (emb j)).val, BitString.ofList m xs (emb j)) from
          List.ext_getElem (by simp [hq]) fun j _ h₂ => by
            simp only [List.length_ofFn] at h₂
            simp [emb, e, BitString.ofList, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show k + 1 + j < xs.length by omega)],
        List.map_ofFn, List.prod_ofFn, naorReingoldSuffixExp, ← Equiv.prod_comp e,
        Fintype.prod_sum_type, Finset.prod_eq_one fun i _ => by
          simp [Nat.not_le.mpr (show (e (.inl i)).val < k + 1 from i.isLt)], one_mul]
      exact Finset.prod_congr rfl fun j _ => by simp [emb, e]
    · simp [hq]

private noncomputable def naorReingoldDescRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adv : ℕ → F.Desc → FunctionOracleComp Unit Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α₀ ← PMF.uniformOfFintype (ZMod (F.order d))
  let α ← PMF.uniformOfFintype (Fin (inLen n) → ZMod (F.order d))
  naorReingoldWordRun F d (adv n d) (F.naorReingoldEval d α₀ α)

private noncomputable def naorReingoldDescIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adv : ℕ → F.Desc → FunctionOracleComp Unit Bool) (n : ℕ) : Game := do
  let d ← setup n
  let B ← PMF.uniformOfFintype (BitString (inLen n) → ZMod (F.order d))
  naorReingoldWordRun F d (adv n d) (fun x => B x • F.generator d)

private theorem eval_naorReingoldDescToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (inLen : ℕ → ℕ) (adv : ℕ → F.Desc → FunctionOracleComp Unit Bool) (n : ℕ)
    (d : F.Desc) (u v w : F.Carrier d) :
    ProbComp.eval (naorReingoldDescToDDHDistinguisher F inLen adv n d u v w) =
      (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
        if i.val < inLen n then
          frontierLevelWithExpLaw F d (inLen n) i.val (adv n d) (F.encode d u) (F.encode d v)
            (F.encode d w) (F.sampleModZModLaw (n + (F.encDesc d).length) d)
        else PMF.pure false := by
  simp only [naorReingoldDescToDDHDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  congr 1 with i : 1
  by_cases hk : i.val < inLen n
  · simp only [Function.comp_apply, hk, ↓reduceIte, frontierLevelWithExpLaw, ProbComp.eval_bind,
      ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
      eval_replicate_sampleNaorReingoldExp_eq_iid F n (inLen n - (i.val + 1)) d, pmf_norm]
    congr 1 with suffix : 1
    refine congrArg (PMF.map Prod.fst)
      (congrArg (fun h => ProbOracleComp.runWith h _ []) (funext₂ fun request cache => ?_))
    by_cases hq : request.2.length = inLen n <;>
      simp [naorReingoldFrontierOracle, hq, sampleNaorReingoldPair,
        eval_sampleNaorReingoldExp_eq_map_val F n d, pmf_norm, PMF.map]
  · simp [Function.comp_apply, hk]

private theorem bind_ite_comm {α β γ : Type} (μ : PMF α) (ν : PMF γ) (p : γ → Prop)
    [DecidablePred p] (f : α → γ → PMF β) (fallback : PMF β) :
    (μ.bind fun a => ν.bind fun c => if p c then f a c else fallback) =
      (ν.bind fun c => if p c then μ.bind fun a => f a c else fallback) := by
  pmf_swap with c
  by_cases hc : p c <;> simp [hc, PMF.bind_const]

private theorem advantage_naorReingoldDescGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adv : ℕ → F.Desc → FunctionOracleComp Unit Bool) (n : ℕ)
    (Q : F.Desc → ℕ) {ε : ℝ≥0}
    (hQ : ∀ d ∈ (setup n).support, (adv n d).IsQueryBounded (Q d))
    (hε : ∀ d ∈ (setup n).support,
      ((inLen n + 2 * Q d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.encDesc d).length) ≤ ε) :
    Game.advantage
      (naorReingoldDescRealGame F setup inLen adv n)
      (naorReingoldDescIdealGame F setup inLen adv n) ≤
      (dyadicSize (inLen n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup (naorReingoldDescToDDHDistinguisher F inLen adv) n)
          (F.ddhRandomGame setup (naorReingoldDescToDDHDistinguisher F inLen adv) n) +
          2 * ε +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := by
  let H k := (setup n).bind fun d => naorReingoldWordHybridAt F d (inLen n) k (adv n d)
  let avg (g : ℕ → Game) := (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
    if i.val < inLen n then g i.val else PMF.pure false
  refine ((congrArg₂ Game.advantage (x' := H 0) (y' := H (inLen n)) ?_ ?_).trans
      (Game.advantage_hybrid_average H (inLen n) (dyadicSize (inLen n)) (lt_dyadicSize _).le)
    ).trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · refine congrArg (setup n).bind <| funext fun d => Eq.symm ?_
    unfold naorReingoldWordHybridAt
    relabel_uniform (Equiv.funUnique (BitString 0) (ZMod (F.order d))).symm with α₀
    simp only [naorReingoldHybridEval, naorReingoldSuffixExp_zero]
    rfl
  · refine congrArg (setup n).bind <| funext fun d => Eq.symm ?_
    simp [naorReingoldWordHybridAt, naorReingoldHybridEval, PMF.bind_const]
  let exactDDH (law : (d : F.Desc) → PMF _) := avg fun k => (setup n).bind fun d =>
    (law d).bind fun (u, v, w) => frontierLevelWithExpLaw F d (inLen n) k (adv n d)
      (F.encode d u) (F.encode d v) (F.encode d w) (PMF.uniformOfFintype (ZMod (F.order d)))
  have hEqReal : avg H = exactDDH F.ddhRealTupleLaw :=
    congrArg (PMF.uniformOfFintype _).bind <| funext fun i => by
      by_cases hk : i.val < inLen n <;> simp only [hk, ↓reduceIte]
      refine congrArg (setup n).bind <| funext fun d => ?_
      simp only [frontierLevelWithExpLaw_uniform_eq_multi F d i.val hk (adv n d),
        F.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d (BitString i.val)]
      exact (F.multiDDHRealTupleLaw_bind_naorReingoldTableEval d i.val hk _).symm
  have hExactRandom : Game.advantage (exactDDH F.ddhRandomTupleLaw) (avg (H ·.succ)) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    Game.advantage_bind_le_nnreal _ _ _ fun i => by
      by_cases hk : i.val < inLen n <;> simp only [hk, ↓reduceIte, Game.advantage_self, zero_le]
      refine F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d => ?_
      simp only [frontierLevelWithExpLaw_uniform_eq_multi F d i.val hk (adv n d),
        naorReingoldWordHybridAt, PMF.monad_bind_eq_bind]
      rw [← F.multiDDHRandomTupleLaw_bind_naorReingoldTableEval d i.val hk]
      exact (congrArg (Game.advantage _) (PMF.bind_const _ _).symm).trans_le
        (F.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d (BitString i.val) _)
  have hApprox (law : (d : F.Desc) → PMF (F.Carrier d × F.Carrier d × F.Carrier d)) :
      Game.advantage (exactDDH law) ((setup n).bind fun d => (law d).bind fun (u, v, w) =>
        ProbComp.eval (naorReingoldDescToDDHDistinguisher F inLen adv n d u v w)) ≤ ε := by
    simp only [exactDDH, avg, eval_naorReingoldDescToDDHDistinguisher F inLen adv n,
      bind_ite_comm (law _), bind_ite_comm (setup n), frontierLevelWithExpLaw]
    peel_binds i
    by_cases hk : i.val < inLen n <;> simp only [hk, ↓reduceIte, Game.advantage_self, zero_le]
    peel_binds d t
    have hμ := closeTo_sampleModZModLaw F n d
    have hpair := hμ.bind fun σ _ => hμ.map fun τ => F.ddhFixedUWordRerandomize d
      (F.encode d t.1) (F.encode d t.2.1) (F.encode d t.2.2) σ.val τ.val
    refine Game.closeTo_iff_advantage_le.mp <|
      ((hμ.iid _).bind fun _ _ => (ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (fun req cache => by
          by_cases hq : req.2.length = inLen n <;> simp only [hq, ↓reduceIte]
          · exact (closeTo_memoize _ _ (req.2.take i.val) cache hpair).map _
          · exact (CloseTo.refl _).mono zero_le)
        (hQ d d_mem) []).map Prod.fst).mono ?_
    norm_cast
    refine ((add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le) _).trans_eq ?_).trans (hε d d_mem)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp only [ddhRealGame_eq, ddhRandomGame_eq, Game.withSetup,
    ← F.ddhRealTupleLaw_bind_eq, ← F.ddhRandomTupleLaw_bind_eq]
  game_trans using [hEqReal, hApprox F.ddhRealTupleLaw, le_rfl, hApprox F.ddhRandomTupleLaw,
    hExactRandom]

private theorem advantage_probNaorReingold_le (F : PrimeOrderGroupFamily)
    (n m : ℕ) (d : F.Desc) (prog : FunctionOracleComp Unit Bool) (post : List Bool → List Bool) :
    Game.advantage
      (ProbComp.eval (do
        let α₀ ← F.sampleNaorReingoldExp n d
        let αs ← OracleComp.replicate m (F.sampleNaorReingoldExp n d)
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin fun request =>
            pure (if request.2.length = m then
              post (F.naorReingoldWordEval d α₀ αs request.2)
            else []))
          prog))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun α =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun request =>
              PMF.pure (if request.2.length = m then
                post (F.encode d (F.naorReingoldEval d α₀ α (BitString.ofList m request.2)))
              else []))
            prog) ≤ ((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  let detRun : ZMod (F.order d) × (Fin m → ZMod (F.order d)) → PMF Bool := fun p =>
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (if request.2.length = m then
          post (F.encode d (F.naorReingoldEval d p.1 p.2 (BitString.ofList m request.2)))
        else []))
      prog
  have hμ := (closeTo_sampleModZModLaw F n d).symm.mono <| ENNReal.coe_le_coe.mpr <|
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n _))
  refine Eq.trans_le (congrArg₂ Game.advantage ?_ ?_)
    (Game.advantage_bind_le_of_closeTo
      ((hμ.bind fun α₀ _ => (hμ.iid m).map (α₀, ·)).mono ?_) detRun)
  · simp only [ProbOracleComp.eval_interpret, eval_sampleNaorReingoldExp_eq_map_val F n d,
      eval_replicate_sampleNaorReingoldExp_eq_iid F n m d, pmf_norm]
    pmf_swap with α₀ α
    congr 1 with q : 1
    rcases q with _ | request
    · rfl
    · dsimp only [OracleComp.sumHandler, detRun]
      by_cases hq : request.2.length = m
      · have heval := F.naorReingoldWordEval_eq_encode d α₀.val (fun i => (α i).val)
          (BitString.ofList m request.2)
        simp only [ZMod.natCast_zmod_val, BitString.ofFn_ofList hq] at heval
        simp [hq, heval]
      · simp [hq]
  · simp only [← iid_uniformOfFintype, pmf_norm, detRun]
  · norm_cast
    simp only [Nat.cast_add, Nat.cast_one]
    ring_nf
    rfl

/-- **Modular-sampling distance between `naorReingoldProbRealGame` and `naorReingoldWordRealGame`**:
replacing `(inLen n + 1)` calls to `sampleNaorReingoldExp` by exact uniform `ZMod (F.order d)`
exponents changes the output distribution by at most `(inLen n + 1) / 2 ^ n`. -/
theorem advantage_naorReingoldProbRealGame_wordRealGame_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordRealGame setup inLen adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  simp only [naorReingoldProbRealGame, naorReingoldWordRealGame, naorReingoldFunctionOracle,
    PMF.monad_bind_eq_bind]
  peel_binds d
  simpa only [id_eq] using
    advantage_probNaorReingold_le F n (inLen n) d (adversary n (F.encDesc d)) id

/-- Concrete DDH-to-group-Naor–Reingold PRF advantage bound for uniform `ZMod (F.order d)`
exponents (`naorReingoldWordRealGame` vs. `naorReingoldWordIdealGame`). -/
theorem advantage_naorReingoldWordGame_le (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ)
    (Q : F.Desc → ℕ) {ε : ℝ≥0}
    (hQ : ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded (Q d))
    (hε : ∀ d ∈ (setup n).support,
      ((inLen n + 2 * Q d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.encDesc d).length) ≤ ε) :
    Game.advantage
      (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      (dyadicSize (inLen n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
          2 * ε +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) :=
  advantage_naorReingoldDescGame_le F setup inLen (fun n d => adversary n (F.encDesc d)) n Q hQ hε

private theorem DDH.negligible_naorReingoldDescGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adv : ℕ → F.Desc → FunctionOracleComp Unit Bool}
    (hadv : IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => adv p.1 p.2)) :
    Negligible fun n =>
      Game.advantage
        (naorReingoldDescRealGame F setup inLen adv n)
        (naorReingoldDescIdealGame F setup inLen adv n) := by
  obtain ⟨cQ, eQ, hQb⟩ := hadv.query_bounds
  obtain ⟨C, hC⟩ :=
    (show PolynomiallyBounded fun L => (L + 1) ^ eQ by fun_prop).exists_le_mul_two_pow
  let Q (n : ℕ) (d : F.Desc) : ℕ := cQ * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ eQ
  have hε_supp (n : ℕ) (d : F.Desc) (_ : d ∈ (setup n).support) :
      ((inLen n + 2 * Q n d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.encDesc d).length) ≤
        ((inLen n + 2 * cQ * C * (2 * n + 6) ^ eQ : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ n := by
    let L := (F.encDesc d).length
    have hlen : (encProd encUnary F.encDesc (n, d)).length + 1 ≤ (2 * n + 6) * (L + 1) := by
      simp only [length_encProd, encUnary_apply, List.length_replicate, Nat.add_mul]
      have : 2 * n ≤ 2 * n * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
      omega
    have hQd_le : Q n d ≤ cQ * C * (2 * n + 6) ^ eQ * 2 ^ L := by
      calc Q n d ≤ cQ * ((2 * n + 6) * (L + 1)) ^ eQ := by dsimp only [Q]; gcongr
        _ = cQ * ((2 * n + 6) ^ eQ * (L + 1) ^ eQ) := by rw [Nat.mul_pow]
        _ ≤ cQ * ((2 * n + 6) ^ eQ * (C * 2 ^ L)) := by gcongr; exact hC L
        _ = cQ * C * (2 * n + 6) ^ eQ * 2 ^ L := by ring
    have hnum_le : inLen n + 2 * Q n d ≤ (inLen n + 2 * cQ * C * (2 * n + 6) ^ eQ) * 2 ^ L := by
      have := Nat.le_mul_of_pos_right (inLen n) (Nat.two_pow_pos L)
      rw [Nat.add_mul]
      nlinarith
    rw [pow_add]
    refine (div_le_div_of_nonneg_right
      (by exact_mod_cast hnum_le : _ ≤ ((inLen n + 2 * cQ * C * (2 * n + 6) ^ eQ : ℕ) : ℝ≥0) *
        (2 : ℝ≥0) ^ L) (by positivity)).trans_eq ?_
    rw [mul_div_mul_right _ _ (by positivity), div_eq_mul_inv, ← inv_pow]
  have hddh_neg := hDDH _ (isPPT_naorReingoldDescToDDHDistinguisher F hinLen hadv)
  have hinv_neg := hDDH.negligible_expected_inv_order
  negligible using fun n =>
    advantage_naorReingoldDescGame_le F setup inLen adv n (Q n) (fun d _ => (hQb (n, d)).1)
      (hε_supp n)

/-- Ideal-sampling step toward [BonehShoup2023], Exercise 10.4 (p. 424), not the cited result: if
`F.DDH setup` holds and `inLen` is computable in polynomial time in unary, no `IsOraclePPT`
adversary can distinguish `naorReingoldWordRealGame`, whose keys are drawn exactly uniformly from
`ZMod (F.order d)`, from `naorReingoldWordIdealGame` with non-negligible advantage. The theorem for
the keys drawn with the fair-coin sampler `sampleNaorReingoldExp` is
`DDH.negligible_naorReingoldProbGame`, which uses this one. -/
theorem DDH.negligible_naorReingoldWordGame_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldWordRealGame setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) := by
  exact hDDH.negligible_naorReingoldDescGame hinLen (isOraclePPTOn_adversary_encDesc hadversary)

/-- **Asymptotic DDH security of the executable Naor–Reingold group-PRF
(`naorReingoldProbRealGame`)** ([BonehShoup2023], Exercise 10.4; [NaorReingold2004], Theorem 4.1):
if `F.DDH setup` holds and `inLen` is computable in polynomial time in unary, no `IsOraclePPT`
adversary can distinguish `naorReingoldProbRealGame` from `naorReingoldWordIdealGame` with
non-negligible advantage. -/
theorem DDH.negligible_naorReingoldProbGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldProbRealGame setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) := by
  refine negligible_of_le
    ((show Negligible fun n => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n by negligible).add
      (hDDH.negligible_naorReingoldWordGame_ideal hinLen hadversary)) fun n => ?_
  game_trans using
    [F.advantage_naorReingoldProbRealGame_wordRealGame_le setup inLen adversary n, le_rfl]

/-! ### Universal-hash bit-string Naor–Reingold PRF -/

/-- Word-level universal-hash Naor–Reingold evaluation (paraphrase of [NaorReingold2004],
Section 4.1, Construction 4.2): evaluate `naorReingoldWordEval` and hash the resulting encoded
group element into `{0, 1}^{outLen}` with `linearHashKDF`. -/
@[expose] def naorReingoldHashedWordEval (outLen : ℕ) (bound : F.Desc → ℕ) (d : F.Desc)
    (seed : List Bool) (α₀ : ℕ) (αs : List ℕ) (xs : List Bool) : List Bool :=
  F.linearHashKDF (fun _ => outLen) bound ((d, seed), F.naorReingoldWordEval d α₀ αs xs)

/-- `naorReingoldHashedWordEval` always outputs `outLen` bits. -/
@[simp] theorem length_naorReingoldHashedWordEval (outLen : ℕ) (bound : F.Desc → ℕ)
    (d : F.Desc) (seed : List Bool) (α₀ : ℕ) (αs : List ℕ) (xs : List Bool) :
    (F.naorReingoldHashedWordEval outLen bound d seed α₀ αs xs).length = outLen := by
  simp [naorReingoldHashedWordEval]

/-- `naorReingoldHashedWordEval` is computable in polynomial time when `outLen` is given in unary
and `bound` is computable in polynomial time in unary from `d`. -/
theorem computableInPolyTime_naorReingoldHashedWordEval {bound : F.Desc → ℕ}
    (hbound : ComputableInPolyTime bound F.encDesc encUnary) :
    ComputableInPolyTime
      (fun input : ℕ × F.Desc × List Bool × ℕ × List ℕ × List Bool =>
        F.naorReingoldHashedWordEval input.1 bound input.2.1 input.2.2.1 input.2.2.2.1
          input.2.2.2.2.1 input.2.2.2.2.2)
      (encProd encUnary
        (encProd F.encDesc
          (encProd encBits (encProd encNat (encProd (encList encNat) encBits)))))
      encBits := by
  have _ := F.computableInPolyTime_naorReingoldWordEval
  realize_ppt [naorReingoldHashedWordEval, linearHashKDF, SeededDesc.desc, SeededDesc.seed]

/-- Setup-parameterized real universal-hash Naor–Reingold bit-string PRF game with exact uniform
`ZMod (F.order d)` exponents and public hash seed `(d, seed)` encoded via `F.withSeed.encDesc`
(paraphrase of [NaorReingold2004], Section 4.1, Construction 4.2, Theorem 4.3, and Remark 4.2). -/
@[expose] noncomputable def naorReingoldHashedRealGame (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    Game := do
  let ds ← F.seededSetup setup (F.linearHashSeedLen outLen bound) n
  let α₀ ← PMF.uniformOfFintype (ZMod (F.order ds.1))
  let α ← PMF.uniformOfFintype (Fin (inLen n) → ZMod (F.order ds.1))
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (if request.2.length = inLen n then
        F.linearHashKDF (fun _ => outLen n) bound
          (ds, F.encode ds.1 (F.naorReingoldEval ds.1 α₀ α
            (BitString.ofList (inLen n) request.2)))
      else []))
    (adversary n (F.withSeed.encDesc ds))

/-- Setup-parameterized executable real universal-hash Naor–Reingold bit-string PRF game sampling
exponents via `sampleNaorReingoldExp` (original). -/
@[expose] noncomputable def naorReingoldHashedProbRealGame (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n : ℕ) : Game := do
  let ds ← F.seededSetup setup (F.linearHashSeedLen outLen bound) n
  ProbComp.eval (do
    let α₀ ← F.sampleNaorReingoldExp n ds.1
    let αs ← OracleComp.replicate (inLen n) (F.sampleNaorReingoldExp n ds.1)
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun request =>
        pure (if request.2.length = inLen n then
          F.naorReingoldHashedWordEval (outLen n) bound ds.1 ds.2 α₀ αs request.2
        else []))
      (adversary n (F.withSeed.encDesc ds)))

/-- Setup-parameterized ideal bit-string random-function game for universal-hash Naor–Reingold:
sample `(d, seed) ← F.seededSetup setup (F.linearHashSeedLen outLen bound) n`, draw an independent
uniform random function `f : BitString (inLen n) → BitString (outLen n)`, and pass
`F.withSeed.encDesc (d, seed)` to `adversary` (paraphrase of [NaorReingold2004], Section 4.1,
Theorem 4.3 and Remark 4.2). -/
@[expose] noncomputable def naorReingoldHashedIdealGame (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    Game := do
  let ds ← F.seededSetup setup (F.linearHashSeedLen outLen bound) n
  let f ← PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (if request.2.length = inLen n then
        List.ofFn (f (BitString.ofList (inLen n) request.2))
      else []))
    (adversary n (F.withSeed.encDesc ds))

/-- Intermediate hybrid game for universal-hash Naor–Reingold: sample `(d, seed)` via `seededSetup`,
draw an independent uniform random group-valued table `B : BitString (inLen n) → ZMod (F.order d)`,
and hash each queried group element `B x • g` with `linearHashKDF` (paraphrase of
[NaorReingold2004], Section 4.1, Theorem 4.3 and Remark 4.2, using Lemma 4.2). -/
@[expose] noncomputable def naorReingoldHashedGroupIdealGame (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n : ℕ) : Game := do
  let ds ← F.seededSetup setup (F.linearHashSeedLen outLen bound) n
  let B ← PMF.uniformOfFintype (BitString (inLen n) → ZMod (F.order ds.1))
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (if request.2.length = inLen n then
        F.linearHashKDF (fun _ => outLen n) bound
          (ds, F.encode ds.1 (B (BitString.ofList (inLen n) request.2) • F.generator ds.1))
      else []))
    (adversary n (F.withSeed.encDesc ds))

private noncomputable def bitStringTableRun (m : ℕ) {ℓ Q : ℕ}
    (prog : FunctionOracleComp Unit Bool) (tbl : Fin Q → BitString ℓ) : PMF Bool :=
  (ProbOracleComp.runWith (OracleComp.withSampleList [] fun fresh req cache =>
    if req.2.length = m then
      match cache.lookup req.2 with
      | some v => PMF.pure (v, cache)
      | none => PMF.pure (fresh, (req.2, fresh) :: cache)
    else PMF.pure ([], cache)) prog ([], List.ofFn fun i => List.ofFn (tbl i))).map Prod.fst

private theorem run_eager_bitStringTable_eq_presample {m ℓ Q : ℕ}
    {prog : FunctionOracleComp Unit Bool} (hQ : prog.IsQueryBounded Q)
    (outLaw : PMF (BitString ℓ)) :
    ((PMF.pi (fun _ : BitString m => outLaw)).bind fun f =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (if request.2.length = m then
            List.ofFn (f (BitString.ofList m request.2))
          else []))
        prog) =
    (PMF.pi (fun _ : Fin Q => outLaw)).bind (bitStringTableRun m prog) := by
  let step : List Bool → Unit × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
    fun fresh req cache =>
      if req.2.length = m then
        match cache.lookup req.2 with
        | some v => PMF.pure (v, cache)
        | none => PMF.pure (fresh, (req.2, fresh) :: cache)
      else PMF.pure ([], cache)
  rw [interpret_wordFiltered_eq_memoize_map
    ⟨List.ofFn, List.ofFn_injective⟩ (List.ofFn : BitString ℓ → List Bool) (fun _ => outLaw)
    (fun _ => outLaw.map List.ofFn) (fun _ => rfl) (BitString.ofList m) (fun xs => xs)
    (fun hq => BitString.ofFn_ofList hq) (fun _ v => v) prog]
  have hpre := congrArg (PMF.map Prod.fst)
    (hQ.run_interpret_presample (outLaw.map List.ofFn) [] step [])
  rw [ProbOracleComp.runWith_eq_run_interpret,
    show (fun (req : Unit × List Bool) (cache : List (List Bool × List Bool)) =>
        if req.2.length = m then
          (memoize (fun _ : List Bool => outLaw.map List.ofFn) req.2 cache).map
            fun res => (res.1, res.2)
        else PMF.pure ([], cache)) =
      (fun req cache => (outLaw.map List.ofFn).bind fun fresh => step fresh req cache) by
      funext req cache
      by_cases hq : req.2.length = m
      · cases h : cache.lookup req.2 <;>
          simp [hq, step, h, memoize_of_none, memoize_of_some, pmf_norm, PMF.bind_const]
      · simp [hq, step, PMF.bind_const],
    ← hpre]
  simp only [PMF.map_bind, PMF.iid_map, PMF.iid_eq_pi, PMF.map_comp, PMF.bind_map,
    Function.comp_def, step]
  congr 1 with tbl : 1
  simp only [bitStringTableRun, ProbOracleComp.runWith_eq_run_interpret]

private theorem advantage_naorReingoldHashedIdeal_at_le (F : PrimeOrderGroupFamily)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher)
    (n Q : ℕ) (d : F.Desc)
    (hbound : ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hQ : ∀ seed : BitString (outLen n * (2 * bound d + 1)),
      (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      ((Cslib.BitString.uniformList (F.linearHashSeedLen outLen bound n d)).bind fun seed =>
        (PMF.uniformOfFintype (BitString (inLen n) → ZMod (F.order d))).bind fun B =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun request =>
              PMF.pure (if request.2.length = inLen n then
                F.linearHashKDF (fun _ => outLen n) bound
                  ((d, seed), F.encode d
                    (B (BitString.ofList (inLen n) request.2) • F.generator d))
              else []))
            (adversary n (F.withSeed.encDesc (d, seed))))
      ((Cslib.BitString.uniformList (F.linearHashSeedLen outLen bound n d)).bind fun seed =>
        (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun f =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun request =>
              PMF.pure (if request.2.length = inLen n then
                List.ofFn (f (BitString.ofList (inLen n) request.2))
              else []))
            (adversary n (F.withSeed.encDesc (d, seed)))) ≤
      (Q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ (outLen n) / (F.order d : ℝ≥0)) / 2) := by
  set m := inLen n
  set ℓ := outLen n
  let W := 2 * bound d + 1
  let source : PMF (BitString W) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map (F.paddedGeneratorMultiple bound d)
  let hashSeed : BitString (ℓ * W) → BitString W → BitString ℓ := fun seed =>
    Cslib.BitString.LinearHash.hash (Cslib.BitString.blocksEquiv (m := ℓ) (k := W) seed)
  let seedLaw := PMF.uniformOfFintype (BitString (ℓ * W))
  let tableWith (rowLaw : BitString (ℓ * W) → PMF (BitString ℓ)) :=
    seedLaw.bind fun seed => (PMF.pi (fun _ : Fin Q => rowLaw seed)).map (seed, ·)
  let detKernel : BitString (ℓ * W) × (Fin Q → BitString ℓ) → PMF Bool := fun pair =>
    bitStringTableRun m (adversary n (F.withSeed.encDesc (d, List.ofFn pair.1))) pair.2
  refine Eq.trans_le (congrArg₂ Game.advantage
      (x' := (tableWith fun seed => source.map (hashSeed seed)).bind detKernel)
      (y' := (tableWith fun _ => PMF.uniformOfFintype (BitString ℓ)).bind detKernel) ?_ ?_)
    (Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le ?_) detKernel)
  · simp only [linearHashSeedLen, Cslib.BitString.uniformList, tableWith, seedLaw, detKernel,
      pmf_norm]
    congr 1 with seed : 1
    rw [← run_eager_bitStringTable_eq_presample (hQ seed) (source.map (hashSeed seed)),
      show PMF.pi (fun _ : BitString m => source.map (hashSeed seed)) =
        (PMF.uniformOfFintype (BitString m → ZMod (F.order d))).map
          (fun B x => hashSeed seed (F.paddedGeneratorMultiple bound d (B x))) by
        simp only [source, PMF.map_comp, PMF.pi_map, PMF.pi_uniformOfFintype]
        rfl,
      PMF.bind_map]
    congr 1 with B : 1
    congr 1 with q : 1
    rcases q with _ | request
    · rfl
    · dsimp only [OracleComp.sumHandler, Function.comp_apply]
      by_cases hq : request.2.length = m
      · simp only [hq, ↓reduceIte, linearHashKDF, SeededDesc.seed,
          ← F.ofFn_paddedGeneratorMultiple hbound (B (BitString.ofList m request.2)),
          Cslib.BitString.LinearHash.wordHash_eq_ofFn, Cslib.BitString.ofList_ofFn,
          Cslib.BitString.blocksEquiv_apply, hashSeed]
      · simp [hq]
  · simp only [linearHashSeedLen, Cslib.BitString.uniformList, tableWith, seedLaw, detKernel,
      pmf_norm]
    congr 1 with seed : 1
    rw [← PMF.pi_uniformOfFintype, run_eager_bitStringTable_eq_presample (hQ seed)]
  · have hlhl : dist (tableWith fun seed => source.map (hashSeed seed))
        (tableWith fun _ => PMF.uniformOfFintype (BitString ℓ)) ≤
        ∑ _i : Fin Q, Real.sqrt (Fintype.card (BitString ℓ) * collisionProbability source) / 2 := by
      simpa only [tableWith, seededHash, seedLaw, PMF.pi_map, PMF.pi_uniformOfFintype,
        PMF.map_comp, Function.comp_def] using
        (Cslib.BitString.LinearHash.isTwoUniversal_flat W ℓ).leftover_hash_pi
          (fun _ : Fin Q => source)
    have hcoll : collisionProbability source = (F.order d : ℝ)⁻¹ := by
      simp only [source,
        collisionProbability_map_of_injective _ _ (F.paddedGeneratorMultiple_injective hbound),
        collisionProbability_uniform, ZMod.card]
    exact hlhl.trans_eq (by simp [BitString, hcoll, div_eq_mul_inv])

/-- **Multi-query Leftover Hash Lemma bound for hashed Naor–Reingold** (paraphrase of
[NaorReingold2004], Section 4.1, Lemma 4.2; [BonehShoup2023], Section 8.10.4, Theorem 8.11, p. 334):
if `adversary` makes at most `Q` queries on `(setup n).support` and `qMin ≤ F.order d`, then
replacing hashed random group elements by a uniform random function `BitString (inLen n) →
BitString (outLen n)` changes the output distribution by at most
`Q * (√(2 ^ (outLen n) / qMin) / 2)`. -/
theorem advantage_naorReingoldHashedIdeal_le (setup : ℕ → PMF F.Desc) (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n Q qMin : ℕ)
    (hq0 : 0 < qMin)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded Q) :
    Game.advantage
      (F.naorReingoldHashedGroupIdealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤
      (Q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ (outLen n) / (qMin : ℝ≥0)) / 2) := by
  simp only [naorReingoldHashedGroupIdealGame, naorReingoldHashedIdealGame, seededSetup,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds d
  refine (advantage_naorReingoldHashedIdeal_at_le F inLen outLen bound adversary n Q d
    (hbound d d_mem) (hQ d d_mem)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_right (NNReal.sqrt_le_sqrt.mpr ?_) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hq0)
    (by exact_mod_cast hq d d_mem)

/-- Wrap a bit-string Naor–Reingold distinguisher `adversary` into a group-element-oracle
distinguisher for `F.withSeed` by applying `F.linearHashKDF` locally to every oracle reply. -/
@[expose] noncomputable def hashedAdvGroup (F : PrimeOrderGroupFamily) (inLen outLen : ℕ → ℕ)
    (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n : ℕ)
    (ds : F.withSeed.Desc) : FunctionOracleComp Unit Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun r => ProbOracleComp.sample (ProbComp.unifFin r))
      fun (request : Unit × List Bool) =>
        if request.2.length = inLen n then
          (fun raw => F.linearHashKDF (fun _ => outLen n) bound (ds, raw)) <$>
            (List.take (bound ds.1) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), request.2))
        else pure [])
    (adversary n (F.withSeed.encDesc ds))

/-- Uniform oracle-PPT realization of `hashedAdvGroup`. -/
theorem isOraclePPTOn_hashedAdvGroup (F : PrimeOrderGroupFamily) {inLen outLen : ℕ → ℕ}
    {bound : F.Desc → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound : ComputableInPolyTime bound F.encDesc encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encProd encUnary F.withSeed.encDesc) encBool
      (fun p => hashedAdvGroup F inLen outLen bound adversary p.1 p.2) := by
  unfold hashedAdvGroup
  refine hadversary.on.interpret_preprocess_open'
    (operationEncoding := encFinEnum Unit)
    (prepare := fun p : ℕ × F.withSeed.Desc => (p.1, F.withSeed.encDesc p.2))
    (resources := fun p _ => outLen p.1)
    (by realize_ppt)
    (by realize_ppt [linearHashKDF, SeededDesc.desc, SeededDesc.seed, withSeed])
    (by realize_ppt) ?_
  intro a request reply hreply
  by_cases hq : request.2.length = inLen a.1 <;> simp only [hq, ↓reduceIte] at hreply
  · obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    simp
  · simp [OracleComp.eq_of_mem_supportWith_pure hreply]

private theorem advantage_naorReingoldHashedReal_groupIdeal_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d) :
    Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (naorReingoldHashedGroupIdealGame F setup inLen outLen bound adversary n) =
    Game.advantage
      (naorReingoldDescRealGame F.withSeed
        (F.seededSetup setup (F.linearHashSeedLen outLen bound)) inLen
        (hashedAdvGroup F inLen outLen bound adversary) n)
      (naorReingoldDescIdealGame F.withSeed
        (F.seededSetup setup (F.linearHashSeedLen outLen bound)) inLen
        (hashedAdvGroup F inLen outLen bound adversary) n) := by
  have hfn (ds : F.withSeed.Desc)
      (hds : ds ∈ (F.seededSetup setup (F.linearHashSeedLen outLen bound) n).support)
      (fn : BitString (inLen n) → F.Carrier ds.1) :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (if request.2.length = inLen n then
            F.linearHashKDF (fun _ => outLen n) bound
              (ds, F.encode ds.1 (fn (BitString.ofList (inLen n) request.2)))
          else []))
        (adversary n (F.withSeed.encDesc ds)) =
      naorReingoldWordRun F.withSeed ds
        (hashedAdvGroup F inLen outLen bound adversary n ds) fn := by
    dsimp only [seededSetup] at hds
    supp_cases hds with ⟨d, hd, _, _, rfl⟩
    dsimp only [naorReingoldWordRun, hashedAdvGroup]
    rw [OracleComp.interpret_interpret]
    congr 1 with q : 1
    rcases q with _ | request
    · simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
    · dsimp only [OracleComp.sumHandler, Function.comp_apply]
      by_cases hq : request.2.length = inLen n
      · simp only [hq, ↓reduceIte, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          PMF.monad_map_eq_map, PMF.pure_map, naorReingoldFunctionOracle,
          List.take_of_length_le (hbound d hd _)]
      · simp [hq, PMF.monad_pure_eq_pure]
  unfold naorReingoldDescRealGame naorReingoldDescIdealGame
  simp only [naorReingoldHashedRealGame, naorReingoldHashedGroupIdealGame, PMF.monad_bind_eq_bind]
  congr 1
  · refine bind_congr_on_support _ _ _ fun ds hds => ?_
    congr 1 with α₀ : 1
    congr 1 with α : 1
    exact hfn ds hds (F.naorReingoldEval ds.1 α₀ α)
  · refine bind_congr_on_support _ _ _ fun ds hds => ?_
    congr 1 with B : 1
    exact hfn ds hds (fun x => B x • F.generator ds.1)

/-- Concrete DDH-to-hashed-Naor–Reingold group-ideal advantage bound via `F.withSeed`. -/
theorem advantage_naorReingoldHashedReal_groupIdeal_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) (Q : F.withSeed.Desc → ℕ) {ε : ℝ≥0}
    (hbound : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hQ : ∀ ds ∈ (F.seededSetup setup (F.linearHashSeedLen outLen bound) n).support,
      (adversary n (F.withSeed.encDesc ds)).IsQueryBounded (Q ds))
    (hε : ∀ ds ∈ (F.seededSetup setup (F.linearHashSeedLen outLen bound) n).support,
      ((inLen n + 2 * Q ds : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + (F.withSeed.encDesc ds).length) ≤ ε) :
    Game.advantage
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
      (naorReingoldHashedGroupIdealGame F setup inLen outLen bound adversary n) ≤
      (dyadicSize (inLen n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup
            (F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
              (F.withSeed.naorReingoldDescToDDHDistinguisher inLen
                (hashedAdvGroup F inLen outLen bound adversary))) n)
          (F.ddhRandomGame setup
            (F.seededDDHDistinguisher (F.linearHashSeedLen outLen bound)
              (F.withSeed.naorReingoldDescToDDHDistinguisher inLen
                (hashedAdvGroup F inLen outLen bound adversary))) n) +
          2 * ε +
          (∑' ds, F.seededSetup setup (F.linearHashSeedLen outLen bound) n ds *
            (F.withSeed.order ds : ℝ≥0∞)⁻¹).toNNReal) := by
  rw [F.advantage_naorReingoldHashedReal_groupIdeal_eq
    setup inLen outLen bound adversary n hbound,
    F.ddhRealGame_seededDDHDistinguisher, F.ddhRandomGame_seededDDHDistinguisher]
  refine F.withSeed.advantage_naorReingoldDescGame_le
    (F.seededSetup setup (F.linearHashSeedLen outLen bound)) inLen
    (hashedAdvGroup F inLen outLen bound adversary) n Q (fun ds hds => ?_) hε
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hQ ds hds)
  rcases q with r | req
  · exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin r)
  · dsimp only [OracleComp.sumHandler, Function.comp_apply]
    by_cases hlen : req.2.length = inLen n
    · simp only [hlen, ↓reduceIte, ProbOracleComp.query, OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query _
    · simp [hlen, OracleComp.IsCostBounded.pure]

private theorem exists_queryBound_hashedAdvGroup {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {outLen : ℕ → ℕ} {bound : F.Desc → ℕ} {descBound : ℕ → ℕ}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ seed : BitString (outLen n * (2 * bound d + 1)),
        (adversary n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded (Q n) := by
  obtain ⟨cB, eB, hBb⟩ := hbound_poly.polyBounded_length.exists_le
  have _ : PolynomiallyBounded outLen := houtLen.polynomiallyBounded
  let maxLen (n : ℕ) : ℕ :=
    2 * n + (2 * descBound n + 2 + outLen n * (2 * (cB * (descBound n + 1) ^ eB) + 1)) + 1
  obtain ⟨Q, _, hQ_poly, hQ_bound⟩ :=
    hadversary.on.exists_computable_queryBound Prod.fst (maxLen := maxLen)
      (by dsimp only [maxLen]; fun_prop)
  refine ⟨Q, hQ_poly, fun n d hd seed =>
    (hQ_bound (n, F.withSeed.encDesc (d, List.ofFn seed)) ?_).1⟩
  have hd_len := hdesc n d hd
  have hbd : bound d ≤ cB * (descBound n + 1) ^ eB := by
    have h1 := hBb d
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (by gcongr)
  have hmul : outLen n * (2 * bound d + 1) ≤
      outLen n * (2 * (cB * (descBound n + 1) ^ eB) + 1) := by gcongr
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, List.length_ofFn,
    maxLen]
  lia

private theorem negligible_naorReingoldHashedGame_of_ideal_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    (hDDH : F.DDH setup)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {gBound : ℕ → ℝ≥0} (hg_neg : Negligible gBound)
    (hg_le : ∀ n,
      Game.advantage
        (naorReingoldHashedGroupIdealGame F setup inLen outLen bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) ≤ gBound n) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) := by
  have hDDH_seed : F.withSeed.DDH (F.seededSetup setup (F.linearHashSeedLen outLen bound)) :=
    hDDH.withSeed (F.computableInPolyTime_linearHashSeedLen houtLen hbound_poly)
  have hstep1_neg := hDDH_seed.negligible_naorReingoldDescGame hinLen
    (isOraclePPTOn_hashedAdvGroup F hinLen houtLen hbound_poly hadversary)
  refine negligible_of_le (hstep1_neg.add hg_neg) fun n => ?_
  game_trans using [le_rfl, hg_le n]
  rw [advantage_naorReingoldHashedReal_groupIdeal_eq F setup inLen outLen bound adversary n
    (hbound n)]
  exact le_rfl

/-- Ideal-key-sampling step, not the cited result: under `F.DDH setup`, when group descriptions on
`(setup n).support` have polynomially bounded bit-length, `bound` bounds encoded group elements,
and `2 ^ (outLen n) / qMin n` is negligible, no `IsOraclePPT` adversary can distinguish
`naorReingoldHashedRealGame`, whose exponents are drawn exactly uniformly from `ZMod (F.order d)`,
from `naorReingoldHashedIdealGame`. The theorem for exponents drawn with the fair-coin sampler
`sampleNaorReingoldExp` is `DDH.negligible_naorReingoldHashedProbGame`, which uses this one. The
construction is after [NaorReingold2004], not checked. -/
theorem DDH.negligible_naorReingoldHashedGame_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    {descBound qMin : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq0 : ∀ n, 0 < qMin n)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ (outLen n) / (qMin n : ℝ≥0))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) := by
  obtain ⟨Q, hQ_poly, hQ_supp⟩ :=
    exists_queryBound_hashedAdvGroup houtLen hbound_poly hdesc_poly hdesc hadversary
  have hstep2_neg : Negligible fun n =>
      (Q n : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ (outLen n) / (qMin n : ℝ≥0)) / 2) := by
    negligible
  exact negligible_naorReingoldHashedGame_of_ideal_le hDDH hinLen houtLen hbound_poly hbound
    hadversary hstep2_neg fun n =>
      F.advantage_naorReingoldHashedIdeal_le setup inLen outLen bound adversary n (Q n)
        (qMin n) (hq0 n) (hbound n) (hq n) (hQ_supp n)

/-- Replacing the modular-reduction-sampled exponents in `naorReingoldHashedProbRealGame` with exact
uniform `ZMod (F.order ds.1)` exponents (`naorReingoldHashedRealGame`) changes the distinguishing
advantage by at most `(inLen n + 1) / 2 ^ n`. -/
theorem advantage_naorReingoldHashedProbRealGame_hashedRealGame_le (setup : ℕ → PMF F.Desc)
    (inLen outLen : ℕ → ℕ) (bound : F.Desc → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
      (F.naorReingoldHashedRealGame setup inLen outLen bound adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  simp only [naorReingoldHashedProbRealGame, naorReingoldHashedRealGame,
    naorReingoldHashedWordEval, PMF.monad_bind_eq_bind]
  peel_binds ds
  exact advantage_probNaorReingold_le F n (inLen n) ds.1 (adversary n (F.withSeed.encDesc ds))
    (fun w => F.linearHashKDF (fun _ => outLen n) bound (ds, w))

/-- **Asymptotic DDH security of the executable universal-hash Naor–Reingold bit-string PRF
(`naorReingoldHashedProbRealGame`)** (paraphrase of [NaorReingold2004], Section 4.1,
Construction 4.2, Theorem 4.3, and Remark 4.2). -/
theorem DDH.negligible_naorReingoldHashedProbGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen outLen : ℕ → ℕ} {bound : F.Desc → ℕ}
    {descBound qMin : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq0 : ∀ n, 0 < qMin n)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    (hneg : Negligible fun n => (2 : ℝ≥0) ^ (outLen n) / (qMin n : ℝ≥0))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedProbRealGame setup inLen outLen bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen outLen bound adversary n) := by
  refine negligible_of_le
    ((show Negligible fun n => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n by negligible).add
      (hDDH.negligible_naorReingoldHashedGame_ideal hinLen houtLen hbound_poly hdesc_poly hdesc
        hbound hq0 hq hneg hadversary)) fun n => ?_
  game_trans using
    [F.advantage_naorReingoldHashedProbRealGame_hashedRealGame_le setup inLen outLen bound
      adversary n, le_rfl]

/-- Ideal-key-sampling step with constant output length, not the cited result: for any constant
output length `c : ℕ` (including `c = 1`), under `F.DDH setup`, the only hardness assumption,
together with the stated polynomial-time length functions and setup-support encoding bounds, no
`IsOraclePPT` adversary can distinguish `naorReingoldHashedRealGame`, whose exponents are drawn
exactly uniformly from `ZMod (F.order d)`, from `naorReingoldHashedIdealGame`. `F.DDH setup`
supplies the inverse-order decay that the Leftover Hash Lemma needs
(`DDH.negligible_expected_inv_order`), so no `qMin` hypothesis is needed. The library has no version
of this theorem for fair-coin exponents (#5293); `DDH.exists_pseudorandomGenerator` in
`CslibFrontier/Crypto/Computational/NaorReingold/PRF.lean` uses this one. The construction is after
[NaorReingold2004], not checked. -/
theorem DDH.negligible_naorReingoldHashedGame_ideal_const {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ} {bound : F.Desc → ℕ} {descBound : ℕ → ℕ}
    (c : ℕ) (hDDH : F.DDH setup)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n =>
      Game.advantage
        (F.naorReingoldHashedRealGame setup inLen (fun _ => c) bound adversary n)
        (F.naorReingoldHashedIdealGame setup inLen (fun _ => c) bound adversary n) := by
  have houtLen : ComputableInPolyTime (fun _ : ℕ => c) encUnary encUnary := by fun_prop
  obtain ⟨Q, hQ_poly, hQ_supp⟩ :=
    exists_queryBound_hashedAdvGroup houtLen hbound_poly hdesc_poly hdesc hadversary
  let ε (n : ℕ) : ℝ≥0 := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  let K : ℝ≥0 := NNReal.sqrt ((2 : ℝ≥0) ^ c) / 2
  have hbound_neg : Negligible fun n => (Q n : ℝ≥0) * K * NNReal.sqrt (ε n) := by
    simpa only [mul_assoc] using
      (hDDH.negligible_expected_inv_order.sqrt.const_mul K).polynomiallyBounded_mul hQ_poly
  refine negligible_naorReingoldHashedGame_of_ideal_le hDDH hinLen houtLen hbound_poly hbound
    hadversary hbound_neg fun n => ?_
  simp only [naorReingoldHashedGroupIdealGame, naorReingoldHashedIdealGame, seededSetup, pmf_norm]
  let g (d : F.Desc) : ℝ≥0 := NNReal.sqrt (F.order d : ℝ≥0)⁻¹
  have hg_le_one (d : F.Desc) : g d ≤ 1 :=
    NNReal.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).pos))
  have hclose := CloseTo.bind_right_tsum (setup n)
    (err := fun d => (((Q n : ℝ≥0) * K * g d : ℝ≥0) : ℝ≥0∞)) fun d hd =>
      Game.closeTo_iff_advantage_le.mpr <|
        (advantage_naorReingoldHashedIdeal_at_le F inLen (fun _ => c) bound adversary n (Q n) d
          (hbound n d hd) (hQ_supp n d hd)).trans_eq (by
          simp only [K, g, div_eq_mul_inv ((2 : ℝ≥0) ^ c), NNReal.sqrt_mul, mul_div_right_comm,
            mul_assoc])
  have hadv : (Game.advantage _ _ : ℝ≥0∞) ≤
      (((Q n : ℝ≥0) * K : ℝ≥0) : ℝ≥0∞) * ∑' d, setup n d * (g d : ℝ≥0∞) :=
    (Game.closeTo_iff_coe_advantage_le.mp hclose).trans_eq (by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun d => by simp only [ENNReal.coe_mul]; ring)
  have hE_top : (∑' d, setup n d * (g d : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun d => mul_le_of_le_one_right zero_le
        (ENNReal.coe_le_one_iff.mpr (hg_le_one d))).trans_eq (setup n).tsum_coe
  have hord : ∀ d : F.Desc, (F.order d : ℝ≥0∞) ≠ 0 := fun d =>
    by exact_mod_cast (F.prime_order d).ne_zero
  have hε_eq : (ε n : ℝ) = ∑' d, (setup n d).toReal * (F.order d : ℝ)⁻¹ := by
    change (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toReal = _
    ennreal_to_real
  have hE_le : ∑' d, (setup n d).toReal * (g d : ℝ) ≤ Real.sqrt (ε n : ℝ) := by
    rw [hε_eq]
    simpa only [g, Real.coe_sqrt, NNReal.coe_inv, NNReal.coe_natCast] using
      PMF.tsum_mul_sqrt_le_sqrt_tsum (setup n) (f := fun d => (F.order d : ℝ)⁻¹) 1
        (fun _ => by positivity)
        fun d => inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_le)
  rw [← NNReal.coe_le_coe]
  ennreal_to_real at hadv
  exact hadv.trans (by
    simpa only [NNReal.coe_mul, Real.coe_sqrt] using
      mul_le_mul_of_nonneg_left hE_le (NNReal.coe_nonneg ((Q n : ℝ≥0) * K)))

end Cslib.Crypto.PrimeOrderGroupFamily
