/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Relation
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Probability.BitString.AffineHash.Word
public import CslibFrontier.Probability.ApproximateCounting.Relative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Probabilistic.AffineHash
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Stockmeyer's approximate counting with an `NP` oracle

Stockmeyer showed that the number `#R(a)` of witnesses of an NP relation `R` can be approximated
within any factor `1 ± 1 / q(n)`, `q` a positive polynomial and `n` the encoded length of `a`, by
a probabilistic polynomial-time algorithm with an `NP` oracle [Stockmeyer1983]
[Goldreich, Theorem 6.27][Goldreich2007Draft]. This file proves it for every polynomially
balanced PC relation (`FNP`) on the native oracle machines
(`Cslib.Complexity.ComputableInPolyTimeWithOracle`), with the oracle fixed to the set
`encCNF '' SAT` of encoded satisfiable formulas: first for `#P` functions, the counts of
certificates of exactly the prescribed length, then for all solution counts through the
count-preserving transport `searchCount_mem_SharpP`. It also proves Goldreich's Exercise 6.34,
the membership in `NP` of the sieve query.

## The algorithm

Write `m = m(n)` for the witness length, `k = 7 q(n)` and `M = k m`. The algorithm estimates the
size `#R(a) ^ k` of the `k`-fold power of the witness set, whose elements are `M`-bit strings,
within a constant factor, and takes the integer `k`-th root:

* the random string is cut into one affine hash seed for each level `j ≤ M` and each of
  `T = 12 (M + 1 + (n + 2))` trials (`Stockmeyer.seeds`);
* query `⟨a, k, j, s⟩` asks whether the affine hash to `j` bits with seed `s` sends some
  concatenation of `k` witnesses to zero (`NPRelation.hashQuery`, in `NP` with an explicit
  verifier); it is reduced to `SAT` by the Cook–Levin theorem and asked as an encoded formula;
* level `j` answers yes when more than half of its trials do (`Stockmeyer.levelYes`), and the
  estimate is `⌊(16 · 2 ^ K) ^ (1 / k)⌋` for the largest level `K` answered yes, or `0`
  (`Stockmeyer.estimateOf`), computed with the polynomial-time integer root
  `Turing.MultiTapeTM.ComputableInPolyTime.binary_nthRoot`.

The estimator equals the relative hash estimate of
`Cslib.Probability.ApproximateCounting.relativeHashEstimate` on the seeds cut from the random
string, whose analysis gives `#R(a) ≤ E ≤ (1 + 1 / q(n)) #R(a)` except with probability
`2 ^ (-(n + 2))` (`Stockmeyer.one_sub_inv_two_pow_le_dens_estimator`). The seed of level `j` is
the prefix of `j M + j` bits of a block of `M M + M` bits, which keeps the hash pairwise
independent.

## Statement-to-source mapping

* Goldreich's `R ∈ PC` is `R ∈ FNP enc` (solutions of length at most a polynomial, decided in
  polynomial time) and `#R(a)` is `searchCount R a`. The estimator itself works on a
  `Cslib.Complexity.NPRelation` (witnesses of exactly the prescribed length) with
  `#R(a) = acceptCount R.verifier a m`; `searchCount_mem_SharpP` moves every `FNP` count into
  `#P`, and `SharpP.exists_approxCount_SAT` approximates every `#P` function.
* Goldreich's probabilistic polynomial-time oracle machine is a function `E` of the instance and
  a random string of `ℓ(n)` bits, `ℓ` a polynomial, computable in polynomial time relative to the
  oracle; probabilities are densities over the random strings. The output is a natural number,
  a special case of Goldreich's rational output.
* The `(1 / q, μ)`-approximation with `μ(n) = 2 ^ (-n)`: the estimate misses `#R(a)` by more than
  `#R(a) / q(n)` with probability at most `2 ^ (-n)`.
* Exercise 6.39 asks, for every PC-complete `R`, that `(1 - 1 / p)`-approximate counting (the
  factor `1 ± 1 / p` of Theorem 6.27) and uniform generation randomly reduce to deciding
  `S_R`. Its counting half is `FNP.exists_approxCount_of_npHard`, for every `R ∈ FNP` whose
  language `searchDomain R` is `NP`-hard, which every PC-complete relation satisfies; the oracle
  is the set `enc '' searchDomain R` of encoded instances with a solution. The
  uniform-generation half is not formalized.
* Exercise 6.34 asks that `{(a, i, h, 1 ^ t) : ∃ distinct y₁, …, y_t ∈ R(a), h(y_j) = 0 ^ i}` be in
  `NP`. Here `h` ranges over the affine hashes given by a seed (the rows of the matrix, then the
  offset) and `t` is written in unary (`NPRelation.sieveQuery`,
  `NPRelation.mem_sieveQuery_language_iff`, at least `t` solutions); the exercise's question
  whether more than `t` solutions pass the sieve is the query with `t + 1`. The algorithm above
  uses the closely related query
  on `k`-fold products instead.
* Arora–Barak's Exercise 9 §6 (a), (b) [Arora and Barak, draft of 2007-01-08][AroraBarak07]: if
  `NP ⊆ P`, the same estimator, with its queries decided in polynomial time, approximates every
  `#P` function within the factor `1 - ε` with probability at least `2 / 3`
  (`SharpP.exists_approx_of_NP_subset_P`).
* Arora–Barak's Exercise 9 §6 (c), the deterministic versions: if `NP ⊆ P`, a deterministic
  polynomial-time algorithm approximates every `#P` function within the factor `1 - ε` on every
  instance (`SharpP.exists_deterministic_approx_of_NP_subset_P`), and within `1 + 1 / q(n)` for
  every positive polynomial `q` (`SharpP.exists_deterministic_approxCount_of_NP_subset_P`). The
  book's hint derandomizes through `BPP ⊆ Σ₂`; the levels of the estimate are not a `BPP`
  language, since the trials of the middle levels have no bounded error, so the Sipser–Lautemann
  shift cover is applied to each level directly: the `Σ₂` language of levels whose amplified
  trials some shifts cover (`SipserLautemann.verifier`) contains every level whose trials accept
  with probability `≥ 2 / 3` and no level whose trials reject with probability `≥ 2 / 3`, which
  makes its answers correct (`Probability.ApproximateCounting.AnswersCorrect`), and it is in `P`
  by `PH_eq_P_of_NP_subset_P`.

## Main definitions

* `Cslib.Complexity.HashQuery`, `Cslib.Complexity.encHashQuery`: hashed queries and their
  encoding.
* `Cslib.Complexity.NPRelation.hashQuery`: tuples of witnesses hashing to zero.
* `Cslib.Complexity.NPRelation.sieveQuery`: distinct witnesses passing a hash sieve.
* `Cslib.Complexity.Stockmeyer.estimator`: Stockmeyer's estimator.

## Main results

* `Cslib.Complexity.NPRelation.mem_hashQuery_language_iff`,
  `Cslib.Complexity.NPRelation.mem_sieveQuery_language_iff`: the meaning of the queries.
* `Cslib.Complexity.Stockmeyer.one_sub_inv_two_pow_le_dens_estimator`: the estimator's accuracy.
* `Cslib.Complexity.Stockmeyer.computableInPolyTimeWithOracle_estimator`: polynomial time with
  the `SAT` oracle.
* `Cslib.Complexity.SharpP.exists_approxCount_SAT`: Stockmeyer's approximate counting for `#P`
  functions with the `SAT` oracle.
* `Cslib.Complexity.FNP.exists_approxCount_SAT`: **Stockmeyer's approximate counting** for every
  polynomially balanced PC relation (Goldreich, Theorem 6.27).
* `Cslib.Complexity.FNP.exists_approxCount_of_npHard`: for a PC relation `R` with `NP`-hard
  `S_R`, approximate counting with an oracle for `S_R` (the counting half of Goldreich's
  Exercise 6.39).
* `Cslib.Complexity.SharpP.exists_approx_of_NP_subset_P`: approximate counting under `NP ⊆ P`.
* `Cslib.Complexity.SharpP.exists_deterministic_approxCount_of_NP_subset_P`,
  `Cslib.Complexity.SharpP.exists_deterministic_approx_of_NP_subset_P`: deterministic
  approximate counting under `NP ⊆ P`.

## References

* [L. Stockmeyer, *The complexity of approximate counting*][Stockmeyer1983]
* [C. Lautemann, *BPP and the polynomial hierarchy*][Lautemann1983]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft r3, February
  2007][Goldreich2007Draft]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM Cslib.BitString Cslib.BitString.LinearHash

variable {α : Type}

/-- A hashed lower-bound query about an instance of an NP relation: whether some `copies`-tuple of
witnesses for `inst`, read as one string, is sent to zero by the affine hash to `level` bits with
seed `seed` (`Cslib.BitString.LinearHash.hashZero`). -/
structure HashQuery (α : Type) where
  /-- The instance whose witnesses are hashed. -/
  inst : α
  /-- The number of witnesses in a tuple. -/
  copies : ℕ
  /-- The number of output bits of the hash. -/
  level : ℕ
  /-- The seed of the affine hash: the rows of the matrix, then the offset. -/
  seed : List Bool

/-- Encoding of `HashQuery`: the instance by `enc`, the number of copies and the level in unary,
and the seed as a bit string. -/
enc_structure encHashQuery (α : Type) (enc : α ↪ List Bool) : HashQuery α where
  inst : enc, copies : encUnary, level : encUnary, seed : encBits

namespace NPRelation

variable {enc : α ↪ List Bool} (R : NPRelation enc)

/-- The witnesses of `R` for `a`, as bit strings of the prescribed length. -/
def witnessSet (a : α) : Finset (BitString (R.certLength.eval (enc a).length)) :=
  {w | R.verifier (a, List.ofFn w) = true}

/-- The witnesses of `R` for `a` are counted by `acceptCount`. -/
theorem card_witnessSet (a : α) :
    #(R.witnessSet a) = acceptCount R.verifier a (R.certLength.eval (enc a).length) :=
  rfl

/-- The verifier of the hashed lower-bound queries: the certificate is read as `copies` blocks of
`m` bits, `m` the witness length of the instance, each of which must be a witness, and their
concatenation must hash to zero. Bits beyond the first `copies * m` are ignored. -/
def hashQueryVerifier (x : HashQuery α × List Bool) : Bool :=
  ((List.range x.1.copies).all fun i =>
      R.verifier (x.1.inst, listRow (R.certLength.eval (enc x.1.inst).length) i x.2)) &&
    hashZero x.1.level (x.1.copies * R.certLength.eval (enc x.1.inst).length) x.1.seed x.2

/-- The hashed lower-bound verifier is polynomial-time. -/
theorem computableInPolyTime_hashQueryVerifier :
    ComputableInPolyTime R.hashQueryVerifier (encProd (encHashQuery α enc) encBits) encBool := by
  have := R.computableInPolyTime_verifier
  polytime [hashQueryVerifier]

/-- The certificate length `L · m(L)` of the hashed queries holds `copies` witnesses. -/
private theorem copies_mul_le (Q : HashQuery α) :
    Q.copies * R.certLength.eval (enc Q.inst).length ≤
      (Polynomial.X * R.certLength).eval (encHashQuery α enc Q).length := by
  rw [Polynomial.eval_mul, Polynomial.eval_X]
  exact Nat.mul_le_mul ((encHashQuery_copies_length_le α enc Q).trans' (by simp))
    (Polynomial.eval_mono _ (encHashQuery_inst_length_le α enc Q))

/-- **The hashed lower-bound queries of Stockmeyer's algorithm form an NP relation**: a query
`⟨a, k, j, s⟩` has as witnesses the `k`-tuples of witnesses of `a` whose concatenation the affine
hash to `j` bits with seed `s` sends to zero, padded to the certificate length `L · m(L)` for the
encoded query length `L`. This is the one-solution sieve query for the `k`-fold power of `R`;
Goldreich's Exercise 6.34 query, with `t` distinct solutions, is `NPRelation.sieveQuery`. -/
noncomputable def hashQuery : NPRelation (encHashQuery α enc) where
  certLength := Polynomial.X * R.certLength
  verifier := R.hashQueryVerifier
  computableInPolyTime_verifier := R.computableInPolyTime_hashQueryVerifier

/-- On a certificate `e`, the verifier accepts exactly when the `copies` blocks of the
`copies * m`-bit view of `e` are witnesses and that view hashes to zero. -/
private theorem hashQueryVerifier_eq_true_iff (Q : HashQuery α) (e : List Bool) :
    R.hashQueryVerifier (Q, e) = true ↔
      (∀ i, block (ofList (Q.copies * R.certLength.eval (enc Q.inst).length) e) i ∈
        R.witnessSet Q.inst) ∧
      affineHash (unpackAffineSeed Q.level _ Q.seed)
        (ofList (Q.copies * R.certLength.eval (enc Q.inst).length) e) = 0 := by
  simp only [hashQueryVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    hashZero_eq_true_iff, witnessSet, mem_filter, mem_univ, true_and, Fin.forall_iff]
  exact and_congr
    (forall₂_congr fun i hi => by rw [listRow_eq_ofFn (count := Q.copies) _ ⟨i, hi⟩]) Iff.rfl

/-- **The meaning of the hashed lower-bound queries**: `⟨a, k, j, s⟩` is in the language exactly
when the affine hash to `j` bits with seed `s` sends some concatenation of `k` witnesses of `a` to
zero. -/
theorem mem_hashQuery_language_iff (Q : HashQuery α) :
    Q ∈ R.hashQuery.language ↔
      0 ∈ (Fintype.piFinset fun _ : Fin Q.copies => R.witnessSet Q.inst).image
        fun x => affineHash (unpackAffineSeed Q.level _ Q.seed) (blocksEquiv.symm x) := by
  rw [mem_language, mem_image]
  refine ⟨fun ⟨e, _, he⟩ => ?_, fun ⟨x, hx, hz⟩ => ?_⟩
  · obtain ⟨hw, hz⟩ := (R.hashQueryVerifier_eq_true_iff Q e).1 he
    exact ⟨blocksEquiv (ofList _ e), Fintype.mem_piFinset.2 hw, by rwa [Equiv.symm_apply_apply]⟩
  · refine ⟨List.ofFn (blocksEquiv.symm x) ++ List.replicate
      ((Polynomial.X * R.certLength).eval (encHashQuery α enc Q).length -
        Q.copies * R.certLength.eval (enc Q.inst).length) false,
      by simpa only [List.length_append, List.length_ofFn, List.length_replicate, hashQuery] using
        Nat.add_sub_cancel' (R.copies_mul_le Q),
      (R.hashQueryVerifier_eq_true_iff Q _).2 ?_⟩
    simpa only [ofList_ofFn_append, ← blocksEquiv_apply, Equiv.apply_symm_apply] using
      ⟨Fintype.mem_piFinset.1 hx, hz⟩

/-- The verifier of the sieve queries: the certificate is read as `copies` blocks of `m` bits,
`m` the witness length of the instance, which must be distinct witnesses each sent to zero by the
affine hash to `level` bits with seed `seed`. Bits beyond the first `copies * m` are ignored. -/
def sieveVerifier (x : HashQuery α × List Bool) : Bool :=
  ((List.range x.1.copies).all fun i =>
      R.verifier (x.1.inst, listRow (R.certLength.eval (enc x.1.inst).length) i x.2) &&
        hashZero x.1.level (R.certLength.eval (enc x.1.inst).length) x.1.seed
          (listRow (R.certLength.eval (enc x.1.inst).length) i x.2)) &&
    decide (listRows x.1.copies (R.certLength.eval (enc x.1.inst).length) x.2).Nodup

/-- The sieve verifier is polynomial-time. -/
theorem computableInPolyTime_sieveVerifier :
    ComputableInPolyTime R.sieveVerifier (encProd (encHashQuery α enc) encBits) encBool := by
  have := R.computableInPolyTime_verifier
  polytime [sieveVerifier]

/-- **The sieve queries form an NP relation** [Goldreich, Exercise 6.34][Goldreich2007Draft]: a
query `⟨a, t, i, s⟩` has as witnesses the lists of `t` distinct witnesses of `a`, each sent to
`0 ^ i` by the affine hash `h` with seed `s`, padded to the certificate length `L · m(L)` for the
encoded query length `L`. Its language, the queries with at least `t` solutions passing the sieve
(`mem_sieveQuery_language_iff`), is in `NP` (`NPRelation.language_mem_NP`). -/
noncomputable def sieveQuery : NPRelation (encHashQuery α enc) where
  certLength := Polynomial.X * R.certLength
  verifier := R.sieveVerifier
  computableInPolyTime_verifier := R.computableInPolyTime_sieveVerifier

/-- On a certificate `e`, the sieve verifier accepts exactly when the `copies` blocks of the
`copies * m`-bit view of `e` are distinct witnesses sent to zero by the hash. -/
private theorem sieveVerifier_eq_true_iff (Q : HashQuery α) (e : List Bool) :
    R.sieveVerifier (Q, e) = true ↔
      (∀ i, block (ofList (Q.copies * R.certLength.eval (enc Q.inst).length) e) i ∈
        (R.witnessSet Q.inst).filter fun y =>
          affineHash (unpackAffineSeed Q.level _ Q.seed) y = 0) ∧
      Function.Injective (block (ofList (Q.copies * R.certLength.eval (enc Q.inst).length) e)) := by
  simp only [sieveVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, witnessSet, mem_filter, mem_univ, true_and, listRows_eq_ofFn,
    List.nodup_ofFn, Fin.forall_iff]
  exact and_congr (forall₂_congr fun i hi => by
      rw [listRow_eq_ofFn (count := Q.copies) _ ⟨i, hi⟩, hashZero_eq_true_iff, ofList_ofFn])
    (Function.Injective.of_comp_iff List.ofFn_injective _)

/-- **The meaning of the sieve queries**: `⟨a, t, i, s⟩` is in the language exactly when at least
`t` witnesses of `a` are sent to `0 ^ i` by the affine hash with seed `s`. -/
theorem mem_sieveQuery_language_iff (Q : HashQuery α) :
    Q ∈ R.sieveQuery.language ↔ Q.copies ≤
      #((R.witnessSet Q.inst).filter fun y =>
        affineHash (unpackAffineSeed Q.level _ Q.seed) y = 0) := by
  rw [mem_language]
  refine ⟨fun ⟨e, _, he⟩ => ?_, fun hcard => ?_⟩
  · obtain ⟨hw, hinj⟩ := (R.sieveVerifier_eq_true_iff Q e).1 he
    simpa using card_le_card_of_injOn (s := (univ : Finset (Fin Q.copies))) _ (fun i _ => hw i)
      hinj.injOn
  · set F := (R.witnessSet Q.inst).filter
      fun y => affineHash (unpackAffineSeed Q.level _ Q.seed) y = 0
    let x (i : Fin Q.copies) := (F.equivFin.symm (Fin.castLE hcard i)).val
    refine ⟨List.ofFn (blocksEquiv.symm x) ++ List.replicate
      ((Polynomial.X * R.certLength).eval (encHashQuery α enc Q).length -
        Q.copies * R.certLength.eval (enc Q.inst).length) false,
      by simpa only [List.length_append, List.length_ofFn, List.length_replicate, sieveQuery] using
        Nat.add_sub_cancel' (R.copies_mul_le Q),
      (R.sieveVerifier_eq_true_iff Q _).2 ?_⟩
    rw [ofList_ofFn_append, ← blocksEquiv_apply, Equiv.apply_symm_apply]
    exact ⟨fun i => (F.equivFin.symm (Fin.castLE hcard i)).property,
      fun _ _ h => Fin.castLE_injective hcard (F.equivFin.symm.injective (Subtype.ext h))⟩

end NPRelation

/-! ### Affine hashes seeded by a prefix -/

namespace Stockmeyer

/-- The affine hash to `j` bits of `M`-bit strings whose seed is read from the first `j M + j` bits
of a `K`-bit string. -/
private def levelHash (M K j : ℕ) (s : BitString K) (x : BitString M) : BitString j :=
  LinearHash.affineHash (unpackAffineSeed j M (List.ofFn s)) x

/-- An affine seed is read from its first `j M + j` bits. -/
private theorem unpackAffineSeed_take (j M : ℕ) (w : List Bool) :
    unpackAffineSeed j M (w.take (j * M + j)) = unpackAffineSeed j M w := by
  refine Prod.ext (funext fun i => List.ofFn_injective ?_) (List.ofFn_injective ?_)
  · rw [ofFn_unpackAffineSeed_fst, ofFn_unpackAffineSeed_fst, List.take_take,
      min_eq_left (Nat.le_add_right _ _)]
  · rw [ofFn_unpackAffineSeed_snd, ofFn_unpackAffineSeed_snd, List.drop_take,
      Nat.add_sub_cancel_left, listRow_zero, listRow_zero, ofList_take]

/-- Reading a seed from the first `j M + j` of `K ≥ j M + j` uniform bits gives a uniform seed. -/
private theorem dens_filter_unpackAffineSeed {j M K : ℕ} (hK : j * M + j ≤ K)
    (g : (Fin j → BitString M) × BitString j → Prop) [DecidablePred g] :
    dens {s : BitString K | g (unpackAffineSeed j M (List.ofFn s))} =
      dens {s : BitString (j * M + j) | g (affineSeedEquiv j M s)} := by
  have key := card_filter_take hK fun w => g (unpackAffineSeed j M w)
  simp only [unpackAffineSeed_take] at key
  simp only [Finset.dens, affineSeedEquiv_apply, BitString.card, key, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← Nat.sub_add_cancel hK, pow_add, Nat.add_sub_cancel, mul_div_mul_left _ _ (by positivity)]

/-- **Prefix-seeded affine hashing is pairwise independent** when the `K`-bit string holds the
`j M + j` bits of a seed. -/
private theorem isPairwiseIndependentHash_levelHash {M K j : ℕ} (hK : j * M + j ≤ K) :
    Probability.IsPairwiseIndependentHash (levelHash M K j) :=
  let hh := (isPairwiseIndependentHash_affineHash j M).comp_seedEquiv (affineSeedEquiv j M)
  ⟨fun x y => (dens_filter_unpackAffineSeed hK fun seed => LinearHash.affineHash seed x = y).trans
      (hh.dens_filter_apply_eq x y),
   fun hx y₁ y₂ => (dens_filter_unpackAffineSeed hK fun seed =>
      LinearHash.affineHash seed _ = y₁ ∧ LinearHash.affineHash seed _ = y₂).trans
      (hh.dens_filter_apply_eq_and_apply_eq hx y₁ y₂)⟩

/-! ### The estimator -/

variable {enc : α ↪ List Bool} (R : NPRelation enc) (q : Polynomial ℕ)

/-- The number `k(n) = 7 q(n)` of copies of the witness set, for instances of encoded length `n`:
the factor `128` of the constant-factor estimate of the `k`-fold power becomes `1 + 1 / q(n)`. -/
abbrev copies (n : ℕ) : ℕ := 7 * q.eval n

/-- The length `M(n) = k(n) m(n)` of a tuple of `k(n)` witnesses of `m(n)` bits, also the largest
level asked. -/
abbrev tupleLength (n : ℕ) : ℕ := copies q n * R.certLength.eval n

/-- Half the number of trials per level: `6 (M(n) + 1 + (n + 2))` gives failure probability
`2 ^ (-(n + 2))`. -/
abbrev majority (n : ℕ) : ℕ := 6 * (tupleLength R q n + 1 + (n + 2))

/-- The number of trials per level. -/
abbrev trials (n : ℕ) : ℕ := 2 * majority R q n

/-- The number of random bits per trial, enough for an affine seed at every level `j ≤ M(n)`. -/
abbrev seedLength (n : ℕ) : ℕ := tupleLength R q n * tupleLength R q n + tupleLength R q n

/-- The seed length of level `j`: `M(n) M(n) + M(n)` up to level `M(n)`, read from a block of
the random string, and exactly `j M(n) + j` above, where no level is asked. -/
abbrev seedLevelLength (n j : ℕ) : ℕ :=
  if j ≤ tupleLength R q n then seedLength R q n else j * tupleLength R q n + j

theorem seedLength_eq_seedLevelLength {n j : ℕ} (hj : j ≤ tupleLength R q n) :
    seedLength R q n = seedLevelLength R q n j := by
  simp only [seedLevelLength, ite_eq_left_iff.mpr (fun h => absurd hj h)]

theorem le_seedLevelLength (n j : ℕ) :
    j * tupleLength R q n + j ≤ seedLevelLength R q n j := by
  by_cases hj : j ≤ tupleLength R q n <;> simp only [seedLevelLength, hj, ↓reduceIte, le_rfl]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hj) hj

/-- The number of random bits: one seed for each of the `trials` trials of the `M(n) + 1`
levels. -/
abbrev randomLength (n : ℕ) : ℕ := (tupleLength R q n + 1) * trials R q n * seedLength R q n

/-- Query number `idx = i + T j` on the input `(a, r)`, `T` the number of trials: whether a hash
to `j` bits with the seed in block `idx` of `r` sends a tuple of `k` witnesses of `a` to zero. -/
def query (x : α × List Bool) (idx : ℕ) : HashQuery α :=
  ⟨x.1, copies q (enc x.1).length, idx / trials R q (enc x.1).length,
    listRow (seedLength R q (enc x.1).length) idx x.2⟩

/-- Level `j` is answered yes when more than half of its trials are answered yes in `answers`,
whose entry `i + T j` answers trial `i` of level `j`. -/
@[irreducible] def levelYes (a : α) (answers : List Bool) (j : ℕ) : Bool :=
  decide (majority R q (enc a).length < (listRow (trials R q (enc a).length) j answers).count true)

/-- The estimate from the answers: the `k`-th root of `16` times Stockmeyer's estimate of the size
of the `k`-fold power of the witness set (`Cslib.Probability.ApproximateCounting.estimate`). -/
def estimateOf (a : α) (answers : List Bool) : ℕ :=
  Nat.nthRoot (copies q (enc a).length)
    (16 * Probability.ApproximateCounting.estimate (tupleLength R q (enc a).length)
      fun j => levelYes R q a answers j = true)

open Classical in
/-- The answers to all queries on `(a, r)`. -/
noncomputable def answers (x : α × List Bool) : List Bool :=
  (List.range ((tupleLength R q (enc x.1).length + 1) * trials R q (enc x.1).length)).map
    fun idx => decide (query R q x idx ∈ R.hashQuery.language)

/-- **Stockmeyer's estimator** on the instance `a` and the random string `r`. -/
noncomputable def estimator (x : α × List Bool) : ℕ :=
  estimateOf R q x.1 (answers R q x)

/-- The hash of tuples of witnesses at level `j`, seeded by a block of random bits. -/
private abbrev tupleHash (n j : ℕ) (s : BitString (seedLevelLength R q n j))
    (x : Fin (copies q n) → BitString (R.certLength.eval n)) : BitString j :=
  levelHash (tupleLength R q n) (seedLevelLength R q n j) j s (blocksEquiv.symm x)

/-- The random string cut into one seed per level and trial. -/
private def seeds (n : ℕ) : BitString (randomLength R q n) ≃
    (∀ j : Fin (tupleLength R q n + 1), Fin (trials R q n) →
      BitString (seedLevelLength R q n j)) :=
  (blocksEquiv.trans blocksEquiv).trans (Equiv.piCongrRight fun j =>
    Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr
      (finCongr (seedLength_eq_seedLevelLength R q j.is_le)) (Equiv.refl Bool)))

private theorem count_true_ofFn {n : ℕ} (g : Fin n → Bool) :
    (List.ofFn g).count true = #{i | g i = true} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
    cases g 0 <;> simp

private theorem estimate_congr {n : ℕ} {a b : ℕ → Prop} [DecidablePred a] [DecidablePred b]
    (h : ∀ j, a j ↔ b j) :
    Probability.ApproximateCounting.estimate n a =
      Probability.ApproximateCounting.estimate n b := by
  obtain rfl : a = b := funext fun j => propext (h j)
  congr

/-- **The estimator is the relative hash estimate** of the witness set, for the seeds cut from the
random string. -/
private theorem estimator_ofFn (a : α) (r : BitString (randomLength R q (enc a).length)) :
    estimator R q (a, List.ofFn r) =
      Probability.ApproximateCounting.relativeHashEstimate (ι := fun j => BitString
        (seedLevelLength R q (enc a).length j)) (tupleHash R q (enc a).length)
        (fun _ => 0) (R.witnessSet a) (seeds R q (enc a).length r) := by
  let n := (enc a).length
  let M := tupleLength R q n
  let T := trials R q n
  unfold estimator estimateOf Probability.ApproximateCounting.relativeHashEstimate
    Probability.ApproximateCounting.hashEstimate
  congr 2
  refine estimate_congr fun j => ?_
  simp only [levelYes, decide_eq_true_eq, Probability.ApproximateCounting.hashAnswer]
  have hT : 0 < T := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))
  by_cases hj : j < M + 1
  · have key (i : Fin T) :
        block (ofList _ (answers R q (a, List.ofFn r))) (⟨j, hj⟩ : Fin (M + 1)) i = true ↔
          0 ∈ (Fintype.piFinset fun _ => R.witnessSet a).image
            (tupleHash R q n j (seeds R q n r ⟨j, hj⟩ i)) := by
      have hidx : i.val + T * j < (M + 1) * T := (finProdFinEquiv ((⟨j, hj⟩ : Fin (M + 1)), i)).isLt
      have hdiv : (i.val + T * j) / T = j :=
        (Nat.add_mul_div_left _ _ hT).trans (by rw [Nat.div_eq_of_lt i.isLt, zero_add])
      have hseed : List.ofFn (seeds R q n r ⟨j, hj⟩ i) =
          listRow (seedLength R q n) (i.val + T * j) (List.ofFn r) :=
        (List.ofFn_congr (seedLength_eq_seedLevelLength R q (Nat.lt_succ_iff.mp hj)) _).symm.trans
          (by simpa only [finProdFinEquiv_apply_val, ofList_ofFn] using
            (listRow_eq_ofFn (count := (M + 1) * T) (seedLength R q n)
              (finProdFinEquiv ((⟨j, hj⟩ : Fin (M + 1)), i)) (List.ofFn r)).symm)
      dsimp only [M, T, n] at hidx hdiv hseed
      simp only [block_apply, ofList, finProdFinEquiv_apply_val, answers,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
        Option.getD_some, decide_eq_true_eq, T, M, n]
      simp only [query, hdiv, ← hseed, R.mem_hashQuery_language_iff]
      rfl
    dsimp only [M, T, n] at key
    rw [listRow_eq_ofFn (count := tupleLength R q (enc a).length + 1) _ ⟨j, hj⟩, count_true_ofFn]
    simp only [key]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h⟩ => h⟩
  · dsimp only [M, n] at hj
    rw [listRow, List.drop_eq_nil_of_le (by
      simpa only [answers, List.length_map, List.length_range] using
        Nat.mul_le_mul_right _ (by omega : tupleLength R q (enc a).length + 1 ≤ j))]
    simp [hj, List.count_replicate]

/-- The `k(n)`-tuples of witnesses number at most `2 ^ M(n)`. -/
private theorem card_witnessSet_pow_le (a : α) :
    #(R.witnessSet a) ^ copies q (enc a).length ≤ 2 ^ tupleLength R q (enc a).length := by
  rw [tupleLength, mul_comm (copies _ _), pow_mul (2 : ℕ)]
  exact Nat.pow_le_pow_left (by simpa only [BitString.card] using card_le_univ (R.witnessSet a)) _

/-- **The estimator is accurate with high probability**: for a positive precision `q(n)`, the
estimate lies between `#R(a)` and `(1 + 1 / q(n)) #R(a)` for all but a `2 ^ (-(n + 2))` fraction
of the random strings, `n` the encoded length of `a`. -/
theorem one_sub_inv_two_pow_le_dens_estimator (a : α) (hq : q.eval (enc a).length ≠ 0) :
    1 - (2 ^ ((enc a).length + 2))⁻¹ ≤ dens {r : BitString (randomLength R q (enc a).length) |
      #(R.witnessSet a) ≤ estimator R q (a, List.ofFn r) ∧
        q.eval (enc a).length * estimator R q (a, List.ofFn r) ≤
          (q.eval (enc a).length + 1) * #(R.witnessSet a)} := by
  let n := (enc a).length
  let P (e : ℕ) := #(R.witnessSet a) ≤ e ∧ q.eval n * e ≤ (q.eval n + 1) * #(R.witnessSet a)
  simp only [estimator_ofFn]
  rw [Fintype.dens_filter_comp_equiv (seeds R q n) fun ω =>
    P (Probability.ApproximateCounting.relativeHashEstimate (tupleHash R q n) (fun _ => 0)
      (R.witnessSet a) ω)]
  exact Probability.ApproximateCounting.one_sub_inv_two_pow_le_dens_filter_relativeHashEstimate
    (ι := fun j => BitString (seedLevelLength R q n j)) (Y := fun j => BitString j)
    (tupleHash R q n) (fun _ => 0) (R.witnessSet a)
    (fun j => (isPairwiseIndependentHash_levelHash (le_seedLevelLength R q _ j)).comp
      blocksEquiv.symm.injective)
    (fun _ => BitString.card) (card_witnessSet_pow_le R q a)
    (Probability.ApproximateCounting.two_pow_mul_pow_le_add_one_pow 7 hq) (n + 2)

/-! ### Polynomial time -/

/-- The number of random bits as a polynomial in the encoded instance length. -/
private noncomputable def randomLengthPoly : Polynomial ℕ :=
  let M := Polynomial.C 7 * q * R.certLength
  (M + 1) * (Polynomial.C 2 * (Polynomial.C 6 * (M + 1 + (Polynomial.X + 2)))) * (M * M + M)

private theorem eval_randomLengthPoly (n : ℕ) :
    (randomLengthPoly R q).eval n = randomLength R q n := by
  simp [randomLengthPoly]

/-- The `k`-th root of `16` times Stockmeyer's estimate from polynomial-time levels `D` is
computable in polynomial time. -/
private theorem computableInPolyTime_nthRoot_estimate {β : Type} {encB : β ↪ List Bool}
    {M k : β → ℕ} {D : β × ℕ → Bool} (hM : ComputableInPolyTime M encB encUnary)
    (hk : ComputableInPolyTime k encB encUnary)
    (hD : ComputableInPolyTime D (encProd encB encUnary) encBool) :
    ComputableInPolyTime (fun b => Nat.nthRoot (k b)
      (16 * Probability.ApproximateCounting.estimate (M b) fun j => D (b, j) = true))
      encB encNat := by
  have hfind := ComputableInPolyTime.findGreatest (predicate := fun b j => D (b, j) = true) hM
    (hD.of_enc_eq fun _ => by simp only [Bool.decide_eq_true])
  polytime [Probability.ApproximateCounting.estimate]

/-- The estimate from the answers is computable in polynomial time. -/
private theorem computableInPolyTime_estimateOf :
    ComputableInPolyTime (fun x : α × List Bool => estimateOf R q x.1 x.2)
      (encProd enc encBits) encNat :=
  computableInPolyTime_nthRoot_estimate
    (D := fun p : (α × List Bool) × ℕ => levelYes R q p.1.1 p.1.2 p.2)
    (by polytime [tupleLength, copies]) (by polytime [copies]) (by
      unfold levelYes
      exact ComputableInPolyTime.unary_lt' (by polytime)
        (ComputableInPolyTime.bitsCountWithInput
          (ComputableInPolyTime.bitsRowWithInput (by polytime) (by polytime) (by polytime))
          (.const true)))

/-- The queries are computable in polynomial time. -/
private theorem computableInPolyTime_query :
    ComputableInPolyTime (fun p : (α × List Bool) × ℕ => query R q p.1 p.2)
      (encProd (encProd enc encBits) encUnary) (encHashQuery α enc) :=
  encHashQuery_mk_polyTime α enc (by polytime) (by polytime [copies])
    (by polytime [trials, majority, tupleLength, copies])
    (by polytime [seedLength, tupleLength, copies])

/-- **Stockmeyer's estimator is computable in polynomial time with a `SAT` oracle**: each query
is reduced to `SAT` by the Cook–Levin theorem and asked as an encoded formula. -/
theorem computableInPolyTimeWithOracle_estimator :
    ComputableInPolyTimeWithOracle (encCNF '' SAT) (estimator R q) (encProd enc encBits)
      encNat := by
  classical
  obtain ⟨g, hg, hgL⟩ := CookLevin.SAT_npHard (encHashQuery α enc) R.hashQuery.language
    R.hashQuery.language_mem_NP
  have hwords : ComputableInPolyTime (fun x : α × List Bool =>
      (List.range ((tupleLength R q (enc x.1).length + 1) * trials R q (enc x.1).length)).map
        fun idx => encCNF (g (query R q x idx))) (encProd enc encBits) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime))
      (hg.encoding_comp.comp (computableInPolyTime_query R q))
  have := computableInPolyTime_estimateOf R q
  have h := ((computableInPolyTimeWithOracle_map_mem (encCNF '' SAT)).preprocess hwords).map_with
    (g := fun x ans => estimateOf R q x.1 ans) (by polytime)
  convert h using 2 with x
  simp [estimator, answers, List.map_map, Function.comp_def, hgL]

/-- **Under `NP ⊆ P` the estimator is computable in polynomial time**: the hashed lower-bound
queries are then decided in polynomial time. -/
theorem computableInPolyTime_estimator_of_NP_subset_P
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) :
    ComputableInPolyTime (estimator R q) (encProd enc encBits) encNat := by
  classical
  obtain ⟨d, hd, hdL⟩ := h _ R.hashQuery.language_mem_NP
  have := computableInPolyTime_query R q
  have := computableInPolyTime_estimateOf R q
  exact (show ComputableInPolyTime (fun x : α × List Bool =>
      estimateOf R q x.1 ((List.range
        ((tupleLength R q (enc x.1).length + 1) * trials R q (enc x.1).length)).map
        fun idx => d (query R q x idx))) (encProd enc encBits) encNat by polytime).of_enc_eq
    fun x => by simp [estimator, answers, hdL]

/-- The failure event of an `(1 / q, 2 ^ (-(n + 2)))`-approximation: the estimate misses `#R(a)`
by more than `#R(a) / q(n)` for at most a `2 ^ (-(n + 2))` fraction of the random strings. -/
private theorem dens_lt_abs_estimator_sub_le (a : α) (hq : q.eval (enc a).length ≠ 0) :
    dens {r : BitString (randomLength R q (enc a).length) |
      (#(R.witnessSet a) : ℚ) / q.eval (enc a).length <
        |(estimator R q (a, List.ofFn r) : ℚ) - #(R.witnessSet a)|} ≤
      (2 ^ ((enc a).length + 2))⁻¹ := by
  have hsplit := dens_filter_add_dens_filter_not_eq_dens
    (s := (univ : Finset (BitString (randomLength R q (enc a).length))))
    fun r => #(R.witnessSet a) ≤ estimator R q (a, List.ofFn r) ∧
      q.eval (enc a).length * estimator R q (a, List.ofFn r) ≤
        (q.eval (enc a).length + 1) * #(R.witnessSet a)
  rw [dens_univ] at hsplit
  refine (dens_le_dens fun r hr => ?_).trans (le_of_add_le_add_left
    (hsplit.symm ▸ tsub_le_iff_right.1 (one_sub_inv_two_pow_le_dens_estimator R q a hq)))
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  rintro ⟨hle, hmul⟩
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hle)),
    div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hq)] at hr
  linarith [show ((q.eval (enc a).length : ℕ) : ℚ) * estimator R q (a, List.ofFn r) ≤
    (((q.eval (enc a).length : ℕ) : ℚ) + 1) * #(R.witnessSet a) by exact_mod_cast hmul]

/-! ### Deterministic levels under `NP ⊆ P`

Under `NP ⊆ P` each level of the estimate is decided deterministically. A single trial of level
`j` on the instance `a` asks one hashed lower-bound query with the seed read from a random
string; level `j` is answered yes when some shifts of the amplified trials cover every random
string (`SipserLautemann.verifier`). This is a `Σ₂` language, hence in `P` by
`PH_eq_P_of_NP_subset_P`. It contains the levels whose trials accept with probability at least
`2 / 3` and no level whose trials reject with probability at least `2 / 3`, which by the first and
second moment bounds of pairwise independent hashing makes its answers correct
(`Probability.ApproximateCounting.AnswersCorrect`) for the size `#R(a) ^ k` of the `k`-fold power
of the witness set. -/

/-- The seed length `n' (7 q(n') m(n')) + n'` of one trial on a level instance `(a, j)` of
encoded length `n'`: enough for the affine seed of level `j` on tuples of `M(|a|)` bits. -/
private noncomputable def trialSeedPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 7 * q * R.certLength) + Polynomial.X

private theorem le_eval_trialSeedPoly (a : α) (j : ℕ) :
    j * tupleLength R q (enc a).length + j ≤
      (trialSeedPoly R q).eval (encProd enc encUnary (a, j)).length := by
  have hM := Polynomial.eval_mono (Polynomial.C 7 * q * R.certLength)
    (by enc_len : (enc a).length ≤ (encProd enc encUnary (a, j)).length)
  simp only [trialSeedPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at hM ⊢
  exact Nat.add_le_add (Nat.mul_le_mul (by enc_len) hM) (by enc_len)

open Classical in
/-- One trial of level `j` on the instance `a`: whether the affine hash to `j` bits with the seed
read from the random string sends some `k(n)`-tuple of witnesses of `a` to zero. -/
private noncomputable def levelTrial (x : (α × ℕ) × List Bool) : Bool :=
  decide ((⟨x.1.1, copies q (enc x.1.1).length, x.1.2, x.2⟩ : HashQuery α) ∈
    R.hashQuery.language)

/-- The levels answered yes: those `(a, j)` for which some shifts of the amplified trials of level
`j` cover every random string, Lautemann's `Σ₂` form of a majority of accepting trials. -/
private def levelLanguage : Set (α × ℕ) :=
  {x | Alternation true ([SipserLautemann.witnessPoly (trialSeedPoly R q),
      SipserLautemann.seedPoly (trialSeedPoly R q)].map
        fun p => p.eval (encProd enc encUnary x).length)
    fun w => SipserLautemann.verifier (encProd enc encUnary) (trialSeedPoly R q)
      (levelTrial R q) (x, w) = true}

/-- **Under `NP ⊆ P` the levels are decided in polynomial time**: the trials are then decided in
polynomial time, so the level language is in `Σ₂`, which collapses to `P`. -/
private theorem levelLanguage_mem_P
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) :
    levelLanguage R q ∈ P (encProd enc encUnary) := by
  classical
  obtain ⟨d, hd, hdL⟩ := h _ R.hashQuery.language_mem_NP
  rw [← PH_eq_P_of_NP_subset_P h]
  exact SigmaP_subset_PH 2 ⟨_, _, rfl, SipserLautemann.verifier_polyTime
    ((hd.comp (by polytime : ComputableInPolyTime
      (fun x : (α × ℕ) × List Bool =>
        (⟨x.1.1, copies q (enc x.1.1).length, x.1.2, x.2⟩ : HashQuery α))
      (encProd (encProd enc encUnary) encBits) (encHashQuery α enc))).of_enc_eq fun x => by
        simp [levelTrial, hdL]),
    fun _ => Iff.rfl⟩

/-- **The deterministic answers are correct**: the levels `j ≤ M(n)` with `(a, j)` in the level
language are correct answers for the `#R(a) ^ k` tuples of witnesses. -/
private theorem answersCorrect_levelLanguage (a : α) :
    Probability.ApproximateCounting.AnswersCorrect (tupleLength R q (enc a).length)
      (#(R.witnessSet a) ^ copies q (enc a).length) fun j => (a, j) ∈ levelLanguage R q := by
  let n := (enc a).length
  let L (j : ℕ) := (trialSeedPoly R q).eval (encProd enc encUnary (a, j)).length
  set S := Fintype.piFinset fun _ : Fin (copies q n) => R.witnessSet a
  have hS : #S = #(R.witnessSet a) ^ copies q (enc a).length := Fintype.card_piFinset_const _ _
  have htrial (j) (s : BitString (L j)) : levelTrial R q ((a, j), List.ofFn s) = true ↔
      0 ∈ S.image fun x => levelHash (tupleLength R q n) (L j) j s (blocksEquiv.symm x) := by
    simp only [levelTrial, decide_eq_true_eq, R.mem_hashQuery_language_iff]
    rfl
  have hh (j) : Probability.IsPairwiseIndependentHash
      fun s x => levelHash (tupleLength R q n) (L j) j s (blocksEquiv.symm x) :=
    (isPairwiseIndependentHash_levelHash (le_eval_trialSeedPoly R q a j)).comp
      blocksEquiv.symm.injective
  have hsplit (j) : #{s : BitString (L j) | levelTrial R q ((a, j), List.ofFn s) = true} +
      #{s : BitString (L j) | levelTrial R q ((a, j), List.ofFn s) = false} = 2 ^ L j := by
    simpa only [Bool.not_eq_true, card_univ, BitString.card] using
      card_filter_add_card_filter_not (s := univ)
        fun s : BitString (L j) => levelTrial R q ((a, j), List.ofFn s) = true
  have hyes (j) (hj : 4 * 2 ^ j ≤ #S) : (a, j) ∈ levelLanguage R q := by
    refine SipserLautemann.alternation_verifier_of_accepts ?_
    change 2 * 2 ^ L j ≤ 3 * #{s : BitString (L j) | levelTrial R q ((a, j), List.ofFn s) = true}
    have hb := (hh j).four_mul_card_filter_notMem_image_le (S := S) (by rwa [BitString.card]) 0
    rw [BitString.card, ← congrArg Finset.card
      (filter_congr (p := fun s : BitString (L j) => levelTrial R q ((a, j), List.ofFn s) = false)
        fun s _ => by rw [← Bool.not_eq_true, htrial])] at hb
    linarith [hsplit j]
  have hno (j) (hj : 4 * #S ≤ 2 ^ j) : (a, j) ∉ levelLanguage R q := by
    refine SipserLautemann.not_alternation_verifier_of_rejects ?_
    change 2 * 2 ^ L j ≤ 3 * #{s : BitString (L j) | levelTrial R q ((a, j), List.ofFn s) = false}
    have hb := (hh j).four_mul_card_filter_mem_image_le (S := S) (by rwa [BitString.card]) 0
    rw [BitString.card, ← congrArg Finset.card
      (filter_congr (p := fun s : BitString (L j) => levelTrial R q ((a, j), List.ofFn s) = true)
        fun s _ => htrial j s)] at hb
    linarith [hsplit j]
  refine ⟨⟨fun h0 => by_contra fun hc => hno 0 (by omega) h0, fun hc => ?_⟩,
    fun j _ hj => hyes j (by omega), fun j _ hj => hno j (by omega)⟩
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (hS ▸ hc)
  refine SipserLautemann.alternation_verifier_of_accepts (by
    rw [filter_true_of_mem fun s _ => (htrial 0 s).2 (mem_image.2 ⟨x, hx, Subsingleton.elim _ _⟩),
      card_univ, BitString.card]
    omega)

/-- **The deterministic estimate is accurate**: for decided levels `b j ↔ (a, j) ∈ levelLanguage`
and a positive precision `q(n)`, the `k(n)`-th root of `16` times the estimate from these answers
lies between `#R(a)` and `(1 + 1 / q(n)) #R(a)`. -/
private theorem le_and_mul_le_nthRoot_estimate (a : α) (hq : q.eval (enc a).length ≠ 0)
    {b : ℕ → Prop} [DecidablePred b] (hb : ∀ j, b j ↔ (a, j) ∈ levelLanguage R q) :
    #(R.witnessSet a) ≤ Nat.nthRoot (copies q (enc a).length)
        (16 * Probability.ApproximateCounting.estimate (tupleLength R q (enc a).length) b) ∧
      q.eval (enc a).length * Nat.nthRoot (copies q (enc a).length)
          (16 * Probability.ApproximateCounting.estimate (tupleLength R q (enc a).length) b) ≤
        (q.eval (enc a).length + 1) * #(R.witnessSet a) := by
  classical
  have hc := answersCorrect_levelLanguage R q a
  have hle := hc.estimate_le
  rw [estimate_congr hb]
  exact Probability.ApproximateCounting.le_nthRoot_and_mul_nthRoot_le (by simp [copies, hq])
    (hc.le_estimate (card_witnessSet_pow_le R q a)) (by omega)
    (Probability.ApproximateCounting.two_pow_mul_pow_le_add_one_pow 7 hq)

end Stockmeyer

namespace SharpP

open Stockmeyer

variable {enc : α ↪ List Bool}

/-- **Stockmeyer's approximate counting for `#P` functions, with a `SAT` oracle.** This is a step
toward Goldreich's Theorem 6.27 [Goldreich2007Draft] [Stockmeyer1983], not the cited result: it
approximates functions `f ∈ #P`, which count the accepted certificates of exactly the prescribed
length, while the theorem counts the solutions of any polynomially balanced PC relation (`FNP`).
The theorem itself is `FNP.exists_approxCount_SAT`, which transports those counts into `#P` by
`searchCount_mem_SharpP`.

For every positive polynomial `q`, a polynomial-time oracle algorithm with the `SAT` oracle,
reading `ℓ(n)` random bits for a polynomial `ℓ`, outputs an estimate `E` that misses `f(a)` by
more than `f(a) / q(n)` with probability at most `2 ^ (-n)`, `n` the encoded length of `a`. The
oracle is the set of encoded satisfiable formulas, and the estimate is a natural number. -/
theorem exists_approxCount_SAT {f : α → ℕ} (hf : f ∈ SharpP enc) (q : Polynomial ℕ)
    (hq : ∀ n, q.eval n ≠ 0) :
    ∃ (ℓ : Polynomial ℕ) (E : α × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (encCNF '' SAT) E (encProd enc encBits) encNat ∧
      ∀ a, dens {r : BitString (ℓ.eval (enc a).length) |
        (f a : ℚ) / q.eval (enc a).length < |(E (a, List.ofFn r) : ℚ) - f a|} ≤
        (2 ^ (enc a).length)⁻¹ := by
  obtain ⟨p, V, hV, hfV⟩ := hf
  let R : NPRelation enc := ⟨p, V, hV⟩
  refine ⟨randomLengthPoly R q, estimator R q, computableInPolyTimeWithOracle_estimator R q,
    fun a => ?_⟩
  rw [eval_randomLengthPoly, hfV a, ← R.card_witnessSet a]
  exact (dens_lt_abs_estimator_sub_le R q a (hq _)).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))

/-- The precision `P = ⌈1 / ε⌉ + 1` has `1 ≤ ε P`. -/
private theorem one_le_mul_ceil_inv_add_one {ε : ℚ} (hε : 0 < ε) :
    1 ≤ ε * ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℚ) := by
  push_cast
  nlinarith [Nat.le_ceil ε⁻¹, mul_inv_cancel₀ hε.ne']

/-- The factor `1 - ε` from the relative error `1 / P` with `1 ≤ ε P`: if `c ≤ E` and
`P E ≤ (P + 1) c`, then `(1 - ε) c ≤ E` and `(1 - ε) E ≤ c`. -/
private theorem one_sub_mul_le_and_one_sub_mul_le {ε : ℚ} {P c E : ℕ} (hεP : 1 ≤ ε * P)
    (hle : c ≤ E) (hmul : P * E ≤ (P + 1) * c) : (1 - ε) * c ≤ E ∧ (1 - ε) * E ≤ c := by
  have hle' : (c : ℚ) ≤ E := by exact_mod_cast hle
  have hmul' : (P : ℚ) * E ≤ ((P : ℚ) + 1) * c := by exact_mod_cast hmul
  have hP0 : (0 : ℚ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by norm_num [h] at hεP)
  have hε : 0 < ε := by nlinarith
  exact ⟨by nlinarith, by rcases le_or_gt 1 ε with _ | _ <;> nlinarith⟩

/-- **Approximate counting under `NP ⊆ P`** [Arora and Barak, Chapter 9, Exercise 6][AroraBarak07]:
if `NP ⊆ P`, then for every function `f ∈ #P` and every `ε > 0` a polynomial-time algorithm
reading `ℓ(n)` random bits, for a polynomial `ℓ`, approximates `f` within the factor `1 - ε`,
`(1 - ε) f(a) ≤ A(a)` and `(1 - ε) A(a) ≤ f(a)`, with probability at least `2 / 3`; for
`0 < ε < 1` the second inequality reads `A(a) ≤ f(a) / (1 - ε)`. For `ε = 1 / 2` this
is the approximation within the factor `1 / 2`, `f(a) / 2 ≤ A(a) ≤ 2 f(a)`, of the exercise's
first part. The algorithm is Stockmeyer's estimator (`Cslib.Complexity.Stockmeyer.estimator`)
with the constant precision `⌈1 / ε⌉ + 1`, whose `NP` queries are answered in polynomial time.
The deterministic form is `SharpP.exists_deterministic_approx_of_NP_subset_P`. -/
theorem exists_approx_of_NP_subset_P
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) {f : α → ℕ}
    (hf : f ∈ SharpP enc) {ε : ℚ} (hε : 0 < ε) :
    ∃ (ℓ : Polynomial ℕ) (A : α × List Bool → ℕ),
      ComputableInPolyTime A (encProd enc encBits) encNat ∧
      ∀ a, 2 / 3 ≤ dens {r : BitString (ℓ.eval (enc a).length) |
        (1 - ε) * f a ≤ A (a, List.ofFn r) ∧ (1 - ε) * A (a, List.ofFn r) ≤ f a} := by
  obtain ⟨p, V, hV, hfV⟩ := hf
  let R : NPRelation enc := ⟨p, V, hV⟩
  let P : ℕ := ⌈ε⁻¹⌉₊ + 1
  refine ⟨randomLengthPoly R (Polynomial.C P), estimator R (Polynomial.C P),
    computableInPolyTime_estimator_of_NP_subset_P R _ h, fun a => ?_⟩
  rw [eval_randomLengthPoly]
  refine le_trans ?_
    ((one_sub_inv_two_pow_le_dens_estimator R (Polynomial.C P) a (by simp [P])).trans
    (dens_le_dens fun r hr => ?_))
  · have hinv : ((2 : ℚ≥0) ^ ((enc a).length + 2))⁻¹ ≤ 1 / 4 :=
      (inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 _))).trans_eq
        (by norm_num)
    rw [le_tsub_iff_right (hinv.trans (by norm_num [← NNRat.coe_le_coe]))]
    exact le_trans (add_le_add_right hinv _) (by norm_num [← NNRat.coe_le_coe])
  · simp only [mem_filter, mem_univ, true_and, Polynomial.eval_C] at hr ⊢
    rw [hfV a, ← R.card_witnessSet a]
    exact one_sub_mul_le_and_one_sub_mul_le (one_le_mul_ceil_inv_add_one hε) hr.1 hr.2

/-- **Deterministic approximate counting under `NP ⊆ P`**, with any polynomial precision: if
`NP ⊆ P`, then for every function `f ∈ #P` and every positive polynomial `q`, a deterministic
polynomial-time algorithm `A` has `f(a) ≤ A(a) ≤ (1 + 1 / q(n)) f(a)` for every instance `a`, `n`
its encoded length. The algorithm decides each level `j` of Stockmeyer's estimate for the
`7 q(n)`-fold power of the witness set by a `Σ₂` language, the Sipser–Lautemann shift cover of
the hashed lower-bound queries of that level, which is in `P` as the polynomial hierarchy
collapses (`PH_eq_P_of_NP_subset_P`); it outputs the `7 q(n)`-th root of `16` times the estimate
from these answers. -/
theorem exists_deterministic_approxCount_of_NP_subset_P
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) {f : α → ℕ}
    (hf : f ∈ SharpP enc) (q : Polynomial ℕ) (hq : ∀ n, q.eval n ≠ 0) :
    ∃ A : α → ℕ, ComputableInPolyTime A enc encNat ∧
      ∀ a, f a ≤ A a ∧ q.eval (enc a).length * A a ≤ (q.eval (enc a).length + 1) * f a := by
  classical
  obtain ⟨p, V, hV, hfV⟩ := hf
  let R : NPRelation enc := ⟨p, V, hV⟩
  obtain ⟨D, hD, hDL⟩ := levelLanguage_mem_P R q h
  refine ⟨fun a => Nat.nthRoot (copies q (enc a).length)
      (16 * Probability.ApproximateCounting.estimate (tupleLength R q (enc a).length)
        fun j => D (a, j) = true),
    computableInPolyTime_nthRoot_estimate (by polytime) (by polytime) hD, fun a => ?_⟩
  rw [hfV a, ← R.card_witnessSet a]
  exact le_and_mul_le_nthRoot_estimate R q a (hq _) fun j => (hDL (a, j)).symm

/-- **Deterministic approximate counting under `NP ⊆ P`** [Arora and Barak, Chapter 9, Exercise
6(c)][AroraBarak07]: if `NP ⊆ P`, then for every function `f ∈ #P` and every `ε > 0` a
deterministic polynomial-time algorithm `A` approximates `f` within the factor `1 - ε`,
`(1 - ε) f(a) ≤ A(a)` and `(1 - ε) A(a) ≤ f(a)`, for every instance `a`; for `0 < ε < 1` the
second inequality reads `A(a) ≤ f(a) / (1 - ε)`, and `ε = 1 / 2` gives the deterministic form
`f(a) / 2 ≤ A(a) ≤ 2 f(a)` of the exercise's part (a). Instances are encoded by `enc` and the
output in binary (`encNat`). The algorithm is that of
`SharpP.exists_deterministic_approxCount_of_NP_subset_P` with the constant precision
`⌈1 / ε⌉ + 1`; the book's hint derandomizes through `BPP ⊆ Σ₂` (Sipser–Gács–Lautemann, Theorem
7.18 of the draft), which is applied here to each level of the estimate. -/
theorem exists_deterministic_approx_of_NP_subset_P
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ P encB) {f : α → ℕ}
    (hf : f ∈ SharpP enc) {ε : ℚ} (hε : 0 < ε) :
    ∃ A : α → ℕ, ComputableInPolyTime A enc encNat ∧
      ∀ a, (1 - ε) * f a ≤ A a ∧ (1 - ε) * A a ≤ f a := by
  obtain ⟨A, hA, hAf⟩ := exists_deterministic_approxCount_of_NP_subset_P h hf
    (Polynomial.C (⌈ε⁻¹⌉₊ + 1)) fun _ => by simp
  exact ⟨A, hA, fun a => one_sub_mul_le_and_one_sub_mul_le (one_le_mul_ceil_inv_add_one hε)
    (hAf a).1 (by simpa only [Polynomial.eval_C] using (hAf a).2)⟩

end SharpP

namespace FNP

variable {enc : α ↪ List Bool}

/-- **Stockmeyer's approximate counting** [Goldreich, Theorem 6.27][Goldreich2007Draft]
[Stockmeyer1983]: for every polynomially balanced, polynomial-time checkable search relation `R`
(Goldreich's `PC`, here `FNP`) and every positive polynomial `q`, a polynomial-time oracle
algorithm with the `SAT` oracle, reading `ℓ(n)` random bits for a polynomial `ℓ`, outputs an
estimate `E` of the number `#R(a) = searchCount R a` of solutions of `a` that misses it by more
than `#R(a) / q(n)` with probability at most `2 ^ (-n)`, `n` the encoded length of `a`. The
oracle is the set of encoded satisfiable formulas, and the estimate is a natural number, a special
case of Goldreich's rational output. Solutions of all lengths are counted: the count is moved
into `#P` by `searchCount_mem_SharpP` and approximated by `SharpP.exists_approxCount_SAT`. -/
theorem exists_approxCount_SAT {R : α → List Bool → Prop} (hR : R ∈ FNP enc)
    (q : Polynomial ℕ) (hq : ∀ n, q.eval n ≠ 0) :
    ∃ (ℓ : Polynomial ℕ) (E : α × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (encCNF '' SAT) E (encProd enc encBits) encNat ∧
      ∀ a, dens {r : BitString (ℓ.eval (enc a).length) |
        (searchCount R a : ℚ) / q.eval (enc a).length <
          |(E (a, List.ofFn r) : ℚ) - searchCount R a|} ≤ (2 ^ (enc a).length)⁻¹ :=
  SharpP.exists_approxCount_SAT (searchCount_mem_SharpP hR) q hq

end FNP

/-- **Approximate counting with an `S_R` oracle** [Goldreich, Exercise 6.39][Goldreich2007Draft],
its approximate-counting half: for every polynomially balanced, polynomial-time checkable search
relation `R` (Goldreich's `PC`, here `FNP`) whose solution-existence language
`S_R = searchDomain R` is `NP`-hard, and every positive polynomial `q`, approximating the number
`#R(a) = searchCount R a` of solutions within `#R(a) / q(n)` randomly reduces to deciding `S_R`.
A polynomial-time oracle algorithm with the oracle `enc '' searchDomain R`, reading `ℓ(n)` random
bits for a polynomial `ℓ`, misses `#R(a)` by more than `#R(a) / q(n)` with probability at most
`2 ^ (-n)`, `n` the encoded length of `a`. Every PC-complete `R` qualifies: a Levin reduction of
another relation to `R` is a Karp reduction of the languages (`LevinHard.npHard`). Following the
source's guideline, the `SAT` oracle of Stockmeyer's algorithm (`FNP.exists_approxCount_SAT`)
is replaced by `S_R` through a Karp reduction of `SAT` to `S_R`. The exercise's
uniform-generation half is not proved here. -/
theorem FNP.exists_approxCount_of_npHard {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    (hR : R ∈ FNP enc) (hS : NPHard enc (searchDomain R)) (q : Polynomial ℕ)
    (hq : ∀ n, q.eval n ≠ 0) :
    ∃ (ℓ : Polynomial ℕ) (E : α × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (enc '' searchDomain R) E (encProd enc encBits) encNat ∧
      ∀ a, dens {r : BitString (ℓ.eval (enc a).length) |
        (searchCount R a : ℚ) / q.eval (enc a).length <
          |(E (a, List.ofFn r) : ℚ) - searchCount R a|} ≤ (2 ^ (enc a).length)⁻¹ := by
  obtain ⟨ℓ, E, hE, hacc⟩ := FNP.exists_approxCount_SAT hR q hq
  obtain ⟨f, hf, hfR⟩ := hS encBits (encCNF '' SAT) image_SAT_mem_NP
  exact ⟨ℓ, E, hE.of_polyTimeReducible ⟨fun w => enc (f w), hf.encoding_comp,
    fun w => by rw [hfR w, enc.injective.mem_set_image]⟩, hacc⟩

end Cslib.Complexity
