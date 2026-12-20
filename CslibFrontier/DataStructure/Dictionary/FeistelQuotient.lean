/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Data.LawfulXor.Equiv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.ChooseLog
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.WramOmega

/-!
# One-round Feistel quotienting and universal succinct bit accounting

This file formalizes the one-round Feistel permutation used for quotienting keys in succinct hash
tables ([Arbitman, Naor and Segev, FOCS 2010, Claim 5.7][ArbitmanNaorSegev2010];
[Bender, Conway, Farach-Colton, Kuszmaul and Tagliavini, *J. ACM* 2023, Section 7, arXiv
pp. 31–33][BenderConwayFarachColtonKuszmaulTagliavini2023]) together with the universal
bit-accounting inequality comparing quotient + value storage against the information-theoretic
optimum `Dynamic.optBits U V n = ⌈log₂ C(U, n)⌉ + n * ⌈log₂ V⌉` for every `n`.

Given a universe bound `U`, capacity `n ≤ U`, and bucket bit-width
`b = bucketBits n = ⌊log₂ n⌋ - 3 * logLogFactor n`:
1. Every key `u < U` has `keyBits U = ⌈log₂ U⌉` bits and splits into a low `b`-bit part
   `keyLow b u = u % 2^b` and a high `(keyBits U - b)`-bit quotient `keyQuotient b u = u / 2^b`.
2. Given a hash function `h1 : ℕ → ℕ`, key `u` maps to bucket
   `feistelBucket b h1 u = (h1 (keyQuotient b u) % 2^b) ^^^ keyLow b u < 2^b`
   and stores only `keyQuotient b u < 2^(quotientBits U n)`.
3. From `(bucket, keyQuotient b u)`, `feistelReconstruct b h1 bucket (keyQuotient b u)` recovers
   `u` uniquely (`feistelReconstruct_feistelBucket`). Consequently, distinct keys sharing the same
   quotient always map to distinct Feistel buckets (`feistelBucket_ne_of_keyQuotient_eq_of_ne`).
4. For every `n`, storing `n` quotients of `quotientBits U n` bits and `n` values of
   `valBits V = ⌈log₂ V⌉` bits uses at most
   `Dynamic.optBits U V n + 5 * n * Dynamic.logLogFactor n` bits (`quotient_val_bits_le_optBits`).

## Main definitions

* `Cslib.DataStructure.Dictionary.FeistelQuotient.keyBits`, `valBits`, `slabScale`, `bucketBits`,
  `numBuckets`, `quotientBits`: bit-width and bucket/slab parameters.
* `Cslib.DataStructure.Dictionary.FeistelQuotient.keyLow`, `keyQuotient`, `feistelBucket`,
  `feistelReconstruct`, `feistelXor`: one-round Feistel bucket assignment and key reconstruction.

## Main results

* `bucketBits_le_keyBits`, `quotientBits_add_bucketBits`: `bucketBits n ≤ keyBits U` and
  `quotientBits U n + bucketBits n = keyBits U` for all `n ≤ U`.
* `feistelReconstruct_feistelBucket`, `eq_of_feistelBucket_eq_of_keyQuotient_eq`,
  `feistelBucket_ne_of_keyQuotient_eq_of_ne`: exact invertibility of Feistel quotienting.
* `pow_le_pow_mul_choose`: `U ^ n ≤ n ^ n * U.choose n` for all `n ≤ U`.
* `quotient_bits_le_choose`, `quotient_val_bits_le_optBits`: universal succinct bit accounting
  valid for all `n`.
* `expect_card_xor_keyLow_eq`, `expect_card_feistelXor_eq_on`,
  `expect_feistelXor_mul_sub_one_le_on`, `expect_feistelXor_overflow_le_on`: uniform XOR-bucket
  expectation and pairwise/3-wise independence bounds for Feistel bucket and micro-chain
  collisions and bucket overflow.

## References

* [Y. Arbitman, M. Naor and G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations
  with a Succinct Representation*, Claim 5.7][ArbitmanNaorSegev2010]
* [M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg Hashing:
  Optimizing Many Hash-Table Criteria at Once*,
  Section 7][BenderConwayFarachColtonKuszmaulTagliavini2023]
-/

public section

namespace Cslib.DataStructure.Dictionary.FeistelQuotient

open Cslib.DataStructure.Dictionary

/-! ## Section 1: Bit-width parameters and bucket/slab scales -/

/-- Number of bits `⌈log₂ U⌉` needed to represent keys in `Fin U`. -/
@[expose]
def keyBits (U : ℕ) : ℕ :=
  Nat.clog 2 U

/-- Number of bits `⌈log₂ V⌉` needed to represent values in `Fin V`. -/
@[expose, wram_arith]
def valBits (V : ℕ) : ℕ :=
  Nat.clog 2 V

/-- Poly-logarithmic scale parameter `L = 2^(logLogFactor n) ≥ 2`, satisfying
`log₂ n ≤ L ≤ 2 * ⌈log₂ (max n 4)⌉`. -/
@[expose]
def slabScale (n : ℕ) : ℕ :=
  2 ^ Dynamic.logLogFactor n

/-- Number of bucket index bits `b = ⌊log₂ n⌋ - 3 * logLogFactor n`. -/
@[expose, wram_arith]
def bucketBits (n : ℕ) : ℕ :=
  Nat.log 2 n - 3 * Dynamic.logLogFactor n

/-- Number of Feistel buckets `M = 2^(bucketBits n)`. -/
@[expose]
def numBuckets (n : ℕ) : ℕ :=
  2 ^ bucketBits n

/-- Number of stored quotient bits per key `q_bits = ⌈log₂ U⌉ - bucketBits n`. -/
@[expose, wram_arith]
def quotientBits (U n : ℕ) : ℕ :=
  keyBits U - bucketBits n

/-- `slabScale n` is always at least `2`. -/
theorem two_le_slabScale (n : ℕ) : 2 ≤ slabScale n :=
  Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp (Dynamic.one_le_logLogFactor n)) 2

/-- `slabScale n` is always positive. -/
theorem slabScale_pos (n : ℕ) : 0 < slabScale n :=
  Nat.lt_of_lt_of_le (by decide) (two_le_slabScale n)

/-- `numBuckets n` is always positive. -/
theorem numBuckets_pos (n : ℕ) : 0 < numBuckets n :=
  Nat.two_pow_pos _

/-- Whenever `n ≤ U`, the bucket bit-width `bucketBits n` is at most `keyBits U`. -/
theorem bucketBits_le_keyBits {U n : ℕ} (hnU : n ≤ U) :
    bucketBits n ≤ keyBits U :=
  (Nat.sub_le _ _).trans ((Nat.log_mono_right hnU).trans (Nat.log_le_clog 2 U))

/-- Whenever `n ≤ U`, `quotientBits U n + bucketBits n = keyBits U`. -/
theorem quotientBits_add_bucketBits {U n : ℕ} (hnU : n ≤ U) :
    quotientBits U n + bucketBits n = keyBits U :=
  Nat.sub_add_cancel (bucketBits_le_keyBits hnU)

/-- If `U ≤ 2 ^ w`, then `quotientBits U n ≤ w`. -/
theorem quotientBits_le_of_le_pow {U w n : ℕ} (hU : U ≤ 2 ^ w) :
    quotientBits U n ≤ w :=
  (Nat.sub_le _ _).trans (Nat.clog_le_of_le_pow hU)

/-- For every `n`, `n ≤ 2 ^ (bucketBits n + 3 * Dynamic.logLogFactor n + 1)`. -/
theorem le_two_pow_bucketBits_add (n : ℕ) :
    n ≤ 2 ^ (bucketBits n + 3 * Dynamic.logLogFactor n + 1) :=
  (Nat.lt_pow_succ_log_self (by decide) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by wram_omega))

/-- For every `n`, `n ≤ 2 * numBuckets n * (slabScale n) ^ 3`. -/
theorem le_two_mul_numBuckets_mul_slabScale_cubed (n : ℕ) :
    n ≤ 2 * numBuckets n * (slabScale n) ^ 3 := by
  refine (le_two_pow_bucketBits_add n).trans_eq ?_
  unfold numBuckets slabScale
  ring

/-! ## Section 2: One-round Feistel quotienting and exact key reconstruction -/

/-- The low `b` bits `u % 2^b` of a key `u`. -/
@[expose]
def keyLow (b u : ℕ) : ℕ :=
  u % (2 ^ b)

/-- The quotient `u / 2^b` obtained by dropping the low `b` bits of `u`. -/
@[expose]
def keyQuotient (b u : ℕ) : ℕ :=
  u / (2 ^ b)

/-- One-round Feistel bucket index `(h1 (keyQuotient b u) % 2^b) ^^^ keyLow b u < 2^b`. -/
@[expose]
def feistelBucket (b : ℕ) (h1 : ℕ → ℕ) (u : ℕ) : ℕ :=
  (h1 (keyQuotient b u) % (2 ^ b)) ^^^ keyLow b u

/-- Inverse reconstruction of key `u` from its Feistel bucket index `bucket` and stored quotient
`q = keyQuotient b u`. -/
@[expose]
def feistelReconstruct (b : ℕ) (h1 : ℕ → ℕ) (bucket q : ℕ) : ℕ :=
  q * (2 ^ b) + ((h1 q % (2 ^ b)) ^^^ (bucket % (2 ^ b)))

/-- `keyLow b u` is strictly less than `2 ^ b`. -/
theorem keyLow_lt (b u : ℕ) : keyLow b u < 2 ^ b :=
  Nat.mod_lt u (by positivity)

/-- `feistelBucket b h1 u` is strictly less than `2 ^ b`. -/
theorem feistelBucket_lt (b : ℕ) (h1 : ℕ → ℕ) (u : ℕ) :
    feistelBucket b h1 u < 2 ^ b :=
  Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) (keyLow_lt b u)

/-- Whenever `n ≤ U` and `u < U`, the quotient `keyQuotient (bucketBits n) u` fits in
`quotientBits U n` bits (`< 2 ^ (quotientBits U n)`). -/
theorem keyQuotient_lt_two_pow_quotientBits {U n u : ℕ} (hnU : n ≤ U) (hu : u < U) :
    keyQuotient (bucketBits n) u < 2 ^ quotientBits U n := by
  unfold keyQuotient
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, quotientBits_add_bucketBits hnU]
  exact hu.trans_le (Nat.le_pow_clog (by decide) U)

/-- Reconstructing from `feistelBucket b h1 u` and `keyQuotient b u` recovers `u` exactly. -/
@[simp]
theorem feistelReconstruct_feistelBucket (b : ℕ) (h1 : ℕ → ℕ) (u : ℕ) :
    feistelReconstruct b h1 (feistelBucket b h1 u) (keyQuotient b u) = u := by
  rw [feistelReconstruct, Nat.mod_eq_of_lt (feistelBucket_lt b h1 u), feistelBucket,
    keyQuotient, keyLow, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.div_add_mod']

/-- Reconstructing any `(bucket, q)` with `bucket < 2 ^ b` produces a key whose Feistel bucket is
`bucket` and whose quotient is `q`. -/
theorem feistelBucket_feistelReconstruct {b : ℕ} (h1 : ℕ → ℕ) {bucket : ℕ} (hb : bucket < 2 ^ b)
    (q : ℕ) :
    feistelBucket b h1 (feistelReconstruct b h1 bucket q) = bucket ∧
      keyQuotient b (feistelReconstruct b h1 bucket q) = q := by
  have hr : (h1 q % 2 ^ b) ^^^ bucket < 2 ^ b :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hb
  have hq : keyQuotient b (feistelReconstruct b h1 bucket q) = q := by
    simp only [keyQuotient, feistelReconstruct, Nat.mod_eq_of_lt hb, Nat.mul_comm q,
      Nat.mul_add_div (by positivity : 0 < 2 ^ b), Nat.div_eq_of_lt hr, Nat.add_zero]
  refine ⟨?_, hq⟩
  rw [feistelBucket, hq]
  simp only [keyLow, feistelReconstruct, Nat.mod_eq_of_lt hb, Nat.mul_comm q, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Two keys landing in the same Feistel bucket with the same quotient are equal. -/
theorem eq_of_feistelBucket_eq_of_keyQuotient_eq {b : ℕ} {h1 : ℕ → ℕ} {u₁ u₂ : ℕ}
    (hb : feistelBucket b h1 u₁ = feistelBucket b h1 u₂)
    (hq : keyQuotient b u₁ = keyQuotient b u₂) :
    u₁ = u₂ := by
  rw [← feistelReconstruct_feistelBucket b h1 u₁, hb, hq, feistelReconstruct_feistelBucket]

/-- Two distinct keys that share the same quotient `keyQuotient b u₁ = keyQuotient b u₂` always map
to distinct Feistel buckets for every hash function `h1`. -/
theorem feistelBucket_ne_of_keyQuotient_eq_of_ne {b : ℕ} {h1 : ℕ → ℕ} {u₁ u₂ : ℕ}
    (hq : keyQuotient b u₁ = keyQuotient b u₂) (hne : u₁ ≠ u₂) :
    feistelBucket b h1 u₁ ≠ feistelBucket b h1 u₂ :=
  fun hb => hne (eq_of_feistelBucket_eq_of_keyQuotient_eq hb hq)

/-! ## Section 3: Universal quotienting bit accounting against `Dynamic.optBits` -/

/-- For all `n ≤ U`, `U ^ n ≤ n ^ n * U.choose n`. -/
theorem pow_le_pow_mul_choose {U n : ℕ} (hnU : n ≤ U) :
    U ^ n ≤ n ^ n * U.choose n := by
  simpa [Nat.choose_self, Nat.mul_comm] using Nat.choose_mul_pow_le hnU n

/-- Universal quotient bit bound: for every `n`, storing `n` quotients of `quotientBits U n` bits
uses at most `⌈log₂ C(U, n)⌉ + 5 * n * Dynamic.logLogFactor n` bits. When `U < n` the binomial
vanishes and `quotientBits U n ≤ 3 * Dynamic.logLogFactor n + 1`. -/
theorem quotient_bits_le_choose {U n : ℕ} :
    n * quotientBits U n ≤
      Nat.clog 2 (U.choose n) + 5 * n * Dynamic.logLogFactor n := by
  have hll := Dynamic.one_le_logLogFactor n
  rcases lt_or_ge U n with hUn | hnU
  · have hkey : keyBits U ≤ Nat.log 2 n + 1 := Nat.clog_le_of_le_pow
      (hUn.le.trans (Nat.lt_pow_succ_log_self (by decide) n).le)
    have hq : quotientBits U n ≤ 3 * Dynamic.logLogFactor n + 1 := by wram_omega
    nlinarith
  · have hexp := Nat.mul_clog_le_add_clog_choose Nat.one_lt_two hnU (le_two_pow_bucketBits_add n)
    have hsplit : Nat.clog 2 U = quotientBits U n + bucketBits n :=
      (quotientBits_add_bucketBits hnU).symm
    nlinarith

/-- Universal quotient + value bit bound: for every `n` and `V`, storing `n` quotients of
`quotientBits U n` bits and `n` values of `valBits V = ⌈log₂ V⌉` bits uses at most
`Dynamic.optBits U V n + 5 * n * Dynamic.logLogFactor n` bits. -/
theorem quotient_val_bits_le_optBits {U V n : ℕ} :
    n * (quotientBits U n + valBits V) ≤
      Dynamic.optBits U V n + 5 * n * Dynamic.logLogFactor n := by
  rw [Nat.mul_add]
  wram_omega [quotient_bits_le_choose (U := U) (n := n)]

/-! ## Section 4: Pairwise and 3-wise independence bounds for Feistel buckets and micro-chains -/

section ProbabilityBounds

open Cslib.Probability Finset
open scoped BigOperators

variable {ι Q : Type*} [Fintype ι]

/-- Typed Feistel XOR map sending key `u : Fin U` to
`⟨(H i (qOf u)).val ^^^ keyLow b u.val, ...⟩ : Fin (2 ^ m)` whenever `b ≤ m`.
When `m = b`, this is the Feistel bucket index in `Fin (2 ^ b)`; when `m = b + p`, its low `b`
bits give the Feistel bucket index and its high `p` bits give the per-bucket micro-chain index. -/
@[expose]
def feistelXor {U : ℕ} (b m : ℕ) (hbm : b ≤ m) (qOf : Fin U → Q)
    (H : ι → Q → Fin (2 ^ m)) (i : ι) (u : Fin U) : Fin (2 ^ m) :=
  ⟨(H i (qOf u)).val ^^^ keyLow b u.val,
    Nat.xor_lt_two_pow (H i (qOf u)).isLt
      ((keyLow_lt b u.val).trans_le (Nat.pow_le_pow_right (by decide) hbm))⟩

omit [Fintype ι] in
/-- Two distinct keys sharing the same `qOf` value and the same `keyQuotient b` value never collide
under `feistelXor`, for any seed `i`. -/
theorem feistelXor_ne_of_qOf_eq_pt {U b m : ℕ} (hbm : b ≤ m) (qOf : Fin U → Q)
    (H : ι → Q → Fin (2 ^ m)) (i : ι) {u₁ u₂ : Fin U}
    (hquot : keyQuotient b u₁.val = keyQuotient b u₂.val)
    (hne : u₁ ≠ u₂) (hqq : qOf u₁ = qOf u₂) :
    feistelXor b m hbm qOf H i u₁ ≠ feistelXor b m hbm qOf H i u₂ := by
  intro heq
  have hval : (H i (qOf u₁)).val ^^^ keyLow b u₁.val =
      (H i (qOf u₂)).val ^^^ keyLow b u₂.val := congrArg Fin.val heq
  rw [hqq, xor_eq_iff_right_eq, xor_cancel_left] at hval
  exact hne <| Fin.ext <| by
    rw [← Nat.div_add_mod u₁.val (2 ^ b), ← Nat.div_add_mod u₂.val (2 ^ b)]
    exact congrArg₂ (2 ^ b * · + ·) hquot hval

omit [Fintype ι] in
/-- Two `feistelXor` values are equal iff `H i (qOf u₁)` equals `Equiv.xor Δ (H i (qOf u₂))`. -/
theorem feistelXor_eq_iff {U b m : ℕ} (hbm : b ≤ m) (qOf : Fin U → Q)
    (H : ι → Q → Fin (2 ^ m)) (i : ι) (u₁ u₂ : Fin U) :
    feistelXor b m hbm qOf H i u₁ = feistelXor b m hbm qOf H i u₂ ↔
      H i (qOf u₁) =
        Equiv.xor ⟨keyLow b u₂.val ^^^ keyLow b u₁.val,
          Nat.xor_lt_two_pow
            ((keyLow_lt b u₂.val).trans_le (Nat.pow_le_pow_right (by decide) hbm))
            ((keyLow_lt b u₁.val).trans_le (Nat.pow_le_pow_right (by decide) hbm))⟩
          (H i (qOf u₂)) := by
  have hk (u : Fin U) : keyLow b u.val < 2 ^ m :=
    (keyLow_lt b u.val).trans_le (Nat.pow_le_pow_right (by decide) hbm)
  simp only [feistelXor, Equiv.xor_apply, Fin.ext_iff]
  change (H i (qOf u₁)).val ^^^ keyLow b u₁.val = (H i (qOf u₂)).val ^^^ keyLow b u₂.val ↔
    (H i (qOf u₁)).val =
      ((keyLow b u₂.val ^^^ keyLow b u₁.val) ^^^ (H i (qOf u₂)).val) % 2 ^ m
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hk u₂) (hk u₁))
    (H i (qOf u₂)).isLt), Nat.xor_comm _ (H i (qOf u₂)).val, ← Nat.xor_assoc]
  exact xor_eq_iff_left_eq _ _ _

omit [Fintype ι] in
/-- When `qOf` is quotient-injective on `insert u (S.erase u)`, only keys with `qOf x ≠ qOf u` can
collide with `u` under `feistelXor`, so the collision filter may first discard same-`qOf` keys. -/
private theorem filter_feistelXor_eq_filter_qOf_ne [DecidableEq Q] {U b m : ℕ} (hbm : b ≤ m)
    (qOf : Fin U → Q) (H : ι → Q → Fin (2 ^ m)) (i : ι) (S : Finset (Fin U)) (u : Fin U)
    (hq : ∀ u₁ ∈ insert u (S.erase u), ∀ u₂ ∈ insert u (S.erase u),
      qOf u₁ = qOf u₂ → keyQuotient b u₁.val = keyQuotient b u₂.val) :
    {x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} =
      {x ∈ {x ∈ S.erase u | qOf x ≠ qOf u} |
        feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} := by
  ext x
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨hne, hxS⟩, hcoll⟩ => ⟨⟨⟨hne, hxS⟩, fun hqq => feistelXor_ne_of_qOf_eq_pt hbm qOf H i
      (hq x (mem_insert_of_mem (mem_erase.mpr ⟨hne, hxS⟩)) u (mem_insert_self u _) hqq)
      hne hqq hcoll⟩, hcoll⟩, fun ⟨⟨h1, _⟩, hcoll⟩ => ⟨h1, hcoll⟩⟩

/-- For a pairwise independent hash family `H` and distinct quotients `q₁ ≠ q₂`, the probability
that `H i q₁ = e (H i q₂)` is `1 / |Y|`. -/
theorem expect_boole_apply_eq_equiv {Y 𝕜 : Type*} [Fintype Y] [DecidableEq Y]
    [Semifield 𝕜] [CharZero 𝕜] {H : ι → Q → Y} (hh : IsPairwiseIndependentHash H)
    {q₁ q₂ : Q} (hne : q₁ ≠ q₂) (e : Y ≃ Y) :
    𝔼 i, (if H i q₁ = e (H i q₂) then (1 : 𝕜) else 0) = (Fintype.card Y : 𝕜)⁻¹ := by
  rw [show (𝔼 i, if H i q₁ = e (H i q₂) then (1 : 𝕜) else 0) =
      𝔼 i, ∑ y : Y, if H i q₂ = y ∧ H i q₁ = e y then (1 : 𝕜) else 0 by
    simp only [ite_and, Fintype.sum_ite_eq], expect_sum_comm]
  simp only [Fintype.expect_boole, hh.dens_filter_apply_eq_and_apply_eq hne.symm,
    NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast, sum_const, card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Y : 𝕜) = 0
  · simp [h]
  · rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Under a pairwise independent hash `H : ι → Q → Fin (2 ^ m)`, for any `S : Finset (Fin U)` and
`u : Fin U` such that `qOf` is quotient-injective on `insert u (S.erase u)`, the expected number of
keys `x ∈ S.erase u` colliding with `u` under `feistelXor` is
`#({x ∈ S.erase u | qOf x ≠ qOf u}) / 2 ^ m`. -/
theorem expect_card_feistelXor_eq_on [DecidableEq Q] {U b m : ℕ} {𝕜 : Type*}
    [Semifield 𝕜] [CharZero 𝕜]
    (hbm : b ≤ m) {qOf : Fin U → Q}
    {H : ι → Q → Fin (2 ^ m)} (hh : IsPairwiseIndependentHash H)
    (S : Finset (Fin U)) (u : Fin U)
    (hq : ∀ u₁ ∈ insert u (S.erase u), ∀ u₂ ∈ insert u (S.erase u),
      qOf u₁ = qOf u₂ → keyQuotient b u₁.val = keyQuotient b u₂.val) :
    𝔼 i, (#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : 𝕜) =
      (#{x ∈ S.erase u | qOf x ≠ qOf u} : 𝕜) / (2 ^ m : 𝕜) := by
  rw [show (𝔼 i,
        (#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : 𝕜)) =
      𝔼 i, ∑ x ∈ {x ∈ S.erase u | qOf x ≠ qOf u},
        if feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u then (1 : 𝕜) else 0 by
    simp only [sum_boole, ← filter_feistelXor_eq_filter_qOf_ne hbm qOf H _ S u hq],
    expect_sum_comm]
  have hterm : ∀ x ∈ {x ∈ S.erase u | qOf x ≠ qOf u},
      𝔼 i, (if feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u then (1 : 𝕜) else 0) =
        (2 ^ m : 𝕜)⁻¹ := fun x hx => by
    simp_rw [feistelXor_eq_iff hbm qOf H _ x u]
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      expect_boole_apply_eq_equiv (𝕜 := 𝕜) hh (mem_filter.mp hx).2 _
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- For any finite key set `T : Finset (Fin U)` and target `b`-bit bucket `f : Fin (2 ^ b)`, the
expected number of keys `u ∈ T` satisfying `y.val ^^^ keyLow b u.val = f.val` for a uniformly
random `y : Fin (2 ^ b)` is `#T / 2 ^ b`. -/
theorem expect_card_xor_keyLow_eq {U b : ℕ} {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜]
    (T : Finset (Fin U)) (f : Fin (2 ^ b)) :
    𝔼 y : Fin (2 ^ b), (#{u ∈ T | (y.val ^^^ keyLow b u.val) = f.val} : 𝕜) =
      (#T : 𝕜) / ((2 ^ b : ℕ) : 𝕜) := by
  simp_rw [← Finset.sum_boole]
  rw [expect_sum_comm]
  have hterm (u : Fin U) :
      (𝔼 y : Fin (2 ^ b), if y.val ^^^ keyLow b u.val = f.val then (1 : 𝕜) else 0) =
        1 / ((2 ^ b : ℕ) : 𝕜) := by
    simp_rw [show ∀ y : Fin (2 ^ b), y.val ^^^ keyLow b u.val = f.val ↔
        y = ⟨f.val ^^^ keyLow b u.val, Nat.xor_lt_two_pow f.isLt (keyLow_lt _ _)⟩ from
      fun y => by simp only [Fin.ext_iff, xor_eq_iff_left_eq]]
    rw [Fintype.expect_ite_eq', Fintype.card_fin, NNRat.smul_def, mul_one, NNRat.cast_inv,
      NNRat.cast_natCast, one_div]
  rw [Finset.sum_congr rfl fun u _ => hterm u, sum_const, nsmul_eq_mul, mul_one_div]

/-- Under a 3-wise independent hash family `H`, the values at three pairwise distinct inputs
`q, q₁, q₂` are mutually independent and uniform. -/
theorem dens_filter_apply_eq_three {Y : Type*} [Fintype Y] [DecidableEq Y]
    {H : ι → Q → Y} (hh : IsKWiseIndependentHash 3 H)
    {q q₁ q₂ : Q} (hq₁ : q₁ ≠ q) (hq₂ : q₂ ≠ q) (h12 : q₁ ≠ q₂)
    (y y₁ y₂ : Y) :
    dens {i | H i q = y ∧ H i q₁ = y₁ ∧ H i q₂ = y₂} = ((Fintype.card Y : ℚ≥0) ^ 3)⁻¹ := by
  classical
  let T : Finset Q := {q, q₁, q₂}
  have hcard : #T = 3 := by grind
  rw [← hcard, ← hh.dens_filter_restrict_eq (T := T) (by omega)
    (fun z => if z.val = q then y else if z.val = q₁ then y₁ else y₂)]
  congr 1
  ext i
  simp only [T, mem_filter, mem_univ, true_and, funext_iff, Subtype.forall, mem_insert,
    mem_singleton, restrict]
  grind

/-- Under a 3-wise independent hash family `H` and pairwise distinct `q, q₁, q₂`, the probability
that `H i q₁ = e₁ (H i q)` and `H i q₂ = e₂ (H i q)` is `1 / |Y|²`. -/
theorem expect_boole_apply_eq_equiv_two {Y 𝕜 : Type*} [Fintype Y] [DecidableEq Y]
    [Semifield 𝕜] [CharZero 𝕜] {H : ι → Q → Y} (hh : IsKWiseIndependentHash 3 H)
    {q q₁ q₂ : Q} (hq₁ : q₁ ≠ q) (hq₂ : q₂ ≠ q) (h12 : q₁ ≠ q₂)
    (e₁ e₂ : Y ≃ Y) :
    𝔼 i, (if H i q₁ = e₁ (H i q) ∧ H i q₂ = e₂ (H i q) then (1 : 𝕜) else 0) =
      ((Fintype.card Y : 𝕜) ^ 2)⁻¹ := by
  rw [show (𝔼 i, if H i q₁ = e₁ (H i q) ∧ H i q₂ = e₂ (H i q) then (1 : 𝕜) else 0) =
      𝔼 i, ∑ y : Y, if H i q = y ∧ H i q₁ = e₁ y ∧ H i q₂ = e₂ y then (1 : 𝕜) else 0 by
    simp only [ite_and, Fintype.sum_ite_eq], expect_sum_comm]
  simp only [Fintype.expect_boole, dens_filter_apply_eq_three hh hq₁ hq₂ h12,
    NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast, sum_const, card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Y : 𝕜) = 0
  · simp [h]
  · rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Under a 3-wise independent hash `H : ι → Q → Fin (2 ^ m)`, when `qOf` is quotient-injective on
`insert u (S.erase u)`, the second factorial moment of the number of keys in `S.erase u` colliding
with `u` under `feistelXor` is at most `(#({x ∈ S.erase u | qOf x ≠ qOf u}) / 2 ^ m) ^ 2`. -/
theorem expect_feistelXor_mul_sub_one_le_on [DecidableEq Q] {U b m : ℕ}
    (hbm : b ≤ m) {qOf : Fin U → Q}
    {H : ι → Q → Fin (2 ^ m)} (hh : IsKWiseIndependentHash 3 H)
    (S : Finset (Fin U)) (u : Fin U)
    (hq : ∀ u₁ ∈ insert u (S.erase u), ∀ u₂ ∈ insert u (S.erase u),
      qOf u₁ = qOf u₂ → keyQuotient b u₁.val = keyQuotient b u₂.val) :
    𝔼 i,
      ((#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : ℚ) *
        ((#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : ℚ) -
          1)) ≤
      ((#{x ∈ S.erase u | qOf x ≠ qOf u} : ℚ) / (2 ^ m : ℚ)) ^ 2 := by
  let S' : Finset (Fin U) := {x ∈ S.erase u | qOf x ≠ qOf u}
  let coll (i : ι) (x : Fin U) : Prop :=
    feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u
  have hcell (i : ι) :
      (#{x ∈ S.erase u | coll i x} : ℚ) * ((#{x ∈ S.erase u | coll i x} : ℚ) - 1) =
        ∑ p ∈ S'.offDiag, if coll i p.1 ∧ coll i p.2 then (1 : ℚ) else 0 := by
    rw [filter_feistelXor_eq_filter_qOf_ne hbm qOf H i S u hq, sum_boole]
    have hoff : {x ∈ S' | coll i x}.offDiag = {p ∈ S'.offDiag | coll i p.1 ∧ coll i p.2} := by
      ext p
      simp only [mem_offDiag, mem_filter]
      tauto
    rw [← hoff, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  simp_rw [show ∀ i,
      (#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : ℚ) *
        ((#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} : ℚ) -
          1) = ∑ p ∈ S'.offDiag, if coll i p.1 ∧ coll i p.2 then (1 : ℚ) else 0 from hcell]
  rw [expect_sum_comm]
  have hpair : ∀ p ∈ S'.offDiag,
      𝔼 i, (if coll i p.1 ∧ coll i p.2 then (1 : ℚ) else 0) ≤ ((2 ^ m : ℚ) ^ 2)⁻¹ := fun p hp => by
    rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne12⟩
    by_cases hqq : qOf p.1 = qOf p.2
    · have hzero (i : ι) : (if coll i p.1 ∧ coll i p.2 then (1 : ℚ) else 0) = 0 :=
        ite_eq_right fun ⟨h1, h2⟩ => feistelXor_ne_of_qOf_eq_pt hbm qOf H i
          (hq p.1 (mem_insert_of_mem (mem_filter.mp hp1).1)
            p.2 (mem_insert_of_mem (mem_filter.mp hp2).1) hqq) hne12 hqq (h1.trans h2.symm)
      simp only [hzero, expect_const_zero]
      positivity
    · simp_rw [coll, feistelXor_eq_iff hbm qOf H _ p.1 u, feistelXor_eq_iff hbm qOf H _ p.2 u]
      simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        (expect_boole_apply_eq_equiv_two (𝕜 := ℚ) hh
          (mem_filter.mp hp1).2 (mem_filter.mp hp2).2 hqq _ _).le
  calc _ ≤ ∑ _p ∈ S'.offDiag, ((2 ^ m : ℚ) ^ 2)⁻¹ := sum_le_sum hpair
    _ = (#S'.offDiag : ℚ) * ((2 ^ m : ℚ) ^ 2)⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((#S' : ℚ) ^ 2) * ((2 ^ m : ℚ) ^ 2)⁻¹ := by
        gcongr
        rw [offDiag_card, sq]
        exact_mod_cast Nat.sub_le (#S' * #S') #S'
    _ = ((#S' : ℚ) / (2 ^ m : ℚ)) ^ 2 := by ring

/-- Pointwise quadratic upper bound on truncated excess above `2 * D`: for any `N, D : ℕ` and
`μ ≤ D` in `ℚ`, `((N - 2 * D : ℕ) : ℚ) * D ≤ ((N : ℚ) - μ) ^ 2`. -/
theorem nat_sub_two_mul_le_sq {N D : ℕ} {μ : ℚ} (hμD : μ ≤ D) :
    ((N - 2 * D : ℕ) : ℚ) * (D : ℚ) ≤ ((N : ℚ) - μ) ^ 2 := by
  by_cases hle : N ≤ 2 * D
  · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_mul]
    positivity
  · rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    cast_nlinarith

/-- **3-wise independent Feistel bucket overflow bound**: under a 3-wise independent hash
`H : ι → Q → Fin (2 ^ m)`, for any `D : ℕ` and `S : Finset (Fin U)` with
`#(S.erase u) ≤ D * 2 ^ m` such that `qOf` is quotient-injective on `insert u (S.erase u)`, the
expected overflow above `2 * D` in `u`'s Feistel bucket is at most `1`. -/
theorem expect_feistelXor_overflow_le_on {U b m D : ℕ}
    (hbm : b ≤ m) {qOf : Fin U → Q}
    {H : ι → Q → Fin (2 ^ m)} (hh : IsKWiseIndependentHash 3 H)
    (S : Finset (Fin U)) (u : Fin U) (hS : #(S.erase u) ≤ D * 2 ^ m)
    (hq : ∀ u₁ ∈ insert u (S.erase u), ∀ u₂ ∈ insert u (S.erase u),
      qOf u₁ = qOf u₂ → keyQuotient b u₁.val = keyQuotient b u₂.val) :
    𝔼 i,
      (((#{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} -
          2 * D : ℕ) : ℚ)) ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hzero (i : ι) :
        #{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u} = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (by simpa using hS))
    simp only [hzero, Nat.zero_sub, Nat.cast_zero, expect_const_zero, zero_le_one]
  have : Nonempty ι := hh.nonempty
  let N (i : ι) : ℕ :=
    #{x ∈ S.erase u | feistelXor b m hbm qOf H i x = feistelXor b m hbm qOf H i u}
  let μ : ℚ := (#{x ∈ S.erase u | qOf x ≠ qOf u} : ℚ) / (2 ^ m : ℚ)
  have hμD : μ ≤ (D : ℚ) := (div_le_iff₀ (by positivity)).mpr <| by
    exact_mod_cast (card_filter_le _ _).trans hS
  have hexp1 : 𝔼 i, (N i : ℚ) = μ :=
    expect_card_feistelXor_eq_on (𝕜 := ℚ) hbm (hh.isPairwiseIndependentHash (by decide)) S u hq
  have hexp2 : 𝔼 i, (N i : ℚ) * ((N i : ℚ) - 1) ≤ μ ^ 2 :=
    expect_feistelXor_mul_sub_one_le_on hbm hh S u hq
  have hvar : 𝔼 i, ((N i : ℚ) - μ) ^ 2 ≤ (D : ℚ) := by
    have hsq (i : ι) :
        ((N i : ℚ) - μ) ^ 2 = (N i : ℚ) * ((N i : ℚ) - 1) + (1 - 2 * μ) * (N i : ℚ) + μ ^ 2 := by
      ring
    simp_rw [hsq]
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const, hexp1]
    linarith
  have hpt : (𝔼 i, ((N i - 2 * D : ℕ) : ℚ)) * (D : ℚ) ≤ (D : ℚ) := by
    rw [expect_mul]
    exact (expect_le_expect fun i _ => nat_sub_two_mul_le_sq hμD).trans hvar
  cast_nlinarith

end ProbabilityBounds

end Cslib.DataStructure.Dictionary.FeistelQuotient
