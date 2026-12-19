/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Scrypt.ROMix
public import CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC
public import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Positivity

/-!
# RFC 7914 `scrypt` and Tight `Ω(N² w)` Parallel-ROM Cumulative Memory-Hardness

This module unifies the complete `scrypt` formalization under `Cslib.Crypto.Protocols.Scrypt`:

* **Concrete RFC 7914 byte specification (`ROMix.lean`):** `salsa20Core8`, `scryptBlockMix`,
  `integerify`, `scryptROMix`, `pbkdf2HMACSHA256`, `ValidScryptParams`, and `scrypt`.
* **Online parallel black pebbling cumulative memory-hardness (`PebblingCMC.lean`):** tight
  `Θ(N²)` upper and lower bounds on `pebblingCMC` for `ROMix` (`pebblingCMC_honestROMixPebbling`,
  `prob_lowCMC_onlineROMix_le`, `expectedROMixPebblingCMC_ge`).
* **Parallel random oracle (`pROM`) cumulative memory-hardness (`ParallelRO.lean`):** tight
  `Θ(N² w)` upper and lower bounds for deterministic and randomized `pROM` adversaries
  (`honestROMixPROMAdversary_cumulativeState_le`, `romix_prom_evalGame_prob_le`,
  `randomized_romix_prom_evalGame_prob_le`, `randomized_romix_prom_expected_cmc_ge`).
* **Concrete RFC 7914 `integerify` bridge (this module):** connects RFC 7914 Section 5's
  `integerify r` on `128 * r`-byte (`1024 * r`-bit) blocks directly to `lowBitsIndex` via a
  bit-rotation equivalence (`shiftTailBits`), proving exact uniformity
  (`isUniformIndex_rfc7914Index`) and instantiating the tight `Θ(N² · 1024 r)` `pROM` lower and
  upper bounds directly for RFC 7914 `ROMix` (`rfc7914_romix_prom_evalGame_prob_le`,
  `rfc7914_randomized_romix_prom_expected_cmc_ge`, `rfc7914_romix_honest_upper_bound`).

## Model boundaries

The `pROM` theorems instantiated here inherit the two explicit model boundaries of
`CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model` and `MemoryHard.ParallelRO`:

1. **Domain-separated `ROMixOracle`:** `ROMix` is idealized as an independent sequential fill-chain
   oracle `H.fill` (with random seed `V[0] = H.fill (0, ![])`) and step-tagged mixing oracle
   `H.mix` (`(0, V[N - 1])` and `(i + 1, Y_i + V[idx Y_i])`), rather than a single untagged
   `scryptBlockMix` random oracle.
2. **Fixed non-adaptive schedule:** every deterministic `ROMixParallelROAdversary` (and each
   coin-fixed `R.adv ω` in `RandomizedROMixParallelROAdversary`, under uniform per-coin `R_max` and
   `q` bounds) has a fixed round count `rounds` and a fixed non-adaptive per-round bit-length
   schedule `stateBits`.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes`
* `Cslib.Crypto.Protocols.Scrypt.shiftTailBits`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_eq_lowBitsIndex_shiftTailBits`
* `Cslib.Crypto.Protocols.Scrypt.isUniformIndex_rfc7914Index`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914_romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914_randomized_romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914_randomized_romix_prom_expected_cmc_ge`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914_romix_honest_upper_bound`

## References

* [C. Percival and S. Josefsson, *The scrypt Password-Based Key Derivation Function*, RFC 7914,
  August 2016][RFC7914], Sections 2–6 and 8–12.
* [B. Kaliski, *PKCS #5: Password-Based Cryptography Specification Version 2.0*, RFC 2898,
  September 2000][RFC2898], Section 5.2 (background provenance for PBKDF2).
* [J. Alwen, B. Chen, K. Pietrzak, L. Reyzin, and S. Tessaro, *Scrypt is Maximally
  Memory-Hard*][AlwenChenPietrzakReyzinTessaro2017] (background provenance; internal locators not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.Scrypt

open Cslib.Crypto Cslib.Probability

/-! ## Concrete RFC 7914 `integerify` to `lowBitsIndex` bridge -/

section RFC7914IndexBridge

/-- Convert a `(1024 * r)`-bit block into its canonical `128 * r`-byte little-endian RFC 7914
byte representation. -/
@[expose] def blockBitsToBytes (r : ℕ) (x : Cslib.BitString (1024 * r)) : List Byte :=
  natToBytesLE (128 * r) (Cslib.BitString.equivFin (1024 * r) x).val

/-- `blockBitsToBytes r x` always has exact RFC 7914 block length `128 * r` bytes. -/
@[simp, scoped grind =] theorem length_blockBitsToBytes (r : ℕ)
    (x : Cslib.BitString (1024 * r)) : (blockBitsToBytes r x).length = 128 * r :=
  length_natToBytesLE (128 * r) _

/-- Cyclic bit-rotation on `BitString (1024 * r)` moving the final 64-byte (`512`-bit) sub-block
`B[2 * r - 1]` (starting at bit offset `512 * (2 * r - 1)`) to bit positions `0, …, 511`. -/
@[expose] def shiftTailBits (r : ℕ) (hr : 1 ≤ r) :
    Cslib.BitString (1024 * r) ≃ Cslib.BitString (1024 * r) where
  toFun x i := x ⟨(i.val + 512 * (2 * r - 1)) % (1024 * r), Nat.mod_lt _ (by omega)⟩
  invFun x i := x ⟨(i.val + 512) % (1024 * r), Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    funext i
    refine congrArg x (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : i.val + 512 + 512 * (2 * r - 1) = i.val + 1024 * r := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv x := by
    funext i
    refine congrArg x (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : i.val + 512 * (2 * r - 1) + 512 = i.val + 1024 * r := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Concrete RFC 7914 Section 5 index extractor on `(1024 * r)`-bit blocks for `N = 2 ^ k`:
computes `integerify r (blockBitsToBytes r x) % 2 ^ k`. -/
@[expose] def rfc7914Index (r k : ℕ) (x : Cslib.BitString (1024 * r)) : Fin (2 ^ k) :=
  ⟨integerify r (blockBitsToBytes r x) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

private theorem drop_natToBytesLE (a b n : ℕ) :
    (natToBytesLE (a + b) n).drop a = natToBytesLE b (n / 256 ^ a) := by
  induction a generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, natToBytesLE, List.drop_succ_cons, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- `rfc7914Index r k` agrees identically with `lowBitsIndex k (1024 * r)` composed with the
bit-rotation equivalence `shiftTailBits r hr`. -/
theorem rfc7914Index_eq_lowBitsIndex_shiftTailBits (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ 512)
    (x : Cslib.BitString (1024 * r)) :
    rfc7914Index r k x =
      lowBitsIndex k (1024 * r) (by omega) (shiftTailBits r hr x) := by
  ext
  dsimp only [rfc7914Index, lowBitsIndex, integerify, blockBitsToBytes]
  set n := (Cslib.BitString.equivFin (1024 * r) x).val
  have h128 : 128 * r = 64 * (2 * r - 1) + 64 := by omega
  rw [h128, drop_natToBytesLE, List.take_of_length_le (by rw [length_natToBytesLE]),
    bytesToNatLE_natToBytesLE]
  have h256_pow : ∀ m, 256 ^ m = 2 ^ (8 * m) := fun m => by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  rw [h256_pow, h256_pow, show 8 * (64 * (2 * r - 1)) = 512 * (2 * r - 1) by omega,
    show 8 * 64 = 512 by decide, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]
  refine Nat.eq_of_testBit_eq fun m => ?_
  by_cases hm : m < k
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and, Nat.testBit_div_two_pow]
    have hlt_n : m + 512 * (2 * r - 1) < 1024 * r := by omega
    have hL : n.testBit (m + 512 * (2 * r - 1)) = x ⟨m + 512 * (2 * r - 1), hlt_n⟩ :=
      Cslib.BitString.testBit_equivFin x ⟨m + 512 * (2 * r - 1), hlt_n⟩
    have hR : ((Cslib.BitString.equivFin k fun i : Fin k =>
        shiftTailBits r hr x ⟨i.val, by omega⟩) : ℕ).testBit m =
        (shiftTailBits r hr x) ⟨m, by omega⟩ :=
      Cslib.BitString.testBit_equivFin _ ⟨m, hm⟩
    rw [hL, hR]
    dsimp only [shiftTailBits]
    refine congrArg x (Fin.ext ?_)
    dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
  · have hge : k ≤ m := not_lt.mp hm
    have hL : ((n / 2 ^ (512 * (2 * r - 1))) % 2 ^ k).testBit m = false :=
      Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le
        (Nat.pow_le_pow_right (by decide) hge))
    have hR : ((Cslib.BitString.equivFin k fun i : Fin k =>
        shiftTailBits r hr x ⟨i.val, by omega⟩) : ℕ).testBit m = false :=
      Nat.testBit_lt_two_pow ((Cslib.BitString.equivFin k _).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) hge))
    rw [hL, hR]

/-- Exact uniformity of RFC 7914's `integerify r (blockBitsToBytes r x) % 2 ^ k` over uniform
`(1024 * r)`-bit blocks. -/
theorem isUniformIndex_rfc7914Index (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ 512) :
    IsUniformIndex (rfc7914Index r k) := by
  intro j
  let e := shiftTailBits r hr
  have hcard :
      (Finset.univ.filter fun x : Cslib.BitString (1024 * r) =>
          rfc7914Index r k x = j).card =
        (Finset.univ.filter fun y : Cslib.BitString (1024 * r) =>
          lowBitsIndex k (1024 * r) (by omega) y = j).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e fun x => by
      rw [rfc7914Index_eq_lowBitsIndex_shiftTailBits r k hr hk x])
  rw [hcard]
  exact isUniformIndex_lowBitsIndex k (1024 * r) (by omega) j

end RFC7914IndexBridge

/-! ## Concrete RFC 7914 `pROM` cumulative memory-hardness corollaries -/

section ConcreteCorollaries

private theorem one_le_r_of_bounds {r k q b h r_sec : ℕ}
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r) : 1 ≤ r := by
  have h1 : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h2 : 1 ≤ (q + 1) * (2 ^ k * q + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos _))
  have h4 : 4 ≤ 2 ^ b := by nlinarith
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    simp [Nat.eq_zero_of_not_pos hb0] at h4
  omega

/-- **Concrete RFC 7914 `ROMix` Deterministic `pROM` Lower Bound**: in the domain-separated
`ROMixOracle` model (independent fill-chain oracle with random seed `V[0] = H.fill (0, ![])` and
step-tagged mixing oracle `H.mix`), for block-size parameter `r` (`w = 1024 * r` bits), cost
parameter `N = 2 ^ k` (`k ≤ 512`), and RFC 7914's exact `integerify` index extractor
`rfc7914Index r k`, every deterministic `pROM` adversary `A` (with fixed round count and fixed
non-adaptive per-round state schedule `stateBits`) satisfying `640 * A.cumulativeState < h * N²`
succeeds with probability at most
`(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`. -/
theorem rfc7914_romix_prom_evalGame_prob_le {r k : ℕ} (hk : k ≤ 512)
    (A : ROMixParallelROAdversary (2 ^ k) (1024 * r)) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q)
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r)
    (hcmc : 640 * A.cumulativeState < h * (2 ^ k) ^ 2) :
    Pr[romixEvalGame Nat.one_le_two_pow (rfc7914Index r k) A] ≤
      (9 / 10 : ℝ) ^ (2 ^ k) +
        ((A.rounds + 1 : ℕ) * (2 ^ k * (2 ^ k + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  simpa using romix_prom_evalGame_prob_le Nat.one_le_two_pow
    (isUniformIndex_rfc7914Index r k (one_le_r_of_bounds hb hw) hk) A hq hb hw hcmc

/-- **Concrete RFC 7914 `ROMix` Randomized `pROM` Tail Bound**: in the domain-separated
`ROMixOracle` model, averages `rfc7914_romix_prom_evalGame_prob_le` over any finite coin space `Ω`
where each coin-fixed `R.adv ω` has fixed non-adaptive schedule `stateBits` and uniform per-coin
bounds `rounds ≤ R_max` and `IsQueryBounded q`. -/
theorem rfc7914_randomized_romix_prom_evalGame_prob_le {r k : ℕ} {Ω : Type} [Fintype Ω]
    [Nonempty Ω] (hk : k ≤ 512)
    (R : RandomizedROMixParallelROAdversary (2 ^ k) (1024 * r) Ω)
    {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r)
    (hcmc : ∀ ω : Ω, 640 * (R.adv ω).cumulativeState < h * (2 ^ k) ^ 2) :
    Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index r k) R] ≤
      (9 / 10 : ℝ) ^ (2 ^ k) +
        ((R_max + 1 : ℕ) * (2 ^ k * (2 ^ k + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  simpa using randomized_romix_prom_evalGame_prob_le Nat.one_le_two_pow
    (isUniformIndex_rfc7914Index r k (one_le_r_of_bounds hb hw) hk) R hrounds hq hb hw hcmc

/-- **Concrete RFC 7914 `ROMix` Expected Cumulative Memory Complexity Lower Bound
(`Ω(ε · h · N²)`)**: in the domain-separated `ROMixOracle` model, any randomized `pROM` adversary
`R` (each coin-fixed `R.adv ω` having fixed non-adaptive `stateBits` and uniform per-coin bounds
`rounds ≤ R_max` and `IsQueryBounded q`) evaluating RFC 7914 `ROMix` with probability at least `ε`
(with error budget at most `ε / 2`) incurs expected cumulative state at least `ε * h * N² / 1280`
bits. -/
theorem rfc7914_randomized_romix_prom_expected_cmc_ge {r k : ℕ} {Ω : Type} [Fintype Ω]
    [Nonempty Ω] (hk : k ≤ 512)
    (R : RandomizedROMixParallelROAdversary (2 ^ k) (1024 * r) Ω)
    {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r)
    {ε : ℝ}
    (herr : (9 / 10 : ℝ) ^ (2 ^ k) +
      ((R_max + 1 : ℕ) * (2 ^ k * (2 ^ k + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤ ε / 2)
    (hwin : ε ≤ Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index r k) R]) :
    ε * (h : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 / 1280 ≤ R.expectedCumulativeState :=
  randomized_romix_prom_expected_cmc_ge Nat.one_le_two_pow
    (isUniformIndex_rfc7914Index r k (one_le_r_of_bounds hb hw) hk) R hrounds hq hb hw
    (by simpa using herr) hwin

/-- **Matching Honest Upper Bound for RFC 7914 `ROMix`**: in the domain-separated `ROMixOracle`
model, the honest fixed-schedule evaluator achieves success probability `1`, query count
`2 * N + 1`, and cumulative state at most `(2 * N² + 3 * N + 1) * (1024 * r)` bits. -/
theorem rfc7914_romix_honest_upper_bound {r k : ℕ} :
    let A := honestROMixPROMAdversary Nat.one_le_two_pow (rfc7914Index r k)
    Pr[romixEvalGame Nat.one_le_two_pow (rfc7914Index r k) A] = 1 ∧
      A.IsQueryBounded (2 * 2 ^ k + 1) ∧
      A.cumulativeState ≤ (2 * (2 ^ k) ^ 2 + 3 * 2 ^ k + 1) * (1024 * r) :=
  ⟨honestROMixPROMAdversary_evalGame_prob Nat.one_le_two_pow _,
   honestROMixPROMAdversary_isQueryBounded Nat.one_le_two_pow _,
   honestROMixPROMAdversary_cumulativeState_le Nat.one_le_two_pow _⟩

end ConcreteCorollaries

end Cslib.Crypto.Protocols.Scrypt
