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
# RFC 7914 `scrypt`, Spec-to-Model Bridge, and Domain-Separated Parallel-ROM Bounds

This module connects the executable RFC 7914 `scrypt` byte specification to the idealized
pebbling and domain-separated parallel random oracle models under `Cslib.Crypto.Protocols.Scrypt`:

* **Checked RFC 7914 byte specification (`ROMix.lean`):** `salsa20Core8`, `scryptBlockMix`,
  `integerify`, `romixWith`, `scryptROMix`, `ValidPbkdf2Params`, `pbkdf2HMACSHA256`,
  `ValidScryptParams`, and `scrypt` (together with documented raw loop helpers
  `pbkdf2HMACSHA256Raw` and `scryptRaw`).
* **Online parallel black pebbling cumulative memory-hardness (`PebblingCMC.lean`):** tight
  `Θ(N²)` upper and lower bounds on `pebblingCMC` for `ROMix` (`pebblingCMC_honestROMixPebbling`,
  `prob_lowCMC_onlineROMix_le`, `expectedROMixPebblingCMC_ge`).
* **Domain-separated parallel random oracle (`pROM`) step (`ParallelRO.lean`):** `Θ(N² w)` upper
  and lower bounds for deterministic and randomized variable-length-state `pROM` adversaries on
  `ROMixOracle` (`honestROMixPROMAdversary_cumulativeStateOn_le`, `romix_prom_lowCMC_prob_le`,
  `romix_prom_evalGame_prob_le`, `randomized_romix_prom_evalGame_prob_le`,
  `randomized_romix_prom_expected_cmc_ge`).
* **RFC 7914 `integerify` uniformity, collapsed-oracle spec bridge, and scoped corollaries (this
  module):** proves that `blockBitsToBytes r` transports `BitString` XOR `+` to `xorBytes`
  (`blockBitsToBytes_add`), that `romixEval` on `collapsedROMixOracle` agrees identically with
  `romixWith` and `scryptROMix` (`blockBitsToBytes_romixEval_collapsedROMixOracle`,
  `blockBitsToBytes_romixEval_collapsedROMixOracle_scryptBlockMix`), that `rfc7914Index r k` is
  uniform for `k ≤ 512` (`isUniformIndex_rfc7914Index`), and instantiates the domain-separated
  `ROMixOracle` bounds at `rfc7914Index r k` (`rfc7914Index_domainSep_romix_prom_evalGame_prob_le`,
  `rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge`,
  `rfc7914Index_domainSep_romix_honest_upper_bound`).

## Model boundaries

The `pROM` corollaries proved here are scoped steps in the idealized `ROMixOracle` model
(after [AlwenChenPietrzakReyzinTessaro2017]) and fall short of an untagged single-random-oracle
security theorem for concrete `scryptROMix` or `scrypt`:

1. **Domain-separated `ROMixOracle` (`2 * N + 1` independent slices) and unmodeled primitives:**
   `ROMixOracle` pairs `H.fill : Oracle (fillChainDAG N) w` (`1` nullary random seed
   `V[0] = H.fill (0, ![])` plus `N - 1` per-vertex tagged unary random oracles across `Fin N`)
   with `H.mix : Fin (N + 1) × BitString w → BitString w` (`N + 1` per-step tagged unary random
   oracles), eliminating cross-step collisions and replacing caller-chosen input `B` by a random
   seed. The internal `2 * r`-call `Salsa20/8` feedback structure of `scryptBlockMix`, the outer
   `PBKDF2-HMAC-SHA256` derivations, and parallel lanes `p` are outside the `pROM` model.
2. **Oracle-adaptive state lengths under a finite round horizon:** `ROMixParallelROAdversary`
   permits variable-length `List Bool` states (`cumulativeStateOn A H`) and
   `RandomizedROMixParallelROAdversary.expectedCumulativeState` averages jointly over uniform
   `Ω × ROMixOracle N w`, under uniform per-coin bounds `rounds ≤ R_max` and `IsQueryBounded q`
   (with `output` extracted at round `rounds`).
3. **512-bit `Integerify` uniformity boundary (`k ≤ 512`):** RFC 7914 Section 5's `integerify r B`
   reads only the final 64-byte (`512`-bit) sub-block `B[2 * r - 1]`, so `integerify r B < 2 ^ 512`.
   Consequently `isUniformIndex_rfc7914Index` requires `k ≤ 512`, excluding valid RFC 7914
   parameters (`ValidScryptParams (2 ^ k) r p dkLen`) with `r ≥ 33` and `512 < k < 16 * r`.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes`
* `Cslib.Crypto.Protocols.Scrypt.bytesToBlockBits`
* `Cslib.Crypto.Protocols.Scrypt.shiftTailBits`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index`
* `Cslib.Crypto.Protocols.Scrypt.collapsedROMixOracle`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.length_blockBitsToBytes`,
  `Cslib.Crypto.Protocols.Scrypt.bytesToBlockBits_blockBitsToBytes`,
  `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes_bytesToBlockBits`,
  `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes_add`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_eq_lowBitsIndex_shiftTailBits`
* `Cslib.Crypto.Protocols.Scrypt.isUniformIndex_rfc7914Index`
* `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes_romixEval_collapsedROMixOracle`,
  `Cslib.Crypto.Protocols.Scrypt.blockBitsToBytes_romixEval_collapsedROMixOracle_scryptBlockMix`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_domainSep_romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_domainSep_randomized_romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge`
* `Cslib.Crypto.Protocols.Scrypt.rfc7914Index_domainSep_romix_honest_upper_bound`

## References

* [C. Percival and S. Josefsson, *The scrypt Password-Based Key Derivation Function*, RFC 7914,
  August 2016][RFC7914], Sections 2-6 and 8-12.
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

/-- Convert a `128 * r`-byte little-endian block into a `(1024 * r)`-bit string (truncating or
zero-padding to `1024 * r` bits via `bytesToNatLE bs % 2 ^ (1024 * r)`). -/
@[expose] def bytesToBlockBits (r : ℕ) (bs : List Byte) : Cslib.BitString (1024 * r) :=
  (Cslib.BitString.equivFin (1024 * r)).symm ⟨bytesToNatLE bs % 2 ^ (1024 * r),
    Nat.mod_lt _ (by positivity)⟩

/-- `bytesToBlockBits r` is a left inverse of `blockBitsToBytes r`. -/
theorem bytesToBlockBits_blockBitsToBytes (r : ℕ) (x : Cslib.BitString (1024 * r)) :
    bytesToBlockBits r (blockBitsToBytes r x) = x := by
  dsimp only [bytesToBlockBits, blockBitsToBytes]
  have hpow : (256 : ℕ) ^ (128 * r) = 2 ^ (1024 * r) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    exact congrArg (2 ^ ·) (by omega)
  have hfin : (⟨bytesToNatLE (natToBytesLE (128 * r) (Cslib.BitString.equivFin (1024 * r) x).val) %
      2 ^ (1024 * r), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (1024 * r))) =
      Cslib.BitString.equivFin (1024 * r) x := by
    ext; dsimp only
    rw [bytesToNatLE_natToBytesLE, hpow, Nat.mod_mod,
      Nat.mod_eq_of_lt (Cslib.BitString.equivFin (1024 * r) x).isLt]
  rw [hfin]
  exact (Cslib.BitString.equivFin (1024 * r)).symm_apply_apply x

/-- `blockBitsToBytes r` is a left inverse of `bytesToBlockBits r` on `128 * r`-byte blocks. -/
theorem blockBitsToBytes_bytesToBlockBits (r : ℕ) {bs : List Byte} (hbs : bs.length = 128 * r) :
    blockBitsToBytes r (bytesToBlockBits r bs) = bs := by
  dsimp only [blockBitsToBytes, bytesToBlockBits]
  rw [(Cslib.BitString.equivFin (1024 * r)).apply_symm_apply]
  dsimp only
  have hlt : bytesToNatLE bs < 2 ^ (1024 * r) := by
    calc bytesToNatLE bs < 256 ^ bs.length := bytesToNatLE_lt_pow bs
      _ = 2 ^ (1024 * r) := by
          rw [hbs, show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
          exact congrArg (2 ^ ·) (by omega)
  rw [Nat.mod_eq_of_lt hlt, ← hbs, natToBytesLE_bytesToNatLE]

private theorem natToBytesLE_xor :
    ∀ (len a b : ℕ),
      natToBytesLE len (a ^^^ b) = xorBytes (natToBytesLE len a) (natToBytesLE len b)
  | 0, _, _ => rfl
  | len + 1, a, b => by
    have hmod : (a ^^^ b) % 256 = (a % 256) ^^^ (b % 256) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide]
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_mod_two_pow, Nat.testBit_xor]
      cases decide (i < 8) <;> rfl
    have hdiv : (a ^^^ b) / 256 = (a / 256) ^^^ (b / 256) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide]
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    simp only [natToBytesLE, xorBytes_cons, List.cons.injEq]
    exact ⟨Fin.ext hmod, hdiv ▸ natToBytesLE_xor len (a / 256) (b / 256)⟩

/-- `blockBitsToBytes r` transports `Cslib.BitString` bitwise XOR (`+`) to byte-list `xorBytes`. -/
theorem blockBitsToBytes_add (r : ℕ) (x y : Cslib.BitString (1024 * r)) :
    blockBitsToBytes r (x + y) = xorBytes (blockBitsToBytes r x) (blockBitsToBytes r y) := by
  dsimp only [blockBitsToBytes]
  rw [Cslib.BitString.val_equivFin_add]
  exact natToBytesLE_xor (128 * r) _ _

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
`(1024 * r)`-bit blocks when `k ≤ 512` (matching the 64-byte / 512-bit width of `integerify`; for
`r ≥ 33` and `512 < k < 16 * r`, `ValidScryptParams (2 ^ k) r p dkLen` can hold while
`rfc7914Index r k` is non-uniform because `integerify r B < 2 ^ 512`). -/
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

/-! ## Collapsed-oracle equivalence between `romixEval` and `romixWith` / `scryptROMix` -/

section CollapsedOracleBridge

/-- Collapsed `ROMixOracle` induced by an initial `(1024 * r)`-bit block `B` and a single byte-block
map `f : List Byte → List Byte`: plants `B` at the nullary fill seed `(0, ![])` and evaluates every
remaining fill vertex and mix step via `f` (ignoring vertex and step tags). -/
@[expose] def collapsedROMixOracle (N r : ℕ) (f : List Byte → List Byte)
    (B : Cslib.BitString (1024 * r)) : ROMixOracle N (1024 * r) where
  fill := fun q =>
    if h0 : q.vertex.val = 0 then B
    else
      bytesToBlockBits r (f (blockBitsToBytes r
        (q.predLabels ⟨0, by simp [fillChainDAG, h0]⟩)))
  mix := fun (_, x) => bytesToBlockBits r (f (blockBitsToBytes r x))

private theorem blockBitsToBytes_romixFillLabel_collapsed {N r : ℕ} {f : List Byte → List Byte}
    (hf : ∀ bs, bs.length = 128 * r → (f bs).length = 128 * r)
    (B : Cslib.BitString (1024 * r)) (v : Fin N) :
    blockBitsToBytes r (romixFillLabel (collapsedROMixOracle N r f B).fill v) =
      f^[v.val] (blockBitsToBytes r B) := by
  induction hv : v.val generalizing v with
  | zero =>
    rw [romixFillLabel, MemoryHard.graphLabel_eq]
    simp [collapsedROMixOracle, hv]
  | succ m ih =>
    have hne0 : v.val ≠ 0 := by omega
    rw [romixFillLabel, MemoryHard.graphLabel_eq]
    dsimp only [collapsedROMixOracle]
    simp only [hne0, ↓reduceDIte]
    have hpred_get : ((fillChainDAG N).preds v)[0]'(by simp [fillChainDAG, hne0]) =
        ⟨m, by omega⟩ := by
      simp [fillChainDAG, hv]
    change blockBitsToBytes r (bytesToBlockBits r (f (blockBitsToBytes r
      (romixFillLabel (collapsedROMixOracle N r f B).fill _)))) = _
    rw [hpred_get, ih ⟨m, by omega⟩ rfl,
      blockBitsToBytes_bytesToBlockBits r (hf _ (by
        clear ih hpred_get hv hne0 v
        induction m with
        | zero => exact length_natToBytesLE (128 * r) _
        | succ m ihm => exact hf _ ihm)),
      Function.iterate_succ_apply']

private theorem collapsedROMixOracle_mix (N r : ℕ) (f : List Byte → List Byte)
    (B : Cslib.BitString (1024 * r)) (tag : Fin (N + 1)) (x : Cslib.BitString (1024 * r)) :
    (collapsedROMixOracle N r f B).mix (tag, x) =
      bytesToBlockBits r (f (blockBitsToBytes r x)) := rfl

/-- Evaluating `romixEval` on `collapsedROMixOracle (2 ^ k) r f B` with `rfc7914Index r k` and
converting the output via `blockBitsToBytes r` equals the byte-level `romixWith f (integerify r)`
specification from `ROMix.lean` whenever `f` preserves the `128 * r`-byte block width. -/
theorem blockBitsToBytes_romixEval_collapsedROMixOracle (r k : ℕ) {f : List Byte → List Byte}
    (hf : ∀ bs, bs.length = 128 * r → (f bs).length = 128 * r)
    (B : Cslib.BitString (1024 * r)) :
    blockBitsToBytes r
        (romixEval Nat.one_le_two_pow (rfc7914Index r k) (collapsedROMixOracle (2 ^ k) r f B)) =
      romixWith f (integerify r) (2 ^ k) (blockBitsToBytes r B) := by
  let Hc := collapsedROMixOracle (2 ^ k) r f B
  let p1 := romixPhase1 f (2 ^ k) (blockBitsToBytes r B)
  have hiter_len : ∀ n : ℕ, (f^[n] (blockBitsToBytes r B)).length = 128 * r := fun n => by
    induction n with
    | zero => exact length_natToBytesLE (128 * r) _
    | succ n ihn => exact hf _ ihn
  have htail : ∀ t : Fin (2 ^ k + 1),
      romixPhase2 f (integerify r) p1.1 (2 ^ k) (2 ^ k - t.val)
          (blockBitsToBytes r (romixMixLabel Nat.one_le_two_pow (rfc7914Index r k) Hc t)) =
        romixWith f (integerify r) (2 ^ k) (blockBitsToBytes r B) := by
    intro t
    refine Fin.induction ?_ (fun i ih => ?_) t
    · simp only [Fin.val_zero, Nat.sub_zero, romixMixLabel_zero, romixWith]
      dsimp only [Hc]
      have hsucc : Nat.succ (2 ^ k - 1) = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [collapsedROMixOracle_mix, blockBitsToBytes_romixFillLabel_collapsed hf B,
        blockBitsToBytes_bytesToBlockBits r (hf _ (hiter_len _)),
        ← Function.iterate_succ_apply' f (2 ^ k - 1) (blockBitsToBytes r B),
        hsucc, ← romixPhase1_snd f (2 ^ k) (blockBitsToBytes r B)]
    · rw [← ih]
      have hsub : 2 ^ k - i.castSucc.val = (2 ^ k - i.succ.val) + 1 := by
        have := i.isLt; simp; omega
      rw [hsub, romixPhase2]
      congr 1
      rw [romixMixLabel_succ]
      dsimp only [Hc]
      rw [collapsedROMixOracle_mix]
      set yBytes := blockBitsToBytes r
        (romixMixLabel Nat.one_le_two_pow (rfc7914Index r k)
          (collapsedROMixOracle (2 ^ k) r f B) i.castSucc)
      let jIdx := rfc7914Index r k
        (romixMixLabel Nat.one_le_two_pow (rfc7914Index r k)
          (collapsedROMixOracle (2 ^ k) r f B) i.castSucc)
      have hj_lt : jIdx.val < p1.1.length := by
        rw [length_romixPhase1_fst]; exact jIdx.isLt
      have hgetD :
          p1.1.getD (integerify r yBytes % 2 ^ k) [] = f^[jIdx.val] (blockBitsToBytes r B) := by
        change p1.1.getD jIdx.val [] = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact romixPhase1_fst_getElem f (blockBitsToBytes r B) hj_lt
      rw [blockBitsToBytes_add, blockBitsToBytes_romixFillLabel_collapsed hf B jIdx, hgetD,
        blockBitsToBytes_bytesToBlockBits r (hf _ (by
          rw [xorBytes_length, length_blockBitsToBytes, hiter_len, min_self]))]
  simpa [romixEval, romixPhase2] using htail (Fin.last (2 ^ k))

/-- Specializing `blockBitsToBytes_romixEval_collapsedROMixOracle` to `f = scryptBlockMix r` bridges
`romixEval` on `collapsedROMixOracle` directly to `scryptROMix r (2 ^ k)`. -/
theorem blockBitsToBytes_romixEval_collapsedROMixOracle_scryptBlockMix (r k : ℕ)
    (B : Cslib.BitString (1024 * r)) :
    blockBitsToBytes r (romixEval Nat.one_le_two_pow (rfc7914Index r k)
        (collapsedROMixOracle (2 ^ k) r (scryptBlockMix r) B)) =
      scryptROMix r (2 ^ k) (blockBitsToBytes r B) :=
  blockBitsToBytes_romixEval_collapsedROMixOracle r k
    (fun bs _ => length_scryptBlockMix r bs) B

end CollapsedOracleBridge

/-! ## Scoped `rfc7914Index` corollaries in the domain-separated `ROMixOracle` model -/

section DomainSeparatedCorollaries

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

/-- Domain-separated `ROMixOracle` deterministic `pROM` lower-bound step at `rfc7914Index r k`
(after [AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged single-RO bound for
`scryptROMix` / `scrypt`): in the `2 * 2 ^ k + 1`-slice domain-separated `ROMixOracle` model with
random initial seed `V[0] = H.fill (0, ![])` (without `Salsa20/8`, `PBKDF2-HMAC-SHA256`, or `p`),
for block-size parameter `r` (`w = 1024 * r` bits) and cost exponent `k ≤ 512` (`N = 2 ^ k`),
every deterministic variable-length-state `pROM` adversary `A` satisfying
`∀ H, 640 * A.cumulativeStateOn H < h * N²` succeeds with probability at most
`(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`. -/
theorem rfc7914Index_domainSep_romix_prom_evalGame_prob_le {r k : ℕ} (hk : k ≤ 512)
    (A : ROMixParallelROAdversary (2 ^ k) (1024 * r)) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q)
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r)
    (hcmc : ∀ H : ROMixOracle (2 ^ k) (1024 * r), 640 * A.cumulativeStateOn H < h * (2 ^ k) ^ 2) :
    Pr[romixEvalGame Nat.one_le_two_pow (rfc7914Index r k) A] ≤
      (9 / 10 : ℝ) ^ (2 ^ k) +
        ((A.rounds + 1 : ℕ) * (2 ^ k * (2 ^ k + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  simpa using romix_prom_evalGame_prob_le Nat.one_le_two_pow
    (isUniformIndex_rfc7914Index r k (one_le_r_of_bounds hb hw) hk) A hq hb hw hcmc

/-- Domain-separated `ROMixOracle` randomized `pROM` worst-case tail-bound step at
`rfc7914Index r k` (after [AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged
single-RO bound for `scryptROMix` / `scrypt`): averages
`rfc7914Index_domainSep_romix_prom_evalGame_prob_le` over any finite coin space `Ω` under uniform
per-coin bounds `rounds ≤ R_max`, `IsQueryBounded q`, and
`∀ ω H, 640 * (R.adv ω).cumulativeStateOn H < h * (2 ^ k) ^ 2`. -/
theorem rfc7914Index_domainSep_randomized_romix_prom_evalGame_prob_le {r k : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (hk : k ≤ 512)
    (R : RandomizedROMixParallelROAdversary (2 ^ k) (1024 * r) Ω)
    {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * (2 ^ k) ^ 2 * (q + 1) * (2 ^ k * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ 1024 * r)
    (hcmc : ∀ (ω : Ω) (H : ROMixOracle (2 ^ k) (1024 * r)),
      640 * (R.adv ω).cumulativeStateOn H < h * (2 ^ k) ^ 2) :
    Pr[randomizedRomixEvalGame Nat.one_le_two_pow (rfc7914Index r k) R] ≤
      (9 / 10 : ℝ) ^ (2 ^ k) +
        ((R_max + 1 : ℕ) * (2 ^ k * (2 ^ k + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  simpa using randomized_romix_prom_evalGame_prob_le Nat.one_le_two_pow
    (isUniformIndex_rfc7914Index r k (one_le_r_of_bounds hb hw) hk) R hrounds hq hb hw hcmc

/-- Domain-separated `ROMixOracle` joint-expected cumulative memory lower-bound step
(`Ω(ε · h · N²)`) at `rfc7914Index r k` (`k ≤ 512`; after [AlwenChenPietrzakReyzinTessaro2017];
falls short of an untagged single-RO bound for `scryptROMix` / `scrypt`): any randomized
variable-length-state `pROM` adversary `R` (with uniform per-coin bounds `rounds ≤ R_max` and
`IsQueryBounded q`) succeeding in `randomizedRomixEvalGame` with probability at least `ε` (with
error budget at most `ε / 2`) incurs joint expected cumulative state
`R.expectedCumulativeState ≥ ε * h * N² / 1280` bits over uniform
`Ω × ROMixOracle (2 ^ k) (1024 * r)`. -/
theorem rfc7914Index_domainSep_randomized_romix_prom_expected_cmc_ge {r k : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (hk : k ≤ 512)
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

/-- Honest upper-bound step at `rfc7914Index r k` in the domain-separated `ROMixOracle` model: the
honest evaluator achieves success probability `1`, query count `2 * N + 1`, and cumulative state at
most `(2 * N² + 3 * N + 1) * (1024 * r)` bits on every oracle `H`. -/
theorem rfc7914Index_domainSep_romix_honest_upper_bound {r k : ℕ} :
    let A := honestROMixPROMAdversary Nat.one_le_two_pow (rfc7914Index r k)
    Pr[romixEvalGame Nat.one_le_two_pow (rfc7914Index r k) A] = 1 ∧
      A.IsQueryBounded (2 * 2 ^ k + 1) ∧
      ∀ H : ROMixOracle (2 ^ k) (1024 * r),
        A.cumulativeStateOn H ≤ (2 * (2 ^ k) ^ 2 + 3 * 2 ^ k + 1) * (1024 * r) :=
  ⟨honestROMixPROMAdversary_evalGame_prob Nat.one_le_two_pow _,
   honestROMixPROMAdversary_isQueryBounded Nat.one_le_two_pow _,
   honestROMixPROMAdversary_cumulativeStateOn_le Nat.one_le_two_pow _⟩

end DomainSeparatedCorollaries

end Cslib.Crypto.Protocols.Scrypt
