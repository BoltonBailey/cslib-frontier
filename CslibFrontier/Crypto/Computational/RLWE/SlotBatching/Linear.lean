/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packed BFV/BGV Rotate-and-Sum and BSGS Diagonal Linear Transforms

Homomorphic SIMD linear-algebra primitives over the `2 × (2 ^ m / 2)` CRT slot encoding
(`batchEquiv` in `CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`) for BFV and BGV
(background: [BrakerskiGentryVaikuntanathan2014, FanVercauteren2012, GentryHaleviSmart2012,
GentryHaleviSmart2012b, SmartVercauteren2014]):

1. **Logarithmic-depth rotate-and-sum** (`rowSum`, `totalSum`): sums all columns in each row via
   `m - 1` doubling rotations `τ_{5 ^ (2 ^ r)}`, and combines both rows via one row swap
   `τ_{2 * 2 ^ m - 1}`.
2. **Baby-step / giant-step (BSGS) diagonal transforms** (`rotStep`, `bsgsDiag`, `diagPoly`,
   `fullLinear`, `bsgsPoly`): evaluates per-row `h × h` linear maps (`h = 2 ^ m / 2 = n₂ * n₁`)
   using pre-rotated plaintext diagonals, and extends to arbitrary `2h × 2h` slot linear maps
   `M : Fin 2 → Fin 2 → Matrix (Fin h) (Fin h) (ZMod t)` by adding a swapped-row `bsgsDiag` term.
   `rotStep` skips key switching at shift `0`.
3. **Unified phase/noise bounds and BFV/BGV decryption correctness**: exact `η`-scaled phase and
   worst-case `ℓ_∞` noise bounds (`η = 1` for BFV, `η = t` for BGV), together with slotwise
   decryption theorems for `rowSum`, `totalSum`, `bsgsDiag`, and `fullLinear`.

## Scope

All results are deterministic algebraic and worst-case `ℓ_∞` noise bounds over the
`2 × (2 ^ m / 2)` CRT slot layout of `CslibFrontier/Crypto/Computational/RLWE/SlotBatching.lean`
(`1 ≤ m`, prime `t`, primitive `2 * 2 ^ m`-th root `ζ : ZMod t`). For `1 ≤ m`, `rowSum` uses
`m - 1` rotations and `totalSum` uses `m` rotations (at `m = 0`, `totalSum` runs 1 key switch at
`τ_1`); compiled execution replaces `rowSum` and `totalSum` via `@[csimp]` with `Vector`-backed
implementations (`rowSumImpl`, `totalSumImpl`) that materialize `(.mask, .body)` into
`Vector (ZMod q) (2 ^ m)` at every step and reduce `5 ^ (2 ^ r)` modulo `2 * 2 ^ m` via
`Nat.powMod`. In `bsgsDiag`, at most `n₁ - 1` *distinct* baby-step and `n₂ - 1` *distinct*
giant-step rotation keys and `rotStep` values are needed when shared, though the unmemoized
`Fin`-indexed lambdas and split `.mask`/`.body` sums recompute them under direct evaluation; no
standalone cost formula or runtime certificate is claimed.

This module complements `Cslib.Crypto.RLWE.CKKS.diagLinear`
(`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`), which acts on `Ciphertext (2 ^ m) q` with
`Negacyclic ℤ (2 ^ m)` diagonals (whose slots `diagLinear_phase_and_error_le` interprets over `ℂ`
via `embedInt`). Hoisting, RNS or hybrid key switching, prime-power plaintext moduli, and security
reductions are out of scope. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.rowSum`, `Cslib.Crypto.RLWE.SlotBatching.rowSumImpl`:
  rotate-and-sum across columns via `m - 1` doubling steps `τ_{5 ^ (2 ^ r)}` and its
  `Vector`-materialized `@[csimp]` compiler implementation.
* `Cslib.Crypto.RLWE.SlotBatching.totalSum`, `Cslib.Crypto.RLWE.SlotBatching.totalSumImpl`:
  `rowSum` followed by one row swap `τ_{2 * 2 ^ m - 1}` and its `Vector`-materialized `@[csimp]`
  compiler implementation.
* `Cslib.Crypto.RLWE.SlotBatching.rotStep`: rotate a ciphertext by `τ_{5 ^ r}`, returning `ct`
  unchanged without key switching when `r = 0`.
* `Cslib.Crypto.RLWE.SlotBatching.bsgsDiag`: baby-step / giant-step homomorphic diagonal transform
  with `n₁` baby steps and `n₂` giant steps.
* `Cslib.Crypto.RLWE.SlotBatching.bsgsPoly`: plaintext BSGS diagonal polynomial action over a
  commutative ring.
* `Cslib.Crypto.RLWE.SlotBatching.bsgsKsFactor`: key-switching noise multiplier
  `n₂ * (n₁ - 1) * d * B_d + (n₂ - 1)` for `bsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.diagPoly`: pre-rotated `(i, j)` plaintext diagonal encoding a
  per-row matrix pair `M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)`.
* `Cslib.Crypto.RLWE.SlotBatching.fullLinear`: full `2h × 2h` homomorphic slot linear transform
  combining same-row and swapped-row `bsgsDiag` calls.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.rowSum_eq_rowSumImpl`,
  `Cslib.Crypto.RLWE.SlotBatching.totalSum_eq_totalSumImpl`: `@[csimp]` compiler-replacement
  theorems for `rowSum` and `totalSum`.
* `Cslib.Crypto.RLWE.SlotBatching.rowSum_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.totalSum_phase_and_noise_le`: unified `η`-scaled phase and
  key-switching noise bounds for `rowSum` and `totalSum`.
* `Cslib.Crypto.RLWE.SlotBatching.bsgsDiag_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.fullLinear_phase_and_noise_le`: unified `η`-scaled phase and
  key-switching noise bounds for `bsgsDiag` and `fullLinear`.
* `Cslib.Crypto.RLWE.SlotBatching.batchEquiv_bsgsPoly`: plaintext BSGS diagonal sum equals
  rowwise `Matrix.mulVec` when `n₂ * n₁ = 2 ^ m / 2`.
* `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_rowSum`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_totalSum`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_rowSum`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_totalSum`: slotwise BFV and BGV decryption
  correctness for `rowSum` and `totalSum`.
* `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_bsgsDiag`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_bsgsDiag`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_fullLinear`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_fullLinear`: slotwise BFV and BGV
  decryption correctness for `bsgsDiag` and `fullLinear`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto.RLWE

/-! ### Homomorphic Rotate-and-Sum and BSGS Definitions -/

/-- Sum all `2 ^ (m - 1)` column slots within each row by `m - 1` doubling rotations
`τ_{5 ^ (2 ^ r)}`. -/
@[expose] def rowSum {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  Fin.foldl (m - 1)
    (fun acc r => acc + automorphKeySwitch b ℓ (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (rotPow2 r) acc)
    ct

/-- For `1 ≤ m`, sum all `2 ^ m` slots across both rows by running `rowSum` and adding one row
swap `τ_{2 * 2 ^ m - 1}` (at `m = 0`, it runs 1 key switch at `τ_1` and adds it to `ct`). -/
@[expose] def totalSum {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let s := rowSum b ℓ rotPow2 ct
  s + automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) swapKey s

private def polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) : Vector R d :=
  Vector.ofFn p.coeffs

private def vecToPoly {R : Type*} {d : ℕ} (v : Vector R d) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun i => v[i.val]

private theorem vecToPoly_polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) :
    vecToPoly (polyToVec p) = p := by
  ext i
  simp [vecToPoly, polyToVec]

private def ctToVecPair {d q : ℕ} (ct : Ciphertext d q) :
    Vector (ZMod q) d × Vector (ZMod q) d :=
  (polyToVec ct.mask, polyToVec ct.body)

private def vecPairToCt {d q : ℕ} (p : Vector (ZMod q) d × Vector (ZMod q) d) :
    Ciphertext d q :=
  ⟨vecToPoly p.1, vecToPoly p.2⟩

private theorem vecPairToCt_ctToVecPair {d q : ℕ} (ct : Ciphertext d q) :
    vecPairToCt (ctToVecPair ct) = ct := by
  ext <;> simp [vecPairToCt, ctToVecPair, vecToPoly_polyToVec]

private def addVecPair {d q : ℕ}
    (a b : Vector (ZMod q) d × Vector (ZMod q) d) :
    Vector (ZMod q) d × Vector (ZMod q) d :=
  (Vector.ofFn fun i => a.1[i.val] + b.1[i.val],
   Vector.ofFn fun i => a.2[i.val] + b.2[i.val])

private theorem vecPairToCt_addVecPair {d q : ℕ}
    (a b : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecPairToCt (addVecPair a b) = vecPairToCt a + vecPairToCt b := by
  ext i <;> simp [vecPairToCt, addVecPair, vecToPoly]

private theorem odd_powMod_five (m e : ℕ) : Odd (Nat.powMod 5 e (2 * 2 ^ m)) := by
  rw [Nat.powMod_def, Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ m)), ← Nat.odd_iff]
  exact Odd.pow odd_five

private theorem mapAut_powMod_five {m q : ℕ} (e : ℕ) (ct : Ciphertext (2 ^ m) q) :
    ct.mapAut (Nat.powMod 5 e (2 * 2 ^ m)) (odd_powMod_five m e) =
      ct.mapAut (5 ^ e) (Odd.pow odd_five) := by
  have hmod : Nat.powMod 5 e (2 * 2 ^ m) % (2 * 2 ^ m) = 5 ^ e % (2 * 2 ^ m) := by
    rw [Nat.powMod_def, Nat.mod_mod]
  exact Ciphertext.ext
    (galoisAutomorph_congr _ _ hmod ct.mask)
    (galoisAutomorph_congr _ _ hmod ct.body)

private def automorphKeySwitchVec {d q : ℕ} (b ℓ : ℕ) (k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ)
    (acc : Vector (ZMod q) d × Vector (ZMod q) d) :
    Vector (ZMod q) d × Vector (ZMod q) d :=
  let ctAut := ctToVecPair ((vecPairToCt acc).mapAut k hk)
  let digits : Vector (Vector ℤ d) ℓ :=
    Vector.ofFn fun j => polyToVec (polyDecomp b ℓ (vecToPoly ctAut.1) j)
  let entries : Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ :=
    Vector.ofFn fun j => ctToVecPair (ksk.entries j)
  ctToVecPair
    (keySwitchWith
      ⟨fun j => vecPairToCt entries[j.val]⟩
      (fun j => vecToPoly digits[j.val])
      (vecPairToCt ctAut))

private theorem vecPairToCt_automorphKeySwitchVec {d q : ℕ} (b ℓ : ℕ) (k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ) (acc : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecPairToCt (automorphKeySwitchVec b ℓ k hk ksk acc) =
      automorphKeySwitch b ℓ k hk ksk (vecPairToCt acc) := by
  simp only [automorphKeySwitchVec, automorphKeySwitch, keySwitch,
    vecPairToCt_ctToVecPair, Vector.getElem_ofFn, Fin.eta]
  simp only [ctToVecPair, vecToPoly_polyToVec]

private def rowSumStepVec {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (acc : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m))
    (r : Fin (m - 1)) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  let k := Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)
  addVecPair acc (automorphKeySwitchVec b ℓ k (odd_powMod_five m (2 ^ r.val)) (rotPow2 r) acc)

private def rowSumVec {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  Fin.foldl (m - 1) (rowSumStepVec b ℓ rotPow2) (ctToVecPair ct)

/-- Materialized `Vector`-backed compiler implementation of `rowSum`: maintains `(mask, body)` as
`Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)` across all `m - 1` doubling steps and reduces
each Galois exponent `5 ^ (2 ^ r.val)` modulo `2 * 2 ^ m` via `Nat.powMod`. -/
def rowSumImpl {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  vecPairToCt (rowSumVec b ℓ rotPow2 ct)

/-- Compiled code replaces `rowSum` with `rowSumImpl`, preventing exponential `Negacyclic` closure
trees and unreduced `5 ^ (2 ^ r)` powers across the `m - 1` doubling steps. -/
@[csimp] theorem rowSum_eq_rowSumImpl : @rowSum = @rowSumImpl := by
  funext m q b ℓ rotPow2 ct
  rw [rowSum, rowSumImpl, rowSumVec, Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  conv_lhs => rw [← vecPairToCt_ctToVecPair ct]
  exact List.foldl_hom vecPairToCt fun acc r => by
    simp only [rowSumStepVec, vecPairToCt_addVecPair, vecPairToCt_automorphKeySwitchVec,
      automorphKeySwitch, mapAut_powMod_five]

/-- Materialized `Vector`-backed compiler implementation of `totalSum`: runs `rowSumVec` and
materializes the final row-swap key switch at `2 * 2 ^ m - 1` into `Vector (ZMod q) (2 ^ m)`. -/
def totalSumImpl {m q : ℕ} (b ℓ : ℕ)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let s := rowSumVec b ℓ rotPow2 ct
  vecPairToCt
    (addVecPair s
      (automorphKeySwitchVec b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) swapKey s))

/-- Compiled code replaces `totalSum` with `totalSumImpl`, reusing `rowSumVec` and materializing
the final row-swap key switch into `Vector (ZMod q) (2 ^ m)`. -/
@[csimp] theorem totalSum_eq_totalSumImpl : @totalSum = @totalSumImpl := by
  funext m q b ℓ rotPow2 swapKey ct
  rw [totalSum, rowSum_eq_rowSumImpl]
  simp only [totalSumImpl, rowSumImpl, vecPairToCt_addVecPair, vecPairToCt_automorphKeySwitchVec]

/-- Rotate `ct` by `τ_{5 ^ r}`, returning `ct` unchanged (without key switching) when `r = 0`. -/
@[expose] def rotStep {m q : ℕ} (b ℓ r : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if r = 0 then ct else automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct

/-- Baby-step / giant-step homomorphic diagonal transform with `n₁` baby steps `τ_{5 ^ j}` and
`n₂` giant steps `τ_{5 ^ (i * n₁)}`, using pre-rotated integer plaintext diagonals `diagPt`. -/
@[expose] def bsgsDiag {m q : ℕ} (b ℓ n₁ n₂ : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let baby : Fin n₁ → Ciphertext (2 ^ m) q := fun j => rotStep b ℓ j.val (babyKeys j) ct
  let inner : Fin n₂ → Ciphertext (2 ^ m) q := fun i =>
    ⟨∑ j : Fin n₁, ((baby j).mulConst (castPoly (diagPt i j))).mask,
     ∑ j : Fin n₁, ((baby j).mulConst (castPoly (diagPt i j))).body⟩
  ⟨∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).mask,
   ∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).body⟩

/-- Plaintext BSGS diagonal polynomial action `∑ i, ∑ j, τ_{5 ^ (i * n₁)}(d i j) *
τ_{5 ^ (i * n₁ + j)}(p)` over a commutative ring `R`. -/
@[expose] def bsgsPoly {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p : Negacyclic R (2 ^ m)) :
    Negacyclic R (2 ^ m) :=
  ∑ i : Fin n₂, ∑ j : Fin n₁,
    galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (d i j) *
      galoisAutomorph (5 ^ (i.val * n₁ + j.val)) (Odd.pow odd_five) p

/-- Key-switching noise multiplier `n₂ * (n₁ - 1) * d * B_d + (n₂ - 1)` for `bsgsDiag`. -/
@[expose] def bsgsKsFactor (d n₁ n₂ B_d : ℕ) : ℕ :=
  n₂ * (n₁ - 1) * d * B_d + (n₂ - 1)

/-- Pre-rotated `(i, j)` plaintext diagonal over `ZMod t` for a per-row matrix pair `M`. -/
@[expose] def diagPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n₁ i j : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t)) :
    Negacyclic (ZMod t) (2 ^ m) :=
  (batchEquiv hm ζ hprim).symm fun row col =>
    M row (rotCol (2 ^ m / 2 - (i * n₁) % (2 ^ m / 2)) col) (rotCol j col)

/-- Full `2h × 2h` homomorphic slot linear transform combining a same-row `bsgsDiag` with a
swapped-row `bsgsDiag` applied after `τ_{2 * 2 ^ m - 1}`. -/
@[expose] def fullLinear {m q : ℕ} (b ℓ n₁ n₂ : ℕ)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagSame ct +
    bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagCross
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) swapKey ct)

/-! ### Private Algebraic and Norm Helpers -/

private theorem coprime_odd_two_pow {k m : ℕ} (hk : Odd k) : Nat.Coprime k (2 ^ m) :=
  (Nat.coprime_two_right.mpr hk).pow_right m

private theorem abs_sum_galois_le {m k B : ℕ} {p : Negacyclic ℤ (2 ^ m)}
    (hp : ∀ i, |p.coeffs i| ≤ B) (i : Fin (2 ^ m)) :
    |(∑ r : Fin k, galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) p).coeffs i| ≤
      ((k * B : ℕ) : ℤ) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul] using
    Negacyclic.abs_sum_coeffs_le Finset.univ
      (fun r : Fin k => galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) p)
      (B := fun _ => (B : ℤ)) i
      (fun r _ => abs_galoisAutomorph_le (Odd.pow odd_five)
        (coprime_odd_two_pow (Odd.pow odd_five)) hp i)

private theorem abs_mul_coeffs_le {d α β : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β) (i : Fin d) :
    |(a * b).coeffs i| ≤ ((d * α * β : ℕ) : ℤ) := by
  simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le ha hb i

private theorem abs_add_swap_le {m B : ℕ} {p : Negacyclic ℤ (2 ^ m)} (hp : ∀ i, |p.coeffs i| ≤ B)
    (i : Fin (2 ^ m)) :
    |(p + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p).coeffs i| ≤
      ((2 * B : ℕ) : ℤ) := by
  have hS := abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
    (coprime_odd_two_pow (odd_two_mul_two_pow_sub_one m)) hp i
  rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat]
  linarith [abs_add_le (p.coeffs i)
    ((galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p).coeffs i), hp i]

private theorem abs_add_nat_bound {d B₁ B₂ : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ B₁) (hb : ∀ i, |b.coeffs i| ≤ B₂) (i : Fin d) :
    |(a + b).coeffs i| ≤ ((B₁ + B₂ : ℕ) : ℤ) := by
  rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (ha i) (hb i))

private theorem abs_sub_nat_bound {d B₁ B₂ : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ B₁) (hb : ∀ i, |b.coeffs i| ≤ B₂) (i : Fin d) :
    |(a - b).coeffs i| ≤ ((B₁ + B₂ : ℕ) : ℤ) := by
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (ha i) (hb i))

private theorem galois_five_pow_comp {R : Type*} [CommRing R] {d : ℕ} (a b : ℕ)
    (p : Negacyclic R d) :
    galoisAutomorph (5 ^ a) (Odd.pow odd_five)
        (galoisAutomorph (5 ^ b) (Odd.pow odd_five) p) =
      galoisAutomorph (5 ^ (a + b)) (Odd.pow odd_five) p := by
  simp only [galoisAutomorph_comp, pow_add]

private theorem sum_ite_val_zero (n : ℕ) : ∑ i : Fin n, (if i.val = 0 then 0 else 1) = n - 1 := by
  cases n with
  | zero => simp
  | succ k => simp [Fin.sum_univ_succ]

private theorem castPoly_bsgsPoly {m n₁ n₂ q : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (p : Negacyclic ℤ (2 ^ m)) :
    castPoly (q := q) (bsgsPoly d p) =
      bsgsPoly (fun i j => castPoly (q := q) (d i j)) (castPoly (q := q) p) := by
  simp only [bsgsPoly, map_sum, map_mul, mapPoly_galoisAutomorph]

private theorem bsgsPoly_add {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p₁ p₂ : Negacyclic R (2 ^ m)) :
    bsgsPoly d (p₁ + p₂) = bsgsPoly d p₁ + bsgsPoly d p₂ := by
  simp only [bsgsPoly, map_add, mul_add, Finset.sum_add_distrib]

private theorem bsgsPoly_sub {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p₁ p₂ : Negacyclic R (2 ^ m)) :
    bsgsPoly d (p₁ - p₂) = bsgsPoly d p₁ - bsgsPoly d p₂ := by
  simp only [bsgsPoly, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem bsgsPoly_zsmul {m n₁ n₂ : ℕ} (c : ℤ)
    (d : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (p : Negacyclic ℤ (2 ^ m)) :
    bsgsPoly d (c • p) = c • bsgsPoly d p := by
  simp only [bsgsPoly, map_zsmul, mul_smul_comm, Finset.smul_sum]

private theorem abs_bsgsPoly_le {m n₁ n₂ B_d B_p : ℕ}
    {d : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)} {p : Negacyclic ℤ (2 ^ m)}
    (hd : ∀ i j idx, |(d i j).coeffs idx| ≤ B_d) (hp : ∀ idx, |p.coeffs idx| ≤ B_p)
    (idx : Fin (2 ^ m)) :
    |(bsgsPoly d p).coeffs idx| ≤ ((n₂ * n₁ * 2 ^ m * B_d * B_p : ℕ) : ℤ) := by
  have h1 := Negacyclic.abs_sum_coeffs_le Finset.univ
    (fun i : Fin n₂ => ∑ j : Fin n₁,
      galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (d i j) *
        galoisAutomorph (5 ^ (i.val * n₁ + j.val)) (Odd.pow odd_five) p)
    (B := fun _ => ((n₁ * (2 ^ m * B_d * B_p) : ℕ) : ℤ)) idx
    (fun i _ => by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ
          (fun j : Fin n₁ => galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (d i j) *
            galoisAutomorph (5 ^ (i.val * n₁ + j.val)) (Odd.pow odd_five) p)
          (B := fun _ => ((2 ^ m * B_d * B_p : ℕ) : ℤ)) idx
          (fun j _ => abs_mul_coeffs_le
            (abs_galoisAutomorph_le (Odd.pow odd_five)
              (coprime_odd_two_pow (Odd.pow odd_five)) (hd i j))
            (abs_galoisAutomorph_le (Odd.pow odd_five)
              (coprime_odd_two_pow (Odd.pow odd_five)) hp) idx))
  simpa only [bsgsPoly, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, mul_assoc] using h1

private theorem phase_automorph_scaled {m q b ℓ η B_ksk : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (s : Negacyclic (ZMod q) (2 ^ m)) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : IsKSK b s (galoisAutomorph k hk s) ksk (fun j => (η : ℤ) • e_int j))
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext (2 ^ m) q) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (automorphKeySwitch b ℓ k hk ksk ct).phase s =
        galoisAutomorph k hk (ct.phase s) - castPoly ((η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤ ((ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) := by
  refine ⟨polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int, ?_, fun i => by
    simpa only [Nat.cast_mul] using abs_dotProduct_le
      (u := polyDecomp b ℓ (galoisAutomorph k hk ct.mask)) (e := e_int)
      (B_u := 2 ^ b - 1) (B_e := B_ksk) (fun j l => abs_polyDecomp_le b ℓ _ j l) he i⟩
  rw [phase_automorphKeySwitch b ℓ hq k hk s ksk (fun j => castPoly ((η : ℤ) • e_int j)) hksk ct]
  congr 1
  simp only [dotProduct, Finset.smul_sum, mul_smul_comm, map_sum, map_mul, map_zsmul]

private theorem phase_sum_ct {d q : ℕ} {ι : Type*} [Fintype ι]
    (s : Negacyclic (ZMod q) d) (cts : ι → Ciphertext d q) :
    (⟨∑ k : ι, (cts k).mask, ∑ k : ι, (cts k).body⟩ : Ciphertext d q).phase s =
      ∑ k : ι, (cts k).phase s := by
  simp only [Ciphertext.phase, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem sum_pow_succ_galois {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (v : Negacyclic R d) :
    (∑ j : Fin (2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v) +
      galoisAutomorph (5 ^ (2 ^ k)) (Odd.pow odd_five)
        (∑ j : Fin (2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v) =
      ∑ j : Fin (2 ^ (k + 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v := by
  rw [map_sum]
  have hcast : ∑ j : Fin (2 ^ (k + 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v =
      ∑ j : Fin (2 ^ k + 2 ^ k), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v :=
    Fintype.sum_equiv (finCongr (by rw [pow_succ, mul_two])) _ _ fun _ => rfl
  rw [hcast, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [galois_five_pow_comp, Fin.val_natAdd]

private theorem foldl_rowSum_phase {m q b ℓ η B_ksk : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) :
    ∀ (k : ℕ) (rotPow2 : Fin k → KeySwitchKey (2 ^ m) q ℓ)
      (e_int : Fin k → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (_ : ∀ r : Fin k, IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s)
        (rotPow2 r) (fun j => (η : ℤ) • e_int r j))
      (_ : ∀ r j i, |(e_int r j).coeffs i| ≤ B_ksk)
      (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)),
      ct.phase s = castPoly v →
      ∃ e_ks : Negacyclic ℤ (2 ^ m),
        (Fin.foldl k (fun acc r =>
            acc + automorphKeySwitch b ℓ (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (rotPow2 r) acc)
          ct).phase s =
          castPoly (∑ r : Fin (2 ^ k), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v +
            (η : ℤ) • e_ks) ∧
        ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤
          (((2 ^ k - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ)
  | 0, _, _, _, _, ct, v, hph =>
      ⟨0, by simp [hph, galoisAutomorph_one], fun _ => by simp⟩
  | k + 1, rotPow2, e_int, hrot, he, ct, v, hph => by
      let prev := Fin.foldl k (fun acc (r : Fin k) =>
        acc + automorphKeySwitch b ℓ (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
          (rotPow2 r.castSucc) acc) ct
      rw [Fin.foldl_succ_last]
      obtain ⟨e_prev, hp_prev, he_prev⟩ := foldl_rowSum_phase hq s k
        (fun r => rotPow2 r.castSucc) (fun r => e_int r.castSucc)
        (fun r => hrot r.castSucc) (fun r => he r.castSucc) ct v hph
      obtain ⟨e_step, hp_step, he_step⟩ := phase_automorph_scaled hq (5 ^ (2 ^ k))
        (Odd.pow odd_five) s (rotPow2 (Fin.last k)) (e_int (Fin.last k))
        (hrot (Fin.last k)) (he (Fin.last k)) prev
      refine ⟨e_prev + galoisAutomorph (5 ^ (2 ^ k)) (Odd.pow odd_five) e_prev - e_step, ?_, ?_⟩
      · change (prev + automorphKeySwitch b ℓ (5 ^ (2 ^ k)) (Odd.pow odd_five)
            (rotPow2 (Fin.last k)) prev).phase s = _
        rw [Ciphertext.phase_add, hp_step, hp_prev]
        simp only [← mapPoly_galoisAutomorph, castPoly, ← map_add, ← map_sub]
        congr 1
        rw [map_add, map_zsmul, smul_sub, smul_add, ← sum_pow_succ_galois k v]
        abel
      · intro i
        have h2 := abs_galoisAutomorph_le (k := 5 ^ (2 ^ k)) (Odd.pow odd_five)
          (coprime_odd_two_pow (Odd.pow odd_five)) he_prev
        have hbd := abs_sub_nat_bound (abs_add_nat_bound he_prev h2) he_step i
        refine hbd.trans_eq (congrArg _ ?_)
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hnat : (2 ^ (k + 1) - 1 : ℕ) = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by
          rw [pow_succ]; omega
        rw [hnat]; ring

private theorem rotStep_phase_and_noise_le {m q b ℓ η B_ksk : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (r : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (c : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m)) (hc : c.phase s = castPoly w)
    (hksk : r ≠ 0 → ∃ e_i : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ r) (Odd.pow odd_five) s) ksk (fun k => (η : ℤ) • e_i k) ∧
      ∀ k l, |(e_i k).coeffs l| ≤ B_ksk) :
    ∃ e : Negacyclic ℤ (2 ^ m),
      (rotStep b ℓ r ksk c).phase s =
        castPoly (galoisAutomorph (5 ^ r) (Odd.pow odd_five) w + (η : ℤ) • e) ∧
      ∀ l, |e.coeffs l| ≤
        ((if r = 0 then 0 else ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, by simp [rotStep, hc, galoisAutomorph_one], fun _ => by simp⟩
  · obtain ⟨e_i, hi, hei⟩ := hksk hr
    obtain ⟨e, hp, he⟩ := phase_automorph_scaled hq (5 ^ r) (Odd.pow odd_five) s ksk e_i hi hei c
    refine ⟨-e, ?_, fun l => by simpa [hr] using he l⟩
    simp only [rotStep, hr, ↓reduceIte, hp, hc, ← mapPoly_galoisAutomorph, smul_neg,
      ← sub_eq_add_neg, map_sub]

private theorem bgv_decrypt_scaled {m t q B_v B_e : ℕ} (s : Negacyclic (ZMod q) (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (p e_ks : Negacyclic ℤ (2 ^ m))
    (hp : ct.phase s = castPoly (p + (t : ℤ) • e_ks))
    (hv : ∀ i, |p.coeffs i| ≤ B_v) (he : ∀ i, |e_ks.coeffs i| ≤ B_e)
    (hdec : 2 * (B_v + B_e * (t : ℕ)) < q) :
    BGV.decrypt t s ct = castPoly (q := t) p := by
  refine BGV.decrypt_of_phase s ct _ _ hp ?_ fun i => by
    have hbd := abs_add_nat_bound hv (BGV.abs_natSmul_coeffs_le he (t := t)) i
    have hq' : ((2 * (B_v + B_e * t) : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr hdec
    push_cast at hbd hq'
    linarith
  simp only [map_add, BGV.castPoly_smul_nat, CharP.cast_eq_zero, zero_smul, add_zero]

private theorem bfv_decrypt_scaled {m t q B_m B_v B_e : ℕ} (s : Negacyclic (ZMod q) (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (mOut vOut e_ks : Negacyclic ℤ (2 ^ m))
    (hp : ct.phase s = castPoly ((BFV.delta q t : ℤ) • mOut + (vOut + e_ks)))
    (hm : ∀ i, |mOut.coeffs i| ≤ B_m) (hv : ∀ i, |vOut.coeffs i| ≤ B_v)
    (he : ∀ i, |e_ks.coeffs i| ≤ B_e) (hdec : 2 * (t * (B_v + B_e) + (q % t) * B_m) < q) :
    BFV.decrypt t s ct = castPoly (q := t) mOut := by
  refine BFV.decrypt_correct_int s ct mOut (vOut + e_ks) hp fun i => ?_
  have hve := abs_add_nat_bound hv he i
  have hq' : ((2 * (t * (B_v + B_e) + (q % t) * B_m) : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr hdec
  push_cast at hve hq' ⊢
  have h1 := mul_le_mul_of_nonneg_left hve (Int.natCast_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left (hm i) (Int.natCast_nonneg (q % t))
  push_cast at h2
  linarith

/-! ### Unified Phase and Noise Bounds -/

/-- Exact `η`-scaled phase and key-switching `ℓ_∞` noise bound for `rowSum`: the phase sums
`τ_{5 ^ r}(v)` over `r : Fin (2 ^ (m - 1))` plus `(η : ℤ) • e_ks` with
`‖e_ks‖_∞ ≤ (2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. -/
theorem rowSum_phase_and_noise_le {m q : ℕ} [NeZero q] (b ℓ η B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r)
        (fun j => (η : ℤ) • e_int r j))
    (he : ∀ r j i, |(e_int r j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (rowSum b ℓ rotPow2 ct).phase s =
        castPoly (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v +
          (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤
        (((2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) :=
  foldl_rowSum_phase hq s (m - 1) rotPow2 e_int hrot he ct v hph

/-- Exact `η`-scaled phase and key-switching `ℓ_∞` noise bound for `totalSum`: adds the row-swapped
`τ_{2 * 2 ^ m - 1}` copy to `rowSum` with `‖e_ks‖_∞ ≤ (2 * 2 ^ (m - 1) - 1) *
(ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)`. -/
theorem totalSum_phase_and_noise_le {m q : ℕ} [NeZero q] (b ℓ η B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r)
        (fun j => (η : ℤ) • e_rot r j))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (η : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v) :
    let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (totalSum b ℓ rotPow2 swapKey ct).phase s =
        castPoly (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs +
          (η : ℤ) • e_ks) ∧
      ∀ i : Fin (2 ^ m), |e_ks.coeffs i| ≤
        (((2 * 2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
  intro rs
  obtain ⟨e_rs, hp_rs, he_rs⟩ := rowSum_phase_and_noise_le b ℓ η B_ksk hq s rotPow2 e_rot hrot
    he_rot ct v hph
  obtain ⟨e_sw, hp_sw, he_sw⟩ := phase_automorph_scaled hq (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) s swapKey e_swap hswap he_swap (rowSum b ℓ rotPow2 ct)
  refine ⟨e_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) e_rs - e_sw, ?_,
    ?_⟩
  · dsimp only [totalSum]
    rw [Ciphertext.phase_add, hp_sw, hp_rs]
    simp only [← mapPoly_galoisAutomorph, castPoly, ← map_add, ← map_sub]
    congr 1
    rw [map_add, map_zsmul, smul_sub, smul_add]
    abel
  · intro i
    refine (abs_sub_nat_bound (abs_add_swap_le he_rs) he_sw i).trans_eq (congrArg _ ?_)
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hnat : (2 * 2 ^ (m - 1) - 1 : ℕ) = 2 * (2 ^ (m - 1) - 1) + 1 := by omega
    rw [hnat]; ring

/-- Exact `η`-scaled phase and key-switching `ℓ_∞` noise bound for `bsgsDiag`. Key-switching
validity is required only for `j.val ≠ 0` (baby steps) and `i.val * n₁ ≠ 0` (giant steps); shift
`0` is skipped by `rotStep`. -/
theorem bsgsDiag_phase_and_noise_le {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ η B_ksk B_d : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby_int : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (η : ℤ) • e_baby_int j k))
    (he_baby : ∀ j k i, |(e_baby_int j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant_int : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (η : ℤ) • e_giant_int i k))
    (he_giant : ∀ i k l, |(e_giant_int i k).coeffs l| ≤ B_ksk)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct).phase s =
        castPoly (bsgsPoly diagPt v + (η : ℤ) • e_ks) ∧
      ∀ idx : Fin (2 ^ m), |e_ks.coeffs idx| ≤
        ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
  let K := ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk
  choose eb heb_ph heb_bd using fun j : Fin n₁ => rotStep_phase_and_noise_le hq s j.val
    (babyKeys j) ct v hph (fun hj => ⟨e_baby_int j, hbaby j hj, he_baby j⟩)
  let inner (i : Fin n₂) : Ciphertext (2 ^ m) q :=
    ⟨∑ j : Fin n₁, ((rotStep b ℓ j.val (babyKeys j) ct).mulConst (castPoly (diagPt i j))).mask,
     ∑ j : Fin n₁, ((rotStep b ℓ j.val (babyKeys j) ct).mulConst (castPoly (diagPt i j))).body⟩
  let errIn (i : Fin n₂) : Negacyclic ℤ (2 ^ m) := ∑ j : Fin n₁, diagPt i j * eb j
  have herrIn_bd (i : Fin n₂) (l : Fin (2 ^ m)) :
      |(errIn i).coeffs l| ≤ (((n₁ - 1) * 2 ^ m * B_d * K : ℕ) : ℤ) := by
    refine (Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => diagPt i j * eb j) l
      (fun j _ => abs_mul_coeffs_le (hdiag i j) (heb_bd j) l)).trans_eq ?_
    rw [← Nat.cast_sum]
    congr 1
    have hmul : ∑ j : Fin n₁, 2 ^ m * B_d * (if j.val = 0 then 0 else K) =
        (∑ j : Fin n₁, (if j.val = 0 then 0 else 1)) * (2 ^ m * B_d * K) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hmul, sum_ite_val_zero]; ring
  have hinner_ph (i : Fin n₂) : (inner i).phase s = castPoly
      ((∑ j : Fin n₁, diagPt i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v) +
        (η : ℤ) • errIn i) := by
    simp only [inner, errIn, phase_sum_ct, Ciphertext.phase_mulConst, heb_ph, Finset.smul_sum,
      ← Finset.sum_add_distrib, map_sum, map_add, map_mul, mul_add, mul_smul_comm, map_zsmul]
  choose eg heg_ph heg_bd using fun i : Fin n₂ => rotStep_phase_and_noise_le hq s (i.val * n₁)
    (giantKeys i) (inner i) _ (hinner_ph i) (fun hi => ⟨e_giant_int i, hgiant i hi, he_giant i⟩)
  let eTot (i : Fin n₂) := galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (errIn i) + eg i
  refine ⟨∑ i : Fin n₂, eTot i, ?_, fun idx => ?_⟩
  · change (⟨∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).mask,
      ∑ i : Fin n₂, (rotStep b ℓ (i.val * n₁) (giantKeys i) (inner i)).body⟩ :
      Ciphertext (2 ^ m) q).phase s = _
    rw [phase_sum_ct, bsgsPoly, Finset.smul_sum, map_add, map_sum, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heg_ph i, ← map_add]
    congr 1
    simp only [eTot, map_add, map_sum, map_mul, map_zsmul, galois_five_pow_comp, smul_add,
      add_assoc]
  · have heTot (i : Fin n₂) (l : Fin (2 ^ m)) : |(eTot i).coeffs l| ≤
        (((n₁ - 1) * 2 ^ m * B_d * K + (if i.val = 0 then 0 else K) : ℕ) : ℤ) := by
      have h1 := abs_galoisAutomorph_le (k := 5 ^ (i.val * n₁)) (Odd.pow odd_five)
        (coprime_odd_two_pow (Odd.pow odd_five)) (herrIn_bd i)
      refine (abs_add_nat_bound h1 (heg_bd i) l).trans (Nat.cast_le.mpr (Nat.add_le_add_left ?_ _))
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]; split_ifs <;> omega
    refine (Negacyclic.abs_sum_coeffs_le Finset.univ eTot idx
      (fun i _ => heTot i idx)).trans_eq ?_
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : ∑ i : Fin n₂, (if i.val = 0 then 0 else K) = (n₂ - 1) * K := by
      rw [← sum_ite_val_zero n₂, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h2, bsgsKsFactor]; ring

/-- Exact `η`-scaled phase and key-switching `ℓ_∞` noise bound for `fullLinear`. -/
theorem fullLinear_phase_and_noise_le {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ η B_ksk B_d : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby_int : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (η : ℤ) • e_baby_int j k))
    (he_baby : ∀ j k i, |(e_baby_int j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant_int : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (η : ℤ) • e_giant_int i k))
    (he_giant : ∀ i k l, |(e_giant_int i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (η : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase s = castPoly v) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct).phase s =
        castPoly (bsgsPoly diagSame v +
          bsgsPoly diagCross
            (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) v) +
          (η : ℤ) • e_ks) ∧
      ∀ idx : Fin (2 ^ m), |e_ks.coeffs idx| ≤
        (((2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) : ℕ) : ℤ) := by
  obtain ⟨e₁, hp₁, he₁⟩ := bsgsDiag_phase_and_noise_le b ℓ n₁ n₂ η B_ksk B_d hq s babyKeys
    e_baby_int hbaby he_baby giantKeys e_giant_int hgiant he_giant diagSame hSame ct v hph
  obtain ⟨e_sw, hp_sw, he_sw⟩ := phase_automorph_scaled hq (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) s swapKey e_swap hswap he_swap ct
  have hp_sw' : (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) swapKey
      ct).phase s = castPoly (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) v -
      (η : ℤ) • e_sw) := by
    rw [hp_sw, hph, ← mapPoly_galoisAutomorph, map_sub]
  obtain ⟨e₂, hp₂, he₂⟩ := bsgsDiag_phase_and_noise_le b ℓ n₁ n₂ η B_ksk B_d hq s babyKeys
    e_baby_int hbaby he_baby giantKeys e_giant_int hgiant he_giant diagCross hCross _ _ hp_sw'
  refine ⟨e₁ + e₂ - bsgsPoly diagCross e_sw, ?_, fun idx => ?_⟩
  · dsimp only [fullLinear]
    rw [Ciphertext.phase_add, hp₁, hp₂, bsgsPoly_sub, bsgsPoly_zsmul, ← map_add]
    congr 1; rw [smul_sub, smul_add]; abel
  · refine (abs_sub_nat_bound (abs_add_nat_bound he₁ he₂) (abs_bsgsPoly_le hCross he_sw)
      idx).trans_eq (congrArg _ (by ring))

/-! ### Plaintext Slotwise Identities -/

private theorem batchEquiv_rowSum_poly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) a) row col =
      ∑ c : Fin (2 ^ m / 2), batchEquiv hm ζ hprim a row c := by
  have hh : 2 ^ (m - 1) = 2 ^ m / 2 := by
    rw [← mul_pow_sub_one (by omega : m ≠ 0) 2, Nat.mul_div_right _ (by omega)]
  have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt col.isLt)⟩
  simp only [map_sum, Finset.sum_apply, batchEquiv_galois_five_pow]
  have h1 : (∑ r : Fin (2 ^ (m - 1)), batchEquiv hm ζ hprim a row (rotCol r.val col)) =
      ∑ r : Fin (2 ^ m / 2), batchEquiv hm ζ hprim a row (rotCol r.val col) :=
    Fintype.sum_equiv (finCongr hh) _ _ fun _ => rfl
  rw [h1]
  refine Fintype.sum_equiv (Equiv.addLeft col) _
    (fun c => batchEquiv hm ζ hprim a row c) fun r => ?_
  exact congrArg (batchEquiv hm ζ hprim a row) (Fin.ext (by simp [rotCol_val, Fin.val_add]))

/-- Plaintext BSGS diagonal sum evaluates rowwise `Matrix.mulVec` whenever
`n₂ * n₁ = 2 ^ m / 2`. -/
theorem batchEquiv_bsgsPoly {m t n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (a : Negacyclic (ZMod t) (2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (bsgsPoly (fun (i : Fin n₂) (j : Fin n₁) => diagPoly hm ζ hprim n₁ i.val j.val M) a)
        row col =
      (M row).mulVec (fun c => batchEquiv hm ζ hprim a row c) col := by
  have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt col.isLt)⟩
  have hterm (i : Fin n₂) (j : Fin n₁) :
      batchEquiv hm ζ hprim
          (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five)
              (diagPoly hm ζ hprim n₁ i.val j.val M) *
            galoisAutomorph (5 ^ (i.val * n₁ + j.val)) (Odd.pow odd_five) a) row col =
        M row col (rotCol (i.val * n₁ + j.val) col) *
          batchEquiv hm ζ hprim a row (rotCol (i.val * n₁ + j.val) col) := by
    simp only [map_mul, Pi.mul_apply, batchEquiv_galois_five_pow, diagPoly,
      RingEquiv.apply_symm_apply, rotCol_add]
    congr 2; apply Fin.ext; rw [rotCol_val]
    have hrem : (i.val * n₁) % (2 ^ m / 2) < 2 ^ m / 2 := Nat.mod_lt _ (Nat.zero_lt_of_lt col.isLt)
    have hdiv : i.val * n₁ + (2 ^ m / 2 - (i.val * n₁) % (2 ^ m / 2)) =
        (i.val * n₁ / (2 ^ m / 2) + 1) * (2 ^ m / 2) := by
      have := Nat.div_add_mod (i.val * n₁) (2 ^ m / 2)
      rw [add_mul, one_mul, mul_comm (i.val * n₁ / (2 ^ m / 2))]; omega
    rw [← Nat.add_assoc, Nat.add_assoc col.val, hdiv, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt col.isLt]
  rw [bsgsPoly, map_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [map_sum, Finset.sum_apply, hterm, ← Fintype.sum_prod_type']
  have heq : (∑ p : Fin n₂ × Fin n₁,
        M row col (rotCol (p.1.val * n₁ + p.2.val) col) *
          batchEquiv hm ζ hprim a row (rotCol (p.1.val * n₁ + p.2.val) col)) =
      ∑ k : Fin (2 ^ m / 2), M row col (col + k) * batchEquiv hm ζ hprim a row (col + k) := by
    refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr hn)) _ _ fun p => ?_
    have hcol : rotCol (p.1.val * n₁ + p.2.val) col =
        col + (finProdFinEquiv.trans (finCongr hn)) p := by
      apply Fin.ext
      simp only [rotCol_val, Fin.val_add, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv, Equiv.coe_fn_mk]
      exact congrArg (· % _) (by ring)
    rw [hcol]
  rw [heq, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv (Equiv.addLeft col) _ _ fun _ => rfl

private theorem batchEquiv_fullLinear_poly {m t n₁ n₂ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (p : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hp : castPoly (q := t) p = (batchEquiv hm ζ hprim).symm u)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (castPoly (q := t) (bsgsPoly diagSame p +
        bsgsPoly diagCross (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p)))
        row col =
      ∑ row' : Fin 2, (M row row').mulVec (u row') col := by
  rw [map_add, castPoly_bsgsPoly, castPoly_bsgsPoly, mapPoly_galoisAutomorph, hp,
    map_add, Pi.add_apply, Pi.add_apply,
    show (fun i j => castPoly (q := t) (diagSame i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r) from
      funext fun i => funext fun j => hSame_mod i j,
    show (fun i j => castPoly (q := t) (diagCross i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev) from
      funext fun i => funext fun j => hCross_mod i j,
    batchEquiv_bsgsPoly hm ζ hprim hn, batchEquiv_bsgsPoly hm ζ hprim hn]
  simp only [batchEquiv_galois_swap, RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, Fin.rev, add_comm]

/-! ### BFV and BGV Slotwise Decryption Correctness -/

section SumDecrypt

variable {m t q b ℓ B_ksk B_v : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
  (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
  (s : Negacyclic (ZMod q) (2 ^ m)) (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
  (e_rot : Fin (m - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
  (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ B_ksk)
include hq he_rot

/-- BFV `rowSum` decrypts in every slot `(row, col)` to the row sum `∑ c, u row c` under `hdec`. -/
theorem bfv_batchEquiv_decrypt_rowSum
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r) (e_rot r))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (2 ^ (m - 1) * B_v +
        (2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 ^ (m - 1) * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BFV.decrypt t s (rowSum b ℓ rotPow2 ct)) row col =
      ∑ c : Fin (2 ^ m / 2), u row c := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := rowSum_phase_and_noise_le b ℓ 1 B_ksk hq s rotPow2 e_rot
    (fun r => by simpa using hrot r) he_rot ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  let mOut := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) m0
  have hdec_eq := bfv_decrypt_scaled s _ mOut
    (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v) e_ks
    (by rw [hp]; congr 1; simp [mOut, m0, Finset.sum_add_distrib, Finset.smul_sum, add_assoc])
    (abs_sum_galois_le (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
    (abs_sum_galois_le hv) he hdec
  have hm_cast : castPoly (q := t) mOut = ∑ r : Fin (2 ^ (m - 1)),
      galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u) := by
    simp only [mOut, m0, map_sum, mapPoly_galoisAutomorph, BFV.castPoly_plainLift]
  rw [hdec_eq, hm_cast, batchEquiv_rowSum_poly]
  simp only [RingEquiv.apply_symm_apply]

/-- BFV `totalSum` decrypts in every slot to the full sum `∑ r, ∑ c, u r c` under `hdec`. -/
theorem bfv_batchEquiv_decrypt_totalSum
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r) (e_rot r))
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      e_swap)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 ^ m * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BFV.decrypt t s (totalSum b ℓ rotPow2 swapKey ct)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := totalSum_phase_and_noise_le b ℓ 1 B_ksk hq s rotPow2 e_rot
    (fun r => by simpa using hrot r) he_rot swapKey e_swap (by simpa using hswap) he_swap ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  let mRs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) m0
  let vRs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
  let mOut := mRs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) mRs
  have hdec' : 2 * (t * (2 * (2 ^ (m - 1) * B_v) +
      (2 * 2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
      (q % t) * (2 * (2 ^ (m - 1) * (t - 1)))) < q := by
    simpa only [← mul_assoc, mul_pow_sub_one (by omega : m ≠ 0) 2] using hdec
  have hdec_eq := bfv_decrypt_scaled s _ mOut
    (vRs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) vRs) e_ks
    (by rw [hp]; congr 1; simp only [mOut, mRs, vRs, m0, map_add, map_sum, map_zsmul,
        Finset.sum_add_distrib, Finset.smul_sum, smul_add, Nat.cast_one, one_zsmul]; abel)
    (abs_add_swap_le (abs_sum_galois_le (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u))))
    (abs_add_swap_le (abs_sum_galois_le hv)) he hdec'
  have hm_cast : castPoly (q := t) mOut = (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) +
      galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) := by
    simp only [mOut, mRs, m0, map_add, map_sum, mapPoly_galoisAutomorph, BFV.castPoly_plainLift]
  rw [hdec_eq, hm_cast, map_add, Pi.add_apply, Pi.add_apply, batchEquiv_galois_swap,
    batchEquiv_rowSum_poly, batchEquiv_rowSum_poly]
  simp only [RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, Fin.rev, add_comm]

/-- BGV `rowSum` decrypts in every slot `(row, col)` to the row sum `∑ c, u row c` under `hdec`. -/
theorem bgv_batchEquiv_decrypt_rowSum
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r)
        (fun j => (t : ℤ) • e_rot r j))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (2 ^ (m - 1) * B_v +
        (2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BGV.decrypt t s (rowSum b ℓ rotPow2 ct)) row col =
      ∑ c : Fin (2 ^ m / 2), u row c := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := rowSum_phase_and_noise_le b ℓ t B_ksk hq s rotPow2 e_rot hrot he_rot
    ct v hph
  have hdec_eq := bgv_decrypt_scaled s _ _ e_ks hp (abs_sum_galois_le hv) he hdec
  have hm_cast : castPoly (q := t)
      (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v) =
      ∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u) := by
    simp only [map_sum, mapPoly_galoisAutomorph, hmu]
  rw [hdec_eq, hm_cast, batchEquiv_rowSum_poly]
  simp only [RingEquiv.apply_symm_apply]

/-- BGV `totalSum` decrypts in every slot to the full sum `∑ r, ∑ c, u r c` under `hdec`. -/
theorem bgv_batchEquiv_decrypt_totalSum
    (hrot : ∀ r : Fin (m - 1),
      IsKSK b s (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) s) (rotPow2 r)
        (fun j => (t : ℤ) • e_rot r j))
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (t : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BGV.decrypt t s (totalSum b ℓ rotPow2 swapKey ct)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := totalSum_phase_and_noise_le b ℓ t B_ksk hq s rotPow2 e_rot hrot he_rot
    swapKey e_swap hswap he_swap ct v hph
  have hdec' : 2 * (2 * (2 ^ (m - 1) * B_v) +
      (2 * 2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q := by
    simpa only [← mul_assoc, mul_pow_sub_one (by omega : m ≠ 0) 2] using hdec
  let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
  have hdec_eq := bgv_decrypt_scaled s _ _ e_ks hp (abs_add_swap_le (abs_sum_galois_le hv)) he hdec'
  have hm_cast : castPoly (q := t)
      (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs) =
      (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) +
      galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) := by
    simp only [rs, map_add, map_sum, mapPoly_galoisAutomorph, hmu]
  rw [hdec_eq, hm_cast, map_add, Pi.add_apply, Pi.add_apply, batchEquiv_galois_swap,
    batchEquiv_rowSum_poly, batchEquiv_rowSum_poly]
  simp only [RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, Fin.rev, add_comm]

end SumDecrypt

section LinearDecrypt

variable {m t q b ℓ n₁ n₂ B_ksk B_d B_v : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
  (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
  (s : Negacyclic (ZMod q) (2 ^ m))
  (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
  (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
  (he_baby : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
  (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
  (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
  (he_giant : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
include hn hq he_baby he_giant

/-- BFV `bsgsDiag` decrypts in every slot `(row, col)` to `(M row).mulVec (u row) col` when
`n₂ * n₁ = 2 ^ m / 2` and `diagPt i j` lifts `diagPoly hm ζ hprim n₁ i.val j.val M` with
`ℓ_∞` norm at most `B_d`. -/
theorem bfv_batchEquiv_decrypt_bsgsDiag
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BFV.decrypt t s (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := bsgsDiag_phase_and_noise_le b ℓ n₁ n₂ 1 B_ksk B_d hq s babyKeys e_baby
    (fun j hj => by simpa using hbaby j hj) he_baby giantKeys e_giant
    (fun i hi => by simpa using hgiant i hi) he_giant diagPt hdiag_bd ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  have hdec_eq := bfv_decrypt_scaled s _ (bsgsPoly diagPt m0) (bsgsPoly diagPt v) e_ks
    (by rw [hp]; congr 1; rw [bsgsPoly_add, bsgsPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc])
    (abs_bsgsPoly_le hdiag_bd (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
    (abs_bsgsPoly_le hdiag_bd hv) he hdec
  rw [hdec_eq, castPoly_bsgsPoly, BFV.castPoly_plainLift,
    show (fun i j => castPoly (q := t) (diagPt i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val M from
      funext fun i => funext fun j => hdiag_mod i j,
    batchEquiv_bsgsPoly hm ζ hprim hn]
  simp only [RingEquiv.apply_symm_apply]

/-- BGV `bsgsDiag` decrypts in every slot `(row, col)` to `(M row).mulVec (u row) col` when
`n₂ * n₁ = 2 ^ m / 2` and `diagPt i j` lifts `diagPoly hm ζ hprim n₁ i.val j.val M` with
`ℓ_∞` norm at most `B_d`. -/
theorem bgv_batchEquiv_decrypt_bsgsDiag
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim
        (BGV.decrypt t s (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)) row col =
      (M row).mulVec (u row) col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := bsgsDiag_phase_and_noise_le b ℓ n₁ n₂ t B_ksk B_d hq s babyKeys e_baby
    hbaby he_baby giantKeys e_giant hgiant he_giant diagPt hdiag_bd ct v hph
  have hdec_eq := bgv_decrypt_scaled s _ _ e_ks hp (abs_bsgsPoly_le hdiag_bd hv) he hdec
  rw [hdec_eq, castPoly_bsgsPoly, hmu,
    show (fun i j => castPoly (q := t) (diagPt i j)) =
      fun i j => diagPoly hm ζ hprim n₁ i.val j.val M from
      funext fun i => funext fun j => hdiag_mod i j,
    batchEquiv_bsgsPoly hm ζ hprim hn]
  simp only [RingEquiv.apply_symm_apply]

/-- BFV `fullLinear` decrypts in every slot `(row, col)` to
`∑ row' : Fin 2, (M row row').mulVec (u row') col` when `n₂ * n₁ = 2 ^ m / 2`. -/
theorem bfv_batchEquiv_decrypt_fullLinear
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j) (e_baby j))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (e_giant i))
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      e_swap)
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
        (q % t) * (2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BFV.decrypt t s
        (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct)) row col =
      ∑ row' : Fin 2, (M row row').mulVec (u row') col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := fullLinear_phase_and_noise_le b ℓ n₁ n₂ 1 B_ksk B_d hq s babyKeys e_baby
    (fun j hj => by simpa using hbaby j hj) he_baby giantKeys e_giant
    (fun i hi => by simpa using hgiant i hi) he_giant swapKey e_swap (by simpa using hswap) he_swap
    diagSame diagCross hSame_bd hCross_bd ct _ hph
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  let sw (p : Negacyclic ℤ (2 ^ m)) :=
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p
  have hdec' : 2 * (t * ((n₂ * n₁ * 2 ^ m * B_d * B_v + n₂ * n₁ * 2 ^ m * B_d * B_v) +
      (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
        (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk)) +
      (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1) + n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q := by
    simpa only [← two_mul] using hdec
  have hdec_eq := bfv_decrypt_scaled s _ (bsgsPoly diagSame m0 + bsgsPoly diagCross (sw m0))
    (bsgsPoly diagSame v + bsgsPoly diagCross (sw v)) e_ks
    (by rw [hp]; congr 1; simp only [sw, m0, map_add, map_zsmul, bsgsPoly_add, bsgsPoly_zsmul,
        smul_add, Nat.cast_one, one_zsmul]; abel)
    (abs_add_nat_bound
      (abs_bsgsPoly_le hSame_bd (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))
      (abs_bsgsPoly_le hCross_bd (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
        (coprime_odd_two_pow (odd_two_mul_two_pow_sub_one m))
        (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)))))
    (abs_add_nat_bound (abs_bsgsPoly_le hSame_bd hv)
      (abs_bsgsPoly_le hCross_bd (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
        (coprime_odd_two_pow (odd_two_mul_two_pow_sub_one m)) hv))) he hdec'
  rw [hdec_eq]
  exact batchEquiv_fullLinear_poly hm ζ hprim hn M diagSame diagCross hSame_mod hCross_mod
    m0 u (BFV.castPoly_plainLift _) row col

/-- BGV `fullLinear` decrypts in every slot `(row, col)` to
`∑ row' : Fin 2, (M row row').mulVec (u row') col` when `n₂ * n₁ = 2 ^ m / 2`. -/
theorem bgv_batchEquiv_decrypt_fullLinear
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (hgiant : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (t : ℤ) • e_swap j))
    (he_swap : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (M : Fin 2 → Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j,
      castPoly (q := t) (diagSame i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r))
    (hCross_mod : ∀ i j,
      castPoly (q := t) (diagCross i j) = diagPoly hm ζ hprim n₁ i.val j.val (fun r => M r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ i : Fin (2 ^ m), |v.coeffs i| ≤ B_v)
    (hdec : 2 * (2 * (n₂ * n₁ * 2 ^ m * B_d * B_v) +
        (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
          (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    batchEquiv hm ζ hprim (BGV.decrypt t s
        (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct)) row col =
      ∑ row' : Fin 2, (M row row').mulVec (u row') col := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_ks, hp, he⟩ := fullLinear_phase_and_noise_le b ℓ n₁ n₂ t B_ksk B_d hq s babyKeys e_baby
    hbaby he_baby giantKeys e_giant hgiant he_giant swapKey e_swap hswap he_swap diagSame diagCross
    hSame_bd hCross_bd ct v hph
  have hdec' : 2 * ((n₂ * n₁ * 2 ^ m * B_d * B_v + n₂ * n₁ * 2 ^ m * B_d * B_v) +
      (2 * bsgsKsFactor (2 ^ m) n₁ n₂ B_d + n₂ * n₁ * 2 ^ m * B_d) *
        (ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk) * t) < q := by
    simpa only [← two_mul] using hdec
  have hdec_eq := bgv_decrypt_scaled s _ _ e_ks hp
    (abs_add_nat_bound (abs_bsgsPoly_le hSame_bd hv)
      (abs_bsgsPoly_le hCross_bd (abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
        (coprime_odd_two_pow (odd_two_mul_two_pow_sub_one m)) hv))) he hdec'
  rw [hdec_eq]
  exact batchEquiv_fullLinear_poly hm ζ hprim hn M diagSame diagCross hSame_mod hCross_mod
    v u hmu row col

end LinearDecrypt

/-! ### Independent Boundary Witnesses -/

-- Independent `decide` check of the BSGS diagonal indexing vs `Matrix.mulVec` at `m = 3`
-- (`d = 8, h = 4, n₁ = 2, n₂ = 2`, nontrivial baby and giant steps) over `ZMod 17` on a nonzero
-- non-diagonal slot matrix, without rewriting by `batchEquiv_bsgsPoly`.
private example :
    let M : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
      !![1, 2, 0, 3; 4, 1, 5, 0; 0, 6, 2, 1; 7, 0, 1, 3]
    let v : Fin 4 → ZMod 17 := ![2, 5, 1, 3]
    let bsgs (col : Fin 4) : ZMod 17 :=
      ∑ i : Fin 2, ∑ j : Fin 2,
        let c1 : Fin 4 := ⟨(col.val + i.val * 2) % 4, by omega⟩
        let sh := 4 - (i.val * 2) % 4
        M ⟨(c1.val + sh) % 4, by omega⟩ ⟨(c1.val + j.val) % 4, by omega⟩ *
          v ⟨(col.val + (i.val * 2 + j.val)) % 4, by omega⟩
    (∀ col : Fin 4, bsgs col = M.mulVec v col) ∧ M.mulVec v 0 = 4 := by
  decide

-- Independent `decide` check of `m = 2` (`d = 4, h = 2`), `t = 17, q = 257, b = 3, ℓ = 3`, BGV
-- `rowSum` and `totalSum` with nonzero secret `s = 1`, nonzero ciphertext mask `1`, nonzero KSK
-- masks `1`, and constant plaintext `a = 2` (row sum `4`, total sum `8`).
private example :
    let q := 257
    let t := 17
    let d := 4
    let s : Negacyclic (ZMod q) d := 1
    let a : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun i => if i.val = 0 then 2 else 0
    let ct : Ciphertext d q := ⟨1, castPoly (BFV.plainLift a) + s⟩
    let ksk5 : KeySwitchKey d q 3 := ⟨fun j =>
      ⟨1, (2 ^ (j.val * 3) : ZMod q) • galoisAutomorph 5 (Odd.pow (n := 1) odd_five) s + s⟩⟩
    let ksk7 : KeySwitchKey d q 3 := ⟨fun j =>
      ⟨1, (2 ^ (j.val * 3) : ZMod q) • galoisAutomorph 7 (odd_two_mul_two_pow_sub_one 2) s + s⟩⟩
    BGV.decrypt t s (rowSum (m := 2) 3 3 (fun _ => ksk5) ct) =
      Negacyclic.ofCoeffs (fun i => if i.val = 0 then 4 else 0) ∧
    BGV.decrypt t s (totalSum (m := 2) 3 3 (fun _ => ksk5) ksk7 ct) =
      Negacyclic.ofCoeffs (fun i => if i.val = 0 then 8 else 0) := by
  decide

-- Positive multi-step witness for `rowSumImpl` and `totalSumImpl` at `m = 3` (`d = 8, h = 4`,
-- `m - 1 = 2` doubling steps with nontrivial modular reduction `Nat.powMod 5 2 16 = 9` and
-- non-constant plaintext `a = 2 + 3 * X + X ^ 4` yielding distinct row sums `8 + 4 * X ^ 4` before
-- the row-swap step cancels `4 * X ^ 4` to `16`).
private example :
    let q := 257
    let t := 17
    let d := 8
    let s : Negacyclic (ZMod q) d := 1
    let a : Negacyclic (ZMod t) d :=
      Negacyclic.ofCoeffs fun i =>
        if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 4 then 1 else 0
    let ct : Ciphertext d q := ⟨1, castPoly (BFV.plainLift a) + s⟩
    let ksk (r : Fin 2) : KeySwitchKey d q 3 := ⟨fun j =>
      let k := Nat.powMod 5 (2 ^ r.val) 16
      ⟨1, (2 ^ (j.val * 3) : ZMod q) • galoisAutomorph k (odd_powMod_five 3 (2 ^ r.val)) s + s⟩⟩
    let swapKsk : KeySwitchKey d q 3 := ⟨fun j =>
      ⟨1, (2 ^ (j.val * 3) : ZMod q) • galoisAutomorph 15 (odd_two_mul_two_pow_sub_one 3) s + s⟩⟩
    Nat.powMod 5 (2 ^ 1) (2 * 2 ^ 3) = 9 ∧
    BGV.decrypt t s (rowSumImpl (m := 3) 3 3 ksk ct) =
      Negacyclic.ofCoeffs (fun i => if i.val = 0 then 8 else if i.val = 4 then 4 else 0) ∧
    BGV.decrypt t s (totalSumImpl (m := 3) 3 3 ksk swapKsk ct) =
      Negacyclic.ofCoeffs (fun i => if i.val = 0 then 16 else 0) := by
  decide

-- Negative / boundary witness: reducing `5 ^ (2 ^ r)` modulo `2 ^ m` instead of `2 * 2 ^ m`
-- alters `τ_{5 ^ 2}` on `X ∈ Negacyclic (ZMod 17) 8` (`X ^ 1 = X` vs `X ^ 9 = -X`), and at the
-- `m = 0` boundary `rowSumImpl` runs `0` steps while `totalSumImpl` adds the `τ_1` key switch.
private example :
    galoisAutomorph (Nat.powMod 5 (2 ^ 1) (2 ^ 3)) ⟨0, by decide⟩
        (Negacyclic.negacyclicX : Negacyclic (ZMod 17) (2 ^ 3)) ≠
      galoisAutomorph (5 ^ (2 ^ 1)) (Odd.pow odd_five)
        (Negacyclic.negacyclicX : Negacyclic (ZMod 17) (2 ^ 3)) ∧
    let ct0 : Ciphertext (2 ^ 0) 17 := ⟨0, 3⟩
    let swap0 : KeySwitchKey (2 ^ 0) 17 1 := ⟨fun _ => ⟨0, 0⟩⟩
    (rowSumImpl (m := 0) 4 1 Fin.elim0 ct0).body = ct0.body ∧
    (totalSumImpl (m := 0) 4 1 Fin.elim0 swap0 ct0).body ≠ ct0.body := by
  decide

-- Negative / boundary witness: when `n₂ * n₁ ≠ h` (`h = 4, n₁ = 1, n₂ = 2`), the BSGS diagonal
-- sum omits diagonals `2` and `3` and disagrees with `Matrix.mulVec`.
private example :
    let M : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
      !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    let v : Fin 4 → ZMod 17 := ![0, 0, 1, 0]
    (∑ i : Fin 2, ∑ j : Fin 1,
      M 0 ⟨(0 + (i.val * 1 + j.val)) % 4, by omega⟩ *
        v ⟨(0 + (i.val * 1 + j.val)) % 4, by omega⟩) ≠ M.mulVec v 0 := by
  decide

-- Numeric `decide` checks of the BFV and BGV `bsgsDiag`, `totalSum`, and `fullLinear` noise-budget
-- guards at `m = 3` (`d = 8, h = 4, n₁ = 2, n₂ = 2`, nontrivial baby and giant steps), `t = 17`,
-- `q = 2 ^ 24`, `b = 4, ℓ = 6`, nonzero `B_ksk = 1, B_d = 8` (with `B_v = 2`, and `B_v = 25` for
-- noisy fresh BGV `fullLinear`).
private example :
    2 ^ 24 ≤ 2 ^ (6 * 4) ∧
    2 * (2 * 2 * 2 ^ 3 * 8 * 2 +
      bsgsKsFactor (2 ^ 3) 2 2 8 * (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1) * 17) < 2 ^ 24 ∧
    2 * (2 ^ 3 * 2 + (2 ^ 3 - 1) * (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1) * 17) < 2 ^ 24 ∧
    2 * (17 * (2 * 2 * 2 ^ 3 * 8 * 2 +
      bsgsKsFactor (2 ^ 3) 2 2 8 * (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1)) +
      (2 ^ 24 % 17) * (2 * 2 * 2 ^ 3 * 8 * (17 - 1))) < 2 ^ 24 ∧
    2 * (17 * (2 ^ 3 * 2 + (2 ^ 3 - 1) * (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1)) +
      (2 ^ 24 % 17) * (2 ^ 3 * (17 - 1))) < 2 ^ 24 ∧
    2 * (2 * (2 * 2 * 2 ^ 3 * 8 * 25) +
      (2 * bsgsKsFactor (2 ^ 3) 2 2 8 + 2 * 2 * 2 ^ 3 * 8) *
        (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1) * 17) < 2 ^ 24 ∧
    2 * (17 * (2 * (2 * 2 * 2 ^ 3 * 8 * 2) +
      (2 * bsgsKsFactor (2 ^ 3) 2 2 8 + 2 * 2 * 2 ^ 3 * 8) *
        (6 * 2 ^ 3 * (2 ^ 4 - 1) * 1)) +
      (2 ^ 24 % 17) * (2 * (2 * 2 * 2 ^ 3 * 8 * (17 - 1)))) < 2 ^ 24 := by
  unfold bsgsKsFactor
  decide

end Cslib.Crypto.RLWE.SlotBatching
