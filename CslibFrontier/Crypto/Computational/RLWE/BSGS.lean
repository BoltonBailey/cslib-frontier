/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Init

/-!
# Shared Baby-Step / Giant-Step Diagonal Transforms for RLWE Ciphertexts

Scheme-agnostic baby-step / giant-step (BSGS) homomorphic diagonal transforms over power-of-two
RLWE ciphertexts `Ciphertext (2 ^ m) q` and negacyclic plaintexts `Negacyclic R (2 ^ m)`, shared
by CRT slot batching (`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` for
BFV/BGV) and packed CKKS linear transforms
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/BSGSLinear.lean`) (background:
[GentryHaleviSmart2012], [GentryHaleviSmart2012b]):

1. **Rotation step (`rotStep`)**: applies `automorphKeySwitch` with `Nat.powMod`-reduced Galois
   exponent `Nat.powMod 5 r (2 * 2 ^ m)` when `r ≠ 0`, and returns `ct` unchanged without key
   switching when `r = 0` (`rotStep_zero`, `rotStep_of_ne_zero`).
2. **Homomorphic and plaintext BSGS diagonal actions (`bsgsDiag`, `bsgsPoly`)**: factors `n₂ * n₁`
   diagonals into `n₁` baby steps `τ_{5 ^ j}` and `n₂` giant steps `τ_{5 ^ (i * n₁)}`, together
   with the nonzero-index indicator sum `sum_ite_val_eq_zero` used in both BFV/BGV and CKKS noise
   bounds.

## Scope

* All definitions are scheme-agnostic algebraic specifications over `Ciphertext (2 ^ m) q` and
  `Negacyclic R (2 ^ m)`; scheme-specific decoding, CRT slot equivalences (`batchEquiv`), and
  complex canonical-embedding bounds (`canonicalEmbed`) live in
  `CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear` and
  `CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear`.
* `rotStep` reduces Galois exponents via `Nat.powMod 5 r (2 * 2 ^ m)` and skips key switching at
  `r = 0`. Correctness of `bsgsDiag` requires at most `n₁ - 1` distinct nonzero-shift baby-step
  keys and `n₂ - 1` distinct nonzero-shift giant-step keys (matching
  `SlotBatching.bsgsDiag_phase_and_noise_le` and `CKKS.bsgsDiag_phase_and_error_le`; the array
  entries at index `0` are passed to `rotStep` and ignored by its `r = 0` branch), though the
  unmemoized `let baby` lambda and split `⟨∑ ... .mask, ∑ ... .body⟩` sums recompute under direct
  evaluation; no asymptotic runtime claim or compiled benchmark certificate is made.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rotStep`: rotate a ciphertext by `τ_{5 ^ r}` (skipping key switching at
  `r = 0` and reducing the exponent via `Nat.powMod`).
* `Cslib.Crypto.RLWE.bsgsDiag`: scheme-agnostic baby-step / giant-step homomorphic diagonal
  transform with `n₁` baby steps and `n₂` giant steps.
* `Cslib.Crypto.RLWE.bsgsPoly`: plaintext BSGS diagonal polynomial action over a commutative ring.

## Main results

* `Cslib.Crypto.RLWE.rotStep_of_ne_zero`: equivalence of `rotStep` at `r ≠ 0` with unreduced
  `automorphKeySwitch` at exponent `5 ^ r`.
* `Cslib.Crypto.RLWE.mapPoly_bsgsPoly`: ring-homomorphism commutation of `mapPoly` with `bsgsPoly`.
* `Cslib.Crypto.RLWE.bsgsPoly_eq_nested`: nested baby-step / giant-step factorization of
  `bsgsPoly` at canonical `5 ^ r` exponents.
* `Cslib.Crypto.RLWE.sum_ite_val_eq_zero`: indicator sum over nonzero indices of `Fin n`.

## References

Background references only.

* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS vol. 7237,
  pp. 465--482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS vol. 7417,
  pp. 850--867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-- Rotate `ct` by `τ_{5 ^ r}`, returning `ct` unchanged (without key switching) when `r = 0` and
reducing the Galois exponent modulo `2 * 2 ^ m` via `Nat.powMod`. -/
@[expose] def rotStep {m q : ℕ} (b ℓ r : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if r = 0 then ct
  else automorphKeySwitch b ℓ (Nat.powMod 5 r (2 * 2 ^ m)) (odd_powMod_five m r) ksk ct

/-- `rotStep` at shift `0` returns the ciphertext unchanged without key switching. -/
@[simp] theorem rotStep_zero {m q : ℕ} (b ℓ : ℕ) (ksk : KeySwitchKey (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : rotStep b ℓ 0 ksk ct = ct := rfl

/-- For `r ≠ 0`, `rotStep` agrees with `automorphKeySwitch` at the unreduced exponent `5 ^ r`. -/
theorem rotStep_of_ne_zero {m q : ℕ} (b ℓ : ℕ) {r : ℕ} (hr : r ≠ 0)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    rotStep b ℓ r ksk ct = automorphKeySwitch b ℓ (5 ^ r) (Odd.pow odd_five) ksk ct := by
  simp only [rotStep, hr, ↓reduceIte, automorphKeySwitch, Ciphertext.mapAut,
    galoisAutomorph_powMod_five]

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
τ_{5 ^ (i * n₁ + j)}(p)` over a commutative ring `R`, reducing exponents modulo `2 * 2 ^ m` via
`Nat.powMod`. -/
@[expose] def bsgsPoly {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p : Negacyclic R (2 ^ m)) :
    Negacyclic R (2 ^ m) :=
  ∑ i : Fin n₂, ∑ j : Fin n₁,
    galoisAutomorph (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
        (odd_powMod_five m (i.val * n₁)) (d i j) *
      galoisAutomorph (Nat.powMod 5 (i.val * n₁ + j.val) (2 * 2 ^ m))
        (odd_powMod_five m (i.val * n₁ + j.val)) p

/-- Ring-homomorphism map `mapPoly φ` commutes with `bsgsPoly`. -/
theorem mapPoly_bsgsPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n₁ n₂ : ℕ} (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m))
    (p : Negacyclic R (2 ^ m)) :
    mapPoly φ (bsgsPoly d p) = bsgsPoly (fun i j => mapPoly φ (d i j)) (mapPoly φ p) := by
  simp only [bsgsPoly, map_sum, map_mul, mapPoly_galoisAutomorph]

/-- Nested baby-step / giant-step factorization of `bsgsPoly` at canonical `5 ^ r` exponents. -/
theorem bsgsPoly_eq_nested {R : Type*} [CommRing R] {m n₁ n₂ : ℕ}
    (d : Fin n₂ → Fin n₁ → Negacyclic R (2 ^ m)) (p : Negacyclic R (2 ^ m)) :
    bsgsPoly d p = ∑ i : Fin n₂, galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five)
      (∑ j : Fin n₁, d i j * galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) p) := by
  simp only [bsgsPoly, galoisAutomorph_powMod_five, map_sum, map_mul,
    galoisAutomorph_comp, ← pow_add]

/-- Summing a constant `c` over nonzero indices of `Fin n` equals `(n - 1) • c`. -/
theorem sum_ite_val_eq_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (c : M) :
    ∑ i : Fin n, (if i.val = 0 then (0 : M) else c) = (n - 1) • c := by
  cases n with
  | zero => simp
  | succ k => simp [Fin.sum_univ_succ]

end Cslib.Crypto.RLWE
