/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.TFHE

import CslibFrontier.Foundations.Data.Fin.FoldSum
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smaller-Key Automorphic Blind Rotation and General-Secret PBS

Formalizes two-automorphism-key (`τ_5`, `τ_{2d - 1}`) blind rotation and programmable
bootstrapping (PBS) over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, `d = 2 ^ m`, `h = d / 2`) for
arbitrary integer LWE secrets `s_in : Fin n → ℤ` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [LyubashevskyPeikertRegev2010]):

1. **Key bundle and coset-walk blind rotation** (`AutBootKey`, `IsAutBootKey`, `countOdd`,
   `autBRNoiseBound`, `autBlindRotate`, `phase_autBlindRotate`): uses `n` RGSW ciphertexts
   (`bk i` encrypting `X^{(s_in i : ZMod (2 * d)).val}`) and just `2` RLWE automorphism
   key-switching keys (`ak5` for `τ_5`, `akNeg` for `τ_{2d - 1}`) via the generator decomposition
   `(ZMod (2 * 2 ^ m))ˣ ≅ ⟨5⟩ × ⟨-1⟩` (`zmod_twoMulPow_units_gen`). Walking the negative and
   positive cosets multiplies `tv` by `X^{-(b - ∑ i, a i * s_in i)}` with purely additive noise
   bounded by `autBRNoiseBound`.
2. **Odd-mask modulus switching** (`roundOdd`, `lweModSwitchOdd`,
   `lweModSwitchOdd_mask_zero_or_odd`, `phase_lweModSwitchOdd_error_le`): keeps zero mask
   entries at `0` and maps nonzero mask entries to the nearest odd residue via integer floor
   division (error `≤ 1` per coordinate for arbitrary integer secrets `s_in : Fin n → ℤ`),
   switching the body via `ZMod.modulusSwitch`.
3. **End-to-end automorphic PBS** (`autPBS`, `autPBSNoiseBound`, `phase_autPBS`, `autPBS_correct`,
   `autPBS_decode_correct`): composes `lweModSwitchOdd`, `autBlindRotate`, `sampleExtract`, and
   `lweKeySwitch` into an output LWE ciphertext of `f m` with input-independent worst-case noise
   `autPBSNoiseBound` and exact `ZMod.modulusSwitch p` decoding under the noise budget.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds for two-automorphism-key (`τ_5`, `τ_{-1}`) automorphic blind rotation over
`Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`) with arbitrary integer LWE secrets `s_in : Fin n → ℤ` and
odd-mask modulus switching. Windowing (`w > 1` generator keys `τ_{5^w}`), skipping empty trailing
or leading rotations, sub-Gaussian noise tails, and computational security reductions are out of
scope. Unlike `CslibFrontier.Crypto.Computational.RLWE.TFHE` (binary-secret CMux blind rotation
using `n` binary RGSW keys), this module supports arbitrary integer secrets with `n` monomial RGSW
keys and two automorphism keys.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.AutBootKey`, `Cslib.Crypto.RLWE.TFHE.IsAutBootKey`: smaller-key
  automorphic bootstrapping key bundle (`n` monomial RGSW keys plus `ak5`, `akNeg`) and its
  validity predicate.
* `Cslib.Crypto.RLWE.TFHE.countOdd`, `Cslib.Crypto.RLWE.TFHE.autBRNoiseBound`,
  `Cslib.Crypto.RLWE.TFHE.autBlindRotate`, `Cslib.Crypto.RLWE.TFHE.autBlindRotateImpl`:
  active-bucket count, additive blind-rotation noise bound, coset-walk blind rotation, and its
  materialized `Vector`-backed compiler implementation.
* `Cslib.Crypto.RLWE.TFHE.roundOdd`, `Cslib.Crypto.RLWE.TFHE.lweModSwitchOdd`: odd-residue
  rounding and scalar LWE odd-mask modulus switching.
* `Cslib.Crypto.RLWE.TFHE.autPBS`, `Cslib.Crypto.RLWE.TFHE.autPBSNoiseBound`: end-to-end
  automorphic programmable bootstrapping and its input-independent worst-case noise bound.
* `Cslib.Crypto.RLWE.TFHE.countEq`, `Cslib.Crypto.RLWE.TFHE.bucketSum`,
  `Cslib.Crypto.RLWE.TFHE.mulBucket`: bucket cardinality, weighted sum, and RGSW bucket
  accumulation helper.
* `Cslib.Crypto.RLWE.TFHE.polyToVec`, `Cslib.Crypto.RLWE.TFHE.vecToPoly`,
  `Cslib.Crypto.RLWE.TFHE.vecToCt`, `Cslib.Crypto.RLWE.TFHE.negacyclicMulVec`,
  `Cslib.Crypto.RLWE.TFHE.galoisAutomorphVec`, `Cslib.Crypto.RLWE.TFHE.kskToVec`,
  `Cslib.Crypto.RLWE.TFHE.automorphKeySwitchVec`, `Cslib.Crypto.RLWE.TFHE.mulBucketVec`:
  shared materialized `Vector`-backed helpers for automorphic blind rotation implementations.

## Main results

* `Cslib.Crypto.RLWE.TFHE.autBlindRotate_eq_autBlindRotateImpl`: `@[csimp]` compiler replacement
  eliminating exponential closure nesting across coset-walk steps.
* `Cslib.Crypto.RLWE.TFHE.phase_autBlindRotate`: coset-walk blind-rotation phase identity and
  purely additive noise bound `≤ autBRNoiseBound ... (countOdd a)`.
* `Cslib.Crypto.RLWE.TFHE.lweModSwitchOdd_mask_zero_or_odd`,
  `Cslib.Crypto.RLWE.TFHE.phase_lweModSwitchOdd_error_le`: parity invariant and rounding error
  bound `≤ 1 / 2 + ∑ i, |(s_in i : ℚ)|` for `lweModSwitchOdd`.
* `Cslib.Crypto.RLWE.TFHE.phase_autPBS`, `Cslib.Crypto.RLWE.TFHE.autPBS_correct`,
  `Cslib.Crypto.RLWE.TFHE.autPBS_decode_correct`: raw phase identity, LUT evaluation correctness
  with input-independent noise `≤ autPBSNoiseBound`, and rounded `ZMod.modulusSwitch p` decoding.
* `Cslib.Crypto.RLWE.TFHE.negTarget_inj`, `Cslib.Crypto.RLWE.TFHE.posTarget_inj`,
  `Cslib.Crypto.RLWE.TFHE.negTarget_ne_posTarget`, `Cslib.Crypto.RLWE.TFHE.sum_coset_buckets`,
  `Cslib.Crypto.RLWE.TFHE.sum_countEq_cosets`, `Cslib.Crypto.RLWE.TFHE.phase_mulBucket`,
  `Cslib.Crypto.RLWE.TFHE.phase_automorphStep`,
  `Cslib.Crypto.RLWE.TFHE.galoisAutomorph_five_pow_halfDim`,
  `Cslib.Crypto.RLWE.TFHE.galoisAutomorph_conj_invol`: reusable coset-disjointness,
  bucket-multiplication, automorphism-involution, and key-switch step lemmas.
* `Cslib.Crypto.RLWE.TFHE.vecToPoly_polyToVec`, `Cslib.Crypto.RLWE.TFHE.vecToPoly_replicate_zero`,
  `Cslib.Crypto.RLWE.TFHE.vecToPoly_negacyclicMulVec`,
  `Cslib.Crypto.RLWE.TFHE.vecToPoly_galoisAutomorphVec`,
  `Cslib.Crypto.RLWE.TFHE.vecToCt_automorphKeySwitchVec`,
  `Cslib.Crypto.RLWE.TFHE.vecToCt_mulBucketVec`: correctness lemmas relating the shared
  `Vector`-backed helpers to their polynomial specifications.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Key Bundle and Helpers -/

/-- Automorphic bootstrapping key bundle over `Negacyclic (ZMod q) (2 ^ m)`: `n` monomial RGSW
keys plus two RLWE automorphism key-switching keys (`ak5` for `τ_5`, `akNeg` for `τ_{2d - 1}`). -/
@[ext]
structure AutBootKey (m q ℓ_g ℓ_ak n : ℕ) where
  /-- Monomial RGSW bootstrapping ciphertexts encrypting `X^{(s_in i : ZMod (2 * 2^m)).val}`. -/
  bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g
  /-- RLWE automorphism key-switching key for `τ_5`. -/
  ak5 : KeySwitchKey (2 ^ m) q ℓ_ak
  /-- RLWE automorphism key-switching key for `τ_{2 * 2^m - 1}`. -/
  akNeg : KeySwitchKey (2 ^ m) q ℓ_ak

/-- Validity predicate for `AutBootKey` under RLWE secret `S` and arbitrary integer LWE secret
`s_in : Fin n → ℤ`. -/
@[expose] def IsAutBootKey {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ i : Fin n,
    IsRGSW b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) (abk.bk i) (e₀ i) (e₁ i)) ∧
  IsKSK b_ak S (galoisAutomorph 5 odd_five S) abk.ak5 e₅ ∧
  IsKSK b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
    abk.akNeg e_neg

/-- Number of mask entries with odd canonical residue in `ZMod (2 * 2 ^ m)`. -/
@[expose] def countOdd {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => Odd (a i).val).card

/-- Purely additive worst-case `ℓ_∞` noise bound for `autBlindRotate` when `c_odd` odd mask
entries are multiplied in across both cosets. -/
@[expose] def autBRNoiseBound (m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak c_odd : ℕ) : ℕ :=
  c_odd * (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1) * B_rgsw) +
    (2 ^ m + 1) * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1) * B_ak)

/-- Input-independent worst-case `ℓ_∞` noise bound for `autPBS`. -/
@[expose] def autPBSNoiseBound (m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  autBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n +
    2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

/-- Number of indices `i : Fin n` satisfying `a i = target`. -/
@[expose] def countEq {α : Type*} [DecidableEq α] {n : ℕ} (a : Fin n → α) (target : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i = target).card

/-- Sum of secret entries `s_in i` (cast to `ZMod (2 * 2 ^ m)`) over indices with `a i = target`. -/
@[expose] def bucketSum {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m)) (s_in : Fin n → ℤ)
    (target : ZMod (2 * 2 ^ m)) : ZMod (2 * 2 ^ m) :=
  ∑ i : Fin n, if a i = target then (s_in i : ZMod (2 * 2 ^ m)) else 0

/-- Accumulate RGSW external products for all indices `i` with `a i = target` onto `acc`. -/
@[expose] def mulBucket {m q ℓ_g n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ZMod (2 * 2 ^ m))
    (acc : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  Fin.foldl n
    (fun c i => if a i = target then rgswExternalProduct b_g ℓ_g (bk i) c else c)
    acc

private def negCosetWalk {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let h := 2 ^ m / 2
  let acc₀ : Ciphertext (2 ^ m) q :=
    ⟨0, galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv⟩
  Fin.foldl h
    (fun acc r =>
      let target := -((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))
      automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5 (mulBucket b_g abk.bk a target acc))
    acc₀

private def posCosetWalk {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m))
    (acc₀ : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let h := 2 ^ m / 2
  Fin.foldl h
    (fun acc r =>
      let target := (5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val)
      mulBucket b_g abk.bk a target (automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5 acc))
    acc₀

/-- Two-automorphism-key coset-walk blind rotation over `Negacyclic (ZMod q) (2 ^ m)` for
arbitrary integer LWE secrets `s_in : Fin n → ℤ`. -/
def autBlindRotate {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let acc₁ := negCosetWalk b_g b_ak abk a tv
  let acc₂ := automorphKeySwitch b_ak ℓ_ak (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
    abk.akNeg acc₁
  let acc₃ := posCosetWalk b_g b_ak abk a acc₂
  acc₃.mulConst (negacyclicMonomial (2 * 2 ^ m - b.val))

/-! ### 1b. Materialized `Vector`-Backed Implementation of `autBlindRotate` -/

/-- Materialize a `Negacyclic` polynomial into a coefficient `Vector`. -/
def polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) : Vector R d :=
  Vector.ofFn p.coeffs

/-- Reconstruct a `Negacyclic` polynomial from a coefficient `Vector`. -/
def vecToPoly {R : Type*} {d : ℕ} (v : Vector R d) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun i => v[i.val]

/-- Round-trip identity `vecToPoly (polyToVec p) = p`. -/
theorem vecToPoly_polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) :
    vecToPoly (polyToVec p) = p := by
  ext i
  simp only [vecToPoly, polyToVec, Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn]

/-- Reconstructing a zero-replicated `Vector` yields the zero polynomial. -/
theorem vecToPoly_replicate_zero {R : Type*} [Zero R] {d : ℕ} :
    vecToPoly (Vector.replicate d (0 : R)) = 0 := by
  ext i
  simp only [vecToPoly, Vector.getElem_replicate, Negacyclic.coeffs_ofCoeffs,
    Negacyclic.coeffs_zero, Pi.zero_apply]

private def ctToVec {d q : ℕ} (ct : Ciphertext d q) :
    Vector (ZMod q) d × Vector (ZMod q) d :=
  (polyToVec ct.mask, polyToVec ct.body)

/-- Reconstruct an RLWE ciphertext from a pair of coefficient `Vector`s. -/
@[expose] def vecToCt {d q : ℕ} (v : Vector (ZMod q) d × Vector (ZMod q) d) : Ciphertext d q :=
  ⟨vecToPoly v.1, vecToPoly v.2⟩

private def vecAdd {d q : ℕ} (a b : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Vector.ofFn fun i : Fin d => a[i.val] + b[i.val]

private def vecSub {d q : ℕ} (a b : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Vector.ofFn fun i : Fin d => a[i.val] - b[i.val]

private def vecNeg {d q : ℕ} (a : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Vector.ofFn fun i : Fin d => -a[i.val]

private theorem vecToPoly_vecAdd {d q : ℕ} (a b : Vector (ZMod q) d) :
    vecToPoly (vecAdd a b) = vecToPoly a + vecToPoly b := by
  ext i
  simp only [vecToPoly, vecAdd, Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn,
    Negacyclic.coeffs_add, Pi.add_apply]

private theorem vecToPoly_vecSub {d q : ℕ} (a b : Vector (ZMod q) d) :
    vecToPoly (vecSub a b) = vecToPoly a - vecToPoly b := by
  ext i
  simp only [vecToPoly, vecSub, Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn,
    Negacyclic.coeffs_sub, Pi.sub_apply]

private theorem vecToPoly_vecNeg {d q : ℕ} (a : Vector (ZMod q) d) :
    vecToPoly (vecNeg a) = -vecToPoly a := by
  ext i
  simp only [vecToPoly, vecNeg, Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn,
    Negacyclic.coeffs_neg, Pi.neg_apply]

/-- Materialized negacyclic polynomial multiplication over `Vector (ZMod q) d`. -/
def negacyclicMulVec {d q : ℕ} (a b : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Vector.ofFn fun i : Fin d =>
    Fin.foldl d (fun acc j =>
      acc + (if h : j.val ≤ i.val then a[i.val - j.val]'(by omega)
        else -a[d + i.val - j.val]'(by omega)) * b[j.val]) 0

/-- `negacyclicMulVec` matches multiplication in `Negacyclic (ZMod q) d`. -/
theorem vecToPoly_negacyclicMulVec {d q : ℕ} (a b : Vector (ZMod q) d) :
    vecToPoly (negacyclicMulVec a b) = vecToPoly a * vecToPoly b := by
  ext i
  simp only [vecToPoly, negacyclicMulVec, Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn,
    Cslib.ForMathlib.Fin.foldl_add, zero_add, Negacyclic.coeffs_mul, negacyclicMul,
    Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]

/-- Materialized Galois automorphism `τ_k` over `Vector (ZMod q) d`. -/
def galoisAutomorphVec {d q : ℕ} (hd : 0 < d) (k : ℕ)
    (a : Vector (ZMod q) d) : Vector (ZMod q) d :=
  Fin.foldl d (fun acc j =>
    let e := j.val * k
    let idx := e % d
    let hidx : idx < d := Nat.mod_lt e hd
    let term := if (e / d) % 2 = 0 then a[j.val] else -a[j.val]
    acc.set idx (acc[idx] + term) hidx) (Vector.replicate d 0)

/-- `galoisAutomorphVec` matches `galoisAutomorph` for odd `k`. -/
theorem vecToPoly_galoisAutomorphVec {d q : ℕ} (hd : 0 < d) (k : ℕ) (hk : Odd k)
    (a : Vector (ZMod q) d) :
    vecToPoly (galoisAutomorphVec hd k a) = galoisAutomorph k hk (vecToPoly a) := by
  have hfold (t : ℕ) (ht : t ≤ d) (i : Fin d) :
      (Fin.foldl t (fun acc (j : Fin t) =>
        let e := j.val * k
        let idx := e % d
        let hidx : idx < d := Nat.mod_lt e hd
        let term := if (e / d) % 2 = 0 then a[j.val]'(by omega) else -a[j.val]'(by omega)
        acc.set idx (acc[idx] + term) hidx) (Vector.replicate d 0))[i.val] =
      ∑ j : Fin t,
        a[j.val]'(by omega) * (negacyclicMonomial (R := ZMod q) (d := d) (j.val * k)).coeffs i := by
    induction t with
    | zero => simp only [Fin.foldl_zero, Vector.getElem_replicate, Fin.sum_univ_zero]
    | succ s ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_last, Fin.val_castSucc]
      rw [Vector.getElem_set]
      by_cases hmod : s * k % d = i.val
      · simp only [hmod, ↓reduceIte, coeffs_negacyclicMonomial]
        rw [ih (by omega)]
        congr 1
        rcases Nat.mod_two_eq_zero_or_one (s * k / d) with h2 | h2
        · simp only [h2, ↓reduceIte, (Nat.even_iff.mpr h2).neg_one_pow, mul_one]
        · simp only [h2, Nat.one_ne_zero, ↓reduceIte, (Nat.odd_iff.mpr h2).neg_one_pow, mul_neg_one]
      · simp only [hmod, ↓reduceIte, coeffs_negacyclicMonomial, mul_zero, add_zero]
        exact ih (by omega)
  ext i
  exact hfold d le_rfl i

private def polyDecompDigitVec {d q : ℕ} (b : ℕ) (a : Vector (ZMod q) d) (j : ℕ) :
    Vector (ZMod q) d :=
  let shift := 2 ^ (j * b)
  let base := 2 ^ b
  Vector.ofFn fun i : Fin d => (((a[i.val].val / shift) % base : ℕ) : ZMod q)

private theorem vecToPoly_polyDecompDigitVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d)
    (j : Fin ℓ) :
    vecToPoly (polyDecompDigitVec b a j.val) = castPoly (polyDecomp b ℓ (vecToPoly a) j) := by
  ext i
  simp only [vecToPoly, polyDecompDigitVec, castPoly, coeffs_mapPoly, coeffs_polyDecomp,
    Negacyclic.coeffs_ofCoeffs, Vector.getElem_ofFn, Int.coe_castRingHom, Int.cast_natCast]

/-- Materialize an RLWE key-switching key as a `Vector` of coefficient-`Vector` pairs. -/
def kskToVec {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) :
    Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ :=
  Vector.ofFn fun j => ctToVec (ksk.entries j)

private def rgswToVec {d q ℓ : ℕ} (C : RGSWCiphertext d q ℓ) :
    Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ ×
      Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ :=
  (Vector.ofFn fun j => ctToVec (C.maskPart j), Vector.ofFn fun j => ctToVec (C.bodyPart j))

private def gadgetDotVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d)
    (ks : Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ) :
    Vector (ZMod q) d × Vector (ZMod q) d :=
  Fin.foldl ℓ (fun acc j =>
    let u := polyDecompDigitVec b a j.val
    let entry := ks[j.val]
    (vecAdd acc.1 (negacyclicMulVec u entry.1), vecAdd acc.2 (negacyclicMulVec u entry.2)))
    (Vector.replicate d 0, Vector.replicate d 0)

private theorem vecToCt_foldl_add {d q n : ℕ}
    (f : Fin n → Vector (ZMod q) d × Vector (ZMod q) d)
    (init : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecToCt (Fin.foldl n (fun acc j => (vecAdd acc.1 (f j).1, vecAdd acc.2 (f j).2)) init) =
      ⟨vecToPoly init.1 + ∑ j : Fin n, vecToPoly (f j).1,
       vecToPoly init.2 + ∑ j : Fin n, vecToPoly (f j).2⟩ := by
  induction n with
  | zero => simp only [Fin.foldl_zero, Fin.sum_univ_zero, add_zero, vecToCt]
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hk := ih (fun j => f j.castSucc)
    simp only [vecToCt, Ciphertext.mk.injEq] at hk ⊢
    rw [vecToPoly_vecAdd, vecToPoly_vecAdd, hk.1, hk.2, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, add_assoc, add_assoc]
    exact ⟨rfl, rfl⟩

private theorem vecToCt_gadgetDotVec {d q ℓ : ℕ} (b : ℕ) (a : Vector (ZMod q) d)
    (f : Fin ℓ → Ciphertext d q) :
    vecToCt (gadgetDotVec b a (Vector.ofFn fun j => ctToVec (f j))) =
      ⟨∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).mask,
       ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (vecToPoly a) j) * (f j).body⟩ := by
  have h := vecToCt_foldl_add
    (fun j : Fin ℓ =>
      let u := polyDecompDigitVec b a j.val
      let entry := (Vector.ofFn fun j => ctToVec (f j))[j.val]
      (negacyclicMulVec u entry.1, negacyclicMulVec u entry.2))
    (Vector.replicate d 0, Vector.replicate d 0)
  simpa only [gadgetDotVec, vecToPoly_replicate_zero, zero_add, Vector.getElem_ofFn, ctToVec,
    vecToPoly_negacyclicMulVec, vecToPoly_polyDecompDigitVec, vecToPoly_polyToVec] using h

private def keySwitchVec {d q ℓ : ℕ} (b : ℕ)
    (ksk : Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) : Vector (ZMod q) d × Vector (ZMod q) d :=
  let s := gadgetDotVec b ct.1 ksk
  (vecNeg s.1, vecSub ct.2 s.2)

private theorem vecToCt_keySwitchVec {d q ℓ : ℕ} (b : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecToCt (keySwitchVec b (kskToVec ksk) ct) = keySwitch b ℓ ksk (vecToCt ct) := by
  have hs := vecToCt_gadgetDotVec b ct.1 ksk.entries
  simp only [vecToCt, Ciphertext.mk.injEq] at hs
  simp only [keySwitchVec, kskToVec, vecToCt, vecToPoly_vecNeg, vecToPoly_vecSub, hs.1, hs.2,
    keySwitch, keySwitchWith]

/-- Materialized automorphism key-switch over `Vector (ZMod q) d` ciphertext pairs. -/
def automorphKeySwitchVec {d q ℓ : ℕ} (hd : 0 < d) (b : ℕ) (k : ℕ)
    (ksk : Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) : Vector (ZMod q) d × Vector (ZMod q) d :=
  keySwitchVec b ksk (galoisAutomorphVec hd k ct.1, galoisAutomorphVec hd k ct.2)

/-- `automorphKeySwitchVec` matches `automorphKeySwitch` for odd `k`. -/
theorem vecToCt_automorphKeySwitchVec {d q ℓ : ℕ} (hd : 0 < d) (b : ℕ)
    (k : ℕ) (hk : Odd k) (ksk : KeySwitchKey d q ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecToCt (automorphKeySwitchVec hd b k (kskToVec ksk) ct) =
      automorphKeySwitch b ℓ k hk ksk (vecToCt ct) := by
  rw [automorphKeySwitchVec, vecToCt_keySwitchVec, automorphKeySwitch]
  congr 1
  simp only [vecToCt, Ciphertext.mapAut, vecToPoly_galoisAutomorphVec hd k hk]

private def rgswExternalProductVec {d q ℓ : ℕ} (b : ℕ)
    (C : Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ ×
      Vector (Vector (ZMod q) d × Vector (ZMod q) d) ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) : Vector (ZMod q) d × Vector (ZMod q) d :=
  let s₀ := gadgetDotVec b ct.1 C.1
  let s₁ := gadgetDotVec b ct.2 C.2
  (vecAdd s₀.1 s₁.1, vecAdd s₀.2 s₁.2)

private theorem vecToCt_rgswExternalProductVec {d q ℓ : ℕ} (b : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct : Vector (ZMod q) d × Vector (ZMod q) d) :
    vecToCt (rgswExternalProductVec b (rgswToVec C) ct) =
      rgswExternalProduct b ℓ C (vecToCt ct) := by
  have hs₀ := vecToCt_gadgetDotVec b ct.1 C.maskPart
  have hs₁ := vecToCt_gadgetDotVec b ct.2 C.bodyPart
  simp only [vecToCt, Ciphertext.mk.injEq] at hs₀ hs₁
  simp only [rgswExternalProductVec, rgswToVec, vecToCt, vecToPoly_vecAdd, hs₀.1, hs₀.2,
    hs₁.1, hs₁.2, rgswExternalProduct_eq]

/-- Materialized RGSW bucket accumulation over `Vector (ZMod q) (2 ^ m)` ciphertext pairs. -/
def mulBucketVec {m q ℓ_g n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (aVec : Vector (ZMod (2 * 2 ^ m)) n) (target : ZMod (2 * 2 ^ m))
    (acc : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  Fin.foldl n
    (fun c i =>
      if aVec[i.val] = target then rgswExternalProductVec b_g (rgswToVec (bk i)) c else c)
    acc

/-- `mulBucketVec` matches `mulBucket`. -/
theorem vecToCt_mulBucketVec {m q ℓ_g n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ZMod (2 * 2 ^ m))
    (acc : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    vecToCt (mulBucketVec b_g bk (Vector.ofFn a) target acc) =
      mulBucket b_g bk a target (vecToCt acc) := by
  induction n with
  | zero => simp only [mulBucketVec, mulBucket, Fin.foldl_zero]
  | succ k ih =>
    rw [mulBucketVec, Fin.foldl_succ_last, mulBucket, Fin.foldl_succ_last]
    have hprev := ih (Fin.init bk) (Fin.init a)
    simp only [mulBucketVec, mulBucket, Vector.getElem_ofFn, Fin.init] at hprev ⊢
    by_cases hm : a (Fin.last k) = target
    · simp only [hm, ↓reduceIte, vecToCt_rgswExternalProductVec]
      exact congrArg (rgswExternalProduct b_g ℓ_g (bk (Fin.last k))) hprev
    · simp only [hm, ↓reduceIte]
      exact hprev

private def negCosetWalkVec {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ak5 : Vector (Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) ℓ_ak)
    (aVec : Vector (ZMod (2 * 2 ^ m)) n)
    (tv : Negacyclic (ZMod q) (2 ^ m)) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let h := 2 ^ m / 2
  let acc₀ := (Vector.replicate (2 ^ m) 0, galoisAutomorphVec hd (2 * 2 ^ m - 1) (polyToVec tv))
  Fin.foldl h
    (fun acc r =>
      let target := -((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))
      automorphKeySwitchVec hd b_ak 5 ak5 (mulBucketVec b_g bk aVec target acc))
    acc₀

private theorem vecToCt_negCosetWalkVec {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) :
    vecToCt (negCosetWalkVec b_g b_ak abk.bk (kskToVec abk.ak5) (Vector.ofFn a) tv) =
      negCosetWalk b_g b_ak abk a tv := by
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let h := 2 ^ m / 2
  let acc₀v : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
    (Vector.replicate (2 ^ m) 0, galoisAutomorphVec hd (2 * 2 ^ m - 1) (polyToVec tv))
  let acc₀ : Ciphertext (2 ^ m) q :=
    ⟨0, galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv⟩
  have hfold (t : ℕ) :
      vecToCt (Fin.foldl t (fun acc (r : Fin t) =>
        automorphKeySwitchVec hd b_ak 5 (kskToVec abk.ak5)
          (mulBucketVec b_g abk.bk (Vector.ofFn a) (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))) acc))
        acc₀v) =
      Fin.foldl t (fun acc (r : Fin t) =>
        automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5
          (mulBucket b_g abk.bk a (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))) acc))
        acc₀ := by
    induction t with
    | zero =>
      simp only [Fin.foldl_zero, acc₀v, acc₀, vecToCt, vecToPoly_replicate_zero,
        vecToPoly_galoisAutomorphVec hd _ (odd_two_mul_two_pow_sub_one m), vecToPoly_polyToVec]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
        vecToCt_automorphKeySwitchVec hd b_ak 5 odd_five, vecToCt_mulBucketVec]
      simp only [Fin.val_castSucc]
      rw [ih]
  exact hfold h

private def posCosetWalkVec {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ak5 : Vector (Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) ℓ_ak)
    (aVec : Vector (ZMod (2 * 2 ^ m)) n)
    (acc₀ : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let h := 2 ^ m / 2
  Fin.foldl h
    (fun acc r =>
      let target := (5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val)
      mulBucketVec b_g bk aVec target (automorphKeySwitchVec hd b_ak 5 ak5 acc))
    acc₀

private theorem vecToCt_posCosetWalkVec {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m))
    (acc₀ : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    vecToCt (posCosetWalkVec b_g b_ak abk.bk (kskToVec abk.ak5) (Vector.ofFn a) acc₀) =
      posCosetWalk b_g b_ak abk a (vecToCt acc₀) := by
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let h := 2 ^ m / 2
  have hfold (t : ℕ) :
      vecToCt (Fin.foldl t (fun acc (r : Fin t) =>
        mulBucketVec b_g abk.bk (Vector.ofFn a) ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))
          (automorphKeySwitchVec hd b_ak 5 (kskToVec abk.ak5) acc)) acc₀) =
      Fin.foldl t (fun acc (r : Fin t) =>
        mulBucket b_g abk.bk a ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))
          (automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5 acc)) (vecToCt acc₀) := by
    induction t with
    | zero => simp only [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, vecToCt_mulBucketVec,
        vecToCt_automorphKeySwitchVec hd b_ak 5 odd_five]
      simp only [Fin.val_castSucc]
      rw [ih]
  exact hfold h

/-- Materialized `Vector`-backed compiler implementation of `autBlindRotate`, evaluating each of
the `2 ^ m + 1` automorphism key-switching and RGSW external-product layers in `O(ℓ * (2 ^ m)^2)`
time without closure nesting. -/
def autBlindRotateImpl {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let aVec := Vector.ofFn a
  let ak5Vec := kskToVec abk.ak5
  let akNegVec := kskToVec abk.akNeg
  let acc₁ := negCosetWalkVec b_g b_ak abk.bk ak5Vec aVec tv
  let acc₂ := automorphKeySwitchVec hd b_ak (2 * 2 ^ m - 1) akNegVec acc₁
  let acc₃ := posCosetWalkVec b_g b_ak abk.bk ak5Vec aVec acc₂
  let mono := polyToVec (negacyclicMonomial (R := ZMod q) (d := 2 ^ m) (2 * 2 ^ m - b.val))
  vecToCt (negacyclicMulVec mono acc₃.1, negacyclicMulVec mono acc₃.2)

/-- Compiled code replaces `autBlindRotate` with `autBlindRotateImpl`, eliminating exponential
closure nesting across the `2 ^ m + 1` coset-walk layers. -/
@[csimp] theorem autBlindRotate_eq_autBlindRotateImpl :
    @autBlindRotate = @autBlindRotateImpl := by
  funext m q ℓ_g ℓ_ak n b_g b_ak abk a b tv
  unfold autBlindRotate autBlindRotateImpl
  dsimp only
  rw [vecToCt, vecToPoly_negacyclicMulVec, vecToPoly_negacyclicMulVec, vecToPoly_polyToVec]
  have h3 := vecToCt_posCosetWalkVec b_g b_ak abk a
    (automorphKeySwitchVec (Nat.two_pow_pos m) b_ak (2 * 2 ^ m - 1) (kskToVec abk.akNeg)
      (negCosetWalkVec b_g b_ak abk.bk (kskToVec abk.ak5) (Vector.ofFn a) tv))
  rw [vecToCt_automorphKeySwitchVec (Nat.two_pow_pos m) b_ak (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m), vecToCt_negCosetWalkVec] at h3
  rw [← h3]
  rfl

/-! ### 2. Algebraic Helpers and Coset Coverage -/

private theorem galoisAutomorph_negacyclicMonomial_zmod {m q : ℕ} (k : ℕ) (hk : Odd k)
    (x : ZMod (2 * 2 ^ m)) :
    galoisAutomorph k hk (negacyclicMonomial (R := ZMod q) (d := 2 ^ m) x.val) =
      negacyclicMonomial (R := ZMod q) (d := 2 ^ m) ((k : ZMod (2 * 2 ^ m)) * x).val := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  rw [galoisAutomorph_monomial, ← negacyclicMonomial_mod_two_mul,
    ← negacyclicMonomial_mod_two_mul ((k : ZMod (2 * 2 ^ m)) * x).val]
  congr 1
  have h := congrArg ZMod.val
    (show ((x.val * k : ℕ) : ZMod (2 * 2 ^ m)) = (k : ZMod (2 * 2 ^ m)) * x by simp [mul_comm])
  rw [ZMod.val_natCast] at h
  exact h.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm

private theorem five_pow_inj {m : ℕ} (hm : 1 ≤ m) {e₁ e₂ : ℕ}
    (he₁ : e₁ < 2 ^ m / 2) (he₂ : e₂ < 2 ^ m / 2)
    (heq : (5 : ZMod (2 * 2 ^ m)) ^ e₁ = (5 : ZMod (2 * 2 ^ m)) ^ e₂) :
    e₁ = e₂ := by
  obtain ⟨_, _, huniq⟩ := zmod_twoMulPow_units_gen hm (odd_five.pow (n := e₁))
  have h1 := huniq (⟨e₁, he₁⟩, 0) (by simp)
  have h2 := huniq (⟨e₂, he₂⟩, 0) (by simpa using heq)
  exact congrArg (fun p => p.1.val) (h1.trans h2.symm)

private theorem neg_five_pow_ne_five_pow {m : ℕ} (hm : 1 ≤ m) {e₁ e₂ : ℕ}
    (he₁ : e₁ < 2 ^ m / 2) (he₂ : e₂ < 2 ^ m / 2) :
    -((5 : ZMod (2 * 2 ^ m)) ^ e₁) ≠ (5 : ZMod (2 * 2 ^ m)) ^ e₂ := by
  intro heq
  obtain ⟨_, _, huniq⟩ := zmod_twoMulPow_units_gen hm (odd_five.pow (n := e₂))
  have h1 := huniq (⟨e₂, he₂⟩, 0) (by simp)
  have h2 := huniq (⟨e₁, he₁⟩, 1) (by simpa [mul_comm] using heq.symm)
  have := congrArg (fun p => p.2.val) (h1.trans h2.symm)
  simp at this

private theorem odd_of_eq_sign_five_pow {m : ℕ} (s : Fin 2) (e : ℕ)
    {x : ZMod (2 * 2 ^ m)}
    (hx : x = (5 : ZMod (2 * 2 ^ m)) ^ e * (-1 : ZMod (2 * 2 ^ m)) ^ s.val) :
    Odd x.val := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have hk : Odd (5 ^ e * (2 * 2 ^ m - 1) ^ s.val) := odd_five_pow_mul_neg_pow m e s.val
  have hxeq : x = ((5 ^ e * (2 * 2 ^ m - 1) ^ s.val : ℕ) : ZMod (2 * 2 ^ m)) := by
    rw [hx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow,
      ZMod.natCast_self_sub_one]
  rw [hxeq, ZMod.val_natCast, Nat.odd_iff,
    Nat.mod_mod_of_dvd _ (⟨2 ^ m, rfl⟩ : 2 ∣ 2 * 2 ^ m)]
  exact Nat.odd_iff.mp hk

theorem negTarget_inj {m : ℕ} (hm : 1 ≤ m) {r₁ r₂ : Fin (2 ^ m / 2)}
    (heq : -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r₁.val)) =
      -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r₂.val))) :
    r₁ = r₂ := by
  have h5 := neg_injective heq
  have hred (r : Fin (2 ^ m / 2)) :
      (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val) =
        (5 : ZMod (2 * 2 ^ m)) ^ (if r.val = 0 then 0 else 2 ^ m / 2 - r.val) := by
    split_ifs with hr
    · simp [hr, zmod_five_pow_halfDim_eq_one hm]
    · rfl
  rw [hred r₁, hred r₂] at h5
  have hval := five_pow_inj hm (by split_ifs <;> omega) (by split_ifs <;> omega) h5
  exact Fin.ext (by split_ifs at hval <;> omega)

theorem posTarget_inj {m : ℕ} (hm : 1 ≤ m) {r₁ r₂ : Fin (2 ^ m / 2)}
    (heq : (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r₁.val) =
      (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r₂.val)) :
    r₁ = r₂ := by
  have hval := five_pow_inj hm (by omega) (by omega) heq
  exact Fin.ext (by omega)

private theorem odd_iff_in_cosets {m : ℕ} (hm : 1 ≤ m) (x : ZMod (2 * 2 ^ m)) :
    Odd x.val ↔
      (∃ r : Fin (2 ^ m / 2), x = -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val))) ∨
      (∃ r : Fin (2 ^ m / 2), x = (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val)) := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  constructor
  · intro hodd
    have hx : (x.val : ZMod (2 * 2 ^ m)) = x := ZMod.natCast_zmod_val x
    obtain ⟨⟨e, s⟩, hgen, _⟩ := zmod_twoMulPow_units_gen hm hodd
    rw [hx] at hgen
    fin_cases s
    · right
      refine ⟨⟨2 ^ m / 2 - 1 - e.val, by omega⟩, ?_⟩
      simpa only [Fin.val_zero, pow_zero, mul_one,
        show 2 ^ m / 2 - 1 - (2 ^ m / 2 - 1 - e.val) = e.val by omega] using hgen
    · left
      refine ⟨⟨if e.val = 0 then 0 else 2 ^ m / 2 - e.val, by split_ifs <;> omega⟩, ?_⟩
      have heq : (5 : ZMod (2 * 2 ^ m)) ^
          (2 ^ m / 2 - if e.val = 0 then 0 else 2 ^ m / 2 - e.val) =
          (5 : ZMod (2 * 2 ^ m)) ^ e.val := by
        split_ifs with he
        · simp [he, zmod_five_pow_halfDim_eq_one hm]
        · congr 1; omega
      simpa only [Fin.val_one, pow_one, mul_neg_one, heq] using hgen
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · exact odd_of_eq_sign_five_pow 1 (2 ^ m / 2 - r.val) (by simpa using hr)
    · exact odd_of_eq_sign_five_pow 0 (2 ^ m / 2 - 1 - r.val) (by simpa using hr)

theorem negTarget_ne_posTarget {m : ℕ} (hm : 1 ≤ m) (r₁ r₂ : Fin (2 ^ m / 2)) :
    -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r₁.val)) ≠
      (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r₂.val) := by
  have hred : (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r₁.val) =
      (5 : ZMod (2 * 2 ^ m)) ^ (if r₁.val = 0 then 0 else 2 ^ m / 2 - r₁.val) := by
    split_ifs with hr
    · simp [hr, zmod_five_pow_halfDim_eq_one hm]
    · rfl
  rw [hred]
  exact neg_five_pow_ne_five_pow hm (by split_ifs <;> omega) (by omega)

private theorem sum_coset_partition {m n : ℕ} {M : Type*} [AddCommMonoid M] (hm : 1 ≤ m)
    (a : Fin n → ZMod (2 * 2 ^ m)) (g : Fin n → M) :
    (∑ r : Fin (2 ^ m / 2), ∑ i : Fin n,
        if a i = -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)) then g i else 0) +
      (∑ r : Fin (2 ^ m / 2), ∑ i : Fin n,
        if a i = (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) then g i else 0) =
      ∑ i : Fin n, if Odd (a i).val then g i else 0 := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hodd : Odd (a i).val
  · simp only [hodd, ↓reduceIte]
    rcases (odd_iff_in_cosets hm (a i)).mp hodd with ⟨r₀, hr₀⟩ | ⟨r₀, hr₀⟩
    · rw [Finset.sum_eq_single r₀ (fun r _ hne => by
          simp only [hr₀, show -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r₀.val)) ≠
            -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)) from
            fun h => hne (negTarget_inj hm h.symm), ↓reduceIte])
          (fun h => absurd (Finset.mem_univ r₀) h),
        Finset.sum_eq_zero fun r _ => by
          simp only [hr₀, negTarget_ne_posTarget hm r₀ r, ↓reduceIte]]
      simp [hr₀]
    · rw [Finset.sum_eq_zero fun r _ => by
          simp only [hr₀, (negTarget_ne_posTarget hm r r₀).symm, ↓reduceIte],
        Finset.sum_eq_single r₀ (fun r _ hne => by
          simp only [hr₀, show (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r₀.val) ≠
            (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) from
            fun h => hne (posTarget_inj hm h.symm), ↓reduceIte])
          (fun h => absurd (Finset.mem_univ r₀) h)]
      simp [hr₀]
  · simp only [hodd, ↓reduceIte]
    rw [Finset.sum_eq_zero fun r _ => by
          have hne : a i ≠ -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)) := fun h =>
            hodd ((odd_iff_in_cosets hm (a i)).mpr (Or.inl ⟨r, h⟩))
          simp [hne],
      Finset.sum_eq_zero fun r _ => by
          have hne : a i ≠ (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) := fun h =>
            hodd ((odd_iff_in_cosets hm (a i)).mpr (Or.inr ⟨r, h⟩))
          simp [hne],
      add_zero]

theorem sum_coset_buckets {m n : ℕ} (hm : 1 ≤ m)
    (a : Fin n → ZMod (2 * 2 ^ m)) (s_in : Fin n → ℤ)
    (ha : ∀ i, a i = 0 ∨ Odd (a i).val) :
    (∑ r : Fin (2 ^ m / 2),
        -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)) *
          bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)))) +
      (∑ r : Fin (2 ^ m / 2),
        (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) *
          bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))) =
      ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m)) := by
  have hrew (t : ZMod (2 * 2 ^ m)) :
      t * bucketSum a s_in t =
        ∑ i : Fin n, if a i = t then a i * (s_in i : ZMod (2 * 2 ^ m)) else 0 := by
    simp only [bucketSum, Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
  simp only [hrew]
  rw [sum_coset_partition hm a (fun i => a i * (s_in i : ZMod (2 * 2 ^ m)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ha i with h0 | hodd
  · simp [h0]
  · simp [hodd]

theorem sum_countEq_cosets {m n : ℕ} (hm : 1 ≤ m) (a : Fin n → ZMod (2 * 2 ^ m)) :
    (∑ r : Fin (2 ^ m / 2), countEq a (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)))) +
      (∑ r : Fin (2 ^ m / 2), countEq a ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))) =
      countOdd a := by
  have hsum (t : ZMod (2 * 2 ^ m)) :
      countEq a t = ∑ i : Fin n, if a i = t then 1 else 0 := by
    rw [countEq, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hsum, countOdd, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact sum_coset_partition hm a (fun _ => 1)

/-! ### 3. Blind Rotation Phase and Noise Proofs -/

theorem phase_mulBucket {m q ℓ_g n : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (hbk : ∀ i, IsRGSW b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
      (bk i) (e₀ i) (e₁ i))
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ZMod (2 * 2 ^ m))
    (x : ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m))
    (acc : Ciphertext (2 ^ m) q) (e_acc : Negacyclic ℤ (2 ^ m)) (B_acc : ℕ)
    (hacc : acc.phase S = negacyclicMonomial x.val * tv + castPoly e_acc)
    (he_acc : ∀ i, |e_acc.coeffs i| ≤ B_acc) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (mulBucket b_g bk a target acc).phase S =
        negacyclicMonomial (x + bucketSum a s_in target).val * tv + castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤
        B_acc + countEq a target * (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  induction n with
  | zero =>
    exact ⟨e_acc, by simpa [mulBucket, bucketSum] using hacc, fun i => by
      simpa [countEq] using he_acc i⟩
  | succ k ih =>
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (Fin.init s_in) (Fin.init bk) (Fin.init e₀)
      (Fin.init e₁) (fun r => hbk r.castSucc) (fun r => he₀ r.castSucc) (fun r => he₁ r.castSucc)
      (Fin.init a)
    set acc_prev := mulBucket b_g (Fin.init bk) (Fin.init a) target acc
    have hfold : mulBucket b_g bk a target acc =
        if a (Fin.last k) = target then rgswExternalProduct b_g ℓ_g (bk (Fin.last k)) acc_prev
        else acc_prev := Fin.foldl_succ_last _ _
    have hcnt : countEq a target =
        countEq (Fin.init a) target + if a (Fin.last k) = target then 1 else 0 := by
      simp only [countEq, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsum : bucketSum a s_in target =
        bucketSum (Fin.init a) (Fin.init s_in) target +
          if a (Fin.last k) = target then (s_in (Fin.last k) : ZMod (2 * 2 ^ m)) else 0 := by
      simp only [bucketSum, Fin.sum_univ_castSucc, Fin.init]; rfl
    by_cases hm : a (Fin.last k) = target
    · let e_ext := rgswExtNoise b_g ℓ_g acc_prev (e₀ (Fin.last k)) (e₁ (Fin.last k))
      let e_rot := negacyclicMonomial (s_in (Fin.last k) : ZMod (2 * 2 ^ m)).val * e_prev
      refine ⟨e_rot + e_ext, ?_, fun i => ?_⟩
      · rw [hfold, ite_eq_left hm, phase_rgswExternalProduct b_g ℓ_g hq_g S _ (bk (Fin.last k))
          (e₀ (Fin.last k)) (e₁ (Fin.last k)) (hbk (Fin.last k)) acc_prev, hprev_ph, hsum,
          ite_eq_left hm, mul_add, ← mul_assoc, negacyclicMonomial_val_add,
          show (s_in (Fin.last k) : ZMod (2 * 2 ^ m)) +
            (x + bucketSum (Fin.init a) (Fin.init s_in) target) =
            x + (bucketSum (Fin.init a) (Fin.init s_in) target +
              (s_in (Fin.last k) : ZMod (2 * 2 ^ m))) by ring, add_assoc]
        simp only [e_rot, e_ext, map_add, map_mul, mapPoly_negacyclicMonomial]
      · have hrot := abs_negacyclicMonomial_mul_le
          (s_in (Fin.last k) : ZMod (2 * 2 ^ m)).val hprev_bd i
        have hext := abs_rgswExtNoise_le b_g ℓ_g B_rgsw acc_prev (e₀ (Fin.last k)) (e₁ (Fin.last k))
          (he₀ (Fin.last k)) (he₁ (Fin.last k)) i
        rw [Negacyclic.coeffs_add, Pi.add_apply, hcnt, ite_eq_left hm]
        push_cast at hrot hext ⊢
        linarith [abs_add_le (e_rot.coeffs i) (e_ext.coeffs i)]
    · exact ⟨e_prev,
        by simpa only [hfold, hsum, ite_eq_right hm, add_zero] using hprev_ph,
        fun i => by simpa only [hcnt, ite_eq_right hm, add_zero] using hprev_bd i⟩

theorem phase_automorphStep {m q ℓ_ak : ℕ} [NeZero q]
    (b_ak B_ak : ℕ) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (k : ℕ) (hk : Odd k) (S : Negacyclic (ZMod q) (2 ^ m))
    (ak : KeySwitchKey (2 ^ m) q ℓ_ak) (e_ak : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hak : IsKSK b_ak S (galoisAutomorph k hk S) ak e_ak)
    (he_ak : ∀ j i, |(e_ak j).coeffs i| ≤ B_ak)
    (x : ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m))
    (acc : Ciphertext (2 ^ m) q) (e_acc : Negacyclic ℤ (2 ^ m)) (B_acc : ℕ)
    (hacc : acc.phase S = negacyclicMonomial x.val * tv + castPoly e_acc)
    (he_acc : ∀ i, |e_acc.coeffs i| ≤ B_acc) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (automorphKeySwitch b_ak ℓ_ak k hk ak acc).phase S =
        negacyclicMonomial ((k : ZMod (2 * 2 ^ m)) * x).val * galoisAutomorph k hk tv +
          castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤ B_acc + ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak := by
  have hks := phase_automorphKeySwitch_noise_le b_ak ℓ_ak B_ak hq_ak k hk S ak e_ak hak he_ak acc
  let e_ks := polyDecomp b_ak ℓ_ak (galoisAutomorph k hk acc.mask) ⬝ᵥ e_ak
  refine ⟨galoisAutomorph k hk e_acc - e_ks, ?_, fun i => ?_⟩
  · rw [hks.1, hacc, map_add, map_mul, galoisAutomorph_negacyclicMonomial_zmod,
      ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)), map_sub, add_sub_assoc]
  · have hcop : Nat.Coprime k (2 ^ m) := (Nat.coprime_two_right.mpr hk).pow_right m
    have hrot := abs_galoisAutomorph_le hk hcop he_acc i
    rw [Negacyclic.coeffs_sub, Pi.sub_apply]
    push_cast at hrot hks ⊢
    linarith [abs_sub ((galoisAutomorph k hk e_acc).coeffs i) (e_ks.coeffs i), hks.2 i]

private theorem galoisAutomorph_five_step {m q : ℕ} (k : ℕ) (p : Negacyclic (ZMod q) (2 ^ m)) :
    galoisAutomorph 5 odd_five (galoisAutomorph (5 ^ k) odd_five.pow p) =
      galoisAutomorph (5 ^ (k + 1)) odd_five.pow p := by
  rw [galoisAutomorph_comp]
  exact galoisAutomorph_congr _ _ (by rw [pow_succ']) _

theorem galoisAutomorph_five_pow_halfDim {m q : ℕ} (hm : 1 ≤ m)
    (p : Negacyclic (ZMod q) (2 ^ m)) :
    galoisAutomorph (5 ^ (2 ^ m / 2)) odd_five.pow p = p := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have : Fact (1 < 2 * 2 ^ m) := ⟨by have := Nat.two_pow_pos m; omega⟩
  have hmod : 5 ^ (2 ^ m / 2) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
    have hv := congrArg ZMod.val (zmod_five_pow_halfDim_eq_one hm)
    rw [show (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2) = ((5 ^ (2 ^ m / 2) : ℕ) : ZMod (2 * 2 ^ m))
      by simp, ZMod.val_natCast, ZMod.val_one,
      ← Nat.mod_eq_of_lt (Fact.out (p := 1 < 2 * 2 ^ m))] at hv
    exact hv
  exact (galoisAutomorph_congr _ odd_one hmod _).trans (galoisAutomorph_one _)

/-- Conjugation automorphism `τ_{2 * 2 ^ m - 1}` is an involution on `Negacyclic (ZMod q) (2 ^ m)`.
-/
theorem galoisAutomorph_conj_invol {m q : ℕ} (p : Negacyclic (ZMod q) (2 ^ m)) :
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) p) = p := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have hgt : 1 < 2 * 2 ^ m := by
    have := Nat.two_pow_pos m
    omega
  have : Fact (1 < 2 * 2 ^ m) := ⟨hgt⟩
  have hmod : ((2 * 2 ^ m - 1) * (2 * 2 ^ m - 1)) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
    have hsq : (((2 * 2 ^ m - 1) * (2 * 2 ^ m - 1) : ℕ) : ZMod (2 * 2 ^ m)) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_self_sub_one]
      ring
    have hv := congrArg ZMod.val hsq
    rw [ZMod.val_natCast, ZMod.val_one, ← Nat.mod_eq_of_lt hgt] at hv
    simpa only [Nat.mod_eq_of_lt hgt] using hv
  rw [galoisAutomorph_comp]
  exact (galoisAutomorph_congr _ odd_one hmod _).trans (galoisAutomorph_one _)

private theorem phase_negCosetWalk {m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (hm : 1 ≤ m)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m)) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (negCosetWalk b_g b_ak abk a tv).phase S =
        negacyclicMonomial
          (∑ r : Fin (2 ^ m / 2), (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val) *
            bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)))).val *
          galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv +
        castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤
        (∑ r : Fin (2 ^ m / 2), countEq a (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)))) *
          (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
        (2 ^ m / 2) * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
  let h := 2 ^ m / 2
  let step : Ciphertext (2 ^ m) q → Fin h → Ciphertext (2 ^ m) q := fun acc r =>
    automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5
      (mulBucket b_g abk.bk a (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))) acc)
  let acc₀ : Ciphertext (2 ^ m) q :=
    ⟨0, galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv⟩
  have hinv (t : ℕ) (ht : t ≤ h) :
      ∃ e_t : Negacyclic ℤ (2 ^ m),
        (Fin.foldl t (fun acc (r : Fin t) => step acc ⟨r.val, by omega⟩) acc₀).phase S =
          negacyclicMonomial
            (∑ r : Fin t, (5 : ZMod (2 * 2 ^ m)) ^ (t - r.val) *
              bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val)))).val *
            galoisAutomorph (5 ^ t) odd_five.pow
              (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv) +
          castPoly e_t ∧
        ∀ i, |e_t.coeffs i| ≤
          (∑ r : Fin t, countEq a (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val)))) *
            (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
          t * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
    induction t with
    | zero => exact ⟨0, by simp [acc₀, Ciphertext.phase], fun _ => by simp⟩
    | succ k ih =>
      obtain ⟨e_k, hph_k, hbd_k⟩ := ih (by omega)
      set prev := Fin.foldl k (fun acc (r : Fin k) => step acc ⟨r.val, by omega⟩) acc₀
      obtain ⟨e_b, hph_b, hbd_b⟩ := phase_mulBucket b_g B_rgsw hq_g S s_in abk.bk e₀ e₁ habk.1
        he₀ he₁ a (-((5 : ZMod (2 * 2 ^ m)) ^ (h - k))) _ _ prev e_k _ hph_k hbd_k
      obtain ⟨e_s, hph_s, hbd_s⟩ := phase_automorphStep b_ak B_ak hq_ak 5 odd_five S abk.ak5 e₅
        habk.2.1 he₅ _ _ _ e_b _ hph_b hbd_b
      refine ⟨e_s, ?_, fun i => ?_⟩
      · have hfold : Fin.foldl (k + 1) (fun acc (r : Fin (k + 1)) => step acc ⟨r.val, by omega⟩)
            acc₀ = step prev ⟨k, by omega⟩ := Fin.foldl_succ_last _ _
        have hsum : ((5 : ℕ) : ZMod (2 * 2 ^ m)) *
            ((∑ r : Fin k, (5 : ZMod (2 * 2 ^ m)) ^ (k - r.val) *
              bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val)))) +
              bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (h - k)))) =
            ∑ r : Fin (k + 1), (5 : ZMod (2 * 2 ^ m)) ^ (k + 1 - r.val) *
              bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (h - r.val))) := by
          rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Fin.val_castSucc]
            rw [← mul_assoc, Nat.cast_ofNat, ← pow_succ' (5 : ZMod (2 * 2 ^ m)),
              show k - r.val + 1 = k + 1 - r.val by omega]
          · simp
        rw [hfold, hph_s, hsum, galoisAutomorph_five_step]
      · have h := hbd_s i
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast at h ⊢
        linarith
  obtain ⟨e_out, hph, hbd⟩ := hinv h le_rfl
  rw [galoisAutomorph_five_pow_halfDim hm] at hph
  exact ⟨e_out, by simpa only [negCosetWalk, step, acc₀] using hph, hbd⟩

private theorem phase_posCosetWalk {m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (hm : 1 ≤ m)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (x₀ : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) (acc₀ : Ciphertext (2 ^ m) q)
    (e_init : Negacyclic ℤ (2 ^ m)) (B_init : ℕ)
    (hacc₀ : acc₀.phase S = negacyclicMonomial x₀.val * tv + castPoly e_init)
    (he_init : ∀ i, |e_init.coeffs i| ≤ B_init) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (posCosetWalk b_g b_ak abk a acc₀).phase S =
        negacyclicMonomial
          (x₀ + ∑ r : Fin (2 ^ m / 2), (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) *
            bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))).val * tv +
        castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤
        B_init +
        (∑ r : Fin (2 ^ m / 2), countEq a ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))) *
          (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
        (2 ^ m / 2) * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
  let h := 2 ^ m / 2
  let step : Ciphertext (2 ^ m) q → Fin h → Ciphertext (2 ^ m) q := fun acc r =>
    mulBucket b_g abk.bk a ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))
      (automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5 acc)
  have hinv (t : ℕ) (ht : t ≤ h) :
      ∃ e_t : Negacyclic ℤ (2 ^ m),
        (Fin.foldl t (fun acc (r : Fin t) => step acc ⟨r.val, by omega⟩) acc₀).phase S =
          negacyclicMonomial
            ((5 : ZMod (2 * 2 ^ m)) ^ t * x₀ +
              ∑ r : Fin t, (5 : ZMod (2 * 2 ^ m)) ^ (t - 1 - r.val) *
                bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))).val *
            galoisAutomorph (5 ^ t) odd_five.pow tv +
          castPoly e_t ∧
        ∀ i, |e_t.coeffs i| ≤
          B_init +
          (∑ r : Fin t, countEq a ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))) *
            (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
          t * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
    induction t with
    | zero => exact ⟨e_init, by simpa using hacc₀, fun i => by simpa using he_init i⟩
    | succ k ih =>
      obtain ⟨e_k, hph_k, hbd_k⟩ := ih (by omega)
      set prev := Fin.foldl k (fun acc (r : Fin k) => step acc ⟨r.val, by omega⟩) acc₀
      obtain ⟨e_s, hph_s, hbd_s⟩ := phase_automorphStep b_ak B_ak hq_ak 5 odd_five S abk.ak5 e₅
        habk.2.1 he₅ _ _ _ e_k _ hph_k hbd_k
      obtain ⟨e_b, hph_b, hbd_b⟩ := phase_mulBucket b_g B_rgsw hq_g S s_in abk.bk e₀ e₁ habk.1
        he₀ he₁ a ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - k)) _ _ _ e_s _ hph_s hbd_s
      refine ⟨e_b, ?_, fun i => ?_⟩
      · have hfold : Fin.foldl (k + 1) (fun acc (r : Fin (k + 1)) => step acc ⟨r.val, by omega⟩)
            acc₀ = step prev ⟨k, by omega⟩ := Fin.foldl_succ_last _ _
        have hsum : ((5 : ℕ) : ZMod (2 * 2 ^ m)) *
            ((5 : ZMod (2 * 2 ^ m)) ^ k * x₀ +
              ∑ r : Fin k, (5 : ZMod (2 * 2 ^ m)) ^ (k - 1 - r.val) *
                bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val))) +
            bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - k)) =
            (5 : ZMod (2 * 2 ^ m)) ^ (k + 1) * x₀ +
              ∑ r : Fin (k + 1), (5 : ZMod (2 * 2 ^ m)) ^ (k + 1 - 1 - r.val) *
                bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (h - 1 - r.val)) := by
          rw [Fin.sum_univ_castSucc, mul_add, ← mul_assoc, Nat.cast_ofNat,
            ← pow_succ' (5 : ZMod (2 * 2 ^ m)), Finset.mul_sum, add_assoc]
          congr 2
          · refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Fin.val_castSucc]
            rw [← mul_assoc, ← pow_succ' (5 : ZMod (2 * 2 ^ m)),
              show k - 1 - r.val + 1 = k + 1 - 1 - r.val by omega]
          · simp
        rw [hfold, hph_b, hsum, galoisAutomorph_five_step]
      · have h := hbd_b i
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast at h ⊢
        linarith
  obtain ⟨e_out, hph, hbd⟩ := hinv h le_rfl
  rw [galoisAutomorph_five_pow_halfDim hm] at hph
  have h5hz : (5 : ZMod (2 * 2 ^ m)) ^ h = 1 := zmod_five_pow_halfDim_eq_one hm
  exact ⟨e_out, by simpa only [posCosetWalk, step, h5hz, one_mul] using hph, hbd⟩

/-- **Automorphic blind-rotation phase and purely additive noise bound**: for `1 ≤ m`, arbitrary
integer LWE secret `s_in : Fin n → ℤ`, and mask `a` with every entry zero or odd, `autBlindRotate`
produces an RLWE encryption of `X^{-(b - ∑ i, a i * s_in i)} * tv` with additive noise bounded by
`autBRNoiseBound ... (countOdd a)`. -/
theorem phase_autBlindRotate {m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (hm : 1 ≤ m)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (ha : ∀ i, a i = 0 ∨ Odd (a i).val) (tv : Negacyclic (ZMod q) (2 ^ m)) :
    ∃ e_br : Negacyclic ℤ (2 ^ m),
      (autBlindRotate b_g b_ak abk a b tv).phase S =
        negacyclicMonomial (2 * 2 ^ m - (b - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))).val) *
          tv + castPoly e_br ∧
      ∀ i : Fin (2 ^ m),
        |e_br.coeffs i| ≤ autBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak (countOdd a) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨e₁', hph₁, hbd₁⟩ := phase_negCosetWalk hm b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in abk
    e₀ e₁ e₅ e_neg habk he₀ he₁ he₅ a tv
  obtain ⟨e₂, hph₂, hbd₂⟩ := phase_automorphStep b_ak B_ak hq_ak (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) S abk.akNeg e_neg habk.2.2 he_neg _ _ _ e₁' _ hph₁ hbd₁
  rw [galoisAutomorph_conj_invol tv, ZMod.natCast_self_sub_one] at hph₂
  obtain ⟨e₃, hph₃, hbd₃⟩ := phase_posCosetWalk hm b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in abk
    e₀ e₁ e₅ e_neg habk he₀ he₁ he₅ a _ tv _ e₂ _ hph₂ hbd₂
  have hsum_eq :
      -1 * (∑ r : Fin (2 ^ m / 2), (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val) *
          bucketSum a s_in (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val)))) +
        (∑ r : Fin (2 ^ m / 2), (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val) *
          bucketSum a s_in ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))) =
      ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m)) := by
    rw [neg_one_mul, ← Finset.sum_neg_distrib]
    simpa only [neg_mul] using sum_coset_buckets hm a s_in ha
  refine ⟨negacyclicMonomial (2 * 2 ^ m - b.val) * e₃, ?_, fun i => ?_⟩
  · rw [autBlindRotate, Ciphertext.phase_mulConst, hph₃, hsum_eq, mul_add, ← mul_assoc,
      mul_comm (negacyclicMonomial (2 * 2 ^ m - b.val)), negacyclicMonomial_step_exp,
      map_mul, mapPoly_negacyclicMonomial]
  · have hrot := abs_negacyclicMonomial_mul_le (2 * 2 ^ m - b.val) hbd₃ i
    have hcnt := sum_countEq_cosets hm a
    have h2h : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
    have hbd_arith (c₁ c₂ g k : ℕ) (hc : c₁ + c₂ = countOdd a) :
        c₁ * g + (2 ^ m / 2) * k + k + c₂ * g + (2 ^ m / 2) * k =
          countOdd a * g + (2 ^ m + 1) * k := by
      rw [← hc]
      have hks : (2 ^ m / 2) * k + k + (2 ^ m / 2) * k = (2 * (2 ^ m / 2) + 1) * k := by ring
      calc c₁ * g + (2 ^ m / 2) * k + k + c₂ * g + (2 ^ m / 2) * k
          = (c₁ + c₂) * g + ((2 ^ m / 2) * k + k + (2 ^ m / 2) * k) := by ring
        _ = (c₁ + c₂) * g + (2 * (2 ^ m / 2) + 1) * k := by rw [hks]
        _ = (c₁ + c₂) * g + (2 ^ m + 1) * k := by rw [h2h]
    exact hrot.trans (by
      exact_mod_cast (hbd_arith _ _ _ _ hcnt).le)

/-! ### 4. Odd-Mask Modulus Switching -/

/-- Round `x : ZMod q` to `0` if `x = 0`, otherwise to an odd residue in `ZMod Q` using integer
floor division `2 * ⌊(Q * x.valMinAbs) / (2 * q)⌋ + 1` (error `≤ 1`). -/
@[expose] def roundOdd (Q : ℕ) {q : ℕ} (x : ZMod q) : ZMod Q :=
  if x = 0 then 0
  else ((2 * (((Q : ℤ) * x.valMinAbs) / (2 * (q : ℤ))) + 1 : ℤ) : ZMod Q)

/-- Scalar LWE odd-mask modulus switching: rounds each mask entry via `roundOdd Q` and switches
the body via `ZMod.modulusSwitch Q`. -/
@[expose] def lweModSwitchOdd {n q : ℕ} (Q : ℕ) (ct : LWECiphertext n q) : LWECiphertext n Q where
  mask i := roundOdd Q (ct.mask i)
  body := ZMod.modulusSwitch Q ct.body

/-- Every mask coordinate of `lweModSwitchOdd Q ct` (for positive even `Q`) is either `0` or has
odd canonical residue. -/
theorem lweModSwitchOdd_mask_zero_or_odd {n q Q : ℕ} (hQ : 0 < Q) (hEven : Even Q)
    (ct : LWECiphertext n q) (i : Fin n) :
    (lweModSwitchOdd Q ct).mask i = 0 ∨ Odd ((lweModSwitchOdd Q ct).mask i).val := by
  simp only [lweModSwitchOdd, roundOdd]
  by_cases hx : ct.mask i = 0
  · left; simp [hx]
  · right
    simp only [hx, ↓reduceIte]
    have : NeZero Q := ⟨hQ.ne'⟩
    have hmod_int : ((2 * (((Q : ℤ) * (ct.mask i).valMinAbs) / (2 * (q : ℤ))) + 1) % (Q : ℤ)) % 2 =
        1 := by
      have h2Q : (2 : ℤ) ∣ (Q : ℤ) := by obtain ⟨t, rfl⟩ := hEven; exact ⟨t, by push_cast; ring⟩
      rw [Int.emod_emod_of_dvd _ h2Q]
      omega
    have hval := ZMod.val_intCast (n := Q)
      (2 * (((Q : ℤ) * (ct.mask i).valMinAbs) / (2 * (q : ℤ))) + 1)
    rw [Nat.odd_iff]
    have : ((((2 * (((Q : ℤ) * (ct.mask i).valMinAbs) / (2 * (q : ℤ))) + 1) % (Q : ℤ)).toNat : ℤ)
        % 2) = 1 := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; exact hmod_int
    omega

private theorem abs_roundOdd_int_sub_le {q Q : ℕ} (hq : 0 < q) (x : ZMod q) :
    let a' : ℤ := if x = 0 then 0 else 2 * (((Q : ℤ) * x.valMinAbs) / (2 * (q : ℤ))) + 1
    |(a' : ℚ) - (Q : ℚ) / q * (x.valMinAbs : ℚ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    set k : ℤ := ((Q : ℤ) * x.valMinAbs) / (2 * (q : ℤ))
    set r : ℤ := ((Q : ℤ) * x.valMinAbs) % (2 * (q : ℤ))
    have hdiv : (Q : ℤ) * x.valMinAbs = 2 * (q : ℤ) * k + r := by
      linarith [Int.mul_ediv_add_emod ((Q : ℤ) * x.valMinAbs) (2 * (q : ℤ))]
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < 2 * (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
    have hdiff : ((2 * k + 1 : ℤ) : ℚ) - (Q : ℚ) / q * (x.valMinAbs : ℚ) =
        ((q : ℚ) - (r : ℚ)) / (q : ℚ) := by
      have hdivQ : (Q : ℚ) * (x.valMinAbs : ℚ) = 2 * (q : ℚ) * (k : ℚ) + (r : ℚ) := by
        exact_mod_cast hdiv
      field_simp
      rw [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
      linarith
    rw [hdiff, abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
    have hr0Q : (0 : ℚ) ≤ r := by exact_mod_cast hr0
    have hr1Q : (r : ℚ) < 2 * (q : ℚ) := by exact_mod_cast hr1
    constructor <;> linarith

/-- **Odd-mask LWE modulus-switching rounding bound**: for `0 < q` and any integer
secret `s_in : Fin n → ℤ`, switching a phase-`μ_q` ciphertext yields an integer phase `μ_ms`
within `1 / 2 + ∑ i, |(s_in i : ℚ)|` of `(Q / q) * μ_q`. -/
theorem phase_lweModSwitchOdd_error_le {n q Q : ℕ} (hq : 0 < q) (s_in : Fin n → ℤ)
    (ct : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q)) :
    ∃ μ_ms : ℤ,
      (lweModSwitchOdd Q ct).phase (fun i => (s_in i : ZMod Q)) = (μ_ms : ZMod Q) ∧
      |(μ_ms : ℚ) - (Q : ℚ) / q * μ_q| ≤ 1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)| := by
  have hcast : ((ct.body.valMinAbs - ∑ i : Fin n, (ct.mask i).valMinAbs * s_in i : ℤ) : ZMod q) =
      (μ_q : ZMod q) := by
    simpa [LWECiphertext.phase, dotProduct] using hct
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
  have hrep : ct.body.valMinAbs - ∑ i : Fin n, (ct.mask i).valMinAbs * s_in i = μ_q - q * c := by
    linarith
  let b' : ℤ := round ((Q : ℚ) / q * ct.body.valMinAbs)
  let a' : Fin n → ℤ := fun i =>
    if ct.mask i = 0 then 0 else 2 * (((Q : ℤ) * (ct.mask i).valMinAbs) / (2 * (q : ℤ))) + 1
  refine ⟨b' - (∑ i : Fin n, a' i * s_in i) + Q * c, ?_, ?_⟩
  · have hmask (i : Fin n) : roundOdd Q (ct.mask i) = (a' i : ZMod Q) := by
      simp only [roundOdd, a']; split_ifs <;> simp
    have hbody : ZMod.modulusSwitch Q ct.body = (b' : ZMod Q) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs ct.body, ZMod.modulusSwitch_intCast hq.ne']
    simp [LWECiphertext.phase, lweModSwitchOdd, dotProduct, hmask, hbody]
  · have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hdiff : ((b' - (∑ i : Fin n, a' i * s_in i) + Q * c : ℤ) : ℚ) - (Q : ℚ) / q * μ_q =
        ((b' : ℚ) - (Q : ℚ) / q * ct.body.valMinAbs) -
          ∑ i : Fin n, ((a' i : ℚ) - (Q : ℚ) / q * (ct.mask i).valMinAbs) * (s_in i : ℚ) := by
      have hrepQ : (ct.body.valMinAbs : ℚ) -
          ∑ i : Fin n, ((ct.mask i).valMinAbs : ℚ) * (s_in i : ℚ) =
          (μ_q : ℚ) - (q : ℚ) * (c : ℚ) := by exact_mod_cast hrep
      have hsumQ :
          ∑ i : Fin n, ((a' i : ℚ) - (Q : ℚ) / q * (ct.mask i).valMinAbs) * (s_in i : ℚ) =
            (∑ i : Fin n, (a' i : ℚ) * (s_in i : ℚ)) -
              (Q : ℚ) / q * ∑ i : Fin n, ((ct.mask i).valMinAbs : ℚ) * (s_in i : ℚ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hsumQ]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have hq_mul : (Q : ℚ) / q * ((q : ℚ) * (c : ℚ)) = (Q : ℚ) * (c : ℚ) := by
        field_simp
      linear_combination (Q : ℚ) / q * hrepQ - hq_mul
    rw [hdiff]
    have hb : |(b' : ℚ) - (Q : ℚ) / q * ct.body.valMinAbs| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round ((Q : ℚ) / q * ct.body.valMinAbs)
    have hsum_bd : |∑ i : Fin n, ((a' i : ℚ) - (Q : ℚ) / q * (ct.mask i).valMinAbs) * s_in i| ≤
        ∑ i : Fin n, |(s_in i : ℚ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (abs_roundOdd_int_sub_le hq (ct.mask i)) (abs_nonneg _)
    linarith [abs_sub ((b' : ℚ) - (Q : ℚ) / q * ct.body.valMinAbs)
      (∑ i : Fin n, ((a' i : ℚ) - (Q : ℚ) / q * (ct.mask i).valMinAbs) * s_in i)]

/-! ### 5. End-to-End Automorphic Programmable Bootstrapping -/

/-- End-to-end two-automorphism-key TFHE programmable bootstrapping for arbitrary integer LWE
secrets `s_in : Fin n → ℤ`. -/
def autPBS {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} (b_g b_ak b_ks : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (ct_in : LWECiphertext n q) : LWECiphertext n q :=
  let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let ct_ms := lweModSwitchOdd (2 * 2 ^ m) ct_in
  let acc := autBlindRotate b_g b_ak abk ct_ms.mask ct_ms.body (testPoly f)
  lweKeySwitch b_ks ksk (sampleExtract acc)

/-- Raw automorphic PBS phase identity and input-independent noise bound `autPBSNoiseBound`. -/
theorem phase_autPBS {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q] (hm : 1 ≤ m)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      (lweModSwitchOdd (2 * 2 ^ m) ct_in).phase (fun i => (s_in i : ZMod (2 * 2 ^ m))) =
        (μ_ms : ZMod (2 * 2 ^ m)) ∧
      |(μ_ms : ℚ) - (2 * 2 ^ m : ℚ) / q * μ_q| ≤ 1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)| ∧
      (autPBS b_g b_ak b_ks abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (μ_ms : ZMod (2 * 2 ^ m)) + (e_out : ZMod q) ∧
      |e_out| ≤ (autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hQ_pos : 0 < 2 * 2 ^ m := by positivity
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitchOdd_error_le (NeZero.pos q) (Q := 2 * 2 ^ m)
    s_in ct_in μ_q hct
  set ct_ms := lweModSwitchOdd (2 * 2 ^ m) ct_in
  have ha : ∀ i, ct_ms.mask i = 0 ∨ Odd (ct_ms.mask i).val :=
    lweModSwitchOdd_mask_zero_or_odd hQ_pos ⟨2 ^ m, by ring⟩ ct_in
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_autBlindRotate hm b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in
    abk e₀ e₁ e₅ e_neg habk he₀ he₁ he₅ he_neg ct_ms.mask ct_ms.body ha (testPoly f)
  set acc := autBlindRotate b_g b_ak abk ct_ms.mask ct_ms.body (testPoly f)
  refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph,
    by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hms_bd, ?_, ?_⟩
  · have hbr0 : (acc.phase S).coeffs 0 =
        f (μ_ms : ZMod (2 * 2 ^ m)) + (castPoly e_br).coeffs 0 := by
      rw [hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
        coeffs_zero_negacyclicMonomial_mul_testPoly f hf]
      have : ct_ms.body - ∑ i : Fin n, ct_ms.mask i * (s_in i : ZMod (2 * 2 ^ m)) =
          (μ_ms : ZMod (2 * 2 ^ m)) := by
        simpa [LWECiphertext.phase, dotProduct] using hms_ph
      rw [this]
    rw [autPBS, phase_lweKeySwitch b_ks hq_ks _ S.coeffs ksk e_ksk hksk, phase_sampleExtract, hbr0,
      coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
    ring
  · have hodd_le : countOdd ct_ms.mask ≤ n := by
      simpa only [countOdd, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin n => Odd (ct_ms.mask i).val)
    have hbr_n : autBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak (countOdd ct_ms.mask) ≤
        autBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n := by
      simp only [autBRNoiseBound]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hodd_le) _
    have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
    have hbr0_bd : |e_br.coeffs 0| ≤
        (autBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n : ℤ) :=
      (hbr_bd 0).trans (by exact_mod_cast hbr_n)
    simp only [autPBSNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      at hks_bd hbr0_bd ⊢
    linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]

/-- **End-to-end automorphic PBS correctness (`autPBS_correct`)**: under a flatness radius
`tol + 1 / 2 + ∑ i, |(s_in i : ℚ)|` around `mSlot`, `autPBS` refreshes `ct_in` to an LWE encryption
of `f mSlot` with input-independent noise bounded by `autPBSNoiseBound`. -/
theorem autPBS_correct {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q] (hm : 1 ≤ m)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct_in : LWECiphertext n q) (mSlot : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * μ_q - ((mSlot.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    ∃ e_out : ℤ,
      (autPBS b_g b_ak b_ks abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f mSlot + (e_out : ZMod q) ∧
      |e_out| ≤ (autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ :=
    phase_autPBS hm b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak hq_ks S s_in abk e₀ e₁ e₅ e_neg
      habk he₀ he₁ he₅ he_neg ksk e_ksk hksk he_ksk f hf ct_in μ_q hct
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms mSlot
    ((2 * 2 ^ m : ℚ) / q * μ_q) tol (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htol)
  exact ⟨e_out, by rwa [hwrap, hflat δ hδ] at hpbs_ph, hpbs_bd⟩

/-- **End-to-end automorphic PBS decoding correctness (`autPBS_decode_correct`)**: under the strict
noise budget `2 * p * autPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, nearest-integer decoding
`ZMod.modulusSwitch p` recovers `outMsg : ZMod p` from `autPBS ... ct_in`. -/
theorem autPBS_decode_correct {m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero p] (hm : 1 ≤ m)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : IsAutBootKey b_g b_ak S s_in abk e₀ e₁ e₅ e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct_in : LWECiphertext n q) (mSlot : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * μ_q - ((mSlot.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p ((autPBS b_g b_ak b_ks abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)))
      = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ :=
    autPBS_correct hm b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak hq_ks S s_in abk e₀ e₁ e₅ e_neg
      habk he₀ he₁ he₅ he_neg ksk e_ksk hksk he_ksk f hf ct_in mSlot μ_q tol hct htol hflat
  rw [hpbs_ph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hpbs_bd hbudget

/-! ### 6. Inline Non-Vacuity and Boundary Witnesses -/

private def witABK {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) (e_val : Negacyclic ℤ (2 ^ m)) :
    AutBootKey m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => e_val) (fun _ => e_val)
  ak5 := kskEncrypt b_ak S (galoisAutomorph 5 odd_five S) (fun _ => 1 + negacyclicX)
    (fun _ => e_val)
  akNeg := kskEncrypt b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
    (fun _ => 1 + negacyclicX) (fun _ => e_val)

private theorem isAutBootKey_witABK {m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) (e_val : Negacyclic ℤ (2 ^ m)) :
    IsAutBootKey b_g b_ak S s_in (witABK (ℓ_g := ℓ_g) (ℓ_ak := ℓ_ak) b_g b_ak S s_in e_val)
      (fun _ _ => e_val) (fun _ _ => e_val) (fun _ => e_val) (fun _ => e_val) :=
  ⟨fun _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _,
    isKSK_kskEncrypt _ _ _ _ _⟩

private theorem abs_one_poly_le {d : ℕ} (i : Fin d) :
    |((1 : Negacyclic ℤ d).coeffs i)| ≤ (1 : ℕ) := by
  rw [Negacyclic.coeffs_one]; split_ifs <;> simp

private theorem wit_m3_flat :
    ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 2 + (1 / 2 + ∑ i : Fin 3,
      |((![1, -1, 0] : Fin 3 → ℤ) i : ℚ)|) →
      (if ((4 + (δ : ZMod (2 * 2 ^ 3))).val < 8) then (5461 : ZMod 16383) else -5461) =
        (if ((4 : ZMod (2 * 2 ^ 3)).val < 8) then 5461 else -5461) := by
  intro δ hδ
  have h1 : |δ| ≤ 3 := by
    have hsum : ∑ i : Fin 3, |((![1, -1, 0] : Fin 3 → ℤ) i : ℚ)| = 2 := by
      norm_num [Fin.sum_univ_three]
    rw [hsum] at hδ; exact_mod_cast (by linarith : |(δ : ℚ)| ≤ 3)
  have hval : (4 + (δ : ZMod (2 * 2 ^ 3))).val < 8 := by
    have h := abs_le.mp h1
    have heq : (4 + (δ : ZMod (2 * 2 ^ 3))) = ((4 + δ).toNat : ZMod 16) := by
      rw [show (4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) = ((4 + δ : ℤ) : ZMod 16) by
        push_cast; rfl, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  have h4 : (4 : ZMod (2 * 2 ^ 3)).val < 8 := by decide
  simp [hval, h4]

-- Witness 1a: Exact noiseless `decide +kernel` check of `autBlindRotate` at `m = 2`
-- (`d = 4, q = 17, n = 2, b = 3, ℓ = 2`) with ternary secret `![1, -1]`, odd masks in both cosets
-- `a = ![5, 3]`, `b = 3`, nontrivial negacyclic LUT, non-constant `S = 1 + X`, and nonzero masks.
private example :
    let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
    let s_in : Fin 2 → ℤ := ![1, -1]
    let a : Fin 2 → ZMod (2 * 2 ^ 2) := ![5, 3]
    let b : ZMod (2 * 2 ^ 2) := 3
    let f : ZMod (2 * 2 ^ 2) → ZMod 17 := fun k =>
      if k.val < 4 then ((k.val + 1 : ℕ) : ZMod 17) else -((k.val - 4 + 1 : ℕ) : ZMod 17)
    let abk := witABK (ℓ_g := 2) (ℓ_ak := 2) 3 3 S s_in 0
    let ct := autBlindRotate 3 3 abk a b (testPoly f)
    let expected := negacyclicMonomial (2 * 2 ^ 2 - (b - ∑ i, a i * (s_in i : ZMod _)).val) *
      testPoly f
    ct.phase S = expected ∧ expected ≠ 0 ∧ countOdd a = 2 := by
  simp only [autBlindRotate, negCosetWalk, posCosetWalk, mulBucket, witABK, kskEncrypt,
    rgswEncrypt_maskPart, rgswEncrypt_bodyPart, rgswExternalProduct_eq, automorphKeySwitch,
    keySwitch, keySwitchWith]
  decide +kernel

-- Witness 1b: Non-vacuous nonzero-error (`e = 1`) `decide +kernel` check at `m = 2`
-- (`d = 4, q = 1009, b = 1, ℓ = 10`), where `2 * autBRNoiseBound = 720 < 1009`.
private example :
    let S : Negacyclic (ZMod 1009) (2 ^ 2) := 1 + negacyclicX
    let s_in : Fin 2 → ℤ := ![1, -1]
    let a : Fin 2 → ZMod (2 * 2 ^ 2) := ![5, 3]
    let b : ZMod (2 * 2 ^ 2) := 3
    let f : ZMod (2 * 2 ^ 2) → ZMod 1009 := fun k =>
      if k.val < 4 then ((k.val + 1 : ℕ) : ZMod 1009) else -((k.val - 4 + 1 : ℕ) : ZMod 1009)
    let abk := witABK (ℓ_g := 10) (ℓ_ak := 10) 1 1 S s_in 1
    let ct := autBlindRotate 1 1 abk a b (testPoly f)
    let expected := negacyclicMonomial (2 * 2 ^ 2 - (b - ∑ i, a i * (s_in i : ZMod _)).val) *
      testPoly f
    let diff := ct.phase S - expected
    2 * autBRNoiseBound 2 1 10 1 1 10 1 (countOdd a) < 1009 ∧
    diff ≠ 0 ∧
    (∀ i : Fin (2 ^ 2), |(diff.coeffs i).valMinAbs| ≤
      autBRNoiseBound 2 1 10 1 1 10 1 (countOdd a)) := by
  simp only [autBlindRotate, negCosetWalk, posCosetWalk, mulBucket, witABK, kskEncrypt,
    rgswEncrypt_maskPart, rgswEncrypt_bodyPart, rgswExternalProduct_eq, automorphKeySwitch,
    keySwitch, keySwitchWith]
  decide +kernel

-- Witness 2: Non-collapsed joint-satisfiability instantiation (not an independent numeric
-- evaluation) directly instantiating `phase_autBlindRotate`, `phase_autPBS`, `autPBS_correct`,
-- and `autPBS_decode_correct` at `m = 3` (`d = 8, 2d = 16, n = 3`), ternary `s_in = ![1, -1, 0]`,
-- `p = 3`, `q = 16383 = 3 * 5461`, `b = 1, ℓ = 14`, `B_rgsw = B_ak = B_lweks = 1`, nonzero `S`,
-- nonzero masks, and `4093 = 4 * (q / 16) + 1` (nonzero input noise `e_in = 1`, also testing a
-- negative representative `μ_q = -12290 = 4093 - q` with `k = -1` in `htol`).
private example :
    let q := 16383
    let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
    let s_in : Fin 3 → ℤ := ![1, -1, 0]
    let abk := witABK (ℓ_g := 14) (ℓ_ak := 14) 1 1 S s_in 1
    let ksk : LWEKeySwitchKey (2 ^ 3) 3 q 14 :=
      ⟨fun j r => ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
        (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + (1 : ℤ)⟩⟩
    let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
    let ct_in : LWECiphertext 3 q :=
      ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
        ((4093 : ℤ) : ZMod q)⟩
    (∃ e_br : Negacyclic ℤ (2 ^ 3),
      (autBlindRotate 1 1 abk ![5, 3, 0] 4 (testPoly f)).phase S =
        negacyclicMonomial (2 * 2 ^ 3 -
          (4 - ∑ i : Fin 3, (![5, 3, 0] : Fin 3 → ZMod (2 * 2 ^ 3)) i *
            (s_in i : ZMod (2 * 2 ^ 3))).val) * testPoly f + castPoly e_br ∧
      ∀ i, |e_br.coeffs i| ≤
        autBRNoiseBound 3 1 14 1 1 14 1 (countOdd (![5, 3, 0] : Fin 3 → ZMod (2 * 2 ^ 3)))) ∧
    (∃ μ_ms e_out : ℤ,
      (lweModSwitchOdd (2 * 2 ^ 3) ct_in).phase (fun i => (s_in i : ZMod (2 * 2 ^ 3))) =
        (μ_ms : ZMod (2 * 2 ^ 3)) ∧
      |(μ_ms : ℚ) - (2 * 2 ^ 3 : ℚ) / q * 4093| ≤ 1 / 2 + ∑ i : Fin 3, |(s_in i : ℚ)| ∧
      (autPBS 1 1 1 abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (μ_ms : ZMod (2 * 2 ^ 3)) + (e_out : ZMod q) ∧
      |e_out| ≤ (autPBSNoiseBound 3 3 1 14 1 1 14 1 1 14 1 : ℕ)) ∧
    (∃ e_out : ℤ,
      (autPBS 1 1 1 abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (4 : ZMod (2 * 2 ^ 3)) + (e_out : ZMod q) ∧
      |e_out| ≤ (autPBSNoiseBound 3 3 1 14 1 1 14 1 1 14 1 : ℕ)) ∧
    ZMod.modulusSwitch 3
      ((autPBS 1 1 1 abk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) = (1 : ZMod 3) := by
  have hf : IsNegacyclicLUT (2 ^ 3) 16383 (fun k => if k.val < 8 then 5461 else -5461) := by
    intro k; fin_cases k <;> decide
  have hksk : IsLWEKeySwitchKey (ℓ_ks := 14) 1
      (fun i => ((![1, -1, 0] : Fin 3 → ℤ) i : ZMod 16383))
      ((1 + negacyclicX : Negacyclic (ZMod 16383) (2 ^ 3)).coeffs)
      ⟨fun j r => ⟨![1, 1, 1],
        (![1, 1, 1] : Fin 3 → ZMod 16383) ⬝ᵥ (fun i => ((![1, -1, 0] : Fin 3 → ℤ) i : ZMod 16383)) +
          (2 ^ (r.val * 1) : ZMod 16383) *
            (1 + negacyclicX : Negacyclic (ZMod 16383) (2 ^ 3)).coeffs j + (1 : ℤ)⟩⟩
      (fun _ _ => 1) := by
    intro _ r; simp [LWECiphertext.phase]; ring
  have htol_neg : ∃ k : ℤ, |(2 * 2 ^ 3 : ℚ) / 16383 * (-12290 : ℤ) -
      (((4 : ZMod (2 * 2 ^ 3)).val : ℚ) + (k : ℚ) * (2 * 2 ^ 3 : ℚ))| ≤ 1 / 2 :=
    ⟨-1, by
      have h4 : (4 : ZMod (2 * 2 ^ 3)).val = 4 := by decide
      rw [h4]
      norm_num⟩
  have hct_neg : (((4093 : ℤ) : ZMod 16383)) = ((-12290 : ℤ) : ZMod 16383) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact phase_autBlindRotate (by decide) 1 1 1 1 (by decide) (by decide) _ _ _ _ _ _ _
      (isAutBootKey_witABK 1 1 _ _ 1) (fun _ _ => abs_one_poly_le) (fun _ _ => abs_one_poly_le)
      (fun _ => abs_one_poly_le) (fun _ => abs_one_poly_le) ![5, 3, 0] 4 (by decide) _
  · exact phase_autPBS (by decide) 1 1 1 1 1 1 (by decide) (by decide) (by decide) _ _ _ _ _ _ _
      (isAutBootKey_witABK 1 1 _ _ 1) (fun _ _ => abs_one_poly_le) (fun _ _ => abs_one_poly_le)
      (fun _ => abs_one_poly_le) (fun _ => abs_one_poly_le) _ _ hksk (fun _ _ => by simp)
      _ hf _ 4093 (by simp [LWECiphertext.phase])
  · exact autPBS_correct (by decide) 1 1 1 1 1 1 (by decide) (by decide) (by decide) _ _ _ _ _ _ _
      (isAutBootKey_witABK 1 1 _ _ 1) (fun _ _ => abs_one_poly_le) (fun _ _ => abs_one_poly_le)
      (fun _ => abs_one_poly_le) (fun _ => abs_one_poly_le) _ _ hksk (fun _ _ => by simp)
      _ hf _ (4 : ZMod (2 * 2 ^ 3)) (-12290) (1 / 2)
      (by simp only [LWECiphertext.phase, add_sub_cancel_left]; exact hct_neg)
      htol_neg wit_m3_flat
  · exact autPBS_decode_correct (m := 3) (q := 16383) (p := 3) (by decide) 1 1 1 1 1 1
      (by decide) (by decide) (by decide) _ _ _ _ _ _ _ (isAutBootKey_witABK 1 1 _ _ 1)
      (fun _ _ => abs_one_poly_le) (fun _ _ => abs_one_poly_le)
      (fun _ => abs_one_poly_le) (fun _ => abs_one_poly_le) _ _ hksk (fun _ _ => by simp)
      _ hf _ (4 : ZMod (2 * 2 ^ 3)) (-12290) (1 / 2) (1 : ZMod 3)
      (by simp only [LWECiphertext.phase, add_sub_cancel_left]; exact hct_neg)
      htol_neg wit_m3_flat
      (by decide) (by decide)

-- Witness 3: Negative boundary checks (`m = 0` fails `1 ≤ m`, even `2 : ZMod 8` is outside both
-- odd cosets and causes `autBlindRotate` to disagree with the full-secret phase, and `q = 2, p = 3`
-- violates `hbudget`).
private example :
    let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
    let s_in : Fin 1 → ℤ := ![1]
    let a : Fin 1 → ZMod (2 * 2 ^ 2) := ![2]
    let tv : Negacyclic (ZMod 17) (2 ^ 2) :=
      Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
    let abk := witABK (ℓ_g := 2) (ℓ_ak := 2) 3 3 S s_in 0
    let ct := autBlindRotate 3 3 abk a 0 tv
    let expected := negacyclicMonomial (2 * 2 ^ 2 - (0 - a 0 * (s_in 0 : ZMod _)).val) * tv
    2 ^ 0 / 2 = 0 ∧
    ¬ Odd (2 : ZMod (2 * 2 ^ 2)).val ∧
    ct.phase S ≠ expected ∧
    ¬ (2 * 3 * autPBSNoiseBound 3 3 1 14 1 1 14 1 1 14 1 + 2 * (3 - 1) * (2 % 3) < 2) := by
  simp only [autBlindRotate, negCosetWalk, posCosetWalk, mulBucket, witABK, kskEncrypt,
    rgswEncrypt_maskPart, rgswEncrypt_bodyPart, rgswExternalProduct_eq, automorphKeySwitch,
    keySwitch, keySwitchWith]
  decide +kernel

end Cslib.Crypto.RLWE.TFHE
