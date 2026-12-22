/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# InspiRING Negacyclic Reversal, 2-KSK Galois Trace Chain, and Ring Packing

Core algebraic primitives, offline CRS preprocessing, single-addition online packing, and
deterministic `ℓ_∞` noise bounds for the two-key-switching-key InspiRING LWE-to-RLWE ring-packing
construction over `R_q = ℤ_q[X] / (X^d + 1)` (`d = 2^m`, `1 ≤ m`, odd modulus `q`), stacked on
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **Negacyclic reversal & LWE inner-product embedding** (`negacyclicRev`, `negacyclicRevInv`,
   `negacyclicRevEquiv`, `rotMatrix_zero_eq_negacyclicRevInv`, `coeffs_zero_negacyclicRev_mul`):
   maps a coefficient vector `a : Fin d → R` to `coeffs 0 = a 0`, `coeffs j = -a (d - j)` for
   `1 ≤ j < d`, matching row `0` of `rotMatrix` and realizing
   `(negacyclicRev a * s).coeffs 0 = a ⬝ᵥ s.coeffs`.
2. **2-KSK key bundle & Horner Galois trace chain** (`KeyBundle`, `IsKeyBundle`, `fiveChainSteps`,
   `fiveChainNoise`, `fiveChainSteps_phase`, `abs_fiveChainNoise_le`, `traceChain2KSK`,
   `traceChain2KSKNoise`, `traceChain2KSK_phase`, `abs_traceChain2KSKNoise_le`): uses only two
   automorphism key-switching keys `(ksk5, kskNeg)` for `τ_5` and `τ_{2d - 1}` generating
   `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`), evaluating the full Galois trace
   `(2^m : ZMod q) • p_0` with sharp linear-in-`d` key-switching noise
   `(2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`.
3. **Shared LWE query format, offline CRS preprocessing, and single-addition online packing**
   (`LWEQueries`, `encryptLWEQueries`, `preprocessPack`, `pack`, `phase_pack`, `packNoise`,
   `packNoiseBound`, `pack_phase`, `pack_phase_encryptLWEQueries`, `abs_packNoise_le`): for
   `1 ≤ m`, odd `q`, and `q ≤ 2 ^ (ℓ * b)`, recovers the exact packed phase
   `ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) + castPoly (packNoise b a kb e5 eNeg)` with
   `‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` using a single online
   polynomial addition.

## Scope

This module proves deterministic algebraic phase recovery and worst-case `ℓ_∞` noise bounds for the
InspiRING 2-KSK trace chain, offline CRS preprocessing, and online ring packing given
caller-supplied `IsKeyBundle` parameters (`1 ≤ m`, odd `q`, `q ≤ 2 ^ (ℓ * b)`). Fixed-query
pseudorandomness lives in `CslibFrontier.Crypto.Computational.RLWE.InspiRING`. It does not
construct a full PIR protocol, sampled-noise decryption failure bounds, or uniform polynomial
runtime certificates; full PIR/FHE scheme objectives are tracked in
[roadmap/cryptography.md](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.negacyclicRev`, `Cslib.Crypto.RLWE.InspiRING.negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.negacyclicRevEquiv`,
  `Cslib.Crypto.RLWE.InspiRING.negacyclicRevFinEquiv`: negacyclic reversal, its inverse bijection,
  and its index involution on `Fin d`.
* `Cslib.Crypto.RLWE.InspiRING.KeyBundle`, `Cslib.Crypto.RLWE.InspiRING.IsKeyBundle`: two-key
  InspiRING automorphism key bundle `(ksk5, kskNeg)` and its integer-error invariant.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps`, `Cslib.Crypto.RLWE.InspiRING.fiveChainNoise`,
  `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK`, `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKNoise`:
  Horner `⟨5⟩`-accumulation chain and full two-KSK Galois trace chain with exact integer noise.
* `Cslib.Crypto.RLWE.InspiRING.LWEQueries`, `Cslib.Crypto.RLWE.InspiRING.encryptLWEQueries`:
  structured batch of `Q` scalar LWE ciphertexts and modular-error encryption.
* `Cslib.Crypto.RLWE.InspiRING.preprocessPack`, `Cslib.Crypto.RLWE.InspiRING.pack`: offline
  mask-only CRS preprocessing and single-addition online packing.
* `Cslib.Crypto.RLWE.InspiRING.packNoise`, `Cslib.Crypto.RLWE.InspiRING.packNoiseBound`: exact
  integer packing noise polynomial and closed-form sharp `ℓ_∞` bound.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.rotMatrix_zero_eq_negacyclicRevInv`,
  `Cslib.Crypto.RLWE.InspiRING.rotMatrix_negacyclicRev_eq_transpose`,
  `Cslib.Crypto.RLWE.InspiRING.coeffs_negacyclicRev_revFin`,
  `Cslib.Crypto.RLWE.InspiRING.coeffs_zero_negacyclicRev_mul`: `rotMatrix` transpose/row-`0`
  identities and LWE inner-product embedding.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainSteps_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_fiveChainNoise_le`: exact phase and linear-in-`steps` `ℓ_∞`
  noise bound for the Horner `⟨5⟩`-chain.
* `Cslib.Crypto.RLWE.InspiRING.traceChain2KSK_phase`,
  `Cslib.Crypto.RLWE.InspiRING.abs_traceChain2KSKNoise_le`: exact full Galois trace phase and
  sharp linear-in-`d` `ℓ_∞` noise bound for `1 ≤ m`.
* `Cslib.Crypto.RLWE.InspiRING.phase_pack`: additive online phase update of `pack`.
* `Cslib.Crypto.RLWE.InspiRING.pack_phase`,
  `Cslib.Crypto.RLWE.InspiRING.pack_phase_encryptLWEQueries`: exact packed-phase identity for
  arbitrary `(a, b_vec)` and for `encryptLWEQueries`.
* `Cslib.Crypto.RLWE.InspiRING.abs_packNoise_le`: sharp `ℓ_∞` packing noise bound.

## References

Background references for InspiRING 2-KSK ring packing and RLWE trace conversion (primary PDFs were
not locally inspected for internal theorem/section locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

/-! ## Negacyclic Reversal and 2-KSK Galois Trace Chain -/

section

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Negacyclic Reversal and LWE Inner-Product Embedding -/

/-- Inverse reversal on coefficient vectors `Fin d → R`: sends `p` to `0 ↦ p 0` and
`j ↦ -p (d - j)` for `1 ≤ j < d`. Matches row `0` of `rotMatrix p`. -/
@[expose] def negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (p : Fin d → R) : Fin d → R :=
  fun j => if h : j.val = 0 then p j else -p ⟨d - j.val, by omega⟩

/-- Negacyclic reversal of a coefficient vector `a : Fin d → R` into `Negacyclic R d`:
`coeffs 0 = a 0` and `coeffs j = -a (d - j)` for `1 ≤ j < d`. -/
@[expose] def negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) : Negacyclic R d :=
  Negacyclic.ofCoeffs (negacyclicRevInv a)

@[simp] theorem coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (j : Fin d) :
    (negacyclicRev a).coeffs j =
      if h : j.val = 0 then a j else -a ⟨d - j.val, by omega⟩ := rfl

/-- `negacyclicRevInv` is an involution on coefficient vectors `Fin d → R`. -/
theorem negacyclicRevInv_involutive {R : Type*} [Ring R] {d : ℕ} :
    Function.Involutive (negacyclicRevInv (R := R) (d := d)) := by
  intro a
  funext j
  simp only [negacyclicRevInv]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hsub : d - j.val ≠ 0 := by omega
    simp only [dite_eq_right h0, dite_eq_right hsub, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

@[simp] theorem negacyclicRevInv_coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ}
    (a : Fin d → R) :
    negacyclicRevInv (negacyclicRev a).coeffs = a :=
  negacyclicRevInv_involutive a

@[simp] theorem negacyclicRev_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ}
    (p : Negacyclic R d) :
    negacyclicRev (negacyclicRevInv p.coeffs) = p :=
  Negacyclic.ext_iff.mpr (negacyclicRevInv_involutive p.coeffs)

/-- Bijection `(Fin d → R) ≃ Negacyclic R d` given by negacyclic reversal. -/
@[expose] def negacyclicRevEquiv (R : Type*) [Ring R] (d : ℕ) :
    (Fin d → R) ≃ Negacyclic R d where
  toFun := negacyclicRev
  invFun p := negacyclicRevInv p.coeffs
  left_inv := negacyclicRevInv_coeffs_negacyclicRev
  right_inv := negacyclicRev_negacyclicRevInv

@[simp] theorem negacyclicRev_zero {R : Type*} [Ring R] {d : ℕ} :
    negacyclicRev (0 : Fin d → R) = 0 := by
  ext j
  simp [negacyclicRev, negacyclicRevInv]

theorem negacyclicRev_add {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) :
    negacyclicRev (a + b) = negacyclicRev a + negacyclicRev b := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_add, Pi.add_apply]
  split_ifs <;> abel

theorem negacyclicRev_neg {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    negacyclicRev (-a) = -negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_neg, Pi.neg_apply]
  split_ifs <;> abel

theorem negacyclicRev_smul {R : Type*} [Ring R] {d : ℕ} (c : R) (a : Fin d → R) :
    negacyclicRev (c • a) = c • negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_neg]

/-- Row `0` of `rotMatrix p` equals `negacyclicRevInv p`. -/
theorem rotMatrix_zero_eq_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (p : Fin d → R) (j : Fin d) :
    rotMatrix p ⟨0, Nat.pos_of_ne_zero hd⟩ j = negacyclicRevInv p j := by
  simp only [rotMatrix, Matrix.of_apply, negacyclicRevInv]
  by_cases h0 : j.val = 0
  · rw [dite_eq_left (by omega : j.val ≤ 0), dite_eq_left h0]
    exact congrArg p (Fin.ext (by simp [h0]))
  · rw [dite_eq_right (by omega : ¬ j.val ≤ 0), dite_eq_right h0]
    exact congrArg (fun x => -p x) (Fin.ext (by simp))

/-- Canonical index involution `i ↦ (if i = 0 then 0 else d - i)` on `Fin d` (coinciding with
`Equiv.neg (Fin d)` when `[NeZero d]` without requiring `NeZero d`). -/
def negacyclicRevFinEquiv (d : ℕ) : Fin d ≃ Fin d :=
  let f : Fin d → Fin d := fun i => if h : i.val = 0 then i else ⟨d - i.val, by omega⟩
  have hinv : Function.Involutive f := fun i => by
    by_cases h0 : i.val = 0
    · simp [f, h0]
    · have hne : d - i.val ≠ 0 := by omega
      simp only [f, dite_eq_right h0, dite_eq_right hne]
      refine Fin.ext ?_
      dsimp
      omega
  ⟨f, f, hinv, hinv⟩

/-- At index `0`, `negacyclicRevFinEquiv` fixes `0`. -/
@[simp] theorem negacyclicRevFinEquiv_val_zero {d : ℕ} {i : Fin d} (h0 : i.val = 0) :
    negacyclicRevFinEquiv d i = i := by
  simp [negacyclicRevFinEquiv, h0]

/-- At nonzero index `i`, `(negacyclicRevFinEquiv d i).val = d - i.val`. -/
theorem negacyclicRevFinEquiv_val_ne_zero {d : ℕ} {i : Fin d} (h0 : i.val ≠ 0) :
    (negacyclicRevFinEquiv d i).val = d - i.val := by
  simp [negacyclicRevFinEquiv, h0]

/-- `negacyclicRevFinEquiv d` is an involution. -/
theorem negacyclicRevFinEquiv_involutive (d : ℕ) :
    Function.Involutive (negacyclicRevFinEquiv d) := by
  exact (negacyclicRevFinEquiv d).left_inv

/-- `negacyclicRevFinEquiv d` is its own inverse. -/
@[simp] theorem negacyclicRevFinEquiv_symm (d : ℕ) :
    (negacyclicRevFinEquiv d).symm = negacyclicRevFinEquiv d := by
  rfl

/-- Evaluating `(negacyclicRev a).coeffs` at `negacyclicRevFinEquiv d i` yields `a i` for `i = 0`
and `-a i` for `i ≠ 0`. -/
theorem coeffs_negacyclicRev_revFin {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (i : Fin d) :
    (negacyclicRev a).coeffs (negacyclicRevFinEquiv d i) =
      if i.val = 0 then a i else -a i := by
  by_cases h0 : i.val = 0
  · rw [negacyclicRevFinEquiv_val_zero h0, coeffs_negacyclicRev, dite_eq_left h0, ite_eq_left h0]
  · have hne : (negacyclicRevFinEquiv d i).val ≠ 0 := by
      rw [negacyclicRevFinEquiv_val_ne_zero h0]
      omega
    have hidx : (⟨d - (negacyclicRevFinEquiv d i).val, by omega⟩ : Fin d) = i := by
      ext
      simp only [negacyclicRevFinEquiv_val_ne_zero h0]
      omega
    rw [coeffs_negacyclicRev, dite_eq_right hne, hidx, ite_eq_right h0]

/-- `rotMatrix (negacyclicRev a).coeffs` is the matrix transpose `(rotMatrix a)ᵀ` for any
coefficient ring `R`. -/
theorem rotMatrix_negacyclicRev_eq_transpose {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    rotMatrix (negacyclicRev a).coeffs = (rotMatrix a)ᵀ := by
  ext k j
  simp only [Matrix.transpose_apply, rotMatrix, Matrix.of_apply, coeffs_negacyclicRev]
  by_cases hjk : j.val ≤ k.val
  · rw [dite_eq_left hjk]
    by_cases hkj : k.val ≤ j.val
    · have h0 : k.val - j.val = 0 := by omega
      rw [dite_eq_left h0, dite_eq_left hkj]
      refine congrArg a (Fin.ext ?_)
      dsimp
      omega
    · have hne0 : k.val - j.val ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_right hkj]
      refine congrArg (fun x => -a x) (Fin.ext ?_)
      dsimp
      omega
  · have hkj : k.val ≤ j.val := by omega
    have hne0 : d + k.val - j.val ≠ 0 := by omega
    rw [dite_eq_right hjk, dite_eq_right hne0, dite_eq_left hkj, neg_neg]
    refine congrArg a (Fin.ext ?_)
    dsimp
    omega

/-- Negacyclic inner-product embedding: the constant coefficient of `negacyclicRev a * s` equals
the LWE dot product `a ⬝ᵥ s.coeffs`. -/
theorem coeffs_zero_negacyclicRev_mul {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (a : Fin d → R) (s : Negacyclic R d) :
    (negacyclicRev a * s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = a ⬝ᵥ s.coeffs := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_zero_eq_negacyclicRevInv hd (negacyclicRev a).coeffs j,
    negacyclicRevInv_coeffs_negacyclicRev]

/-! ### 2-KSK Key Bundle and Galois Trace Chain -/

/-- Two-key-switching-key InspiRING key bundle: stores only `ksk5` (for `τ_5`) and `kskNeg`
(for `τ_{2d - 1}`), which generate `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`). -/
@[ext]
structure KeyBundle (d q ℓ : ℕ) where
  /-- Key-switching key from `τ_5(s)` back to `s`. -/
  ksk5 : KeySwitchKey d q ℓ
  /-- Key-switching key from `τ_{2d - 1}(s)` back to `s`. -/
  kskNeg : KeySwitchKey d q ℓ

/-- Valid base-`2^b` InspiRING 2-KSK key bundle invariant for secret `s` with integer KSK error
polynomials `(e5, eNeg)`. -/
@[expose] def IsKeyBundle {m q ℓ : ℕ} (b : ℕ) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ j : Fin ℓ,
    (kb.ksk5.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j)) ∧
  (∀ j : Fin ℓ,
    (kb.kskNeg.entries j).phase s =
      (2 ^ (j.val * b) : ZMod q) •
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s + castPoly (eNeg j))

/-- Horner `⟨5⟩`-automorphism accumulation chain of depth `steps`: applies `automorphKeySwitch`
for `τ_5` sequentially `steps` times, accumulating `∑_{e=0}^{steps} τ_{5^e}(ct)` with only `steps`
key-switching noise terms. -/
@[expose] def fiveChainSteps {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => ct
  | n + 1 =>
      ct + automorphKeySwitch b ℓ 5 odd_five ksk5 (fiveChainSteps b ℓ ksk5 ct n)

/-- Exact integer key-switching noise accumulated by `fiveChainSteps` over `ℤ`. -/
@[expose] def fiveChainNoise {d q : ℕ} (b ℓ : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d q) : ℕ → Negacyclic ℤ d
  | 0 => 0
  | n + 1 =>
      let prevCt := fiveChainSteps b ℓ ksk5 ct n
      let prevErr := fiveChainNoise b ℓ ksk5 e5 ct n
      galoisAutomorph 5 odd_five prevErr +
        polyDecomp b ℓ (galoisAutomorph 5 odd_five prevCt.mask) ⬝ᵥ e5

/-- Exact decryption phase of `fiveChainSteps` after `steps` iterations. -/
theorem fiveChainSteps_phase {d q ℓ : ℕ} [NeZero q] (b : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (ksk5 : KeySwitchKey d q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ d)
    (hksk5 : ∀ j : Fin ℓ,
      (ksk5.entries j).phase s =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph 5 odd_five s + castPoly (e5 j))
    (ct : Ciphertext d q) (steps : ℕ) :
    (fiveChainSteps b ℓ ksk5 ct steps).phase s =
      (∑ e : Fin (steps + 1),
        galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) -
        castPoly (fiveChainNoise b ℓ ksk5 e5 ct steps) := by
  induction steps with
  | zero =>
    simp [fiveChainSteps, fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainSteps, fiveChainNoise, Ciphertext.phase_add]
    have hks :
        (automorphKeySwitch b ℓ 5 odd_five ksk5 (fiveChainSteps b ℓ ksk5 ct n)).phase s =
          galoisAutomorph 5 odd_five ((fiveChainSteps b ℓ ksk5 ct n).phase s) -
            castPoly (polyDecomp b ℓ
              (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ e5) := by
      rw [phase_automorphKeySwitch b ℓ hq 5 odd_five s ksk5 (fun j => castPoly (e5 j)) hksk5]
      simp only [dotProduct, map_sum, map_mul]
    rw [hks, ih, map_sub, map_sum, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)), map_add]
    have hsum :
        (∑ e : Fin (n + 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) =
        ct.phase s +
          ∑ e : Fin (n + 1),
            galoisAutomorph 5 odd_five
              (galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, galoisAutomorph_one, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr _ _ (by rw [pow_succ']) _
    rw [hsum]
    ring

/-- Sharp linear-in-`steps` `ℓ_∞` noise bound for `fiveChainNoise` using base-`2^b` digit bound
`2^b - 1` and the `ℓ_∞` isometry of `τ_5`. -/
theorem abs_fiveChainNoise_le {m q ℓ B_ksk : ℕ} (b : ℕ) (ksk5 : KeySwitchKey (2 ^ m) q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m)) (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (steps : ℕ) (i : Fin (2 ^ m)) :
    |(fiveChainNoise b ℓ ksk5 e5 ct steps).coeffs i| ≤
      steps * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hcop5 : Nat.Coprime 5 (2 ^ m) := (Nat.coprime_two_right.mpr odd_five).pow_right m
  induction steps generalizing i with
  | zero =>
    simp [fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainNoise, Negacyclic.coeffs_add, Pi.add_apply]
    have hrot :
        |(galoisAutomorph 5 odd_five (fiveChainNoise b ℓ ksk5 e5 ct n)).coeffs i| ≤
        (n : ℤ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) :=
      abs_galoisAutomorph_le odd_five hcop5 ih i
    have hks :
        |(polyDecomp b ℓ (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ
            e5).coeffs i| ≤ ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk :=
      abs_dotProduct_le (abs_polyDecomp_le b ℓ _) he5 i
    have htri := abs_add_le
      ((galoisAutomorph 5 odd_five (fiveChainNoise b ℓ ksk5 e5 ct n)).coeffs i)
      ((polyDecomp b ℓ (galoisAutomorph 5 odd_five (fiveChainSteps b ℓ ksk5 ct n).mask) ⬝ᵥ
        e5).coeffs i)
    have hcast : (((n + 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk)) =
        (n : ℤ) * (ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk) +
          ℓ * 2 ^ m * ((2 ^ b - 1 : ℕ) : ℤ) * B_ksk := by
      push_cast
      ring
    linarith

/-- Two-KSK Galois trace chain: applies `automorphKeySwitch` for `τ_5` `(2^m / 2 - 1)` times
sequentially to form the `⟨5⟩`-sum, then adds `automorphKeySwitch` for `τ_{2d - 1}` using only
`kb.ksk5` and `kb.kskNeg`. -/
@[expose] def traceChain2KSK {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  sum5 + automorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) kb.kskNeg sum5

/-- Exact integer key-switching noise polynomial accumulated by `traceChain2KSK`. -/
@[expose] def traceChain2KSKNoise {m q ℓ : ℕ} (b : ℕ) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    Negacyclic ℤ (2 ^ m) :=
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let hneg := odd_two_mul_two_pow_sub_one m
  err5 + galoisAutomorph (2 * 2 ^ m - 1) hneg err5 +
    polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg

private theorem two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m / 2 - 1 + 1 = 2 ^ m / 2 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  omega

private theorem two_mul_two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ m / 2 - 1) + (2 ^ m / 2 - 1) + 1 = 2 ^ m - 1 := by
  have hge : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  omega

/-- Exact phase identity for `traceChain2KSK`: for `d = 2^m` (`1 ≤ m`) and `q ≤ 2 ^ (ℓ * b)`,
`traceChain2KSK` evaluates the full Galois trace `(2^m : ZMod q) • (ct.phase s)_0` minus
`castPoly (traceChain2KSKNoise ...)`. -/
theorem traceChain2KSK_phase {m q ℓ : ℕ} [NeZero q] (hm : 1 ≤ m) (b : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg) (ct : Ciphertext (2 ^ m) q) :
    (traceChain2KSK b kb ct).phase s =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((ct.phase s).coeffs ⟨0, Nat.two_pow_pos m⟩) -
        castPoly (traceChain2KSKNoise b kb e5 eNeg ct) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  have hsum5_phase :
      sum5.phase s =
        (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) - castPoly err5 := by
    rw [fiveChainSteps_phase b hq s kb.ksk5 e5 hkb.1 ct (2 ^ m / 2 - 1)]
    congr 1
    exact Fin.sum_congr'
      (fun e : Fin (2 ^ m / 2) => galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s))
      (two_pow_div_two_sub_one_add_one hm)
  have hks_neg :
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s =
        galoisAutomorph (2 * 2 ^ m - 1) hneg (sum5.phase s) -
          castPoly (polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg) := by
    rw [phase_automorphKeySwitch b ℓ hq (2 * 2 ^ m - 1) hneg s kb.kskNeg
      (fun j => castPoly (eNeg j)) hkb.2]
    simp only [dotProduct, map_sum, map_mul]
  have htrace_eq :
      (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) +
        galoisAutomorph (2 * 2 ^ m - 1) hneg
          (∑ e : Fin (2 ^ m / 2), galoisAutomorph (5 ^ e.val) odd_five.pow (ct.phase s)) =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((ct.phase s).coeffs ⟨0, Nat.two_pow_pos m⟩) := by
    rw [← sum_galoisAutomorph_five_neg_eq_const hm (ct.phase s), Fin.sum_univ_two, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => galoisAutomorph_congr _ _ (by simp) _
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr _ _ (by simp [mul_comm]) _
  simp only [traceChain2KSK, traceChain2KSKNoise, Ciphertext.phase_add]
  change sum5.phase s +
      (automorphKeySwitch b ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5).phase s = _
  rw [hks_neg, hsum5_phase, map_sub, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)),
    map_add, map_add, ← htrace_eq]
  ring

/-- Sharp linear-in-`d` `ℓ_∞` noise bound for `traceChain2KSK`:
`‖traceChain2KSKNoise‖_∞ ≤ (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` for `1 ≤ m`. -/
theorem abs_traceChain2KSKNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (i : Fin (2 ^ m)) :
    |(traceChain2KSKNoise b kb e5 eNeg ct).coeffs i| ≤
      (2 ^ m - 1 : ℕ) * (ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk) := by
  have hneg := odd_two_mul_two_pow_sub_one m
  have hcopNeg : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr hneg).pow_right m
  let Bks : ℤ := ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk
  let err5 := fiveChainNoise b ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let sum5 := fiveChainSteps b ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let errNeg := polyDecomp b ℓ (galoisAutomorph (2 * 2 ^ m - 1) hneg sum5.mask) ⬝ᵥ eNeg
  have herr5 (r : Fin (2 ^ m)) : |err5.coeffs r| ≤ ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    abs_fiveChainNoise_le b kb.ksk5 e5 he5 ct (2 ^ m / 2 - 1) r
  have hrot : |(galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    abs_galoisAutomorph_le hneg hcopNeg herr5 i
  have hks : |errNeg.coeffs i| ≤ Bks :=
    abs_dotProduct_le (abs_polyDecomp_le b ℓ _) heNeg i
  have hcount :
      (((2 ^ m / 2 - 1 : ℕ) + (2 ^ m / 2 - 1 : ℕ) + 1 : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) :=
    congrArg Nat.cast (two_mul_two_pow_div_two_sub_one_add_one hm)
  have hsum_eq :
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + Bks =
        ((2 ^ m - 1 : ℕ) : ℤ) * Bks := by
    rw [← hcount]
    push_cast
    ring
  change |(err5 + galoisAutomorph (2 * 2 ^ m - 1) hneg err5 + errNeg).coeffs i| ≤ _
  simp only [Negacyclic.coeffs_add, Pi.add_apply]
  linarith [abs_add_le (err5.coeffs i + (galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i)
      (errNeg.coeffs i),
    abs_add_le (err5.coeffs i) ((galoisAutomorph (2 * 2 ^ m - 1) hneg err5).coeffs i), herr5 i]

end

/-! ## Offline CRS Preprocessing and Online Ring Packing -/

section

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Shared LWE Query Ciphertexts -/

/-- A batch of `Q` scalar LWE ciphertexts `(masks, bodies)` in dimension `d` modulo `q`. -/
@[ext]
structure LWEQueries (Q d q : ℕ) where
  /-- Public LWE mask vectors `a_r ∈ (ZMod q)^d`. -/
  masks : Fin Q → Fin d → ZMod q
  /-- Ciphertext bodies `b_r ∈ ZMod q`. -/
  bodies : Fin Q → ZMod q

/-- Encrypt `Q` modular plaintexts `msg : Fin Q → ZMod q` under secret `s`, masks `a`, and modular
errors `e`: produces `{ masks := a, bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r }`. Shared
between packing correctness here and fixed-query pseudorandomness in
`CslibFrontier.Crypto.Computational.RLWE.InspiRING`. -/
@[expose] def encryptLWEQueries {Q d q : ℕ} (s : Negacyclic (ZMod q) d)
    (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) : LWEQueries Q d q where
  masks := a
  bodies := fun r => a r ⬝ᵥ s.coeffs + e r + msg r

/-! ### Offline CRS Preprocessing and Online Packing -/

/-- Offline CRS preprocessing: depends only on the CRS LWE masks
`a : Fin (2^m) → Fin (2^m) → ZMod q` and the 2-KSK key bundle `kb` (never on online LWE bodies).
Runs `traceChain2KSK` on `⟨(2^m)⁻¹ • negacyclicRev (a i), 0⟩`, scales slot `i` by `X^i`, and sums
mask and body components into a single preprocessed RLWE ciphertext. -/
@[expose] def preprocessPack {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) : Ciphertext (2 ^ m) q :=
  let slot (i : Fin (2 ^ m)) : Ciphertext (2 ^ m) q :=
    (traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
      (negacyclicMonomial i.val)
  { mask := ∑ i : Fin (2 ^ m), (slot i).mask
    body := ∑ i : Fin (2 ^ m), (slot i).body }

/-- Single-addition online InspiRING packing: combines offline preprocessed `pre` with online LWE
bodies `b_vec : Fin d → ZMod q` using one polynomial addition (zero NTTs, zero multiplications,
and zero key-switches online). -/
@[expose] def pack {d q : ℕ} (pre : Ciphertext d q) (b_vec : Fin d → ZMod q) : Ciphertext d q where
  mask := pre.mask
  body := Negacyclic.ofCoeffs b_vec + pre.body

/-- Online `pack` adds `Negacyclic.ofCoeffs b_vec` to `pre.phase s`. -/
theorem phase_pack {d q : ℕ} (s : Negacyclic (ZMod q) d) (pre : Ciphertext d q)
    (b_vec : Fin d → ZMod q) :
    (pack pre b_vec).phase s = Negacyclic.ofCoeffs b_vec + pre.phase s := by
  simp only [Ciphertext.phase, pack]
  ring

/-- Exact integer packing noise polynomial over `Negacyclic ℤ (2^m)` induced by `preprocessPack`
(independent of the online bodies `b_vec`). -/
@[expose] def packNoise {m q ℓ : ℕ} (b : ℕ) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) :
    Negacyclic ℤ (2 ^ m) :=
  -∑ i : Fin (2 ^ m),
    negacyclicMonomial i.val *
      traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩

/-- Closed-form sharp `ℓ_∞` packing noise bound
`2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk`. -/
@[expose] def packNoiseBound (m b ℓ B_ksk : ℕ) : ℕ :=
  2 ^ m * (2 ^ m - 1) * ℓ * 2 ^ m * (2 ^ b - 1) * B_ksk

private theorem two_pow_mul_inv_eq_one_of_odd {m q : ℕ} (hq : Odd q) :
    (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := by
  have hunit : IsUnit (2 ^ m : ZMod q) := by
    have hcop : Nat.Coprime (2 ^ m) q := (Nat.coprime_two_left.mpr hq).pow_left m
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime (2 ^ m) q).mpr hcop
  exact ZMod.mul_inv_of_unit (2 ^ m : ZMod q) hunit

/-- Exact InspiRING packed-phase identity: for `d = 2^m` (`1 ≤ m`), odd modulus `q`, and
`q ≤ 2 ^ (ℓ * b)`, packing `(a, b_vec)` via `preprocessPack` and `pack` yields decryption phase
`Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) + castPoly (packNoise ...)`. -/
theorem pack_phase {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q) (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b_vec : Fin (2 ^ m) → ZMod q) :
    (pack (preprocessPack b a kb) b_vec).phase s =
      Negacyclic.ofCoeffs (fun i => b_vec i - a i ⬝ᵥ s.coeffs) +
        castPoly (packNoise b a kb e5 eNeg) := by
  have : NeZero q := ⟨by rcases hq_odd with ⟨k, rfl⟩; omega⟩
  have hd : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := two_pow_mul_inv_eq_one_of_odd hq_odd
  have hpre :
      (preprocessPack b a kb).phase s =
        Negacyclic.ofCoeffs (fun i => -(a i ⬝ᵥ s.coeffs)) +
          castPoly (packNoise b a kb e5 eNeg) := by
    have hsum_ph :
        (preprocessPack b a kb).phase s =
          ∑ i : Fin (2 ^ m),
            ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
              (negacyclicMonomial i.val)).phase s := by
      simp only [Ciphertext.phase, preprocessPack, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hsum_ph]
    have hterm (i : Fin (2 ^ m)) :
        ((traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
          (negacyclicMonomial i.val)).phase s =
        (-(a i ⬝ᵥ s.coeffs)) • negacyclicMonomial i.val -
          castPoly (negacyclicMonomial i.val *
            traceChain2KSKNoise b kb e5 eNeg ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩) := by
      rw [Ciphertext.phase_mulConst, traceChain2KSK_phase hm b hq_decomp s kb e5 eNeg hkb]
      have hct0 :
          (Ciphertext.phase s ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).coeffs
              ⟨0, Nat.two_pow_pos m⟩ =
            -((2 ^ m : ZMod q)⁻¹ * (a i ⬝ᵥ s.coeffs)) := by
        simp only [Ciphertext.phase, zero_sub, smul_mul_assoc, Negacyclic.coeffs_neg,
          Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          coeffs_zero_negacyclicRev_mul hd]
      have hcast_mon :
          castPoly (q := q) (negacyclicMonomial (d := 2 ^ m) i.val) = negacyclicMonomial i.val :=
        mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) i.val
      rw [hct0, mul_sub, map_mul, hcast_mon]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_assoc, hinv, one_mul,
        mul_smul_comm, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, packNoise, map_neg, map_sum, sub_eq_add_neg]
    congr 1
    simpa only [Negacyclic.coeffs_ofCoeffs] using
      (eq_sum_coeffs_smul_negacyclicMonomial
        (Negacyclic.ofCoeffs (fun i : Fin (2 ^ m) => -(a i ⬝ᵥ s.coeffs)))).symm
  rw [phase_pack, hpre, ← add_assoc]
  congr 1
  ext i
  simp [sub_eq_add_neg]

/-- Packing `qs := encryptLWEQueries s a e msg` recovers `Negacyclic.ofCoeffs (e + msg)` plus
`castPoly (packNoise b a kb e5 eNeg)`. -/
theorem pack_phase_encryptLWEQueries {m q ℓ : ℕ} (hm : 1 ≤ m) (hq_odd : Odd q)
    (b : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : KeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsKeyBundle b s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (e msg : Fin (2 ^ m) → ZMod q) :
    let qs := encryptLWEQueries s a e msg
    (pack (preprocessPack b qs.masks kb) qs.bodies).phase s =
      Negacyclic.ofCoeffs (fun i => e i + msg i) + castPoly (packNoise b a kb e5 eNeg) := by
  dsimp only [encryptLWEQueries]
  rw [pack_phase hm hq_odd b hq_decomp s kb e5 eNeg hkb]
  congr 2
  funext i
  ring

/-- Sharp `ℓ_∞` noise bound for InspiRING packing:
`‖packNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * (2^b - 1) * B_ksk` whenever `1 ≤ m` and both KSK
error vectors are bounded by `B_ksk`. -/
theorem abs_packNoise_le {m q ℓ B_ksk : ℕ} (hm : 1 ≤ m) (b : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (kb : KeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (i : Fin (2 ^ m)) :
    |(packNoise b a kb e5 eNeg).coeffs i| ≤ packNoiseBound m b ℓ B_ksk := by
  simp only [packNoise, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg,
    Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    abs_negacyclicMonomial_mul_le j.val
      (abs_traceChain2KSKNoise_le hm b kb e5 eNeg he5 heNeg _) i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, packNoiseBound]
  push_cast
  exact le_of_eq (by ring)

end

end Cslib.Crypto.RLWE.InspiRING
