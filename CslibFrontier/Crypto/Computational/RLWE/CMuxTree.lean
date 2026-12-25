/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RGSW
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism

import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Binary CMux Tree and RGSW Monomial Folding

Builds two algebraic RLWE-RGSW constructions on top of
`CslibFrontier.Crypto.Computational.RLWE.RGSW` and
`CslibFrontier.Crypto.Computational.RLWE.Automorphism`:

1. **Binary CMux tree** (`cmuxTree`, `phase_cmuxTree_bits`, `cmuxTree_correct_and_noise_le`):
   depth-`k` binary selection over `2 ^ k` arbitrary RLWE ciphertexts using `k` Boolean RGSW
   selector ciphertexts indexed by `Cslib.BitString.equivFin`, preserving the selected leaf's
   phase up to additive integer noise `≤ k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)` with no phase or
   noise hypotheses on unselected leaves.
2. **Monomial folding** (`strided_lt`, `coeffs_negacyclicMonomial_shift_inv`,
   `ofCoeffs_eq_sum_strided`, `rgswExternalProduct_monomialFold_correct`): extracting slot
   `rStar : Fin t` from a `t`-strided packed RLWE ciphertext into coefficients `0 .. (d / t - 1)`
   via a single RGSW external product with `X^(2 * d - rStar * (d / t))`.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds over `Negacyclic (ZMod q) d`; no computational security proof (IND-CPA / RLWE
distinguishing reduction), primary-source internal PDF section/theorem locators, or
`register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.cmuxTree`, `Cslib.Crypto.RLWE.cmuxTreeImpl`: depth-`k` binary CMux selection
  tree and its bottom-up materialized compiler backend.

## Main results

* `Cslib.Crypto.RLWE.cmuxTree_eq_cmuxTreeImpl`: `@[csimp]` compiler-replacement equality for
  `cmuxTree`.

* `Cslib.Crypto.RLWE.phase_cmuxTree_bits`, `Cslib.Crypto.RLWE.cmuxTree_correct_and_noise_le`:
  depth-`k` CMux tree pure phase selection (via `Cslib.BitString.equivFin`) with linear-in-`k`
  additive noise growth and no hypotheses on unselected leaves.
* `Cslib.Crypto.RLWE.strided_lt`, `Cslib.Crypto.RLWE.coeffs_negacyclicMonomial_shift_inv`,
  `Cslib.Crypto.RLWE.ofCoeffs_eq_sum_strided`,
  `Cslib.Crypto.RLWE.rgswExternalProduct_monomialFold_correct`: strided index bound,
  monomial orthogonality, strided `Negacyclic.ofCoeffs` regrouping, and single-product
  monomial folding correctness with additive noise bound.

## References

Background references for RGSW external products and homomorphic CMux trees (primary PDFs were not
locally inspected for internal theorem/section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic

/-! ### Binary CMux Tree -/

/-- Binary CMux tree of depth `k` folding `2 ^ k` RLWE ciphertexts into one RLWE ciphertext using
`k` RGSW bit-selector ciphertexts. -/
@[expose] def cmuxTree {d q : ℕ} (b ℓ : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCiphertext d q ℓ) → (Fin (2 ^ k) → Ciphertext d q) → Ciphertext d q
  | 0, _, cts => cts ⟨0, Nat.zero_lt_one⟩
  | k + 1, sel, cts =>
    cmuxTree b ℓ k (fun lvl => sel lvl.succ) fun j =>
      rgswCMux b ℓ (sel 0)
        (cts ⟨2 * j.val, by rw [pow_succ']; have := j.isLt; omega⟩)
        (cts ⟨2 * j.val + 1, by rw [pow_succ']; have := j.isLt; omega⟩)

private def cmuxTreeLayer {d q ℓ : ℕ} (b : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCiphertext d q ℓ) →
      Vector (Ciphertext d q) (2 ^ k) → Ciphertext d q
  | 0, _, layer => layer[0]
  | k + 1, sel, layer =>
    let next := rgswCMuxBatch b (sel 0) fun j : Fin (2 ^ k) =>
      (layer[2 * j.val]'(by rw [pow_succ']; have := j.isLt; omega),
       layer[2 * j.val + 1]'(by rw [pow_succ']; have := j.isLt; omega))
    cmuxTreeLayer b k (fun lvl => sel lvl.succ) next

private theorem cmuxTreeLayer_eq {d q ℓ : ℕ} (b : ℕ) :
    ∀ (k : ℕ) (sel : Fin k → RGSWCiphertext d q ℓ)
      (layer : Vector (Ciphertext d q) (2 ^ k)),
      cmuxTreeLayer b k sel layer = cmuxTree b ℓ k sel (fun j => layer[j.val])
  | 0, _, _ => rfl
  | k + 1, sel, layer => by
    rw [cmuxTreeLayer, cmuxTree, cmuxTreeLayer_eq]
    congr 1
    funext j
    exact rgswCMuxBatch_getElem b (sel 0) _ j

/-- Bottom-up materialized compiler implementation of `cmuxTree`, folding each tree level's `2 ^ j`
RLWE ciphertexts eagerly into a `Vector (Ciphertext d q) (2 ^ j)` of `Vector`-backed polynomials
while materializing each level's RGSW selector once via `rgswCMuxBatch`. -/
def cmuxTreeImpl {d q : ℕ} (b ℓ : ℕ) (k : ℕ)
    (sel : Fin k → RGSWCiphertext d q ℓ) (cts : Fin (2 ^ k) → Ciphertext d q) :
    Ciphertext d q :=
  cmuxTreeLayer b k sel (Vector.ofFn cts)

/-- Compiled code replaces `cmuxTree` with `cmuxTreeImpl`, eliminating super-exponential subtree
closure recomputation across the `k` tree levels. -/
@[csimp] theorem cmuxTree_eq_cmuxTreeImpl : @cmuxTree = @cmuxTreeImpl := by
  funext d q b ℓ k sel cts
  simp only [cmuxTreeImpl, cmuxTreeLayer_eq, Vector.getElem_ofFn, Fin.eta]

/-- Binary CMux tree phase selection and noise bound for arbitrary LSB-first selector bits `bits`:
folding `2 ^ k` arbitrary RLWE ciphertexts preserves `(cts (BitString.equivFin k bits)).phase s`
up to additive integer noise at most `k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`, with no phase or
noise hypotheses on unselected leaves. -/
theorem phase_cmuxTree_bits {d q : ℕ} [NeZero q] (b ℓ B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) :
    ∀ (k : ℕ) (bits : BitString k) (sel : Fin k → RGSWCiphertext d q ℓ)
      (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d),
      (∀ lvl, IsRGSW b s (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl)) →
      (∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw) →
      (∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw) →
      ∀ (cts : Fin (2 ^ k) → Ciphertext d q),
        ∃ e_tree : Negacyclic ℤ d,
          (cmuxTree b ℓ k sel cts).phase s =
            (cts (BitString.equivFin k bits)).phase s + castPoly e_tree ∧
          ∀ i : Fin d,
            |e_tree.coeffs i| ≤ k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw)
  | 0, bits, _, _, _, _, _, _, cts =>
      ⟨0, by
        simp [cmuxTree, show BitString.equivFin 0 bits = 0 from
          Fin.ext (Nat.lt_one_iff.mp (BitString.equivFin 0 bits).isLt)],
        fun _ => by simp⟩
  | k + 1, bits, sel, e₀, e₁, hsel, he₀, he₁, cts => by
      have hlt (j : Fin (2 ^ k)) (bit : Bool) : 2 * j.val + bit.toNat < 2 ^ (k + 1) := by
        have := j.isLt
        cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, pow_succ'] <;> omega
      obtain ⟨e_rec, hrec_ph, hrec_bd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s
        k (Fin.tail bits) (fun lvl => sel lvl.succ) (fun lvl => e₀ lvl.succ)
        (fun lvl => e₁ lvl.succ) (fun lvl => hsel lvl.succ) (fun lvl => he₀ lvl.succ)
        (fun lvl => he₁ lvl.succ) fun j =>
          rgswCMux b ℓ (sel 0) (cts ⟨2 * j.val, hlt j false⟩) (cts ⟨2 * j.val + 1, hlt j true⟩)
      let jStar := BitString.equivFin k (Fin.tail bits)
      obtain ⟨hstep_ph, hstep_bd⟩ := phase_rgswCMux_bool b ℓ B_rgsw hq s (bits 0) (sel 0)
        (e₀ 0) (e₁ 0) (hsel 0) (he₀ 0) (he₁ 0)
        (cts ⟨2 * jStar.val, hlt jStar false⟩) (cts ⟨2 * jStar.val + 1, hlt jStar true⟩)
      have hidx : (⟨2 * jStar.val + (bits 0).toNat, hlt jStar (bits 0)⟩ : Fin (2 ^ (k + 1))) =
          BitString.equivFin (k + 1) bits :=
        Fin.ext (by
          simpa only [Fin.cons_self_tail, Nat.add_comm] using
            (BitString.val_equivFin_cons (bits 0) (Fin.tail bits)).symm)
      refine ⟨rgswExtNoise b ℓ
          (cts ⟨2 * jStar.val + 1, hlt jStar true⟩ - cts ⟨2 * jStar.val, hlt jStar false⟩)
          (e₀ 0) (e₁ 0) + e_rec, ?_, fun i => ?_⟩
      · rw [cmuxTree, hrec_ph, hstep_ph, map_add, ← add_assoc, ← hidx]
        cases bits 0 <;> simp
      · rw [Negacyclic.coeffs_add, Pi.add_apply]
        refine ((abs_add_le _ _).trans (add_le_add (hstep_bd i) (hrec_bd i))).trans_eq ?_
        push_cast
        ring

/-- Binary CMux tree correctness and linear-in-`k` noise bound: folding `2 ^ k` arbitrary RLWE
ciphertexts along the `k` LSB-first bit-selectors of `rStar : Fin (2 ^ k)` preserves
`(cts rStar).phase s` up to additive integer noise at most
`k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`, with no phase or noise hypotheses on unselected
leaves. -/
theorem cmuxTree_correct_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_rgsw k : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d)
    (rStar : Fin (2 ^ k)) (sel : Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl : Fin k,
      IsRGSW b s (if rStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → Ciphertext d q) :
    ∃ e_tree : Negacyclic ℤ d,
      (cmuxTree b ℓ k sel cts).phase s = (cts rStar).phase s + castPoly e_tree ∧
      ∀ i : Fin d,
        |e_tree.coeffs i| ≤ k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  have hbits : (BitString.equivFin k).symm rStar = fun lvl => rStar.val.testBit lvl.val :=
    funext (BitString.equivFin_symm_apply rStar)
  simpa only [Equiv.apply_symm_apply] using phase_cmuxTree_bits b ℓ B_rgsw hq s k
    ((BitString.equivFin k).symm rStar) sel e₀ e₁ (by simpa only [hbits] using hsel) he₀ he₁ cts

/-! ### Monomial Folding via RGSW External Product -/

/-- Strided coefficient index `r * (d / t) + w` is strictly below `d`. -/
theorem strided_lt {d t : ℕ} (r : Fin t) (w : Fin (d / t)) : r.val * (d / t) + w.val < d :=
  ((Nat.add_lt_add_left w.isLt _).trans_eq (Nat.succ_mul r.val _).symm).trans_le
    ((Nat.mul_le_mul_right _ r.isLt).trans (Nat.mul_div_le d t))

/-- A coefficient vector over `Fin d` supported on the first `t * (d / t)` indices regroups into
`t` strided partitions of width `d / t`. -/
theorem ofCoeffs_eq_sum_strided {R : Type*} [CommRing R] {d t : ℕ}
    (g : Fin d → R) (hzero : ∀ i : Fin d, t * (d / t) ≤ i.val → g i = 0) :
    Negacyclic.ofCoeffs g = ∑ r : Fin t, ∑ w : Fin (d / t),
      g ⟨r.val * (d / t) + w.val, strided_lt r w⟩ •
        negacyclicMonomial (r.val * (d / t) + w.val) := by
  let hk : t * (d / t) + (d - t * (d / t)) = d := Nat.add_sub_cancel' (Nat.mul_div_le d t)
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (Negacyclic.ofCoeffs g)]
  rw [← (finCongr hk).sum_comp, Fin.sum_trunc _ fun j => by
    rw [Negacyclic.coeffs_ofCoeffs, hzero _ (by simp), zero_smul],
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => ?_
  rw [show (finCongr hk) (Fin.castAdd (d - t * (d / t)) (finProdFinEquiv (r, w))) =
      ⟨r.val * (d / t) + w.val, strided_lt r w⟩ from
    Fin.ext (by simp [Nat.mul_comm, Nat.add_comm]), Negacyclic.coeffs_ofCoeffs]

/-- Multiplying a `t`-strided monomial `X^(r * (d / t) + w)` by the inverse shift
`X^(2 * d - rStar * (d / t))` in `Negacyclic R d` places `1` at coefficient `i` (with
`i < d / t`) if and only if `r = rStar` and `w = i`, and `0` otherwise. -/
theorem coeffs_negacyclicMonomial_shift_inv {R : Type*} [CommRing R] {d t : ℕ}
    (r rStar : Fin t) (w i : Fin (d / t)) :
    (negacyclicMonomial (R := R) (d := d) (r.val * (d / t) + w.val) *
      negacyclicMonomial (2 * d - rStar.val * (d / t))).coeffs
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
      if r = rStar ∧ w = i then 1 else 0 := by
  have hrStar_le : rStar.val * (d / t) ≤ d := (strided_lt rStar i).le.trans' (Nat.le_add_right _ _)
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, coeffs_negacyclicMonomial]
  set e := r.val * (d / t) + w.val + (2 * d - rStar.val * (d / t))
  by_cases heq : r = rStar
  · subst heq
    have hw : w.val < d := Nat.lt_of_lt_of_le w.isLt (Nat.div_le_self d t)
    have hmod : e % (2 * d) = w.val := by
      rw [show e = 2 * d + w.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [hmod, Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw, Fin.ext_iff]
  · have hne : e % d ≠ i.val := fun hmod => by
      have h1 : (r.val * (d / t) + w.val) % d = (rStar.val * (d / t) + i.val) % d := by
        rw [← Nat.mul_add_mod_self_right 2 d, show 2 * d + (r.val * (d / t) + w.val) =
          e + rStar.val * (d / t) by omega, Nat.add_mod, hmod, Nat.add_comm, Nat.mod_add_mod]
      rw [Nat.mod_eq_of_lt (strided_lt r w), Nat.mod_eq_of_lt (strided_lt rStar i)] at h1
      have hdiv := congrArg (· / (d / t)) h1
      simp only [Nat.mul_comm _ (d / t), Nat.mul_add_div (Nat.zero_lt_of_lt w.isLt),
        Nat.div_eq_of_lt w.isLt, Nat.div_eq_of_lt i.isLt, add_zero] at hdiv
      exact heq (Fin.ext hdiv)
    simp [heq, Nat.mod_mod_of_dvd e (dvd_mul_left d 2), hne]

/-- Monomial folding via RGSW external product: a single RGSW external product with `C_mono`
encrypting `X^(2 * d - rStar * (d / t))` extracts slot `rStar` from a `t`-strided packed RLWE
ciphertext into coefficients `0 .. (d / t - 1)` with `ℓ_∞` noise at most
`B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem rgswExternalProduct_monomialFold_correct {d q t : ℕ} [NeZero q]
    (b ℓ B_rgsw B_in : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rStar : Fin t) (C_mono : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b s (negacyclicMonomial (2 * d - rStar.val * (d / t))) C_mono e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (ct : Ciphertext d q) (f : Fin t → Fin (d / t) → ZMod q) (e_in : Negacyclic ℤ d)
    (hct : ct.phase s =
      (∑ r : Fin t, ∑ w : Fin (d / t),
        f r w • negacyclicMonomial (r.val * (d / t) + w.val)) + castPoly e_in)
    (hein : ∀ i : Fin d, |e_in.coeffs i| ≤ B_in) :
    let mono := negacyclicMonomial (R := ℤ) (d := d) (2 * d - rStar.val * (d / t))
    let e_out := mono * e_in + rgswExtNoise b ℓ ct e₀ e₁
    (∀ i : Fin (d / t),
      ((rgswExternalProduct b ℓ C_mono ct).phase s).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
        f rStar i + (castPoly (q := q) e_out).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩) ∧
    (∀ i : Fin d, |e_out.coeffs i| ≤ B_in + 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
  dsimp only
  rw [phase_rgswExternalProduct b ℓ hq s _ C_mono e₀ e₁ hC ct, hct, mul_add, map_add, map_mul,
    mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q))]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Negacyclic.coeffs_add, Pi.add_apply, add_assoc, Finset.mul_sum,
      Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm, Negacyclic.coeffs_smul,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    simp [mul_comm (negacyclicMonomial (2 * d - rStar.val * (d / t))),
      coeffs_negacyclicMonomial_shift_inv, ite_and]
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_negacyclicMonomial_mul_le (2 * d - rStar.val * (d / t)) hein i)
      (abs_rgswExtNoise_le b ℓ B_rgsw ct e₀ e₁ he₀ he₁ i))

end Cslib.Crypto.RLWE
