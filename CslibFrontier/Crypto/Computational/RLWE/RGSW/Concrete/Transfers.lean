/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Noise Margins, Keyless Shift, and Module-LWE Transfers for RGSW

Formalizes worst-case noise margins and `< 1` advantage criteria, algebraic gadget-overflow
counterexamples, the secret-free bijective RGSW ciphertext shift, and concrete finite-control
(`WithinDistinguisherControl` / `WithinDistinguisherControlUpTo`) transfers from rank-1
`(2 * ℓ)`-sample `ModuleLWE` for base-`2^b` RGSW encryption over `Negacyclic (ZMod q) d`.

1. **Scaled CMux-tree decryption correctness** (`rgswScaledDecryptCorrect_cmuxTree`):
   nearest-integer `ZMod.modulusSwitch p` recovery under
   `2 * (p * (B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) + (Q % p) * B_M) < Q` with
   hypotheses restricted solely to the selected leaf `BitString.equivFin k bits` and target
   coefficient `i`.
2. **Gadget-overflow necessity counterexamples** (`not_phase_rgswExternalProduct_of_overflow`,
   `not_phase_rgswCMux_of_overflow`): exact necessity of `q ≤ 2 ^ (ℓ * b)` (failing whenever
   `2 ^ (ℓ * b) < q`, including `ℓ = 0` or `b = 0` for `1 < q`).
3. **Keyless bijective mask-and-body shift and concrete finite-control transfers**
   (`rgswCiphertextLaw`, `rgswCiphertextLaw_eq_rgswEncrypt`, `shiftRGSWCt`,
   `rgswCiphertextLaw_eq_moduleLWE_map`, `rgsw_oneTime_advantage_le`,
   `rgsw_indistinguishableWithin_uniform_of_moduleLWEWith`,
   `rgsw_indistinguishableWithin_of_moduleLWEWith`,
   `rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith`,
   `rgsw_indistinguishableWithin_upTo_of_moduleLWEWith`,
   `rgsw_indistinguishable_of_controlWithin`, `rgsw_indistinguishable_of_moduleLWEWith`,
   `rgsw_indistinguishable_of_moduleLWE`): shifting `maskPart j` masks and `bodyPart j` bodies by
   `2^(j * b) • m` is a secret-free bijection transforming zero-message rank-1 `(2 * ℓ)`-sample
   `ModuleLWE` samples into `rgswCiphertextLaw` while leaving `uniformRGSWCiphertext` (and
   `ModuleLWE.uniformEnsemble`) invariant, yielding schedule-only `(kGlue, sGlue, c, dPow)` concrete
   transfers (`2 * ε` for two-message symmetric distinguishing) and asymptotic recovery.

## Scope

All security reductions in this module are **standard-model, single-ciphertext (one-time),
fixed-two-message (non-adaptive, preselected polytime messages `m₀, m₁`) symmetric eavesdropping**
bounds over `Negacyclic (ZMod q) d`: there is no public key, encryption oracle, or adaptive IND-CPA
game. In the `...With` transfers, `secret` and the two half-error laws `errMask, errBody` may be
arbitrary (with internal correlation within each half). The lifted concrete overheads
`(kGlue, sGlue, c, dPow)` depend only on the parameter and message schedules `(d, q, b, ℓ, m₀, m₁)`
(independent of `secret`, `errMask`, `errBody`, `maxLen`, and `ε`), while in the `upTo` bounds
caller-supplied `maxLen κ` must cover the actual `ModuleLWE.encInput` word length for `B.steps` to
constrain runtime on game inputs. No primary-source internal PDF theorem locators or
`register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.rgswMaskIdx`, `Cslib.Crypto.RLWE.rgswBodyIdx`,
  `Cslib.Crypto.RLWE.pairToRGSWEquiv`, `Cslib.Crypto.RLWE.rgswVecSplitEquiv`,
  `Cslib.Crypto.RLWE.encodeRGSW`, `Cslib.Crypto.RLWE.uniformRGSWCiphertext`,
  `Cslib.Crypto.RLWE.shiftRGSWCt`, `Cslib.Crypto.RLWE.rgswCiphertextLaw`,
  `Cslib.Crypto.RLWE.combineRGSWErrorLaw`, `Cslib.Crypto.RLWE.rgswEncodedEnsemble`:
  `(2 * ℓ)`-sample rank-1 Module-LWE bridge, keyless bijective shift, ciphertext law, and encoded
  word ensemble.

## Main results

* `Cslib.Crypto.RLWE.rgswScaledDecryptCorrect_cmuxTree`: scaled modulus-switching decryption
  correctness after depth-`k` CMux evaluation.
* `Cslib.Crypto.RLWE.not_phase_rgswExternalProduct_of_overflow`,
  `Cslib.Crypto.RLWE.not_phase_rgswCMux_of_overflow`: gadget-overflow necessity counterexamples.
* `Cslib.Crypto.RLWE.pairToRGSWEquiv_apply_maskPart`,
  `Cslib.Crypto.RLWE.pairToRGSWEquiv_apply_bodyPart`, `Cslib.Crypto.RLWE.encodeRGSW_injective`,
  `Cslib.Crypto.RLWE.uniform_map_shiftRGSWCt`,
  `Cslib.Crypto.RLWE.uniformRGSWCiphertext_map_encodeRGSW`,
  `Cslib.Crypto.RLWE.rgswCiphertextLaw_eq_rgswEncrypt`,
  `Cslib.Crypto.RLWE.pi_eq_combineRGSWErrorLaw`,
  `Cslib.Crypto.RLWE.rgswCiphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.rgsw_oneTime_advantage_le`: exact encryption-law transport and concrete
  two-hop `ModuleLWE` advantage bound.
* `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_uniform_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_upTo_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishable_of_moduleLWE`: concrete finite-control transfers and
  asymptotic recovery from `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## References

Background references for RGSW encryption, CMux trees, and Module-LWE (primary PDFs were not
locally inspected for internal theorem or section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*][DucasEtAl2018],
  TCHES 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Scaled CMux-Tree Decryption Correctness and Gadget-Overflow Counterexamples -/

/-- Depth-`k` CMux tree scaled modulus-switching correctness: when the selected leaf
`jStar = BitString.equivFin k bits` encrypts `⌊Q / p⌋ • m_int + eLeaf` with
`|m_int.coeffs i| ≤ B_M`, `|eLeaf.coeffs i| ≤ B_in`, and
`2 * (p * (B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) + (Q % p) * B_M) < Q`, nearest-integer
scaling `ZMod.modulusSwitch p` recovers `m_int.coeffs i` modulo `p` (with no phase or noise
hypotheses on unselected leaves or other coefficients). -/
theorem rgswScaledDecryptCorrect_cmuxTree {d Q p : ℕ} (b ℓ B_rgsw B_M B_in k : ℕ)
    (hq : Q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod Q) d)
    (bits : BitString k) (sel : Fin k → RGSWCiphertext d Q ℓ)
    (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl, IsRGSW b s (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → Ciphertext d Q) (m_int eLeaf : Negacyclic ℤ d) (i : Fin d)
    (hcts : (cts (BitString.equivFin k bits)).phase s =
      ((Q / p : ℕ) : ZMod Q) • castPoly m_int + castPoly eLeaf)
    (hm : |m_int.coeffs i| ≤ B_M) (he : |eLeaf.coeffs i| ≤ B_in)
    (hmargin : 2 * (p * (B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) + (Q % p) * B_M) < Q) :
    ZMod.modulusSwitch p (((cmuxTree b ℓ k sel cts).phase s).coeffs i) =
      (m_int.coeffs i : ZMod p) := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨e_tree, hph, hbd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s k bits sel e₀ e₁
    hsel he₀ he₁ cts
  rw [hph, hcts]
  have he_tot : |eLeaf.coeffs i + e_tree.coeffs i| ≤
      (B_in + k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw) : ℕ) := by
    refine ((abs_add_le _ _).trans (add_le_add he (hbd i))).trans_eq ?_
    push_cast
    ring
  simpa only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] using ZMod.modulusSwitch_scale_add_eq (Q := Q) (q := p) hm he_tot hmargin

private theorem polyDecomp_pow_eq_zero {d q : ℕ} (b ℓ : ℕ) (hq : 2 ^ (ℓ * b) < q) :
    polyDecomp b ℓ (((2 ^ (ℓ * b) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) d)) = 0 := by
  ext j i
  simp only [coeffs_polyDecomp, Negacyclic.coeffs_smul, Pi.smul_apply, Negacyclic.coeffs_one,
    smul_eq_mul, Pi.zero_apply, Negacyclic.coeffs_zero, Int.natCast_eq_zero]
  split_ifs with hi
  · rw [mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq,
      Nat.pow_div (Nat.mul_le_mul_right b j.isLt.le) two_pos, ← Nat.sub_mul]
    exact Nat.mod_eq_zero_of_dvd
      (pow_dvd_pow 2 (Nat.le_mul_of_pos_left b (Nat.sub_pos_of_lt j.isLt)))
  · simp

private theorem rgswExternalProduct_pow_eq_zero_of_overflow {d q : ℕ} (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (C : RGSWCiphertext d q ℓ) :
    rgswExternalProduct b ℓ C ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩ = 0 := by
  have hz₁ : polyDecomp b ℓ (0 : Negacyclic (ZMod q) d) = 0 :=
    funext fun j => Negacyclic.ext (funext fun i => by simp)
  rw [rgswExternalProduct_eq, polyDecomp_pow_eq_zero (d := d) (q := q) b ℓ hq, hz₁]
  ext <;> simp

/-- **Gadget-overflow necessity break for external product**: whenever `0 < d` and
`2 ^ (ℓ * b) < q`, even noiseless `IsRGSW b 1 1 C 0 0` violates `phase_rgswExternalProduct` on
`ct = ⟨(2 ^ (ℓ * b) : ZMod q) • 1, 0⟩`. -/
theorem not_phase_rgswExternalProduct_of_overflow {d q : ℕ} (hd : 0 < d) (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    let C := rgswEncrypt b (1 : Negacyclic (ZMod q) d) 1 a₀ a₁ 0 0
    let ct : Ciphertext d q := ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩
    IsRGSW b 1 1 C 0 0 ∧
      (rgswExternalProduct b ℓ C ct).phase 1 ≠
        1 * ct.phase 1 + castPoly (rgswExtNoise b ℓ ct 0 0) := by
  intro C ct
  refine ⟨isRGSW_rgswEncrypt b 1 1 a₀ a₁ 0 0, fun heq => ?_⟩
  rw [rgswExternalProduct_pow_eq_zero_of_overflow b ℓ hq C, Ciphertext.phase_zero] at heq
  have hcoeff := congrArg (fun p => p.coeffs ⟨0, hd⟩) heq
  simp only [ct, show rgswExtNoise b ℓ ct (0 : Fin ℓ → Negacyclic ℤ d) 0 = 0 by simp [rgswExtNoise],
    map_zero, add_zero, one_mul, Ciphertext.phase, zero_sub, mul_one, Negacyclic.coeffs_zero,
    Negacyclic.coeffs_neg, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.zero_apply,
    Pi.neg_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul, zero_eq_neg] at hcoeff
  exact (Nat.two_pow_pos (ℓ * b)).ne' (by
    have hval := congrArg ZMod.val hcoeff
    rwa [ZMod.val_natCast_of_lt hq, ZMod.val_zero] at hval)

/-- **Gadget-overflow necessity break for CMux**: whenever `0 < d` and `2 ^ (ℓ * b) < q`,
`phase_rgswCMux_bool` with `bit = true` fails on `ct₀ = 0`,
`ct₁ = ⟨(2 ^ (ℓ * b) : ZMod q) • 1, 0⟩`. -/
theorem not_phase_rgswCMux_of_overflow {d q : ℕ} (hd : 0 < d) (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    let C := rgswEncrypt b (1 : Negacyclic (ZMod q) d) 1 a₀ a₁ 0 0
    let ct₀ : Ciphertext d q := 0
    let ct₁ : Ciphertext d q := ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩
    (rgswCMux b ℓ C ct₀ ct₁).phase 1 ≠
      ct₁.phase 1 + castPoly (rgswExtNoise b ℓ (ct₁ - ct₀) 0 0) := by
  intro C ct₀ ct₁
  have hsub0 : ct₁ - ct₀ = ct₁ := by ext <;> simp [ct₀]
  have hadd0 : ct₀ + rgswExternalProduct b ℓ C ct₁ = rgswExternalProduct b ℓ C ct₁ := by
    ext <;> simp [ct₀]
  rw [rgswCMux_eq, hsub0, hadd0]
  simpa only [one_mul] using (not_phase_rgswExternalProduct_of_overflow hd b ℓ hq a₀ a₁).2

/-! ### 2. Rank-1 `(2 * ℓ)`-Sample Module-LWE Bridge and Keyless RGSW Shift -/

/-- Index of the `j`-th `maskPart` component inside a `(2 * ℓ)`-row Module-LWE sample. -/
@[expose] def rgswMaskIdx {ℓ : ℕ} (j : Fin ℓ) : Fin (2 * ℓ) :=
  ⟨j.val, by omega⟩

/-- Index of the `j`-th `bodyPart` component inside a `(2 * ℓ)`-row Module-LWE sample. -/
@[expose] def rgswBodyIdx {ℓ : ℕ} (j : Fin ℓ) : Fin (2 * ℓ) :=
  ⟨ℓ + j.val, by omega⟩

private theorem rgswBodyIdx_sub_self {ℓ : ℕ} (k : Fin (2 * ℓ)) (hk : ¬ k.val < ℓ) :
    rgswBodyIdx ⟨k.val - ℓ, by omega⟩ = k :=
  Fin.ext (by dsimp [rgswBodyIdx]; omega)

/-- Equivalence between rank-1 `(2 * ℓ)`-sample `ModuleLWE` pairs and `RGSWCiphertext d q ℓ`. -/
@[expose] def pairToRGSWEquiv (d q ℓ : ℕ) :
    (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) ≃
      RGSWCiphertext d q ℓ where
  toFun p :=
    { maskPart := fun j =>
        ⟨Negacyclic.ofCoeffs (p.1 (rgswMaskIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswMaskIdx j))⟩
      bodyPart := fun j =>
        ⟨Negacyclic.ofCoeffs (p.1 (rgswBodyIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswBodyIdx j))⟩ }
  invFun C :=
    (Matrix.of fun k _ =>
      if h : k.val < ℓ then (C.maskPart ⟨k.val, h⟩).mask.coeffs
      else (C.bodyPart ⟨k.val - ℓ, by omega⟩).mask.coeffs,
     fun k =>
      if h : k.val < ℓ then (C.maskPart ⟨k.val, h⟩).body.coeffs
      else (C.bodyPart ⟨k.val - ℓ, by omega⟩).body.coeffs)
  left_inv p := by
    rcases p with ⟨A, v⟩
    ext k c
    · rw [Fin.eq_zero c]
      by_cases hk : k.val < ℓ
      · simp [hk, rgswMaskIdx]
      · simp [hk, rgswBodyIdx_sub_self k hk]
    · by_cases hk : k.val < ℓ
      · simp [hk, rgswMaskIdx]
      · simp [hk, rgswBodyIdx_sub_self k hk]
  right_inv C := by
    ext j i <;> simp [rgswMaskIdx, j.isLt, rgswBodyIdx]

@[simp] theorem pairToRGSWEquiv_apply_maskPart {d q ℓ : ℕ}
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))
    (j : Fin ℓ) :
    (pairToRGSWEquiv d q ℓ p).maskPart j =
      ⟨Negacyclic.ofCoeffs (p.1 (rgswMaskIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswMaskIdx j))⟩ :=
  rfl

@[simp] theorem pairToRGSWEquiv_apply_bodyPart {d q ℓ : ℕ}
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))
    (j : Fin ℓ) :
    (pairToRGSWEquiv d q ℓ p).bodyPart j =
      ⟨Negacyclic.ofCoeffs (p.1 (rgswBodyIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswBodyIdx j))⟩ :=
  rfl

/-- Canonical row-major word encoding of `C : RGSWCiphertext d q ℓ` via `ModuleLWE.encodeSample`
(placing `C.maskPart` at rows `0 .. ℓ - 1` and `C.bodyPart` at rows `ℓ .. 2 * ℓ - 1`). -/
@[expose] def encodeRGSW {d q ℓ : ℕ} (C : RGSWCiphertext d q ℓ) : List Bool :=
  ModuleLWE.encodeSample ((pairToRGSWEquiv d q ℓ).symm C)

theorem encodeRGSW_injective {d q ℓ : ℕ} [NeZero q] :
    Function.Injective (encodeRGSW (d := d) (q := q) (ℓ := ℓ)) :=
  ModuleLWE.encodeSample_injective.comp (pairToRGSWEquiv d q ℓ).symm.injective

/-- Uniform distribution over `RGSWCiphertext d q ℓ`. -/
@[expose] noncomputable def uniformRGSWCiphertext (d q ℓ : ℕ) [NeZero q] :
    PMF (RGSWCiphertext d q ℓ) :=
  (PMF.uniformOfFintype ((Fin ℓ → Ciphertext d q) × (Fin ℓ → Ciphertext d q))).map
    fun p => ⟨p.1, p.2⟩

/-- Keyless bijective RGSW message shift: adds `2^(j * b) • m` to `maskPart j` masks and
`bodyPart j` bodies without needing the secret `s`. -/
@[expose] def shiftRGSWCt (b : ℕ) {d q ℓ : ℕ} (m : Negacyclic (ZMod q) d) :
    RGSWCiphertext d q ℓ ≃ RGSWCiphertext d q ℓ where
  toFun C :=
    { maskPart := fun j =>
        ⟨(C.maskPart j).mask + (2 ^ (j.val * b) : ZMod q) • m, (C.maskPart j).body⟩
      bodyPart := fun j =>
        ⟨(C.bodyPart j).mask, (C.bodyPart j).body + (2 ^ (j.val * b) : ZMod q) • m⟩ }
  invFun C :=
    { maskPart := fun j =>
        ⟨(C.maskPart j).mask - (2 ^ (j.val * b) : ZMod q) • m, (C.maskPart j).body⟩
      bodyPart := fun j =>
        ⟨(C.bodyPart j).mask, (C.bodyPart j).body - (2 ^ (j.val * b) : ZMod q) • m⟩ }
  left_inv C := by ext j i <;> simp
  right_inv C := by ext j i <;> simp

private def shiftRGSWSample (b : ℕ) {d q ℓ : ℕ} (m : Negacyclic (ZMod q) d) :
    (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) ≃
      (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :=
  ((pairToRGSWEquiv d q ℓ).trans (shiftRGSWCt b m)).trans (pairToRGSWEquiv d q ℓ).symm

/-- Pushing forward a uniform `(2 * ℓ)`-sample rank-1 pair through `shiftRGSWCt` yields
`uniformRGSWCiphertext`. -/
theorem uniform_map_shiftRGSWCt (b : ℕ) {d q ℓ : ℕ} [NeZero q] (m : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
        (fun p => shiftRGSWCt b m (pairToRGSWEquiv d q ℓ p)) =
      uniformRGSWCiphertext d q ℓ := by
  let eOut : RGSWCiphertext d q ℓ ≃ (Fin ℓ → Ciphertext d q) × (Fin ℓ → Ciphertext d q) :=
    { toFun := fun C => (C.maskPart, C.bodyPart)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniformRGSWCiphertext
  relabel_uniform ((pairToRGSWEquiv d q ℓ).trans ((shiftRGSWCt b m).trans eOut))

/-- Encoding `uniformRGSWCiphertext` under `encodeRGSW` yields the `(2 * ℓ) × 1`
`ModuleLWE.uniformEnsemble`. -/
theorem uniformRGSWCiphertext_map_encodeRGSW (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    (uniformRGSWCiphertext (d κ) (q κ) (ℓ κ)).map encodeRGSW =
      ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ := by
  rw [← uniform_map_shiftRGSWCt (d := d κ) (q := q κ) (ℓ := ℓ κ) 0 0, PMF.map_comp,
    ModuleLWE.uniformEnsemble]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  simpa only [Function.comp_def, encodeRGSW,
    show shiftRGSWCt 0 0 (pairToRGSWEquiv (d κ) (q κ) (ℓ κ) p) =
      pairToRGSWEquiv (d κ) (q κ) (ℓ κ) p by ext j i <;> simp [shiftRGSWCt]] using
    congrArg ModuleLWE.encodeSample (Equiv.symm_apply_apply (pairToRGSWEquiv _ _ _) p)

/-- Distribution of an RGSW ciphertext encrypting `m` with secret law `secretLaw` and half-error
laws `errMaskLaw`, `errBodyLaw`. -/
@[expose] noncomputable def rgswCiphertextLaw (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod q) d) : PMF (RGSWCiphertext d q ℓ) := do
  let s ← secretLaw
  let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e₀ ← errMaskLaw
  let e₁ ← errBodyLaw
  return
    { maskPart := fun j => ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + e₀ j⟩
      bodyPart := fun j => ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + e₁ j⟩ }

/-- `rgswCiphertextLaw` with integer-cast errors agrees with sampling `(s, a₀, a₁, e₀, e₁)` and
applying deterministic `rgswEncrypt`. -/
theorem rgswCiphertextLaw_eq_rgswEncrypt (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errInt₀ errInt₁ : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod q) d) :
    rgswCiphertextLaw b secretLaw
        (errInt₀.map fun e j => castPoly (e j)) (errInt₁.map fun e j => castPoly (e j)) m = do
      let s ← secretLaw
      let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let e₀ ← errInt₀
      let e₁ ← errInt₁
      return rgswEncrypt b s m a₀ a₁ e₀ e₁ := by
  simp only [rgswCiphertextLaw, pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun a₀ => congrArg _ (funext fun a₁ =>
    congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => congrArg PMF.pure ?_)))))
  ext j i <;> simp [rgswEncrypt_maskPart, rgswEncrypt_bodyPart]

/-- Combine separate `Fin ℓ` mask and body polynomial error laws into a `(2 * ℓ)`-sample
`ModuleLWE` error vector law. -/
@[expose] noncomputable def combineRGSWErrorLaw {d q ℓ : ℕ}
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d)) :
    PMF (Fin (2 * ℓ) → Fin d → ZMod q) := do
  let e₀ ← errMaskLaw
  let e₁ ← errBodyLaw
  return fun k =>
    if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
    else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs

private def matSplitEquiv (d q ℓ : ℕ) :
    Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) where
  toFun A :=
    (fun j => Negacyclic.ofCoeffs (A (rgswMaskIdx j) 0),
     fun j => Negacyclic.ofCoeffs (A (rgswBodyIdx j) 0))
  invFun p := Matrix.of fun k _ =>
    if h : k.val < ℓ then (p.1 ⟨k.val, h⟩).coeffs
    else (p.2 ⟨k.val - ℓ, by omega⟩).coeffs
  left_inv A := by
    ext k c
    rw [Fin.eq_zero c]
    by_cases hk : k.val < ℓ
    · simp [hk, rgswMaskIdx]
    · simp [hk, rgswBodyIdx_sub_self k hk]
  right_inv p := by
    rcases p with ⟨a₀, a₁⟩
    ext j i <;> simp [rgswMaskIdx, j.isLt, rgswBodyIdx]

/-- Equivalence splitting `(2 * ℓ)` row-polynomial vectors into `ℓ` mask and `ℓ` body vectors. -/
@[expose] def rgswVecSplitEquiv (d q ℓ : ℕ) :
    (Fin (2 * ℓ) → Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) where
  toFun v :=
    (fun j => Negacyclic.ofCoeffs (v (rgswMaskIdx j)),
     fun j => Negacyclic.ofCoeffs (v (rgswBodyIdx j)))
  invFun p k :=
    if h : k.val < ℓ then (p.1 ⟨k.val, h⟩).coeffs
    else (p.2 ⟨k.val - ℓ, by omega⟩).coeffs
  left_inv v := by
    ext k i
    by_cases hk : k.val < ℓ
    · simp [hk, rgswMaskIdx]
    · simp [hk, rgswBodyIdx_sub_self k hk]
  right_inv p := by
    rcases p with ⟨e₀, e₁⟩
    ext j i <;> simp [rgswMaskIdx, j.isLt, rgswBodyIdx]

/-- Independent coordinatewise `Fin (2 * ℓ) → noise` equals `combineRGSWErrorLaw` of two
independent `Fin ℓ → noise.map Negacyclic.ofCoeffs` halves. -/
theorem pi_eq_combineRGSWErrorLaw {d q ℓ : ℕ} [NeZero q]
    (noise : PMF (Fin d → ZMod q)) :
    (PMF.pi fun _ : Fin (2 * ℓ) => noise) =
      combineRGSWErrorLaw (PMF.pi fun _ : Fin ℓ => noise.map Negacyclic.ofCoeffs)
        (PMF.pi fun _ : Fin ℓ => noise.map Negacyclic.ofCoeffs) := by
  let e : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) := finSumFinEquiv.trans (finCongr (two_mul ℓ).symm)
  have hfun (f : Fin ℓ ⊕ Fin ℓ → Fin d → ZMod q) :
      (fun k : Fin (2 * ℓ) => f (e.symm k)) = fun k =>
        if h : k.val < ℓ then f (.inl ⟨k.val, h⟩) else f (.inr ⟨k.val - ℓ, by omega⟩) := by
    funext k
    split_ifs with hk <;> congr 1 <;> rw [Equiv.symm_apply_eq]
    · exact Fin.ext (by simp [e])
    · exact Fin.ext (by simp [e, Nat.sub_add_cancel (Nat.le_of_not_lt hk)])
  rw [(Probability.PMF.pi_map_comp_equiv noise e.symm).symm, PMF.map]
  simp only [Function.comp_def, hfun]
  rw [Probability.PMF.bind_pi_sum (fun _ : Fin ℓ ⊕ Fin ℓ => noise)
    (fun (a b : Fin ℓ → Fin d → ZMod q) => PMF.pure fun k : Fin (2 * ℓ) =>
      if h : k.val < ℓ then a ⟨k.val, h⟩ else b ⟨k.val - ℓ, by omega⟩)]
  simp only [combineRGSWErrorLaw, Probability.PMF.pi_map, pmf_norm]

private theorem shiftRGSWCt_sample_pure_eq (b : ℕ) {d q ℓ : ℕ}
    (m : Negacyclic (ZMod q) d) (s : Fin 1 → Fin d → ZMod q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    ({ maskPart := fun j =>
          ⟨a₀ j + (2 ^ (j.val * b) : ZMod q) • m,
            (a₀ j + (2 ^ (j.val * b) : ZMod q) • m) * Negacyclic.ofCoeffs (s 0) +
              (2 ^ (j.val * b) : ZMod q) • (-m * Negacyclic.ofCoeffs (s 0)) + e₀ j⟩
       bodyPart := fun j =>
          ⟨a₁ j, a₁ j * Negacyclic.ofCoeffs (s 0) + (2 ^ (j.val * b) : ZMod q) • m + e₁ j⟩ } :
        RGSWCiphertext d q ℓ) =
      shiftRGSWCt b m (pairToRGSWEquiv d q ℓ
        ((matSplitEquiv d q ℓ).symm (a₀, a₁),
          ModuleLWE.sample ((matSplitEquiv d q ℓ).symm (a₀, a₁)) s
            (fun k => if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
              else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs))) := by
  have hmod (k : Fin (2 * ℓ)) :
      Negacyclic.ofCoeffs (ModuleLWE.sample ((matSplitEquiv d q ℓ).symm (a₀, a₁)) s
        (fun k => if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
          else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs) k) =
      (if h : k.val < ℓ then a₀ ⟨k.val, h⟩ else a₁ ⟨k.val - ℓ, by omega⟩) *
        Negacyclic.ofCoeffs (s 0) +
        if h : k.val < ℓ then e₀ ⟨k.val, h⟩ else e₁ ⟨k.val - ℓ, by omega⟩ := by
    have hk := congrFun (ModuleLWE.ofCoeffs_comp_sample ((matSplitEquiv d q ℓ).symm (a₀, a₁)) s
      (fun k => if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
        else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs)) k
    by_cases hlt : k.val < ℓ <;>
      simpa [Matrix.mulVec_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        matSplitEquiv, hlt] using hk
  refine RGSWCiphertext.ext (funext fun j => Ciphertext.ext ?_ ?_)
    (funext fun j => Ciphertext.ext ?_ ?_)
  · simp [shiftRGSWCt, pairToRGSWEquiv, rgswMaskIdx, matSplitEquiv]
  · simp only [shiftRGSWCt, pairToRGSWEquiv, Equiv.coe_fn_mk]
    rw [hmod (rgswMaskIdx j)]
    simp only [rgswMaskIdx, j.isLt, ↓reduceDIte, add_mul, smul_mul_assoc, neg_mul, smul_neg]
    abel
  · simp [shiftRGSWCt, pairToRGSWEquiv, rgswBodyIdx, matSplitEquiv]
  · simp only [shiftRGSWCt, pairToRGSWEquiv, Equiv.coe_fn_mk]
    rw [hmod (rgswBodyIdx j)]
    simp only [rgswBodyIdx, Nat.not_lt.mpr (Nat.le_add_right ℓ j.val), ↓reduceDIte,
      Nat.add_sub_cancel_left]
    abel

/-- Pushing forward rank-1 `(2 * ℓ)`-sample `ModuleLWE.sampleLaw` under
`shiftRGSWCt b m ∘ pairToRGSWEquiv d q ℓ` yields `rgswCiphertextLaw`. -/
theorem rgswCiphertextLaw_eq_moduleLWE_map (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin d → ZMod q))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod q) d) :
    rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m =
      (ModuleLWE.sampleLaw secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)).map
        fun p => shiftRGSWCt b m (pairToRGSWEquiv d q ℓ p) := by
  unfold rgswCiphertextLaw ModuleLWE.sampleLaw combineRGSWErrorLaw polyLaw
  simp only [pmf_norm]
  congr 1
  funext s
  let eA : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) :=
    (matSplitEquiv d q ℓ).trans
      ((Equiv.addRight (fun j : Fin ℓ => (2 ^ (j.val * b) : ZMod q) • m)).prodCongr
        (Equiv.refl _))
  relabel_uniform ← eA with A
  pmf_swap
  congr 1
  simpa [eA, Equiv.symm_apply_apply] using
    shiftRGSWCt_sample_pure_eq b m s (matSplitEquiv d q ℓ A).1 (matSplitEquiv d q ℓ A).2 _ _

/-- Concrete two-message distinguishing advantage bound for RGSW from rank-1 `(2 * ℓ)`-sample
`ModuleLWE.advantage`. -/
theorem rgsw_oneTime_advantage_le (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin d → ZMod q))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m₀ m₁ : Negacyclic (ZMod q) d) (D : RGSWCiphertext d q ℓ → ProbComp Bool) :
    Game.advantage
        ((rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m₀).bind fun C =>
          ProbComp.eval (D C))
        ((rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m₁).bind fun C =>
          ProbComp.eval (D C)) ≤
      ModuleLWE.advantage secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)
        (fun A v => D (shiftRGSWCt b m₀ (pairToRGSWEquiv d q ℓ (A, v)))) +
      ModuleLWE.advantage secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)
        (fun A v => D (shiftRGSWCt b m₁ (pairToRGSWEquiv d q ℓ (A, v)))) := by
  have hhop (m : Negacyclic (ZMod q) d) :
      Game.advantage
          ((rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m).bind fun C =>
            ProbComp.eval (D C))
          ((uniformRGSWCiphertext d q ℓ).bind fun C => ProbComp.eval (D C)) =
        ModuleLWE.advantage secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)
          (fun A v => D (shiftRGSWCt b m (pairToRGSWEquiv d q ℓ (A, v)))) := by
    rw [rgswCiphertextLaw_eq_moduleLWE_map, ← uniform_map_shiftRGSWCt b m]
    simp only [ModuleLWE.advantage, ModuleLWE.realGame, ModuleLWE.eval_realExperiment,
      ModuleLWE.sampleLaw, ModuleLWE.randomGame_eq, pmf_norm]
    congr 1
    pmf_swap
  exact (Game.advantage_triangle _
    ((uniformRGSWCiphertext d q ℓ).bind fun C => ProbComp.eval (D C)) _).trans_eq
    (by rw [hhop m₀, Game.advantage_comm, hhop m₁])

/-! ### 3. Finite-Control Concrete Transfers and Asymptotic Recovery -/

/-- Encoded RGSW ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
@[expose] noncomputable def rgswEncodedEnsemble (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (rgswCiphertextLaw (b κ) (secret κ) (errMask κ) (errBody κ) (m κ)).map encodeRGSW

private def rgswScaleRow (sc q : ℕ) (mCoeffs : List ℕ) : List ℕ :=
  mCoeffs.map fun c => (sc * c) % q

private def rgswMsgPowShiftRow (q b : ℕ) (mCoeffs : List ℕ) (j : ℕ) : List ℕ :=
  rgswScaleRow (powMod q 2 (j * b)) q mCoeffs

private def rgswMsgPowShifts (ℓ q b : ℕ) (mCoeffs : List ℕ) : List (List ℕ) :=
  (List.range ℓ).map (rgswMsgPowShiftRow q b mCoeffs)

private def rgswShiftAMat (ℓ q : ℕ) (aRes : List (List (List ℕ)))
    (shifts : List (List ℕ)) : List (List (List ℕ)) :=
  (List.range (2 * ℓ)).map fun k =>
    if k < ℓ then [addResidues q ((aRes.getD k []).getD 0 []) (shifts.getD k [])]
    else aRes.getD k []

private def rgswShiftBFlat (ℓ d q : ℕ) (bFlat : List ℕ) (shifts : List (List ℕ)) : List ℕ :=
  (List.range (2 * ℓ * d)).map fun idx =>
    if idx / d < ℓ then bFlat.getD idx 0
    else (bFlat.getD idx 0 + (shifts.getD (idx / d - ℓ) []).getD (idx % d) 0) % q

private noncomputable def shiftRGSWWord (ℓ d q b : ℕ) (mCoeffs : List ℕ)
    (sw : List Bool) : List Bool :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let shifts := rgswMsgPowShifts ℓ q b mCoeffs
  let aShifted := rgswShiftAMat ℓ q aRes shifts
  let bFlat := rgswShiftBFlat ℓ d q p.2 shifts
  encProd encBits (encList encNat)
    (expand ((((2 * ℓ, 1), d), q), aShifted), bFlat)

private theorem rgswMsgPowShifts_getD {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d) {j : ℕ} (hj : j < ℓ) :
    (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)).getD j [] =
      polyResidues ((2 ^ (j * b) : ZMod q) • m.coeffs) := by
  simp only [rgswMsgPowShifts, rgswMsgPowShiftRow, rgswScaleRow, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  refine List.ext_getElem (by simp [polyResidues]) fun i h₁ _ => ?_
  simp [polyResidues, ← ZMod.val_natCast, Nat.cast_mul, natCast_powMod (NeZero.ne q)]

private theorem shiftRGSWSample_apply {d q ℓ : ℕ} (b : ℕ) (m : Negacyclic (ZMod q) d)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) (k : Fin (2 * ℓ)) :
    (shiftRGSWSample b m (A, v)).1 k 0 =
      (if _ : k.val < ℓ then A k 0 + (2 ^ (k.val * b) : ZMod q) • m.coeffs else A k 0) ∧
    (shiftRGSWSample b m (A, v)).2 k =
      (if _ : k.val < ℓ then v k else v k + (2 ^ ((k.val - ℓ) * b) : ZMod q) • m.coeffs) := by
  by_cases hk : k.val < ℓ
  · constructor <;> ext r <;>
      simp [shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswMaskIdx, hk]
  · have hidx : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (2 * ℓ)) = k :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk))
    constructor <;> ext r <;>
      simp [shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswBodyIdx, hk, hidx]

private theorem shiftRGSWWord_encodeSample_aRes {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    let p' := shiftRGSWSample b m (A, v)
    rgswShiftAMat ℓ q (List.ofFn fun i : Fin (2 * ℓ) => polyVecResidues (A i))
        (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)) =
      List.ofFn fun i : Fin (2 * ℓ) => List.ofFn fun j : Fin 1 =>
        List.ofFn fun r : Fin d => (p'.1 i j r).val := by
  intro p'
  refine List.ext_getElem (by simp [rgswShiftAMat]) fun k hk _ => ?_
  have hk' : k < 2 * ℓ := by simpa [rgswShiftAMat] using hk
  have h1 := (shiftRGSWSample_apply b m A v ⟨k, hk'⟩).1
  simp only [rgswShiftAMat, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.getD_ofFn_eq_dite, dite_eq_left hk',
    polyVecResidues, Fin.isValue]
  split_ifs with hlt
  · simp only [dite_eq_left hlt] at h1
    rw [List.getD_cons_zero, rgswMsgPowShifts_getD b m hlt, addResidues_polyResidues, ← h1]
    rfl
  · simp only [dite_eq_right hlt] at h1
    simp [← h1, polyResidues, p']

private theorem shiftRGSWWord_encodeSample_bFlat {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    let p' := shiftRGSWSample b m (A, v)
    rgswShiftBFlat ℓ d q (List.ofFn fun c : Fin (2 * ℓ * d) => (flattenPolyVec v c).val)
        (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)) =
      List.ofFn fun c : Fin (2 * ℓ * d) => (flattenPolyVec p'.2 c).val := by
  intro p'
  refine List.ext_getElem (by simp [rgswShiftBFlat]) fun idx hidx _ => ?_
  have hidx' : idx < 2 * ℓ * d := by simpa [rgswShiftBFlat] using hidx
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx'
  have hdiv : idx / d < 2 * ℓ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod : idx % d < d := Nat.mod_lt _ hd
  have h2 := (shiftRGSWSample_apply b m A v ⟨idx / d, hdiv⟩).2
  simp only [rgswShiftBFlat, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_ofFn_eq_dite, dite_eq_left hidx']
  simp only [flattenPolyVec, Function.comp_apply, finProdFinEquiv_symm_apply,
    Function.uncurry_apply_pair, Fin.divNat, Fin.modNat]
  split_ifs with hlt
  · simp only [dite_eq_left hlt] at h2
    simp [h2, p']
  · simp only [dite_eq_right hlt] at h2
    rw [rgswMsgPowShifts_getD b m (by omega)]
    simp only [polyResidues, List.getD_ofFn_eq_dite, dite_eq_left hmod]
    rw [← ZMod.val_add]
    simp [h2, p']

private theorem shiftRGSWWord_encodeSample {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :
    shiftRGSWWord ℓ d q b (polyResidues m.coeffs) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftRGSWSample b m p) := by
  rcases p with ⟨A, v⟩
  unfold shiftRGSWWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    shiftRGSWWord_encodeSample_aRes b m A v, shiftRGSWWord_encodeSample_bFlat b m A v]
  exact congrArg (fun x => encProd encBits (encList encNat) (x, _))
    ((Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
      (2 * ℓ) 1 d q (NeZero.pos q) (shiftRGSWSample b m (A, v)).1)

private theorem computableInPolyTime_rgswShiftWord
    (d q b ℓ : ℕ → ℕ) (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat)) :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      shiftRGSWWord (ℓ x.1) (d x.1) (q x.1) (b x.1) (polyResidues (m x.1).coeffs) x.2)
      (encProd encUnary encBits) encBits := by
  have _ : ComputableInPolyTime d encUnary encUnary := by
    simpa [polyResidues] using ComputableInPolyTime.length_list' hm
  have _ := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => powMod p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  realize_ppt [shiftRGSWWord, rgswShiftAMat, rgswShiftBFlat, rgswMsgPowShifts,
    rgswMsgPowShiftRow, rgswScaleRow]

private theorem realEnsemble_map_shiftRGSWWord (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (κ : ℕ) :
    (ModuleLWE.realEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q secret
        (fun k => combineRGSWErrorLaw (errMask k) (errBody k)) κ).map
      (shiftRGSWWord (ℓ κ) (d κ) (q κ) (b κ) (polyResidues (m κ).coeffs)) =
      rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ := by
  rw [rgswEncodedEnsemble, rgswCiphertextLaw_eq_moduleLWE_map, ModuleLWE.realEnsemble,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext p
  exact shiftRGSWWord_encodeSample (b κ) (m κ) p

private theorem uniformEnsemble_map_shiftRGSWWord (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (κ : ℕ) :
    (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ).map
      (shiftRGSWWord (ℓ κ) (d κ) (q κ) (b κ) (polyResidues (m κ).coeffs)) =
      ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ := by
  rw [ModuleLWE.uniformEnsemble, PMF.map_comp]
  relabel_uniform (shiftRGSWSample (b κ) (m κ)) with p
  exact shiftRGSWWord_encodeSample (b κ) (m κ) p

private theorem rgsw_distinguishingGame_advantage_eq_moduleLWE (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    let Wred : Crypto.Distinguisher := fun n sw =>
      W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (polyResidues (m n).coeffs) sw)
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ) (W κ)) =
      Game.advantage
        (ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ))
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ))
        (ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ)) := by
  intro Wred
  congr 1
  · rw [← realEnsemble_map_shiftRGSWWord,
      ← ModuleLWE.distinguishingGame_realEnsemble (m := fun k => 2 * ℓ k) (d := fun _ => 1)
        (n := d) (q := q) secret (fun k => combineRGSWErrorLaw (errMask k) (errBody k)) Wred κ]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def, Wred]
  · conv_lhs => rw [← uniformEnsemble_map_shiftRGSWWord d q b ℓ m κ]
    rw [← ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [distinguishingGame_eq_bind, pmf_norm, PMF.bind_map, Function.comp_def, Wred]

private theorem rgsw_twoHop_advantage_le (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    let Wred (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) : Crypto.Distinguisher := fun n sw =>
      W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (polyResidues (m n).coeffs) sw)
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ) (W κ))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ) (W κ)) ≤
      Game.advantage
        (ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ))
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (Wred m₀) κ))
        (ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (Wred m₀) κ)) +
      Game.advantage
        (ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ))
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (Wred m₁) κ))
        (ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) (Wred m₁) κ)) :=
  (Game.advantage_triangle _
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ) (W κ))
    _).trans_eq (congrArg₂ (· + ·)
      (rgsw_distinguishingGame_advantage_eq_moduleLWE d q b ℓ secret errMask errBody m₀ W κ)
      ((Game.advantage_comm _ _).trans
        (rgsw_distinguishingGame_advantage_eq_moduleLWE d q b ℓ secret errMask errBody m₁ W κ)))

/-- **Finite-control concrete RGSW vs. uniform transfer from `(2 * ℓ)`-sample rank-1
`ModuleLWE`**: schedule-only wrapper overheads `(kGlue, sGlue, c, dPow)` (depending only on
`(d, q, b, ℓ, m)` and independent of `secret`, `errMask`, `errBody`, `ε`, distinguisher, and
security parameter) lift any concrete `WithinModuleLWEControl` bound `ε` to a
`WithinDistinguisherControl` indistinguishability bound between `rgswEncodedEnsemble` and
`ModuleLWE.uniformEnsemble`. -/
theorem rgsw_indistinguishableWithin_uniform_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      ∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (secret κ)
            (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
          (fun W κ => distinguishingGame
            (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ) (W κ))
          WithinDistinguisherControl
          fun κ B => ε κ (prepareControlProfile kGlue sGlue c dPow B) := by
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, hprof, _⟩ := exists_withinDistinguisherControl_map
    (computableInPolyTime_rgswShiftWord d q b ℓ m hq hb hℓ hm)
  refine ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun secret errMask errBody ε hLWE κ B W hW => ?_⟩
  rw [rgsw_distinguishingGame_advantage_eq_moduleLWE]
  exact hLWE κ _ _ (withinModuleLWEControl_ofWords (hprof κ B W hW))

/-- **Finite-control two-message concrete RGSW transfer from `(2 * ℓ)`-sample rank-1 `ModuleLWE`**:
schedule-only wrapper overheads `(kGlue, sGlue, c, dPow)` (depending only on `(d, q, b, ℓ, m₀, m₁)`)
lift any `WithinModuleLWEControl` bound `ε` (without monotonicity) to `2 * ε` between
`rgswEncodedEnsemble ... m₀` and `m₁`. Standard-model one-time fixed-message security. -/
theorem rgsw_indistinguishableWithin_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      ∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (secret κ)
            (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ)
            (W κ))
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ)
            (W κ))
          WithinDistinguisherControl
          fun κ B => 2 * ε κ (prepareControlProfile kGlue sGlue c dPow B) := by
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, hprof, _⟩ := exists_withinDistinguisherControl_pairMap
    (computableInPolyTime_rgswShiftWord d q b ℓ m₀ hq hb hℓ hm₀)
    (computableInPolyTime_rgswShiftWord d q b ℓ m₁ hq hb hℓ hm₁)
  exact ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun secret errMask errBody ε hLWE κ B W hW =>
    (rgsw_twoHop_advantage_le d q b ℓ secret errMask errBody m₀ m₁ W κ).trans
      ((add_le_add (hLWE κ _ _ (withinModuleLWEControl_ofWords (hprof κ B W hW).1))
        (hLWE κ _ _ (withinModuleLWEControl_ofWords (hprof κ B W hW).2))).trans_eq
        (two_mul _).symm)⟩

/-- Scalar `StageControlBudget` RGSW vs. `ModuleLWE.uniformEnsemble` transfer from `(2 * ℓ)`-sample
rank-1 `ModuleLWE`. Schedule-only wrapper overheads `(kGlue, sGlue, c, dPow)` precede `secret`,
`errMask`, `errBody`, `maxLen`, and `ε`; caller-supplied `maxLen κ` must cover the actual
`ModuleLWE.encInput` length for `B.steps` to bound runtime on game inputs. -/
theorem rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      ∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
        (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (secret κ)
            (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControlUpTo (fun k => 2 * ℓ k) (fun _ => 1) d q maxLen) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
          (fun W κ => distinguishingGame
            (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ) (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dPow (maxLen k)))
          fun κ B => ε κ (prepareControlBudget kGlue sGlue c dPow maxLen B κ) := by
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, _, hup⟩ := exists_withinDistinguisherControl_map
    (computableInPolyTime_rgswShiftWord d q b ℓ m hq hb hℓ hm)
  refine ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun secret errMask errBody maxLen ε hLWE κ B W hW => ?_⟩
  rw [rgsw_distinguishingGame_advantage_eq_moduleLWE]
  exact hLWE κ _ _ (withinModuleLWEControlUpTo_ofWords (hup maxLen κ B W hW))

/-- Scalar `StageControlBudget` two-message RGSW transfer from `(2 * ℓ)`-sample rank-1 `ModuleLWE`
without monotonicity hypotheses. Standard-model one-time fixed-message security; caller-supplied
`maxLen κ` must cover the actual `ModuleLWE.encInput` length for `B.steps` to bound runtime on
game inputs. -/
theorem rgsw_indistinguishableWithin_upTo_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat)) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      ∀ (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
        (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D κ => ModuleLWE.realGame (secret κ)
            (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControlUpTo (fun k => 2 * ℓ k) (fun _ => 1) d q maxLen) ε →
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ)
            (W κ))
          (fun W κ => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ)
            (W κ))
          (WithinDistinguisherControlUpTo (fun k => gluePoly c dPow (maxLen k)))
          fun κ B => 2 * ε κ (prepareControlBudget kGlue sGlue c dPow maxLen B κ) := by
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, _, hup⟩ := exists_withinDistinguisherControl_pairMap
    (computableInPolyTime_rgswShiftWord d q b ℓ m₀ hq hb hℓ hm₀)
    (computableInPolyTime_rgswShiftWord d q b ℓ m₁ hq hb hℓ hm₁)
  exact ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun secret errMask errBody maxLen ε hLWE κ B W hW =>
    (rgsw_twoHop_advantage_le d q b ℓ secret errMask errBody m₀ m₁ W κ).trans
      ((add_le_add (hLWE κ _ _ (withinModuleLWEControlUpTo_ofWords (hup maxLen κ B W hW).1))
        (hLWE κ _ _ (withinModuleLWEControlUpTo_ofWords (hup maxLen κ B W hW).2))).trans_eq
        (two_mul _).symm)⟩

/-- Asymptotic two-message symmetric indistinguishability of RGSW ciphertexts from rank-1
`(2 * ℓ)`-sample `DecisionModuleLWEWith` (arbitrary secret and half-error laws). Standard-model
one-time fixed-message security. -/
theorem rgsw_indistinguishable_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun κ => 2 * ℓ κ) (fun _ => 1) d q secret
      (fun κ => combineRGSWErrorLaw (errMask κ) (errBody κ))) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀)
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
      (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs)
        encUnary (encList encNat)) := by
    simpa only [realEnsemble_map_shiftRGSWWord, uniformEnsemble_map_shiftRGSWWord] using
      hlwe.encoded.map
        (f := fun κ sw => shiftRGSWWord (ℓ κ) (d κ) (q κ) (b κ) (polyResidues (m κ).coeffs) sw)
        (computableInPolyTime_rgswShiftWord d q b ℓ m hq hb hℓ hm)
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Recover asymptotic `ComputationallyIndistinguishable` for RGSW ciphertexts from concrete
`WithinModuleLWEControl` bounds that are negligible along every polynomially bounded
`ControlProfile` (via `decisionModuleLWEWith_of_controlWithin`). -/
theorem rgsw_indistinguishable_of_controlWithin (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀)
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁) :=
  rgsw_indistinguishable_of_moduleLWEWith d q b ℓ secret errMask errBody m₀ m₁ hq hb hℓ hm₀ hm₁
    (decisionModuleLWEWith_of_controlWithin _ _ _ _ _ _ hLWE hneg)

/-- Asymptotic two-message symmetric indistinguishability of RGSW ciphertexts from rank-1
`(2 * ℓ)`-sample `DecisionModuleLWE` (uniform secret and i.i.d. polynomial errors). Standard-model
one-time fixed-message security. -/
theorem rgsw_indistinguishable_of_moduleLWE (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun κ => 2 * ℓ κ) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ
        (fun κ => PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ)))
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs)
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs) m₀)
      (rgswEncodedEnsemble d q b ℓ
        (fun κ => PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ)))
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs)
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs) m₁) := by
  have hlwe' := (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe
  simp only [pi_eq_combineRGSWErrorLaw] at hlwe'
  simpa only [show ∀ κ, polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))) =
      PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ)) from fun κ => by
    unfold polyLaw
    relabel_uniform ((Equiv.funUnique (Fin 1) (Fin (d κ) → ZMod (q κ))).trans
      Negacyclic.coeffsEquiv.symm)] using
    rgsw_indistinguishable_of_moduleLWEWith d q b ℓ _ _ _ m₀ m₁ hq hb hℓ hm₀ hm₁ hlwe'

end Cslib.Crypto.RLWE
