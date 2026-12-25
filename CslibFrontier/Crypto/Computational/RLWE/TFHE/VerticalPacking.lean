/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Binary.Append
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TFHE Vertical Packing and Vertically Packed Without-Padding PBS

Formalizes TFHE vertical packing (a depth-`k_hi` CMux tree over `2 ^ k_hi` degree-`d` packed LUT
polynomials followed by a `k_lo`-step blind rotation and `sampleExtract`, following
[ChillottiGamaGeorgievaIzabachene2017], ePrint 2017/430, §3.1, Algorithm 5, PDF p. 16) and its
composition with `extractBits` and `circuitBootstrap` into vertically packed without-padding
programmable bootstrapping (`wopPBSVertical`, following
[BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], ePrint 2022/704, §4.2.1, Algorithm 3,
PDF p. 72; background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Packed LUT polynomials (`packLUTPoly`)**: splits a `2 ^ (k_hi + k_lo)`-entry table into
   `2 ^ k_hi` polynomials in `Negacyclic (ZMod q) d` (each holding `2 ^ k_lo` entries in its lowest
   coefficients when `2 ^ k_lo ≤ d`).
2. **Vertical packing (`verticalPack`, `verticalPackNoiseBound`, `verticalPack_correct`)**: selects
   the `idxHi`-th packed polynomial via `RLWE.cmuxTree` (using `2 ^ k_hi` trivial leaf ciphertexts
   instead of `2 ^ (k_hi + k_lo)`), rotates coefficient `idxLo` into constant term `0` via
   `TFHE.blindRotateAcc` with masks `fun r => -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))`
   and `b = 0`, and extracts an LWE ciphertext via `TFHE.sampleExtract`. Total additive noise is at
   most `(k_hi + k_lo) * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`.
3. **Vertically packed WoP-PBS (`wopPBSVertical`, `wopPBSVertical_correct`,
   `wopPBSVertical_decode_correct`)**: replaces the flat `2 ^ (k_hi + k_lo)`-leaf `cmuxTree` of
   `TFHE.wopPBS` with `verticalPack` (keeping `2 ^ k_hi` packed leaves for `2 ^ (k_hi + k_lo)`
   entries) and reuses `TFHE.wopPBSNoiseBound (k_hi + k_lo)` directly with zero additional
   worst-case noise bound beyond `wopPBSNoiseBound`.

## Scope

* **Purely computable definitions**: all four public definitions (`packLUTPoly`, `verticalPack`,
  `verticalPackNoiseBound`, `wopPBSVertical`) are computable (`0` `noncomputable` definitions) and
  directly reuse `RLWE.cmuxTree`, `TFHE.blindRotateAcc`, `TFHE.sampleExtract`, `TFHE.extractBits`,
  `TFHE.circuitBootstrap`, and `TFHE.lweKeySwitch` without re-implementing them.
* **Boundary regimes and derived instances**: `verticalPack_correct`, `wopPBSVertical_correct`, and
  `wopPBSVertical_decode_correct` derive `NeZero d` internally from `hlo : 2 ^ k_lo ≤ d` (no
  redundant `[NeZero d]` binder). At `k_hi = 0` no tree CMuxes run; at `k_lo = 0` no blind-rotation
  steps run. In `verticalPack_correct`, `0 < q ∧ q ≤ 2 ^ (ℓ * b)` is guarded by
  `k_hi ≠ 0 ∨ k_lo ≠ 0 →` (no unguarded `[NeZero q]`). In `wopPBSVertical_correct` and
  `wopPBSVertical_decode_correct`, all 18 key, modulus, noise, and input-phase premises (`hq_odd`,
  `hq_br`, `hq_pf`, `hq_out`, `hq_ks`, `hS`, `hcbk`, `he_br0..heb1`, `hksk`, `heksk`,
  `hmargin_cb`, `hph`, and `he₀_in`) are guarded by `k_hi ≠ 0 ∨ k_lo ≠ 0 →` (and `hmargin_ex`
  quantifies over `Fin (k_hi + k_lo)`). At `k_hi = k_lo = 0`, `verticalPack` returns a zero-mask
  ciphertext `⟨0, table m⟩` and `lweKeySwitch` leaves any zero-mask ciphertext unchanged (even for
  even `q`, `q = 0`, or arbitrary `ksk`), with exact noise `e_out = 0`;
  `wopPBSVertical_decode_correct` derives `NeZero q` from `hdec` and keeps essential
  `[NeZero p_out]`.
* **Differences from published constructions**: compared with
  [ChillottiGamaGeorgievaIzabachene2017] (§3.1, Algorithm 5), `verticalPack` uses public trivial
  leaves, permits a packed block shorter than the ring dimension (`2 ^ k_lo ≤ d` with zero
  padding), and proves deterministic finite-ring phase bounds with full gadget coverage. Compared
  with [BergeratBoudiBourgerieChillottiLigierOrfilaTap2023] (§4.2.1, Algorithm 3), `wopPBSVertical`
  takes a single scaled binary input, uses the library's odd-modulus bit extraction and circuit
  bootstrapping, and explicitly LWE key-switches the single output back to the input key. The Lean
  correctness statements (`verticalPack_correct`, `wopPBSVertical_correct`,
  `wopPBSVertical_decode_correct`) are independent formulations.
* **Relation to sibling modules**: contrasts with
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecision.lean` (`wopPBS`, which evaluates a
  flat `2 ^ p`-leaf `cmuxTree` over scalar trivial leaves without `2 ^ k_lo ≤ d`). Probabilistic
  error games, sub-Gaussian tails, runtime certificates, and computational security reductions are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.packLUTPoly`: packs `2 ^ k_lo` entries of a `2 ^ (k_hi + k_lo)`-entry
  table into a degree-`d` negacyclic polynomial for high-index slice `idxHi : Fin (2 ^ k_hi)`.
* `Cslib.Crypto.RLWE.TFHE.verticalPack`: vertical packing via depth-`k_hi` `RLWE.cmuxTree`,
  `k_lo`-step `TFHE.blindRotateAcc`, and `TFHE.sampleExtract`.
* `Cslib.Crypto.RLWE.TFHE.verticalPackNoiseBound`: worst-case `ℓ_∞` noise bound
  `(k_hi + k_lo) * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSVertical`: vertically packed without-padding programmable
  bootstrapping composing `extractBits`, `circuitBootstrap`, `verticalPack`, and `lweKeySwitch`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.verticalPack_correct`: exact phase and `verticalPackNoiseBound` noise
  bound for `verticalPack` (including `k_hi = 0` and `k_lo = 0`).
* `Cslib.Crypto.RLWE.TFHE.wopPBSVertical_correct`: end-to-end phase correctness of `wopPBSVertical`
  with noise bounded by `wopPBSNoiseBound (k_hi + k_lo)`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSVertical_decode_correct`: `ZMod.modulusSwitch p_out` recovery of
  `outMsg` from `wopPBSVertical` for any arbitrary (not necessarily negacyclic) lookup table.

## References

Constructions follow [ChillottiGamaGeorgievaIzabachene2017] (§3.1, Algorithm 5, PDF p. 16) and
[BergeratBoudiBourgerieChillottiLigierOrfilaTap2023] (§4.2.1, Algorithm 3, PDF p. 72) with the
material differences noted in `## Scope`; the Lean correctness statements are independent
formulations. The remaining entries are background references.

* [L. Bergerat, A. Boudi, Q. Bourgerie, I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap,
  *Parameter Optimization & Larger Precision for
  (T)FHE*][BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], Journal of Cryptology 36,
  Article 28, 2023 (Cryptology ePrint Archive, Report 2022/704).
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3–33.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances in
  Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer, 2017, pp. 377–408 (Cryptology ePrint Archive,
  Report 2017/430).
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Packed LUT Polynomials and Bit-Splitting -/

/-- Pack the `idxHi`-th block of `2 ^ k_lo` entries of `table : Fin (2 ^ (k_hi + k_lo)) → ZMod q`
into the lowest coefficients of a degree-`d` polynomial in `Negacyclic (ZMod q) d`, zero-padding
coefficients at indices `≥ 2 ^ k_lo`. -/
@[expose] def packLUTPoly (d q k_hi k_lo : ℕ) (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (idxHi : Fin (2 ^ k_hi)) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun j : Fin d =>
    if hj : j.val < 2 ^ k_lo then
      table ((finProdFinEquiv (idxHi, ⟨j.val, hj⟩)).cast (pow_add 2 k_hi k_lo).symm)
    else 0

private theorem val_equivFin_eq_of_eq {a b : ℕ} (h : a = b) (u : BitString a) (v : BitString b)
    (huv : ∀ i : Fin a, u i = v ⟨i.val, h ▸ i.isLt⟩) :
    (BitString.equivFin a u).val = (BitString.equivFin b v).val := by
  subst h
  exact congrArg (fun w => (BitString.equivFin a w).val) (funext huv)

private theorem neg_powMod_dot_binarySecret_val {d k : ℕ} (hk : 2 ^ k ≤ d) (bits : BitString k) :
    ((0 : ZMod (2 * d)) -
      (fun r : Fin k => -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))) ⬝ᵥ
        binarySecret (2 * d) bits).val = (BitString.equivFin k bits).val := by
  have : NeZero (2 * d) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hk).ne'⟩
  have hdot : (0 : ZMod (2 * d)) -
      (fun r : Fin k => -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))) ⬝ᵥ
        binarySecret (2 * d) bits = ((BitString.equivFin k bits).val : ZMod (2 * d)) := by
    simp only [zero_sub, dotProduct, binarySecret, neg_mul, Finset.sum_neg_distrib, neg_neg,
      BitString.val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.powMod_def,
      ZMod.natCast_mod]
    exact Finset.sum_congr rfl fun r _ => by cases bits r <;> simp
  rw [hdot, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (lt_of_lt_of_le (BitString.equivFin k bits).isLt hk) (Nat.le_mul_of_pos_left d two_pos))]

/-! ### 2. Vertical Packing (`verticalPack`) -/

/-- TFHE vertical packing: evaluates a depth-`k_hi` `RLWE.cmuxTree` over `2 ^ k_hi` trivial
ciphertexts carrying the packed LUT polynomials `packLUTPoly d q k_hi k_lo table idxHi`, rotates
the selected polynomial by `-∑ r, bitsLo r * 2 ^ r` via `TFHE.blindRotateAcc`, and applies
`TFHE.sampleExtract`. -/
@[expose] def verticalPack {d q : ℕ} [NeZero d] (b ℓ k_hi k_lo : ℕ)
    (selsLo : Fin k_lo → RGSWCiphertext d q ℓ) (selsHi : Fin k_hi → RGSWCiphertext d q ℓ)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) : LWECiphertext d q :=
  let leaves : Fin (2 ^ k_hi) → Ciphertext d q :=
    fun idxHi => ⟨0, packLUTPoly d q k_hi k_lo table idxHi⟩
  let ctTree := cmuxTree b ℓ k_hi selsHi leaves
  let ctRot := blindRotateAcc b selsLo
    (fun r : Fin k_lo => -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))) 0 ctTree
  sampleExtract ctRot

/-- Worst-case `ℓ_∞` output noise bound of `verticalPack`: `k_hi` CMux tree steps plus `k_lo`
blind-rotation CMux steps. -/
@[expose] def verticalPackNoiseBound (k_hi k_lo d b ℓ B_rgsw : ℕ) : ℕ :=
  (k_hi + k_lo) * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)

/-- Exact correctness and noise bound of `verticalPack`: selects
`table ⟨equivFin bitsHi * 2 ^ k_lo + equivFin bitsLo⟩` with integer noise at most
`verticalPackNoiseBound k_hi k_lo d b ℓ B_rgsw`. Derives `NeZero d` from `hlo : 2 ^ k_lo ≤ d` and
guards `hq : 0 < q ∧ q ≤ 2 ^ (ℓ * b)` by `k_hi ≠ 0 ∨ k_lo ≠ 0 →` (no unguarded `[NeZero q]`). -/
theorem verticalPack_correct {d q : ℕ} (b ℓ k_hi k_lo B_rgsw : ℕ)
    (hlo : 2 ^ k_lo ≤ d) (hq : k_hi ≠ 0 ∨ k_lo ≠ 0 → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi)
    (selsLo : Fin k_lo → RGSWCiphertext d q ℓ) (selsHi : Fin k_hi → RGSWCiphertext d q ℓ)
    (eLo0 eLo1 : Fin k_lo → Fin ℓ → Negacyclic ℤ d)
    (eHi0 eHi1 : Fin k_hi → Fin ℓ → Negacyclic ℤ d)
    (hLo : ∀ r, IsRGSW b S (if bitsLo r then 1 else 0) (selsLo r) (eLo0 r) (eLo1 r))
    (hHi : ∀ r, IsRGSW b S (if bitsHi r then 1 else 0) (selsHi r) (eHi0 r) (eHi1 r))
    (heLo0 : ∀ r j i, |(eLo0 r j).coeffs i| ≤ B_rgsw)
    (heLo1 : ∀ r j i, |(eLo1 r j).coeffs i| ≤ B_rgsw)
    (heHi0 : ∀ r j i, |(eHi0 r j).coeffs i| ≤ B_rgsw)
    (heHi1 : ∀ r j i, |(eHi1 r j).coeffs i| ≤ B_rgsw)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    let idxLo := BitString.equivFin k_lo bitsLo
    let idxHi := BitString.equivFin k_hi bitsHi
    ∃ e_out : ℤ,
      (verticalPack (d := d) b ℓ k_hi k_lo selsLo selsHi table).phase S.coeffs =
        table ((finProdFinEquiv (idxHi, idxLo)).cast (pow_add 2 k_hi k_lo).symm) +
          (e_out : ZMod q) ∧
      |e_out| ≤ (verticalPackNoiseBound k_hi k_lo d b ℓ B_rgsw : ℤ) := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  let idxLo := BitString.equivFin k_lo bitsLo
  let idxHi := BitString.equivFin k_hi bitsHi
  let leaves : Fin (2 ^ k_hi) → Ciphertext d q :=
    fun i => ⟨0, packLUTPoly d q k_hi k_lo table i⟩
  let ctTree := cmuxTree b ℓ k_hi selsHi leaves
  have htree : ∃ e_tree : Negacyclic ℤ d,
      ctTree.phase S = packLUTPoly d q k_hi k_lo table idxHi + castPoly e_tree ∧
      ∀ i : Fin d, |e_tree.coeffs i| ≤ k_hi * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
    cases k_hi with
    | zero =>
      refine ⟨0, ?_, fun _ => by simp⟩
      have h0 : idxHi = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp idxHi.isLt)
      simp [ctTree, cmuxTree, leaves, Ciphertext.phase, h0]
    | succ k' =>
      have : NeZero q := ⟨(hq (Or.inl k'.succ_ne_zero)).1.ne'⟩
      obtain ⟨e_t, hph_t, hbd_t⟩ := phase_cmuxTree_bits b ℓ B_rgsw
        (hq (Or.inl k'.succ_ne_zero)).2 S (k' + 1) bitsHi selsHi eHi0 eHi1 hHi heHi0 heHi1 leaves
      exact ⟨e_t, by simpa only [leaves, Ciphertext.phase, zero_mul, sub_zero] using hph_t, hbd_t⟩
  obtain ⟨e_tree, htree_ph, htree_bd⟩ := htree
  let aRot : Fin k_lo → ZMod (2 * d) :=
    fun r => -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))
  have hrot : ∃ e_br : Negacyclic ℤ d,
      (blindRotateAcc b selsLo aRot 0 ctTree).phase S =
        negacyclicMonomial (2 * d - idxLo.val) * packLUTPoly d q k_hi k_lo table idxHi +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ (verticalPackNoiseBound k_hi k_lo d b ℓ B_rgsw : ℤ) := by
    cases k_lo with
    | zero =>
      have h0 : idxLo.val = 0 := Nat.lt_one_iff.mp idxLo.isLt
      have hmon : (negacyclicMonomial (R := ZMod q) (d := d) (2 * d)) = 1 := by
        rw [negacyclicMonomial_eq_pow, negacyclicX_pow_two_mul_d]
      refine ⟨e_tree, ?_, fun i => ?_⟩
      · simp only [blindRotateAcc_eq, Fin.foldl_zero, ZMod.val_zero, Nat.sub_zero,
          Ciphertext.phase_mulConst, h0, hmon, one_mul, htree_ph]
      · simpa only [verticalPackNoiseBound, add_zero, Nat.cast_mul, Nat.cast_ofNat] using htree_bd i
    | succ k' =>
      have : NeZero q := ⟨(hq (Or.inr k'.succ_ne_zero)).1.ne'⟩
      obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotateAcc b B_rgsw
        (k_hi * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)) (hq (Or.inr k'.succ_ne_zero)).2 S bitsLo
        selsLo eLo0 eLo1 hLo heLo0 heLo1 aRot 0 ctTree (packLUTPoly d q k_hi (k' + 1) table idxHi)
        e_tree htree_ph (fun i => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htree_bd i)
      refine ⟨e_br, by rwa [neg_powMod_dot_binarySecret_val hlo bitsLo] at hbr_ph, fun i => ?_⟩
      have hbi := hbr_bd i
      push_cast [verticalPackNoiseBound] at hbi ⊢
      linarith
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := hrot
  refine ⟨e_br.coeffs 0, ?_, hbr_bd 0⟩
  have hc := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs 0) hbr_ph
  simp only [Negacyclic.coeffs_add, Pi.add_apply,
    coeffs_negacyclicMonomial_two_mul_sub_mul (le_trans idxLo.isLt.le hlo), Fin.val_zero,
    Nat.zero_add, lt_of_lt_of_le idxLo.isLt hlo, ↓reduceDIte, packLUTPoly,
    idxLo.isLt, coeffs_mapPoly, Int.coe_castRingHom] at hc
  simpa only [verticalPack, phase_sampleExtract] using hc

/-! ### 3. Vertically Packed Without-Padding PBS (`wopPBSVertical`) -/

/-- Vertically packed without-padding PBS: extracts `k_hi + k_lo` LSB-first bits via
`TFHE.extractBits`, converts them to RGSW selectors via `TFHE.circuitBootstrap`, evaluates `table`
via `verticalPack` (using `2 ^ k_hi` packed degree-`d` leaves instead of `2 ^ (k_hi + k_lo)`), and
key-switches back to `s_in` via `TFHE.lweKeySwitch`. -/
@[expose] def wopPBSVertical {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  let sels := extractBits (k_hi + k_lo) b_br b_ks cbk.bk ksk ct
  let rgsw : Fin (k_hi + k_lo) → RGSWCiphertext d q ℓ_out :=
    fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)
  lweKeySwitch b_ks ksk (verticalPack b_out ℓ_out k_hi k_lo
    (fun r => rgsw ⟨r.val, by omega⟩) (fun r => rgsw ⟨k_lo + r.val, by omega⟩) table)

private theorem wopPBSVertical_zero_phase {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out b_ks : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (table : Fin (2 ^ (0 + 0)) → ZMod q)
    (m : Fin (2 ^ (0 + 0))) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    (wopPBSVertical 0 0 b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase s = table m := by
  have hm : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.isLt)
  have hmon : (negacyclicMonomial (R := ZMod q) (d := d) (2 * d)) = 1 := by
    rw [negacyclicMonomial_eq_pow, negacyclicX_pow_two_mul_d]
  have hdig : ∀ r : ℕ, Radix.digit (2 ^ b_ks) 0 r = 0 := fun r => by
    simp [Radix.digit_eq_div_pow_mod]
  subst hm
  simp [wopPBSVertical, verticalPack, cmuxTree, blindRotateAcc_eq, Ciphertext.mulConst, hmon,
    LWECiphertext.phase, lweKeySwitch_mask, lweKeySwitch_body, sampleExtract_mask,
    sampleExtract_body, hdig, packLUTPoly, finProdFinEquiv]

/-- End-to-end correctness of `wopPBSVertical`: evaluates any `table : Fin (2 ^ (k_hi + k_lo)) →
ZMod q` with no padding bit or negacyclicity restriction and noise bounded by
`wopPBSNoiseBound (k_hi + k_lo)` (matching flat `wopPBS`). Derives `NeZero d` from
`hlo : 2 ^ k_lo ≤ d` and guards all 18 key/modulus premises by `k_hi ≠ 0 ∨ k_lo ≠ 0 →`. -/
theorem wopPBSVertical_correct {n d q ℓ_br ℓ_pf ℓ_ks : ℕ}
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in : ℕ)
    (hlo : 2 ^ k_lo ≤ d) (hq_odd : k_hi ≠ 0 ∨ k_lo ≠ 0 → Odd q)
    (hq_br : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hq_ks : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (hS : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hem0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf)
    (heb0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf)
    (heb1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (heksk : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin_ex : ∀ j : Fin (k_hi + k_lo),
      d * (4 * extractBitShiftBound (k_hi + k_lo) q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (hmargin_cb : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo)))
    (ct : LWECiphertext n q) (e₀_in : ℤ)
    (hph : k_hi ≠ 0 ∨ k_lo ≠ 0 → ct.phase (binarySecret q s_in) =
      ((m.val * (q / 2 ^ (k_hi + k_lo)) : ℕ) : ZMod q) + e₀_in)
    (he₀_in : k_hi ≠ 0 ∨ k_lo ≠ 0 → |e₀_in| ≤ (B_in : ℤ)) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    ∃ e_out : ℤ,
      (wopPBSVertical (d := d) k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase
          (binarySecret q s_in) = table m + (e_out : ZMod q) ∧
      |e_out| ≤ wopPBSNoiseBound (k_hi + k_lo) n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
        b_ks ℓ_ks B_ks := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  by_cases hne : k_hi ≠ 0 ∨ k_lo ≠ 0
  case neg =>
    obtain ⟨rfl, rfl⟩ : k_hi = 0 ∧ k_lo = 0 := (not_or.mp hne).imp not_not.mp not_not.mp
    exact ⟨0, by rw [wopPBSVertical_zero_phase, Int.cast_zero, add_zero], by simp⟩
  have : NeZero q := ⟨(hq_odd hne).pos.ne'⟩
  let bits : BitString (k_hi + k_lo) := (BitString.equivFin (k_hi + k_lo)).symm m
  have hbits_eq (lvl : Fin (k_hi + k_lo)) : bits lvl = m.val.testBit lvl.val := by
    simpa only [bits, Equiv.apply_symm_apply] using (BitString.testBit_equivFin bits lvl).symm
  let sels := extractBits (k_hi + k_lo) b_br b_ks cbk.bk ksk ct
  have hrgsw (lvl : Fin (k_hi + k_lo)) :
      ∃ e₀ e₁ : Fin ℓ_out → Negacyclic ℤ d,
        IsRGSW b_out (castPoly S) (if bits lvl then 1 else 0)
          (circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels lvl)) e₀ e₁ ∧
        (∀ j r, |(e₀ j).coeffs r| ≤
          circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) ∧
        (∀ j r, |(e₁ j).coeffs r| ≤
          circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) := by
    obtain ⟨v, hv_ph, hv_bd⟩ := extractBits_correct (k_hi + k_lo) b_br b_ks B_br B_ks B_in
      (hq_odd hne) (hq_br hne) (hq_ks hne) (castPoly S) s_in cbk.bk e_br0 e_br1 (hcbk hne).1
      (he_br0 hne) (he_br1 hne) ksk e_ksk (hksk hne) (heksk hne) hmargin_ex m ct e₀_in (hph hne)
      (he₀_in hne) lvl
    exact isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf _ (hq_odd hne) (hq_br hne)
      (hq_pf hne) s_in S (hS hne) cbk e_br0 e_br1 em0 em1 eb0 eb1 (hcbk hne) (he_br0 hne)
      (he_br1 hne) (hem0 hne) (heb0 hne) (hem1 hne) (heb1 hne) (sels lvl)
      (bits lvl) v (by simpa only [hbits_eq lvl] using hv_ph) hv_bd (hmargin_cb hne)
  choose eR0 eR1 hR heR0 heR1 using hrgsw
  obtain ⟨e_vp, hvp_ph, hvp_bd⟩ := verticalPack_correct b_out ℓ_out k_hi k_lo _ hlo
    (fun hne => ⟨(hq_odd hne).pos, hq_out hne⟩)
    (castPoly S) (fun r => bits ⟨r.val, by omega⟩) (fun r => bits ⟨k_lo + r.val, by omega⟩)
    (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨r.val, by omega⟩))
    (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨k_lo + r.val, by omega⟩))
    (fun r => eR0 ⟨r.val, by omega⟩) (fun r => eR1 ⟨r.val, by omega⟩)
    (fun r => eR0 ⟨k_lo + r.val, by omega⟩) (fun r => eR1 ⟨k_lo + r.val, by omega⟩)
    (fun r => hR ⟨r.val, by omega⟩) (fun r => hR ⟨k_lo + r.val, by omega⟩)
    (fun r => heR0 ⟨r.val, by omega⟩) (fun r => heR1 ⟨r.val, by omega⟩)
    (fun r => heR0 ⟨k_lo + r.val, by omega⟩) (fun r => heR1 ⟨k_lo + r.val, by omega⟩) table
  have hm_idx : (finProdFinEquiv (BitString.equivFin k_hi fun r => bits ⟨k_lo + r.val, by omega⟩,
      BitString.equivFin k_lo fun r => bits ⟨r.val, by omega⟩)).cast (pow_add 2 k_hi k_lo).symm =
      m := Fin.ext <| by
    simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    rw [← BitString.val_equivFin_append,
      val_equivFin_eq_of_eq (Nat.add_comm k_lo k_hi) _ bits (fun i => by
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
          simp [Fin.append_left, Fin.append_right])]
    exact congrArg Fin.val (Equiv.apply_symm_apply _ m)
  rw [hm_idx] at hvp_ph
  let acc := verticalPack b_out ℓ_out k_hi k_lo
    (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨r.val, by omega⟩))
    (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨k_lo + r.val, by omega⟩)) table
  have hks := phase_lweKeySwitch b_ks (hq_ks hne) (binarySecret q s_in) (castPoly S).coeffs ksk
    e_ksk (hksk hne) acc
  refine ⟨e_vp - lweKSNoise b_ks acc.mask e_ksk, ?_, ?_⟩
  · change (lweKeySwitch b_ks ksk acc).phase (binarySecret q s_in) = _
    rw [hks, hvp_ph, Int.cast_sub]
    ring
  · refine (abs_sub _ _).trans ?_
    simp only [wopPBSNoiseBound, verticalPackNoiseBound, Nat.cast_add] at hvp_bd ⊢
    exact add_le_add hvp_bd (abs_lweKSNoise_le b_ks B_ks acc.mask e_ksk (heksk hne))

/-- Scaled-message decoding correctness for `wopPBSVertical`: recovers `outMsg` under
`ZMod.modulusSwitch p_out` whenever `table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q)` and the
`wopPBSNoiseBound (k_hi + k_lo)` budget holds. -/
theorem wopPBSVertical_decode_correct {n d q ℓ_br ℓ_pf ℓ_ks p_out : ℕ} [NeZero p_out]
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in : ℕ)
    (hlo : 2 ^ k_lo ≤ d) (hq_odd : k_hi ≠ 0 ∨ k_lo ≠ 0 → Odd q)
    (hq_br : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hq_ks : k_hi ≠ 0 ∨ k_lo ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (hS : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hem0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf)
    (heb0 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf)
    (heb1 : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (heksk : k_hi ≠ 0 ∨ k_lo ≠ 0 → ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin_ex : ∀ j : Fin (k_hi + k_lo),
      d * (4 * extractBitShiftBound (k_hi + k_lo) q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (hmargin_cb : k_hi ≠ 0 ∨ k_lo ≠ 0 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo))) (outMsg : ZMod p_out)
    (htable : table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound (k_hi + k_lo) n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
      b_out ℓ_out b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q)
    (ct : LWECiphertext n q) (e₀_in : ℤ)
    (hph : k_hi ≠ 0 ∨ k_lo ≠ 0 → ct.phase (binarySecret q s_in) =
      ((m.val * (q / 2 ^ (k_hi + k_lo)) : ℕ) : ZMod q) + e₀_in)
    (he₀_in : k_hi ≠ 0 ∨ k_lo ≠ 0 → |e₀_in| ≤ (B_in : ℤ)) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    ZMod.modulusSwitch p_out
      ((wopPBSVertical (d := d) k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase
        (binarySecret q s_in)) = outMsg := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  obtain ⟨e_out, hout_ph, hout_bd⟩ := wopPBSVertical_correct k_hi k_lo b_br b_pf b_out ℓ_out b_ks
    B_S B_br B_pf B_ks B_in hlo hq_odd hq_br hq_pf hq_out hq_ks s_in S hS cbk e_br0 e_br1 em0 em1
    eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk heksk hmargin_ex hmargin_cb table
    m ct e₀_in hph he₀_in
  dsimp only
  rw [hout_ph, htable, Nat.cast_mul, ← Int.cast_natCast outMsg.val, ← Int.cast_natCast (q / p_out),
    ← Int.cast_mul, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hout_bd hdec

/-! ### 4. Joint-Satisfiability and Boundary Witnesses -/

-- Witness 1: Non-vacuous `verticalPack_correct` at `k_hi = 1`, `k_lo = 2`, `d = 4` (an 8-entry
-- non-negacyclic table packed into 2 degree-4 polynomials), `q = 65521`, `b = 4`, `ℓ = 4`
-- (`B = 1440`, table spacing `3072 > 2 * B`, separating negatives mod `q`), nonzero secret `S`,
-- nonzero masks `a, a'`, and nonzero error `e`, evaluating `idxHi = 1`, `idxLo = 2` (`index = 6`).
private example :
    let q := 65521
    let S : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let a : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![101, 203, 307, 409]
    let a' : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![503, 607, 709, 811]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let bitsLo : BitString 2 := ![false, true]
    let bitsHi : BitString 1 := ![true]
    let selsLo : Fin 2 → RGSWCiphertext 4 q 4 := fun r =>
      rgswEncrypt 4 S (if bitsLo r then 1 else 0) (fun _ => a) (fun _ => a')
        (fun _ => e) (fun _ => e)
    let selsHi : Fin 1 → RGSWCiphertext 4 q 4 := fun r =>
      rgswEncrypt 4 S (if bitsHi r then 1 else 0) (fun _ => a) (fun _ => a')
        (fun _ => e) (fun _ => e)
    let table : Fin 8 → ZMod q := fun i => (3072 * (i.val + 1) : ZMod q)
    table 6 ≠ -table 2 ∧ 2 * verticalPackNoiseBound 1 2 4 4 4 1 < 3072 ∧
      ∃ e_out : ℤ,
        (verticalPack 4 4 1 2 selsLo selsHi table).phase S.coeffs = table 6 + (e_out : ZMod q) ∧
        |e_out| ≤ (verticalPackNoiseBound 1 2 4 4 4 1 : ℤ) := by
  intro q S a a' e bitsLo bitsHi selsLo selsHi table
  have he : ∀ i : Fin 4, |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  refine ⟨by decide, by decide, verticalPack_correct 4 4 1 2 1 (by decide) (fun _ => by decide) S
    bitsLo bitsHi selsLo selsHi (fun _ _ => e) (fun _ _ => e) (fun _ _ => e) (fun _ _ => e)
    (fun r => isRGSW_rgswEncrypt 4 S (if bitsLo r then 1 else 0) (fun _ => a) (fun _ => a') _ _)
    (fun r => isRGSW_rgswEncrypt 4 S (if bitsHi r then 1 else 0) (fun _ => a) (fun _ => a') _ _)
    (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) table⟩

-- Witness 2: End-to-end `wopPBSVertical_decode_correct` at `k_hi = 2`, `k_lo = 2`, `d = 4`
-- (`2 ^ 4 = 16 > 8 = 2 * d` packed into `2 ^ 2 = 4` degree-4 polynomials), `p_out = 5`, `n = 1`,
-- `b = 4`, `ℓ = 7`, `q = 268435441` (`Odd q`), nonzero `s_in`, `S`, masks, and errors, using
-- `RLWE.kskEncrypt`, matching `wopPBSNoiseBound 4 = 4586820` on non-negacyclic `table` at `m = 13`
-- (`outMsg = 3 : ZMod 5`).
private example :
    let q := 268435441
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := 1
    let Sq : Negacyclic (ZMod q) 4 := castPoly S
    let aP : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![13, 29, 43, 61]
    let aL : Fin 1 → ZMod q := ![17]
    let aIn : Fin 1 → ZMod q := ![(q / 16 : ℕ)]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let cbk : CircuitBootKey 1 4 q 7 7 :=
      { bk := fun i => rgswEncrypt 4 Sq (if s_in i then 1 else 0) (fun _ => aP) (fun _ => aP)
          (fun _ => e) (fun _ => e)
        pfksMask :=
          { maskKeys := fun i => kskEncrypt 4 Sq (Sq.coeffs i • (-Sq)) (fun _ => aP) (fun _ => e)
            bodyKey := kskEncrypt 4 Sq (-Sq) (fun _ => aP) (fun _ => e) }
        pfksBody :=
          { maskKeys := fun i => kskEncrypt 4 Sq (Sq.coeffs i • (1 : Negacyclic (ZMod q) 4))
              (fun _ => aP) (fun _ => e)
            bodyKey := kskEncrypt 4 Sq (1 : Negacyclic (ZMod q) 4) (fun _ => aP) (fun _ => e) } }
    let ksk : LWEKeySwitchKey 4 1 q 7 :=
      ⟨fun j r => ⟨aL, aL ⬝ᵥ binarySecret q s_in + (2 ^ (r.val * 4) : ZMod q) * Sq.coeffs j + 1⟩⟩
    let table : Fin 16 → ZMod q := fun idx =>
      if idx.val = 13 then ((3 * (q / 5) : ℕ) : ZMod q) else 0
    let ct : LWECiphertext 1 q :=
      ⟨aIn, aIn ⬝ᵥ binarySecret q s_in + ((13 * (q / 16) : ℕ) : ZMod q) + 1⟩
    table 5 ≠ -table 13 ∧
      wopPBSNoiseBound (2 + 2) 1 4 4 7 1 1 4 7 1 4 7 4 7 1 = 4586820 ∧
      ZMod.modulusSwitch 5
        ((wopPBSVertical 2 2 4 4 4 7 4 cbk ksk table ct).phase (binarySecret q s_in)) =
          (3 : ZMod 5) := by
  intro q s_in S Sq aP aL aIn e cbk ksk table ct
  have he : ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℕ) := fun _ => by simp [e]
  have hS : ∀ r : Fin 4, |S.coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> simp
  have hcbk : IsCircuitBootKey 4 4 s_in Sq cbk
      (fun _ _ => e) (fun _ _ => e) (fun _ _ => e) (fun _ _ => e) (fun _ => e) (fun _ => e) :=
    ⟨fun i => isRGSW_rgswEncrypt 4 Sq (if s_in i then 1 else 0) (fun _ => aP) (fun _ => aP) _ _,
      ⟨fun i => isKSK_kskEncrypt 4 Sq _ (fun _ => aP) _,
        isKSK_kskEncrypt 4 Sq _ (fun _ => aP) _⟩,
      ⟨fun i => isKSK_kskEncrypt 4 Sq _ (fun _ => aP) _,
        isKSK_kskEncrypt 4 Sq _ (fun _ => aP) _⟩⟩
  have hksk : IsLWEKeySwitchKey 4 (binarySecret q s_in) Sq.coeffs ksk
      (fun _ _ => 1) := fun _ _ => by
    simp only [ksk, LWECiphertext.phase, Int.cast_one]
    ring
  have hodd : Odd q := ⟨134217720, by decide⟩
  have hph : ct.phase (binarySecret q s_in) =
      ((13 * (q / 2 ^ (2 + 2)) : ℕ) : ZMod q) + (1 : ℤ) := by
    simp only [ct, LWECiphertext.phase, Int.cast_one]
    rw [show (2 : ℕ) ^ (2 + 2) = 16 from rfl]
    ring
  refine ⟨by decide, by decide, wopPBSVertical_decode_correct (p_out := 5) 2 2 4 4 4 7 4 1 1 1 1 1
    (by decide) (fun _ => hodd) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) s_in S (fun _ => hS) cbk _ _ _ _ _ _ (fun _ => hcbk) (fun _ _ _ => he)
    (fun _ _ _ => he) (fun _ _ _ => he) (fun _ _ => he) (fun _ _ _ => he) (fun _ _ => he) ksk _
    (fun _ => hksk) (fun _ _ _ => by simp) (by decide) (fun _ => by decide) table ⟨13, by decide⟩
    (3 : ZMod 5) (by decide) (by decide) ct 1 (fun _ => hph) (fun _ => by decide)⟩

-- Witness 3: Boundary cases `k_hi = 0` (single packed polynomial, zero tree CMuxes), `k_lo = 0`
-- (pure depth-`k_hi` CMux tree, zero blind-rotation steps), and `k_hi = k_lo = 0` (trivial
-- single-entry lookup without gadget coverage).
private example (S : Negacyclic (ZMod 17) 2) (table1 : Fin 1 → ZMod 17)
    (table2 : Fin 2 → ZMod 17) :
    verticalPackNoiseBound 0 2 4 4 3 1 = 2 * (2 * 3 * 4 * 15 * 1) ∧
      verticalPackNoiseBound 2 0 4 4 3 1 = 2 * (2 * 3 * 4 * 15 * 1) ∧
      (∃ e_out : ℤ,
        (verticalPack 0 0 0 0 Fin.elim0 Fin.elim0 table1).phase S.coeffs =
          table1 0 + (e_out : ZMod 17) ∧ |e_out| ≤ 0) ∧
      (∃ e_out : ℤ,
        (verticalPack 1 5 0 1 (fun _ => rgswEncrypt 1 S 1 0 0 0 0) Fin.elim0 table2).phase
          S.coeffs = table2 1 + (e_out : ZMod 17) ∧ |e_out| ≤ 0) ∧
      (∃ e_out : ℤ,
        (verticalPack 1 5 1 0 Fin.elim0 (fun _ => rgswEncrypt 1 S 1 0 0 0 0) table2).phase
          S.coeffs = table2 1 + (e_out : ZMod 17) ∧ |e_out| ≤ 0) := by
  have h0 : BitString.equivFin 0 Fin.elim0 = 0 := Fin.ext (by simp)
  have h1 : BitString.equivFin 1 (fun _ => true) = 1 := Fin.ext <| by
    rw [show (BitString.equivFin 1 fun _ => true : ℕ) = _ from
      BitString.val_equivFin_eq_sum (fun _ : Fin 1 => true)]
    simp
  have hf0 : (finProdFinEquiv ((0 : Fin (2 ^ 0)), (0 : Fin (2 ^ 0)))).cast
      (pow_add 2 0 0).symm = 0 := rfl
  have hf1 : (finProdFinEquiv ((0 : Fin (2 ^ 0)), (1 : Fin (2 ^ 1)))).cast
      (pow_add 2 0 1).symm = 1 := rfl
  have hf2 : (finProdFinEquiv ((1 : Fin (2 ^ 1)), (0 : Fin (2 ^ 0)))).cast
      (pow_add 2 1 0).symm = 1 := rfl
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · simpa only [verticalPackNoiseBound, h0, hf0, Nat.add_zero, zero_mul, Nat.cast_zero] using
      verticalPack_correct 0 0 0 0 0 (by decide) (fun h => by simp at h) S Fin.elim0 Fin.elim0
        Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0)
        (fun r => r.elim0) (fun r => r.elim0) table1
  · simpa only [verticalPackNoiseBound, h0, h1, hf1, mul_zero, Nat.cast_zero] using
      verticalPack_correct 1 5 0 1 0 (by decide) (fun _ => by decide) S (fun _ => true)
        Fin.elim0 (fun _ => rgswEncrypt 1 S 1 0 0 0 0) Fin.elim0 0 0 Fin.elim0 Fin.elim0
        (fun _ => isRGSW_rgswEncrypt 1 S 1 0 0 0 0) (fun r => r.elim0)
        (fun _ _ _ => by simp) (fun _ _ _ => by simp)
        (fun r => r.elim0) (fun r => r.elim0) table2
  · simpa only [verticalPackNoiseBound, h0, h1, hf2, mul_zero, Nat.cast_zero] using
      verticalPack_correct 1 5 1 0 0 (by decide) (fun _ => by decide) S Fin.elim0
        (fun _ => true) Fin.elim0 (fun _ => rgswEncrypt 1 S 1 0 0 0 0) Fin.elim0 Fin.elim0 0 0
        (fun r => r.elim0) (fun _ => isRGSW_rgswEncrypt 1 S 1 0 0 0 0)
        (fun r => r.elim0) (fun r => r.elim0)
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) table2

end Cslib.Crypto.RLWE.TFHE
