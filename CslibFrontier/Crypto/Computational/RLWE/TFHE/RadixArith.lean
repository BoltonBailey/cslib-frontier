/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith

/-!
# Homomorphic Arbitrary-Width Radix-`B` Integer Arithmetic for TFHE

Formalizes deterministic multi-limb radix-`B` unsigned integer addition (with carry propagation),
subtraction, and comparison (`≥` / `<`) over `LWECiphertext n q` using `fullDomainPBS`
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]), expressing limb
values via `Nat.ofDigits B (List.ofFn ·)` from `CslibFrontier.Foundations.Data.Nat.Radix`:

1. **Carry-buffer radix encoding (`EncryptsLimb`, `lweConst`, `radixLUT`, `negateLimb`)**:
   encodes each limb `v < B` in message space `M = 2 * B` (`1 ≤ B`) so that `a_i + b_i + c_i ≤
   2 * B - 1 < M` never wraps around before bootstrapping. When `B ∣ d`, the nearest-bucket lookup
   table `radixLUT (2 * B) d q g` is flat on `2 * |δ| < d / B` (including wraparound at `v = 0`).
   Ciphertext addition/subtraction and mask materialization reuse `Add`/`Sub` and
   `materializeLWECt` from `CslibFrontier.Crypto.Computational.RLWE.TFHE`.
2. **Constant-budget `k`-limb addition (`tfheRadixAdd`, `tfheRadixAdd_correct`,
   `tfheRadixAdd_decode_correct`)**: recurses over `k` limbs with `Fin.init` / `Fin.last`,
   materializing intermediate sums and refreshed outputs via `materializeLWECt` and refreshing both
   the sum digit `· % B` and carry `· / B` via `fullDomainPBS` under a single `k`-independent
   flat-bucket noise margin on `2 * B_in + max B_c B_fd`. At `k = 0`, zero PBS key, `B ∣ d`, or
   margin hypotheses are required.
3. **`k`-limb unsigned subtraction and comparison (`tfheRadixSub`, `tfheRadixSub_correct`,
   `tfheRadixLt`, `tfheRadixLt_correct`)**: computes two's-complement subtraction via noise-free
   limb complement `negateLimb` and carry-in `1`, proving
   `cout = 1 ↔ Nat.ofDigits B (List.ofFn b) ≤ Nat.ofDigits B (List.ofFn a)`, exact difference
   recovery when `b ≤ a`, and exact `ZMod.modulusSwitch (2 * B)` decoding of the comparison bit
   `if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0` (with `hbudget`
   guarded by `k ≠ 0 →`).

## Scope

* All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
  bounds over `LWECiphertext n q` and `Negacyclic (ZMod q) d`, built directly on
  `TFHE.fullDomainPBS` (which requires `Odd q` and `[NeZero d]`).
* `B_fd := fullDomainPBSNoiseBound ...` is independent of the limb width `k`, so the flat-bucket
  margin and output decoding budget depend on `B`, `d`, `q`, `B_in`, `B_c`, and the key bounds,
  never on `k`.
* `k = 0` is guarded cleanly via `k ≠ 0 →` on `hBd`, `ValidFDPBSKeys`, and the flat-bucket margin
  across all four `tfheRadix*` theorems (and on `hbudget` in `tfheRadixLt_correct`, since at
  `k = 0` the comparison ciphertext is `0`).
* In `tfheRadixAdd_correct` and `tfheRadixAdd_decode_correct`, `1 ≤ B` is derived directly from
  `hcin.1 : cin < 2 * B` (no `hB` binder). In `tfheRadixSub_correct` and `tfheRadixLt_correct`,
  `hB : 1 ≤ B` is minimal because `lweConst (2 * B) q 1` requires `1 < 2 * B`.
* Runtime cost certificates, probabilistic/sub-Gaussian noise bounds, signed two's-complement
  multiplication/division, and computational/circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.EncryptsLimb`: phase invariant for a limb `v < M` with noise `≤ B_err`.
* `Cslib.Crypto.RLWE.TFHE.lweConst`, `Cslib.Crypto.RLWE.TFHE.negateLimb`: noiseless constant LWE
  ciphertext and limbwise `(B - 1) - v` complement.
* `Cslib.Crypto.RLWE.TFHE.radixLUT`: nearest-bucket lookup table on `ZMod (2 * d)` for `M ∣ 2 * d`.
* `Cslib.Crypto.RLWE.TFHE.ValidFDPBSKeys`: bundled validity and sign-margin predicate for
  `fullDomainPBS`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixAdd`, `Cslib.Crypto.RLWE.TFHE.tfheRadixSub`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixLt`: `k`-limb homomorphic addition, subtraction, and `<`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.encryptsLimb_decode`: exact `ZMod.modulusSwitch M` limb recovery.
* `Cslib.Crypto.RLWE.TFHE.radixLUT_flat`: flatness of `radixLUT` on `2 * |δ| < (2 * d) / M`.
* `Cslib.Crypto.RLWE.TFHE.encryptsLimb_negateLimb`,
  `Cslib.Crypto.RLWE.TFHE.encryptsLimb_add`,
  `Cslib.Crypto.RLWE.TFHE.encryptsLimb_fullDomainPBS`: limb complement, addition, and refresh.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixAdd_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixAdd_decode_correct`: constant-budget `k`-limb addition and
  decoding correctness.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixSub_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixLt_correct`: `k`-limb subtraction and comparison correctness.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3--33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75--92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Carry-Buffer Limb Encoding and Radix Identities -/

private theorem ofDigits_ofFn_snoc (B : ℕ) {k : ℕ} (init : Fin k → ℕ) (last : ℕ) :
    Nat.ofDigits B (List.ofFn (Fin.snoc init last)) =
      Nat.ofDigits B (List.ofFn init) + last * B ^ k := by
  rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_castSucc]
  simp

private theorem ofDigits_compl_add (B : ℕ) {k : ℕ} (b : Fin k → ℕ) (hb : ∀ i, b i < B) :
    Nat.ofDigits B (List.ofFn fun i => B - 1 - b i) + Nat.ofDigits B (List.ofFn b) + 1 = B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hB : 1 ≤ B :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hb (Fin.last k))
    have hlo := ih (Fin.init b) fun i => hb i.castSucc
    have hsnoc : Fin.snoc (fun i => B - 1 - Fin.init b i) (B - 1 - b (Fin.last k)) =
        fun i => B - 1 - b i := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.init]
    have hs1 : Nat.ofDigits B (List.ofFn fun i => B - 1 - b i) =
        Nat.ofDigits B (List.ofFn fun i => B - 1 - Fin.init b i) +
          (B - 1 - b (Fin.last k)) * B ^ k := by
      rw [← hsnoc, ofDigits_ofFn_snoc]
    have hs2 : Nat.ofDigits B (List.ofFn b) =
        Nat.ofDigits B (List.ofFn (Fin.init b)) + b (Fin.last k) * B ^ k := by
      simpa only [Fin.snoc_init_self] using ofDigits_ofFn_snoc B (Fin.init b) (b (Fin.last k))
    have hadd : (B - 1 - b (Fin.last k)) * B ^ k + b (Fin.last k) * B ^ k = (B - 1) * B ^ k := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (hb (Fin.last k)))]
    calc Nat.ofDigits B (List.ofFn fun i => B - 1 - b i) + Nat.ofDigits B (List.ofFn b) + 1
        = (Nat.ofDigits B (List.ofFn fun i => B - 1 - Fin.init b i) +
            Nat.ofDigits B (List.ofFn (Fin.init b)) + 1) +
            ((B - 1 - b (Fin.last k)) * B ^ k + b (Fin.last k) * B ^ k) := by omega
      _ = B ^ k + (B - 1) * B ^ k := by rw [hlo, hadd]
      _ = B * B ^ k := by
          rw [add_comm, ← Nat.add_one_mul (B - 1) (B ^ k), Nat.sub_add_cancel hB]
      _ = B ^ (k + 1) := by rw [pow_succ']

/-- Phase invariant asserting `ct` encrypts limb value `v < M` under `binarySecret q s_in` with
integer error magnitude at most `B_err`. -/
@[expose] def EncryptsLimb {n q : ℕ} (M : ℕ) (s_in : Fin n → Bool) (B_err : ℕ)
    (ct : LWECiphertext n q) (v : ℕ) : Prop :=
  v < M ∧ ∃ e : ℤ,
    ct.phase (binarySecret q s_in) = (((v * (q / M) : ℕ) : ℤ) + e : ZMod q) ∧
    |e| ≤ (B_err : ℤ)

/-- Weakening the error bound of `EncryptsLimb`. -/
theorem encryptsLimb_mono {n q M B₁ B₂ : ℕ} {s_in : Fin n → Bool} {ct : LWECiphertext n q} {v : ℕ}
    (hB : B₁ ≤ B₂) (h : EncryptsLimb M s_in B₁ ct v) :
    EncryptsLimb M s_in B₂ ct v := by
  obtain ⟨hv, e, hph, he⟩ := h
  exact ⟨hv, e, hph, he.trans (Int.ofNat_le.mpr hB)⟩

/-- Exact `ZMod.modulusSwitch M` recovery from `EncryptsLimb M s_in B_err ct v`. -/
theorem encryptsLimb_decode {n q M B_err : ℕ} {s_in : Fin n → Bool}
    {ct : LWECiphertext n q} {v : ℕ}
    (h : EncryptsLimb M s_in B_err ct v)
    (hbudget : 2 * M * B_err + 2 * (M - 1) * (q % M) < q) :
    ZMod.modulusSwitch M (ct.phase (binarySecret q s_in)) = (v : ZMod M) := by
  obtain ⟨hv, e, hph, he⟩ := h
  have : NeZero M := ⟨by omega⟩
  have hval : ((v : ZMod M).val : ℤ) = (v : ℤ) := by
    exact_mod_cast ZMod.val_natCast_of_lt hv
  rw [hph, show (((v * (q / M) : ℕ) : ℤ) + e : ZMod q) =
      ((((q / M : ℕ) : ℤ) * ((v : ZMod M).val : ℤ) + e : ℤ) : ZMod q) by
    rw [hval]
    push_cast
    ring]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq he hbudget

/-- Noiseless trivial scalar LWE ciphertext encrypting `v * (q / M)`. -/
@[expose] def lweConst {n : ℕ} (M q v : ℕ) : LWECiphertext n q where
  mask := 0
  body := ((v * (q / M) : ℕ) : ZMod q)

/-- `lweConst M q v` encrypts `v < M` with zero noise. -/
theorem encryptsLimb_lweConst {n M q v : ℕ} (s_in : Fin n → Bool) (hv : v < M) :
    EncryptsLimb M s_in 0 (lweConst (n := n) M q v) v :=
  ⟨hv, 0, by
    simp only [LWECiphertext.phase, lweConst, zero_dotProduct, sub_zero,
      Int.cast_zero, add_zero, Int.cast_natCast], by simp⟩

/-- Homomorphic addition preserves `EncryptsLimb` with summed noise bound whenever `v₁ + v₂ < M`. -/
theorem encryptsLimb_add {n q M B₁ B₂ v₁ v₂ : ℕ} {s_in : Fin n → Bool}
    {ct₁ ct₂ : LWECiphertext n q}
    (hlt : v₁ + v₂ < M)
    (h₁ : EncryptsLimb M s_in B₁ ct₁ v₁) (h₂ : EncryptsLimb M s_in B₂ ct₂ v₂) :
    EncryptsLimb M s_in (B₁ + B₂) (ct₁ + ct₂) (v₁ + v₂) := by
  obtain ⟨_, e₁, hph₁, he₁⟩ := h₁
  obtain ⟨_, e₂, hph₂, he₂⟩ := h₂
  refine ⟨hlt, e₁ + e₂, ?_, ?_⟩
  · rw [LWECiphertext.phase_add, hph₁, hph₂]
    push_cast
    ring
  · have := abs_add_le e₁ e₂
    push_cast
    linarith

private theorem encryptsLimb_sub_const {n q M B_err c v : ℕ} {s_in : Fin n → Bool}
    {ct : LWECiphertext n q} (hv : v ≤ c) (hlt : c - v < M)
    (h : EncryptsLimb M s_in B_err ct v) :
    EncryptsLimb M s_in B_err (lweConst M q c - ct) (c - v) := by
  obtain ⟨_, e, hph, he⟩ := h
  refine ⟨hlt, -e, ?_, by simpa only [abs_neg] using he⟩
  rw [LWECiphertext.phase_sub, hph]
  simp only [LWECiphertext.phase, lweConst, zero_dotProduct, sub_zero, Int.cast_neg]
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hv]
  ring

/-- Noise-free limbwise complement mapping `v < B` to `B - 1 - v < B` in message space `2 * B`. -/
@[expose] def negateLimb {n : ℕ} (B q : ℕ) (ct : LWECiphertext n q) : LWECiphertext n q :=
  lweConst (2 * B) q (B - 1) - ct

/-- `negateLimb` maps an encryption of `v < B` to an encryption of `B - 1 - v < B` with identical
noise bound `B_err`. -/
theorem encryptsLimb_negateLimb {n q B B_err v : ℕ} {s_in : Fin n → Bool}
    {ct : LWECiphertext n q} (hv : v < B) (h : EncryptsLimb (2 * B) s_in B_err ct v) :
    EncryptsLimb (2 * B) s_in B_err (negateLimb B q ct) (B - 1 - v) :=
  encryptsLimb_sub_const (Nat.le_sub_one_of_lt hv) (by omega) h

/-! ### 2. Nearest-Bucket Lookup Table and `fullDomainPBS` Refresh -/

/-- Nearest-bucket lookup table on `ZMod (2 * d)` for message space `M` (intended for `M ∣ 2 * d`
with bucket width `w = (2 * d) / M`): maps bucket `v < M` centered at `v * w` to `g v * (q / M)`.
-/
@[expose] def radixLUT (M d q : ℕ) (g : ℕ → ℕ) (x : ZMod (2 * d)) : ZMod q :=
  let w := (2 * d) / M
  let v := ((x.val + w / 2) / w) % M
  ((g v * (q / M) : ℕ) : ZMod q)

/-- Bucket flatness of `radixLUT`: when `M ∣ 2 * d`, `v < M`, and `2 * |δ| < (2 * d) / M`,
shifting bucket center `v * ((2 * d) / M)` by `δ` modulo `2 * d` stays in bucket `v` (including
wraparound at `v = 0`). -/
theorem radixLUT_flat {M d q v : ℕ} (hdvd : M ∣ 2 * d)
    (g : ℕ → ℕ) (hv : v < M) (δ : ℤ) (hδ : 2 * |δ| < ((2 * d) / M : ℕ)) :
    radixLUT M d q g (((v * ((2 * d) / M) : ℕ) : ZMod (2 * d)) + (δ : ZMod (2 * d))) =
      ((g v * (q / M) : ℕ) : ZMod q) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    have hnn := abs_nonneg δ
    simp only [h0, mul_zero, Nat.zero_div, Nat.cast_zero] at hδ
    omega
  set w := (2 * d) / M
  have hMw : M * w = 2 * d := Nat.mul_div_cancel' hdvd
  have hw_pos : 0 < w := by
    by_contra hw0
    have hwz : w = 0 := Nat.eq_zero_of_not_pos hw0
    rw [hwz, mul_zero] at hMw
    omega
  have : NeZero (2 * d) := ⟨by omega⟩
  have hrem_bounds : 0 ≤ δ + (w / 2 : ℕ) ∧ δ + (w / 2 : ℕ) < (w : ℤ) := by
    by_cases h0 : 0 ≤ δ
    · rw [abs_of_nonneg h0] at hδ
      omega
    · rw [abs_of_neg (lt_of_not_ge h0)] at hδ
      omega
  set r : ℕ := (δ + (w / 2 : ℕ)).toNat
  have hr_lt : r < w := by omega
  have hr_eq : (r : ℤ) = δ + (w / 2 : ℕ) := Int.toNat_of_nonneg hrem_bounds.1
  set x : ZMod (2 * d) := ((v * w : ℕ) : ZMod (2 * d)) + (δ : ZMod (2 * d))
  have hmod_eq : ((x.val + w / 2 : ℕ) : ZMod (2 * d)) = ((v * w + r : ℕ) : ZMod (2 * d)) := by
    calc ((x.val + w / 2 : ℕ) : ZMod (2 * d))
        = x + ((w / 2 : ℕ) : ZMod (2 * d)) := by simp
      _ = ((v * w : ℕ) : ZMod (2 * d)) + ((δ + (w / 2 : ℕ) : ℤ) : ZMod (2 * d)) := by
          simp only [x, Int.cast_add, Int.cast_natCast, add_assoc]
      _ = ((v * w + r : ℕ) : ZMod (2 * d)) := by
          rw [← hr_eq]
          simp
  have hvr_lt : v * w + r < 2 * d := by
    calc v * w + r < v * w + w := Nat.add_lt_add_left hr_lt _
      _ = (v + 1) * w := by rw [add_mul, one_mul]
      _ ≤ M * w := Nat.mul_le_mul_right w hv
      _ = 2 * d := hMw
  have hval_mod : (x.val + w / 2) % (2 * d) = v * w + r := by
    have h := congrArg ZMod.val hmod_eq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hvr_lt] using h
  have hdiv : ((x.val + w / 2) / w) % M = v := by
    set s := x.val + w / 2
    have hdecomp := (Nat.div_add_mod s (2 * d)).symm
    rw [hval_mod, ← hMw] at hdecomp
    have hrew : s = r + w * (v + M * (s / (M * w))) := by
      calc s = M * w * (s / (M * w)) + (v * w + r) := hdecomp
        _ = r + w * (v + M * (s / (M * w))) := by ring
    rw [hrew, Nat.add_mul_div_left r _ hw_pos, Nat.div_eq_of_lt hr_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  change ((g (((x.val + w / 2) / w) % M) * (q / M) : ℕ) : ZMod q) = _
  rw [hdiv]

/-- Bundled validity hypotheses and internal quarter-modulus sign margin for `fullDomainPBS`. -/
structure ValidFDPBSKeys {n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) : Prop where
  /-- Modulus `q` is odd (required by `circuitBootstrap`). -/
  hq_odd : Odd q
  /-- Gadget coverage for the bootstrapping key. -/
  hq_br : q ≤ 2 ^ (ℓ_br * b_br)
  /-- Gadget coverage for the LWE key-switching key. -/
  hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)
  /-- Gadget coverage for the private functional key-switching keys. -/
  hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)
  /-- Gadget coverage for the RGSW CMux output decomposition. -/
  hq_out : q ≤ 2 ^ (ℓ_out * b_out)
  /-- Underlying RLWE secret polynomial and validity witnesses. -/
  valid : ∃ (S : Negacyclic ℤ d)
      (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
      (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
      (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
      (e_ksk : Fin d → Fin ℓ_ks → ℤ),
    (∀ r : Fin d, |S.coeffs r| ≤ B_S) ∧
    IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
    (∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br) ∧
    (∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br) ∧
    (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧
    (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
    (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧
    (∀ j r, |(eb1 j).coeffs r| ≤ B_pf) ∧
    IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
    (∀ j r, |e_ksk j r| ≤ B_ks)
  /-- Internal quarter-modulus sign-bit margin for `circuitBootstrap`. -/
  hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
    q * (1 + BitString.weight s_in) < d * q

/-- Single-limb `fullDomainPBS` evaluation of `radixLUT (2 * B) d q g` refreshes the noise to
`fullDomainPBSNoiseBound` under the `B`-bucket flat-margin condition (`B ∣ d`). -/
theorem encryptsLimb_fullDomainPBS {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B B_sum b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : B ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      2 * (2 * d * B_sum + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (g : ℕ → ℕ) (ct : LWECiphertext n q) (v : ℕ)
    (hct : EncryptsLimb (2 * B) s_in B_sum ct v) (hgv : g v < 2 * B) :
    EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk (radixLUT (2 * B) d q g) ct) (g v) := by
  have hq_pos : 0 < q := hkeys.hq_odd.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have h2Bd : 2 * B ∣ 2 * d := Nat.mul_dvd_mul_left 2 hBd
  have hw_eq : (2 * d) / (2 * B) = d / B := Nat.mul_div_mul_left d B two_pos
  have h2Mw : 2 * B * (d / B) = 2 * d := by
    rw [← hw_eq]
    exact Nat.mul_div_cancel' h2Bd
  have hw_pos : 0 < d / B := Nat.pos_of_ne_zero fun hw0 => by
    have := NeZero.pos d
    rw [hw0, mul_zero] at h2Mw
    omega
  obtain ⟨hv, e_in, hph_in, he_in⟩ := hct
  set w := d / B
  set mSlot : ZMod (2 * d) := ((v * w : ℕ) : ZMod (2 * d))
  set tol : ℚ := (2 * d : ℚ) / q * B_sum + ((2 * B - 1) * w * (q % (2 * B)) : ℕ) / q
  have h0 : radixLUT (2 * B) d q g mSlot = ((g v * (q / (2 * B)) : ℕ) : ZMod q) := by
    have hz := radixLUT_flat (q := q) h2Bd g hv 0 (by
      rw [hw_eq, abs_zero, mul_zero]
      exact_mod_cast hw_pos)
    simpa only [mSlot, hw_eq, Int.cast_zero, add_zero] using hz
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      radixLUT (2 * B) d q g (mSlot + (δ : ZMod (2 * d))) =
        radixLUT (2 * B) d q g mSlot := fun δ hδ => by
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
    have hmQ : (2 * (2 * (d : ℚ) * B_sum + ((2 * B - 1) * w * (q % (2 * B)) : ℕ)) +
        q * (1 + (BitString.weight s_in : ℚ))) < q * (w : ℚ) := by exact_mod_cast hflat_margin
    have hmul : q * (2 * (tol + (1 + (BitString.weight s_in : ℚ)) / 2)) < q * (w : ℚ) := by
      dsimp only [tol]
      field_simp [hqQ.ne']
      linarith
    have hδ_lt : 2 * |δ| < ((2 * d) / (2 * B) : ℕ) := by
      rw [hw_eq]
      exact_mod_cast (by linarith [lt_of_mul_lt_mul_left hmul hqQ.le] : 2 * |(δ : ℚ)| < (w : ℚ))
    have h1 := radixLUT_flat (q := q) h2Bd g hv δ hδ_lt
    rw [hw_eq] at h1
    exact h1.trans h0.symm
  have htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * (((v * (q / (2 * B)) : ℕ) : ℤ) + e_in : ℤ) -
        ((mSlot.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol := by
    obtain ⟨k_wrap, hk⟩ := exists_abs_scaled_div_sub_le_of_dvd (q := q) hBd
      (fun _ => by exact_mod_cast he_in : d ≠ 0 → |(e_in : ℚ)| ≤ (B_sum : ℚ))
    refine ⟨k_wrap, hk.trans ?_⟩
    dsimp only [tol]
    gcongr
    exact show v ≤ 2 * B - 1 by omega
  obtain ⟨S, e_br0, e_br1, em0, em1, eb0, eb1, e_ksk, hS, hcbk, he_br0, he_br1,
    hem0, heb0, hem1, heb1, hksk, he_ksk⟩ := hkeys.valid
  obtain ⟨e_out, hph_out, hbd_out⟩ := fullDomainPBS_correct
    b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hkeys.hq_odd
    hkeys.hq_br hkeys.hq_ks hkeys.hq_pf hkeys.hq_out s_in S hS cbk
    e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk
    (radixLUT (2 * B) d q g) ct mSlot (((v * (q / (2 * B)) : ℕ) : ℤ) + e_in) tol
    (by simpa only [Int.cast_add, Int.cast_natCast] using hph_in) htol hflat hkeys.hmargin
  rw [h0] at hph_out
  exact ⟨hgv, e_out, by simpa only [Int.cast_add, Int.cast_natCast] using hph_out, hbd_out⟩

/-! ### 3. Arbitrary-Width `k`-Limb Addition, Subtraction, and Comparison -/

/-- Homomorphic `k`-limb radix-`B` unsigned integer addition with carry propagation: at each limb,
adds the two operand limbs and the running carry, materializes the sum and refreshed outputs via
`materializeLWECt`, and refreshes the sum digit `· % B` and carry `· / B` via `fullDomainPBS`. -/
@[expose] def tfheRadixAdd {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      LWECiphertext n q → (Fin k → LWECiphertext n q) × LWECiphertext n q
  | 0, _, _, ct_cin => (Fin.elim0, ct_cin)
  | _ + 1, A, B_ct, ct_cin =>
    let (lo, ct_c) := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
      (Fin.init A) (Fin.init B_ct) ct_cin
    let ct_sum := materializeLWECt (A (Fin.last _) + B_ct (Fin.last _) + ct_c)
    let s_k := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q (· % B)) ct_sum)
    let c_next := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q (· / B)) ct_sum)
    (Fin.snoc lo s_k, c_next)

/-- Constant-budget `k`-limb TFHE addition correctness: for any width `k : ℕ`, input limb noise
`≤ B_in`, and carry-in noise `≤ B_c` (`1 ≤ B` follows from `hcin.1`), under a single
`k`-independent flat-bucket noise margin on `2 * B_in + max B_c B_fd` (guarded by `k ≠ 0 →`
together with `B ∣ d` and `ValidFDPBSKeys`), `tfheRadixAdd` produces limbs `s_i < B` with noise
`≤ B_fd`, carry-out `cout < 2` with noise `≤ if k = 0 then B_c else B_fd`, and exact arithmetic
value `Nat.ofDigits B (List.ofFn s) + cout * B ^ k = Nat.ofDigits B (List.ofFn a) +
Nat.ofDigits B (List.ofFn b) + cin`. -/
theorem tfheRadixAdd_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in B_c b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in + max B_c
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (ct_cin : LWECiphertext n q)
    (a b : Fin k → ℕ) (cin : ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (hcin_lt : cin < 2)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i))
    (hcin : EncryptsLimb (2 * B) s_in B_c ct_cin cin) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
    ∃ (s : Fin k → ℕ) (cout : ℕ),
      (∀ i, s i < B) ∧ cout < 2 ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.1 i) (s i)) ∧
      EncryptsLimb (2 * B) s_in (if k = 0 then B_c else B_fd) res.2 cout ∧
      Nat.ofDigits B (List.ofFn s) + cout * B ^ k =
        Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + cin := by
  have hB : 1 ≤ B := by
    have := hcin.1
    omega
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  induction k with
  | zero =>
    exact ⟨Fin.elim0, cin, fun i => i.elim0, hcin_lt, fun i => i.elim0, hcin, by simp⟩
  | succ k ih =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hbd := hBd hne
    have hk := hkeys hne
    have hfm := hflat_margin hne
    obtain ⟨s_lo, c_mid, hs_lo_lt, hcmid_lt, hs_lo, hc_mid, hval_lo⟩ := ih
      (fun _ => hbd) (fun _ => hk) (Fin.init A) (Fin.init B_ct) (Fin.init a) (Fin.init b)
      (fun i => ha_lt i.castSucc) (fun i => hb_lt i.castSucc)
      (fun i => hA i.castSucc) (fun i => hB_ct i.castSucc) (fun _ => hfm)
    have hcmid_max : EncryptsLimb (2 * B) s_in (max B_c B_fd)
        (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk (Fin.init A) (Fin.init B_ct)
          ct_cin).2 c_mid :=
      encryptsLimb_mono (by cases k <;> simp) hc_mid
    have hal := ha_lt (Fin.last k)
    have hbl := hb_lt (Fin.last k)
    set sum_k := a (Fin.last k) + b (Fin.last k) + c_mid
    have hsum_lt : sum_k < 2 * B := by
      dsimp only [sum_k]
      omega
    have hmod_lt : sum_k % B < B := Nat.mod_lt sum_k (by omega)
    have hdiv_lt : sum_k / B < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hsum := encryptsLimb_mono (by omega : B_in + B_in + max B_c B_fd ≤ 2 * B_in + max B_c B_fd)
      (encryptsLimb_add hsum_lt
        (encryptsLimb_add (by omega) (hA (Fin.last k)) (hB_ct (Fin.last k))) hcmid_max)
    have hs_k := encryptsLimb_fullDomainPBS B (2 * B_in + max B_c B_fd)
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hbd s_in cbk ksk hk hfm
      (· % B) _ sum_k hsum (by omega)
    have hc_next := encryptsLimb_fullDomainPBS B (2 * B_in + max B_c B_fd)
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hbd s_in cbk ksk hk hfm
      (· / B) _ sum_k hsum (by omega)
    refine ⟨Fin.snoc s_lo (sum_k % B), sum_k / B,
      Fin.lastCases (by simpa only [Fin.snoc_last] using hmod_lt)
        (fun j => by simpa only [Fin.snoc_castSucc] using hs_lo_lt j), hdiv_lt,
      Fin.lastCases (by simpa only [tfheRadixAdd, Fin.snoc_last, materializeLWECt_eq] using hs_k)
        (fun j => by simpa only [tfheRadixAdd, Fin.snoc_castSucc] using hs_lo j),
      by simpa only [tfheRadixAdd, hne, ↓reduceIte, materializeLWECt_eq] using hc_next, ?_⟩
    have ha_s : Nat.ofDigits B (List.ofFn a) =
        Nat.ofDigits B (List.ofFn (Fin.init a)) + a (Fin.last k) * B ^ k := by
      simpa only [Fin.snoc_init_self] using ofDigits_ofFn_snoc B (Fin.init a) (a (Fin.last k))
    have hb_s : Nat.ofDigits B (List.ofFn b) =
        Nat.ofDigits B (List.ofFn (Fin.init b)) + b (Fin.last k) * B ^ k := by
      simpa only [Fin.snoc_init_self] using ofDigits_ofFn_snoc B (Fin.init b) (b (Fin.last k))
    rw [ofDigits_ofFn_snoc, ha_s, hb_s, pow_succ',
      show Nat.ofDigits B (List.ofFn s_lo) + sum_k % B * B ^ k + sum_k / B * (B * B ^ k) =
        Nat.ofDigits B (List.ofFn s_lo) + (sum_k % B + B * (sum_k / B)) * B ^ k by ring,
      Nat.mod_add_div]
    dsimp only [sum_k]
    linarith [show (c_mid + a (Fin.last k) + b (Fin.last k)) * B ^ k =
      c_mid * B ^ k + a (Fin.last k) * B ^ k + b (Fin.last k) * B ^ k by ring]

/-- Decoding corollary of `tfheRadixAdd_correct`: under the output `ZMod.modulusSwitch (2 * B)`
budget on `if k = 0 then B_c else B_fd`, every output limb and the carry-out decode exactly to
`s i` and `cout`. -/
theorem tfheRadixAdd_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in B_c b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → B ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in + max B_c
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (hbudget :
      let B_out := if k = 0 then B_c
        else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
          b_out ℓ_out
      2 * (2 * B) * B_out + 2 * (2 * B - 1) * (q % (2 * B)) < q)
    (A B_ct : Fin k → LWECiphertext n q) (ct_cin : LWECiphertext n q)
    (a b : Fin k → ℕ) (cin : ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (hcin_lt : cin < 2)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i))
    (hcin : EncryptsLimb (2 * B) s_in B_c ct_cin cin) :
    let res := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
    ∃ (s : Fin k → ℕ) (cout : ℕ),
      (∀ i, s i < B) ∧ cout < 2 ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.1 i).phase (binarySecret q s_in)) =
        (s i : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (cout : ZMod (2 * B)) ∧
      Nat.ofDigits B (List.ofFn s) + cout * B ^ k =
        Nat.ofDigits B (List.ofFn a) + Nat.ofDigits B (List.ofFn b) + cin := by
  obtain ⟨s, cout, hs_lt, hcout_lt, hs_enc, hcout_enc, hval⟩ :=
    tfheRadixAdd_correct B B_in B_c b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
      cbk ksk hkeys hflat_margin A B_ct ct_cin a b cin ha_lt hb_lt hcin_lt hA hB_ct hcin
  refine ⟨s, cout, hs_lt, hcout_lt, fun i => ?_, encryptsLimb_decode hcout_enc hbudget, hval⟩
  have hne : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  exact encryptsLimb_decode (hs_enc i) (by simpa only [hne, ↓reduceIte] using hbudget)

/-- Homomorphic `k`-limb radix-`B` unsigned integer subtraction via two's complement: adds `A`,
the noise-free complement `negateLimb B q (B_ct i)`, and noiseless carry-in `1`. -/
@[expose] def tfheRadixSub {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : (Fin k → LWECiphertext n q) × LWECiphertext n q :=
  tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    (fun i => negateLimb B q (B_ct i)) (lweConst (2 * B) q 1)

/-- Correctness of `k`-limb TFHE unsigned subtraction (`1 ≤ B`): yields `diff` limbs encrypting
`d_i < B` with noise `≤ B_fd` and `cout < 2` with noise `≤ if k = 0 then 0 else B_fd`, satisfying
`Nat.ofDigits B (List.ofFn diff) + cout * B ^ k + Nat.ofDigits B (List.ofFn b) =
Nat.ofDigits B (List.ofFn a) + B ^ k`. -/
theorem tfheRadixSub_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : 1 ≤ B) (hBd : k ≠ 0 → B ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ (diff : Fin k → ℕ) (cout : ℕ),
      (∀ i, diff i < B) ∧ cout < 2 ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.1 i) (diff i)) ∧
      EncryptsLimb (2 * B) s_in (if k = 0 then 0 else B_fd) res.2 cout ∧
      Nat.ofDigits B (List.ofFn diff) + cout * B ^ k + Nat.ofDigits B (List.ofFn b) =
        Nat.ofDigits B (List.ofFn a) + B ^ k ∧
      (cout = 1 ↔ Nat.ofDigits B (List.ofFn b) ≤ Nat.ofDigits B (List.ofFn a)) ∧
      (Nat.ofDigits B (List.ofFn b) ≤ Nat.ofDigits B (List.ofFn a) →
        Nat.ofDigits B (List.ofFn diff) =
          Nat.ofDigits B (List.ofFn a) - Nat.ofDigits B (List.ofFn b)) := by
  obtain ⟨diff, cout, hdiff_lt, hcout_lt, hdiff_enc, hcout_enc, hval⟩ :=
    tfheRadixAdd_correct B B_in 0 b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
      cbk ksk hkeys (fun hk => by simpa only [Nat.zero_max] using hflat_margin hk)
      A (fun i => negateLimb B q (B_ct i)) (lweConst (2 * B) q 1)
      a (fun i => B - 1 - b i) 1 ha_lt (fun i => by
        have := hb_lt i
        omega) (by omega)
      hA (fun i => encryptsLimb_negateLimb (hb_lt i) (hB_ct i))
      (encryptsLimb_lweConst s_in (by omega))
  have hcomp := ofDigits_compl_add B b hb_lt
  have hrel : Nat.ofDigits B (List.ofFn diff) + cout * B ^ k + Nat.ofDigits B (List.ofFn b) =
      Nat.ofDigits B (List.ofFn a) + B ^ k := by omega
  have hdiff_pow : Nat.ofDigits B (List.ofFn diff) < B ^ k := Nat.ofDigits_ofFn_lt diff hdiff_lt
  have hge : cout = 1 ↔ Nat.ofDigits B (List.ofFn b) ≤ Nat.ofDigits B (List.ofFn a) := by
    constructor
    · intro h1
      rw [h1, one_mul] at hrel
      omega
    · intro hle
      by_contra hne
      have h0 : cout = 0 := by omega
      rw [h0, zero_mul, add_zero] at hrel
      omega
  refine ⟨diff, cout, hdiff_lt, hcout_lt, hdiff_enc, hcout_enc, hrel, hge, fun hle => ?_⟩
  have h1 := hge.mpr hle
  rw [h1, one_mul] at hrel
  omega

/-- Homomorphic `k`-limb radix-`B` unsigned strict comparison (`a < b`): returns `1 - cout` from
`tfheRadixSub` with zero additional bootstrapping noise. -/
@[expose] def tfheRadixLt {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : LWECiphertext n q :=
  lweConst (2 * B) q 1 - (tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).2

/-- Correctness of `k`-limb TFHE unsigned comparison (`1 ≤ B`): `tfheRadixLt` encrypts
`if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0` with noise
`≤ if k = 0 then 0 else B_fd`, and decodes exactly under `ZMod.modulusSwitch (2 * B)` (with
`hbudget` guarded by `k ≠ 0 →`, since at `k = 0` the ciphertext is `0`). -/
theorem tfheRadixLt_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : 1 ≤ B) (hBd : k ≠ 0 → B ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (2 * B_in +
          fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (hbudget : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * B) * B_fd + 2 * (2 * B - 1) * (q % (2 * B)) < q)
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let ct_lt := tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    let B_out := if k = 0 then 0
      else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
    let bit := if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0
    EncryptsLimb (2 * B) s_in B_out ct_lt bit ∧
      ZMod.modulusSwitch (2 * B) (ct_lt.phase (binarySecret q s_in)) = (bit : ZMod (2 * B)) := by
  obtain ⟨_, cout, _, hcout_lt, _, hcout_enc, _, hge, _⟩ :=
    tfheRadixSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hB hBd s_in
      cbk ksk hkeys hflat_margin A B_ct a b ha_lt hb_lt hA hB_ct
  set bit := if Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b) then 1 else 0
  have hbit_eq : bit = 1 - cout := by
    by_cases hlt : Nat.ofDigits B (List.ofFn a) < Nat.ofDigits B (List.ofFn b)
    · have h0 : cout = 0 := by
        have := mt hge.mp (not_le.mpr hlt)
        omega
      simp [bit, hlt, h0]
    · have h1 : cout = 1 := hge.mpr (not_lt.mp hlt)
      simp [bit, hlt, h1]
  have henc : EncryptsLimb (2 * B) s_in
      (if k = 0 then 0 else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
        b_pf ℓ_pf B_pf b_out ℓ_out)
      (tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct) bit := by
    rw [hbit_eq]
    exact encryptsLimb_sub_const (Nat.le_of_lt_succ hcout_lt) (by omega) hcout_enc
  refine ⟨henc, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hbit0 : bit = 0 := by simp [bit]
    rw [hbit0, Nat.cast_zero]
    simp only [tfheRadixLt, tfheRadixSub, tfheRadixAdd, LWECiphertext.phase_sub, sub_self,
      ZMod.modulusSwitch]
    simp
  · exact encryptsLimb_decode henc (by simpa only [hk0, ↓reduceIte] using hbudget hk0)

/-! ### 4. Concrete Non-Degenerate Witnesses (`k = 2`, `B = 2`, `d = 8`, `q = 2 ^ 24 - 1`) -/

private def witRadixS : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs fun i => if i.val ≤ 1 then 1 else 0

private def witRadixCBK : CircuitBootKey 1 8 16777215 24 24 :=
  let S : Negacyclic (ZMod 16777215) 8 := castPoly witRadixS
  let e : Negacyclic ℤ 8 := 1
  let mkPFKS (out : Negacyclic (ZMod 16777215) 8) : PrivFuncKSKey 8 8 16777215 24 :=
    { maskKeys := fun i => kskEncrypt 1 S (S.coeffs i • out) (fun _ => 1) (fun _ => e)
      bodyKey := kskEncrypt 1 S out (fun _ => 2) (fun _ => e) }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2
      (fun _ => e) (fun _ => e)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witRadixKSK : LWEKeySwitchKey 8 1 16777215 24 :=
  ⟨fun j r =>
    let a : Fin 1 → ZMod 16777215 := ![1]
    ⟨a, a ⬝ᵥ binarySecret 16777215 ![true] +
      (2 ^ (r.val * 1) : ZMod 16777215) * (castPoly witRadixS).coeffs j + (1 : ZMod 16777215)⟩⟩

private theorem witRadix_validKeys :
    ValidFDPBSKeys (n := 1) (d := 8) (q := 16777215) (ℓ_br := 24) (ℓ_ks := 24) (ℓ_pf := 24)
      1 1 1 1 24 1 1 1 1 ![true] witRadixCBK witRadixKSK := by
  have hS : ∀ r : Fin 8, |witRadixS.coeffs r| ≤ (1 : ℕ) := fun r => by
    fin_cases r <;> decide
  have h1 : ∀ r : Fin 8, |(1 : Negacyclic ℤ 8).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  refine ⟨⟨8388607, by decide⟩, by decide, by decide, by decide, by decide, ?_, by decide⟩
  refine ⟨witRadixS, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
    fun _ => 1, fun _ => 1, fun _ _ => 1, hS, ?_, fun _ _ => h1, fun _ _ => h1,
    fun _ _ => h1, fun _ => h1, fun _ _ => h1, fun _ => h1, ?_, fun _ _ => by simp⟩
  · refine ⟨?_,
      ⟨fun i => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
      ⟨fun i => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩⟩
    intro i
    exact isRGSW_rgswEncrypt 1 (castPoly witRadixS)
      (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2 (fun _ => 1) (fun _ => 1)
  · intro _ _
    simp only [witRadixKSK, LWECiphertext.phase]
    ring

private def witRadixCt (a : Fin 1 → ZMod 16777215) (e : ℤ) (v : ℕ) : LWECiphertext 1 16777215 :=
  ⟨a, a ⬝ᵥ binarySecret 16777215 ![true] + (((v * (16777215 / 4) : ℕ) : ℤ) + e : ZMod 16777215)⟩

private theorem witRadix_enc (a : Fin 1 → ZMod 16777215) (e : ℤ)
    (he : |e| ≤ (2 : ℤ)) (v : ℕ) (hv : v < 4) :
    EncryptsLimb 4 ![true]
      (fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24)
      (witRadixCt a e v) v := by
  refine ⟨hv, e, ?_,
    he.trans (by decide : (2 : ℤ) ≤ fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24)⟩
  simp only [witRadixCt, LWECiphertext.phase]
  ring

-- W1: Two-limb base-2 addition with genuine internal carry propagation (`a = 3 = ![1, 1]`,
-- `b = 3 = ![1, 1]`, `cin = 0`, so limb 0 produces `c_mid = 1` and limb 1 sums `1 + 1 + 1 = 3`
-- to yield `s = ![0, 1]`, `cout = 1`), odd `q = 2 ^ 24 - 1`, `d = 8`, `M = 4`, non-sparse RLWE
-- secret `S = 1 + X`, distinct nonzero masks (`![1]`, `![2]`), and non-cancelling errors (`1`,
-- `2`, sum `3 ≠ 0`).
private example :
    let A : Fin 2 → LWECiphertext 1 16777215 := fun i =>
      witRadixCt ![1] 1 ((![1, 1] : Fin 2 → ℕ) i)
    let B_ct : Fin 2 → LWECiphertext 1 16777215 := fun i =>
      witRadixCt ![2] 2 ((![1, 1] : Fin 2 → ℕ) i)
    let res := tfheRadixAdd 2 1 1 1 1 24 witRadixCBK witRadixKSK A B_ct (lweConst 4 16777215 0)
    ∃ (s : Fin 2 → ℕ) (cout : ℕ),
      (∀ i, s i < 2) ∧ cout < 2 ∧
      (∀ i, ZMod.modulusSwitch 4 ((res.1 i).phase (binarySecret 16777215 ![true])) =
        (s i : ZMod 4)) ∧
      ZMod.modulusSwitch 4 (res.2.phase (binarySecret 16777215 ![true])) = (cout : ZMod 4) ∧
      Nat.ofDigits 2 (List.ofFn s) = 2 ∧ cout = 1 ∧
      Nat.ofDigits 2 (List.ofFn s) + cout * 2 ^ 2 = 6 := by
  obtain ⟨s, cout, hs_lt, hcout_lt, hs_dec, hcout_dec, hval⟩ :=
    tfheRadixAdd_decode_correct (k := 2) 2
      (fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24) 0 1 1 1 1 24 1 1 1 1
      (fun _ => by decide) ![true] witRadixCBK witRadixKSK
      (fun _ => witRadix_validKeys) (fun _ => by decide) (by decide) _ _ (lweConst 4 16777215 0)
      ![1, 1] ![1, 1] 0 (by decide) (by decide) (by decide)
      (fun i => witRadix_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun i => witRadix_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
      (encryptsLimb_lweConst ![true] (by decide))
  have hs_pow : Nat.ofDigits 2 (List.ofFn s) < 4 := Nat.ofDigits_ofFn_lt s hs_lt
  have h6 : Nat.ofDigits 2 (List.ofFn s) + cout * 4 = 6 := by
    have h := hval
    simp only [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h ⊢
    omega
  exact ⟨s, cout, hs_lt, hcout_lt, hs_dec, hcout_dec, by omega, by omega, h6⟩

-- W2: Two-limb base-2 subtraction and comparison on both `a = 1 < b = 3` (`lt = 1`) and
-- `a = 3 ≥ b = 1` (`lt = 0`, `diff = 2`, decoded via `ZMod.modulusSwitch 4`) with distinct
-- nonzero masks (`![1]`, `![2]`) and non-cancelling errors (`1`, `2`, so `A - B_ct` retains
-- mask `![-1]` and error `-1 ≠ 0`).
private example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 16777215 := fun i => witRadixCt ![1] 1 (v i)
    let mkB (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 16777215 := fun i => witRadixCt ![2] 2 (v i)
    let lt₁ := tfheRadixLt 2 1 1 1 1 24 witRadixCBK witRadixKSK (mkA ![1, 0]) (mkB ![1, 1])
    let sub₂ := tfheRadixSub 2 1 1 1 1 24 witRadixCBK witRadixKSK (mkA ![1, 1]) (mkB ![1, 0])
    let lt₂ := tfheRadixLt 2 1 1 1 1 24 witRadixCBK witRadixKSK (mkA ![1, 1]) (mkB ![1, 0])
    ZMod.modulusSwitch 4 (lt₁.phase (binarySecret 16777215 ![true])) = (1 : ZMod 4) ∧
    ZMod.modulusSwitch 4 (lt₂.phase (binarySecret 16777215 ![true])) = (0 : ZMod 4) ∧
    ∃ diff : Fin 2 → ℕ, (∀ i, diff i < 2) ∧
      (∀ i, ZMod.modulusSwitch 4 ((sub₂.1 i).phase (binarySecret 16777215 ![true])) =
        (diff i : ZMod 4)) ∧
      Nat.ofDigits 2 (List.ofFn diff) = 2 := by
  have hlt₁ := (tfheRadixLt_correct (k := 2) 2
    (fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24) 1 1 1 1 24 1 1 1 1
    (by decide) (fun _ => by decide) ![true] witRadixCBK witRadixKSK
    (fun _ => witRadix_validKeys) (fun _ => by decide) (fun _ => by decide) _ _ ![1, 0] ![1, 1]
    (by decide) (by decide)
    (fun i => witRadix_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
    (fun i => witRadix_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))).2
  have hlt₂ := (tfheRadixLt_correct (k := 2) 2
    (fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24) 1 1 1 1 24 1 1 1 1
    (by decide) (fun _ => by decide) ![true] witRadixCBK witRadixKSK
    (fun _ => witRadix_validKeys) (fun _ => by decide) (fun _ => by decide) _ _ ![1, 1] ![1, 0]
    (by decide) (by decide)
    (fun i => witRadix_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
    (fun i => witRadix_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))).2
  obtain ⟨diff, _, hdiff_lt, _, hdiff_enc, _, _, _, hdiff_eq⟩ :=
    tfheRadixSub_correct (k := 2) 2
      (fullDomainPBSNoiseBound 1 8 1 24 1 1 1 24 1 1 24 1 1 24) 1 1 1 1 24 1 1 1 1
      (by decide) (fun _ => by decide) ![true] witRadixCBK witRadixKSK
      (fun _ => witRadix_validKeys) (fun _ => by decide) _ _ ![1, 1] ![1, 0]
      (by decide) (by decide)
      (fun i => witRadix_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun i => witRadix_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  refine ⟨?_, ?_, diff, hdiff_lt,
    fun i => encryptsLimb_decode (hdiff_enc i) (by decide), ?_⟩
  · simpa only [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
      Nat.cast_one] using hlt₁
  · simpa only [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.reduceAdd, Nat.reduceMul, Nat.lt_irrefl, show ¬ (3 < 1) by decide,
      ↓reduceIte, Nat.cast_zero] using hlt₂
  · have h := hdiff_eq (by
      simp only [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide)
    simpa only [Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using h

-- W3: Boundary witness: `k = 0` works at non-divisible `d = 3` (`¬ (2 ∣ 3)`), arbitrary invalid
-- keys, and even modulus `q = 4`, while a carry-free space `M = B = 2` wraps
-- `lweConst 2 4 1 + lweConst 2 4 1` to `0` under `ZMod.modulusSwitch 2`.
private example :
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1),
      ∃ (s : Fin 0 → ℕ) (cout : ℕ),
        cout < 2 ∧
        EncryptsLimb 4 ![false] 0
          (tfheRadixAdd 2 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0 (lweConst 4 4 1)).2 cout ∧
        Nat.ofDigits 2 (List.ofFn s) + cout * 2 ^ 0 = 1) ∧
    ZMod.modulusSwitch 2
      (((lweConst (n := 1) 2 4 1) + (lweConst (n := 1) 2 4 1)).phase (binarySecret 4 ![false])) =
        0 := by
  refine ⟨fun cbk ksk => ?_, ?_⟩
  · obtain ⟨s, cout, _, hcout_lt, _, hcout_enc, hval⟩ :=
      tfheRadixAdd_correct (k := 0) (d := 3) 2 0 0 1 1 1 1 1 0 0 0 0
        (fun h => absurd rfl h) ![false] cbk ksk (fun h => absurd rfl h)
        (fun h => absurd rfl h) Fin.elim0 Fin.elim0 (lweConst 4 4 1) Fin.elim0 Fin.elim0 1
        (fun i => i.elim0) (fun i => i.elim0) (by decide)
        (fun i => i.elim0) (fun i => i.elim0) (encryptsLimb_lweConst ![false] (by decide))
    exact ⟨s, cout, hcout_lt, by simpa using hcout_enc, by simpa using hval⟩
  · rw [LWECiphertext.phase_add]
    have hz : (lweConst (n := 1) 2 4 1).phase (binarySecret 4 ![false]) +
        (lweConst (n := 1) 2 4 1).phase (binarySecret 4 ![false]) = 0 := by
      simp only [LWECiphertext.phase, lweConst, zero_dotProduct, sub_zero, Nat.reduceDiv,
        Nat.reduceMul]
      decide
    rw [hz]
    simp [ZMod.modulusSwitch]

end Cslib.Crypto.RLWE.TFHE
