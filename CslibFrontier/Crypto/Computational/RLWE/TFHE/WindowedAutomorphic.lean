/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div

import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Windowed Automorphic Blind Rotation and Empty-Bucket Skipping

Extends `CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic` with windowed `w`-key
automorphism key-switching (`τ_{5^1}, …, τ_{5^w}` plus `τ_{2d - 1}`) and empty-bucket skipping
over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, `d = 2 ^ m`, `h = d / 2`) for arbitrary integer LWE
secrets `s_in : Fin n → ℤ` (background: [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013], [LyubashevskyPeikertRegev2010]):

1. **Key bundle and active-bucket schedule** (`WindowedAutBootKey`, `IsWindowedAutBootKey`,
   `windowedAutStepCount`, `windowedAutMaxSteps`, `windowedAutStepCount_anti`,
   `windowedAutStepCount_le_max`, `windowedAutStepCount_le_unwindowed`): stores `n` monomial RGSW
   keys together with `w` generator automorphism keys `ak r` for `τ_{5 ^ (r.val + 1)}` and
   `akNeg` for `τ_{2d - 1}`. Empty leading slots (and any empty coset) cost zero key-switches,
   and every gap `δ` between active buckets executes in `δ ⌈/⌉ w` key-switches via `applyJump`.
2. **Windowed blind rotation** (`windowedAutBRNoiseBound`, `windowedAutBlindRotate`,
   `windowedAutBlindRotateImpl`, `windowedAutBlindRotate_eq_windowedAutBlindRotateImpl`,
   `phase_windowedAutBlindRotate`): shares a single list-recursive coset walker across both cosets,
   provides a materialized `Vector`-backed `@[csimp]` compiler implementation using
   `Nat.powMod 5 e (2 * 2 ^ m)`, and proves the exact phase identity with additive noise bounded by
   `windowedAutBRNoiseBound ... (countOdd a) (windowedAutStepCount w m n a)`.
3. **End-to-end windowed automorphic PBS** (`windowedAutPBS`, `windowedAutPBSNoiseBound`,
   `phase_windowedAutPBS`, `windowedAutPBS_correct`, `windowedAutPBS_decode_correct`): reuses
   `lweModSwitchOdd`, `lweModSwitchOdd_mask_zero_or_odd`, and `phase_lweModSwitchOdd_error_le`
   from `CslibFrontier/Crypto/Computational/RLWE/TFHE/Automorphic.lean` with input-independent
   worst-case key-switch budget `windowedAutMaxSteps w m n`.

## Scope

This module provides deterministic algebraic phase identities, exact key-switch step counts, and
worst-case base-`2^b` gadget `ℓ_∞` noise bounds for windowed `w`-key automorphic blind rotation
and PBS over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, `1 ≤ w`). Sub-Gaussian noise tails, batched
multi-message variants, native runtime certificates, and computational security reductions are out
of scope. Unlike `CslibFrontier/Crypto/Computational/RLWE/TFHE/Automorphic.lean` (fixed `w = 1` with
`2 ^ m + 1` key-switches across both cosets), this module uses `w` power-of-5 keys and skips empty
leading buckets and empty cosets, achieving `windowedAutMaxSteps w m n < 2 ^ m + 1` whenever
`n = 0` or (`1 < w` and `n + 1 < 2 ^ m`), and strictly lower worst-case PBS noise than
`autPBSNoiseBound` whenever additionally `0 < ℓ_ak * b_ak * B_ak`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.WindowedAutBootKey`, `Cslib.Crypto.RLWE.TFHE.IsWindowedAutBootKey`:
  windowed `w`-key automorphic bootstrapping key bundle and validity predicate.
* `Cslib.Crypto.RLWE.TFHE.negCosetTarget`,
  `Cslib.Crypto.RLWE.TFHE.posCosetTarget`, `Cslib.Crypto.RLWE.TFHE.activeIndices`,
  `Cslib.Crypto.RLWE.TFHE.gapStepCount`, `Cslib.Crypto.RLWE.TFHE.windowedAutStepCount`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutMaxSteps`: coset targets, active index filter, recursive
  `Nat.ceilDiv` gap accumulator, exact input-dependent automorphism key-switch count, and
  input-independent worst-case step bound.
* `Cslib.Crypto.RLWE.TFHE.windowedAutBRNoiseBound`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutBlindRotate`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutBlindRotateImpl`: additive blind-rotation noise bound,
  windowed coset-walk blind rotation with empty-bucket skipping, and its materialized
  `Vector`-backed compiler implementation.
* `Cslib.Crypto.RLWE.TFHE.windowedAutPBS`, `Cslib.Crypto.RLWE.TFHE.windowedAutPBSNoiseBound`:
  end-to-end windowed automorphic programmable bootstrapping and its worst-case noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.windowedAutBlindRotate_eq_windowedAutBlindRotateImpl`: `@[csimp]`
  compiler replacement eliminating closure nesting and reducing Galois exponents via `Nat.powMod`.

* `Cslib.Crypto.RLWE.TFHE.windowedAutStepCount_anti`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutStepCount_le_max`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutStepCount_le_unwindowed`: window-width monotonicity and upper
  bounds on `windowedAutStepCount`.
* `Cslib.Crypto.RLWE.TFHE.phase_windowedAutBlindRotate`: windowed blind-rotation phase identity
  and additive noise bound parameterized by `countOdd a` and `windowedAutStepCount w m n a`.
* `Cslib.Crypto.RLWE.TFHE.phase_windowedAutPBS`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutPBS_correct`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutPBS_decode_correct`: raw phase identity, LUT evaluation
  correctness, and `ZMod.modulusSwitch p` decoding under `windowedAutPBSNoiseBound`.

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

/-! ### 1. Key Bundle and Active-Bucket Step Schedule -/

/-- Windowed automorphic bootstrapping key bundle over `Negacyclic (ZMod q) (2 ^ m)`: `n` monomial
RGSW keys, `w` power-of-5 automorphism keys (`ak r` for `τ_{5 ^ (r.val + 1)}`), and `akNeg` for
`τ_{2 * 2^m - 1}`. -/
@[ext]
structure WindowedAutBootKey (w m q ℓ_g ℓ_ak n : ℕ) where
  /-- Monomial RGSW bootstrapping ciphertexts encrypting `X^{(s_in i : ZMod (2 * 2^m)).val}`. -/
  bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g
  /-- Windowed RLWE automorphism keys where `ak r` switches `τ_{5 ^ (r.val + 1)}`. -/
  ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak
  /-- RLWE automorphism key-switching key for `τ_{2 * 2^m - 1}`. -/
  akNeg : KeySwitchKey (2 ^ m) q ℓ_ak

/-- Validity predicate for `WindowedAutBootKey` under RLWE secret `S` and arbitrary integer LWE
secret `s_in : Fin n → ℤ`. -/
@[expose] def IsWindowedAutBootKey {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ i : Fin n,
    IsRGSW b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) (wbk.bk i) (e₀ i) (e₁ i)) ∧
  (∀ r : Fin w,
    IsKSK b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) (wbk.ak r) (e_ak r)) ∧
  IsKSK b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
    wbk.akNeg e_neg

/-- Negative-coset target residue `-5^(2^m / 2 - r)` in `ZMod (2 * 2 ^ m)`. -/
@[expose] def negCosetTarget (m r : ℕ) : ZMod (2 * 2 ^ m) :=
  -((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r))

/-- Positive-coset target residue `5^(2^m / 2 - 1 - r)` in `ZMod (2 * 2 ^ m)`. -/
@[expose] def posCosetTarget (m r : ℕ) : ZMod (2 * 2 ^ m) :=
  (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r)

/-- Strictly ascending list of bucket indices `r < 2 ^ m / 2` present in mask `a`. -/
@[expose] def activeIndices {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m))
    (target : ℕ → ZMod (2 * 2 ^ m)) : List ℕ :=
  (List.range (2 ^ m / 2)).filter fun r => decide (∃ i : Fin n, a i = target r)

/-- Total ceiling key-switch count across sorted active indices from `prev` to `endPos`. -/
@[expose] def gapStepCount (w endPos : ℕ) : ℕ → List ℕ → ℕ
  | prev, [] => (endPos - prev) ⌈/⌉ w
  | prev, r :: rs => (r - prev) ⌈/⌉ w + gapStepCount w endPos r rs

/-- Exact number of RLWE automorphism key-switches executed by `windowedAutBlindRotate` on mask
`a` with window width `w`. -/
@[expose] def windowedAutStepCount (w m n : ℕ) (a : Fin n → ZMod (2 * 2 ^ m)) : ℕ :=
  let h := 2 ^ m / 2
  let negs := activeIndices a (negCosetTarget m)
  let poss := activeIndices a (posCosetTarget m)
  let negSteps := match negs with
    | [] => 0
    | r₀ :: rs => gapStepCount w h r₀ rs + 1
  let posSteps := match poss with
    | [] => 0
    | p₀ :: ps =>
      (if negs.isEmpty then 0 else (p₀ + 1) ⌈/⌉ w) + gapStepCount w (h - 1) p₀ ps
  negSteps + posSteps

/-- Input-independent upper bound on `windowedAutStepCount w m n a`. -/
@[expose] def windowedAutMaxSteps (w m n : ℕ) : ℕ :=
  if n = 0 then 0 else min (2 ^ m + 1) ((2 ^ m + (n + 1) * (w - 1)) / w + 1)

/-- Purely additive worst-case `ℓ_∞` noise bound for `windowedAutBlindRotate` with `c_odd` odd
mask entries and `k_steps` automorphism key-switches. -/
@[expose] def windowedAutBRNoiseBound (m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak c_odd k_steps : ℕ) : ℕ :=
  c_odd * (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1) * B_rgsw) +
    k_steps * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1) * B_ak)

/-- Input-independent worst-case `ℓ_∞` noise bound for `windowedAutPBS`. -/
@[expose] def windowedAutPBSNoiseBound
    (w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  windowedAutBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n (windowedAutMaxSteps w m n) +
    2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

private theorem ceilDiv_anti {w₁ w₂ : ℕ} (h1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂) (δ : ℕ) :
    δ ⌈/⌉ w₂ ≤ δ ⌈/⌉ w₁ := by
  refine (ceilDiv_le_iff_le_mul (by omega : 0 < w₂)).mpr ?_
  calc δ ≤ w₁ * (δ ⌈/⌉ w₁) := (ceilDiv_le_iff_le_mul (by omega : 0 < w₁)).mp le_rfl
    _ ≤ w₂ * (δ ⌈/⌉ w₁) := Nat.mul_le_mul_right _ h12

private theorem ceilDiv_le_self_nat (δ w : ℕ) : δ ⌈/⌉ w ≤ δ := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  rcases w with _ | w
  · simp
  · rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · simp [Nat.div_eq_of_lt (by omega : w < w + 1)]
    · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
        have h : w ≤ w * δ := Nat.le_mul_of_pos_right w hδ
        rw [show (w + 1) * δ = w * δ + δ by ring]
        omega)

private theorem gapStepCount_anti {w₁ w₂ : ℕ} (h1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂)
    (endPos prev : ℕ) (rs : List ℕ) :
    gapStepCount w₂ endPos prev rs ≤ gapStepCount w₁ endPos prev rs := by
  induction rs generalizing prev with
  | nil => exact ceilDiv_anti h1 h12 _
  | cons r rs ih => exact Nat.add_le_add (ceilDiv_anti h1 h12 _) (ih r)

private theorem gapStepCount_le_sub (w endPos prev : ℕ) (rs : List ℕ)
    (hle : prev ≤ endPos) (hpw : (prev :: rs).Pairwise (· < ·))
    (hbnd : ∀ r ∈ rs, r ≤ endPos) :
    gapStepCount w endPos prev rs ≤ endPos - prev := by
  induction rs generalizing prev with
  | nil => exact ceilDiv_le_self_nat _ w
  | cons r rs ih =>
    have hlt : prev < r := (List.pairwise_cons.mp hpw).1 r (by simp)
    have hr_le : r ≤ endPos := hbnd r (by simp)
    have htail := ih r hr_le (List.pairwise_cons.mp hpw).2 (fun x hx => hbnd x (by simp [hx]))
    have hstep := ceilDiv_le_self_nat (r - prev) w
    simp only [gapStepCount]
    omega

private theorem gapStepCount_le_div (w endPos prev : ℕ) (rs : List ℕ)
    (hle : prev ≤ endPos) (hpw : (prev :: rs).Pairwise (· < ·))
    (hbnd : ∀ r ∈ rs, r ≤ endPos) :
    gapStepCount w endPos prev rs ≤ (endPos - prev + (rs.length + 1) * (w - 1)) / w := by
  induction rs generalizing prev with
  | nil =>
    simp only [gapStepCount, Nat.ceilDiv_eq_add_pred_div, List.length_nil, zero_add, one_mul]
    exact Nat.div_le_div_right (by omega)
  | cons r rs ih =>
    have hlt : prev < r := (List.pairwise_cons.mp hpw).1 r (by simp)
    have hr_le : r ≤ endPos := hbnd r (by simp)
    have htail := ih r hr_le (List.pairwise_cons.mp hpw).2 (fun x hx => hbnd x (by simp [hx]))
    simp only [gapStepCount, Nat.ceilDiv_eq_add_pred_div, List.length_cons]
    have hstep : (r - prev + w - 1) / w = (r - prev + (w - 1)) / w := by
      cases w with
      | zero => simp
      | succ w =>
        rw [show r - prev + (w + 1) - 1 = r - prev + w by omega, Nat.add_sub_cancel]
    rw [hstep]
    refine (Nat.add_le_add_left htail _).trans (Nat.div_add_div_le_add_div.trans ?_)
    refine Nat.div_le_div_right ?_
    have hmul : (rs.length + 1 + 1) * (w - 1) = (w - 1) + (rs.length + 1) * (w - 1) := by ring
    omega

/-- Window-width monotonicity: enlarging the automorphism key window from `w₁` to `w₂` never
increases `windowedAutStepCount`. -/
theorem windowedAutStepCount_anti {w₁ w₂ m n : ℕ} (h1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂)
    (a : Fin n → ZMod (2 * 2 ^ m)) :
    windowedAutStepCount w₂ m n a ≤ windowedAutStepCount w₁ m n a := by
  simp only [windowedAutStepCount]
  refine Nat.add_le_add ?_ ?_
  · cases activeIndices a (negCosetTarget m) with
    | nil => exact le_rfl
    | cons r₀ rs => exact Nat.add_le_add_right (gapStepCount_anti h1 h12 _ r₀ rs) 1
  · cases activeIndices a (posCosetTarget m) with
    | nil => exact le_rfl
    | cons p₀ ps =>
      refine Nat.add_le_add ?_ (gapStepCount_anti h1 h12 _ p₀ ps)
      split_ifs
      · exact le_rfl
      · exact ceilDiv_anti h1 h12 _

/-! ### 2. Windowed Coset-Walk Operations -/

private def applyJump {m q ℓ_ak : ℕ} (w b_ak : ℕ)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak) (δ : ℕ)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  if h : 0 < w ∧ 0 < δ then
    let s := min δ w
    have hs : s - 1 < w := by omega
    let ct' := automorphKeySwitch b_ak ℓ_ak (5 ^ s) odd_five.pow (ak ⟨s - 1, hs⟩) ct
    applyJump w b_ak ak (δ - s) ct'
  else ct
termination_by δ

private def walkActive {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ℕ → ZMod (2 * 2 ^ m)) (endPos : ℕ) :
    ℕ → List ℕ → Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q
  | prev, [], acc => applyJump w b_ak ak (endPos - prev) acc
  | prev, r :: rs, acc =>
    let acc' := applyJump w b_ak ak (r - prev) acc
    walkActive b_g b_ak bk ak a target endPos r rs (mulBucket b_g bk a (target r) acc')

/-- Windowed `w`-key automorphic blind rotation over `Negacyclic (ZMod q) (2 ^ m)` with empty
leading-bucket and empty-coset skipping. -/
def windowedAutBlindRotate {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let h := 2 ^ m / 2
  let negs := activeIndices a (negCosetTarget m)
  let poss := activeIndices a (posCosetTarget m)
  let accNeg : Ciphertext (2 ^ m) q := match negs with
    | [] => ⟨0, tv⟩
    | r₀ :: rs =>
      let initTv := galoisAutomorph (5 ^ r₀) odd_five.pow
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv)
      let c := walkActive b_g b_ak wbk.bk wbk.ak a (negCosetTarget m) h r₀ rs
        (mulBucket b_g wbk.bk a (negCosetTarget m r₀) ⟨0, initTv⟩)
      automorphKeySwitch b_ak ℓ_ak (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) wbk.akNeg c
  let accPos : Ciphertext (2 ^ m) q := match poss with
    | [] => accNeg
    | p₀ :: ps =>
      let pre : Ciphertext (2 ^ m) q :=
        if negs.isEmpty then ⟨0, galoisAutomorph (5 ^ (p₀ + 1)) odd_five.pow tv⟩
        else applyJump w b_ak wbk.ak (p₀ + 1) accNeg
      walkActive b_g b_ak wbk.bk wbk.ak a (posCosetTarget m) (h - 1) p₀ ps
        (mulBucket b_g wbk.bk a (posCosetTarget m p₀) pre)
  accPos.mulConst (negacyclicMonomial (2 * 2 ^ m - b.val))

/-! ### 2b. Materialized `Vector`-Backed Implementation of `windowedAutBlindRotate` -/

private theorem odd_powMod_five (m e : ℕ) : Odd (Nat.powMod 5 e (2 * 2 ^ m)) := by
  rw [Nat.powMod_def, Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ m)), ← Nat.odd_iff]
  exact odd_five.pow

private theorem galoisAutomorph_powMod_five {m q : ℕ} (e : ℕ)
    (p : Negacyclic (ZMod q) (2 ^ m)) :
    galoisAutomorph (Nat.powMod 5 e (2 * 2 ^ m)) (odd_powMod_five m e) p =
      galoisAutomorph (5 ^ e) odd_five.pow p :=
  galoisAutomorph_congr _ _ (by rw [Nat.powMod_def, Nat.mod_mod]) p

private def applyJumpVec {w m q ℓ_ak : ℕ} (b_ak : ℕ)
    (akVec : Vector (Vector (Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) ℓ_ak) w)
    (δ : ℕ) (ct : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
  if h : 0 < w ∧ 0 < δ then
    let s := min δ w
    have hs : s - 1 < w := by omega
    let k := Nat.powMod 5 s (2 * 2 ^ m)
    let ct' := automorphKeySwitchVec (Nat.two_pow_pos m) b_ak k akVec[s - 1] ct
    applyJumpVec b_ak akVec (δ - s) ct'
  else ct
termination_by δ

private theorem vecToCt_applyJumpVec {w m q ℓ_ak : ℕ} (b_ak : ℕ)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak) (δ : ℕ)
    (ct : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    vecToCt (applyJumpVec b_ak (Vector.ofFn fun r => kskToVec (ak r)) δ ct) =
      applyJump w b_ak ak δ (vecToCt ct) := by
  induction δ using Nat.strong_induction_on generalizing ct with
  | ind δ ih =>
    unfold applyJumpVec applyJump
    by_cases h : 0 < w ∧ 0 < δ
    · rw [dite_eq_left h, dite_eq_left h]
      dsimp only
      set s := min δ w
      have hs_lt : s - 1 < w := by omega
      rw [ih (δ - s) (by omega), Vector.getElem_ofFn,
        vecToCt_automorphKeySwitchVec (Nat.two_pow_pos m) b_ak
          (Nat.powMod 5 s (2 * 2 ^ m)) (odd_powMod_five m s)]
      congr 1
      simp only [s, automorphKeySwitch, Ciphertext.mapAut, galoisAutomorph_powMod_five]
    · rw [dite_eq_right h, dite_eq_right h]

private def walkActiveVec {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (akVec : Vector (Vector (Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) ℓ_ak) w)
    (aVec : Vector (ZMod (2 * 2 ^ m)) n) (target : ℕ → ZMod (2 * 2 ^ m)) (endPos : ℕ) :
    ℕ → List ℕ → Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) →
      Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)
  | prev, [], acc => applyJumpVec b_ak akVec (endPos - prev) acc
  | prev, r :: rs, acc =>
    let acc' := applyJumpVec b_ak akVec (r - prev) acc
    walkActiveVec b_g b_ak bk akVec aVec target endPos r rs
      (mulBucketVec b_g bk aVec (target r) acc')

private theorem vecToCt_walkActiveVec {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ℕ → ZMod (2 * 2 ^ m))
    (endPos prev : ℕ) (rs : List ℕ)
    (acc : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
    vecToCt (walkActiveVec b_g b_ak bk (Vector.ofFn fun r => kskToVec (ak r)) (Vector.ofFn a)
      target endPos prev rs acc) =
      walkActive b_g b_ak bk ak a target endPos prev rs (vecToCt acc) := by
  induction rs generalizing prev acc with
  | nil => exact vecToCt_applyJumpVec b_ak ak (endPos - prev) acc
  | cons r rs ih =>
    simp only [walkActiveVec, walkActive]
    rw [ih, vecToCt_mulBucketVec, vecToCt_applyJumpVec]

/-- Materialized `Vector`-backed compiler implementation of `windowedAutBlindRotate`, maintaining
`(mask, body)` as `Vector (ZMod q) (2 ^ m)` pairs across all jumps and buckets and reducing each
Galois exponent `5 ^ e` modulo `2 * 2 ^ m` via `Nat.powMod`. -/
def windowedAutBlindRotateImpl {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) : Ciphertext (2 ^ m) q :=
  let hd : 0 < 2 ^ m := Nat.two_pow_pos m
  let h := 2 ^ m / 2
  let aVec := Vector.ofFn a
  let akVec := Vector.ofFn fun r : Fin w => kskToVec (wbk.ak r)
  let tvVec := polyToVec tv
  let negs := activeIndices a (negCosetTarget m)
  let poss := activeIndices a (posCosetTarget m)
  let accNeg : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) := match negs with
    | [] => (Vector.replicate (2 ^ m) 0, tvVec)
    | r₀ :: rs =>
      let initTv := galoisAutomorphVec hd (Nat.powMod 5 r₀ (2 * 2 ^ m))
        (galoisAutomorphVec hd (2 * 2 ^ m - 1) tvVec)
      let c := walkActiveVec b_g b_ak wbk.bk akVec aVec (negCosetTarget m) h r₀ rs
        (mulBucketVec b_g wbk.bk aVec (negCosetTarget m r₀) (Vector.replicate (2 ^ m) 0, initTv))
      automorphKeySwitchVec hd b_ak (2 * 2 ^ m - 1) (kskToVec wbk.akNeg) c
  let accPos : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) := match poss with
    | [] => accNeg
    | p₀ :: ps =>
      let pre : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m) :=
        if negs.isEmpty then
          (Vector.replicate (2 ^ m) 0,
            galoisAutomorphVec hd (Nat.powMod 5 (p₀ + 1) (2 * 2 ^ m)) tvVec)
        else applyJumpVec b_ak akVec (p₀ + 1) accNeg
      walkActiveVec b_g b_ak wbk.bk akVec aVec (posCosetTarget m) (h - 1) p₀ ps
        (mulBucketVec b_g wbk.bk aVec (posCosetTarget m p₀) pre)
  let mono := polyToVec (negacyclicMonomial (R := ZMod q) (d := 2 ^ m) (2 * 2 ^ m - b.val))
  vecToCt (negacyclicMulVec mono accPos.1, negacyclicMulVec mono accPos.2)

/-- Compiled code replaces `windowedAutBlindRotate` with `windowedAutBlindRotateImpl`, preventing
exponential closure nesting across consecutive automorphism key-switches and reducing `5 ^ e`
modulo `2 * 2 ^ m` via `Nat.powMod`. -/
@[csimp] theorem windowedAutBlindRotate_eq_windowedAutBlindRotateImpl :
    @windowedAutBlindRotate = @windowedAutBlindRotateImpl := by
  funext w m q ℓ_g ℓ_ak n b_g b_ak wbk a b tv
  unfold windowedAutBlindRotate windowedAutBlindRotateImpl
  have hmul (c : Vector (ZMod q) (2 ^ m) × Vector (ZMod q) (2 ^ m)) :
      vecToCt (negacyclicMulVec (polyToVec (negacyclicMonomial (2 * 2 ^ m - b.val))) c.1,
        negacyclicMulVec (polyToVec (negacyclicMonomial (2 * 2 ^ m - b.val))) c.2) =
        (vecToCt c).mulConst (negacyclicMonomial (2 * 2 ^ m - b.val)) := by
    simp only [Ciphertext.mulConst, vecToCt, vecToPoly_negacyclicMulVec, vecToPoly_polyToVec]
  dsimp only
  rw [hmul]
  congr 1
  cases activeIndices a (negCosetTarget m) with
  | nil =>
    cases activeIndices a (posCosetTarget m) with
    | nil => simp only [vecToCt, vecToPoly_replicate_zero, vecToPoly_polyToVec]
    | cons p₀ ps =>
      dsimp only
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [vecToCt_walkActiveVec, vecToCt_mulBucketVec]
      simp only [vecToCt, vecToPoly_replicate_zero,
        vecToPoly_galoisAutomorphVec (Nat.two_pow_pos m) _ (odd_powMod_five m (p₀ + 1)),
        galoisAutomorph_powMod_five, vecToPoly_polyToVec]
  | cons r₀ rs =>
    cases activeIndices a (posCosetTarget m) with
    | nil =>
      dsimp only
      rw [vecToCt_automorphKeySwitchVec (Nat.two_pow_pos m) b_ak (2 * 2 ^ m - 1)
          (odd_two_mul_two_pow_sub_one m), vecToCt_walkActiveVec, vecToCt_mulBucketVec]
      simp only [vecToCt, vecToPoly_replicate_zero,
        vecToPoly_galoisAutomorphVec (Nat.two_pow_pos m) _ (odd_powMod_five m r₀),
        galoisAutomorph_powMod_five,
        vecToPoly_galoisAutomorphVec (Nat.two_pow_pos m) _ (odd_two_mul_two_pow_sub_one m),
        vecToPoly_polyToVec]
    | cons p₀ ps =>
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [vecToCt_walkActiveVec, vecToCt_mulBucketVec, vecToCt_applyJumpVec,
        vecToCt_automorphKeySwitchVec (Nat.two_pow_pos m) b_ak (2 * 2 ^ m - 1)
          (odd_two_mul_two_pow_sub_one m), vecToCt_walkActiveVec, vecToCt_mulBucketVec]
      simp only [vecToCt, vecToPoly_replicate_zero,
        vecToPoly_galoisAutomorphVec (Nat.two_pow_pos m) _ (odd_powMod_five m r₀),
        galoisAutomorph_powMod_five,
        vecToPoly_galoisAutomorphVec (Nat.two_pow_pos m) _ (odd_two_mul_two_pow_sub_one m),
        vecToPoly_polyToVec]

/-- End-to-end windowed automorphic TFHE programmable bootstrapping for arbitrary integer LWE
secrets `s_in : Fin n → ℤ`. -/
def windowedAutPBS {w m q ℓ_g ℓ_ak ℓ_ks n : ℕ} (b_g b_ak b_ks : ℕ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (ct_in : LWECiphertext n q) : LWECiphertext n q :=
  let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let ct_ms := lweModSwitchOdd (2 * 2 ^ m) ct_in
  let acc := windowedAutBlindRotate b_g b_ak wbk ct_ms.mask ct_ms.body (testPoly f)
  lweKeySwitch b_ks ksk (sampleExtract acc)

/-! ### 3. Coset Partition and Step-Count Bounds -/

private theorem activeIndices_pairwise {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m))
    (target : ℕ → ZMod (2 * 2 ^ m)) : (activeIndices a target).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem activeIndices_mem_lt {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m))
    (target : ℕ → ZMod (2 * 2 ^ m)) {r : ℕ} (hr : r ∈ activeIndices a target) :
    r < 2 ^ m / 2 :=
  List.mem_range.mp (List.mem_of_mem_filter hr)

private theorem activeIndices_length_le_filter {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m))
    (target : ℕ → ZMod (2 * 2 ^ m))
    (hinj : ∀ r₁ r₂, r₁ < 2 ^ m / 2 → r₂ < 2 ^ m / 2 → target r₁ = target r₂ → r₁ = r₂)
    (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i r, r < 2 ^ m / 2 → a i = target r → P i) :
    (activeIndices a target).length ≤ (Finset.univ.filter P).card := by
  have hsub : (activeIndices a target).toFinset.image target ⊆
      (Finset.univ.filter P).image a := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hrm := List.mem_toFinset.mp hr
    obtain ⟨i, hi⟩ := of_decide_eq_true (List.mem_filter.mp hrm).2
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP i r (activeIndices_mem_lt a target hrm) hi⟩,
        hi⟩
  have hnd : (activeIndices a target).Nodup :=
    (activeIndices_pairwise a target).imp fun h => ne_of_lt h
  calc (activeIndices a target).length
      = (activeIndices a target).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = ((activeIndices a target).toFinset.image target).card :=
        (Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq =>
          hinj r₁ r₂ (activeIndices_mem_lt a target (List.mem_toFinset.mp hr₁))
            (activeIndices_mem_lt a target (List.mem_toFinset.mp hr₂)) heq).symm
    _ ≤ ((Finset.univ.filter P).image a).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter P).card := Finset.card_image_le

private theorem activeIndices_length_sum_le {m n : ℕ} (hm : 1 ≤ m)
    (a : Fin n → ZMod (2 * 2 ^ m)) :
    (activeIndices a (negCosetTarget m)).length +
      (activeIndices a (posCosetTarget m)).length ≤ n := by
  let Pneg (i : Fin n) := ∃ r < 2 ^ m / 2, a i = negCosetTarget m r
  let Ppos (i : Fin n) := ∃ r < 2 ^ m / 2, a i = posCosetTarget m r
  have h1 := activeIndices_length_le_filter a (negCosetTarget m)
    (fun r₁ r₂ hr₁ hr₂ h =>
      congrArg Fin.val (negTarget_inj hm (r₁ := ⟨r₁, hr₁⟩) (r₂ := ⟨r₂, hr₂⟩) h))
    Pneg (fun _ r hr hi => ⟨r, hr, hi⟩)
  have h2 := activeIndices_length_le_filter a (posCosetTarget m)
    (fun r₁ r₂ hr₁ hr₂ h =>
      congrArg Fin.val (posTarget_inj hm (r₁ := ⟨r₁, hr₁⟩) (r₂ := ⟨r₂, hr₂⟩) h))
    Ppos (fun _ r hr hi => ⟨r, hr, hi⟩)
  have hdisj : Disjoint (Finset.univ.filter Pneg) (Finset.univ.filter Ppos) := by
    rw [Finset.disjoint_filter]
    rintro i _ ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
    exact negTarget_ne_posTarget hm ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (h1.symm.trans h2)
  calc _ ≤ (Finset.univ.filter Pneg).card + (Finset.univ.filter Ppos).card := Nat.add_le_add h1 h2
    _ = (Finset.univ.filter Pneg ∪ Finset.univ.filter Ppos).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter Pneg ∪ Finset.univ.filter Ppos)

private theorem list_sum_active_eq {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ℕ → ZMod (2 * 2 ^ m))
    (g : ZMod (2 * 2 ^ m) → M)
    (hg0 : ∀ r < 2 ^ m / 2, (∀ i, a i ≠ target r) → g (target r) = 0) :
    ((activeIndices a target).map fun r => g (target r)).sum =
      ∑ r : Fin (2 ^ m / 2), g (target r.val) := by
  have hfilter (l : List ℕ) (h0 : ∀ r ∈ l, (∀ i, a i ≠ target r) → g (target r) = 0) :
      ((l.filter fun r => decide (∃ i : Fin n, a i = target r)).map fun r => g (target r)).sum =
        (l.map fun r => g (target r)).sum := by
    induction l with
    | nil => simp
    | cons r rs ih =>
      by_cases hex : ∃ i : Fin n, a i = target r
      · simp [hex, ih (fun x hx => h0 x (by simp [hx]))]
      · have hnot : ∀ i, a i ≠ target r := not_exists.mp hex
        simp [hex, h0 r (by simp) hnot, ih (fun x hx => h0 x (by simp [hx]))]
  have hrange (k : ℕ) : ((List.range k).map fun r => g (target r)).sum =
      ∑ r : Fin k, g (target r.val) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Fin.sum_univ_castSucc, ih]
      rfl
  rw [activeIndices, hfilter _ (fun r hr => hg0 r (List.mem_range.mp hr)), hrange]

private theorem activeIndices_lt_of_eq {m n : ℕ} {a : Fin n → ZMod (2 * 2 ^ m)}
    {g : ℕ → ZMod (2 * 2 ^ m)} {r₀ r : ℕ} {rs : List ℕ}
    (hact : activeIndices a g = r₀ :: rs) (hr : r = r₀ ∨ r ∈ rs) : r < 2 ^ m / 2 :=
  activeIndices_mem_lt a g (by simp [hact, hr])

/-- `windowedAutStepCount w m n a` never exceeds the unwindowed `2 ^ m + 1` key-switches of
`autBlindRotate`. -/
theorem windowedAutStepCount_le_unwindowed {w m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m)) :
    windowedAutStepCount w m n a ≤ 2 ^ m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [windowedAutStepCount, activeIndices]
  have h2h : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hh_pos : 0 < 2 ^ m / 2 := halfDim_pos hm
  simp only [windowedAutStepCount]
  have hN : (match activeIndices a (negCosetTarget m) with
      | [] => 0 | r₀ :: rs => gapStepCount w (2 ^ m / 2) r₀ rs + 1) ≤ 2 ^ m / 2 + 1 := by
    cases hne : activeIndices a (negCosetTarget m) with
    | nil => exact Nat.zero_le _
    | cons r₀ rs =>
      have h := gapStepCount_le_sub w (2 ^ m / 2) r₀ rs
        (activeIndices_lt_of_eq hne (.inl rfl)).le (hne ▸ activeIndices_pairwise a _)
        (fun _ hx => (activeIndices_lt_of_eq hne (.inr hx)).le)
      exact Nat.add_le_add_right (h.trans (Nat.sub_le _ _)) 1
  have hP : (match activeIndices a (posCosetTarget m) with
      | [] => 0
      | p₀ :: ps => (if (activeIndices a (negCosetTarget m)).isEmpty then 0
          else (p₀ + 1) ⌈/⌉ w) + gapStepCount w (2 ^ m / 2 - 1) p₀ ps) ≤ 2 ^ m / 2 := by
    cases hpe : activeIndices a (posCosetTarget m) with
    | nil => exact Nat.zero_le _
    | cons p₀ ps =>
      have hp₀ := activeIndices_lt_of_eq hpe (.inl rfl)
      have h1 := gapStepCount_le_sub w (2 ^ m / 2 - 1) p₀ ps (by omega)
        (hpe ▸ activeIndices_pairwise a _)
        (fun _ hx => Nat.le_sub_one_of_lt (activeIndices_lt_of_eq hpe (.inr hx)))
      have h2 : (if (activeIndices a (negCosetTarget m)).isEmpty then 0
          else (p₀ + 1) ⌈/⌉ w) ≤ p₀ + 1 := by
        split_ifs
        · exact Nat.zero_le _
        · exact ceilDiv_le_self_nat _ w
      exact (Nat.add_le_add h2 h1).trans (by omega)
  omega

private theorem gapStepCount_active_div_le (w : ℕ) {m n : ℕ}
    (a : Fin n → ZMod (2 * 2 ^ m)) (g : ℕ → ZMod (2 * 2 ^ m))
    (endPos r₀ : ℕ) (rs : List ℕ) (hact : activeIndices a g = r₀ :: rs)
    (hend : 2 ^ m / 2 - 1 ≤ endPos) :
    gapStepCount w endPos r₀ rs ≤ (endPos - r₀ + (rs.length + 1) * (w - 1)) / w :=
  gapStepCount_le_div w endPos r₀ rs
    ((Nat.le_sub_one_of_lt (activeIndices_lt_of_eq hact (.inl rfl))).trans hend)
    (hact ▸ activeIndices_pairwise a g)
    (fun _ hx => (Nat.le_sub_one_of_lt (activeIndices_lt_of_eq hact (.inr hx))).trans hend)

private theorem windowedAutStepCount_le_div_bound {w m n : ℕ} (hm : 1 ≤ m)
    (a : Fin n → ZMod (2 * 2 ^ m)) :
    windowedAutStepCount w m n a ≤ (2 ^ m + (n + 1) * (w - 1)) / w + 1 := by
  have h2h : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  have hh_pos : 0 < 2 ^ m / 2 := halfDim_pos hm
  have hlen := activeIndices_length_sum_le hm a
  simp only [windowedAutStepCount]
  cases hne : activeIndices a (negCosetTarget m) with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, zero_add]
    cases hpe : activeIndices a (posCosetTarget m) with
    | nil => exact Nat.zero_le _
    | cons p₀ ps =>
      refine (gapStepCount_active_div_le w a _ _ p₀ ps hpe le_rfl).trans
        ((Nat.div_le_div_right ?_).trans (Nat.le_succ _))
      have := Nat.mul_le_mul_right (w - 1) (show ps.length + 1 ≤ n + 1 by
        simp only [hne, hpe, List.length_nil, List.length_cons] at hlen
        omega)
      omega
  | cons r₀ rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hN := gapStepCount_active_div_le w a _ (2 ^ m / 2) r₀ rs hne (Nat.sub_le _ _)
    cases hpe : activeIndices a (posCosetTarget m) with
    | nil =>
      refine Nat.add_le_add_right (hN.trans (Nat.div_le_div_right ?_)) 1
      have := Nat.mul_le_mul_right (w - 1) (show rs.length + 1 ≤ n + 1 by
        simp only [hne, hpe, List.length_nil, List.length_cons] at hlen
        omega)
      omega
    | cons p₀ ps =>
      have hP := gapStepCount_active_div_le w a _ (2 ^ m / 2 - 1) p₀ ps hpe le_rfl
      have hlead : (p₀ + 1) ⌈/⌉ w = (p₀ + 1 + (w - 1)) / w := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        cases w with
        | zero => simp
        | succ w => exact congrArg (· / (w + 1)) (by omega)
      have hmul := Nat.mul_le_mul_right (w - 1)
        (show rs.length + 1 + 1 + (ps.length + 1) ≤ n + 1 by
          simp only [hne, hpe, List.length_cons] at hlen
          omega)
      have hp₀ := activeIndices_lt_of_eq hpe (.inl rfl)
      rw [Nat.add_right_comm]
      refine Nat.add_le_add_right ?_ 1
      calc gapStepCount w (2 ^ m / 2) r₀ rs +
            ((p₀ + 1) ⌈/⌉ w + gapStepCount w (2 ^ m / 2 - 1) p₀ ps)
          ≤ (2 ^ m / 2 - r₀ + (rs.length + 1) * (w - 1)) / w +
            ((p₀ + 1 + (w - 1)) / w +
              (2 ^ m / 2 - 1 - p₀ + (ps.length + 1) * (w - 1)) / w) :=
            Nat.add_le_add hN (hlead ▸ Nat.add_le_add_left hP _)
        _ ≤ ((2 ^ m / 2 - r₀ + (rs.length + 1) * (w - 1)) +
            ((p₀ + 1 + (w - 1)) +
              (2 ^ m / 2 - 1 - p₀ + (ps.length + 1) * (w - 1)))) / w :=
            (Nat.add_le_add_left Nat.div_add_div_le_add_div _).trans Nat.div_add_div_le_add_div
        _ ≤ (2 ^ m + (n + 1) * (w - 1)) / w := by
            refine Nat.div_le_div_right ?_
            have hsum_le : (2 ^ m / 2 - r₀) + (p₀ + 1 + (2 ^ m / 2 - 1 - p₀)) ≤ 2 ^ m := by omega
            linarith

/-- Input-independent upper bound: `windowedAutStepCount w m n a` never exceeds
`windowedAutMaxSteps w m n`. -/
theorem windowedAutStepCount_le_max {w m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m)) :
    windowedAutStepCount w m n a ≤ windowedAutMaxSteps w m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [windowedAutStepCount, windowedAutMaxSteps, activeIndices]
  by_cases hn0 : n = 0
  · subst hn0
    have hlen_sum := activeIndices_length_sum_le hm a
    have hne : activeIndices a (negCosetTarget m) = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hpe : activeIndices a (posCosetTarget m) = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    simp [windowedAutStepCount, windowedAutMaxSteps, hne, hpe]
  · simp only [windowedAutMaxSteps, hn0, ↓reduceIte, le_min_iff]
    exact ⟨windowedAutStepCount_le_unwindowed a,
      windowedAutStepCount_le_div_bound hm a⟩

/-! ### 4. Phase and Noise Correctness Proofs -/

private theorem phase_applyJump {w m q ℓ_ak : ℕ} [NeZero q] (hw : 1 ≤ w)
    (b_ak B_ak : ℕ) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m))
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak)
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hak : ∀ r : Fin w,
      IsKSK b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) (ak r) (e_ak r))
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (δ : ℕ) (x : ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m))
    (acc : Ciphertext (2 ^ m) q) (e_acc : Negacyclic ℤ (2 ^ m)) (B_acc : ℕ)
    (hacc : acc.phase S = negacyclicMonomial x.val * tv + castPoly e_acc)
    (he_acc : ∀ i, |e_acc.coeffs i| ≤ B_acc) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (applyJump w b_ak ak δ acc).phase S =
        negacyclicMonomial ((5 : ZMod (2 * 2 ^ m)) ^ δ * x).val *
          galoisAutomorph (5 ^ δ) odd_five.pow tv + castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤
        B_acc + (δ ⌈/⌉ w) * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
  induction δ using Nat.strong_induction_on generalizing x tv acc e_acc B_acc with
  | ind δ ih =>
    unfold applyJump
    by_cases hδ : 0 < δ
    · have hcond : 0 < w ∧ 0 < δ := ⟨by omega, hδ⟩
      rw [dite_eq_left hcond]
      set s := min δ w
      have hs_eq : s - 1 + 1 = s := by omega
      obtain ⟨e_s, hph_s, hbd_s⟩ := phase_automorphStep b_ak B_ak hq_ak (5 ^ s) odd_five.pow S
        (ak ⟨s - 1, by omega⟩) (e_ak ⟨s - 1, by omega⟩) (hs_eq ▸ hak ⟨s - 1, by omega⟩)
        (he_ak ⟨s - 1, by omega⟩) x tv acc e_acc B_acc hacc he_acc
      obtain ⟨e_r, hph_r, hbd_r⟩ := ih (δ - s) (by omega) _ _ _ e_s _ hph_s hbd_s
      refine ⟨e_r, ?_, fun i => ?_⟩
      · have hcomp : galoisAutomorph (5 ^ (δ - s)) odd_five.pow
            (galoisAutomorph (5 ^ s) odd_five.pow tv) =
            galoisAutomorph (5 ^ δ) odd_five.pow tv := by
          rw [galoisAutomorph_comp]
          exact galoisAutomorph_congr _ _ (by rw [← pow_add, Nat.sub_add_cancel (by omega)]) _
        rw [hph_r, hcomp, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          Nat.sub_add_cancel (by omega)]
      · have hstep : δ ⌈/⌉ w = 1 + (δ - s) ⌈/⌉ w := by
          rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
          by_cases hle : δ ≤ w
          · rw [show s = δ from min_eq_left hle, Nat.sub_self, zero_add,
              Nat.div_eq_of_lt (by omega : w - 1 < w), add_zero]
            exact Nat.div_eq_of_lt_le (by omega : 1 * w ≤ δ + w - 1)
              (by omega : δ + w - 1 < (1 + 1) * w)
          · push Not at hle
            rw [show s = w from min_eq_right hle.le,
              show δ + w - 1 = w + (δ - w + w - 1) by omega, Nat.add_div_left _ (by omega),
              Nat.add_comm]
        have h := hbd_r i
        rw [hstep]
        push_cast at h ⊢
        linarith
    · rw [dite_eq_right (by omega : ¬ (0 < w ∧ 0 < δ))]
      have hδ0 : δ = 0 := by omega
      subst hδ0
      exact ⟨e_acc, by simpa [galoisAutomorph_one] using hacc, fun i => by
        simpa [Nat.ceilDiv_eq_add_pred_div, Nat.div_eq_of_lt (by omega : w - 1 < w)] using
          he_acc i⟩

private theorem phase_walkActive {w m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (hw : 1 ≤ w)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hbk : ∀ i, IsRGSW b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
      (bk i) (e₀ i) (e₁ i))
    (hak : ∀ r : Fin w,
      IsKSK b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) (ak r) (e_ak r))
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ℕ → ZMod (2 * 2 ^ m))
    (endPos prev : ℕ) (rs : List ℕ)
    (hle : prev ≤ endPos) (hpw : (prev :: rs).Pairwise (· < ·))
    (hbnd : ∀ r ∈ rs, r ≤ endPos)
    (x : ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m))
    (acc : Ciphertext (2 ^ m) q) (e_acc : Negacyclic ℤ (2 ^ m)) (B_acc : ℕ)
    (hacc : acc.phase S = negacyclicMonomial x.val * tv + castPoly e_acc)
    (he_acc : ∀ i, |e_acc.coeffs i| ≤ B_acc) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (walkActive b_g b_ak bk ak a target endPos prev rs acc).phase S =
        negacyclicMonomial
          ((5 : ZMod (2 * 2 ^ m)) ^ (endPos - prev) * x +
            (rs.map fun r => (5 : ZMod (2 * 2 ^ m)) ^ (endPos - r) *
              bucketSum a s_in (target r)).sum).val *
          galoisAutomorph (5 ^ (endPos - prev)) odd_five.pow tv + castPoly e_out ∧
      ∀ i, |e_out.coeffs i| ≤
        B_acc + (rs.map fun r => countEq a (target r)).sum *
          (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
        gapStepCount w endPos prev rs * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) := by
  induction rs generalizing prev x tv acc e_acc B_acc with
  | nil =>
    simpa [walkActive, gapStepCount] using
      phase_applyJump hw b_ak B_ak hq_ak S ak e_ak hak he_ak (endPos - prev) x tv acc e_acc B_acc
        hacc he_acc
  | cons r rs ih =>
    have hlt : prev < r := (List.pairwise_cons.mp hpw).1 r (by simp)
    have hr_le : r ≤ endPos := hbnd r (by simp)
    obtain ⟨e_j, hph_j, hbd_j⟩ := phase_applyJump hw b_ak B_ak hq_ak S ak e_ak hak he_ak
      (r - prev) x tv acc e_acc B_acc hacc he_acc
    obtain ⟨e_b, hph_b, hbd_b⟩ := phase_mulBucket b_g B_rgsw hq_g S s_in bk e₀ e₁ hbk he₀ he₁
      a (target r) _ _ _ e_j _ hph_j hbd_j
    obtain ⟨e_out, hph_out, hbd_out⟩ := ih r hr_le (List.pairwise_cons.mp hpw).2
      (fun y hy => hbnd y (by simp [hy])) _ _ _ e_b _ hph_b hbd_b
    refine ⟨e_out, ?_, fun i => ?_⟩
    · have hcomp : galoisAutomorph (5 ^ (endPos - r)) odd_five.pow
          (galoisAutomorph (5 ^ (r - prev)) odd_five.pow tv) =
          galoisAutomorph (5 ^ (endPos - prev)) odd_five.pow tv := by
        rw [galoisAutomorph_comp]
        exact galoisAutomorph_congr _ _ (by
          rw [← pow_add, show endPos - r + (r - prev) = endPos - prev by omega]) _
      rw [walkActive, hph_out, hcomp, mul_add, ← mul_assoc, ← pow_add,
        show endPos - r + (r - prev) = endPos - prev by omega, List.map_cons, List.sum_cons,
        add_assoc]
    · have h := hbd_out i
      simp only [List.map_cons, List.sum_cons, gapStepCount] at h ⊢
      push_cast at h ⊢
      linarith

private theorem phase_negCoset {w m q ℓ_g ℓ_ak n : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m)) :
    let h := 2 ^ m / 2
    let negs := activeIndices a (negCosetTarget m)
    let accNeg : Ciphertext (2 ^ m) q := match negs with
      | [] => ⟨0, tv⟩
      | r₀ :: rs =>
        let initTv := galoisAutomorph (5 ^ r₀) odd_five.pow
          (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv)
        automorphKeySwitch b_ak ℓ_ak (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) wbk.akNeg
          (walkActive b_g b_ak wbk.bk wbk.ak a (negCosetTarget m) h r₀ rs
            (mulBucket b_g wbk.bk a (negCosetTarget m r₀) ⟨0, initTv⟩))
    ∃ e_n : Negacyclic ℤ (2 ^ m),
      accNeg.phase S =
        negacyclicMonomial
          ((negs.map fun r => negCosetTarget m r * bucketSum a s_in (negCosetTarget m r)).sum).val
          * tv + castPoly e_n ∧
      ∀ i, |e_n.coeffs i| ≤
        (((negs.map fun r => countEq a (negCosetTarget m r)).sum *
          (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
        (match negs with | [] => 0 | r₀ :: rs => gapStepCount w h r₀ rs + 1) *
          (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) : ℕ) : ℤ) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  dsimp only
  cases hne : activeIndices a (negCosetTarget m) with
  | nil => exact ⟨0, by simp [Ciphertext.phase], fun _ => by simp⟩
  | cons r₀ rs =>
    have hr₀ : r₀ < 2 ^ m / 2 := activeIndices_lt_of_eq hne (.inl rfl)
    let initTv := galoisAutomorph (5 ^ r₀) odd_five.pow
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv)
    obtain ⟨e_b, hph_b, hbd_b⟩ := phase_mulBucket b_g B_rgsw hq_g S s_in wbk.bk e₀ e₁ hwbk.1
      he₀ he₁ a (negCosetTarget m r₀) 0 initTv ⟨0, initTv⟩ 0 0
      (by simp [Ciphertext.phase]) (fun _ => by simp)
    obtain ⟨e_w, hph_w, hbd_w⟩ := phase_walkActive hw b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in
      wbk.bk wbk.ak e₀ e₁ e_ak hwbk.1 hwbk.2.1 he₀ he₁ he_ak a (negCosetTarget m) (2 ^ m / 2)
      r₀ rs hr₀.le (hne ▸ activeIndices_pairwise a _)
      (fun _ hr => (activeIndices_lt_of_eq hne (.inr hr)).le) _ _ _ e_b _ hph_b hbd_b
    obtain ⟨e_k, hph_k, hbd_k⟩ := phase_automorphStep b_ak B_ak hq_ak (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) S wbk.akNeg e_neg hwbk.2.2 he_neg _ _ _ e_w _ hph_w hbd_w
    refine ⟨e_k, ?_, fun i => (hbd_k i).trans_eq ?_⟩
    · have htv : galoisAutomorph (5 ^ (2 ^ m / 2 - r₀)) odd_five.pow initTv =
          galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv := by
        rw [galoisAutomorph_comp, galoisAutomorph_congr _ (odd_five.pow (n := 2 ^ m / 2))
          (by rw [← pow_add, Nat.sub_add_cancel hr₀.le]), galoisAutomorph_five_pow_halfDim hm]
      have hneg_sum (l : List (ZMod (2 * 2 ^ m))) : -l.sum = (l.map Neg.neg).sum :=
        List.rec (by simp) (fun x xs ih => by
          rw [List.sum_cons, List.map_cons, neg_add_rev, ih, List.sum_cons, add_comm]) l
      rw [hph_k, htv, galoisAutomorph_conj_invol, ZMod.natCast_self_sub_one, zero_add,
        neg_one_mul, neg_add, hneg_sum, List.map_cons, List.sum_cons, List.map_map]
      simp only [negCosetTarget, Function.comp_def, neg_mul]
    · simp only [List.map_cons, List.sum_cons]
      push_cast
      ring

private theorem phase_posCoset {w m q ℓ_g ℓ_ak n : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (tv : Negacyclic (ZMod q) (2 ^ m))
    (accNeg : Ciphertext (2 ^ m) q) (e_n : Negacyclic ℤ (2 ^ m))
    (hph_n : accNeg.phase S =
      negacyclicMonomial
        (((activeIndices a (negCosetTarget m)).map fun r =>
          negCosetTarget m r * bucketSum a s_in (negCosetTarget m r)).sum).val *
        tv + castPoly e_n)
    (hbd_n : ∀ i, |e_n.coeffs i| ≤
      ((((activeIndices a (negCosetTarget m)).map fun r => countEq a (negCosetTarget m r)).sum *
        (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
      (match activeIndices a (negCosetTarget m) with
        | [] => 0 | r₀ :: rs => gapStepCount w (2 ^ m / 2) r₀ rs + 1) *
        (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) : ℕ) : ℤ)) :
    let h := 2 ^ m / 2
    let negs := activeIndices a (negCosetTarget m)
    let poss := activeIndices a (posCosetTarget m)
    ∃ e_p : Negacyclic ℤ (2 ^ m),
      (match poss with
        | [] => accNeg
        | p₀ :: ps =>
          walkActive b_g b_ak wbk.bk wbk.ak a (posCosetTarget m) (h - 1) p₀ ps
            (mulBucket b_g wbk.bk a (posCosetTarget m p₀)
              (if negs.isEmpty then ⟨0, galoisAutomorph (5 ^ (p₀ + 1)) odd_five.pow tv⟩
              else applyJump w b_ak wbk.ak (p₀ + 1) accNeg))).phase S =
        negacyclicMonomial
          ((negs.map fun r => negCosetTarget m r * bucketSum a s_in (negCosetTarget m r)).sum +
            (poss.map fun r => posCosetTarget m r * bucketSum a s_in (posCosetTarget m r)).sum).val
          * tv + castPoly e_p ∧
      ∀ i, |e_p.coeffs i| ≤
        ((((negs.map fun r => countEq a (negCosetTarget m r)).sum +
          (poss.map fun r => countEq a (posCosetTarget m r)).sum) *
          (2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw) +
        windowedAutStepCount w m n a * (ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak) : ℕ) : ℤ) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  dsimp only
  cases hpe : activeIndices a (posCosetTarget m) with
  | nil =>
    refine ⟨e_n, by simpa only [List.map_nil, List.sum_nil, add_zero] using hph_n, fun i => ?_⟩
    simpa only [windowedAutStepCount, hpe, List.map_nil, List.sum_nil, add_zero] using hbd_n i
  | cons p₀ ps =>
    have hp₀ : p₀ < 2 ^ m / 2 := activeIndices_lt_of_eq hpe (.inl rfl)
    set negs := activeIndices a (negCosetTarget m)
    set G := 2 * ℓ_g * 2 ^ m * (2 ^ b_g - 1 : ℕ) * B_rgsw
    set K := ℓ_ak * 2 ^ m * (2 ^ b_ak - 1 : ℕ) * B_ak
    obtain ⟨e_j, hph_j, hbd_j⟩ :=
      (by
        cases hne : negs with
        | nil => exact ⟨0, by simp [Ciphertext.phase], fun _ => by simp⟩
        | cons r₀ rs =>
          obtain ⟨e_j, hph_j, hbd_j⟩ := phase_applyJump hw b_ak B_ak hq_ak S wbk.ak e_ak
            hwbk.2.1 he_ak (p₀ + 1) _ tv accNeg e_n _ hph_n hbd_n
          refine ⟨e_j, by simpa [hne] using hph_j, fun i => (hbd_j i).trans_eq ?_⟩
          simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, G, K]
          push_cast
          ring :
      ∃ e_pr : Negacyclic ℤ (2 ^ m),
        (if negs.isEmpty then ⟨0, galoisAutomorph (5 ^ (p₀ + 1)) odd_five.pow tv⟩
          else applyJump w b_ak wbk.ak (p₀ + 1) accNeg).phase S =
          negacyclicMonomial ((5 : ZMod (2 * 2 ^ m)) ^ (p₀ + 1) *
            (negs.map fun r =>
              negCosetTarget m r * bucketSum a s_in (negCosetTarget m r)).sum).val *
            galoisAutomorph (5 ^ (p₀ + 1)) odd_five.pow tv + castPoly e_pr ∧
        ∀ i, |e_pr.coeffs i| ≤ (((negs.map fun r => countEq a (negCosetTarget m r)).sum * G +
          ((match negs with | [] => 0 | r₀ :: rs => gapStepCount w (2 ^ m / 2) r₀ rs + 1) +
            if negs.isEmpty then 0 else (p₀ + 1) ⌈/⌉ w) * K : ℕ) : ℤ))
    obtain ⟨e_b, hph_b, hbd_b⟩ := phase_mulBucket b_g B_rgsw hq_g S s_in wbk.bk e₀ e₁ hwbk.1
      he₀ he₁ a (posCosetTarget m p₀) _ _ _ e_j _ hph_j hbd_j
    obtain ⟨e_w, hph_w, hbd_w⟩ := phase_walkActive hw b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in
      wbk.bk wbk.ak e₀ e₁ e_ak hwbk.1 hwbk.2.1 he₀ he₁ he_ak a (posCosetTarget m)
      (2 ^ m / 2 - 1) p₀ ps (by omega) (hpe ▸ activeIndices_pairwise a _)
      (fun _ hr => Nat.le_sub_one_of_lt (activeIndices_lt_of_eq hpe (.inr hr)))
      _ _ _ e_b _ hph_b hbd_b
    refine ⟨e_w, ?_, fun i => (hbd_w i).trans_eq (by
      simp only [windowedAutStepCount, hpe, List.map_cons, List.sum_cons, negs, G, K]
      push_cast
      ring)⟩
    have hexp : 2 ^ m / 2 - 1 - p₀ + (p₀ + 1) = 2 ^ m / 2 := by omega
    rw [hph_w, galoisAutomorph_comp, galoisAutomorph_congr _ (odd_five.pow (n := 2 ^ m / 2))
      (by rw [← pow_add, hexp]), galoisAutomorph_five_pow_halfDim hm, mul_add, ← mul_assoc,
      ← pow_add, hexp, zmod_five_pow_halfDim_eq_one hm, one_mul, List.map_cons, List.sum_cons,
      add_assoc]
    congr 3

/-- Windowed automorphic blind-rotation phase and additive noise bound: for `1 ≤ m`, `1 ≤ w`,
arbitrary integer LWE secret `s_in : Fin n → ℤ`, and mask `a` with every entry zero or odd,
`windowedAutBlindRotate` encrypts `X^{-(b - ∑ i, a i * s_in i)} * tv` with additive noise bounded
by `windowedAutBRNoiseBound ... (countOdd a) (windowedAutStepCount w m n a)`. -/
theorem phase_windowedAutBlindRotate {w m q ℓ_g ℓ_ak n : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak B_rgsw B_ak : ℕ) (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (he_neg : ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (ha : ∀ i, a i = 0 ∨ Odd (a i).val) (tv : Negacyclic (ZMod q) (2 ^ m)) :
    ∃ e_br : Negacyclic ℤ (2 ^ m),
      (windowedAutBlindRotate b_g b_ak wbk a b tv).phase S =
        negacyclicMonomial (2 * 2 ^ m - (b - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))).val) *
          tv + castPoly e_br ∧
      ∀ i : Fin (2 ^ m),
        |e_br.coeffs i| ≤ windowedAutBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak
          (countOdd a) (windowedAutStepCount w m n a) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨e_n, hph_n, hbd_n⟩ := phase_negCoset hm hw b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in wbk
    e₀ e₁ e_ak e_neg hwbk he₀ he₁ he_ak he_neg a tv
  obtain ⟨e_p, hph_p, hbd_p⟩ := phase_posCoset hm hw b_g b_ak B_rgsw B_ak hq_g hq_ak S s_in wbk
    e₀ e₁ e_ak e_neg hwbk he₀ he₁ he_ak a tv _ e_n hph_n hbd_n
  refine ⟨negacyclicMonomial (2 * 2 ^ m - b.val) * e_p, ?_, fun i => ?_⟩
  · rw [windowedAutBlindRotate, Ciphertext.phase_mulConst, hph_p,
      list_sum_active_eq a (negCosetTarget m) (fun t => t * bucketSum a s_in t)
        (fun _ _ h => by simp [bucketSum, h]),
      list_sum_active_eq a (posCosetTarget m) (fun t => t * bucketSum a s_in t)
        (fun _ _ h => by simp [bucketSum, h])]
    simp only [negCosetTarget, posCosetTarget, sum_coset_buckets hm a s_in ha]
    rw [mul_add, ← mul_assoc, mul_comm (negacyclicMonomial (2 * 2 ^ m - b.val)),
      negacyclicMonomial_step_exp, map_mul, mapPoly_negacyclicMonomial]
  · refine (abs_negacyclicMonomial_mul_le (2 * 2 ^ m - b.val) hbd_p i).trans_eq ?_
    rw [windowedAutBRNoiseBound,
      list_sum_active_eq a (negCosetTarget m) (countEq a) (fun _ _ h => by simp [countEq, h]),
      list_sum_active_eq a (posCosetTarget m) (countEq a) (fun _ _ h => by simp [countEq, h])]
    simp only [negCosetTarget, posCosetTarget, sum_countEq_cosets hm a]

/-! ### 5. End-to-End Windowed Automorphic PBS -/

/-- Raw windowed automorphic PBS phase identity and input-independent noise bound
`windowedAutPBSNoiseBound`. -/
theorem phase_windowedAutPBS {w m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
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
      (windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (μ_ms : ZMod (2 * 2 ^ m)) + (e_out : ZMod q) ∧
      |e_out| ≤
        (windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitchOdd_error_le (NeZero.pos q) (Q := 2 * 2 ^ m)
    s_in ct_in μ_q hct
  set ct_ms := lweModSwitchOdd (2 * 2 ^ m) ct_in
  have ha := lweModSwitchOdd_mask_zero_or_odd (by positivity : 0 < 2 * 2 ^ m)
    ⟨2 ^ m, by ring⟩ ct_in
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_windowedAutBlindRotate hm hw b_g b_ak B_rgsw B_ak
    hq_g hq_ak S s_in wbk e₀ e₁ e_ak e_neg hwbk he₀ he₁ he_ak he_neg ct_ms.mask ct_ms.body ha
    (testPoly f)
  set acc := windowedAutBlindRotate b_g b_ak wbk ct_ms.mask ct_ms.body (testPoly f)
  refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph,
    by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hms_bd, ?_, ?_⟩
  · rw [windowedAutPBS, phase_lweKeySwitch b_ks hq_ks _ S.coeffs ksk e_ksk hksk,
      phase_sampleExtract, hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_zero_negacyclicMonomial_mul_testPoly f hf,
      show ct_ms.body - ∑ i : Fin n, ct_ms.mask i * (s_in i : ZMod (2 * 2 ^ m)) =
        (μ_ms : ZMod (2 * 2 ^ m)) by simpa [LWECiphertext.phase, dotProduct] using hms_ph,
      coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
    ring
  · have hodd_le : countOdd ct_ms.mask ≤ n := by
      simpa only [countOdd, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin n => Odd (ct_ms.mask i).val)
    have hbr_max : windowedAutBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak
        (countOdd ct_ms.mask) (windowedAutStepCount w m n ct_ms.mask) ≤
        windowedAutBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n (windowedAutMaxSteps w m n) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hodd_le)
        (Nat.mul_le_mul_right _ (windowedAutStepCount_le_max ct_ms.mask))
    have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
    have hbr0_bd : |e_br.coeffs 0| ≤
        (windowedAutBRNoiseBound m b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak n
          (windowedAutMaxSteps w m n) : ℤ) :=
      (hbr_bd 0).trans (by exact_mod_cast hbr_max)
    simp only [windowedAutPBSNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      at hks_bd hbr0_bd ⊢
    linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]

/-- End-to-end windowed automorphic PBS LUT evaluation correctness with input-independent noise
bounded by `windowedAutPBSNoiseBound`. -/
theorem windowedAutPBS_correct {w m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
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
      (windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f mSlot + (e_out : ZMod q) ∧
      |e_out| ≤
        (windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ :=
    phase_windowedAutPBS hm hw b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak hq_ks S s_in wbk
      e₀ e₁ e_ak e_neg hwbk he₀ he₁ he_ak he_neg ksk e_ksk hksk he_ksk f hf ct_in μ_q hct
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms mSlot
    ((2 * 2 ^ m : ℚ) / q * μ_q) tol (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htol)
  exact ⟨e_out, by rwa [hwrap, hflat δ hδ] at hpbs_ph, hpbs_bd⟩

/-- End-to-end windowed automorphic PBS decoding correctness, deriving `NeZero q` directly from
`hbudget`. -/
theorem windowedAutPBS_decode_correct {w m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero p]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : IsWindowedAutBootKey b_g b_ak S s_in wbk e₀ e₁ e_ak e_neg)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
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
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) =
      outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ :=
    windowedAutPBS_correct hm hw b_g b_ak b_ks B_rgsw B_ak B_lweks hq_g hq_ak hq_ks S s_in wbk
      e₀ e₁ e_ak e_neg hwbk he₀ he₁ he_ak he_neg ksk e_ksk hksk he_ksk f hf ct_in mSlot μ_q tol
      hct htol hflat
  rw [hpbs_ph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hpbs_bd hbudget

/-! ### 6. Concrete Step-Reduction, Non-Vacuity, and Boundary Witnesses -/

private def witWBK {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) (e_val : Negacyclic ℤ (2 ^ m)) :
    WindowedAutBootKey w m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => e_val) (fun _ => e_val)
  ak r := kskEncrypt b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
    (fun _ => 1 + negacyclicX) (fun _ => e_val)
  akNeg := kskEncrypt b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
    (fun _ => 1 + negacyclicX) (fun _ => e_val)

private theorem isWindowedAutBootKey_witWBK {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) (e_val : Negacyclic ℤ (2 ^ m)) :
    IsWindowedAutBootKey b_g b_ak S s_in
      (witWBK (w := w) (ℓ_g := ℓ_g) (ℓ_ak := ℓ_ak) b_g b_ak S s_in e_val)
      (fun _ _ => e_val) (fun _ _ => e_val) (fun _ _ => e_val) (fun _ => e_val) :=
  ⟨fun _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _,
    fun _ => isKSK_kskEncrypt _ _ _ _ _,
    isKSK_kskEncrypt _ _ _ _ _⟩

-- Witness 1: Strict automorphism key-switch step and worst-case noise reduction at `m = 3`
-- (`d = 8, h = 4, n = 2, a = ![5, 3]`): empty-bucket skipping yields `8 < 9` at `w = 1`,
-- windowing yields `6 < 8` at `w = 2` and `4 < 6` at `w = 3`, and the input-independent PBS bound
-- drops strictly (`windowedAutMaxSteps 2 3 2 = 6 < 9`).
private example :
    let a : Fin 2 → ZMod (2 * 2 ^ 3) := ![5, 3]
    windowedAutStepCount 1 3 2 a = 8 ∧
    windowedAutStepCount 2 3 2 a = 6 ∧
    windowedAutStepCount 3 3 2 a = 4 ∧
    windowedAutMaxSteps 2 3 2 = 6 ∧
    windowedAutPBSNoiseBound 2 3 2 1 14 1 1 14 1 1 14 1 <
      autPBSNoiseBound 3 2 1 14 1 1 14 1 1 14 1 ∧
    windowedAutStepCount 2 3 2 ![0, 0] = 0 := by
  decide

-- Witness 2: Non-degenerate end-to-end instantiation of `phase_windowedAutBlindRotate` and
-- `windowedAutPBS_decode_correct` at `w = 2, m = 3, d = 8, n = 2, p = 3, q = 16383`, ternary
-- `s_in = ![1, -1]`, nonzero `S = 1 + X`, nonzero `e = 1`, `a = ![5, 3]`, and nonzero input error
-- (`4093 = 4 * (q / 16) + 1`, representative `μ_q = -12290`).
private example :
    let q := 16383
    let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
    let s_in : Fin 2 → ℤ := ![1, -1]
    let wbk := witWBK (w := 2) (ℓ_g := 14) (ℓ_ak := 14) 1 1 S s_in 1
    let ksk : LWEKeySwitchKey (2 ^ 3) 2 q 14 :=
      ⟨fun j r => ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
        (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + (1 : ℤ)⟩⟩
    let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
    let ct_in : LWECiphertext 2 q :=
      ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
        ((4093 : ℤ) : ZMod q)⟩
    (∃ e_br : Negacyclic ℤ (2 ^ 3),
      (windowedAutBlindRotate 1 1 wbk ![5, 3] 4 (testPoly f)).phase S =
        negacyclicMonomial (2 * 2 ^ 3 -
          (4 - ∑ i : Fin 2, (![5, 3] : Fin 2 → ZMod (2 * 2 ^ 3)) i *
            (s_in i : ZMod (2 * 2 ^ 3))).val) * testPoly f + castPoly e_br ∧
      ∀ i, |e_br.coeffs i| ≤ windowedAutBRNoiseBound 3 1 14 1 1 14 1 2 6) ∧
    ZMod.modulusSwitch 3
      ((windowedAutPBS 1 1 1 wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) =
      (1 : ZMod 3) := by
  have hf : IsNegacyclicLUT (2 ^ 3) 16383 (fun k => if k.val < 8 then 5461 else -5461) := by
    intro k
    fin_cases k <;> decide
  have hksk : IsLWEKeySwitchKey (ℓ_ks := 14) 1
      (fun i => ((![1, -1] : Fin 2 → ℤ) i : ZMod 16383))
      ((1 + negacyclicX : Negacyclic (ZMod 16383) (2 ^ 3)).coeffs)
      ⟨fun j r => ⟨![1, 1],
        (![1, 1] : Fin 2 → ZMod 16383) ⬝ᵥ (fun i => ((![1, -1] : Fin 2 → ℤ) i : ZMod 16383)) +
          (2 ^ (r.val * 1) : ZMod 16383) *
            (1 + negacyclicX : Negacyclic (ZMod 16383) (2 ^ 3)).coeffs j + (1 : ℤ)⟩⟩
      (fun _ _ => 1) := by
    intro _ r
    simp [LWECiphertext.phase]
    ring
  have htol : ∃ k : ℤ, |(2 * 2 ^ 3 : ℚ) / 16383 * (-12290 : ℤ) -
      (((4 : ZMod (2 * 2 ^ 3)).val : ℚ) + (k : ℚ) * (2 * 2 ^ 3 : ℚ))| ≤ 1 / 2 :=
    ⟨-1, by
      rw [show (4 : ZMod (2 * 2 ^ 3)).val = 4 by decide]
      norm_num⟩
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 2 + (1 / 2 + ∑ i : Fin 2,
      |((![1, -1] : Fin 2 → ℤ) i : ℚ)|) →
      (if ((4 + (δ : ZMod (2 * 2 ^ 3))).val < 8) then (5461 : ZMod 16383) else -5461) =
        (if ((4 : ZMod (2 * 2 ^ 3)).val < 8) then 5461 else -5461) := by
    intro δ hδ
    have h1 : |δ| ≤ 3 := by
      have hsum : ∑ i : Fin 2, |((![1, -1] : Fin 2 → ℤ) i : ℚ)| = 2 := by
        norm_num [Fin.sum_univ_two]
      rw [hsum] at hδ
      exact_mod_cast (by linarith : |(δ : ℚ)| ≤ 3)
    have hval : (4 + (δ : ZMod (2 * 2 ^ 3))).val < 8 := by
      have h := abs_le.mp h1
      have heq : (4 + (δ : ZMod (2 * 2 ^ 3))) = ((4 + δ).toNat : ZMod 16) := by
        rw [show (4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) = ((4 + δ : ℤ) : ZMod 16) by
          push_cast
          rfl, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    have h4 : (4 : ZMod (2 * 2 ^ 3)).val < 8 := by decide
    simp [hval, h4]
  have hct_neg : (((4093 : ℤ) : ZMod 16383)) = ((-12290 : ℤ) : ZMod 16383) := by decide
  have habs : ∀ i : Fin (2 ^ 3), |((1 : Negacyclic ℤ (2 ^ 3)).coeffs i)| ≤ (1 : ℕ) := by
    intro i
    rw [Negacyclic.coeffs_one]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · exact phase_windowedAutBlindRotate (w := 2) (m := 3) (q := 16383) (n := 2)
      (by decide) (by decide) 1 1 1 1 (by decide) (by decide)
      _ _ _ _ _ _ _ (isWindowedAutBootKey_witWBK 1 1 _ _ 1) (fun _ _ => habs)
      (fun _ _ => habs) (fun _ _ => habs) (fun _ => habs)
      (![5, 3] : Fin 2 → ZMod (2 * 2 ^ 3)) 4 (by decide) _
  · exact windowedAutPBS_decode_correct (w := 2) (m := 3) (q := 16383) (p := 3)
      (by decide) (by decide) 1 1 1 1 1 1 (by decide) (by decide) (by decide)
      _ _ _ _ _ _ _ (isWindowedAutBootKey_witWBK 1 1 _ _ 1) (fun _ _ => habs)
      (fun _ _ => habs) (fun _ _ => habs) (fun _ => habs)
      _ _ hksk (fun _ _ => by simp) _ hf _ (4 : ZMod (2 * 2 ^ 3)) (-12290) (1 / 2) (1 : ZMod 3)
      (by
        simp only [LWECiphertext.phase, add_sub_cancel_left]
        exact hct_neg)
      htol hflat (by decide) (by decide)

-- Witness 3: Negative boundary checks (`m = 0` fails `1 ≤ m`, `w = 0` fails `1 ≤ w` and leaves
-- `windowedAutBlindRotate` short of the full-secret phase, even `2 : ZMod 16` lies outside both
-- odd cosets and causes `windowedAutBlindRotate` to disagree with the full-secret phase, and
-- `q = 2, p = 3` violates `hbudget`).
private example :
    let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
    let s_in : Fin 1 → ℤ := ![1]
    let tv : Negacyclic (ZMod 17) (2 ^ 2) :=
      Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
    let wbk0 := witWBK (w := 0) (ℓ_g := 2) (ℓ_ak := 2) 3 3 S s_in 0
    let wbk2 := witWBK (w := 2) (ℓ_g := 2) (ℓ_ak := 2) 3 3 S s_in 0
    let ct0 := windowedAutBlindRotate 3 3 wbk0 ![5] 0 tv
    let exp0 := negacyclicMonomial (2 * 2 ^ 2 - (0 - (5 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
    let ctEven := windowedAutBlindRotate 3 3 wbk2 ![2] 0 tv
    let expEven :=
      negacyclicMonomial (2 * 2 ^ 2 - (0 - (2 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
    2 ^ 0 / 2 = 0 ∧
    (3 : ℕ) ⌈/⌉ 0 = 0 ∧
    ct0.phase S ≠ exp0 ∧
    ¬ Odd (2 : ZMod (2 * 2 ^ 3)).val ∧
    ctEven.phase S ≠ expEven ∧
    ¬ (2 * 3 * windowedAutPBSNoiseBound 2 3 2 1 14 1 1 14 1 1 14 1 +
      2 * (3 - 1) * (2 % 3) < 2) := by
  intro S s_in tv wbk0 wbk2 ct0 exp0 ctEven expEven
  have hmono8 : negacyclicMonomial (R := ZMod 17) (d := 2 ^ 2) 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 2 ^ 2 by norm_num, ← negacyclicMonomial_mod_two_mul,
      Nat.mod_self, negacyclicMonomial_zero]
  refine ⟨by decide, by decide, ?_, by decide, ?_, by decide⟩
  · have hne : activeIndices (![5] : Fin 1 → ZMod (2 * 2 ^ 2)) (negCosetTarget 2) = [] := by decide
    have hpe : activeIndices (![5] : Fin 1 → ZMod (2 * 2 ^ 2)) (posCosetTarget 2) = [0] := by decide
    obtain ⟨e, heph, hebd⟩ := phase_mulBucket 3 0 (by decide : 17 ≤ 2 ^ (2 * 3)) S s_in
      wbk0.bk (fun _ _ => 0) (fun _ _ => 0) (isWindowedAutBootKey_witWBK 3 3 S s_in 0).1
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) ![5] (posCosetTarget 2 0) 0
      (galoisAutomorph (5 ^ 1) odd_five.pow tv) ⟨0, galoisAutomorph (5 ^ 1) odd_five.pow tv⟩ 0 0
      (by simp [Ciphertext.phase]) (fun _ => by simp)
    have he0 : e = 0 := by
      ext i
      simpa only [mul_zero, add_zero, Nat.cast_zero, abs_nonpos_iff, Negacyclic.coeffs_zero,
        Pi.zero_apply] using hebd i
    have hbs : bucketSum (![5] : Fin 1 → ZMod (2 * 2 ^ 2)) s_in (posCosetTarget 2 0) =
        (s_in 0 : ZMod (2 * 2 ^ 2)) := by simp [bucketSum, posCosetTarget]
    have hphase0 : ct0.phase S = negacyclicMonomial (s_in 0 : ZMod (2 * 2 ^ 2)).val *
        galoisAutomorph (5 ^ 1) odd_five.pow tv := by
      simp only [ct0, windowedAutBlindRotate, hne, hpe, List.isEmpty_nil, ↓reduceIte,
        Ciphertext.phase_mulConst, walkActive]
      rw [applyJump, dite_eq_right (by decide)]
      simpa [hmono8, he0, hbs] using heph
    intro h
    have hc := congrArg (fun p => p.coeffs 1) (hphase0.symm.trans h)
    have hlhs : (negacyclicMonomial (s_in 0 : ZMod (2 * 2 ^ 2)).val *
        galoisAutomorph (5 ^ 1) odd_five.pow tv).coeffs 1 = (1 : ZMod 17) := by
      simp only [Nat.reducePow, Nat.reduceMul, Fin.isValue, pow_one, coeffs_mul]
      decide
    have hrhs : exp0.coeffs 1 = (16 : ZMod 17) := by
      simp only [Nat.reducePow, Fin.isValue]
      decide
    rw [hlhs, hrhs] at hc
    exact absurd hc (by decide)
  · have hne : activeIndices (![2] : Fin 1 → ZMod (2 * 2 ^ 2)) (negCosetTarget 2) = [] := by decide
    have hpe : activeIndices (![2] : Fin 1 → ZMod (2 * 2 ^ 2)) (posCosetTarget 2) = [] := by decide
    have hphaseE : ctEven.phase S = tv := by
      simp only [ctEven, windowedAutBlindRotate, hne, hpe, Ciphertext.phase_mulConst]
      simp [hmono8, Ciphertext.phase]
    intro h
    have hc := congrArg (fun p => p.coeffs 0) (hphaseE.symm.trans h)
    have hlhs : tv.coeffs 0 = (1 : ZMod 17) := by simp [tv]
    have hrhs : expEven.coeffs 0 = (14 : ZMod 17) := by
      simp only [Nat.reducePow, Fin.isValue]
      decide
    rw [hlhs, hrhs] at hc
    exact absurd hc (by decide)

end Cslib.Crypto.RLWE.TFHE
