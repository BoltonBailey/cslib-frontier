/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TFHE Full-Domain Programmable Bootstrapping (`fullDomainPBS`)

Formalizes deterministic algebraic full-domain programmable bootstrapping over `ZMod (2 * d) →
ZMod q` without the `IsNegacyclicLUT` restriction (`f (x + d) = -f x`) or the 1-bit padding
requirement (background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Negacyclic half-circle splitting** (`negacyclicLo`, `negacyclicHi`,
   `isNegacyclicLUT_negacyclicLo`, `isNegacyclicLUT_negacyclicHi`, `negacyclicSplit_eq`): splits an
   arbitrary lookup table `f : ZMod (2 * d) → ZMod q` into two negacyclic tables agreeing with `f`
   on `[0, d)` and `[d, 2 * d)` respectively.
2. **Full-domain PBS** (`fullDomainPBS`, `fullDomainPBSNoiseBound`, `fullDomainPBS_phase`,
   `fullDomainPBS_correct`, `fullDomainPBS_decode_correct`): composes a sign-extracting blind
   rotation (`constSignLUT`), one `circuitBootstrap` call (requiring `Odd q`), one `rgswCMux`
   selecting between `⟨0, testPoly (negacyclicHi d q f)⟩` and `⟨0, testPoly (negacyclicLo d q f)⟩`,
   and one encrypted-accumulator `blindRotateAcc` followed by `sampleExtract` and `lweKeySwitch`,
   yielding an input-independent output noise bound and rounded `ZMod.modulusSwitch p` decoding.

## Scope

All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
bounds over `Negacyclic (ZMod q) d`. `fullDomainPBS` removes the `IsNegacyclicLUT` / padding-bit
restriction by binding `let ct_ms := lweModSwitch (2 * d) ct` once, invoking `blindRotate` (with
`constSignLUT d q (q / 4)`), `sampleExtract`, `lweKeySwitch`, `circuitBootstrap` (requiring
`Odd q`), `rgswCMux`, `blindRotateAcc`, and a final `sampleExtract` + `lweKeySwitch`; no standalone
runtime cost certificate is claimed. By contrast,
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` provides `pbs` restricted to `IsNegacyclicLUT`,
`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrap.lean` provides `circuitBootstrap`
and `circuitBootstrap_cmuxTree_correct`, and
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean` treats Boolean `±(q / 8)` gate
bootstrapping. Multi-bit `extractBits` decomposition, two-PBS variants without `circuitBootstrap`,
probabilistic/sub-Gaussian noise bounds, and computational/circular security are out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.negacyclicLo`, `Cslib.Crypto.RLWE.TFHE.negacyclicHi`: negacyclic
  extensions agreeing with `f : ZMod (2 * d) → ZMod q` on `[0, d)` and `[d, 2 * d)` respectively.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS`: full-domain programmable bootstrapping for arbitrary
  lookup tables `f : ZMod (2 * d) → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBSNoiseBound`: input-independent worst-case output noise bound
  of `fullDomainPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_negacyclicLo`,
  `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_negacyclicHi`: negacyclicity of `negacyclicLo` and
  `negacyclicHi` for `[NeZero d]`.
* `Cslib.Crypto.RLWE.TFHE.negacyclicSplit_eq`: `negacyclicLo` and `negacyclicHi` reconstruct `f` on
  `[0, d)` and `[d, 2 * d)` respectively.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_phase`: exact phase and input-independent noise bound for
  `fullDomainPBS` at the mod-switched phase `(lweModSwitch (2 * d) ct).phase (binarySecret _ s_in)`
  without requiring `IsNegacyclicLUT`.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_correct`: end-to-end correctness of `fullDomainPBS` under a
  modulo-`2 * d` input approximation tolerance (supporting centered negative inputs and wraparound)
  and LUT flatness.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_decode_correct`: rounded `ZMod.modulusSwitch p` decoding
  correctness for `fullDomainPBS` under the output noise budget.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Negacyclic Half-Circle Splitting -/

/-- Negacyclic lookup table agreeing with `f` on `[0, d)` and negating `f (x + d)` on
`[d, 2 * d)`. -/
@[expose] def negacyclicLo (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then f x else -f (x + (d : ZMod (2 * d)))

/-- Negacyclic lookup table agreeing with `f` on `[d, 2 * d)` and negating `f (x + d)` on
`[0, d)`. -/
@[expose] def negacyclicHi (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then -f (x + (d : ZMod (2 * d))) else f x

private theorem val_add_half {d : ℕ} [NeZero d] (k : ZMod (2 * d)) :
    (k + (d : ZMod (2 * d))).val = if k.val < d then k.val + d else k.val - d := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem add_half_twice {d : ℕ} (k : ZMod (2 * d)) :
    k + (d : ZMod (2 * d)) + (d : ZMod (2 * d)) = k := by
  rw [add_assoc, ← two_mul,
    show (2 : ZMod (2 * d)) * d = 0 by exact_mod_cast ZMod.natCast_self (2 * d), add_zero]

/-- `negacyclicLo` is negacyclic for every nonzero `d`. -/
theorem isNegacyclicLUT_negacyclicLo {d q : ℕ} [NeZero d] (f : ZMod (2 * d) → ZMod q) :
    IsNegacyclicLUT d q (negacyclicLo d q f) := by
  intro k
  unfold negacyclicLo
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [val_add_half, add_half_twice]
  by_cases h : k.val < d
  · simp [h, show ¬ k.val + d < d by omega]
  · simp [h, show k.val - d < d by omega]

/-- `negacyclicHi` is negacyclic for every nonzero `d`. -/
theorem isNegacyclicLUT_negacyclicHi {d q : ℕ} [NeZero d] (f : ZMod (2 * d) → ZMod q) :
    IsNegacyclicLUT d q (negacyclicHi d q f) := by
  intro k
  unfold negacyclicHi
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  rw [val_add_half, add_half_twice]
  by_cases h : k.val < d
  · simp [h, show ¬ k.val + d < d by omega]
  · simp [h, show k.val - d < d by omega]

/-- Selecting `negacyclicLo` on `[0, d)` and `negacyclicHi` on `[d, 2 * d)` recovers `f`. -/
theorem negacyclicSplit_eq (d q : ℕ) (f : ZMod (2 * d) → ZMod q) (x : ZMod (2 * d)) :
    (if x.val < d then negacyclicLo d q f x else negacyclicHi d q f x) = f x := by
  unfold negacyclicLo negacyclicHi
  split_ifs <;> rfl

/-! ### 2. Full-Domain Programmable Bootstrapping -/

/-- **Full-domain programmable bootstrapping (`fullDomainPBS`)**: evaluates an arbitrary lookup
table `f : ZMod (2 * d) → ZMod q` on an LWE ciphertext `ct` by modulus-switching once to `2 * d`,
extracting the half-circle sign via `constSignLUT d q (q / 4)`, circuit-bootstrapping the selector
bit to RGSW, selecting between `testPoly (negacyclicHi d q f)` and `testPoly (negacyclicLo d q f)`
via `rgswCMux`, running `blindRotateAcc`, and finishing with `sampleExtract` and `lweKeySwitch`. -/
@[expose] def fullDomainPBS {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q)
    (ct : LWECiphertext n q) : LWECiphertext n q :=
  let ct_ms := lweModSwitch (2 * d) ct
  let ct_sgn := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br cbk.bk
    ct_ms.mask ct_ms.body (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  let c_bit := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_sgn
  let acc₀ := rgswCMux b_out ℓ_out c_bit
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  let acc := blindRotateAcc b_br cbk.bk ct_ms.mask ct_ms.body acc₀
  lweKeySwitch b_ks ksk (sampleExtract acc)

/-- Input-independent worst-case output noise bound of `fullDomainPBS`:
`2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound ... + pbsNoiseBound ...`. -/
@[expose] def fullDomainPBSNoiseBound
    (n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) : ℕ :=
  2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf +
    pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks

/-- **Raw `fullDomainPBS` phase and noise bound (`fullDomainPBS_phase`)**: for any arbitrary lookup
table `f : ZMod (2 * d) → ZMod q` (no `IsNegacyclicLUT` assumption), under `[NeZero d]`, `Odd q`,
the four gadget coverages, valid `cbk` and `ksk`, and the internal quarter-modulus sign-bit margin,
`fullDomainPBS` evaluates `f` at `(lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)` up
to additive integer noise whose magnitude is at most `fullDomainPBSNoiseBound`. -/
theorem fullDomainPBS_phase {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in) =
        f ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in)) + (e_out : ZMod q) ∧
      |e_out| ≤ (fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  set ct_ms := lweModSwitch (2 * d) ct
  set μ := ct_ms.phase (binarySecret (2 * d) s_in)
  obtain ⟨μ_ms, e_sgn, hμ_ms, _, hsgn_ph, hsgn_bd⟩ := phase_pbs b_br b_ks B_br B_ks hq_br hq_ks
    (castPoly S) s_in cbk.bk e_br0 e_br1 hcbk.1 he_br0 he_br1 ksk e_ksk hksk he_ksk
    (constSignLUT d q ((q / 4 : ℕ) : ZMod q)) (isNegacyclicLUT_constSignLUT _)
    ct (ct.phase (binarySecret q s_in)).val (by simp)
  set ct_sgn := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br cbk.bk
    ct_ms.mask ct_ms.body (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  have hsgn_eq : ct_sgn.phase (binarySecret q s_in) =
      (if decide (μ.val < d) then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
        (e_sgn : ZMod q) := by
    rw [pbs_eq, ← hμ_ms] at hsgn_ph
    simpa only [ct_sgn, ct_ms, constSignLUT, decide_eq_true_eq] using hsgn_ph
  obtain ⟨ec0, ec1, hc_bit, hec0, hec1⟩ := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out
    B_S B_br B_pf (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) hq_odd hq_br hq_pf s_in S hS
    cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 ct_sgn
    (decide (μ.val < d)) e_sgn hsgn_eq hsgn_bd hmargin
  set c_bit := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_sgn
  have hcmux := phase_rgswCMux_bool b_out ℓ_out
    (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) hq_out (castPoly S)
    (decide (μ.val < d)) c_bit ec0 ec1 hc_bit hec0 hec1
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  let g := if μ.val < d then negacyclicLo d q f else negacyclicHi d q f
  set acc₀ := rgswCMux b_out ℓ_out c_bit
    ⟨0, testPoly (negacyclicHi d q f)⟩ ⟨0, testPoly (negacyclicLo d q f)⟩
  have hacc₀ : acc₀.phase (castPoly S) = testPoly g + castPoly
      (rgswExtNoise b_out ℓ_out
        (⟨0, testPoly (negacyclicLo d q f)⟩ - ⟨0, testPoly (negacyclicHi d q f)⟩) ec0 ec1) := by
    rw [hcmux.1]
    by_cases hlt : μ.val < d <;> simp [g, hlt, Ciphertext.phase]
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotateAcc b_br B_br
    (2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)
    hq_br (castPoly S) s_in cbk.bk e_br0 e_br1 hcbk.1 he_br0 he_br1 ct_ms.mask ct_ms.body
    acc₀ (testPoly g) _ hacc₀ (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcmux.2)
  set acc := blindRotateAcc b_br cbk.bk ct_ms.mask ct_ms.body acc₀
  have hg_lut : IsNegacyclicLUT d q g := by
    by_cases hlt : μ.val < d
    · simpa only [g, hlt, ↓reduceIte] using isNegacyclicLUT_negacyclicLo f
    · simpa only [g, hlt, ↓reduceIte] using isNegacyclicLUT_negacyclicHi f
  refine ⟨e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
  · have hgu : g μ = f μ := by
      dsimp only [g]
      split_ifs with hlt <;> simp [negacyclicLo, negacyclicHi, hlt]
    unfold fullDomainPBS
    rw [phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk hksk,
      phase_sampleExtract, hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_zero_negacyclicMonomial_mul_testPoly g hg_lut, ← LWECiphertext.phase, hgu,
      coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub, add_sub_assoc]
  · have hks_bd := abs_lweKSNoise_le b_ks B_ks (sampleExtract acc).mask e_ksk he_ksk
    have hbr0 := hbr_bd 0
    simp only [fullDomainPBSNoiseBound, pbsNoiseBound, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hks_bd hbr0 ⊢
    linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]

/-- **End-to-end `fullDomainPBS` correctness (`fullDomainPBS_correct`)**: under a modulo-`2 * d`
input approximation tolerance `∃ k_wrap : ℤ, |(2 * d / q) * μ_q - (m.val + k_wrap * (2 * d))| ≤ tol`
(supporting centered negative inputs and torus wraparound) and LUT flatness on
`|δ| ≤ tol + (1 + BitString.weight s_in) / 2`, `fullDomainPBS` outputs a fresh LWE ciphertext of
`f m` with noise magnitude at most `fullDomainPBSNoiseBound`. -/
theorem fullDomainPBS_correct {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) := by
  obtain ⟨k_wrap, htol_k⟩ := htol
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le hq_odd.pos
    (Nat.mul_pos two_pos (NeZero.pos d)) s_in ct μ_q hct
  obtain ⟨e_out, hph, hbd⟩ := fullDomainPBS_phase b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f ct hmargin
  let δ : ℤ := μ_ms - ((m.val : ℤ) + k_wrap * (2 * (d : ℤ)))
  have hδ : |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 := by
    rw [abs_le]
    push_cast [δ]
    constructor <;> linarith [abs_le.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd),
      abs_le.mp htol_k]
  have h2d : (2 : ZMod (2 * d)) * (d : ZMod (2 * d)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * d)
  rw [hms_ph, show (μ_ms : ZMod (2 * d)) = m + (δ : ZMod (2 * d)) by simp [δ, h2d],
    hflat δ hδ] at hph
  exact ⟨e_out, hph, hbd⟩

/-- **End-to-end `fullDomainPBS` decoding correctness (`fullDomainPBS_decode_correct`)**: when
`f m = ((outMsg.val * (q / p) : ℕ) : ZMod q)` and
`2 * p * fullDomainPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, nearest-integer modulus-switch
decoding `ZMod.modulusSwitch p` recovers `outMsg`. -/
theorem fullDomainPBS_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d] [NeZero p]
    (b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q)
    (hfm : f m = ((outMsg.val * (q / p) : ℕ) : ZMod q))
    (hbudget : 2 * p * fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out +
      2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct).phase (binarySecret q s_in)) =
      outMsg := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨e_out, hph, hbd⟩ := fullDomainPBS_correct b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f ct m μ_q tol hct htol hflat hmargin
  have hM : |((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) :=
    (abs_of_nonneg (Int.natCast_nonneg _)).symm ▸
      Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt outMsg))
  rw [hph, hfm, Nat.cast_mul, ← Int.cast_natCast outMsg.val, ← Int.cast_natCast (q / p),
    ← Int.cast_mul, ← Int.cast_add, mul_comm (outMsg.val : ℤ),
    ZMod.modulusSwitch_scale_add_eq hM hbd (by linarith [mul_comm (q % p) (p - 1)]),
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### 3. Inline Witnesses -/

private def witF : ZMod (2 * 4) → ZMod 524287 :=
  fun x => if x.val < 4 then 0 else ((2 * (524287 / 3) : ℕ) : ZMod 524287)

private def witCBK : CircuitBootKey 1 4 524287 19 19 :=
  let S : Negacyclic (ZMod 524287) 4 := 1
  let e : Negacyclic ℤ 4 := 1
  let mkPFKS (out : Negacyclic (ZMod 524287) 4) : PrivFuncKSKey 4 4 524287 19 :=
    { maskKeys := fun i => ⟨fun j =>
        ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • (S.coeffs i • out) + castPoly e⟩⟩
      bodyKey := ⟨fun j => ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • out + castPoly e⟩⟩ }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0
      (fun _ => e) (fun _ => e)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witKSK : LWEKeySwitchKey 4 1 524287 19 :=
  ⟨fun j r => ⟨0, (2 ^ (r.val * 1) : ZMod 524287) * (1 : Negacyclic (ZMod 524287) 4).coeffs j +
    (1 : ℤ)⟩⟩

-- Witness 1: Non-collapsed joint-satisfiability instantiation (not an independent evaluation) of
-- `fullDomainPBS_decode_correct` at `d = 4, p = 3, n = 1, q = 524287` (odd, `q % 3 = 1`,
-- `q % 4 = 3`), `b = 1, ℓ = 19`, `B_br = B_ks = B_pf = B_S = 1`, `s_in = ![true]`, `S = 1`, for
-- an explicit non-negacyclic `witF` (`¬ IsNegacyclicLUT 4 524287 witF`) at negative centered input
-- `μ_q = -131072` (`k_wrap = -1`, `m = 6 ∈ [4, 8)`), recovering `outMsg = 2 : ZMod 3`.
private example :
    ¬ IsNegacyclicLUT 4 524287 witF ∧
    Odd 524287 ∧
    524287 ≤ 2 ^ (19 * 1) ∧
    4 * (4 * pbsNoiseBound 1 4 1 19 1 1 19 1 + 524287 % 4) +
      524287 * (1 + BitString.weight (![true] : Fin 1 → Bool)) < 4 * 524287 ∧
    2 * 3 * fullDomainPBSNoiseBound 1 4 1 19 1 1 1 19 1 1 19 1 1 19 +
      2 * (3 - 1) * (524287 % 3) < 524287 ∧
    ZMod.modulusSwitch 3
      ((fullDomainPBS 1 1 1 1 19 witCBK witKSK witF ⟨0, ((-131072 : ℤ) : ZMod 524287)⟩).phase
        (binarySecret 524287 ![true])) = (2 : ZMod 3) := by
  have hnot : ¬ IsNegacyclicLUT 4 524287 witF := fun h => by
    have h1 := h 1
    revert h1
    decide
  have hodd : Odd 524287 := ⟨262143, by decide⟩
  have hcov : 524287 ≤ 2 ^ (19 * 1) := by decide
  have hmgn : 4 * (4 * pbsNoiseBound 1 4 1 19 1 1 19 1 + 524287 % 4) +
      524287 * (1 + BitString.weight (![true] : Fin 1 → Bool)) < 4 * 524287 := by decide
  have hbdg : 2 * 3 * fullDomainPBSNoiseBound 1 4 1 19 1 1 1 19 1 1 19 1 1 19 +
      2 * (3 - 1) * (524287 % 3) < 524287 := by decide
  have h1 : ∀ r : Fin 4, |(1 : Negacyclic ℤ 4).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hcbk : IsCircuitBootKey 1 1 ![true] (castPoly (q := 524287) (1 : Negacyclic ℤ 4)) witCBK
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => 1) (fun _ => 1) := by
    refine ⟨?_, ⟨fun _ _ => ?_, fun _ => ?_⟩, ⟨fun _ _ => ?_, fun _ => ?_⟩⟩
    · intro i
      simpa only [witCBK, map_one] using isRGSW_rgswEncrypt 1 (1 : Negacyclic (ZMod 524287) 4)
        (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0 (fun _ => 1) (fun _ => 1)
    all_goals simp [witCBK, Ciphertext.phase]
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 524287 ![true])
      (castPoly (q := 524287) (1 : Negacyclic ℤ 4)).coeffs witKSK (fun _ _ => 1) := fun _ _ => by
    simp [witKSK, LWECiphertext.phase]
  have htol : ∃ k_wrap : ℤ,
      |(2 * (4 : ℕ) : ℚ) / 524287 * (-131072 : ℤ) -
        (((6 : ZMod (2 * 4)).val : ℚ) + (k_wrap : ℚ) * (2 * (4 : ℕ) : ℚ))| ≤ (1 / 2 : ℚ) :=
    ⟨-1, by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]⟩
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) +
      (1 + (BitString.weight (![true] : Fin 1 → Bool) : ℚ)) / 2 →
      witF (6 + (δ : ZMod (2 * 4))) = witF 6 := fun δ hδ => by
    have hw : BitString.weight (![true] : Fin 1 → Bool) = 1 := by decide
    rw [hw] at hδ
    have ⟨hlo, hhi⟩ := abs_le.mp hδ
    have hlo' : (-2 : ℤ) < δ := by exact_mod_cast (show (-2 : ℚ) < δ by linarith)
    have hhi' : δ < 2 := by exact_mod_cast (show (δ : ℚ) < 2 by linarith)
    have hfin : ∀ k : Fin 3, witF (6 + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)) = witF 6 := by decide
    have hk := hfin ⟨(δ + 1).toNat, by omega⟩
    dsimp only at hk
    rwa [show ((δ + 1).toNat : ℤ) - 1 = δ by omega] at hk
  refine ⟨hnot, hodd, hcov, hmgn, hbdg, ?_⟩
  exact fullDomainPBS_decode_correct 1 1 1 1 19 1 1 1 1 hodd hcov hcov hcov hcov ![true] 1 h1
    witCBK _ _ _ _ _ _ hcbk (fun _ _ => h1) (fun _ _ => h1) (fun _ _ => h1) (fun _ => h1)
    (fun _ _ => h1) (fun _ => h1) witKSK _ hksk (fun _ _ => by decide) witF
    ⟨0, ((-131072 : ℤ) : ZMod 524287)⟩ 6 (-131072) (1 / 2) 2 (by simp [LWECiphertext.phase])
    htol hflat hmgn (by decide) hbdg

-- Witness 2: Independent `decide` checks of `negacyclicLo` / `negacyclicHi` on lower half (`m = 1`)
-- vs upper half (`m = 6`) for `witF` (including disagreement of the wrong half), plus a concrete
-- `fullDomainPBSNoiseBound` budget failure at `q = 131071, ℓ = 17` breaking `ZMod.modulusSwitch`.
private example :
    negacyclicLo 4 524287 witF 1 = witF 1 ∧
    negacyclicHi 4 524287 witF 6 = witF 6 ∧
    negacyclicLo 4 524287 witF 6 ≠ witF 6 ∧
    ¬ (2 * 3 * fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 +
      2 * (3 - 1) * (131071 % 3) < 131071) ∧
    ZMod.modulusSwitch 3 (((2 * (131071 / 3) : ℕ) : ZMod 131071) +
      (fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 : ZMod 131071)) ≠ (2 : ZMod 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [show fullDomainPBSNoiseBound 1 4 1 17 1 1 1 17 1 1 17 1 1 17 = 30260 by decide,
    ← Nat.cast_add, ← Int.cast_natCast, ZMod.modulusSwitch_intCast (by decide),
    show round (((3 : ℕ) : ℚ) / (131071 : ℕ) * ((2 * (131071 / 3) + 30260 : ℕ) : ℤ)) = 3 by
      rw [round_eq]
      norm_num]
  decide

end Cslib.Crypto.RLWE.TFHE
