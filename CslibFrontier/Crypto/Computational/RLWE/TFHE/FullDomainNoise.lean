/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for TFHE Full-Domain PBS

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise`, defining the probabilistic
decoding-error game, seven-tail union bound, independent sub-Gaussian key-tail specialization, and
exact `= 1` half-modulus failure sharpness for full-domain programmable bootstrapping
(`fullDomainPBS`) over arbitrary (not necessarily negacyclic) lookup tables
`f : ZMod (2 * d) → ZMod q` (background: [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Full-domain PBS decoding-error game** (`fullDomainPBSDecodeErrorGame`): samples binary LWE
   secret `s_in`, integer RLWE secret `S`, uniform LWE mask `a_in`, input error `e_in`,
   circuit-bootstrapping key `cbk` via `circuitBootKeyLaw`, and key-switching key `ksk` via
   `lweKskLaw`; encrypts `m.val * (q / (2 * d)) + e_in`, runs `fullDomainPBS`, and checks whether
   `ZMod.modulusSwitch p` fails to recover `outMsg`.
2. **Union bound and sub-Gaussian specialization**
   (`succProbability_fullDomainPBSDecodeErrorGame_le`,
   `succProbability_fullDomainPBSDecodeErrorGame_le_of_subgaussian`): bounds decoding failure by
   `δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk` under `Odd q`, the four gadget coverages,
   the internal sign-bit margin with secret weight `W`, LUT flatness on `m`, and the output
   `fullDomainPBSNoiseBound` budget; specializes all four key-error families (`bk`, `pfksMask`,
   `pfksBody`, `ksk`) to independent sub-Gaussian coordinate laws via
   `bkErrLawOfCoeff_tail_subgaussian_le`, `pfksErrLaw_tail_subgaussian_le`, and
   `kskErrLaw_tail_subgaussian_le`.
3. **Exact `= 1` half-modulus shift sharpness**
   (`succProbability_fullDomainPBSDecodeErrorGame_shift_eq_one`): because `fullDomainPBS` requires
   `Odd q`, `2 * d ∣ q` cannot hold; instead, using the exact odd-modulus identity
   `2 * d * (q / 2) = d * q - d`, shifting any `B_in`-supported input error law by `q / 2` lands
   within `(2 * d * B_in + m.val * (q % (2 * d)) + d) / q` of `m + d` modulo `2 * d`, forcing
   failure probability `1` whenever `f (m + d)` encodes any `outMsg' ≠ outMsg`.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `fullDomainPBS_decode_correct`:
  randomness across input mask, input error, `cbk`, and `ksk` is independent conditional on
  `(s_in, S)`. No variance-based noise bound for blind rotation or PFKS is proved here.
* **Zero-proxy convention.** The sub-Gaussian theorem imposes no positivity premise on the variance
  proxies `(σ_bk, σ_pm, σ_pb, σ_ks : ℝ≥0)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`,
  reducing each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* Contrast with `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` (which models `pbs` restricted
  to `IsNegacyclicLUT` and uses `2 * d ∣ q` for exact half-modulus failure) and
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise` (which models `LWE → RGSW`
  circuit bootstrapping and encrypted-selector CMux trees).
* All `Game` definitions are `noncomputable`. Computational hardness assumptions, circular security,
  and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.fullDomainPBSDecodeErrorGame`: probabilistic decoding-error game for
  `fullDomainPBS` over arbitrary lookup tables `f : ZMod (2 * d) → ZMod q`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_fullDomainPBSDecodeErrorGame_le`: seven-tail union bound
  on `fullDomainPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_fullDomainPBSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_fullDomainPBSDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_fullDomainPBSDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure of `fullDomainPBSDecodeErrorGame` under an odd-`q` half-modulus shift `q / 2` landing at
  `m + d` with `outMsg' ≠ outMsg`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Full-Domain PBS Decoding-Error Game and Shared Bind Helper -/

/-- Probabilistic decoding-error game for `fullDomainPBS`: draws binary LWE secret `s_in`, integer
RLWE secret `S`, uniform LWE mask `a_in`, input error `e_in`, circuit-bootstrapping key `cbk` from
`circuitBootKeyLaw`, and key-switching key `ksk` from `lweKskLaw`; encrypts
`m.val * (q / (2 * d)) + e_in`, runs `fullDomainPBS`, and returns `true` iff `ZMod.modulusSwitch p`
fails to recover `outMsg`. -/
@[expose] noncomputable def fullDomainPBSDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game :=
  sInLaw.bind fun s_in =>
    sRLWELaw.bind fun S =>
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
        inErrLaw.bind fun e_in =>
          (circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
            pfksBodyErrLaw).bind fun cbk =>
            (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
              let ct := lweEncrypt (binarySecret q s_in) a_in
                (((m.val * (q / (2 * d)) : ℕ) : ZMod q) + (e_in : ZMod q))
              let ct_out := fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct
              decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg)

private theorem toOuterMeasure_fullDomain_ksk_bind_le {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero q]
    (b_br b_ks b_pf B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badSIn : Set (Fin n → Bool)) (badIn : Set ℤ)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set Bool)
    (out : (Fin n → Bool) → Negacyclic ℤ d → (Fin n → ZMod q) → ℤ →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : sInLaw.toOuterMeasure badSIn ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in cbk ksk, s_in ∉ badSIn → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      e_in ∉ badIn →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      out s_in S a_in e_in cbk ksk ∉ ev) :
    (sInLaw.bind fun s_in =>
      sRLWELaw.bind fun S =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
          inErrLaw.bind fun e_in =>
            (circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
              pfksBodyErrLaw).bind fun cbk =>
              (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
                out s_in S a_in e_in cbk ksk).toOuterMeasure ev ≤
      ↑(δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk) :=
  (ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)).symm.trans_le <|
    ENNReal.coe_le_coe.mpr <|
      toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw inErrLaw
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw badSIn badIn δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk
        ev _ hsIn hS hin hbk hpm hpb fun s_in S a_in e_in cbk hs_in hS' he_in hcbk => by
          rw [← _root_.PMF.bind_pure_comp]
          refine toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (binarySecret q s_in)
            (castPoly S).coeffs kskErrLaw δ_ksk ev _ hks fun ksk hksk => ?_
          have hnot := hgood s_in S a_in e_in cbk ksk hs_in hS' he_in hcbk hksk
          simp only [Function.comp_def, PMF.toOuterMeasure_pure_apply, hnot, ↓reduceIte, le_rfl]

private theorem odd_halfModulus_scaled_le {d q B_in : ℕ} [NeZero d] (hq_odd : Odd q)
    (m : ZMod (2 * d)) {e₀ : ℤ} (he₀ : |e₀| ≤ (B_in : ℤ)) :
    ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q *
          ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + (e₀ + ((q / 2 : ℕ) : ℤ)) : ℤ) : ℚ) -
        (((m + (d : ZMod (2 * d))).val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤
      (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hm_lt : m.val < 2 * d := ZMod.val_lt m
  refine ⟨if m.val < d then 0 else 1, ?_⟩
  have hm_eq : ((m + (d : ZMod (2 * d))).val : ℚ) +
      ((if m.val < d then (0 : ℤ) else 1 : ℤ) : ℚ) * (2 * d : ℚ) = (m.val : ℚ) + d := by
    have h := ZMod.val_add m (d : ZMod (2 * d))
    have hd_mod : (d : ZMod (2 * d)).val = d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
    rw [hd_mod] at h
    split_ifs with hlt
    · simp only [h, Nat.mod_eq_of_lt (by omega : m.val + d < 2 * d), Int.cast_zero, zero_mul,
        add_zero, Nat.cast_add]
    · have hsub : (m.val + d) % (2 * d) = m.val + d - 2 * d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [h, hsub, Int.cast_one, one_mul, Nat.cast_sub (by omega : 2 * d ≤ m.val + d),
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq_odd.pos
  have hdiv : (2 * (d : ℚ)) * ((q / (2 * d) : ℕ) : ℚ) = (q : ℚ) - ((q % (2 * d) : ℕ) : ℚ) := by
    have h : (2 * (d : ℚ)) * ((q / (2 * d) : ℕ) : ℚ) + ((q % (2 * d) : ℕ) : ℚ) = (q : ℚ) := by
      exact_mod_cast Nat.div_add_mod q (2 * d)
    exact eq_sub_of_add_eq h
  have hhalf : (2 : ℚ) * ((q / 2 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    obtain ⟨u, hu⟩ := hq_odd
    have hq2 : q / 2 = u := by omega
    rw [hq2, hu]
    push_cast
    ring
  have hdiff : (2 * d : ℚ) / q *
        ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + (e₀ + ((q / 2 : ℕ) : ℤ)) : ℤ) : ℚ) -
      ((m.val : ℚ) + d) =
      (2 * (d : ℚ) * e₀ - (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) - d) / q := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
    have h1 := congrArg (· * (m.val : ℚ)) hdiv
    have h2 := congrArg (· * (d : ℚ)) hhalf
    linarith
  rw [hm_eq, hdiff, abs_div, abs_of_pos hq_pos]
  refine div_le_div_of_nonneg_right ?_ hq_pos.le
  have heQ : |(e₀ : ℚ)| ≤ B_in := by exact_mod_cast he₀
  have htri1 := abs_sub (2 * (d : ℚ) * e₀ - (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ)) (d : ℚ)
  have htri2 := abs_sub (2 * (d : ℚ) * e₀) ((m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ))
  rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ d)] at htri1
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 * d),
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ))] at htri2
  nlinarith

/-! ### 2. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

/-- Seven-tail union bound on `fullDomainPBSDecodeErrorGame`: under `Odd q`, the four gadget
coverages, internal sign-bit margin at Hamming weight `W`, LUT flatness around `m`, output
`fullDomainPBSNoiseBound` budget, and tail bounds `(δ_sIn, δ_S, δ_in, δ_bk, δ_pm, δ_pb, δ_ksk)`,
the probability that `fullDomainPBS` fails to decode `outMsg` is at most their sum. -/
theorem succProbability_fullDomainPBSDecodeErrorGame_le
    {n d q ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_br b_ks b_pf b_out ℓ_out W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hfm : f m = ((outMsg.val * (q / p) : ℕ) : ZMod q))
    (hbudget : 2 * p * fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out +
      2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (fullDomainPBSDecodeErrorGame q b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw f m outMsg).succProbability ≤
      δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold fullDomainPBSDecodeErrorGame
  refine toOuterMeasure_fullDomain_ksk_bind_le b_br b_ks b_pf B_S B_br B_pf B_ks sInLaw sRLWELaw
    inErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw _ _ δ_sIn δ_S δ_in δ_bk δ_pm δ_pb
    δ_ksk {true} _ hsIn hS hin hbk hpm hpb hks
    fun s_in S a_in e_in cbk ksk hs_in hS' he_in
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩
      ⟨e_ksk, hksk, he_ksk⟩ => ?_
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  have hE : |e_in| ≤ (B_in : ℤ) := not_not.mp he_in
  have htol := exists_abs_scaled_div_sub_le (q := q) m (B_in := (B_in : ℚ)) (by exact_mod_cast hE)
  have hct : (lweEncrypt (binarySecret q s_in) a_in
      (((m.val * (q / (2 * d)) : ℕ) : ZMod q) + (e_in : ZMod q))).phase (binarySecret q s_in) =
      ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + e_in : ℤ) : ZMod q) := by
    rw [phase_lweEncrypt]
    simp only [Int.cast_add, Int.cast_natCast]
  have hdec := fullDomainPBS_decode_correct b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk
    he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f _ m _ _ outMsg hct
    (by simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      using htol)
    (fun δ hδ => hflat δ (hδ.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hW)) (by norm_num)))))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
      hmargin)
    hfm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  exact hdec

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_fullDomainPBSDecodeErrorGame_le`: specializes `bkErrLaw`, `pfksMaskErrLaw`,
`pfksBodyErrLaw`, and `kskErrLaw` to independent coordinate-product laws with variance proxies
`(σ_bk ^ 2, σ_pm ^ 2, σ_pb ^ 2, σ_ks ^ 2)` (with no positivity assumption on the proxies). -/
theorem succProbability_fullDomainPBSDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_br b_ks b_pf b_out ℓ_out W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hfm : f m = ((outMsg.val * (q / p) : ℕ) : ZMod q))
    (hbudget : 2 * p * fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out +
      2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_S δ_in : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (fullDomainPBSDecodeErrorGame q b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) f m outMsg).succProbability ≤
      δ_sIn + δ_S + δ_in +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_fullDomainPBSDecodeErrorGame_le b_br b_ks b_pf b_out ℓ_out W B_S B_in B_br B_pf
    B_ks sInLaw sRLWELaw inErrLaw _ _ _ _ hq_odd hq_br hq_ks hq_pf hq_out f m outMsg hflat
    hmargin hfm hbudget δ_sIn δ_S δ_in _ _ _ _ hsIn hS hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br hsub_bk)
    (pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf hsub_pm)
    (pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf hsub_pb)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks hsub_ks)

/-- Exact `= 1` failure of `fullDomainPBSDecodeErrorGame` under an odd-`q` half-modulus shift:
shifting any `B_in`-supported input error law by `q / 2` lands within
`(2 * d * B_in + m.val * (q % (2 * d)) + d) / q` of `m + d` modulo `2 * d`, forcing decoding
failure with probability `1` whenever `f (m + d)` encodes any `outMsg' ≠ outMsg`. -/
theorem succProbability_fullDomainPBSDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_br b_ks b_pf b_out ℓ_out W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (herr_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg outMsg' : ZMod p)
    (hne : outMsg' ≠ outMsg)
    (hflat' : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) + (d : ℚ)) / q +
          (1 + (W : ℚ)) / 2 →
      f (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = f (m + (d : ZMod (2 * d))))
    (hmargin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hfm' : f (m + (d : ZMod (2 * d))) = ((outMsg'.val * (q / p) : ℕ) : ZMod q))
    (hbudget : 2 * p * fullDomainPBSNoiseBound
        n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out +
      2 * (p - 1) * (q % p) < q) :
    (fullDomainPBSDecodeErrorGame q b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      f m outMsg).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold fullDomainPBSDecodeErrorGame
  refine (toOuterMeasure_fullDomain_ksk_bind_le b_br b_ks b_pf B_S B_br B_pf B_ks sInLaw sRLWELaw
    (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
    {s | ¬ BitString.weight s ≤ W} {e | ¬ ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)}
    0 0 0 0 0 0 0 {false} _
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hsIn_supp _ hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hS_supp _ hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => not_not.mpr <| by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact ⟨e₀, herr_supp e₀ he₀, rfl⟩).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hbk_supp _ hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hpm_supp _ hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hpb_supp _ hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (hks_supp _ hx)).le
    fun s_in S a_in e_in cbk ksk hs_in hS' he_in
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩
      ⟨e_ksk, hksk, he_ksk⟩ => ?_).trans_eq (by simp)
  obtain ⟨e₀, he₀_bd, rfl⟩ := not_not.mp he_in
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  have hct : (lweEncrypt (binarySecret q s_in) a_in
      (((m.val * (q / (2 * d)) : ℕ) : ZMod q) +
        ((e₀ + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q))).phase (binarySecret q s_in) =
      ((((m.val * (q / (2 * d)) : ℕ) : ℤ) + (e₀ + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) := by
    rw [phase_lweEncrypt]
    simp only [Int.cast_add, Int.cast_natCast]
  have hdec := fullDomainPBS_decode_correct b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    hq_odd hq_br hq_ks hq_pf hq_out s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk
    he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk f _ (m + (d : ZMod (2 * d))) _ _
    outMsg' hct (odd_halfModulus_scaled_le hq_odd m he₀_bd)
    (fun δ hδ => hflat' δ (hδ.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hW)) (by norm_num)))))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
      hmargin)
    hfm' hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  rw [hdec]
  exact hne

/-! ### 3. Concrete Non-Degenerate Witnesses (`n = 2, d = 4, p = 3, q = 2 ^ 31 - 1`) -/

private def witSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witSign_le (b : Bool) : |witSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witBitLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witSign

private noncomputable def witSparseLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witPolyLaw : PMF (Negacyclic ℤ 4) :=
  (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witSign (ω r)

private noncomputable def witBKLaw :=
  bkErrLawOfCoeff (n := 2) (d := 4) (ℓ := 31) witSign (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witPFKSLaw :=
  pfksErrLawOfCoeff (n := 4) (d := 4) (ℓ := 31) witSign (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def witKSKLaw : PMF (Fin 4 → Fin 31 → ℤ) :=
  (PMF.pi fun _ : Fin 4 × Fin 31 => PMF.uniformOfFintype Bool).map fun ω j r => witSign (ω (j, r))

private def witNonNegLUT : ZMod (2 * 4) → ZMod 2147483647 :=
  fun x => if x.val < 4 then 0 else ((2 * (2147483647 / 3) : ℕ) : ZMod 2147483647)

private theorem witSparse_wt {s : Fin 2 → Bool} (h : s ∈ witSparseLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases b <;> decide

private theorem witPoly_bd {S : Negacyclic ℤ 4} (h : S ∈ witPolyLaw.support) (r : Fin 4) :
    |S.coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witSign_le (ω r)

private theorem witBit_bd {e : ℤ} (h : e ∈ witBitLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witSign_le b

private theorem witPFKS_bd {err : (Fin 4 → Fin 31 → Negacyclic ℤ 4) ×
    (Fin 31 → Negacyclic ℤ 4)} (h : err ∈ witPFKSLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℤ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨fun _ _ _ => abs_witSign_le _, fun _ _ => abs_witSign_le _⟩

private theorem witLUT_flat_of_tol (c : ZMod (2 * 4)) {tol : ℚ} (htol : tol < 2)
    (hfin : ∀ k : Fin 3, witNonNegLUT (c + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)) = witNonNegLUT c)
    {δ : ℤ} (hδ : |(δ : ℚ)| ≤ tol) :
    witNonNegLUT (c + (δ : ZMod (2 * 4))) = witNonNegLUT c := by
  have ⟨hlo, hhi⟩ := abs_le.mp hδ
  have hlo' : (-2 : ℤ) < δ := by exact_mod_cast (show (-2 : ℚ) < δ by linarith)
  have hhi' : δ < 2 := by exact_mod_cast (show (δ : ℚ) < 2 by linarith)
  have hk := hfin ⟨(δ + 1).toNat, by omega⟩
  dsimp only at hk
  rwa [show ((δ + 1).toNat : ℤ) - 1 = δ by omega] at hk

-- Witness 1 (`< 1` sub-Gaussian): non-negacyclic `witNonNegLUT`, `n = 2, d = 4, p = 3`,
-- odd `q = 2 ^ 31 - 1 = 2147483647` (`q % 3 = 1`, `q % 4 = 3`), `m = 5`, nonzero `outMsg = 2`,
-- weight-1 sparse binary LWE secret (`W = 1 < 2`), fair `±1` coin RLWE secret, input error, and
-- independent sub-Gaussian key errors (`σ = 1`, threshold `89`).
private example :
    ¬ IsNegacyclicLUT 4 2147483647 witNonNegLUT ∧
    (fullDomainPBSDecodeErrorGame 2147483647 1 1 1 1 31 witSparseLaw witPolyLaw witBitLaw
      witBKLaw witPFKSLaw witPFKSLaw witKSKLaw witNonNegLUT 5 (2 : ZMod 3)).succProbability
        < 1 := by
  have hnot : ¬ IsNegacyclicLUT 4 2147483647 witNonNegLUT := fun h => by
    have h1 := h 1
    exact absurd h1 (by decide)
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (4 : ℚ) / 2147483647 * (1 : ℕ) +
        ((5 : ZMod (2 * 4)).val : ℚ) * ((2147483647 % (2 * 4) : ℕ) : ℚ) / 2147483647 +
        (1 + (1 : ℚ)) / 2 →
      witNonNegLUT (5 + (δ : ZMod (2 * 4))) = witNonNegLUT 5 := fun _ hδ =>
    witLUT_flat_of_tol 5 (by norm_num [show (5 : ZMod (2 * 4)).val = 5 by decide]) (by decide) hδ
  have hle := succProbability_fullDomainPBSDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (p := 3)
    1 1 1 1 31 1 1 1 89 89 89 witSparseLaw witPolyLaw witBitLaw
    witSign (fun _ _ => PMF.uniformOfFintype Bool) 1
    witSign (fun _ => PMF.uniformOfFintype Bool) 1
    witSign (fun _ => PMF.uniformOfFintype Bool) 1
    witSign (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    ⟨1073741823, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    witNonNegLUT 5 (2 : ZMod 3) hflat (by decide) (by decide) (by decide) 0 0 0
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (witSparse_wt hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (witPoly_bd hx)).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (witBit_bd hx)).le
  simp only [zero_add] at hle
  refine ⟨hnot, hle.trans_lt ?_⟩
  have hexp : (4051 : ℝ) < Real.exp 4050 := by
    linarith [Real.add_one_lt_exp (x := 4050) (by norm_num)]
  have harg : -((89 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -4050 := by norm_num
  have hpos := Real.exp_pos 4050
  rw [harg, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.exp_neg]
  norm_num
  have hsum :
      (496 : ℝ) * (2 * (Real.exp 4050)⁻¹) + 620 * (2 * (Real.exp 4050)⁻¹) +
        620 * (2 * (Real.exp 4050)⁻¹) + 124 * (2 * (Real.exp 4050)⁻¹) =
      3720 / Real.exp 4050 := by ring
  rw [hsum, div_lt_one hpos]
  linarith

-- Witness 2 (`= 1` odd-`q` half-modulus shift): same non-negacyclic `witNonNegLUT`, `n = 2`,
-- `d = 4, p = 3, q = 2147483647`, `m = 5` (`outMsg = 2`), shifting `witBitLaw` by `q / 2` lands at
-- `m + 4 = 1` (`outMsg' = 0 ≠ 2`), forcing decoding failure with probability `1`.
private example :
    (fullDomainPBSDecodeErrorGame 2147483647 1 1 1 1 31 witSparseLaw witPolyLaw
      (witBitLaw.map (· + ((2147483647 / 2 : ℕ) : ℤ)))
      witBKLaw witPFKSLaw witPFKSLaw witKSKLaw witNonNegLUT 5 (2 : ZMod 3)).succProbability
        = 1 := by
  have hflat' : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ (2 * (4 : ℚ) * (1 : ℕ) +
        ((5 : ZMod (2 * 4)).val : ℚ) * ((2147483647 % (2 * 4) : ℕ) : ℚ) + (4 : ℚ)) / 2147483647 +
        (1 + (1 : ℚ)) / 2 →
      witNonNegLUT (5 + (4 : ZMod (2 * 4)) + (δ : ZMod (2 * 4))) =
        witNonNegLUT (5 + (4 : ZMod (2 * 4))) := fun _ hδ =>
    witLUT_flat_of_tol (5 + 4) (by norm_num [show (5 : ZMod (2 * 4)).val = 5 by decide])
      (by decide) hδ
  exact succProbability_fullDomainPBSDecodeErrorGame_shift_eq_one
    (n := 2) (d := 4) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (p := 3)
    1 1 1 1 31 1 1 1 1 1 1 witSparseLaw witPolyLaw witBitLaw witBKLaw witPFKSLaw witPFKSLaw
    witKSKLaw ⟨1073741823, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ h => witSparse_wt h) (fun _ h => witPoly_bd h) (fun _ h => witBit_bd h)
    (fun _ h _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨abs_witSign_le _, abs_witSign_le _⟩)
    (fun _ h => witPFKS_bd h) (fun _ h => witPFKS_bd h)
    (fun _ h _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact abs_witSign_le _)
    witNonNegLUT 5 (2 : ZMod 3) (0 : ZMod 3) (by decide) hflat'
    (by decide) (by decide) (by decide)

end Cslib.Crypto.RLWE.TFHE
