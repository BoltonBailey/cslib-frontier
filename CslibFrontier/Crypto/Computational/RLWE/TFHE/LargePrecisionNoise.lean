/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for Large-Precision WoP-PBS

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise`, defining the evaluation-key
sampling law, probabilistic decoding-error game, seven-tail union bound, independent sub-Gaussian
key-tail specialization, and exact `= 1` odd-`q` half-modulus shift sharpness for without-padding
large-precision programmable bootstrapping (`wopPBS`) over arbitrary lookup tables
`table : Fin (2 ^ p) → ZMod q` (background: [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Evaluation-key law and decoding-error game** (`wopPBSEvalKeyLaw`, `wopPBSDecodeErrorGame`):
   samples binary LWE secret `s_in`, integer RLWE secret `S`, uniform LWE mask `a_in`, input error
   `e_in`, and evaluation keys `(cbk, ksk) ← wopPBSEvalKeyLaw` (composing `circuitBootKeyLaw` with
   `lweKskLaw`); encrypts `m.val * (q / 2 ^ p) + e_in`, runs `wopPBS`, and checks whether
   `ZMod.modulusSwitch p_out` fails to recover `outMsg`.
2. **Union bound and sub-Gaussian specialization**
   (`succProbability_wopPBSDecodeErrorGame_le`,
   `succProbability_wopPBSDecodeErrorGame_le_of_subgaussian`): bounds decoding failure by
   `δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk` under `Odd q`, the four gadget coverages,
   the per-bit `extractBitShiftBound` margins, the `circuitBootstrap` quarter-modulus margin, and
   the output `wopPBSNoiseBound` budget; specializes all four key-error families (`bk`, `pfksMask`,
   `pfksBody`, `ksk`) to independent sub-Gaussian coordinate laws via
   `bkErrLawOfCoeff_tail_subgaussian_le`, `pfksErrLaw_tail_subgaussian_le`, and
   `kskErrLaw_tail_subgaussian_le`.
3. **Exact `= 1` half-modulus shift sharpness**
   (`succProbability_wopPBSDecodeErrorGame_shift_eq_one`): for `1 ≤ p` and `Odd q`, using the exact
   integer identity `q / 2 = 2 ^ (p - 1) * (q / 2 ^ p) + (q % 2 ^ p) / 2`, shifting any
   `B_in`-supported input error law by `q / 2` flips the most significant bit of `m` to
   `m' = ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, _⟩` with effective integer error at most
   `B_in + (q % 2 ^ p + 1) / 2`, forcing failure probability `1` whenever `table m'` encodes any
   `outMsg' ≠ outMsg`.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `wopPBS_decode_correct`:
  randomness across input mask, input error, `cbk`, and `ksk` is independent conditional on
  `(s_in, S)`. No variance-based noise bound for bit extraction, blind rotation, or PFKS is proved
  here.
* **Zero-proxy convention.** The sub-Gaussian theorem imposes no positivity premise on the variance
  proxies `(σ_bk, σ_pm, σ_pb, σ_ks : ℝ≥0)`: at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`,
  reducing each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* Contrast with `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` (single-blind-rotation
  negacyclic `pbs`), `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise`
  (`LWE → RGSW` circuit bootstrapping and encrypted-selector CMux trees), and
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecision` (deterministic `wopPBS` bounds).
* Both `wopPBSEvalKeyLaw` and `wopPBSDecodeErrorGame` are `noncomputable` and take only structural
  and runtime parameters. Computational hardness assumptions, circular security, and runtime
  certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.wopPBSEvalKeyLaw`: joint sampling distribution of `(cbk, ksk)` for
  `wopPBS`, composing `circuitBootKeyLaw` and `lweKskLaw`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSDecodeErrorGame`: probabilistic decoding-error game for `wopPBS`
  over arbitrary lookup tables `table : Fin (2 ^ p) → ZMod q`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSDecodeErrorGame_le`: seven-tail union bound on
  `wopPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSDecodeErrorGame_le_of_subgaussian`: independent
  sub-Gaussian key-tail specialization of `succProbability_wopPBSDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure of `wopPBSDecodeErrorGame` under an odd-`q` half-modulus shift `q / 2` flipping the
  most significant bit of `m` to `m'` with `outMsg' ≠ outMsg`.

## References

Background references only.

* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology --
  ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016][ChillottiGamaGeorgievaIzabachene2016].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology -- CRYPTO
  2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013][GentrySahaiWaters2013].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Evaluation-Key Law, Decoding-Error Game, and Shared Helpers -/

/-- Joint sampling distribution of evaluation keys `(cbk, ksk)` for `wopPBS`, drawing `cbk` from
`circuitBootKeyLaw` and an independent LWE key-switching key `ksk` from `lweKskLaw`. -/
@[expose] noncomputable def wopPBSEvalKeyLaw {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero q]
    (b_br b_pf b_ks : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    PMF (CircuitBootKey n d q ℓ_br ℓ_pf × LWEKeySwitchKey d n q ℓ_ks) := do
  let cbk ← circuitBootKeyLaw b_br b_pf S s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  pure (cbk, ksk)

/-- Probabilistic decoding-error game for `wopPBS`: draws binary LWE secret `s_in`, integer RLWE
secret `S`, uniform LWE mask `a_in`, input error `e_in`, and evaluation keys
`ek ← wopPBSEvalKeyLaw`; encrypts `m.val * (q / 2 ^ p) + e_in`, runs `wopPBS`, and returns `true`
iff `ZMod.modulusSwitch p_out` fails to recover `outMsg`. -/
@[expose] noncomputable def wopPBSDecodeErrorGame {n d ℓ_br ℓ_pf ℓ_ks p p_out : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (b_br b_pf b_out ℓ_out b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg : ZMod p_out) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let ct := lweEncrypt (binarySecret q s_in) a_in
    (((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + (e_in : ZMod q))
  let ct_out := wopPBS p b_br b_pf b_out ℓ_out b_ks ek.1 ek.2 table ct
  pure (decide (ZMod.modulusSwitch p_out (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-- Shifting a `p`-bit (`1 ≤ p`) scaled message `m.val * (q / 2 ^ p) + e₀` by `q / 2` flips the
most significant bit of `m` to `m' = ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, _⟩` with effective integer
error at most `|e₀| + (q % 2 ^ p + 1) / 2`. -/
private theorem halfModulus_shift_wopPBS {p q : ℕ} (hp : 1 ≤ p) (m : Fin (2 ^ p)) (e₀ : ℤ) :
    let m' : Fin (2 ^ p) := ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, Nat.mod_lt _ (by positivity)⟩
    ∃ e' : ℤ,
      ((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + ((e₀ + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q) =
        ((m'.val * (q / 2 ^ p) : ℕ) : ZMod q) + (e' : ZMod q) ∧
      |e'| ≤ |e₀| + (((q % 2 ^ p + 1) / 2 : ℕ) : ℤ) := by
  intro m'
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ']
  have hq_half : q / 2 = 2 ^ (p - 1) * (q / 2 ^ p) + (q % 2 ^ p) / 2 := by
    have hq_eq : q = 2 * (2 ^ (p - 1) * (q / 2 ^ p)) + q % 2 ^ p := by
      rw [← mul_assoc, ← h2p]
      exact (Nat.div_add_mod q (2 ^ p)).symm
    conv_lhs => rw [hq_eq, Nat.mul_add_div (by decide : 0 < 2)]
  by_cases hlt : m.val + 2 ^ (p - 1) < 2 ^ p
  · refine ⟨e₀ + (((q % 2 ^ p) / 2 : ℕ) : ℤ), ?_, ?_⟩
    · have hm' : m'.val = m.val + 2 ^ (p - 1) := Nat.mod_eq_of_lt hlt
      simp only [hm', hq_half, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      ring
    · have hle : ((q % 2 ^ p) / 2 : ℕ) ≤ (q % 2 ^ p + 1) / 2 := by omega
      have h1 := abs_add_le e₀ (((q % 2 ^ p) / 2 : ℕ) : ℤ)
      rw [Int.abs_natCast] at h1
      exact h1.trans (add_le_add le_rfl (Int.ofNat_le.mpr hle))
  · refine ⟨e₀ - ((q % 2 ^ p - (q % 2 ^ p) / 2 : ℕ) : ℤ), ?_, ?_⟩
    · have hm' : m'.val + 2 ^ p = m.val + 2 ^ (p - 1) := by
        have hsub : (m.val + 2 ^ (p - 1)) % 2 ^ p = m.val + 2 ^ (p - 1) - 2 ^ p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        dsimp only [m']
        omega
      have hnat : m.val * (q / 2 ^ p) + q / 2 + (q % 2 ^ p - (q % 2 ^ p) / 2) =
          m'.val * (q / 2 ^ p) + q := by
        have hrem : (q % 2 ^ p) / 2 + (q % 2 ^ p - (q % 2 ^ p) / 2) = q % 2 ^ p := by omega
        have hq_div := Nat.div_add_mod q (2 ^ p)
        calc m.val * (q / 2 ^ p) + q / 2 + (q % 2 ^ p - (q % 2 ^ p) / 2)
            = (m.val + 2 ^ (p - 1)) * (q / 2 ^ p) +
                ((q % 2 ^ p) / 2 + (q % 2 ^ p - (q % 2 ^ p) / 2)) := by
              rw [hq_half]
              ring
          _ = (m'.val + 2 ^ p) * (q / 2 ^ p) + q % 2 ^ p := by rw [hm', hrem]
          _ = m'.val * (q / 2 ^ p) + (2 ^ p * (q / 2 ^ p) + q % 2 ^ p) := by ring
          _ = m'.val * (q / 2 ^ p) + q := by rw [hq_div]
      have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hnat
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero] at hcast
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
      linear_combination hcast
    · have heq : q % 2 ^ p - (q % 2 ^ p) / 2 = (q % 2 ^ p + 1) / 2 := by omega
      have h1 := abs_sub e₀ ((q % 2 ^ p - (q % 2 ^ p) / 2 : ℕ) : ℤ)
      rw [Int.abs_natCast] at h1
      exact h1.trans_eq (by rw [heq])

/-! ### 2. Union Bound, Sub-Gaussian Specialization, and Exact `= 1` Sharpness -/

private theorem wopPBSDecodeErrorGame_eq_bind
    {n d ℓ_br ℓ_pf ℓ_ks p p_out : ℕ} (q : ℕ) [NeZero q] [NeZero d]
    (b_br b_pf b_out ℓ_out b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg : ZMod p_out) :
    wopPBSDecodeErrorGame q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw inErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw table m outMsg =
    sInLaw.bind fun s_in =>
      sRLWELaw.bind fun S =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a_in =>
          inErrLaw.bind fun e_in =>
            (circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
              pfksBodyErrLaw).bind fun cbk =>
              (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map
                fun ksk => decide (ZMod.modulusSwitch p_out ((wopPBS p b_br b_pf b_out ℓ_out b_ks
                  cbk ksk table (lweEncrypt (binarySecret q s_in) a_in
                    (((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + (e_in : ZMod q)))).phase
                    (binarySecret q s_in)) ≠ outMsg) := by
  simp only [wopPBSDecodeErrorGame, wopPBSEvalKeyLaw, pmf_norm, ← _root_.PMF.bind_pure_comp]

/-- Seven-tail union bound on `wopPBSDecodeErrorGame`: under `Odd q`, the four gadget coverages,
per-bit `extractBitShiftBound` margins at secret Hamming weight `W`, the `circuitBootstrap`
quarter-modulus margin, the `wopPBSNoiseBound` output decoding budget, and tail bounds
`(δ_sIn, δ_S, δ_in, δ_bk, δ_pm, δ_pb, δ_ksk)`, the probability that `wopPBS` fails to decode
`outMsg` is at most their sum. -/
theorem succProbability_wopPBSDecodeErrorGame_le
    {n d q ℓ_br ℓ_pf ℓ_ks p p_out : ℕ} [NeZero d] [NeZero p_out]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin_ex : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg : ZMod p_out)
    (htable : table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
      b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q)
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
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (wopPBSDecodeErrorGame q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw inErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw table m outMsg).succProbability ≤
      δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [wopPBSDecodeErrorGame_eq_bind]
  exact toOuterMeasure_circuitBoot_lweKsk_bind_le b_br b_ks b_pf B_S B_br B_pf B_ks sInLaw sRLWELaw
    inErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw _ _ δ_sIn δ_S δ_in δ_bk δ_pm δ_pb
    δ_ksk {true} _ hsIn hS hin hbk hpm hpb hks fun s_in S a_in e_in cbk ksk hs_in hS' he_in
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩
      ⟨e_ksk, hksk, he_ksk⟩ => by
    have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
    simpa only [Set.mem_singleton_iff, decide_eq_true_eq, not_not] using
      wopPBS_decode_correct p b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in
        hq_odd hq_br hq_pf hq_out hq_ks s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk
        he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk
        (fun j => Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _)
          (hmargin_ex j))
        (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) hmargin_cb)
        table m outMsg htable hdec
        (lweEncrypt (binarySecret q s_in) a_in
          (((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + (e_in : ZMod q)))
        e_in (phase_lweEncrypt _ _ _) (not_not.mp he_in)

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_wopPBSDecodeErrorGame_le`: specializes `bkErrLaw`, `pfksMaskErrLaw`,
`pfksBodyErrLaw`, and `kskErrLaw` to independent coordinate-product laws with variance proxies
`(σ_bk ^ 2, σ_pm ^ 2, σ_pb ^ 2, σ_ks ^ 2)` (with no positivity assumption on the proxies). -/
theorem succProbability_wopPBSDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_pf ℓ_ks p p_out : ℕ} [NeZero d] [NeZero p_out]
    {Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ)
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
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin_ex : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg : ZMod p_out)
    (htable : table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
      b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q)
    (δ_sIn δ_S δ_in : ℝ≥0)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (wopPBSDecodeErrorGame q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) table m outMsg).succProbability ≤
      δ_sIn + δ_S + δ_in +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_wopPBSDecodeErrorGame_le b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks
    sInLaw sRLWELaw inErrLaw _ _ _ _ hq_odd hq_br hq_pf hq_out hq_ks hmargin_ex hmargin_cb table
    m outMsg htable hdec δ_sIn δ_S δ_in _ _ _ _ hsIn hS hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br hsub_bk)
    (pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf hsub_pm)
    (pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf hsub_pb)
    (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks hsub_ks)

/-- Exact `= 1` failure of `wopPBSDecodeErrorGame` under an odd-`q` half-modulus input shift: for
`1 ≤ p`, shifting any `B_in`-supported input error law by `q / 2` flips the most significant bit of
`m` to `m' = ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, _⟩` with effective error bound
`B_in + (q % 2 ^ p + 1) / 2`, forcing decoding failure with probability `1` whenever `table m'`
encodes any `outMsg' ≠ outMsg`. -/
theorem succProbability_wopPBSDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_pf ℓ_ks p p_out : ℕ} [NeZero d] [NeZero p_out]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ) (hp : 1 ≤ p)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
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
    (hmargin_ex : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q (B_in + (q % 2 ^ p + 1) / 2)
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg outMsg' : ZMod p_out)
    (hne : outMsg' ≠ outMsg)
    (htable' : table ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ =
      ((outMsg'.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
      b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q) :
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (wopPBSDecodeErrorGame q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      table m outMsg).succProbability = 1 := by
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  rw [wopPBSDecodeErrorGame_eq_bind]
  have hzero {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
      μ.toOuterMeasure {x | ¬ P x} ≤ (0 : ℝ≥0) :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun _ hx => not_not.mpr (h _ hx)).le
  refine (toOuterMeasure_circuitBoot_lweKsk_bind_le b_br b_ks b_pf B_S B_br B_pf B_ks sInLaw
    sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
    {s | ¬ BitString.weight s ≤ W} {e | ¬ ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)}
    0 0 0 0 0 0 0 {false} _ (hzero hsIn_supp) (hzero hS_supp)
    (hzero (P := fun e => ∃ e₀, |e₀| ≤ (B_in : ℤ) ∧ e = e₀ + ((q / 2 : ℕ) : ℤ)) fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact ⟨e₀, herr_supp e₀ he₀, rfl⟩)
    (hzero hbk_supp) (hzero hpm_supp) (hzero hpb_supp) (hzero hks_supp)
    fun s_in S a_in e_in cbk ksk hs_in hS' he_in
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩
      ⟨e_ksk, hksk, he_ksk⟩ => ?_).trans_eq (by simp)
  obtain ⟨e₀, he₀_bd, rfl⟩ := not_not.mp he_in
  obtain ⟨e', he'_ph, he'_bd⟩ := halfModulus_shift_wopPBS (q := q) hp m e₀
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  have hdec' := wopPBS_decode_correct p b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks
    (B_in + (q % 2 ^ p + 1) / 2) hq_odd hq_br hq_pf hq_out hq_ks s_in S hS' cbk e_br0 e_br1
    em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk he_ksk
    (fun j => Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) (hmargin_ex j))
    (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) hmargin_cb)
    table ⟨(m.val + 2 ^ (p - 1)) % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ outMsg' htable' hdec
    (lweEncrypt (binarySecret q s_in) a_in
      (((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + ((e₀ + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q))) e'
    (by rw [phase_lweEncrypt, he'_ph])
    (he'_bd.trans (by
      rw [Nat.cast_add]
      exact add_le_add he₀_bd le_rfl))
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  rw [hdec']
  exact hne

/-! ### 3. Concrete Non-Degenerate Multi-Bit Witnesses (`p = 4`, `2 ^ p > 2 * d`) -/

private def witBit (b : Bool) : ℤ := if b then 1 else -1

private theorem witBit_abs (b : Bool) : |witBit b| ≤ (1 : ℤ) := by
  cases b <;> decide

private def witTable : Fin (2 ^ 4) → ZMod 4294967295 := fun idx =>
  if idx.val = 13 then ((3 * (4294967295 / 5) : ℕ) : ZMod 4294967295)
  else if idx.val = 5 then ((1 * (4294967295 / 5) : ℕ) : ZMod 4294967295)
  else 0

private noncomputable def witLweSecret : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witRlweSecret : PMF (Negacyclic ℤ 4) :=
  (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witBit (ω r)

private noncomputable def witErr : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witBit

private noncomputable def witBK :=
  bkErrLawOfCoeff (n := 2) (d := 4) (ℓ := 16) witBit (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witPFKS :=
  pfksErrLawOfCoeff (n := 4) (d := 4) (ℓ := 16) witBit (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def witKSK : PMF (Fin 4 → Fin 16 → ℤ) :=
  (PMF.pi fun _ : Fin 4 × Fin 16 => PMF.uniformOfFintype Bool).map fun ω j r => witBit (ω (j, r))

private theorem witSubgTail_lt_one :
    Real.toNNReal ((2 * 2 * 16 * 4 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((4 + 1) * 16 * 4 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((4 + 1) * 16 * 4 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((4 * 16 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  have hsum : (2 * 2 * 16 * 4 : ℝ) * (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) * (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) * (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      (4 * 16 : ℝ) * (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) =
      1920 / Real.exp 2178 := by
    norm_num [Real.exp_neg]
    ring
  rw [hsum, div_lt_one (Real.exp_pos 2178)]
  exact (by norm_num : (1920 : ℝ) < 2178 + 1).trans (Real.add_one_lt_exp (by norm_num))

-- Witness 1 (`< 1` multi-bit sub-Gaussian): genuine `2 ^ p = 16 > 8 = 2 * d` precision (`p = 4`,
-- `d = 4`, `n = 2`, `p_out = 5`, odd `q = 2 ^ 32 - 1 = 4294967295`, `b = 2, ℓ = 16`), non-constant
-- non-negacyclic `witTable : Fin 16 → ZMod q`, `m = ⟨13, _⟩`, nonzero `outMsg = 3`, weight-1
-- sparse LWE secret, fair `±1` coin RLWE secret, input error, and sub-Gaussian key errors
-- (`σ = 1, B = 65`, total tail `1920 / exp 2178 < 1`).
private example :
    2 * 4 < 2 ^ 4 ∧ witTable ⟨5, by decide⟩ ≠ -witTable ⟨13, by decide⟩ ∧
    (wopPBSDecodeErrorGame 4294967295 2 2 2 16 2 witLweSecret witRlweSecret witErr
      witBK witPFKS witPFKS witKSK witTable ⟨13, by decide⟩ (3 : ZMod 5)).succProbability < 1 := by
  have hle := succProbability_wopPBSDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (ℓ_ks := 16) (p := 4)
    (p_out := 5) 2 2 2 16 2 1 1 1 65 65 65 witLweSecret witRlweSecret witErr
    witBit (fun _ _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    ⟨2147483647, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) witTable ⟨13, by decide⟩ (3 : ZMod 5) (by decide) (by decide) 0 0 0
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr <| by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      cases b <;> decide).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr <| by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact fun _ => witBit_abs _).le
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hx => not_not.mpr <| by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact witBit_abs b).le
  simp only [zero_add] at hle
  exact ⟨by decide, by decide, hle.trans_lt witSubgTail_lt_one⟩

-- Witness 2 (`= 1` odd-`q` half-modulus shift): same `p = 4` (`2 ^ 4 = 16 > 2 * 4`), `d = 4`,
-- `n = 2`, `p_out = 5`, odd `q = 4294967295`, `witTable`, `m = ⟨13, _⟩` (`outMsg = 3`): shifting
-- `witErr` by `q / 2` flips the MSB to `m' = ⟨(13 + 8) % 16, _⟩ = ⟨5, _⟩` (`outMsg' = 1 ≠ 3`),
-- forcing decoding failure with probability `1`.
private example :
    (wopPBSDecodeErrorGame 4294967295 2 2 2 16 2 witLweSecret witRlweSecret
      (witErr.map (· + ((4294967295 / 2 : ℕ) : ℤ)))
      witBK witPFKS witPFKS witKSK witTable ⟨13, by decide⟩ (3 : ZMod 5)).succProbability = 1 :=
  succProbability_wopPBSDecodeErrorGame_shift_eq_one
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (ℓ_ks := 16) (p := 4)
    (p_out := 5) 2 2 2 16 2 1 1 1 1 1 1 (by decide) witLweSecret witRlweSecret witErr
    witBK witPFKS witPFKS witKSK ⟨2147483647, by decide⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      cases b <;> decide)
    (fun _ hx _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact witBit_abs _)
    (fun _ hx => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact witBit_abs b)
    (fun _ hx _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨witBit_abs _, witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (fun _ hx _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact witBit_abs _)
    (by decide) (by decide) witTable ⟨13, by decide⟩ (3 : ZMod 5) (1 : ZMod 5) (by decide)
    (by decide) (by decide)

end Cslib.Crypto.RLWE.TFHE
