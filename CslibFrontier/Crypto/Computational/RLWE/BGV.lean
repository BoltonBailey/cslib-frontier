/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# BGV Conditional Leveled Evaluation and Fixed-Message Confidentiality

Formalizes residue-preserving modulus switching, conditional `L`-level circuit evaluation, and
single-ciphertext fixed-message confidentiality for Ring-LWE Brakerski–Gentry–Vaikuntanathan (BGV)
over `R_q = ℤ_q[X] / (X^d + 1)`, stacked on `CslibFrontier.Crypto.Computational.RLWE.BGV.Basic`
and the shared RLWE operations (`KeySwitch`, `CenterLift`, `Tensor`, `RankOne`):

1. **Residue-preserving modulus switching** (`roundCongruent`, `roundCongruent_modEq`,
   `two_mul_abs_roundCongruent_error_le`, `modSwitch`, `modSwitch_phase_and_noise_int`,
   `modSwitch_phase_and_noise_le`, `modSwitch_correct`): pure-integer congruent rounding under
   `0 < t`, `0 < q`, and `q' ≡ q [MOD t]` preserving residues modulo `t` with noise upper bound
   `(q' / q) * ‖v‖_∞ + (t / 2) * (1 + d * B_s)`.
2. **Conditional leveled circuit evaluation** (`LeveledParams`, `Circuit`, `Circuit.evalPlain`,
   `Circuit.evalCt`, `Circuit.noiseBound`, `circuit_eval_phase_and_noise_le`,
   `Circuit.noiseBound_le_of_chain`, `leveledEval_correct_of_chain`): `L`-level descending modulus
   chain `q 0 ≤ q 1 ≤ ... ≤ q L` with `q ℓ ≡ q (ℓ + 1) [MOD t]`, recursive worst-case `ℓ_∞` noise
   tracking, and conditional evaluation correctness under caller-supplied chain and fan-in bounds.
3. **Fixed-message confidentiality from rank-1 Module-LWE and joint pseudorandomness**
   (`scaleShiftCt`, `encryptLaw`, `ciphertextLaw`, `ciphertextLaw_eq_moduleLWE_map`,
   `fixedMessage_advantage_le`, `fixedMessage_of_moduleLWEWith`, `fixedMessage_of_moduleLWE`,
   `EvalKeyPair`, `withEvalKeysLaw`, `evalKey_fixedMessage_advantage_le`, `CircularSecure`,
   `CircularSecure.decisionModuleLWEWith`, `evalKey_fixedMessage_of_circularSecure`): `Nat.Coprime
   t q` scaling bijection transporting rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`,
   concrete four-hop bound with evaluation keys, and asymptotic fixed-message confidentiality with
   evaluation keys under the explicit novel joint pseudorandomness assumption `CircularSecure`.

## Scope

This module proves conditional leveled-evaluation correctness for an already level-indexed
expression under caller-supplied parameter, key, input, fan-in, and noise-chain hypotheses
(deterministic worst-case `ℓ_∞` bounds on a shared integer secret `s_int`), and single-ciphertext
fixed-message confidentiality comparing one encryption of two preselected messages (chosen
independently of any sampled secret or evaluation keys). Unlike
`Cslib.Crypto.moduleLWEModulusSwitch` (nearest-integer rounding without mod-`t` congruence), BGV
modulus switching preserves residues modulo `t` for LSB plaintext encoding. Ciphertext-only
confidentiality reduces directly to rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE` with
arbitrary secret and error laws, while joint confidentiality with single-key relinearization and
substitution keys rests on the novel `CircularSecure` assumption (implying rank-1
`DecisionModuleLWEWith`). It does not construct a BGV parameter or key-generation family, compact
evaluation of a depth-bounded circuit class, adaptive public-key IND-CPA security, sampled-noise
decryption failure bounds, or uniform polynomial runtime certificates; the remaining full-scheme
obligations belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.roundCongruent`, `Cslib.Crypto.RLWE.BGV.roundCongruentPoly`,
  `Cslib.Crypto.RLWE.BGV.modSwitch`: pure-integer congruent rounding and BGV modulus switching.
* `Cslib.Crypto.RLWE.BGV.LeveledParams`, `Cslib.Crypto.RLWE.BGV.Circuit`,
  `Cslib.Crypto.RLWE.BGV.Circuit.evalPlain`, `Cslib.Crypto.RLWE.BGV.Circuit.evalCt`,
  `Cslib.Crypto.RLWE.BGV.Circuit.noiseBound`: `L`-level modulus-chain parameters, level-indexed
  circuits, evaluation, and recursive worst-case `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.BGV.scaleShiftCt`, `Cslib.Crypto.RLWE.BGV.scaleShiftWord`,
  `Cslib.Crypto.RLWE.BGV.encryptLaw`, `Cslib.Crypto.RLWE.BGV.ciphertextLaw`,
  `Cslib.Crypto.RLWE.BGV.encodedEnsemble`: `t`-scaling reduction map, word-level realization,
  fixed-secret encryption step built on `Cslib.Crypto.RLWE.BGV.encryptMod`, symmetric BGV
  ciphertext law, and encoded ciphertext ensemble.
* `Cslib.Crypto.RLWE.BGV.EvalKeyPair`, `Cslib.Crypto.RLWE.BGV.withEvalKeysLaw`,
  `Cslib.Crypto.RLWE.BGV.evalKeySampleProj`, `Cslib.Crypto.RLWE.BGV.evalKeyScaleShiftWord`,
  `Cslib.Crypto.RLWE.BGV.CircularSecure`: evaluation-key pair record, joint evaluation-key and
  ciphertext law factored through `encryptLaw`, sample projection, word-level evaluation-key shift
  map, and novel single-key joint pseudorandomness assumption.

## Main results

* `Cslib.Crypto.RLWE.BGV.roundCongruent_modEq`,
  `Cslib.Crypto.RLWE.BGV.two_mul_abs_roundCongruent_error_le`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_int`,
  `Cslib.Crypto.RLWE.BGV.modSwitch_phase_and_noise_le`, `Cslib.Crypto.RLWE.BGV.modSwitch_correct`:
  mod-`t` preservation, pure-integer rounding error bound, phase-noise shrinkage, and post-switch
  decryption correctness.
* `Cslib.Crypto.RLWE.BGV.circuit_eval_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.Circuit.noiseBound_le_of_chain`,
  `Cslib.Crypto.RLWE.BGV.leveledEval_correct_of_chain`: inductive leveled-circuit invariant,
  chain-invariant noise bound, and conditional `L`-level evaluation correctness.
* `Cslib.Crypto.RLWE.BGV.encryptLaw_map_castPoly`,
  `Cslib.Crypto.RLWE.BGV.ciphertextLaw_map_castPoly`,
  `Cslib.Crypto.RLWE.BGV.withEvalKeysLaw_map_castPoly`: explicit equalities tying `encryptLaw`,
  `ciphertextLaw`, and `withEvalKeysLaw` to `Cslib.Crypto.RLWE.BGV.encrypt`.
* `Cslib.Crypto.RLWE.BGV.ciphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_advantage_le`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWE`: `t`-scaling pushforward identity, concrete
  two-message advantage bound, and asymptotic fixed-message confidentiality from rank-1
  `DecisionModuleLWEWith` / `DecisionModuleLWE`.
* `Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_advantage_le`,
  `Cslib.Crypto.RLWE.BGV.CircularSecure.decisionModuleLWEWith`,
  `Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_of_circularSecure`: concrete four-hop bound,
  implication to rank-1 `DecisionModuleLWEWith`, and asymptotic fixed-message confidentiality with
  evaluation keys under `CircularSecure`.

## References

Background references for Ring-LWE BGV operations, modulus switching, and circular security:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

/-! ## Residue-Preserving Modulus Switching -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Pure-Integer Congruent Rounding -/

/-- Closest integer to `(q' / q) * x` congruent to `x` modulo `t`, computed in pure integer
arithmetic via Euclidean division `x + t * ((2 * (q' - q) * x + q * t) / (2 * q * t))`. -/
@[expose] def roundCongruent (t q q' : ℕ) (x : ℤ) : ℤ :=
  if t = 0 ∨ q = 0 then x
  else
    let D : ℤ := (q : ℤ) * (t : ℤ)
    let N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
    x + (t : ℤ) * ((2 * N + D) / (2 * D))

/-- `roundCongruent t q q' x` is always congruent to `x` modulo `t`. -/
theorem roundCongruent_modEq (t q q' : ℕ) (x : ℤ) :
    roundCongruent t q q' x ≡ x [ZMOD t] := by
  unfold roundCongruent
  split_ifs
  · rfl
  · exact Int.modEq_add_fac_self

/-- Pure-integer rounding bound `2 * |q * x' - q' * x| ≤ q * t` for `0 < t`, `0 < q`: the Euclidean
quotient is `round ((q' - q) * x / (q * t))` (`ZMod.round_scale_eq_div`), so the error is
`q * t` times a nearest-integer residual (`abs_sub_round`). -/
theorem two_mul_abs_roundCongruent_error_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (q' : ℕ) (x : ℤ) :
    2 * |(q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x| ≤ (q : ℤ) * (t : ℤ) := by
  have hD : 0 < q * t := Nat.mul_pos hq ht
  set N : ℤ := ((q' : ℤ) - (q : ℤ)) * x with hN
  set y : ℚ := ((1 : ℕ) : ℚ) / ((q * t : ℕ) : ℚ) * N with hy
  have hround : roundCongruent t q q' x = x + (t : ℤ) * round y := by
    rw [hy, ZMod.round_scale_eq_div hD 1 N]
    unfold roundCongruent
    rw [ite_eq_right (by omega : ¬ (t = 0 ∨ q = 0)), hN]
    push_cast
    ring_nf
  have herr : (((q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x : ℤ) : ℚ) =
      ((q * t : ℕ) : ℚ) * ((round y : ℚ) - y) := by
    have hqt : ((q * t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hround, hy, hN]
    push_cast
    field_simp
    ring
  have hbound := abs_sub_round y
  have key : (2 : ℚ) * |(((q : ℤ) * roundCongruent t q q' x - (q' : ℤ) * x : ℤ) : ℚ)| ≤
      ((q * t : ℕ) : ℚ) := by
    rw [herr, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
    calc (2 : ℚ) * (((q * t : ℕ) : ℚ) * |y - round y|)
        = ((q * t : ℕ) : ℚ) * (2 * |y - round y|) := by ring
      _ ≤ ((q * t : ℕ) : ℚ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = ((q * t : ℕ) : ℚ) := mul_one _
  exact_mod_cast key

/-- Apply `roundCongruent t q q'` coefficientwise to an integer negacyclic polynomial. -/
@[expose] def roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => roundCongruent t q q' (p.coeffs i)

@[simp] theorem coeffs_roundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d)
    (i : Fin d) :
    (roundCongruentPoly t q q' p).coeffs i = roundCongruent t q q' (p.coeffs i) := rfl

/-- `roundCongruentPoly` preserves polynomials modulo `t`. -/
theorem castPoly_roundCongruentPoly_mod {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := t) (roundCongruentPoly t q q' p) = castPoly (q := t) p :=
  (modEq_iff_castPoly_eq _ _).mp fun i => roundCongruent_modEq t q q' (p.coeffs i)

/-! ### BGV Ciphertext Modulus Switching -/

/-- BGV modulus switching: lifts `ct : Ciphertext d q` via `centerLiftPoly`, rounds each
coefficient to the nearest integer congruent modulo `t` to `(q' / q) * x`, and reduces mod `q'`. -/
@[expose] def modSwitch {d : ℕ} (t q q' : ℕ) (ct : Ciphertext d q) : Ciphertext d q' where
  mask := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.mask))
  body := castPoly (q := q') (roundCongruentPoly t q q' (centerLiftPoly ct.body))

/-- Pure-integer BGV modulus-switching phase identity, mod-`t` residue preservation, and scaled
integer noise upper bound
`2 * q * |v'.coeffs i| ≤ 2 * q' * |v.coeffs i| + q * t * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_int {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        2 * (q : ℤ) * |v'.coeffs i| ≤
          2 * (q' : ℤ) * |v.coeffs i| + (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (B_s : ℤ)) := by
  have hq_pos : 0 < q := hq
  let a_int := centerLiftPoly ct.mask
  let b_int := centerLiftPoly ct.body
  let a'_int := roundCongruentPoly t q q' a_int
  let b'_int := roundCongruentPoly t q q' b_int
  obtain ⟨k, hk⟩ := exists_quot_of_castPoly_eq q (b_int - a_int * s_int) v (by
    rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
    exact hphase)
  have hk_eq : (q : ℤ) • k = b_int - a_int * s_int - v := by rw [hk]; abel
  let v' : Negacyclic ℤ d := b'_int - a'_int * s_int - (q' : ℤ) • k
  have hcast : castPoly (q := t) v' = castPoly (q := t) v := by
    have hq_mod : (q' : ZMod t) = (q : ZMod t) := (ZMod.natCast_eq_natCast_iff q' q t).mpr hmod
    have hsub : b_int - a_int * s_int - (q : ℤ) • k = v := by rw [hk_eq]; abel
    simp only [v', a'_int, b'_int, map_sub, map_mul, castPoly_smul_nat,
      castPoly_roundCongruentPoly_mod, hq_mod]
    rw [← hsub]
    simp only [map_sub, map_mul, castPoly_smul_nat]
  refine ⟨v', by simp only [v', map_sub, map_mul, castPoly_smul_self, sub_zero]; rfl,
    hcast, fun i => ?_⟩
  let δ_b := (2 : ℤ) • ((q : ℤ) • b'_int - (q' : ℤ) • b_int)
  let δ_a := (2 : ℤ) • ((q : ℤ) • a'_int - (q' : ℤ) • a_int)
  have h2qv' : (2 : ℤ) • ((q : ℤ) • v') = (2 : ℤ) • ((q' : ℤ) • v) + δ_b - δ_a * s_int := by
    have hcomm : (q : ℤ) • ((q' : ℤ) • k) = (q' : ℤ) • ((q : ℤ) • k) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h1 : (q : ℤ) • v' = (q : ℤ) • b'_int - ((q : ℤ) • a'_int) * s_int -
        (q' : ℤ) • (b_int - a_int * s_int - v) := by
      simp only [v', smul_sub, smul_mul_assoc, hcomm, hk_eq]
    rw [h1]
    simp only [δ_b, δ_a, smul_sub, smul_mul_assoc, sub_mul]
    abel
  have hδ (p : Negacyclic ℤ d) (j : Fin d) :
      |((2 : ℤ) • ((q : ℤ) • roundCongruentPoly t q q' p - (q' : ℤ) • p)).coeffs j| ≤
        (q * t : ℕ) := by
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
      Pi.sub_apply, coeffs_roundCongruentPoly, abs_mul,
      abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide), Nat.cast_mul] using
      two_mul_abs_roundCongruent_error_le ht hq_pos q' (p.coeffs j)
  have hmul : |(δ_a * s_int).coeffs i| ≤ (d : ℤ) * ((q : ℤ) * (t : ℤ)) * (B_s : ℤ) := by
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le (hδ a_int) hs i
  have hi_eq := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) h2qv'
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
    Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply] at hi_eq
  have habs_lhs : |2 * ((q : ℤ) * v'.coeffs i)| = 2 * (q : ℤ) * |v'.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q), mul_assoc]
  have hq'_abs : |2 * ((q' : ℤ) * v.coeffs i)| = 2 * (q' : ℤ) * |v.coeffs i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
      abs_of_nonneg (Int.natCast_nonneg q'), mul_assoc]
  have htri1 := abs_sub (2 * ((q' : ℤ) * v.coeffs i) + δ_b.coeffs i) ((δ_a * s_int).coeffs i)
  have htri2 := abs_add_le (2 * ((q' : ℤ) * v.coeffs i)) (δ_b.coeffs i)
  have hδb_i : |δ_b.coeffs i| ≤ (q : ℤ) * (t : ℤ) := by
    simpa only [Nat.cast_mul] using hδ b_int i
  have hrhs : (q : ℤ) * (t : ℤ) + (d : ℤ) * ((q : ℤ) * (t : ℤ)) * (B_s : ℤ) =
      (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (B_s : ℤ)) := by ring
  rw [← habs_lhs, hi_eq]
  linarith

/-- BGV modulus-switching phase preservation and real noise upper bound: under `0 < t`, `0 < q`,
and `q' ≡ q [MOD t]`, switching `ct` from `q` to `q'` yields integer phase `v'` with the same
residue modulo `t` as `v` and
`|(v'.coeffs i : ℝ)| ≤ (q' / q) * |(v.coeffs i : ℝ)| + (t / 2) * (1 + d * B_s)`. -/
theorem modSwitch_phase_and_noise_le {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' ct).phase (castPoly (q := q') s_int) = castPoly (q := q') v' ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        |(v'.coeffs i : ℝ)| ≤
          ((q' : ℝ) / (q : ℝ)) * |(v.coeffs i : ℝ)| +
            ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨v', hph', hcast', hint⟩ :=
    modSwitch_phase_and_noise_int ht hq hmod s_int hs ct v hphase
  refine ⟨v', hph', hcast', fun i => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hreal : (2 * (q : ℝ)) * |(v'.coeffs i : ℝ)| ≤
      2 * (q' : ℝ) * |(v.coeffs i : ℝ)| + (q : ℝ) * (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := by
    exact_mod_cast hint i
  have hdiv := div_le_div_of_nonneg_right hreal h2q_pos.le
  rw [mul_div_cancel_left₀ _ h2q_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hq_pos.ne']

/-- Decryption correctness after `modSwitch` whenever
`2 * ((q' / q) * B_v + (t / 2) * (1 + d * B_s)) < q'`. -/
theorem modSwitch_correct {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : ct.phase (castPoly (q := q) s_int) = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B_v)
    (hdec : 2 * (((q' : ℝ) / (q : ℝ)) * B_v +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) < q') :
    decrypt t (castPoly (q := q') s_int) (modSwitch t q q' ct) = m := by
  obtain ⟨v', hph', hcast', hbd⟩ :=
    modSwitch_phase_and_noise_le ht hq hmod s_int hs ct v hphase
  refine decrypt_of_phase (castPoly (q := q') s_int) (modSwitch t q q' ct) v' m
    hph' (hcast'.trans hm) fun i => ?_
  have h1 := hbd i
  have h2 := mul_le_mul_of_nonneg_left (hv i) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
  exact_mod_cast hlt

end

/-! ## Conditional Leveled Arithmetic Circuit Evaluation -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped _root_.Matrix

/-! ### Leveled Parameter Chain and Circuit Model -/

/-- Parameter chain for `L`-level BGV evaluation over `Negacyclic (ZMod t) d`: level `L` is the
fresh level and level `0` is the bottom output level, enforcing `2 ≤ t`, positive moduli, the
descending chain `q ℓ ≤ q (ℓ + 1)`, and `q ℓ ≡ q (ℓ + 1) [MOD t]`. Coprimality of `t` and the
moduli is needed only by the confidentiality reductions and is assumed there. -/
structure LeveledParams (d t L : ℕ) where
  /-- Level moduli `q 0 ≤ q 1 ≤ ... ≤ q L`. -/
  q : ℕ → ℕ
  /-- Base-`2^(b ℓ)` gadget bit-width at level `ℓ`. -/
  b : ℕ → ℕ
  /-- Gadget decomposition length at level `ℓ`. -/
  ksLen : ℕ → ℕ
  /-- `ℓ_∞` noise bound for fresh encryptions at level `L`. -/
  freshBd : ℕ
  /-- `ℓ_∞` bound on KSK error polynomials across all levels. -/
  kskBd : ℕ
  /-- `ℓ_∞` bound on the integer secret key `s_int`. -/
  secretBd : ℕ
  /-- Plaintext modulus satisfies `2 ≤ t`. -/
  ht : 2 ≤ t
  /-- Every level modulus is positive. -/
  hq_pos : ∀ ℓ ≤ L, 0 < q ℓ
  /-- Level moduli are nondecreasing from bottom (`0`) to top (`L`). -/
  hq_mono : ∀ ℓ < L, q ℓ ≤ q (ℓ + 1)
  /-- Critical BGV modulus-switching congruence: `q ℓ ≡ q (ℓ + 1) [MOD t]`. -/
  hq_mod : ∀ ℓ < L, q ℓ ≡ q (ℓ + 1) [MOD t]
  /-- Base-`2^(b ℓ)` decomposition covers `q ℓ`. -/
  hq_decomp : ∀ ℓ ≤ L, q ℓ ≤ 2 ^ (ksLen ℓ * b ℓ)

/-- Every level modulus `q ℓ` (`ℓ ≤ L`) in `LeveledParams` is nonzero. -/
theorem LeveledParams.q_ne_zero {d t L : ℕ} (P : LeveledParams d t L)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) : P.q ℓ ≠ 0 :=
  (P.hq_pos ℓ hℓ).ne'

/-- A leveled arithmetic circuit of depth `L` over `Negacyclic (ZMod t) d`, indexed by its output
level `ℓ ≤ L`. -/
inductive Circuit (d t L : ℕ) : ℕ → Type
  /-- Fresh input ciphertext at top level `L`. -/
  | input (idx : ℕ) : Circuit d t L L
  /-- Homomorphic addition at the same level `ℓ`. -/
  | add {ℓ : ℕ} (c₁ c₂ : Circuit d t L ℓ) : Circuit d t L ℓ
  /-- Homomorphic multiplication + relinearization at `ℓ + 1` followed by modulus switch to `ℓ`. -/
  | mulModSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c₁ c₂ : Circuit d t L (ℓ + 1)) : Circuit d t L ℓ
  /-- Standalone modulus switch from `ℓ + 1` down to `ℓ`. -/
  | modSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c : Circuit d t L (ℓ + 1)) : Circuit d t L ℓ

/-- Plaintext semantics of a leveled BGV circuit over `Negacyclic (ZMod t) d`. -/
@[expose] def Circuit.evalPlain {d t L : ℕ} (inputs : ℕ → Negacyclic (ZMod t) d) :
    {ℓ : ℕ} → Circuit d t L ℓ → Negacyclic (ZMod t) d
  | _, .input idx => inputs idx
  | _, .add c₁ c₂ => c₁.evalPlain inputs + c₂.evalPlain inputs
  | _, .mulModSwitch _ c₁ c₂ => c₁.evalPlain inputs * c₂.evalPlain inputs
  | _, .modSwitch _ c => c.evalPlain inputs

/-- Homomorphic ciphertext evaluation of a leveled BGV circuit. -/
@[expose] def Circuit.evalCt {d t L : ℕ} (P : LeveledParams d t L)
    (rlk : ∀ ℓ, KeySwitchKey d (P.q ℓ) (P.ksLen ℓ)) (cts : ℕ → Ciphertext d (P.q L)) :
    {ℓ : ℕ} → Circuit d t L ℓ → Ciphertext d (P.q ℓ)
  | _, .input idx => cts idx
  | _, .add c₁ c₂ => c₁.evalCt P rlk cts + c₂.evalCt P rlk cts
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      BGV.modSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (mulRelin (P.b (ℓ + 1)) (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
          (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts))
  | ℓ, .modSwitch _ c => BGV.modSwitch t (P.q (ℓ + 1)) (P.q ℓ) (c.evalCt P rlk cts)

/-- Real-valued worst-case `ℓ_∞` phase-noise bound tracked recursively across a BGV circuit. -/
@[expose] noncomputable def Circuit.noiseBound {d t L : ℕ} (P : LeveledParams d t L) :
    {ℓ : ℕ} → Circuit d t L ℓ → ℝ
  | _, .input _ => (P.freshBd : ℝ)
  | _, .add c₁ c₂ => c₁.noiseBound P + c₂.noiseBound P
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
          ((d : ℝ) * c₁.noiseBound P * c₂.noiseBound P +
            (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) *
              ((2 ^ P.b (ℓ + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))
  | ℓ, .modSwitch _ c =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) * c.noiseBound P +
        ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ))

/-- Every circuit noise bound is nonnegative. -/
theorem Circuit.noiseBound_nonneg {d t L ℓ : ℕ} (P : LeveledParams d t L)
    (c : Circuit d t L ℓ) : 0 ≤ c.noiseBound P := by
  induction c with
  | input _ => exact Nat.cast_nonneg _
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | mulModSwitch _ _ _ ih₁ ih₂ =>
      simp only [Circuit.noiseBound]
      positivity
  | modSwitch _ _ ih =>
      simp only [Circuit.noiseBound]
      positivity

/-- Additive fan-in at the output level of a circuit since the last modulus switch or input. -/
@[expose] def Circuit.addFactor {d t L : ℕ} : {ℓ : ℕ} → Circuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => c₁.addFactor + c₂.addFactor
  | _, .mulModSwitch _ _ _ => 1
  | _, .modSwitch _ _ => 1

/-- Maximum per-level additive fan-in occurring anywhere inside a leveled BGV circuit. -/
@[expose] def Circuit.maxAddFactor {d t L : ℕ} : {ℓ : ℕ} → Circuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => max (c₁.addFactor + c₂.addFactor) (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .mulModSwitch _ c₁ c₂ => max 1 (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .modSwitch _ c => max 1 c.maxAddFactor

/-- `c.addFactor ≤ c.maxAddFactor` for every circuit `c`. -/
theorem Circuit.addFactor_le_maxAddFactor {d t L ℓ : ℕ} (c : Circuit d t L ℓ) :
    c.addFactor ≤ c.maxAddFactor := by
  cases c <;> simp [Circuit.addFactor, Circuit.maxAddFactor]

/-- Per-level relinearization keys and `kskBd`-bounded `t`-scaled KSK errors for levels `≤ L`. -/
@[expose] def LeveledParams.ValidRelinKeys {d t L : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d) : Prop :=
  (∀ j ≤ L, IsKSK (P.b j) (castPoly (q := P.q j) s_int)
    ((castPoly (q := P.q j) s_int) ^ 2) (rlk j) fun r => (t : ℤ) • e_rlk j r) ∧
  (∀ j ≤ L, ∀ r i, |(e_rlk j r).coeffs i| ≤ P.kskBd)

/-- Fresh level-`L` ciphertexts validly encrypting `inputs` with `ℓ_∞` noise at most
`P.freshBd`. -/
@[expose] def LeveledParams.ValidFreshInputs {d t L : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (inputs : ℕ → Negacyclic (ZMod t) d)
    (cts : ℕ → Ciphertext d (P.q L)) : Prop :=
  ∀ idx, ∃ v : Negacyclic ℤ d,
    (cts idx).phase (castPoly (q := P.q L) s_int) = castPoly v ∧
    castPoly (q := t) v = inputs idx ∧ ∀ i : Fin d, |v.coeffs i| ≤ P.freshBd

/-- Explicit BGV level-modulus chain inequality maintaining noise invariant `B` across all `L`
levels for additive fan-in bound `A`. -/
@[expose] def LeveledParams.SatisfiesChain {d t L : ℕ} (P : LeveledParams d t L)
    (A : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ (P.freshBd : ℝ) ≤ B ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
        ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
          (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) *
            ((2 ^ P.b (j + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)) +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B) ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
      ((t : ℝ) / 2) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B)

/-! ### Inductive Noise Invariant and Leveled Correctness -/

private theorem abs_negacyclicMul_le_real {d : ℕ} {a b : Negacyclic ℤ d} {B₁ B₂ : ℝ}
    (ha : ∀ i : Fin d, |(a.coeffs i : ℝ)| ≤ B₁)
    (hb : ∀ j : Fin d, |(b.coeffs j : ℝ)| ≤ B₂) (i : Fin d) :
    |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * B₁ * B₂ := by
  let α : ℕ := Finset.univ.sup fun k : Fin d => (a.coeffs k).natAbs
  let β : ℕ := Finset.univ.sup fun k : Fin d => (b.coeffs k).natAbs
  have ha' (k : Fin d) : |a.coeffs k| ≤ α := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Finset.le_sup (f := fun k : Fin d => (a.coeffs k).natAbs) (Finset.mem_univ k)
  have hb' (k : Fin d) : |b.coeffs k| ≤ β := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Finset.le_sup (f := fun k : Fin d => (b.coeffs k).natAbs) (Finset.mem_univ k)
  obtain ⟨k₁, _, hk₁⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => (a.coeffs k).natAbs
  obtain ⟨k₂, _, hk₂⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => (b.coeffs k).natAbs
  have hα : (α : ℝ) ≤ B₁ := by
    simpa only [α, hk₁, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] using ha k₁
  have hβ : (β : ℝ) ≤ B₂ := by
    simpa only [β, hk₂, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] using hb k₂
  have hmul : |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * (α : ℝ) * (β : ℝ) := by
    simpa only [Negacyclic.coeffs_mul, Int.cast_abs, Int.cast_mul, Int.cast_natCast] using
      Int.cast_le (R := ℝ).mpr (abs_negacyclicMul_le ha' hb' i)
  exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg d)) hβ
    (Nat.cast_nonneg β) (mul_nonneg (Nat.cast_nonneg d) ((Nat.cast_nonneg α).trans hα)))

/-- Single-step BGV multiply + relinearize + modulus-switch invariant with real-valued noise
bounds `B₁`, `B₂`. -/
private theorem mulModSwitch_phase_and_noise_le {d t q q' b ℓ B_ksk B_s : ℕ} [NeZero q]
    (ht : 0 < t) (hmod : q' ≡ q [MOD t])
    (hdecomp : q ≤ 2 ^ (ℓ * b)) (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly (q := q) s_int) ((castPoly (q := q) s_int) ^ 2) rlk
      fun r => (t : ℤ) • e_rlk r)
    (he : ∀ r i, |(e_rlk r).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase (castPoly (q := q) s_int) = castPoly v₁)
    (hph₂ : ct₂.phase (castPoly (q := q) s_int) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    {B₁ B₂ : ℝ}
    (hv₁ : ∀ i : Fin d, |(v₁.coeffs i : ℝ)| ≤ B₁)
    (hv₂ : ∀ i : Fin d, |(v₂.coeffs i : ℝ)| ≤ B₂) :
    ∃ v' : Negacyclic ℤ d,
      (modSwitch t q q' (mulRelin b ℓ rlk ct₁ ct₂)).phase (castPoly (q := q') s_int) =
        castPoly v' ∧
      castPoly (q := t) v' = m₁ * m₂ ∧
      ∀ i : Fin d, |(v'.coeffs i : ℝ)| ≤
        ((q' : ℝ) / (q : ℝ)) *
            ((d : ℝ) * B₁ * B₂ +
              (t : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
          ((t : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨hmul_ph, hmul_mod, hks_bd⟩ := mulRelin_phase_and_ksNoise_le b ℓ B_ksk hdecomp
    (castPoly (q := q) s_int) rlk e_rlk hrlk he ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂
  let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_rlk
  let K : ℝ := (t : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)
  have hmul_bd (i : Fin d) :
      |((v₁ * v₂ + (t : ℤ) • e_ks).coeffs i : ℝ)| ≤ (d : ℝ) * B₁ * B₂ + K := by
    have hprod := abs_negacyclicMul_le_real hv₁ hv₂ i
    have hks : |(((t : ℤ) • e_ks).coeffs i : ℝ)| ≤ K := by
      dsimp only [K]
      exact_mod_cast hks_bd i
    have htri : |((v₁ * v₂ + (t : ℤ) • e_ks).coeffs i : ℝ)| ≤
        |((v₁ * v₂).coeffs i : ℝ)| + |(((t : ℤ) • e_ks).coeffs i : ℝ)| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
        abs_add_le ((v₁ * v₂).coeffs i : ℝ) (((t : ℤ) • e_ks).coeffs i : ℝ)
    linarith
  obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ :=
    modSwitch_phase_and_noise_le ht (Nat.pos_of_ne_zero (NeZero.ne q)) hmod s_int hs _ _ hmul_ph
  refine ⟨v', hsw_ph, hsw_cast.trans hmul_mod, fun i => ?_⟩
  have h1 := hsw_bd i
  have h2 := mul_le_mul_of_nonneg_left (hmul_bd i)
    (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  linarith

/-- Inductive phase and noise invariant for leveled BGV circuits. -/
theorem circuit_eval_phase_and_noise_le {d t L ℓ : ℕ}
    (P : LeveledParams d t L) (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (c : Circuit d t L ℓ) :
    ∃ v : Negacyclic ℤ d,
      (c.evalCt P rlk cts).phase (castPoly (q := P.q ℓ) s_int) = castPoly v ∧
      castPoly (q := t) v = c.evalPlain inputs ∧
      ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ c.noiseBound P := by
  have ht_pos : 0 < t := by have := P.ht; omega
  induction c with
  | input idx =>
      obtain ⟨v, hph, hmod, hv⟩ := hfresh idx
      refine ⟨v, hph, hmod, fun i => ?_⟩
      simp only [Circuit.noiseBound]
      exact_mod_cast hv i
  | add c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      refine ⟨v₁ + v₂, by rw [Circuit.evalCt, Ciphertext.phase_add, hph₁, hph₂, map_add],
        by rw [Circuit.evalPlain, map_add, hmod₁, hmod₂], fun i => ?_⟩
      have htri : |((v₁ + v₂).coeffs i : ℝ)| ≤ |(v₁.coeffs i : ℝ)| + |(v₂.coeffs i : ℝ)| := by
        simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
          abs_add_le (v₁.coeffs i : ℝ) (v₂.coeffs i : ℝ)
      simp only [Circuit.noiseBound]
      linarith [hv₁ i, hv₂ i]
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      have hℓ1 : ℓ + 1 ≤ L := hℓ
      let : NeZero (P.q (ℓ + 1)) := ⟨P.q_ne_zero hℓ1⟩
      exact mulModSwitch_phase_and_noise_le ht_pos
        (P.hq_mod ℓ hℓ) (P.hq_decomp (ℓ + 1) hℓ1) s_int hs (rlk (ℓ + 1)) (e_rlk (ℓ + 1))
        (hrlk.1 (ℓ + 1) hℓ1) (hrlk.2 (ℓ + 1) hℓ1) (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts)
        v₁ v₂ (c₁.evalPlain inputs) (c₂.evalPlain inputs) hph₁ hph₂ hmod₁ hmod₂ hv₁ hv₂
  | @modSwitch ℓ hℓ c ih =>
      obtain ⟨v, hph, hmod, hv⟩ := ih
      obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := modSwitch_phase_and_noise_le ht_pos
        (P.hq_pos (ℓ + 1) hℓ) (P.hq_mod ℓ hℓ) s_int hs _ v hph
      refine ⟨v', hsw_ph, hsw_cast.trans hmod, fun i => ?_⟩
      have h1 := hsw_bd i
      have h2 := mul_le_mul_of_nonneg_left (hv i)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      simp only [Circuit.noiseBound]
      linarith

/-- Under `P.SatisfiesChain A B`, every circuit `c` with `c.maxAddFactor ≤ A` satisfies
`c.noiseBound P ≤ c.addFactor * B`. -/
theorem Circuit.noiseBound_le_of_chain {d t L ℓ A : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (hchain : P.SatisfiesChain A B)
    (c : Circuit d t L ℓ) (hA : c.maxAddFactor ≤ A) :
    c.noiseBound P ≤ (c.addFactor : ℝ) * B := by
  obtain ⟨hB, hfresh_le, hchain_mul, hchain_sw⟩ := hchain
  have hlift {k : ℕ} {x : Circuit d t L k} (hx : x.noiseBound P ≤ (x.addFactor : ℝ) * B)
      (hAx : x.maxAddFactor ≤ A) : x.noiseBound P ≤ (A : ℝ) * B :=
    hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (x.addFactor_le_maxAddFactor.trans hAx))
      hB)
  induction c with
  | input _ =>
      simpa only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
  | add c₁ c₂ ih₁ ih₂ =>
      have h1 := ih₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA)
      have h2 := ih₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA)
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_add]
      linarith
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      have hA₁ : c₁.maxAddFactor ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
      have hA₂ : c₂.maxAddFactor ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
      have h1 := hlift (ih₁ hA₁) hA₁
      have h2 := hlift (ih₂ hA₂) hA₂
      have hmul : (d : ℝ) * c₁.noiseBound P * c₂.noiseBound P ≤
          (d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
          (c₂.noiseBound_nonneg P)).trans
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d)
            (mul_nonneg (Nat.cast_nonneg A) hB)))
      set K : ℝ := (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) *
        ((2 ^ P.b (ℓ + 1) - 1 : ℕ) : ℝ) * (P.kskBd : ℝ)
      have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hmul K)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_mul ℓ hℓ
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
      linarith
  | @modSwitch ℓ hℓ c ih =>
      have hAc : c.maxAddFactor ≤ A := le_trans (le_max_right _ _) hA
      have hstep := mul_le_mul_of_nonneg_left (hlift (ih hAc) hAc)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_sw ℓ hℓ
      simp only [Circuit.noiseBound, Circuit.addFactor, Nat.cast_one, one_mul]
      linarith

/-- Conditional `L`-level BGV evaluation correctness under caller-supplied compatible inputs and
relinearization keys, the explicit level-modulus chain inequality `P.SatisfiesChain A B`, additive
fan-in bound `c.maxAddFactor ≤ A`, and bottom-level no-wrap guard `2 * (A * B) < q 0`. -/
theorem leveledEval_correct_of_chain {d t L A : ℕ}
    (P : LeveledParams d t L) {B : ℝ} (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, KeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → Ciphertext d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ))
    (c : Circuit d t L 0) (hA : c.maxAddFactor ≤ A) :
    decrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) = c.evalPlain inputs := by
  let : NeZero (P.q 0) := ⟨P.q_ne_zero (Nat.zero_le L)⟩
  obtain ⟨v, hph, hmod, hv⟩ :=
    circuit_eval_phase_and_noise_le P s_int hs rlk e_rlk hrlk inputs cts hfresh c
  have hnb : c.noiseBound P ≤ (A : ℝ) * B :=
    (c.noiseBound_le_of_chain P hchain hA).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.addFactor_le_maxAddFactor.trans hA)) hchain.1)
  refine decrypt_of_phase (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) v
    (c.evalPlain inputs) hph hmod fun i => ?_
  have hi := hv i
  have hlt : (2 : ℝ) * |(v.coeffs i : ℝ)| < (P.q 0 : ℝ) := by linarith
  exact_mod_cast hlt

end

/-! ## Fixed-Message Confidentiality from Rank-1 Module-LWE and Joint Pseudorandomness -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability
open scoped NNReal

/-! ### `t`-Scaling Bijection and Concrete Fixed-Message Confidentiality Bound -/

/-- Scale an RLWE ciphertext by `t` with the ciphertext scalar action, then shift its body by
`m_q` with the shared `shiftCt`. -/
@[expose] def scaleShiftCt {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Ciphertext d q :=
  shiftCt m_q ((t : ZMod q) • ct)

/-- `scaleShiftCt t m_q` is a bijection on `Ciphertext d q` whenever `Nat.Coprime t q`. -/
@[expose] def scaleShiftCtEquiv {d q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) : Ciphertext d q ≃ Ciphertext d q :=
  ((ctEquivProd d q).trans
    ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).prodCongr
      ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).trans (Equiv.addRight m_q)))).trans
    (ctEquivProd d q).symm

/-- Scale-and-shift on rank-1 `(1 × 1)` Module-LWE pairs. -/
private def scaleShiftSample {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (scaleShiftCt t m_q (pairToCtEquiv d q p))

private theorem uniform_map_smul_mat {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q) :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => (t : ZMod q) • Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv
    ((matPolyEquiv d q).trans (MulAction.toPerm (ZMod.unitOfCoprime t hcop)))

private theorem uniform_map_scaleShiftSample {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (scaleShiftSample t m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (scaleShiftCtEquiv t hcop m_q)).trans (pairToCtEquiv d q).symm)

/-- Fixed-secret BGV encryption law: samples a uniform mask `a` and modular error
`e ← errorLaw`, and applies the shared `Basic.encryptMod` operation. -/
@[expose] noncomputable def encryptLaw {d q t : ℕ} [NeZero q]
    (errorLaw : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return encryptMod t s a e m

/-- When the modular error law is the reduction `intErrorLaw.map castPoly` of an integer error
distribution, `encryptLaw` samples directly via `Basic.encrypt`. -/
theorem encryptLaw_map_castPoly {d q t : ℕ} [NeZero q]
    (intErrorLaw : PMF (Negacyclic ℤ d)) (s : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) :
    encryptLaw (intErrorLaw.map (castPoly (q := q))) s m = do
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return encrypt t s a e m := by
  simp only [encryptLaw, encrypt, pmf_norm]

/-- Distribution of a symmetric BGV ciphertext encrypting `m`, factored through `encryptLaw`. -/
@[expose] noncomputable def ciphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) := do
  let s ← secretLaw
  encryptLaw errorLaw s m

/-- When the modular error law is the reduction of `intErrorLaw`, `ciphertextLaw` samples directly
via `Basic.encrypt`. -/
theorem ciphertextLaw_map_castPoly {d q t : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (intErrorLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw (intErrorLaw.map (castPoly (q := q))) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return encrypt t s a e m := by
  simp only [ciphertextLaw, encryptLaw_map_castPoly]

private theorem encryptLaw_eq_sample_map {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (s : Fin 1 → Fin d → ZMod q)
    (m : Negacyclic (ZMod t) d) :
    encryptLaw (polyLaw errorLaw) (Negacyclic.ofCoeffs (s 0)) m = do
      let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
      let e ← errorLaw
      return scaleShiftCt t (castPoly (centerLiftPoly m))
        (pairToCtEquiv d q (A, ModuleLWE.sample A s e)) := by
  unfold encryptLaw
  simp only [pmf_norm]
  rw [← uniform_map_smul_mat hcop, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [encryptMod, scaleShiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
  refine Ciphertext.ext ?_ ?_ <;>
    simp only [shiftCt, Ciphertext.mask_smul, Ciphertext.body_smul, smul_add, smul_mul_assoc]

/-- Key BGV `t`-scaling reduction identity: when `Nat.Coprime t q`, pushing forward rank-1
`ModuleLWE.sampleLaw` through `(a, b) ↦ (t • a, t • b + m_ℤ)` yields `ciphertextLaw`. -/
theorem ciphertextLaw_eq_moduleLWE_map {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic (ZMod t) d) :
    ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q p)) := by
  unfold ciphertextLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  simpa only [pmf_norm] using encryptLaw_eq_sample_map hcop errorLaw s m

/-- Pushing forward a uniform rank-1 pair under `scaleShiftCt t m_q` yields
`uniformCiphertext d q`. -/
theorem uniform_map_scaleShiftCt {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => scaleShiftCt t m_q (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  rw [uniformCiphertext, ← PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (scaleShiftCtEquiv t hcop m_q)).trans (ctEquivProd d q)),
    PMF.map_comp]
  rfl

/-- Concrete single-ciphertext fixed-message confidentiality bound from rank-1 `ModuleLWE`
comparing encryptions of two preselected messages `m₀, m₁`. -/
theorem fixedMessage_advantage_le {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (scaleShiftCt t (castPoly (centerLiftPoly m₀)) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (scaleShiftCt t (castPoly (centerLiftPoly m₁)) (pairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic (ZMod t) d) :
      (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b)))) := by
    rw [ciphertextLaw_eq_moduleLWE_map hcop]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    exact congrArg secretLaw.bind (funext fun s => PMF.bind_comm _ _ _)
  have hrand (m : Negacyclic (ZMod t) d) :
      (uniformCiphertext d q).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b)))) := by
    rw [← uniform_map_scaleShiftCt hcop (castPoly (centerLiftPoly m)), PMF.bind_map,
      ModuleLWE.randomGame_eq]
    rfl
  refine (Game.advantage_triangle _
    ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct)) _).trans (add_le_add ?_ ?_)
  · rw [hgame m₀, hrand m₀]; rfl
  · rw [Game.advantage_comm, hgame m₁, hrand m₁]; rfl

/-! ### Asymptotic Fixed-Message Confidentiality from Rank-1 `ModuleLWE` -/

section FixedMessageConfidentiality

open Turing.MultiTapeTM

/-- Word-level realization of `scaleShiftCt` on `ModuleLWE.encodeSample (A, b)`. -/
def scaleShiftWord (q t : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let scaledRows := rows.map fun row => row.map fun x => (t * x) % q
  let shiftedB := (List.range p.2.length).map fun idx =>
    (t * p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (encList (encList encNat) scaledRows, shiftedB)

private theorem scaleShiftWord_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    scaleShiftWord q t (coeffResidues (castPoly (q := q) (centerLiftPoly m)))
        (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (scaleShiftSample t (castPoly (centerLiftPoly m)) p) := by
  rcases p with ⟨A, b⟩
  let m_q : Negacyclic (ZMod q) d := castPoly (centerLiftPoly m)
  unfold scaleShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix]
    refine congrArg (encList (encList encNat)) (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hi' : i < 1 * d := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < 1 * d := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn]
    have hA : expandModuleMatrix (scaleShiftSample t m_q (A, b)).1 ⟨i, hi'⟩ ⟨j, hj'⟩ =
        (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ := by
      simp only [expandModuleMatrix, Matrix.of_apply, scaleShiftSample, scaleShiftCt,
        pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨i, hi'⟩).1,
        Fin.eq_zero (finProdFinEquiv.symm ⟨j, hj'⟩).1]
      exact congrFun (congrFun (rotMatrix_smul (t : ZMod q) (A 0 0)) _) _
    rw [hA]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ by simp [Nat.cast_mul])
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coeffResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (scaleShiftSample t m_q (A, b)).2 ⟨c, hc'⟩ =
        (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
          flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, scaleShiftSample,
        scaleShiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ by
        simp [Nat.cast_add, Nat.cast_mul])

/-- `scaleShiftWord` is computable in polynomial time in `(κ, word)`. -/
theorem computableInPolyTime_scaleShiftWord
    {q t : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => scaleShiftWord (q p.1) (t p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  let E := encProd encUnary encBits
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec1.fst'
  have hfstE := ComputableInPolyTime.fst E encUnary
  have hκ := (ComputableInPolyTime.fst encUnary encBits).comp hfstE
  have hidx := ComputableInPolyTime.snd E encUnary
  have htq := (ht.comp (ComputableInPolyTime.fst encUnary encBits)).prod
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
  have hmulMod := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul.comp
      (((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.fst (encProd encNat encNat) encNat)).prod
        (ComputableInPolyTime.snd (encProd encNat encNat) encNat)))
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encProd encNat encNat) encNat))
  have hscaleRow := ComputableInPolyTime.mapWith hmulMod
    (ComputableInPolyTime.fst (encProd encNat encNat) (encList encNat))
    (ComputableInPolyTime.snd (encProd encNat encNat) (encList encNat))
  have hscaledRows := ComputableInPolyTime.mapWith hscaleRow htq hrows
  have hstepB := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp
        ((ht.comp hκ).prod
          (ComputableInPolyTime.listGetDWithInput (hdec1.snd'.comp hfstE) hidx 0)))
      (ComputableInPolyTime.listGetDWithInput (hm.comp hκ) hidx 0))
    (hq.comp hκ)
  have hshiftedB := ComputableInPolyTime.mapWith hstepB (ComputableInPolyTime.id' (encIn := E))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' hdec1.snd'))
  have h := (hscaledRows.encoding_comp.prod hshiftedB).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd encBits (encList encNat)) rfl

/-- Encoded BGV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
@[expose] noncomputable def encodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

private theorem scaleShiftWord_comp_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d) :
    (scaleShiftWord q t (coeffResidues (castPoly (q := q) (centerLiftPoly m))) ∘
        ModuleLWE.encodeSample) =
      (encodeCiphertext ∘ fun p => scaleShiftCt t (castPoly (centerLiftPoly m))
        (pairToCtEquiv d q p)) := funext (scaleShiftWord_encodeSample m)

/-- Pushing forward rank-1 `ModuleLWE.realEnsemble` through `scaleShiftWord` yields BGV
`encodedEnsemble`. -/
theorem realEnsemble_map_scaleShiftWord (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) :
    (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
        (scaleShiftWord (q κ) (t κ)
          (coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))) =
      encodedEnsemble d q t (fun k => polyLaw (secret k)) (fun k => polyLaw (error k)) m κ := by
  rw [ModuleLWE.realEnsemble, encodedEnsemble, ciphertextLaw_eq_moduleLWE_map hcop,
    PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (scaleShiftWord_comp_encodeSample (m κ))

/-- Pushing forward rank-1 `ModuleLWE.uniformEnsemble` through `scaleShiftWord` preserves
uniformity when `Nat.Coprime (t κ) (q κ)`. -/
theorem uniformEnsemble_map_scaleShiftWord (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (scaleShiftWord (q κ) (t κ)
          (coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  let mq : Negacyclic (ZMod (q κ)) (d κ) := castPoly (centerLiftPoly (m κ))
  rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
    show (scaleShiftWord (q κ) (t κ) (coeffResidues mq) ∘ ModuleLWE.encodeSample) =
      (ModuleLWE.encodeSample ∘ scaleShiftSample (t κ) mq) from
      funext fun p => scaleShiftWord_encodeSample (m κ) p,
    ← PMF.map_comp, uniform_map_scaleShiftSample hcop mq]

/-- Asymptotic single-ciphertext fixed-message confidentiality of BGV from rank-1
`DecisionModuleLWEWith`: using `Nat.Coprime (t κ) (q κ)` to scale
`(a, a * s + e) ↦ (t • a, (t • a) * s + t • e + m)` in polynomial time, BGV encryptions of any two
preselected poly-time computable plaintext families `m₀, m₁` are
`ComputationallyIndistinguishable`. -/
theorem fixedMessage_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))
        encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    let mc : ℕ → List ℕ := fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ)))
    have hsw := computableInPolyTime_scaleShiftWord hq ht (hm : ComputableInPolyTime mc _ _)
    have hmap := hlwe.encoded.map (f := fun κ => scaleShiftWord (q κ) (t κ) (mc κ)) hsw
    have hL : (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
        (scaleShiftWord (q κ) (t κ) (mc κ))) =
        encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m :=
      funext fun κ => realEnsemble_map_scaleShiftWord d q t secret error m κ (hcop κ)
    have hR : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (scaleShiftWord (q κ) (t κ) (mc κ))) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q :=
      funext fun κ => uniformEnsemble_map_scaleShiftWord d q t m κ (hcop κ)
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Asymptotic single-ciphertext fixed-message confidentiality of BGV from rank-1
`DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem fixedMessage_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  fixedMessage_of_moduleLWEWith d q t _ _ m₀ m₁ hcop hq ht hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Evaluation-Key Joint Pseudorandomness and Fixed-Message Confidentiality -/

/-- Pair of BGV relinearization (`s^2 → s`) and substitution (`τ_k(s) → s`, Galois when
`Nat.Coprime k d`) key-switching keys. -/
@[ext]
structure EvalKeyPair (d q ℓ : ℕ) where
  /-- Relinearization key switching `s^2 → s`. -/
  rlk : KeySwitchKey d q ℓ
  /-- Substitution key switching `τ_k(s) → s` (a Galois key when `Nat.Coprime k d`). -/
  autk : KeySwitchKey d q ℓ

instance {d q ℓ : ℕ} [NeZero q] : Fintype (EvalKeyPair d q ℓ) :=
  Fintype.ofEquiv
    ((Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) ×
      (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d))
    { toFun := fun p =>
        ⟨⟨fun j => ⟨(p.1 j).1, (p.1 j).2⟩⟩, ⟨fun j => ⟨(p.2 j).1, (p.2 j).2⟩⟩⟩
      invFun := fun evk =>
        (fun j => ((evk.rlk.entries j).mask, (evk.rlk.entries j).body),
         fun j => ((evk.autk.entries j).mask, (evk.autk.entries j).body))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance {d q ℓ : ℕ} : Nonempty (EvalKeyPair d q ℓ) :=
  ⟨⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩⟩

/-- Joint distribution of BGV relinearization (`s^2 → s`) and substitution (`τ_k(s) → s`, Galois
when `Nat.Coprime k d`) evaluation keys paired with a BGV encryption of `m` sampled via
`encryptLaw` under the same secret `s`. -/
@[expose] noncomputable def withEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b k : ℕ)
    (hk : Odd k) (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (EvalKeyPair d q ℓ × Ciphertext d q) := do
  let s ← secretLaw
  let rlk ← kskLaw ℓ b (errorLaw.map ((t : ZMod q) • ·)) s (s ^ 2)
  let autk ← kskLaw ℓ b (errorLaw.map ((t : ZMod q) • ·)) s (galoisAutomorph k hk s)
  let ct ← encryptLaw errorLaw s m
  return (⟨rlk, autk⟩, ct)

/-- When the modular error law is the reduction of `intErrorLaw`, the ciphertext component of
`withEvalKeysLaw` is sampled directly via `Basic.encrypt`. -/
theorem withEvalKeysLaw_map_castPoly {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b k : ℕ)
    (hk : Odd k) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (intErrorLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) :
    withEvalKeysLaw ℓ b k hk secretLaw (intErrorLaw.map (castPoly (q := q))) m = do
      let s ← secretLaw
      let rlk ← kskLaw ℓ b ((intErrorLaw.map (castPoly (q := q))).map ((t : ZMod q) • ·)) s
        (s ^ 2)
      let autk ← kskLaw ℓ b ((intErrorLaw.map (castPoly (q := q))).map ((t : ZMod q) • ·)) s
        (galoisAutomorph k hk s)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return (⟨rlk, autk⟩, encrypt t s a e m) := by
  simp only [withEvalKeysLaw, encryptLaw_map_castPoly, pmf_norm]

/-- Hybrid joint distribution where `(rlk, autk)` are independent uniform evaluation keys. -/
@[expose] noncomputable def withUniformEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (EvalKeyPair d q ℓ × Ciphertext d q) := do
  let evk ← PMF.uniformOfFintype (EvalKeyPair d q ℓ)
  let ct ← ciphertextLaw secretLaw errorLaw m
  return (evk, ct)

/-- Four-hop concrete fixed-message confidentiality bound with BGV relinearization and substitution
evaluation keys: separates evaluation-key decoupling from rank-1 `ModuleLWE` advantage (hiding
preselected `m₀, m₁` via `Nat.Coprime t q`). -/
theorem evalKey_fixedMessage_advantage_le {d q t ℓ : ℕ} [NeZero q]
    (hcop : Nat.Coprime t q) (b k : ℕ) (hk : Odd k)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : EvalKeyPair d q ℓ × Ciphertext d q → ProbComp Bool) :
    let evalD (p : PMF (EvalKeyPair d q ℓ × Ciphertext d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (withEvalKeysLaw ℓ b k hk (polyLaw secretLaw) (polyLaw errorLaw) m)
    let unifG m := evalD (withUniformEvalKeysLaw ℓ (polyLaw secretLaw) (polyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let evk ← ProbComp.uniform (EvalKeyPair d q ℓ)
      D (evk, scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := polyLaw secretLaw
  let errP := polyLaw errorLaw
  let evalD (p : PMF (EvalKeyPair d q ℓ × Ciphertext d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : Ciphertext d q) : ProbComp Bool := do
    let evk ← ProbComp.uniform (EvalKeyPair d q ℓ)
    D (evk, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (withUniformEvalKeysLaw ℓ secP errP m) =
        (ciphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, withUniformEvalKeysLaw, D_unif, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  have hmid := fixedMessage_advantage_le hcop secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  refine ((Game.advantage_triangle _ (evalD (withUniformEvalKeysLaw ℓ secP errP m₀)) _).trans
    (add_le_add le_rfl
      ((Game.advantage_triangle _ (evalD (withUniformEvalKeysLaw ℓ secP errP m₁)) _).trans
        (add_le_add hmid (Game.advantage_comm _ _).le)))).trans_eq (by ac_rfl)

/-- Canonical encoding of `(evk, sampleWord)`. -/
@[expose] def encodeEvalAndSample {d q ℓ : ℕ} (evk : EvalKeyPair d q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd (encProd encBits encBits) encBits ((encodeKSK evk.rlk, encodeKSK evk.autk), sampleWord)

/-- Real circular-security ensemble: `(rlk(s), autk(s))` paired with rank-1 `(a, a * s + e)`. -/
@[expose] noncomputable def circularRealEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ
  let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← kskLaw (ℓ κ) (b κ) ((polyLaw (error κ)).map ((t κ : ZMod (q κ)) • ·)) sP (sP ^ 2)
  let autk ← kskLaw (ℓ κ) (b κ) ((polyLaw (error κ)).map ((t κ : ZMod (q κ)) • ·)) sP
    (galoisAutomorph (k κ) (hk κ) sP)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeEvalAndSample ⟨rlk, autk⟩ (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal circular-security ensemble: uniform `(rlk, autk)` paired with uniform `(a, u)`. -/
@[expose] noncomputable def circularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let evk ← PMF.uniformOfFintype (EvalKeyPair (d κ) (q κ) (ℓ κ))
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeEvalAndSample evk (ModuleLWE.encodeSample p)

/-- Explicit BGV circular-security assumption for single-key relinearization (`s^2 → s`) and
substitution (`τ_k(s) → s`, a Galois key when `Nat.Coprime k d`) evaluation keys paired with a
rank-1 Module-LWE sample.

This assumption is novel to this library. It requires *joint* pseudorandomness of the encoded
pair `(rlk, autk)` (both `t`-scaled key-switching keys encrypting functions of `s` under `s`)
together with a rank-1 sample `(a, a * s + e)` against uniform strict-PPT word distinguishers,
including for odd non-invertible substitutions (for example `k = d = 3`, where `τ_3` sends `X`
to `X ^ 3 = -1` and is not injective on `Negacyclic R 3`). This development establishes no
comparison between premises at different indices. Unlike `Encryption.CircularSecure` (bitwise
self-encryption under a generic PKE), the payload here fixes a quadratic key-switching key and a
ring-substitution key. By analogy with practical BGV schemes, relinearization keys and rotation
keys for invertible substitutions play this role when the joint indistinguishability of the
published evaluation keys and ciphertexts is stated as a separate assumption; fresh masks and
errors by themselves give no guarantee about the correlated payload. The checked implication
proved here keeps the Module-LWE sample and discards the keys to recover rank-1
`DecisionModuleLWEWith` (`CircularSecure.decisionModuleLWEWith`), while the converse is not known
to follow from `DecisionModuleLWEWith` alone. -/
@[expose] def CircularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (circularRealEnsemble d q t b ℓ k hk secret error)
    (circularIdealEnsemble d q ℓ)

/-- Word-level projection discarding `(rlk, autk)` from an encoded `(evk, sampleWord)` pair. -/
def evalKeySampleProj (word : List Bool) : List Bool :=
  ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word).2

/-- `evalKeySampleProj` is computable in polynomial time in `(κ, word)`. -/
theorem computableInPolyTime_evalKeySampleProj :
    ComputableInPolyTime (fun p : ℕ × List Bool => evalKeySampleProj p.2)
      (encProd encUnary encBits) encBits :=
  ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)).snd'

/-- Projecting `circularRealEnsemble` through `evalKeySampleProj` yields rank-1
`ModuleLWE.realEnsemble`. -/
theorem circularRealEnsemble_map_evalKeySampleProj (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ)) (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) :
    (circularRealEnsemble d q t b ℓ k hk secret error κ).map evalKeySampleProj =
      ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ := by
  unfold circularRealEnsemble ModuleLWE.realEnsemble ModuleLWE.sampleLaw
  simp only [evalKeySampleProj, encodeEvalAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]

/-- Projecting `circularIdealEnsemble` through `evalKeySampleProj` yields rank-1
`ModuleLWE.uniformEnsemble`. -/
theorem circularIdealEnsemble_map_evalKeySampleProj (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) :
    (circularIdealEnsemble d q ℓ κ).map evalKeySampleProj =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  unfold circularIdealEnsemble ModuleLWE.uniformEnsemble
  simp only [evalKeySampleProj, encodeEvalAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]
  rfl

/-- Projecting out the sample component from `CircularSecure` yields rank-1
`DecisionModuleLWEWith`. -/
theorem CircularSecure.decisionModuleLWEWith {d q t b ℓ k : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {hk : ∀ κ, Odd (k κ)}
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hcirc : CircularSecure d q t b ℓ k hk secret error) :
    DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error := by
  rw [decisionModuleLWEWith_iff_encoded]
  have hmap := hcirc.map (f := fun _ => evalKeySampleProj) computableInPolyTime_evalKeySampleProj
  rwa [show (fun κ => (circularRealEnsemble d q t b ℓ k hk secret error κ).map evalKeySampleProj) =
        ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error from
      funext (circularRealEnsemble_map_evalKeySampleProj d q t b ℓ k hk secret error),
    show (fun κ => (circularIdealEnsemble d q ℓ κ).map evalKeySampleProj) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q from
      funext (circularIdealEnsemble_map_evalKeySampleProj d q ℓ)] at hmap

/-- Encoded joint ensemble of BGV evaluation keys `(rlk, autk)` and encryption of `m`. -/
@[expose] noncomputable def evalKeyEncodedEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (withEvalKeysLaw (ℓ κ) (b κ) (k κ) (hk κ) (polyLaw (secret κ))
    (polyLaw (error κ)) (m κ)).map fun x => encodeEvalAndSample x.1 (encodeCiphertext x.2)

/-- Word-level reduction map transforming `(evk, sampleWord)` into `(evk, ct(m))` via
`scaleShiftWord`. -/
def evalKeyScaleShiftWord (q t : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let pair := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word
  encProd (encProd encBits encBits) encBits (pair.1, scaleShiftWord q t mCoeffs pair.2)

private theorem evalKeyScaleShiftWord_encodeEvalAndSample {d q t ℓ : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d) (evk : EvalKeyPair d q ℓ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    evalKeyScaleShiftWord q t (coeffResidues (castPoly (q := q) (centerLiftPoly m)))
        (encodeEvalAndSample evk (ModuleLWE.encodeSample p)) =
      encodeEvalAndSample evk (ModuleLWE.encodeSample
        (scaleShiftSample t (castPoly (centerLiftPoly m)) p)) := by
  simp only [evalKeyScaleShiftWord, encodeEvalAndSample, Decoder.decode_enc,
    scaleShiftWord_encodeSample]

/-- `evalKeyScaleShiftWord` is computable in polynomial time in `(κ, word)`. -/
theorem computableInPolyTime_evalKeyScaleShiftWord
    {q t : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => evalKeyScaleShiftWord (q p.1) (t p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  have hpair :=
    (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)
  have hsc := computableInPolyTime_scaleShiftWord hq ht hm
  have h := (hpair.fst'.prod (hsc.comp ((ComputableInPolyTime.fst encUnary encBits).prod
    hpair.snd'))).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd (encProd encBits encBits) encBits) rfl

/-- Pushing forward `circularRealEnsemble` through `evalKeyScaleShiftWord` yields
`evalKeyEncodedEnsemble`. -/
theorem circularRealEnsemble_map_evalKeyScaleShiftWord (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) :
    (circularRealEnsemble d q t b ℓ k hk secret error κ).map
        (evalKeyScaleShiftWord (q κ) (t κ)
          (coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))) =
      evalKeyEncodedEnsemble d q t b ℓ k hk secret error m κ := by
  unfold circularRealEnsemble evalKeyEncodedEnsemble withEvalKeysLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk =>
    congrArg (PMF.bind _) (funext fun autk => ?_)))
  rw [encryptLaw_eq_sample_map hcop (error κ) s (m κ)]
  simp only [pmf_norm, evalKeyScaleShiftWord_encodeEvalAndSample]
  rfl

/-- Pushing forward `circularIdealEnsemble` through `evalKeyScaleShiftWord` preserves uniformity
when `Nat.Coprime (t κ) (q κ)`. -/
theorem circularIdealEnsemble_map_evalKeyScaleShiftWord (d q t ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) :
    (circularIdealEnsemble d q ℓ κ).map
        (evalKeyScaleShiftWord (q κ) (t κ)
          (coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))) =
      circularIdealEnsemble d q ℓ κ := by
  unfold circularIdealEnsemble
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun evk => ?_)
  conv_rhs =>
    rw [← uniform_map_scaleShiftSample hcop (castPoly (centerLiftPoly (m κ))), PMF.bind_map]
  dsimp only [Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun p =>
    congrArg PMF.pure (evalKeyScaleShiftWord_encodeEvalAndSample (m κ) evk p))

/-- Fixed-message confidentiality step with BGV relinearization and substitution keys (Galois
keys when `Nat.Coprime k d`): under the novel joint pseudorandomness assumption `CircularSecure` and
`Nat.Coprime (t κ) (q κ)`, the joint encoded distributions of `(rlk, autk, ct(m₀))` and
`(rlk, autk, ct(m₁))` for two preselected poly-time computable message families `m₀, m₁`
(independent of the sampled evaluation keys) are `ComputationallyIndistinguishable`. -/
theorem evalKey_fixedMessage_of_circularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hcirc : CircularSecure d q t b ℓ k hk secret error) :
    ComputationallyIndistinguishable (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀)
      (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))
        encUnary (encList encNat)) :
      ComputationallyIndistinguishable (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m)
        (circularIdealEnsemble d q ℓ) := by
    let mc : ℕ → List ℕ := fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ)))
    have hsw := computableInPolyTime_evalKeyScaleShiftWord hq ht
      (hm : ComputableInPolyTime mc _ _)
    have hmap := hcirc.map (f := fun κ => evalKeyScaleShiftWord (q κ) (t κ) (mc κ)) hsw
    rwa [show (fun κ => (circularRealEnsemble d q t b ℓ k hk secret error κ).map
        (evalKeyScaleShiftWord (q κ) (t κ) (mc κ))) = _ from
          funext fun κ => circularRealEnsemble_map_evalKeyScaleShiftWord
            d q t b ℓ k hk secret error m κ (hcop κ),
      show (fun κ => (circularIdealEnsemble d q ℓ κ).map
        (evalKeyScaleShiftWord (q κ) (t κ) (mc κ))) = _ from
          funext fun κ => circularIdealEnsemble_map_evalKeyScaleShiftWord
            d q t ℓ m κ (hcop κ)] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end FixedMessageConfidentiality

end

end Cslib.Crypto.RLWE.BGV
