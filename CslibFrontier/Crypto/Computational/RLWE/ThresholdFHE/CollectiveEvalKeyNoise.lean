/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Decoding-Error Games and Sub-Gaussian Tails for Collective BGV Evaluation Keys

Probabilistic decoding-error bounds, independent sub-Gaussian specializations, and exact `= 1`
modular wrap-around noise-overflow sharpness for BGV (`η = t`) collective evaluation-key
generation on top of `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective` and
`CslibFrontier.Crypto.Computational.RLWE.BGV.Basic` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014]):

1. **1-round collective Galois automorphism key generation (`RTG`) and BGV substitution/rotation**:
   `collectiveAutBgvDecodeErrorGame` samples additive `ZMod q` secret shares `s`, a common mask
   `a_ksk`, per-party key errors `e_ksk`, and a fresh BGV encryption `ct` of `m` under `∑ i, s i`;
   builds `autk := collectiveAutKey a_ksk ...`; and checks whether
   `BGV.decrypt t (∑ i, s i) (automorphKeySwitch b ℓ k hk autk ct)` disagrees with
   `galoisAutomorph k hk m`. `succProbability_collectiveAutBgvDecodeErrorGame_le` bounds failure by
   `(if n = 0 ∨ ℓ = 0 then 0 else δ_e) + δ_v`,
   `succProbability_collectiveAutBgvDecodeErrorGame_le_of_subgaussian` specializes to independent
   sub-Gaussian coefficients (background: [Hoeffding1963], [Vershynin2018]), and
   `succProbability_collectiveAutBgvDecodeErrorGame_shift_eq_one` proves exact `= 1` failure at the
   true substituted plaintext when `v_in` is shifted by `⌊q / t⌋ • 1` and `¬ t ∣ q`.
2. **2-round collective relinearization key generation (`RKG`) and BGV multiplication**:
   `collectiveRkgBgvMulDecodeErrorGame` samples integer secret shares `s`, a public key `pk` for
   `castPoly (∑ i, s i)` with uniform mask `a_pk` and error `e_pk`, the six `Fin n → Fin ℓ` RKG
   randomness/error families `(u, e₀, e₁, r, e₂, e₃)`, and two fresh BGV encryptions `ct₁, ct₂` of
   `m₁, m₂`; builds the 2-round relinearization key `rlk` via `rkgRound1Share` / `rkgRound2Share`;
   and checks whether `BGV.decrypt t (castPoly (∑ i, s i)) (mulRelin b ℓ rlk ct₁ ct₂)` disagrees
   with `m₁ * m₂`. `succProbability_collectiveRkgBgvMulDecodeErrorGame_le` bounds failure by
   `(if n = 0 ∨ ℓ = 0 then 0 else δ_s + δ_pk + δ_r + δ_e₃) +
   (if n = 0 ∨ ℓ = 0 ∨ B_s = 0 then 0 else δ_u + δ_e₀ + δ_e₁ + δ_e₂) + δ₁ + δ₂`,
   `succProbability_collectiveRkgBgvMulDecodeErrorGame_le_of_subgaussian` gives the exponential
   sub-Gaussian bound, and `succProbability_collectiveRkgBgvMulDecodeErrorGame_shift_eq_one` proves
   exact `= 1` failure at the true product `m₁ * m₂` under the `⌊q / t⌋ • 1` shift on `v₁` when
   `(q : ZMod t) • m₂ ≠ 0`.

## Scope

* **Boundary regimes (`n = 0`, `ℓ = 0`, and `B_s = 0`)**: at `n = 0` the summed secret and `RKG`
  aggregated key vanish (`rkgNoiseBound 0 ... = 0`), while each `collectiveAutKey` entry is
  `⟨a_ksk j, 0⟩` (only its body and its phase under the zero secret vanish). Consequently both
  `RLWE.automorphKeySwitch` and `mulRelin` preserve the zero-secret phase unconditionally without
  `polyDecomp`, so the gadget bound `hq` is guarded by `n ≠ 0 → q ≤ 2 ^ (ℓ * b)` on all six
  theorems (`hq` remains essential at `n ≠ 0, ℓ = 0`). At `ℓ = 0` the gadget index `Fin 0` is empty
  (`IsKSK` is vacuous). All key-generation tail, sub-Gaussian, and support hypotheses carry
  `n ≠ 0 ∧ ℓ ≠ 0 →` guards; on `RKG`, the four hypotheses and tails for `(u, e₀, e₁, e₂)` are
  additionally guarded by `n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →` (dropped via `if n = 0 ∨ ℓ = 0 ∨ B_s = 0 then
  0`), since `B_s = 0` forces `s i = 0` and kills Round 1 and `e₂ * S` in `isKSK_rkg_phase`
  (leaving only `hs, hepk, hr, he₃`). For `RTG`, `sLaw` ranges over arbitrary
  `Fin n → Negacyclic (ZMod q) d` with no norm hypothesis.
* **Substitution vs. invertible rotation**: `collectiveAutBgvDecodeErrorGame` takes only
  `hk : Odd k`, defining the odd Galois substitution endomorphism `X ↦ X ^ k`; the three `RTG`
  theorems additionally require `hcop : Nat.Coprime k d` (matching
  `BGV.automorphKeySwitch_correct`), under which `X ↦ X ^ k` is an invertible automorphism/rotation
  (automatic whenever `d` is a power of two, as at `d = 2, k = 3` in the witnesses).
* **Modulus and zero-proxy conventions**: all six theorems derive `NeZero q` internally from the
  strict decryption budget `hdec`. `succProbability_collectiveAutBgvDecodeErrorGame_shift_eq_one`
  also derives `NeZero t` internally from `hdec` (since `t = 0` yields `q % 0 = q` and `2 * q < q`)
  and keeps essential `[NeZero d]`; the other five theorems keep essential `[NeZero t]` (at `t = 0`
  their `hdec` is satisfiable with `q = 1` or `q = 3` while `BGV.decrypt 0` reduces modulo `0`).
  Sub-Gaussian parameters `σ_* : ℝ≥0` take no positivity guard; at `σ = 0`, Lean's division by `0`
  yields `exp 0 = 1`, giving the trivial tail `2` per coordinate. Sharp zero-tail behavior at
  `σ = 0` follows from `ProbabilityTheory.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero`.
* **Relation to sibling modules**: covers probabilistic BGV (`η = t`) evaluation-key generation
  (`RTG` and `RKG`) using `RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
  `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`, `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`,
  `ThresholdFHE.toOuterMeasure_bind_tail_le`, `BGV.phase_encrypt_add_shift`, and
  `BGV.sub_natSmul_ne_self_of_not_dvd` directly. 1-round `DKG`/`PCKS`/`CKS` decoding-error games
  (`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveNoise`), BFV/CKKS (`η = 1`)
  variants, computational Ring-LWE security, malicious-party proofs, and adaptive corruption are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveAutBgvDecodeErrorGame`: probabilistic BGV odd Galois
  substitution decoding-error game using a 1-round collective automorphism key (`RTG`).
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRkgBgvMulDecodeErrorGame`: probabilistic BGV
  multiplication-and-relinearization decoding-error game using a 2-round collective relinearization
  key (`RKG`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectiveAutBgvDecodeErrorGame_le`: two-source
  tail union bound for `RTG` + `RLWE.automorphKeySwitch`.
* `ThresholdFHE.succProbability_collectiveAutBgvDecodeErrorGame_le_of_subgaussian`:
  exponential sub-Gaussian specialization for `RTG`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectiveAutBgvDecodeErrorGame_shift_eq_one`:
  exact `= 1` failure probability under a `⌊q / t⌋ • 1` input-noise shift at the true rotation.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectiveRkgBgvMulDecodeErrorGame_le`: ten-source
  tail union bound for `RKG` + `mulRelin`.
* `ThresholdFHE.succProbability_collectiveRkgBgvMulDecodeErrorGame_le_of_subgaussian`:
  exponential sub-Gaussian specialization for `RKG`.
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_collectiveRkgBgvMulDecodeErrorGame_shift_eq_one`:
  exact `= 1` failure probability under a `⌊q / t⌋ • 1` shift on the first input at the true
  product.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT 2012,
  LNCS 7237, Springer, 2012, pp. 483–501.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology --
  CRYPTO 2018, LNCS 10991, Springer, 2018, pp. 565–596.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic Cslib.Probability
open scoped NNReal ENNReal

/-! ### Shared Private Helpers -/

private theorem abs_one_coeffs_le {d : ℕ} (i : Fin d) :
    |(1 : Negacyclic ℤ d).coeffs i| ≤ 1 := by
  rw [Negacyclic.coeffs_one]
  split_ifs <;> simp

private theorem outerMeasure_shift_le_zero {d B : ℕ} (μ : PMF (Negacyclic ℤ d))
    (shift : Negacyclic ℤ d) (h : ∀ e ∈ μ.support, ∀ r, |e.coeffs r| ≤ (B : ℤ)) :
    (μ.map fun e => e + shift).toOuterMeasure {e | ¬ ∀ r, |(e - shift).coeffs r| ≤ (B : ℤ)} ≤
      (0 : ℝ≥0) := by
  rw [PMF.toOuterMeasure_map_apply, ENNReal.coe_zero]
  simpa only [Set.preimage_ofPred_eq, add_sub_cancel_right] using
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support μ
      fun _ hx => not_not.mpr (h _ hx)).le

/-! ### 1. 1-Round Collective Automorphism Key Generation (`RTG`) -/

/-- Probabilistic BGV odd Galois substitution decoding-error game with a 1-round collective
automorphism key: samples `ZMod q` secret shares `s`, common mask `a_ksk`, key errors `e_ksk`, and
a fresh BGV encryption `ct` of `m` under `∑ i, s i`; builds `autk` via `collectiveAutKey`; and
checks whether decrypting `RLWE.automorphKeySwitch b ℓ k hk autk ct` disagrees with
`galoisAutomorph k hk m`. -/
@[expose] noncomputable def collectiveAutBgvDecodeErrorGame {d t q ℓ n : ℕ} [NeZero q]
    (b k : ℕ) (hk : Odd k)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (vLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game := do
  let s ← sLaw
  let a_ksk ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e_ksk ← kskErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v_in ← vLaw
  let autk := collectiveAutKey a_ksk fun i =>
    collectiveAutKeyShare t b k hk a_ksk (s i) fun j => castPoly (e_ksk i j)
  let ct := BGV.encrypt t (∑ i, s i) a_in v_in m
  pure (decide (BGV.decrypt t (∑ i, s i) (automorphKeySwitch b ℓ k hk autk ct) ≠
    galoisAutomorph k hk m))

private theorem toOuterMeasure_collectiveAutGame_le {d t q ℓ n B_e B_v : ℕ} [NeZero q]
    (b k : ℕ) (hk : Odd k) (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) (vLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) (shift : Negacyclic ℤ d) (δ_e δ_v : ℝ≥0) (ev : Set Bool)
    (he_ksk : n ≠ 0 ∧ ℓ ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e : ℤ)} ≤ δ_e)
    (hv : vLaw.toOuterMeasure {e | ¬ ∀ r, |(e - shift).coeffs r| ≤ (B_v : ℤ)} ≤ δ_v)
    (hgood : ∀ (s : Fin n → Negacyclic (ZMod q) d) (a_ksk : Fin ℓ → Negacyclic (ZMod q) d)
        (e_ksk : Fin n → Fin ℓ → Negacyclic ℤ d) (a_in : Negacyclic (ZMod q) d)
        (v_in : Negacyclic ℤ d),
      (∀ i j r, |(e_ksk i j).coeffs r| ≤ (B_e : ℤ)) →
      (∀ r, |(v_in - shift).coeffs r| ≤ (B_v : ℤ)) →
      let autk := collectiveAutKey a_ksk fun i =>
        collectiveAutKeyShare t b k hk a_ksk (s i) fun j => castPoly (e_ksk i j)
      let ct := BGV.encrypt t (∑ i, s i) a_in v_in m
      decide (BGV.decrypt t (∑ i, s i) (automorphKeySwitch b ℓ k hk autk ct) ≠
        galoisAutomorph k hk m) ∉ ev) :
    (collectiveAutBgvDecodeErrorGame b k hk sLaw kskErrLaw vLaw m).toOuterMeasure ev ≤
      (((if n = 0 ∨ ℓ = 0 then 0 else δ_e) + δ_v : ℝ≥0) : ℝ≥0∞) := by
  have hstep (s : Fin n → Negacyclic (ZMod q) d) (a_ksk : Fin ℓ → Negacyclic (ZMod q) d)
      (e_ksk : Fin n → Fin ℓ → Negacyclic ℤ d)
      (he : ∀ i j r, |(e_ksk i j).coeffs r| ≤ (B_e : ℤ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
        vLaw.bind fun v_in =>
          (pure (decide (BGV.decrypt t (∑ i, s i) (automorphKeySwitch b ℓ k hk
            (collectiveAutKey a_ksk fun i =>
              collectiveAutKeyShare t b k hk a_ksk (s i) fun j => castPoly (e_ksk i j))
            (BGV.encrypt t (∑ i, s i) a_in v_in m)) ≠ galoisAutomorph k hk m)) :
            PMF Bool)).toOuterMeasure ev ≤ (δ_v : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (toOuterMeasure_bind_tail_le vLaw _ (fun e => ∀ r, |(e - shift).coeffs r| ≤ (B_v : ℤ))
        ev hv fun v_in hv_in => ?_).trans_eq (by rw [add_zero])
    change (PMF.pure _).toOuterMeasure ev ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (hgood s a_ksk e_ksk a_in v_in he hv_in)]
  simp only [collectiveAutBgvDecodeErrorGame]
  refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => ?_
  by_cases h0 : n = 0 ∨ ℓ = 0
  · rw [ite_eq_left h0, zero_add]
    refine PMF.toOuterMeasure_bind_le kskErrLaw _ _ fun e_ksk =>
      hstep s a_ksk e_ksk fun i j => ?_
    rcases h0 with rfl | rfl
    · exact i.elim0
    · exact j.elim0
  · rw [ite_eq_right h0]
    exact toOuterMeasure_bind_tail_le kskErrLaw _
      (fun e => ∀ i j r, |(e i j).coeffs r| ≤ (B_e : ℤ)) ev (he_ksk (not_or.mp h0))
      fun e_ksk he => hstep s a_ksk e_ksk he

private theorem decrypt_collectiveAut_eq {d t q ℓ n B_e B : ℕ} [NeZero q]
    (b k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) d) (a_ksk : Fin ℓ → Negacyclic (ZMod q) d)
    (e_ksk : Fin n → Fin ℓ → Negacyclic ℤ d)
    (he : ∀ i j r, |(e_ksk i j).coeffs r| ≤ (B_e : ℤ))
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m' : Negacyclic (ZMod t) d)
    (hph : ct.phase (∑ i, s i) = castPoly v) (hmod : castPoly (q := t) v = m')
    (hbd : ∀ r, |v.coeffs r| ≤ (B : ℤ))
    (hdec : 2 * (B + t * ℓ * d * (2 ^ b - 1) * (n * B_e)) < q) :
    let autk := collectiveAutKey a_ksk fun i =>
      collectiveAutKeyShare t b k hk a_ksk (s i) fun j => castPoly (e_ksk i j)
    BGV.decrypt t (∑ i, s i) (automorphKeySwitch b ℓ k hk autk ct) =
      galoisAutomorph k hk m' := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hph ⊢
    refine BGV.decrypt_of_phase 0 _ (galoisAutomorph k hk v) (galoisAutomorph k hk m') ?_
      (by rw [mapPoly_galoisAutomorph, hmod]) fun r => ?_
    · have hbody : ct.body = castPoly v := by
        simpa only [Ciphertext.phase, mul_zero, sub_zero] using hph
      simp only [automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.phase, Ciphertext.mapAut,
        collectiveAutKey, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
        sub_zero, hbody, mapPoly_galoisAutomorph]
    · have hv := abs_galoisAutomorph_le hk hcop hbd r
      omega
  · obtain ⟨haut, he_bd⟩ := isKSK_collectiveAutKey t b k hk a_ksk s e_ksk _ (fun _ => rfl) he
    exact BGV.automorphKeySwitch_correct (t := t) b ℓ (n * B_e) B (hq hn) k hk hcop (∑ i, s i) _ _
      haut (fun j r => by simpa only [Nat.cast_mul] using he_bd j r) ct v m' hph hmod hbd hdec

/-- Two-source tail union bound for 1-round collective automorphism key generation (`RTG`) composed
with `RLWE.automorphKeySwitch`. At `n = 0` or `ℓ = 0`, `he_ksk` is vacuous and `δ_e` is not
charged; `hq` is guarded by `n ≠ 0 →`; `sLaw` ranges over arbitrary `ZMod q` secret shares with no
norm bound. -/
theorem succProbability_collectiveAutBgvDecodeErrorGame_le {d t q ℓ n B_e B_v : ℕ} [NeZero t]
    (b k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (vLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hdec : 2 * ((t / 2 + t * B_v) + t * ℓ * d * (2 ^ b - 1) * (n * B_e)) < q)
    (δ_e δ_v : ℝ≥0)
    (he_ksk : n ≠ 0 ∧ ℓ ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e : ℤ)} ≤ δ_e)
    (hv : vLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_v : ℤ)} ≤ δ_v) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveAutBgvDecodeErrorGame b k hk sLaw kskErrLaw vLaw m).succProbability ≤
      (if n = 0 ∨ ℓ = 0 then 0 else δ_e) + δ_v := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_collectiveAutGame_le b k hk sLaw kskErrLaw vLaw m 0 δ_e δ_v {true} he_ksk
      (by simpa only [sub_zero] using hv) fun s a_ksk e_ksk a_in v_in he hv_in => ?_
  have hOK := decrypt_collectiveAut_eq (t := t) (B_e := B_e) (B := t / 2 + t * B_v) b k hk hcop hq
    s a_ksk e_ksk he (BGV.encrypt t (∑ i, s i) a_in v_in m) (centerLiftPoly m + (t : ℤ) • v_in) m
    (BGV.phase_encrypt t _ a_in v_in m)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m (by simpa only [sub_zero] using hv_in)) hdec
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, ne_eq, not_not, hOK]

/-- Independent sub-Gaussian tail specialization of
`succProbability_collectiveAutBgvDecodeErrorGame_le` via
`RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` and `RLWE.toOuterMeasure_polyOfCoeffLaw_le`. -/
theorem succProbability_collectiveAutBgvDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_e B_v : ℕ} [NeZero t]
    {Ω_e Ω_v : Type*}
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    (b k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (μ_e : (Fin n × Fin ℓ) × Fin d → PMF Ω_e) (val_e : Ω_e → ℤ) (σ_e : ℝ≥0)
    (μ_v : Fin d → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (hsub_e : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e p).toMeasure)
    (hsub_v : ∀ r, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v r).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hdec : 2 * ((t / 2 + t * B_v) + t * ℓ * d * (2 ^ b - 1) * (n * B_e)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveAutBgvDecodeErrorGame b k hk sLaw
      ((Probability.PMF.pi μ_e).map fun ω i j => Negacyclic.ofCoeffs fun r => val_e (ω ((i, j), r)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun r => val_v (ω r))
      m).succProbability ≤
      (if n = 0 ∨ ℓ = 0 then 0 else
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) :=
  succProbability_collectiveAutBgvDecodeErrorGame_le b k hk hcop hq sLaw _ _ m hdec _ _
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le (ι := Fin n) (κ := Fin ℓ) μ_e val_e σ_e B_e
          (hsub_e hne))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)

/-- Exact `= 1` modular wrap-around noise-overflow sharpness for `RTG`: when `[NeZero d]` and
`¬ t ∣ q`, shifting `vLaw` by `e_shift = ⌊q / t⌋ • 1` causes every supported execution to decrypt
to `galoisAutomorph k hk m - (q : ZMod t) • 1 ≠ galoisAutomorph k hk m`. Derives `NeZero t` and
`NeZero q` internally from `hdec`. -/
theorem succProbability_collectiveAutBgvDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_e B_v : ℕ} [NeZero d]
    (b k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (htq : ¬ t ∣ q)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (vLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (he_supp : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ kskErrLaw.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_e : ℤ))
    (hv_supp : ∀ e ∈ vLaw.support, ∀ r, |e.coeffs r| ≤ (B_v : ℤ))
    (hdec : 2 * ((t / 2 + t * B_v + q % t) + t * ℓ * d * (2 ^ b - 1) * (n * B_e)) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveAutBgvDecodeErrorGame b k hk sLaw kskErrLaw
      (vLaw.map fun e => e + ((q / t : ℕ) : ℤ) • 1) m).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have : NeZero t := ⟨by
    rintro rfl
    simp only [Nat.zero_div, zero_mul, add_zero, zero_add, Nat.mod_zero] at hdec
    omega⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_collectiveAutGame_le b k hk sLaw kskErrLaw _ m (((q / t : ℕ) : ℤ) • 1) 0 0
      {false}
      (fun hne => (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support kskErrLaw
        fun _ hx => not_not.mpr (he_supp hne _ hx)).le)
      (outerMeasure_shift_le_zero vLaw _ hv_supp)
      fun s a_ksk e_ksk a_in v_in he hv_in => ?_).trans (by simp)
  obtain ⟨hph_s, hmod_s, hbd_s⟩ := BGV.phase_encrypt_add_shift (q := q) (∑ i, s i) a_in
    (v_in - ((q / t : ℕ) : ℤ) • 1) 1 hv_in abs_one_coeffs_le m
  have hOK := decrypt_collectiveAut_eq (t := t) (B_e := B_e) (B := t / 2 + t * B_v + q % t) b k hk
    hcop hq s a_ksk e_ksk he (BGV.encrypt t (∑ i, s i) a_in v_in m) _ (m - (q : ZMod t) • 1)
    (by simpa only [sub_add_cancel] using hph_s)
    (by simpa only [map_one] using hmod_s) hbd_s hdec
  have hne : galoisAutomorph k hk (m - (q : ZMod t) • 1) ≠ galoisAutomorph k hk m := by
    have hq1 : (q : ZMod t) • (1 : Negacyclic (ZMod t) d) = ((q : ℕ) : Negacyclic (ZMod t) d) := by
      simp only [Algebra.smul_def, map_natCast, mul_one]
    rw [map_sub, hq1, map_natCast, ← hq1]
    exact BGV.sub_natSmul_ne_self_of_not_dvd _ 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) htq
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hOK, hne,
    not_false_eq_true]

/-! ### 2. 2-Round Collective Relinearization Key Generation (`RKG`) -/

/-- Probabilistic BGV multiplication decoding-error game with a 2-round collective relinearization
key: samples integer secret shares `s`, public key `pk` for `castPoly (∑ i, s i)`, the six RKG
randomness/error families `(u, e₀, e₁, r, e₂, e₃)`, and two fresh BGV encryptions `ct₁, ct₂` of
`m₁, m₂`; builds `rlk` via `rkgRound1Share` and `rkgRound2Share`; and checks whether decrypting
`mulRelin b ℓ rlk ct₁ ct₂` disagrees with `m₁ * m₂`. -/
@[expose] noncomputable def collectiveRkgBgvMulDecodeErrorGame {d t q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d))
    (ePkLaw : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law rLaw e₂Law e₃Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (v₁Law v₂Law : PMF (Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) : Game := do
  let s ← sLaw
  let a_pk ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e_pk ← ePkLaw
  let u ← uLaw
  let e₀ ← e₀Law
  let e₁ ← e₁Law
  let r ← rLaw
  let e₂ ← e₂Law
  let e₃ ← e₃Law
  let a₁ ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v₁ ← v₁Law
  let a₂ ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let v₂ ← v₂Law
  let S : Negacyclic (ZMod q) d := castPoly (∑ i, s i)
  let pk := PublicKey.keyGenDet t S a_pk (castPoly e_pk)
  let r1 := sumKeySwitchKeys fun i =>
    rkgRound1Share t b pk (castPoly (s i))
      (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
  let rlk := sumKeySwitchKeys fun i =>
    rkgRound2Share t pk r1 (castPoly (s i))
      (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
  let ct₁ := BGV.encrypt t S a₁ v₁ m₁
  let ct₂ := BGV.encrypt t S a₂ v₂ m₂
  pure (decide (BGV.decrypt t S (mulRelin b ℓ rlk ct₁ ct₂) ≠ m₁ * m₂))

/-- Helper predicate for a valid `t`-scaled relinearization key matching `rkgNoiseBound`. -/
private def IsGoodRkg {d t q ℓ n : ℕ} (b B_s B_pk B_u B_e1 B_r B_e2 : ℕ)
    (s : Fin n → Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ) : Prop :=
  (n = 0 → ∀ j, (rlk.entries j).body = 0) ∧
  ∃ err : Fin ℓ → Negacyclic ℤ d,
    IsKSK b (castPoly (∑ i, s i)) (castPoly (∑ i, s i) ^ 2) rlk (fun j => (t : ℤ) • err j) ∧
    ∀ j k, |(err j).coeffs k| ≤ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2 : ℤ)

private theorem isGoodRkg_of_zero {d t q ℓ n : ℕ} (b B_s B_pk B_u B_e1 B_r B_e2 : ℕ)
    (h0 : n = 0 ∨ ℓ = 0) (s : Fin n → Negacyclic ℤ d) (a_pk : Negacyclic (ZMod q) d)
    (e_pk : Negacyclic ℤ d) (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d) :
    let pk := PublicKey.keyGenDet t (castPoly (∑ i, s i)) a_pk (castPoly e_pk)
    let r1 := sumKeySwitchKeys fun i =>
      rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i =>
      rkgRound2Share t pk r1 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    IsGoodRkg (t := t) b B_s B_pk B_u B_e1 B_r B_e2 s rlk := by
  refine ⟨fun hn j => by
    subst hn
    simp [sumKeySwitchKeys], ?_⟩
  rcases h0 with rfl | rfl
  · exact ⟨0, fun j => by simp [sumKeySwitchKeys, Ciphertext.phase], fun _ _ => by simp⟩
  · exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩

private theorem isGoodRkg_of_zero_secret {d t q ℓ n B_pk B_u B_e1 B_r B_e2 : ℕ} (b : ℕ)
    (a_pk : Negacyclic (ZMod q) d) (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (u e₀ e₁ r e₂ e₃ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hs : ∀ i k, |(s i).coeffs k| ≤ ((0 : ℕ) : ℤ))
    (hepk : ∀ k, |e_pk.coeffs k| ≤ (B_pk : ℤ))
    (hr : ∀ i j k, |(r i j).coeffs k| ≤ (B_r : ℤ))
    (he₃ : ∀ i j k, |(e₃ i j).coeffs k| ≤ (B_e2 : ℤ)) :
    let pk := PublicKey.keyGenDet t (castPoly (∑ i, s i)) a_pk (castPoly e_pk)
    let r1 := sumKeySwitchKeys fun i =>
      rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (u i j)) (fun j => castPoly (e₀ i j)) (fun j => castPoly (e₁ i j))
    let rlk := sumKeySwitchKeys fun i =>
      rkgRound2Share t pk r1 (castPoly (s i))
        (fun j => castPoly (r i j)) (fun j => castPoly (e₂ i j)) (fun j => castPoly (e₃ i j))
    IsGoodRkg (t := t) b 0 B_pk B_u B_e1 B_r B_e2 s rlk := by
  have hS : ∑ i : Fin n, s i = 0 := Finset.sum_eq_zero fun i _ =>
    Negacyclic.ext (funext fun k => by simpa [Negacyclic.coeffs_zero] using hs i k)
  refine ⟨fun hn j => by
    subst hn
    simp [sumKeySwitchKeys],
    fun j => ∑ i : Fin n, (e_pk * r i j + e₃ i j - 0 * 0),
    by simpa only [hS, zero_mul, mul_zero, zero_add] using
      isKSK_rkg_phase t b _ a_pk s e_pk u e₀ e₁ r e₂ e₃ rfl, fun j k => by
    rw [Negacyclic.coeffs_sum, Finset.sum_apply]
    simpa [rkgNoiseBound, Nat.cast_mul] using (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun (i : Fin n) _ =>
        PublicKey.abs_pkNoise_le (B_s := n * 0) (B_e' := B_e2) (s := 0) (e₀ := 0)
          (by simp) hepk (hr i j) (by simp) (he₃ i j) k)⟩

private theorem toOuterMeasure_opt_mat_tail_le {d n ℓ B : ℕ} {β : Type*} (B_s : ℕ)
    (μ : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (cont : (Fin n → Fin ℓ → Negacyclic ℤ d) → PMF β) (ev : Set β) {δ err : ℝ≥0}
    (hμ : B_s ≠ 0 → μ.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B : ℤ)} ≤ δ)
    (hc : ∀ e, (B_s ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ (B : ℤ)) →
      (cont e).toOuterMeasure ev ≤ err) :
    (μ.bind cont).toOuterMeasure ev ≤ (((if B_s = 0 then 0 else δ) + err : ℝ≥0) : ℝ≥0∞) := by
  by_cases hbs : B_s = 0
  · rw [ite_eq_left hbs, zero_add]
    exact PMF.toOuterMeasure_bind_le μ cont _ fun e => hc e fun h => absurd hbs h
  · rw [ite_eq_right hbs]
    exact toOuterMeasure_bind_tail_le μ cont _ ev (hμ hbs) fun e he => hc e fun _ => he

private theorem toOuterMeasure_collectiveRkgGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B₁ B₂ : ℕ} [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (ePkLaw : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law rLaw e₂Law e₃Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (v₁Law v₂Law : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (shift₁ : Negacyclic ℤ d) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ₁ δ₂ : ℝ≥0) (ev : Set Bool)
    (hs : n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : n ≠ 0 ∧ ℓ ≠ 0 →
      ePkLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      uLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₀Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₁Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : n ≠ 0 ∧ ℓ ≠ 0 →
      rLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₂Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : n ≠ 0 ∧ ℓ ≠ 0 →
      e₃Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hv₁ : v₁Law.toOuterMeasure {e | ¬ ∀ r, |(e - shift₁).coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : v₂Law.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hgood : ∀ (s : Fin n → Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
        (a₁ a₂ : Negacyclic (ZMod q) d) (v₁ v₂ : Negacyclic ℤ d),
      IsGoodRkg (t := t) b B_s B_pk B_u B_e1 B_r B_e2 s rlk →
      (∀ r, |(v₁ - shift₁).coeffs r| ≤ (B₁ : ℤ)) → (∀ r, |v₂.coeffs r| ≤ (B₂ : ℤ)) →
      let S : Negacyclic (ZMod q) d := castPoly (∑ i, s i)
      decide (BGV.decrypt t S
        (mulRelin b ℓ rlk (BGV.encrypt t S a₁ v₁ m₁) (BGV.encrypt t S a₂ v₂ m₂)) ≠
        m₁ * m₂) ∉ ev) :
    (collectiveRkgBgvMulDecodeErrorGame (q := q) b sLaw ePkLaw uLaw e₀Law e₁Law rLaw e₂Law e₃Law
      v₁Law v₂Law m₁ m₂).toOuterMeasure ev ≤
      (((if n = 0 ∨ ℓ = 0 then 0 else δ_s + δ_pk + δ_r + δ_e₃) +
          (if n = 0 ∨ ℓ = 0 ∨ B_s = 0 then 0 else δ_u + δ_e₀ + δ_e₁ + δ_e₂) +
          δ₁ + δ₂ : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s : Fin n → Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
      (hrlk : IsGoodRkg (t := t) b B_s B_pk B_u B_e1 B_r B_e2 s rlk) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
        v₁Law.bind fun v₁ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
            v₂Law.bind fun v₂ =>
              (pure (decide (BGV.decrypt t (castPoly (∑ i, s i))
                (mulRelin b ℓ rlk (BGV.encrypt t (castPoly (∑ i, s i)) a₁ v₁ m₁)
                  (BGV.encrypt t (castPoly (∑ i, s i)) a₂ v₂ m₂)) ≠ m₁ * m₂)) :
                PMF Bool)).toOuterMeasure ev ≤ ((δ₁ + δ₂ : ℝ≥0) : ℝ≥0∞) :=
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      toOuterMeasure_bind_tail_le v₁Law _ (fun e => ∀ r, |(e - shift₁).coeffs r| ≤ (B₁ : ℤ))
        ev hv₁ fun v₁ hv₁' =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
          (toOuterMeasure_bind_tail_le v₂Law _ (fun e => ∀ r, |e.coeffs r| ≤ (B₂ : ℤ))
            ev hv₂ fun v₂ hv₂' => by
            change (PMF.pure _).toOuterMeasure ev ≤ 0
            rw [PMF.toOuterMeasure_pure_apply,
              ite_eq_right (hgood s rlk a₁ a₂ v₁ v₂ hrlk hv₁' hv₂')]).trans_eq (by rw [add_zero])
  simp only [collectiveRkgBgvMulDecodeErrorGame]
  by_cases h0 : n = 0 ∨ ℓ = 0
  · rw [ite_eq_left h0, ite_eq_left (by rcases h0 with rfl | rfl <;> simp), zero_add, zero_add]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun s => PMF.toOuterMeasure_bind_le _ _ _ fun a_pk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_pk => PMF.toOuterMeasure_bind_le _ _ _ fun u =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₀ => PMF.toOuterMeasure_bind_le _ _ _ fun e₁ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun r => PMF.toOuterMeasure_bind_le _ _ _ fun e₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e₃ =>
        hinner s _ (isGoodRkg_of_zero b B_s B_pk B_u B_e1 B_r B_e2 h0 s a_pk e_pk u e₀ e₁ r e₂ e₃)
  · have hne := not_or.mp h0
    refine (toOuterMeasure_bind_tail_le sLaw _ _ ev (hs hne) fun s hs' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_pk =>
      toOuterMeasure_bind_tail_le ePkLaw _ _ ev (hepk hne) fun e_pk hepk' =>
      toOuterMeasure_opt_mat_tail_le B_s uLaw _ ev (fun hb => hu ⟨hne.1, hne.2, hb⟩) fun u hu' =>
      toOuterMeasure_opt_mat_tail_le B_s e₀Law _ ev (fun hb => he₀ ⟨hne.1, hne.2, hb⟩)
        fun e₀ he₀' =>
      toOuterMeasure_opt_mat_tail_le B_s e₁Law _ ev (fun hb => he₁ ⟨hne.1, hne.2, hb⟩)
        fun e₁ he₁' =>
      toOuterMeasure_bind_tail_le rLaw _ _ ev (hr hne) fun r hr' =>
      toOuterMeasure_opt_mat_tail_le B_s e₂Law _ ev (fun hb => he₂ ⟨hne.1, hne.2, hb⟩)
        fun e₂ he₂' =>
      toOuterMeasure_bind_tail_le e₃Law _ _ ev (he₃ hne) fun e₃ he₃' =>
        hinner s _ (by
          rcases eq_or_ne B_s 0 with rfl | hb
          · exact isGoodRkg_of_zero_secret b a_pk s e_pk u e₀ e₁ r e₂ e₃ hs' hepk' hr' he₃'
          · exact ⟨fun hn => absurd hn hne.1, isKSK_rkg t b _ a_pk s e_pk u e₀ e₁ r e₂ e₃ rfl hs'
              hepk' (hu' hb) (he₀' hb) (he₁' hb) hr' (he₂' hb) he₃'⟩)).trans_eq ?_
    congr 1
    by_cases hb : B_s = 0 <;> simp only [hne.1, hne.2, hb, or_self, or_true, ↓reduceIte,
      add_zero, zero_add] <;> ac_rfl

private theorem decrypt_mulRelin_eq {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B₁ B₂ : ℕ} [NeZero q]
    (b : ℕ) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (s : Fin n → Negacyclic ℤ d)
    (rlk : KeySwitchKey d q ℓ) (hrlk : IsGoodRkg (t := t) b B_s B_pk B_u B_e1 B_r B_e2 s rlk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁' m₂' : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase (castPoly (∑ i, s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (castPoly (∑ i, s i)) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁') (hm₂ : castPoly (q := t) v₂ = m₂')
    (hb₁ : ∀ r, |v₁.coeffs r| ≤ (B₁ : ℤ)) (hb₂ : ∀ r, |v₂.coeffs r| ≤ (B₂ : ℤ))
    (hdec : 2 * (d * B₁ * B₂ +
      t * ℓ * d * (2 ^ b - 1) * rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) < q) :
    BGV.decrypt t (castPoly (∑ i, s i)) (mulRelin b ℓ rlk ct₁ ct₂) = m₁' * m₂' := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hbody : ∀ j, (rlk.entries j).body = 0 := hrlk.1 rfl
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at hph₁ hph₂ ⊢
    refine BGV.decrypt_of_phase 0 _ (v₁ * v₂) (m₁' * m₂') ?_
      (by rw [map_mul, hm₁, hm₂]) fun r => ?_
    · have hb₁' : ct₁.body = castPoly v₁ := by
        simpa only [Ciphertext.phase, mul_zero, sub_zero] using hph₁
      have hb₂' : ct₂.body = castPoly v₂ := by
        simpa only [Ciphertext.phase, mul_zero, sub_zero] using hph₂
      simp only [mulRelin, relin, tensorMul, keySwitch, keySwitchWith, Ciphertext.phase,
        Ciphertext.body_sub, hbody, mul_zero, Finset.sum_const_zero, sub_zero, hb₁', hb₂', map_mul]
    · have hmul : |(v₁ * v₂).coeffs r| ≤ ((d * B₁ * B₂ : ℕ) : ℤ) := by
        simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le hb₁ hb₂ r
      omega
  · obtain ⟨err, hksk, herr⟩ := hrlk.2
    exact BGV.mul_correct (t := t) b ℓ (rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) B₁ B₂
      (hq hn) (castPoly (∑ i, s i)) rlk err hksk herr ct₁ ct₂ v₁ v₂ m₁' m₂' hph₁ hph₂ hm₁ hm₂ hb₁
      hb₂ hdec

/-- Ten-source tail union bound for 2-round collective relinearization key generation (`RKG`)
composed with `BGV.mul_correct`. At `n = 0` or `ℓ = 0`, all eight key-generation hypotheses are
vacuous and only `δ₁ + δ₂` is charged; at `B_s = 0`, `(u, e₀, e₁, e₂)` are additionally dropped;
`hq` is guarded by `n ≠ 0 →`. -/
theorem succProbability_collectiveRkgBgvMulDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B₁ B₂ : ℕ} [NeZero t]
    (b : ℕ) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (ePkLaw : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law rLaw e₂Law e₃Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (v₁Law v₂Law : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hdec : 2 * (d * (t / 2 + t * B₁) * (t / 2 + t * B₂) +
      t * ℓ * d * (2 ^ b - 1) * rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ₁ δ₂ : ℝ≥0)
    (hs : n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : n ≠ 0 ∧ ℓ ≠ 0 →
      ePkLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      uLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₀Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₁Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : n ≠ 0 ∧ ℓ ≠ 0 →
      rLaw.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      e₂Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : n ≠ 0 ∧ ℓ ≠ 0 →
      e₃Law.toOuterMeasure {e | ¬ ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hv₁ : v₁Law.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : v₂Law.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B₂ : ℤ)} ≤ δ₂) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveRkgBgvMulDecodeErrorGame (q := q) b sLaw ePkLaw uLaw e₀Law e₁Law rLaw e₂Law e₃Law
      v₁Law v₂Law m₁ m₂).succProbability ≤
      (if n = 0 ∨ ℓ = 0 then 0 else δ_s + δ_pk + δ_r + δ_e₃) +
        (if n = 0 ∨ ℓ = 0 ∨ B_s = 0 then 0 else δ_u + δ_e₀ + δ_e₁ + δ_e₂) + δ₁ + δ₂ := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_collectiveRkgGame_le b sLaw ePkLaw uLaw e₀Law e₁Law rLaw e₂Law e₃Law v₁Law v₂Law
      m₁ m₂ 0 δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ₁ δ₂ {true} hs hepk hu he₀ he₁ hr he₂ he₃
      (by simpa only [sub_zero] using hv₁) hv₂
      fun s rlk a₁ a₂ v₁ v₂ hrlk hv₁' hv₂' => ?_
  have hOK := decrypt_mulRelin_eq (t := t) (B₁ := t / 2 + t * B₁) (B₂ := t / 2 + t * B₂) b hq s rlk
    hrlk (BGV.encrypt t (castPoly (∑ i, s i)) a₁ v₁ m₁)
    (BGV.encrypt t (castPoly (∑ i, s i)) a₂ v₂ m₂)
    (centerLiftPoly m₁ + (t : ℤ) • v₁) (centerLiftPoly m₂ + (t : ℤ) • v₂) m₁ m₂
    (BGV.phase_encrypt t _ a₁ v₁ m₁) (BGV.phase_encrypt t _ a₂ v₂ m₂)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m₁ (by simpa only [sub_zero] using hv₁'))
    (BGV.abs_encrypt_phase_le m₂ hv₂') hdec
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, ne_eq, not_not, hOK]

/-- Independent sub-Gaussian tail specialization of
`succProbability_collectiveRkgBgvMulDecodeErrorGame_le` via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
`RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`, and
`RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`. -/
theorem succProbability_collectiveRkgBgvMulDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B₁ B₂ : ℕ} [NeZero t]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω₁ Ω₂ : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (b : ℕ) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ₁ : Fin d → PMF Ω₁) (val₁ : Ω₁ → ℤ) (σ₁ : ℝ≥0)
    (μ₂ : Fin d → PMF Ω₂) (val₂ : Ω₂ → ℤ) (σ₂ : ℝ≥0)
    (hsub_s : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk r).toMeasure)
    (hsub_u : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub₁ : ∀ r, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ r).toMeasure)
    (hsub₂ : ∀ r, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ r).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hdec : 2 * (d * (t / 2 + t * B₁) * (t / 2 + t * B₂) +
      t * ℓ * d * (2 ^ b - 1) * rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveRkgBgvMulDecodeErrorGame (q := q) b
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun r => val_s (ω (i, r)))
      ((Probability.PMF.pi μ_pk).map fun ω => Negacyclic.ofCoeffs fun r => val_pk (ω r))
      ((Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun r => val_u (ω ((i, j), r)))
      ((Probability.PMF.pi μ_e₀).map fun ω i j =>
        Negacyclic.ofCoeffs fun r => val_e₀ (ω ((i, j), r)))
      ((Probability.PMF.pi μ_e₁).map fun ω i j =>
        Negacyclic.ofCoeffs fun r => val_e₁ (ω ((i, j), r)))
      ((Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun r => val_r (ω ((i, j), r)))
      ((Probability.PMF.pi μ_e₂).map fun ω i j =>
        Negacyclic.ofCoeffs fun r => val_e₂ (ω ((i, j), r)))
      ((Probability.PMF.pi μ_e₃).map fun ω i j =>
        Negacyclic.ofCoeffs fun r => val_e₃ (ω ((i, j), r)))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun r => val₁ (ω r))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun r => val₂ (ω r))
      m₁ m₂).succProbability ≤
      (if n = 0 ∨ ℓ = 0 then 0 else
        Real.toNNReal (((n * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))) +
      (if n = 0 ∨ ℓ = 0 ∨ B_s = 0 then 0 else
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
        Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) :=
  succProbability_collectiveRkgBgvMulDecodeErrorGame_le b hq _ _ _ _ _ _ _ _ _ _ m₁ m₂ hdec
    _ _ _ _ _ _ _ _ _ _
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := Fin n) μ_s val_s σ_s B_s (hsub_s hne))
    (fun hne => toOuterMeasure_polyOfCoeffLaw_le μ_pk val_pk σ_pk B_pk (hsub_pk hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_u val_u σ_u B_u (hsub_u hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_e₀ val_e₀ σ_e₀ B_e1 (hsub_e₀ hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_e₁ val_e₁ σ_e₁ B_e1 (hsub_e₁ hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_r val_r σ_r B_r (hsub_r hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_e₂ val_e₂ σ_e₂ B_e2 (hsub_e₂ hne))
    (fun hne => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_e₃ val_e₃ σ_e₃ B_e2 (hsub_e₃ hne))
    (toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)

/-- Exact `= 1` modular wrap-around noise-overflow sharpness for `RKG`: when
`(q : ZMod t) • m₂ ≠ 0`, shifting `v₁Law` by `e_shift = ⌊q / t⌋ • 1` causes every supported
execution to decrypt to `(m₁ - (q : ZMod t) • 1) * m₂ = m₁ * m₂ - (q : ZMod t) • m₂ ≠ m₁ * m₂`. -/
theorem succProbability_collectiveRkgBgvMulDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B₁ B₂ : ℕ} [NeZero t]
    (b : ℕ) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (ePkLaw : PMF (Negacyclic ℤ d))
    (uLaw e₀Law e₁Law rLaw e₂Law e₃Law : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (v₁Law v₂Law : PMF (Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hm₂ : (q : ZMod t) • m₂ ≠ 0)
    (hs_supp : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ s ∈ sLaw.support, ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (hepk_supp : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ ePkLaw.support, ∀ r, |e.coeffs r| ≤ (B_pk : ℤ))
    (hu_supp : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ uLaw.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_u : ℤ))
    (he₀_supp : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ e₀Law.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ))
    (he₁_supp : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ e₁Law.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_e1 : ℤ))
    (hr_supp : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rLaw.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_r : ℤ))
    (he₂_supp : n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ e₂Law.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ))
    (he₃_supp : n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ e₃Law.support, ∀ i j r, |(e i j).coeffs r| ≤ (B_e2 : ℤ))
    (hv₁_supp : ∀ e ∈ v₁Law.support, ∀ r, |e.coeffs r| ≤ (B₁ : ℤ))
    (hv₂_supp : ∀ e ∈ v₂Law.support, ∀ r, |e.coeffs r| ≤ (B₂ : ℤ))
    (hdec : 2 * (d * (t / 2 + t * B₁ + q % t) * (t / 2 + t * B₂) +
      t * ℓ * d * (2 ^ b - 1) * rkgNoiseBound n d B_s B_pk B_u B_e1 B_r B_e2) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (collectiveRkgBgvMulDecodeErrorGame (q := q) b sLaw ePkLaw uLaw e₀Law e₁Law rLaw e₂Law e₃Law
      (v₁Law.map fun e => e + ((q / t : ℕ) : ℤ) • 1) v₂Law m₁ m₂).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hzero {α : Type} (μ : PMF α) {P : α → Prop}
      (h : ∀ x ∈ μ.support, P x) : μ.toOuterMeasure {x | ¬ P x} ≤ (0 : ℝ≥0) :=
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support μ fun _ hx => not_not.mpr (h _ hx)).le
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_collectiveRkgGame_le b sLaw ePkLaw uLaw e₀Law e₁Law rLaw e₂Law e₃Law _ v₂Law
      m₁ m₂ (((q / t : ℕ) : ℤ) • 1) 0 0 0 0 0 0 0 0 0 0 {false}
      (fun hne => hzero sLaw (hs_supp hne)) (fun hne => hzero ePkLaw (hepk_supp hne))
      (fun hne => hzero uLaw (hu_supp hne)) (fun hne => hzero e₀Law (he₀_supp hne))
      (fun hne => hzero e₁Law (he₁_supp hne)) (fun hne => hzero rLaw (hr_supp hne))
      (fun hne => hzero e₂Law (he₂_supp hne)) (fun hne => hzero e₃Law (he₃_supp hne))
      (outerMeasure_shift_le_zero v₁Law _ hv₁_supp) (hzero v₂Law hv₂_supp)
      fun s rlk a₁ a₂ v₁ v₂ hrlk hv₁' hv₂' => ?_).trans (by simp)
  obtain ⟨hph_s, hmod_s, hbd_s⟩ := BGV.phase_encrypt_add_shift (q := q) (castPoly (∑ i, s i)) a₁
    (v₁ - ((q / t : ℕ) : ℤ) • 1) 1 hv₁' abs_one_coeffs_le m₁
  have hOK := decrypt_mulRelin_eq (t := t) (B₁ := t / 2 + t * B₁ + q % t) (B₂ := t / 2 + t * B₂) b
    hq s rlk hrlk (BGV.encrypt t (castPoly (∑ i, s i)) a₁ v₁ m₁)
    (BGV.encrypt t (castPoly (∑ i, s i)) a₂ v₂ m₂)
    _ (centerLiftPoly m₂ + (t : ℤ) • v₂) (m₁ - (q : ZMod t) • 1) m₂
    (by simpa only [sub_add_cancel] using hph_s)
    (BGV.phase_encrypt t _ a₂ v₂ m₂) (by simpa only [map_one] using hmod_s)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    hbd_s (BGV.abs_encrypt_phase_le m₂ hv₂') hdec
  have hne : (m₁ - (q : ZMod t) • 1) * m₂ ≠ m₁ * m₂ := by
    rwa [sub_mul, smul_mul_assoc, one_mul, ne_eq, sub_eq_self]
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hOK, hne,
    not_false_eq_true]

/-! ### 3. Joint-Satisfiability and Noise-Overflow Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem abs_witCoin_le_one (x : Bool) : |witCoin x| ≤ (1 : ℤ) := by
  cases x <;> decide

private theorem exp_neg_18_le :
    Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
  rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -18 by norm_num, Real.exp_neg, one_div]
  have hpow : (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 18
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  exact inv_anti₀ (by norm_num) (by linarith)

private theorem odd_three : Odd 3 := ⟨1, rfl⟩

private def witM₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]

private def witM₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]

private theorem wit_smul_m₂_ne : ((4194304 : ℕ) : ZMod 3) • witM₂ ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 0) h
  simp only [witM₂, Negacyclic.coeffs_smul, Pi.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, mul_one, Negacyclic.coeffs_zero, Pi.zero_apply] at hc
  exact absurd hc (by decide)

-- Witness 1 (`RTG`, `< 1`): `n = 2`, `d = 2`, `t = 3`, `k = 3`, `b = 1`, `ℓ = 16`, `q = 2 ^ 16`
-- (`3 ∤ 65536`), uniform `ZMod q` secret shares, and fair `±1` coin sub-Gaussian errors (`σ = 1`,
-- `B = 5`): tail sum is at most `132 / 10000 < 1`.
private example :
    (collectiveAutBgvDecodeErrorGame 1 3 odd_three
      (PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 65536) 2))
      ((Probability.PMF.pi fun _ : (Fin 2 × Fin 16) × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i j => Negacyclic.ofCoeffs fun r => witCoin (ω ((i, j), r)))
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r))
      witM₂).succProbability < 1 := by
  refine lt_of_le_of_lt (succProbability_collectiveAutBgvDecodeErrorGame_le_of_subgaussian
    (B_e := 5) (B_v := 5) 1 3 odd_three (by norm_num) (fun _ => by norm_num) _
    _ witCoin 1 _ witCoin 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) witM₂ (by norm_num)) ?_
  have he := exp_neg_18_le
  rw [← NNReal.coe_lt_coe]
  push_cast at he ⊢
  simp only [or_self, ↓reduceIte]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  linarith

-- Witness 2 (`RTG`, `= 1`): same parameters with `B = 1` and randomized fair `±1` coin errors;
-- shifting `v_in` by `⌊65536 / 3⌋ • 1` yields exact failure probability `1` at the true rotation.
private example :
    (collectiveAutBgvDecodeErrorGame 1 3 odd_three
      (PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 65536) 2))
      ((Probability.PMF.pi fun _ : (Fin 2 × Fin 16) × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i j => Negacyclic.ofCoeffs fun r => witCoin (ω ((i, j), r)))
      (((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)).map
        fun e => e + ((65536 / 3 : ℕ) : ℤ) • 1)
      witM₂).succProbability = 1 :=
  succProbability_collectiveAutBgvDecodeErrorGame_shift_eq_one (B_e := 1) (B_v := 1) 1 3 odd_three
    (by norm_num) (fun _ => by norm_num) (by norm_num) _ _ _ witM₂
    (fun _ _ he i j r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using
        abs_witCoin_le_one (ω ((i, j), r)))
    (fun _ he r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω r))
    (by norm_num)

-- Witness 3 (`RKG`, `< 1`): `n = 2`, `d = 2`, `t = 3`, `b = 1`, `ℓ = 22`, `q = 2 ^ 22 = 4194304`
-- (`3 ∤ 4194304`), randomized fair `±1` coin sub-Gaussian secret and error laws (`σ = 1`, `B = 5`):
-- tail sum is at most `1076 / 10000 < 1`.
private example :
    let coinPoly := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let coinVec := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun r => witCoin (ω (i, r))
    let coinMat :=
      (Probability.PMF.pi fun _ : (Fin 2 × Fin 22) × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i j => Negacyclic.ofCoeffs fun r => witCoin (ω ((i, j), r))
    (collectiveRkgBgvMulDecodeErrorGame (q := 4194304) 1 coinVec coinPoly coinMat coinMat coinMat
      coinMat coinMat coinMat coinPoly coinPoly witM₁ witM₂).succProbability < 1 := by
  have hsub : ∀ {ι : Type}, ∀ _p : ι, HasSubgaussianMGF (fun x : Bool => (witCoin x : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  refine lt_of_le_of_lt (succProbability_collectiveRkgBgvMulDecodeErrorGame_le_of_subgaussian
    (q := 4194304) (B_s := 5) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5)
    (B₁ := 5) (B₂ := 5) 1 (fun _ => by norm_num)
    _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1 _ witCoin 1
    _ witCoin 1 _ witCoin 1
    (fun _ => hsub) (fun _ => hsub) (fun _ => hsub) (fun _ => hsub) (fun _ => hsub)
    (fun _ => hsub) (fun _ => hsub) (fun _ => hsub) hsub hsub witM₁ witM₂
    (by norm_num [rkgNoiseBound, PublicKey.pkNoiseBound])) ?_
  have he := exp_neg_18_le
  have hrw (c : ℝ) (hc : 0 ≤ c) :
      ((Real.toNNReal (c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))))) : ℝ) =
        c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) :=
    Real.coe_toNNReal _ (by positivity)
  rw [← NNReal.coe_lt_coe]
  push_cast at he hrw ⊢
  simp only [or_self, ↓reduceIte, NNReal.coe_add]
  rw [hrw 4 (by norm_num), hrw 2 (by norm_num), hrw 88 (by norm_num)]
  norm_num at he ⊢
  linarith

-- Witness 4 (`RKG`, `= 1`): same parameters with `B = 1` and randomized fair `±1` coin laws;
-- shifting `v₁` by `⌊4194304 / 3⌋ • 1` yields exact failure probability `1` at the true product.
private example :
    let coinPoly := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let coinVec := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω i => Negacyclic.ofCoeffs fun r => witCoin (ω (i, r))
    let coinMat :=
      (Probability.PMF.pi fun _ : (Fin 2 × Fin 22) × Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i j => Negacyclic.ofCoeffs fun r => witCoin (ω ((i, j), r))
    (collectiveRkgBgvMulDecodeErrorGame (q := 4194304) 1 coinVec coinPoly coinMat coinMat coinMat
      coinMat coinMat coinMat (coinPoly.map fun e => e + ((4194304 / 3 : ℕ) : ℤ) • 1) coinPoly
      witM₁ witM₂).succProbability = 1 := by
  have hp : ∀ e ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)).support,
      ∀ r, |e.coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω r)
  have hm : ∀ e ∈ ((Probability.PMF.pi fun _ : (Fin 2 × Fin 22) × Fin 2 =>
      PMF.uniformOfFintype Bool).map
      fun ω i j => Negacyclic.ofCoeffs fun r => witCoin (ω ((i, j), r))).support,
      ∀ i j r, |(e i j).coeffs r| ≤ ((1 : ℕ) : ℤ) := fun _ he i j r => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω ((i, j), r))
  exact succProbability_collectiveRkgBgvMulDecodeErrorGame_shift_eq_one (q := 4194304)
    (B_s := 1) (B_pk := 1) (B_u := 1) (B_e1 := 1) (B_r := 1) (B_e2 := 1) (B₁ := 1) (B₂ := 1)
    1 (fun _ => by norm_num) _ _ _ _ _ _ _ _ _ _ witM₁ witM₂ wit_smul_m₂_ne
    (fun _ _ he i r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_witCoin_le_one (ω (i, r)))
    (fun _ => hp) (fun _ => hm) (fun _ => hm) (fun _ => hm) (fun _ => hm) (fun _ => hm)
    (fun _ => hm) hp hp (by norm_num [rkgNoiseBound, PublicKey.pkNoiseBound])

end Cslib.Crypto.RLWE.ThresholdFHE
