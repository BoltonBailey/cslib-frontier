/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Probabilistic Decoding-Error Bounds for Windowed Automorphic TFHE PBS

Probabilistic decoding-error experiment and `< 1` / `= 1` failure bounds for the windowed `w`-key
automorphic programmable bootstrapping scheme `windowedAutPBS` over `Negacyclic (ZMod q) (2 ^ m)`
(`1 ≤ m`, `1 ≤ w`, arbitrary integer LWE secrets `s_in : Fin n → ℤ`; background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[LyubashevskyPeikertRegev2010], [Vershynin2018]):

1. **Key-bundle law and decoding-error game (`windowedAutBootKeyLaw`,
   `windowedAutPBSDecodeErrorGame`)**: samples `bk` via `rgswVecLaw`, the `w` generator automorphism
   keys `ak r` (`τ_{5 ^ (r.val + 1)}`) via `Probability.PMF.pi` and `RLWE.kskLaw`, the negation
   automorphism key `akNeg` (`τ_{2 * 2 ^ m - 1}`) via `RLWE.kskLaw`, and the LWE key-switching key
   `ksk` via `lweKskLaw`, under an arbitrary RLWE secret law `sRLWELaw`.
2. **Six-source union bound and sub-Gaussian specialization
   (`succProbability_windowedAutPBSDecodeErrorGame_le`,
   `succProbability_windowedAutPBSDecodeErrorGame_le_of_subgaussian`)**: peels the `w` windowed
   automorphism keys in one call via `RLWE.toOuterMeasure_pi_kskLaw_bind_le` and `akNeg` via
   `RLWE.toOuterMeasure_kskLaw_bind_le`, yielding
   `δ_s + δ_in + δ_bk + (∑ r, ℓ_ak * δ_ak r) + ℓ_ak * δ_neg + δ_ksk`.
3. **Exact half-modulus overflow sharpness
   (`succProbability_windowedAutPBSDecodeErrorGame_halfModulus_eq_one`)**: proves exact
   `succProbability = 1` at the true `outMsg` when `2 * 2 ^ m ∣ q`, `outMsg ≠ -outMsg`, and
   `inErrLaw` injects the half-modulus shift `q / 2` (without requiring `p ∣ q`, reusing
   `modulusSwitch_neg_scaled_add_eq`).

## Scope

* Because the ring dimension `d = 2 ^ m` is a power of two, every odd exponent (`5 ^ (r.val + 1)`
  and `2 * 2 ^ m - 1`) satisfies `Nat.Coprime g d`, so each `galoisAutomorph` in
  `windowedAutBootKeyLaw` is a ring automorphism implementing a monomial-exponent
  permutation/negation.
* `sRLWELaw` is arbitrary across all three public theorems; `windowedAutPBS_correct` imposes no norm
  restriction on the RLWE secret `S`.
* **Zero-proxy convention.** In `succProbability_windowedAutPBSDecodeErrorGame_le_of_subgaussian`,
  no positivity hypothesis is imposed on `σ_s, σ_bk, σ_ak, σ_neg, σ_ksk : ℝ≥0`. At `σ = 0`, Lean's
  division gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper
  bound.
* All three public theorems derive `NeZero q` internally from `hbudget` (keeping `[NeZero p]`),
  and guard `hak`/`hneg`/`hsub_ak`/`hsub_neg`/`hak_supp`/`hneg_supp` with `ℓ_ak ≠ 0 →` so the
  empty-key `q = p = 1, ℓ_ak = 0` boundary needs no unused automorphism-key error hypotheses.
* The union bound counts the full sampled key bundle, which is conservative when `n = 0` (where
  `windowedAutMaxSteps w m 0 = 0` and `windowedAutPBSNoiseBound` no longer depends on `B_rgsw` or
  `B_ak`) or when `w > 2 ^ m / 2` (where `windowedAutPBS` never indexes generator keys beyond jump
  size `2 ^ m / 2`). At `n = 0`, `hak`/`hneg` remain because
  `RLWE.toOuterMeasure_pi_kskLaw_bind_le` and `RLWE.toOuterMeasure_kskLaw_bind_le` supply `IsKSK`
  witnesses only on the bounded-error event and an arbitrary `PMF` error law has no uniform bound;
  since `B_ak` is free at `n = 0`, it can be taken arbitrarily large to make those tails arbitrarily
  small.
* Computational hardness assumptions, circular security of the bootstrapping and automorphism keys,
  adaptive sub-Gaussian variance tracking for `windowedAutBlindRotate`, and runtime certificates
  are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.windowedAutBootKeyLaw`: joint sampling distribution for
  `WindowedAutBootKey w m q ℓ_g ℓ_ak n`.
* `Cslib.Crypto.RLWE.TFHE.windowedAutPBSDecodeErrorGame`: probabilistic decoding-failure game for
  `windowedAutPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_windowedAutPBSDecodeErrorGame_le`: six-source tail union
  bound on `windowedAutPBSDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_windowedAutPBSDecodeErrorGame_le_of_subgaussian`:
  sub-Gaussian specialization with distinct finite coordinate carriers.
* `Cslib.Crypto.RLWE.TFHE.succProbability_windowedAutPBSDecodeErrorGame_halfModulus_eq_one`:
  exact `= 1` failure probability under a half-modulus (`q / 2`) input-noise shift.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13--30.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
  Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-- Joint sampling distribution for `WindowedAutBootKey w m q ℓ_g ℓ_ak n`: draws `bk` from
`rgswVecLaw`, the `w` power-of-5 automorphism keys `ak r` from `Probability.PMF.pi` and
`RLWE.kskLaw`, and the negation automorphism key `akNeg` from `RLWE.kskLaw`. -/
@[expose] noncomputable def windowedAutBootKeyLaw {w m q ℓ_g n : ℕ} (ℓ_ak : ℕ) [NeZero q]
    (b_g b_ak : ℕ) (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (WindowedAutBootKey w m q ℓ_g ℓ_ak n) := do
  let bk ← rgswVecLaw b_g S
    (fun i => negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) bkErrLaw
  let ak ← Probability.PMF.pi fun r : Fin w =>
    kskLaw ℓ_ak b_ak ((akErrLaw r).map (castPoly (q := q))) S
      (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
  let akNeg ← kskLaw ℓ_ak b_ak (akNegErrLaw.map (castPoly (q := q))) S
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
  pure ⟨bk, ak, akNeg⟩

/-- Probabilistic decoding-error game for windowed automorphic TFHE PBS: samples `s_in`, arbitrary
RLWE secret `S`, uniform mask `a_in`, input error `e_in`, windowed bootstrapping key `wbk`, and LWE
key-switching key `ksk`, encrypts the scaled slot `mSlot` plus `e_in`, runs `windowedAutPBS`, and
outputs whether `ZMod.modulusSwitch p` disagrees with `outMsg`. -/
@[expose] noncomputable def windowedAutPBSDecodeErrorGame {w m q ℓ_g ℓ_ks n p : ℕ}
    (ℓ_ak : ℕ) [NeZero q] (b_g b_ak b_ks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let wbk ← windowedAutBootKeyLaw ℓ_ak b_g b_ak S s_in bkErrLaw akErrLaw akNegErrLaw
  let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
  let ct_in := lweEncrypt (fun i => (s_in i : ZMod q)) a_in
    (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (fun i => (s_in i : ZMod q))) ≠ outMsg))

private theorem toOuterMeasure_windowedAutPBSGame_le {w m q ℓ_g ℓ_ak ℓ_ks n p : ℕ}
    [NeZero q] (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks S₁ B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot mSlot' : ZMod (2 * 2 ^ m)) (outMsg outMsg' : ZMod p) (tol : ℚ)
    (hdec : ∀ e_out : ℤ,
      |e_out| ≤ (windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks
        B_lweks : ℕ) →
      ZMod.modulusSwitch p (f mSlot' + (e_out : ZMod q)) = outMsg')
    (badIn : Set ℤ)
    (δ_s δ_in δ_bk : ℝ≥0) (δ_ak : Fin w → ℝ≥0) (δ_neg δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : sInLaw.toOuterMeasure {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : ℓ_ak ≠ 0 → ∀ r : Fin w, (akErrLaw r).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_ak r)
    (hneg : ℓ_ak ≠ 0 →
      akNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_neg)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (htol' : ∀ e_in : ℤ, e_in ∉ badIn → ∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + e_in : ℤ) : ℚ) -
        ((mSlot'.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤ tol)
    (hflat' : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + (S₁ : ℚ)) →
      f (mSlot' + (δ : ZMod (2 * 2 ^ m))) = f mSlot')
    (hev : decide (outMsg' ≠ outMsg) ∉ ev) :
    (windowedAutPBSDecodeErrorGame ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw inErrLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw f mSlot outMsg).toOuterMeasure ev ≤
      ((δ_s + δ_in + δ_bk + (∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) +
        (ℓ_ak : ℝ≥0) * δ_neg + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  let δ_ak' : Fin w → ℝ≥0 := fun r => if ℓ_ak = 0 then 1 else δ_ak r
  let δ_neg' : ℝ≥0 := if ℓ_ak = 0 then 1 else δ_neg
  have hak' : ∀ r, (akErrLaw r).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_ak' r :=
    fun r => by
      by_cases hℓ : ℓ_ak = 0
      · simpa only [δ_ak', hℓ, ↓reduceIte, ENNReal.coe_one] using
          Probability.PMF.toOuterMeasure_le_one (akErrLaw r) _
      · simpa only [δ_ak', hℓ, ↓reduceIte] using hak hℓ r
  have hneg' : akNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_neg' := by
    by_cases hℓ : ℓ_ak = 0
    · simpa only [δ_neg', hℓ, ↓reduceIte, ENNReal.coe_one] using
        Probability.PMF.toOuterMeasure_le_one akNegErrLaw _
    · simpa only [δ_neg', hℓ, ↓reduceIte] using hneg hℓ
  have hgoal :
      ((δ_s : ℝ≥0∞) + ((δ_in : ℝ≥0∞) + ↑(δ_bk + ((∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak' r) +
        ((ℓ_ak : ℝ≥0) * δ_neg' + δ_ksk))))) =
      ↑(δ_s + δ_in + δ_bk + (∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) +
        (ℓ_ak : ℝ≥0) * δ_neg + δ_ksk) := by
    have h1 : ∀ r, (ℓ_ak : ℝ≥0) * δ_ak' r = (ℓ_ak : ℝ≥0) * δ_ak r := fun r => by
      by_cases hℓ : ℓ_ak = 0 <;> simp [δ_ak', hℓ]
    have h2 : (ℓ_ak : ℝ≥0) * δ_neg' = (ℓ_ak : ℝ≥0) * δ_neg := by
      by_cases hℓ : ℓ_ak = 0 <;> simp [δ_neg', hℓ]
    simp only [h1, h2, ENNReal.coe_add]
    ac_rfl
  rw [← hgoal]
  simp only [windowedAutPBSDecodeErrorGame, windowedAutBootKeyLaw, pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add sInLaw _ {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} ev _
    fun s_in _ hs_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev _ fun e_in _ he_in =>
      toOuterMeasure_rgswVec_bind_le b_g B_rgsw S _ bkErrLaw δ_bk
        ((∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak' r) + ((ℓ_ak : ℝ≥0) * δ_neg' + δ_ksk)) ev _ hbk
        fun bk ⟨e₀, e₁, hbk_eq, he₀, he₁⟩ =>
      RLWE.toOuterMeasure_pi_kskLaw_bind_le (ι := Fin w) (q := fun _ => q) (ℓ := fun _ => ℓ_ak)
        b_ak B_ak akErrLaw (fun _ => S)
        (fun r => galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) δ_ak' hak' ev _
        (errRest := (ℓ_ak : ℝ≥0) * δ_neg' + δ_ksk) fun ak hak_eq =>
      RLWE.toOuterMeasure_kskLaw_bind_le (b := b_ak) (B := B_ak) akNegErrLaw S
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S) hneg' ev _
        (errRest := δ_ksk) fun akNeg ⟨e_neg, hakNeg_eq, he_neg⟩ =>
      toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
        δ_ksk ev _ hksk fun ksk ⟨e_ksk, hksk_eq, he_ksk⟩ => by
        choose e_ak he_ak_eq he_ak_bd using hak_eq
        have hsum : ∑ i : Fin n, |(s_in i : ℚ)| ≤ (S₁ : ℚ) := by exact_mod_cast not_not.mp hs_in
        obtain ⟨e_out, hph_out, hbd_out⟩ := windowedAutPBS_correct hm hw b_g b_ak b_ks B_rgsw B_ak
          B_lweks hq_g hq_ak hq_ks S s_in ⟨bk, ak, akNeg⟩ e₀ e₁ e_ak e_neg
          ⟨hbk_eq, he_ak_eq, hakNeg_eq⟩ he₀ he₁ he_ak_bd he_neg ksk e_ksk hksk_eq he_ksk f hf _
          mSlot' _ tol (phase_lweEncrypt _ _ _) (htol' e_in he_in)
          (fun δ hδ => hflat' δ (by linarith))
        rw [hph_out, hdec e_out hbd_out, PMF.toOuterMeasure_pure_apply]
        simp only [hev, ↓reduceIte, le_rfl]).trans (add_le_add hin le_rfl)).trans
    (add_le_add hs le_rfl)

/-- Six-source union bound on `windowedAutPBSDecodeErrorGame`: for `1 ≤ m` and `1 ≤ w`, under
the gadget conditions (`hq_g`, `hq_ak`, `hq_ks`), a negacyclic lookup table `f` with `hfm`
encoding `outMsg` at `mSlot`, flatness `htol` of `f` within radius
`2 * 2 ^ m / q * B_in + mSlot.val * (q % (2 * 2 ^ m)) / q + 1 / 2 + S₁` around `mSlot`, and the
strict noise budget `hbudget` (`2 * p * windowedAutPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`,
which also derives `NeZero q`), the success probability is at most
`δ_s + δ_in + δ_bk + (∑ r, ℓ_ak * δ_ak r) + ℓ_ak * δ_neg + δ_ksk` for arbitrary `sRLWELaw`, where
these bound the probabilities that `∑ i, |s_in i| > S₁`, `|e_in| > B_in`, or some key error
coefficient exceeds `B_rgsw`, `B_ak`, or `B_lweks` (with `hak`/`hneg` guarded by `ℓ_ak ≠ 0 →`). -/
theorem succProbability_windowedAutPBSDecodeErrorGame_le {w m q ℓ_g ℓ_ak ℓ_ks n p : ℕ}
    [NeZero p] (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks S₁ B_in B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (2 ^ m : ℚ) / q * B_in + (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q +
        (1 / 2 + (S₁ : ℚ)) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (δ_s δ_in δ_bk : ℝ≥0) (δ_ak : Fin w → ℝ≥0) (δ_neg δ_ksk : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ ∑ i, |s i| ≤ (S₁ : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : ℓ_ak ≠ 0 → ∀ r : Fin w, (akErrLaw r).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_ak r)
    (hneg : ℓ_ak ≠ 0 →
      akNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_neg)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    have : NeZero q := ⟨by omega⟩
    (windowedAutPBSDecodeErrorGame ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw inErrLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw f mSlot outMsg).succProbability ≤
      δ_s + δ_in + δ_bk + (∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) + (ℓ_ak : ℝ≥0) * δ_neg + δ_ksk := by
  have : NeZero q := ⟨by omega⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_windowedAutPBSGame_le hm hw b_g b_ak b_ks S₁ B_rgsw B_ak B_lweks hq_g hq_ak
      hq_ks sInLaw sRLWELaw inErrLaw bkErrLaw akErrLaw akNegErrLaw kskErrLaw f hf mSlot mSlot outMsg
      outMsg (2 * (2 ^ m : ℚ) / q * B_in + (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q)
      (fun e_out he_out => by
        rw [hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq he_out hbudget)
      _ δ_s δ_in δ_bk δ_ak δ_neg δ_ksk {true} hs hin hbk hak hneg hksk
      (fun e_in he_in => by
        have hbd : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          exists_abs_scaled_div_sub_le (d := 2 ^ m) (q := q) mSlot hbd)
      htol (by simp))

/-- Sub-Gaussian specialization of `succProbability_windowedAutPBSDecodeErrorGame_le` with
distinct finite coordinate carriers and unguarded variance proxies `σ_s, σ_bk, σ_ak, σ_neg,
σ_ksk : ℝ≥0` (entering the secret ℓ₁ bound via `S₁ := n * B_s`). -/
theorem succProbability_windowedAutPBSDecodeErrorGame_le_of_subgaussian
    {w m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero p]
    {Ω_s Ω_bk Ω_ak Ω_neg Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ak] [MeasurableSpace Ω_ak] [MeasurableSingletonClass Ω_ak]
    [Finite Ω_neg] [MeasurableSpace Ω_neg] [MeasurableSingletonClass Ω_neg]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks B_s B_in B_rgsw B_ak B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (val_s : Ω_s → ℤ) (μ_s : Fin n → PMF Ω_s) (σ_s : ℝ≥0)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ak : Ω_ak → ℤ) (μ_ak : Fin w → Fin (2 ^ m) → PMF Ω_ak) (σ_ak : ℝ≥0)
    (val_neg : Ω_neg → ℤ) (μ_neg : Fin (2 ^ m) → PMF Ω_neg) (σ_neg : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ak : ℓ_ak ≠ 0 →
      ∀ r i, HasSubgaussianMGF (fun x => (val_ak x : ℝ)) (σ_ak ^ 2) (μ_ak r i).toMeasure)
    (hsub_neg : ℓ_ak ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_neg x : ℝ)) (σ_neg ^ 2) (μ_neg i).toMeasure)
    (hsub_ksk : ∀ jr, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (2 ^ m : ℚ) / q * B_in + (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q +
        (1 / 2 + (n : ℚ) * B_s) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (δ_in : ℝ≥0) (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    have : NeZero q := ⟨by omega⟩
    (windowedAutPBSDecodeErrorGame ℓ_ak b_g b_ak b_ks
      ((Probability.PMF.pi μ_s).map fun ω i => val_s (ω i)) sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk)
      (fun r => (Probability.PMF.pi (μ_ak r)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_ak (ω i))
      ((Probability.PMF.pi μ_neg).map fun ω => Negacyclic.ofCoeffs fun i => val_neg (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j r => val_ksk (ω (j, r)))
      f mSlot outMsg).succProbability ≤
      Real.toNNReal ((n : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      δ_in +
      Real.toNNReal ((2 * n * ℓ_g * 2 ^ m : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
      (w : ℝ≥0) * (ℓ_ak : ℝ≥0) *
        Real.toNNReal ((2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ak : ℝ) ^ 2)))) +
      (ℓ_ak : ℝ≥0) *
        Real.toNNReal ((2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_neg : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m : ℕ) * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  have : NeZero q := ⟨by omega⟩
  have hs := Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_s val_s σ_s B_s hsub_s
    (fun ω i => val_s (ω i)) {s | ¬ ∑ i, |s i| ≤ ((n * B_s : ℕ) : ℤ)}
    fun ω hω hall => hω <| (Finset.sum_le_sum fun i _ => hall i).trans_eq (by simp)
  rw [Fintype.card_fin] at hs
  have hsum_ak :
      (∑ _r : Fin w, (ℓ_ak : ℝ≥0) *
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ak : ℝ) ^ 2))))) =
      (w : ℝ≥0) * (ℓ_ak : ℝ≥0) *
        Real.toNNReal ((2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ak : ℝ) ^ 2)))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc]
  rw [← hsum_ak]
  exact succProbability_windowedAutPBSDecodeErrorGame_le hm hw b_g b_ak b_ks (n * B_s) B_in B_rgsw
    B_ak B_lweks hq_g hq_ak hq_ks _ sRLWELaw inErrLaw _ _ _ _ f hf mSlot outMsg hfm hbudget
    (fun δ hδ => htol δ (by simpa only [Nat.cast_mul] using hδ)) _ δ_in _ _ _ _ hs hin
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (fun hℓ r => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le (μ_ak r) val_ak σ_ak B_ak (hsub_ak hℓ r))
    (fun hℓ => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_neg val_neg σ_neg B_ak (hsub_neg hℓ))
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      kskErrLaw_tail_subgaussian_le val_ksk μ_ksk σ_ksk B_lweks hsub_ksk)

/-- Exact `= 1` decoding-failure sharpness for `windowedAutPBSDecodeErrorGame`: when
`2 * 2 ^ m ∣ q`, `outMsg ≠ -outMsg`, `inErrLaw` injects the half-modulus shift `q / 2`, and the
secret and key-error laws are supported within thresholds `S₁`, `B_rgsw`, `B_ak`, and `B_lweks`
(with `hak_supp`/`hneg_supp` guarded by `ℓ_ak ≠ 0 →`), the game fails at the true `outMsg` with
probability `1` (covering `p ∤ q` via `modulusSwitch_neg_scaled_add_eq`). -/
theorem succProbability_windowedAutPBSDecodeErrorGame_halfModulus_eq_one
    {w m q ℓ_g ℓ_ak ℓ_ks n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hw : 1 ≤ w)
    (b_g b_ak b_ks S₁ B_rgsw B_ak B_lweks : ℕ)
    (hdq : 2 * 2 ^ m ∣ q)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (hs_supp : ∀ s ∈ sInLaw.support, ∑ i, |s i| ≤ (S₁ : ℤ))
    (hbk_supp : ∀ bkErr ∈ bkErrLaw.support,
      ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (hak_supp : ℓ_ak ≠ 0 → ∀ r, ∀ e ∈ (akErrLaw r).support, ∀ i, |e.coeffs i| ≤ (B_ak : ℤ))
    (hneg_supp : ℓ_ak ≠ 0 → ∀ e ∈ akNegErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ak : ℤ))
    (hksk_supp : ∀ e_ksk ∈ kskErrLaw.support, ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hbudget :
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 2 + (S₁ : ℚ) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    have : NeZero q := ⟨by omega⟩
    (windowedAutPBSDecodeErrorGame ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ))
      bkErrLaw akErrLaw akNegErrLaw kskErrLaw f mSlot outMsg).succProbability = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hzero : (windowedAutPBSDecodeErrorGame ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw
      (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw akErrLaw akNegErrLaw kskErrLaw
      f mSlot outMsg).toOuterMeasure {false} ≤ 0 :=
    (toOuterMeasure_windowedAutPBSGame_le hm hw b_g b_ak b_ks S₁ B_rgsw B_ak B_lweks hq_g
      hq_ak hq_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw akErrLaw akNegErrLaw
      kskErrLaw f hf mSlot (mSlot + 2 ^ m) outMsg (-outMsg) 0
      (fun e_out he_out => by
        rw [show (2 ^ m : ZMod (2 * 2 ^ m)) = ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) by simp,
          hf mSlot, hfm]
        exact modulusSwitch_neg_scaled_add_eq outMsg he_out hbudget)
      {e | e ≠ ((q / 2 : ℕ) : ℤ)} 0 0 0 (fun _ => 0) 0 0 {false}
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_supp _ h)).le
      (by simp)
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hbk_supp _ h)).le
      (fun hℓ r => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hak_supp hℓ r _ h)).le)
      (fun hℓ => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hneg_supp hℓ _ h)).le)
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hksk_supp _ h)).le
      (fun _ he => by
        rw [not_ne_iff.mp he]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          exists_halfModulus_scaled_eq (d := 2 ^ m) (q := q) hdq mSlot)
      (fun δ hδ => by
        rw [add_right_comm,
          show (2 ^ m : ZMod (2 * 2 ^ m)) = ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) by simp, hf, hf]
        exact congrArg Neg.neg (htol δ (by linarith)))
      (by simp [hne.symm])).trans (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hzero

/-! ### Concrete Non-Degenerate Witnesses (`w = 2`, `m = 3`, `d = 8`, `n = 2`, `p = 3`) -/

private def witVal (b : Bool) : ℤ := if b then 1 else -1

private theorem wit_hasSubgaussian_coin :
    HasSubgaussianMGF (fun b : Bool => (witVal b : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem wit_abs_coin_le (b : Bool) (B : ℕ) (hB : 1 ≤ B) : |witVal b| ≤ (B : ℤ) := by
  cases b <;> simp only [witVal, ↓reduceIte, Bool.false_eq_true, abs_one, abs_neg] <;> omega

private def witLUT : ZMod (2 * 2 ^ 3) → ZMod (2 ^ 18) :=
  fun k => if k.val < 8 then 174762 else -174762

private theorem witLUT_isNegacyclic : IsNegacyclicLUT (2 ^ 3) (2 ^ 18) witLUT := by
  intro k
  fin_cases k <;> decide

private theorem witLUT_flat : ∀ δ : ℤ, |(δ : ℚ)| < 3 →
    witLUT ((4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3))) = witLUT 4 := by
  intro δ hlt
  have h1 : |δ| ≤ 2 := by
    have : |δ| < 3 := by exact_mod_cast hlt
    omega
  have h := abs_le.mp h1
  have heq : (4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) = ((4 + δ).toNat : ZMod 16) := by
    rw [show (4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3)) = ((4 + δ : ℤ) : ZMod 16) by
      push_cast
      rfl, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hlt : ((4 : ZMod (2 * 2 ^ 3)) + (δ : ZMod (2 * 2 ^ 3))).val < 8 := by
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  simp [witLUT, hlt, show (4 : ZMod (2 * 2 ^ 3)).val < 8 by decide]

-- Witness 1: Strictly windowed `w = 2` (`windowedAutMaxSteps 2 3 2 = 6 < 9`), `m = 3` (`d = 8`),
-- `n = 2`, `p = 3 ∤ q = 2 ^ 18 = 262144`, `ℓ = 18`, `b = 1`, `B_s = 1`, `B_in = 1`, `B_* = 7`,
-- `σ_* = 1`, nonconstant LUT, fixed nonzero output 2, fair `±1` coin keys and input error, and
-- uniform `S`, giving failure `< 1`.
private example :
    have : NeZero (2 ^ 18) := ⟨by decide⟩
    windowedAutMaxSteps 2 3 2 < windowedAutMaxSteps 1 3 2 ∧
    (windowedAutPBSDecodeErrorGame (w := 2) (m := 3) (q := 2 ^ 18) (ℓ_g := 18)
      (ℓ_ks := 18) (n := 2) (p := 3) 18 1 1 1
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i => witVal (ω i))
      (PMF.uniformOfFintype (Negacyclic (ZMod (2 ^ 18)) (2 ^ 3)))
      ((PMF.uniformOfFintype Bool).map witVal)
      (bkErrLawOfCoeff witVal (fun _ _ => PMF.uniformOfFintype Bool))
      (fun _ => (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witVal (ω i))
      ((Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witVal (ω i))
      ((Probability.PMF.pi fun _ : Fin (2 ^ 3) × Fin 18 => PMF.uniformOfFintype Bool).map
        fun ω j r => witVal (ω (j, r)))
      witLUT 4 (2 : ZMod 3)).succProbability < 1 := by
  refine ⟨by decide, ?_⟩
  have hle := succProbability_windowedAutPBSDecodeErrorGame_le_of_subgaussian
    (w := 2) (m := 3) (q := 2 ^ 18) (ℓ_g := 18) (ℓ_ks := 18) (n := 2) (p := 3)
    (ℓ_ak := 18) (by decide) (by decide) 1 1 1 1 1 7 7 7 (by decide) (by decide) (by decide)
    witVal _ 1 (PMF.uniformOfFintype _) ((PMF.uniformOfFintype Bool).map witVal)
    witVal _ 1 witVal _ 1 witVal _ 1 witVal _ 1
    (fun _ => wit_hasSubgaussian_coin) (fun _ _ => wit_hasSubgaussian_coin)
    (fun _ _ _ => wit_hasSubgaussian_coin) (fun _ _ => wit_hasSubgaussian_coin)
    (fun _ => wit_hasSubgaussian_coin)
    witLUT witLUT_isNegacyclic 4 (2 : ZMod 3) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (by
      norm_num at hδ
      linarith)) 0
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he => by
      rw [PMF.support_map] at he
      obtain ⟨b, _, rfl⟩ := he
      exact not_not.mpr (wit_abs_coin_le b 1 le_rfl)).le
  refine hle.trans_lt ?_
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hexp32 : (6561 : ℝ) ≤ Real.exp 32 := by
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    calc (6561 : ℝ) = (9 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 8) ^ 4 := pow_le_pow_left₀ (by norm_num) h9 4
      _ = Real.exp 32 := by
        rw [← Real.exp_natCast_mul]
        norm_num
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, add_zero]
  have h2 : Real.exp (-((1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 7 := by
    rw [show -((1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -2 by norm_num, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2
  have h32 : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 6561 := by
    rw [show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -32 by norm_num, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp32
  norm_num [Real.coe_toNNReal] at h2 h32 ⊢
  rw [max_eq_left (by positivity), max_eq_left (by positivity), max_eq_left (by positivity),
    max_eq_left (by positivity)]
  linarith

-- Witness 2: Genuine half-modulus `q / 2` input-noise overflow forcing exact `succProbability = 1`
-- at the true `outMsg = 2 : ZMod 3` with `p = 3 ∤ q = 2 ^ 18`, randomized `±1` coin `s_in`
-- (`S₁ = 2`), `bk`, `ak`, `akNeg`, `ksk`, and uniform `S` (`w = 2`, `m = 3`, `n = 2`).
private example :
    have : NeZero (2 ^ 18) := ⟨by decide⟩
    (windowedAutPBSDecodeErrorGame (w := 2) (m := 3) (q := 2 ^ 18) (ℓ_g := 18)
      (ℓ_ks := 18) (n := 2) (p := 3) 18 1 1 1
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
        fun ω i => witVal (ω i))
      (PMF.uniformOfFintype (Negacyclic (ZMod (2 ^ 18)) (2 ^ 3)))
      (PMF.pure (((2 ^ 18) / 2 : ℕ) : ℤ))
      (bkErrLawOfCoeff witVal (fun _ _ => PMF.uniformOfFintype Bool))
      (fun _ => (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witVal (ω i))
      ((Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => witVal (ω i))
      ((Probability.PMF.pi fun _ : Fin (2 ^ 3) × Fin 18 => PMF.uniformOfFintype Bool).map
        fun ω j r => witVal (ω (j, r)))
      witLUT 4 (2 : ZMod 3)).succProbability = 1 :=
  succProbability_windowedAutPBSDecodeErrorGame_halfModulus_eq_one
    (w := 2) (m := 3) (q := 2 ^ 18) (ℓ_g := 18) (ℓ_ks := 18) (n := 2) (p := 3)
    (ℓ_ak := 18) (by decide) (by decide) 1 1 1 2 7 7 7
    (by decide) (by decide) (by decide) (by decide)
    _ _ _ _ _ _
    (fun s hs => by
      rw [PMF.support_map] at hs
      obtain ⟨ω, _, rfl⟩ := hs
      exact (Finset.sum_le_sum fun i _ => wit_abs_coin_le (ω i) 1 le_rfl).trans_eq (by decide))
    (fun err herr k j i => by
      rw [bkErrLawOfCoeff, PMF.support_map] at herr
      obtain ⟨ω, _, rfl⟩ := herr
      simp only [rgswErrPoly₀, rgswErrPoly₁, Negacyclic.coeffs_ofCoeffs]
      exact ⟨wit_abs_coin_le _ 7 (by omega), wit_abs_coin_le _ 7 (by omega)⟩)
    (fun _ _ e he i => by
      rw [PMF.support_map] at he
      obtain ⟨ω, _, rfl⟩ := he
      exact wit_abs_coin_le (ω i) 7 (by omega))
    (fun _ e he i => by
      rw [PMF.support_map] at he
      obtain ⟨ω, _, rfl⟩ := he
      exact wit_abs_coin_le (ω i) 7 (by omega))
    (fun e he j r => by
      rw [PMF.support_map] at he
      obtain ⟨ω, _, rfl⟩ := he
      exact wit_abs_coin_le (ω (j, r)) 7 (by omega))
    witLUT witLUT_isNegacyclic 4 (2 : ZMod 3) (by decide) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (by
      norm_num at hδ
      linarith))

end Cslib.Crypto.RLWE.TFHE
