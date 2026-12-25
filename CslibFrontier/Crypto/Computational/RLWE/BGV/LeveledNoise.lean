/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.Fin.ZeroPad
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for Leveled BGV

Extends the deterministic leveled BGV arithmetic evaluator of
`CslibFrontier/Crypto/Computational/RLWE/BGV.lean` with probabilistic decoding-error games, tail
union bounds, independent sub-Gaussian coefficient bounds, and exact `= 1` noise-shift failure
sharpness (background: [BrakerskiGentryVaikuntanathan2014], [GentryHaleviSmart2012],
[Hoeffding1963], [Vershynin2018]):

1. **Key-sampling law and leveled decoding-error game** (`bgvLeveledKeyLaw`,
   `bgvLeveledDecodeErrorGame`): samples an integer secret `s_int`, per-level `t`-scaled
   relinearization keys for active multiplication levels `1, ..., L` via `RLWE.kskLaw` (filling the
   unused level-`0` slot with a noiseless `kskEncrypt`), and `m` fresh top-level BGV encryptions of
   `inputs : Fin m → Negacyclic (ZMod t) d` via `BGV.encryptLaw` (zero-padded via
   `Cslib.ForMathlib.Fin.zeroPadNat`); evaluates `c.evalCt P rlk cts`, decrypts at level `ℓ`, and
   reports whether the result disagrees with `expected`.
2. **General and chain-based tail union bounds** (`succProbability_bgvLeveledDecodeErrorGame_le`,
   `succProbability_bgvLeveledDecodeErrorGame_le_of_chain`): for any circuit
   `c : Circuit d t L ℓ` with `t / 2 + t * B_in ≤ P.freshBd` and `2 * c.noiseBound P < P.q ℓ`,
   failure probability is at most `δ_s + m * δ_in + (∑ j : Fin L, P.ksLen (j.val + 1)) * δ_rlk`.
3. **Sub-Gaussian specialization** (`succProbability_bgvLeveledDecodeErrorGame_le_of_subgaussian`):
   bounds the three tails via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` when secret, input-error, and
   relinearization-key-error coefficients are independent sub-Gaussian laws.
4. **Noise-shift failure sharpness**
   (`succProbability_bgvLeveledDecodeErrorGame_noiseShift_eq_one`): when `inputs'` satisfies
   `c.evalPlain (zeroPadNat inputs') ≠ expected` and an integer error shift `δ_e` satisfies
   `castPoly ((t : ℤ) • δ_e) = castPoly (centerLiftPoly (inputs' idx) - centerLiftPoly (inputs
   idx))` modulo `P.q L`, every supported run with secret, RLK, and residual input error `e - δ_e`
   within their bounds decrypts to `c.evalPlain (zeroPadNat inputs') ≠ expected` (`succProbability =
   1`). Setting `expected := c.evalPlain (zeroPadNat inputs)` witnesses genuine modular wrap-around
   noise-overflow failure at the true plaintext; setting `δ_e = 0` and `inputs' = inputs` recovers
   target-mismatch sharpness.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV.lean` (deterministic worst-case leveled
  noise tracking and confidentiality), `CslibFrontier/Crypto/Computational/RLWE/BGV/Concrete.lean`
  (where `bgvRegime_lt_one_of_margins` samples `s_int ← secretIntLaw κ` while fixing `rlk` and `a`,
  and `leveledEvalSuccessProb_ge_of_margins` fixes `s_int`, `rlk`, and `a`, without a `Game`,
  `kskLaw`, sub-Gaussian bounds, or noise-shift sharpness),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (single-modulus leveled BFV circuit
  failure), and `CslibFrontier/Crypto/Computational/RLWE/BGV/RNSNoise.lean` (single-step pure-RNS
  BGV games).
* Only active multiplication levels `1, ..., L` are sampled in `bgvLeveledKeyLaw`, since
  `Circuit.evalCt` never reads a relinearization key at bottom output level `0`; the unused
  level-`0` slot is populated deterministically with a noiseless `kskEncrypt`. When `m = 0`, no
  fresh inputs are sampled, so `hfresh_bd`, `hin`, and `hsub_in` are guarded by `m ≠ 0 →`; when
  `L = 0`, no relinearization keys are sampled, so `hrlk` and `hsub_rlk` are guarded by `L ≠ 0 →`.
  The secret-norm tail `hs` is inherited from `BGV.circuit_eval_phase_and_noise_le`.
* Directly reuses `Cslib.ForMathlib.Fin.zeroPadNat`,
  `RLWE.toOuterMeasure_pi_scaledKskLaw_bind_le`, `RLWE.toOuterMeasure_pi_bind_err_bad_le`, and
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
* Sub-Gaussian theorems take `σ : ℝ≥0` with no positivity side condition: at `σ = 0`, Lean's
  division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid
  trivial upper bound matching `HasSubgaussianMGF`.
* Security reductions, RNS modulus chains, and bootstrapping are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvLeveledKeyLaw`: independent `t`-scaled relinearization keys for
  levels `1, ..., L` sampled via `RLWE.kskLaw`.
* `Cslib.Crypto.RLWE.BGV.bgvLeveledDecodeErrorGame`: probabilistic decoding-error game for
  leveled BGV circuit evaluation against target plaintext `expected`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLeveledDecodeErrorGame_le`: three-source tail union
  bound for arbitrary `c : Circuit d t L ℓ`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLeveledDecodeErrorGame_le_of_chain`: corollary for
  arbitrary `c : Circuit d t L ℓ` under `LeveledParams.SatisfiesChain`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLeveledDecodeErrorGame_le_of_subgaussian`: explicit
  sub-Gaussian tail specialization via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLeveledDecodeErrorGame_noiseShift_eq_one`: exact `= 1`
  failure probability under a modularly congruent `t`-scaled input-error shift (or target mismatch).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 465--482, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open Cslib.ForMathlib.Fin
open scoped NNReal

/-! ### 1. Key-Sampling Law and Decoding-Error Game -/

/-- Joint sampling law of per-level `t`-scaled BGV relinearization keys for active multiplication
levels `1, ..., L` under integer secret `s_int`, drawing each level independently via `RLWE.kskLaw`
with integer error polynomials from `rlkErrLaw`. -/
@[expose] noncomputable def bgvLeveledKeyLaw {d t L : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (rlkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (∀ j : Fin L, KeySwitchKey d (P.q (j.val + 1)) (P.ksLen (j.val + 1))) :=
  haveI : ∀ j : Fin L, NeZero (P.q (j.val + 1)) :=
    fun j => ⟨P.q_ne_zero (Nat.succ_le_of_lt j.isLt)⟩
  Probability.PMF.pi fun j : Fin L =>
    let s : Negacyclic (ZMod (P.q (j.val + 1))) d := castPoly s_int
    kskLaw (P.ksLen (j.val + 1)) (P.b (j.val + 1))
      (rlkErrLaw.map fun e => castPoly (q := P.q (j.val + 1)) ((t : ℤ) • e)) s (s ^ 2)

/-- Probabilistic decoding-error game for leveled BGV circuit evaluation: samples `s_int` from
`secretLaw`, relinearization keys for levels `1, ..., L` from `bgvLeveledKeyLaw` (with noiseless
`kskEncrypt` at unused level `0`), and `m` fresh top-level BGV encryptions of `inputs` via
`BGV.encryptLaw` (zero-padded for `idx ≥ m`); evaluates `c.evalCt P rlk cts`, decrypts at level
`ℓ`, and outputs `true` iff the result differs from `expected`. -/
@[expose] noncomputable def bgvLeveledDecodeErrorGame {d t L ℓ m : ℕ} (P : LeveledParams d t L)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin m → Negacyclic (ZMod t) d) (c : Circuit d t L ℓ)
    (expected : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero (P.q L) := ⟨P.q_ne_zero (Nat.le_refl L)⟩
  secretLaw.bind fun s_int =>
    (bgvLeveledKeyLaw P s_int rlkErrLaw).bind fun rlkFin =>
      (Probability.PMF.pi fun idx : Fin m =>
        encryptLaw (t := t) (inErrLaw.map (castPoly (q := P.q L))) (castPoly s_int)
          (inputs idx)).map fun ctsFin =>
        let rlk : ∀ j : ℕ, KeySwitchKey d (P.q j) (P.ksLen j) := fun j =>
          match j with
          | 0 => kskEncrypt (P.b 0) (castPoly s_int) ((castPoly s_int) ^ 2) 0 0
          | k + 1 => if h : k < L then rlkFin ⟨k, h⟩ else ⟨fun _ => 0⟩
        let cts : ℕ → Ciphertext d (P.q L) := fun idx =>
          if h : idx < m then ctsFin ⟨idx, h⟩ else encrypt t (castPoly s_int) 0 0 0
        decide (decrypt t (castPoly (q := P.q ℓ) s_int) (c.evalCt P rlk cts) ≠ expected)

/-! ### 2. Private Decryption and Tail-Bound Helpers -/

private theorem circuit_level_le {d t L ℓ : ℕ} (c : Circuit d t L ℓ) : ℓ ≤ L := by
  induction c with
  | input _ => exact le_rfl
  | add _ _ ih _ => exact ih
  | mulModSwitch hℓ _ _ => exact hℓ.le
  | modSwitch hℓ _ => exact hℓ.le

private theorem bgvLeveled_decrypt_eq {d t L ℓ m B_in : ℕ} (P : LeveledParams d t L)
    (s_int : Negacyclic ℤ d) (hs : ∀ i, |s_int.coeffs i| ≤ (P.secretBd : ℤ))
    (rlkFin : ∀ j : Fin L, KeySwitchKey d (P.q (j.val + 1)) (P.ksLen (j.val + 1)))
    (e_rlk : ∀ j : Fin L, Fin (P.ksLen (j.val + 1)) → Negacyclic ℤ d)
    (hrlk_ksk : ∀ j : Fin L,
      IsKSK (P.b (j.val + 1)) (castPoly (q := P.q (j.val + 1)) s_int)
        ((castPoly (q := P.q (j.val + 1)) s_int) ^ 2) (rlkFin j)
        fun r => (t : ℤ) • e_rlk j r)
    (he_rlk : ∀ j r i, |(e_rlk j r).coeffs i| ≤ (P.kskBd : ℤ))
    (inputs' : Fin m → Negacyclic (ZMod t) d)
    (ctsFin : Fin m → Ciphertext d (P.q L)) (e_in : Fin m → Negacyclic ℤ d)
    (hcts_ph : ∀ idx : Fin m,
      (ctsFin idx).phase (castPoly (q := P.q L) s_int) =
        castPoly (centerLiftPoly (inputs' idx) + (t : ℤ) • e_in idx))
    (he_in : ∀ idx i, |(e_in idx).coeffs i| ≤ (B_in : ℤ))
    (c : Circuit d t L ℓ) (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hdec : 2 * c.noiseBound P < (P.q ℓ : ℝ)) :
    let rlk : ∀ j : ℕ, KeySwitchKey d (P.q j) (P.ksLen j) := fun j =>
      match j with
      | 0 => kskEncrypt (P.b 0) (castPoly s_int) ((castPoly s_int) ^ 2) 0 0
      | k + 1 => if h : k < L then rlkFin ⟨k, h⟩ else ⟨fun _ => 0⟩
    let cts : ℕ → Ciphertext d (P.q L) := fun idx =>
      if h : idx < m then ctsFin ⟨idx, h⟩ else encrypt t (castPoly s_int) 0 0 0
    decrypt t (castPoly (q := P.q ℓ) s_int) (c.evalCt P rlk cts) =
      c.evalPlain (zeroPadNat inputs') := by
  intro rlk cts
  have : NeZero t := ⟨(Nat.lt_of_lt_of_le (by decide : 0 < 2) P.ht).ne'⟩
  have : NeZero (P.q ℓ) := ⟨P.q_ne_zero (circuit_level_le c)⟩
  let e_rlk' : ∀ j : ℕ, Fin (P.ksLen j) → Negacyclic ℤ d
    | 0 => 0
    | k + 1 => if h : k < L then e_rlk ⟨k, h⟩ else fun _ => 0
  have hvalid_rlk : P.ValidRelinKeys s_int rlk e_rlk' :=
    ⟨fun j hj => by
      cases j with
      | zero => simpa only [rlk, e_rlk', Pi.zero_apply, show (fun _ : Fin (P.ksLen 0) =>
          (t : ℤ) • (0 : Negacyclic ℤ d)) = 0 from funext fun _ => smul_zero _] using
          isKSK_kskEncrypt (P.b 0) (castPoly s_int) ((castPoly s_int) ^ 2) 0 0
      | succ k => simpa only [rlk, e_rlk', Nat.lt_of_succ_le hj, ↓reduceDIte] using
          hrlk_ksk ⟨k, Nat.lt_of_succ_le hj⟩,
     fun j hj => by
      cases j with
      | zero => exact fun _ _ => by simp [e_rlk']
      | succ k =>
          exact fun r i => by
            simpa only [e_rlk', Nat.lt_of_succ_le hj, ↓reduceDIte] using
              he_rlk ⟨k, Nat.lt_of_succ_le hj⟩ r i⟩
  have hvalid_fresh : P.ValidFreshInputs s_int (zeroPadNat inputs') cts := fun idx => by
    by_cases h : idx < m
    · exact ⟨centerLiftPoly (inputs' ⟨idx, h⟩) + (t : ℤ) • e_in ⟨idx, h⟩,
        by simpa only [cts, h, ↓reduceDIte] using hcts_ph ⟨idx, h⟩,
        by simp only [zeroPadNat_of_lt _ h, map_add, castPoly_centerLiftPoly,
          castPoly_smul_self, add_zero],
        fun i => (abs_encrypt_phase_le (inputs' ⟨idx, h⟩) (he_in ⟨idx, h⟩) i).trans
          (by exact_mod_cast hfresh_bd (Nat.ne_of_gt (Nat.zero_lt_of_lt h)))⟩
    · exact ⟨0, by simp only [cts, h, ↓reduceDIte, phase_encrypt,
        show centerLiftPoly (0 : Negacyclic (ZMod t) d) = 0 from
          Negacyclic.ext (funext fun _ => by simp), smul_zero, add_zero],
        by simp only [zeroPadNat_of_not_lt _ h, map_zero], fun _ => by simp⟩
  obtain ⟨v, hph, hmod, hv⟩ := circuit_eval_phase_and_noise_le P s_int hs rlk e_rlk' hvalid_rlk
    (zeroPadNat inputs') cts hvalid_fresh c
  exact decrypt_of_phase (castPoly (q := P.q ℓ) s_int) _ v _ hph hmod fun i => by
    exact_mod_cast (show (2 : ℝ) * |(v.coeffs i : ℝ)| < (P.q ℓ : ℝ) by linarith [hv i])

private theorem toOuterMeasure_bgvLeveledGame_le {d t L ℓ m B_in : ℕ} (P : LeveledParams d t L)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (inputs inputs' : Fin m → Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : ∀ idx : Fin m, castPoly (q := P.q L) ((t : ℤ) • δ_e) =
      castPoly (q := P.q L) (centerLiftPoly (inputs' idx) - centerLiftPoly (inputs idx)))
    (c : Circuit d t L ℓ) (expected : Negacyclic (ZMod t) d) (ev : Set Bool)
    (δ_s δ_in δ_rlk : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |(e - δ_e).coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : L ≠ 0 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hdec : 2 * c.noiseBound P < (P.q ℓ : ℝ))
    (hev : decide (c.evalPlain (zeroPadNat inputs') ≠ expected) ∉ ev) :
    (bgvLeveledDecodeErrorGame P secretLaw inErrLaw rlkErrLaw inputs c expected).toOuterMeasure
        ev ≤
      ((δ_s + (m : ℝ≥0) * δ_in + (∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0)) * δ_rlk : ℝ≥0) :
        ENNReal) := by
  let : NeZero (P.q L) := ⟨P.q_ne_zero (Nat.le_refl L)⟩
  have : ∀ j : Fin L, NeZero (P.q (j.val + 1)) :=
    fun j => ⟨P.q_ne_zero (Nat.succ_le_of_lt j.isLt)⟩
  rw [bgvLeveledDecodeErrorGame,
    show ((δ_s + (m : ℝ≥0) * δ_in +
      (∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0)) * δ_rlk : ℝ≥0) : ENNReal) =
      (δ_s : ENNReal) + ((∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0) * δ_rlk +
        (m : ℝ≥0) * δ_in : ℝ≥0) : ENNReal) by
      rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, Finset.sum_mul, add_assoc,
        add_comm (((m : ℝ≥0) * δ_in : ℝ≥0) : ENNReal)]]
  refine (PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev _ fun s_int _ hs_ok => ?_).trans
    (add_le_add hs le_rfl)
  refine toOuterMeasure_pi_scaledKskLaw_bind_le (fun j : Fin L => P.b (j.val + 1)) t P.kskBd
    (fun _ => rlkErrLaw) (fun j => castPoly s_int) (fun j => (castPoly s_int) ^ 2) (fun _ => δ_rlk)
    (fun j => hrlk (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))) ev _ (errRest := (m : ℝ≥0) * δ_in)
    fun rlkFin hrlk_all => ?_
  choose e_rlk hrlk_ksk hrlk_bd using hrlk_all
  have hpi_eq : (Probability.PMF.pi fun idx : Fin m =>
      encryptLaw (t := t) (inErrLaw.map (castPoly (q := P.q L))) (castPoly s_int) (inputs idx)) =
      Probability.PMF.pi fun idx : Fin m =>
        (PMF.uniformOfFintype (Negacyclic (ZMod (P.q L)) d)).bind fun a =>
          (inErrLaw.map (· - δ_e)).bind fun e' =>
            PMF.pure (encrypt t (castPoly s_int) a (e' + δ_e) (inputs idx)) := by
    congr 1
    funext idx
    simp only [encryptLaw_map_castPoly, Bind.bind, Pure.pure, PMF.bind_map, Function.comp_def,
      sub_add_cancel]
  rw [hpi_eq, ← PMF.bind_pure_comp]
  refine (PMF.toOuterMeasure_bind_le_add _ _
    {cts | ¬ ∀ idx : Fin m, ∃ e' : Negacyclic ℤ d,
      (cts idx).phase (castPoly s_int) = castPoly (centerLiftPoly (inputs' idx) + (t : ℤ) • e') ∧
      ∀ i : Fin d, |e'.coeffs i| ≤ (B_in : ℤ)} ev 0 fun ctsFin _ hcts_ok => ?_).trans ?_
  · choose e_in hcts_ph he_in using not_not.mp hcts_ok
    have hdec_eq := bgvLeveled_decrypt_eq P s_int (not_not.mp hs_ok) rlkFin e_rlk hrlk_ksk hrlk_bd
      inputs' ctsFin e_in hcts_ph he_in c hfresh_bd hdec
    simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, hdec_eq, ite_eq_right hev,
      le_rfl]
  · rw [add_zero]
    by_cases hm0 : m = 0
    · subst hm0
      rw [PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ _ => not_not.mpr fun idx => idx.elim0]
      exact bot_le
    · exact toOuterMeasure_pi_bind_err_bad_le
        (fun _ : Fin m => PMF.uniformOfFintype (Negacyclic (ZMod (P.q L)) d))
        (inErrLaw.map (· - δ_e)) B_in
        (by simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using hin hm0)
        (fun idx a e' => encrypt t (castPoly s_int) a (e' + δ_e) (inputs idx))
        (fun idx ct e' => ct.phase (castPoly s_int) =
          castPoly (centerLiftPoly (inputs' idx) + (t : ℤ) • e'))
        fun idx a e' => by
          rw [phase_encrypt, smul_add, map_add, map_add, map_add, hshift idx, map_sub]
          abel

/-! ### 3. General, Chain, Sub-Gaussian, and Noise-Shift Theorems -/

/-- Three-source tail union bound for `bgvLeveledDecodeErrorGame`: for any circuit
`c : Circuit d t L ℓ` with `t / 2 + t * B_in ≤ P.freshBd` and
`2 * c.noiseBound P < P.q ℓ`, failure to decrypt to `c.evalPlain (zeroPadNat inputs)` occurs
with probability at most `δ_s + m * δ_in + (∑ j : Fin L, P.ksLen (j.val + 1)) * δ_rlk`. -/
theorem succProbability_bgvLeveledDecodeErrorGame_le {d t L ℓ m B_in : ℕ}
    (P : LeveledParams d t L)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin m → Negacyclic (ZMod t) d) (c : Circuit d t L ℓ)
    (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hdec : 2 * c.noiseBound P < (P.q ℓ : ℝ))
    (δ_s δ_in δ_rlk : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : L ≠ 0 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk) :
    (bgvLeveledDecodeErrorGame P secretLaw inErrLaw rlkErrLaw inputs c
        (c.evalPlain (zeroPadNat inputs))).succProbability ≤
      δ_s + (m : ℝ≥0) * δ_in + (∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0)) * δ_rlk :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_bgvLeveledGame_le P secretLaw inErrLaw rlkErrLaw inputs inputs 0
      (by simp) c _ {true} δ_s δ_in δ_rlk hs (fun hm0 => by simpa only [sub_zero] using hin hm0)
      hrlk hfresh_bd hdec (by simp))

/-- Chain-bound corollary of `succProbability_bgvLeveledDecodeErrorGame_le` for any circuit
`c : Circuit d t L ℓ` satisfying `P.SatisfiesChain A B`, `c.maxAddFactor ≤ A`, and
`2 * (A * B) < P.q ℓ`. -/
theorem succProbability_bgvLeveledDecodeErrorGame_le_of_chain {d t L ℓ m A B_in : ℕ} {B : ℝ}
    (P : LeveledParams d t L)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (inputs : Fin m → Negacyclic (ZMod t) d) (c : Circuit d t L ℓ)
    (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q ℓ : ℝ))
    (hA : c.maxAddFactor ≤ A)
    (δ_s δ_in δ_rlk : ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : L ≠ 0 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBd : ℤ)} ≤ δ_rlk) :
    (bgvLeveledDecodeErrorGame P secretLaw inErrLaw rlkErrLaw inputs c
        (c.evalPlain (zeroPadNat inputs))).succProbability ≤
      δ_s + (m : ℝ≥0) * δ_in + (∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0)) * δ_rlk := by
  have hnb : c.noiseBound P ≤ (A : ℝ) * B :=
    (c.noiseBound_le_of_chain P hchain hA).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.addFactor_le_maxAddFactor.trans hA)) hchain.1)
  exact succProbability_bgvLeveledDecodeErrorGame_le P secretLaw inErrLaw rlkErrLaw
    inputs c hfresh_bd (by linarith) δ_s δ_in δ_rlk hs hin hrlk

/-- Sub-Gaussian tail specialization for `bgvLeveledDecodeErrorGame`: when secret, input-error,
and relinearization-key-error polynomials draw `d` independent sub-Gaussian integer coefficients
with variance proxies `σ_s ^ 2`, `σ_in ^ 2`, `σ_rlk ^ 2`, failure probability is at most the
weighted sum of the three exponential `ℓ_∞` tails. -/
theorem succProbability_bgvLeveledDecodeErrorGame_le_of_subgaussian
    {d t L ℓ m B_in : ℕ}
    {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (P : LeveledParams d t L)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (hsub_s : ∀ i : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → ∀ i : Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : L ≠ 0 → ∀ i : Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk i).toMeasure)
    (inputs : Fin m → Negacyclic (ZMod t) d) (c : Circuit d t L ℓ)
    (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hdec : 2 * c.noiseBound P < (P.q ℓ : ℝ)) :
    (bgvLeveledDecodeErrorGame P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      inputs c (c.evalPlain (zeroPadNat inputs))).succProbability ≤
      Real.toNNReal
        ((d : ℝ) * (2 * Real.exp (-((P.secretBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      (m : ℝ≥0) * Real.toNNReal
        ((d : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      (∑ j : Fin L, (P.ksLen (j.val + 1) : ℝ≥0)) * Real.toNNReal
        ((d : ℝ) * (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) :=
  succProbability_bgvLeveledDecodeErrorGame_le P _ _ _ inputs c hfresh_bd hdec _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s P.secretBd hsub_s)
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hm0))
    (fun hL0 => toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd (hsub_rlk hL0))

/-- Exact `= 1` noise-shift failure sharpness for `bgvLeveledDecodeErrorGame`: when `inputs'`
satisfies `c.evalPlain (zeroPadNat inputs') ≠ expected`, `δ_e` shifts every input's top-level
phase to `inputs' idx` modulo `P.q L`, and secret, RLK, and residual input error `e - δ_e` stay
within their bounds, every supported execution decrypts to `c.evalPlain (zeroPadNat inputs') ≠
expected` and the game reports failure with probability `1`. -/
theorem succProbability_bgvLeveledDecodeErrorGame_noiseShift_eq_one {d t L ℓ m B_in : ℕ}
    (P : LeveledParams d t L)
    (secretLaw inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (inputs inputs' : Fin m → Negacyclic (ZMod t) d) (δ_e : Negacyclic ℤ d)
    (hshift : ∀ idx : Fin m, castPoly (q := P.q L) ((t : ℤ) • δ_e) =
      castPoly (q := P.q L) (centerLiftPoly (inputs' idx) - centerLiftPoly (inputs idx)))
    (c : Circuit d t L ℓ) (expected : Negacyclic (ZMod t) d)
    (hne : c.evalPlain (zeroPadNat inputs') ≠ expected)
    (hfresh_bd : m ≠ 0 → t / 2 + t * B_in ≤ P.freshBd)
    (hdec : 2 * c.noiseBound P < (P.q ℓ : ℝ))
    (hs : secretLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ ∀ i, |(e - δ_e).coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : L ≠ 0 → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBd : ℤ)} ≤ 0) :
    (bgvLeveledDecodeErrorGame P secretLaw inErrLaw rlkErrLaw inputs c expected).succProbability =
      1 :=
  Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    simpa only [mul_zero, add_zero, ENNReal.coe_zero] using
      toOuterMeasure_bgvLeveledGame_le P secretLaw inErrLaw rlkErrLaw inputs inputs' δ_e hshift c
        expected {false} 0 0 0 hs hin hrlk hfresh_bd hdec (by simp [hne])

/-! ### 4. Concrete Depth-1 Non-Degenerate Witnesses -/

private def witnessParams : LeveledParams 2 2 1 where
  q ℓ := if ℓ = 0 then 101 else 4095
  b _ := 4
  ksLen ℓ := if ℓ = 0 then 2 else 3
  freshBd := 7
  kskBd := 3
  secretBd := 3
  ht := by decide
  hq_pos ℓ _ := by
    by_cases h : ℓ = 0
    · simp [h]
    · simp [h]
  hq_mono ℓ hℓ := by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_mod ℓ hℓ := by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_decomp ℓ _ := by
    by_cases h : ℓ = 0
    · simp [h]
    · simp [h]

private def witnessCircuit : Circuit 2 2 1 0 :=
  Circuit.mulModSwitch (Nat.zero_lt_one)
    (Circuit.add (Circuit.input 0) (Circuit.input 1)) (Circuit.input 1)

private def witnessInputs : Fin 2 → Negacyclic (ZMod 2) 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 1]]

private def witnessInputs' : Fin 2 → Negacyclic (ZMod 2) 2 :=
  ![Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 1]]

private def witnessCoinVal (x : Bool) : ℤ := if x then 1 else -1

private theorem witness_noise_guard : 2 * witnessCircuit.noiseBound witnessParams <
    (witnessParams.q 0 : ℝ) := by
  simp only [witnessCircuit, witnessParams, Circuit.noiseBound, Circuit.noiseBoundWith]
  norm_num

private theorem witness_plain_eval :
    witnessCircuit.evalPlain (zeroPadNat witnessInputs) = Negacyclic.ofCoeffs ![1, 1] := by
  ext i
  fin_cases i
  · simp only [witnessCircuit, Circuit.evalPlain, zeroPadNat, witnessInputs,
      Negacyclic.coeffs_mul, Negacyclic.coeffs_add]
    decide
  · simp only [witnessCircuit, Circuit.evalPlain, zeroPadNat, witnessInputs,
      Negacyclic.coeffs_mul, Negacyclic.coeffs_add]
    decide

private theorem witness_coin_support_zero :
    ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
      Negacyclic.ofCoeffs fun i => witnessCoinVal (ω i)).toOuterMeasure
        {p | ¬ ∀ i, |p.coeffs i| ≤ (3 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp hbad => ?_]
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨ω, _, rfl⟩ := hp
  refine hbad fun i => ?_
  dsimp only [Negacyclic.coeffs_ofCoeffs, witnessCoinVal]
  cases ω i
  · simp
  · simp

/-- Non-degenerate strictly `< 1` sub-Gaussian witness on a depth-1 multiplicative BGV circuit
(`q 0 = 101 < q 1 = 4095`, `101 ≡ 4095 [MOD 2]`, fair `±1` coin laws for secret, input errors, and
RLK errors, and nonzero non-constant product plaintext `1 + X`). -/
private example :
    let coinLaw :=
      (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun i => witnessCoinVal (ω i)
    witnessParams.q 0 < witnessParams.q 1 ∧
      witnessCircuit.evalPlain (zeroPadNat witnessInputs) ≠ 0 ∧
      (bgvLeveledDecodeErrorGame witnessParams coinLaw coinLaw coinLaw witnessInputs
        witnessCircuit
        (witnessCircuit.evalPlain (zeroPadNat witnessInputs))).succProbability < 1 := by
  have hsub : ∀ _i : Fin 2, HasSubgaussianMGF (fun x : Bool => (witnessCoinVal x : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_bgvLeveledDecodeErrorGame_le_of_subgaussian (B_in := 3)
    witnessParams (fun _ => PMF.uniformOfFintype Bool) witnessCoinVal 1
    (fun _ => PMF.uniformOfFintype Bool) witnessCoinVal 1
    (fun _ => PMF.uniformOfFintype Bool) witnessCoinVal 1
    hsub (fun _ => hsub) (fun _ => hsub) witnessInputs witnessCircuit (fun _ => by decide)
      witness_noise_guard
  have htail_lt :
      Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      (2 : ℝ≥0) *
        Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      (∑ j : Fin 1, (witnessParams.ksLen (j.val + 1) : ℝ≥0)) *
        Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) <
        1 := by
    have harg : -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -8 := by norm_num
    have hnn : (0 : ℝ) ≤ (2 : ℝ) * (2 * Real.exp (-8 : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    rw [harg, ← NNReal.coe_lt_coe]
    simp only [Fin.sum_univ_one, witnessParams, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
      Real.coe_toNNReal _ hnn]
    have hexp : (25 : ℝ) ≤ Real.exp 8 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have hinv : Real.exp (-8 : ℝ) ≤ 1 / 25 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp
    push_cast
    linarith
  have hne : witnessCircuit.evalPlain (zeroPadNat witnessInputs) ≠ 0 := by
    rw [witness_plain_eval]
    intro h0
    have := congrArg (fun p => p.coeffs 0) h0
    simp at this
  exact ⟨by decide, hne, lt_of_le_of_lt hle htail_lt⟩

/-- Non-degenerate exact `= 1` genuine modular wrap-around noise-overflow witness evaluated at the
true plaintext `witnessCircuit.evalPlain (zeroPadNat witnessInputs) = 1 + X`: shifting both fresh
input errors by `δ_e = 2047 • 1` modulo `q 1 = 4095` gives `2 * 2047 = 4094 ≡ -1 (mod 4095)`,
wrapping `(1, 1 + X)` to `(0, X)` whose circuit output is `1 ≠ 1 + X` (with randomized fair `±1`
coin secret, RLKs, and residual errors). -/
private example :
    let coinLaw :=
      (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun i => witnessCoinVal (ω i)
    let δ_e : Negacyclic ℤ 2 := (2047 : ℤ) • (1 : Negacyclic ℤ 2)
    (bgvLeveledDecodeErrorGame witnessParams coinLaw (coinLaw.map (δ_e + ·)) coinLaw
      witnessInputs witnessCircuit
      (witnessCircuit.evalPlain (zeroPadNat witnessInputs))).succProbability = 1 := by
  let δ_e : Negacyclic ℤ 2 := (2047 : ℤ) • (1 : Negacyclic ℤ 2)
  have hshift : ∀ idx : Fin 2, castPoly (q := witnessParams.q 1) ((2 : ℤ) • δ_e) =
      castPoly (q := witnessParams.q 1)
        (centerLiftPoly (witnessInputs' idx) - centerLiftPoly (witnessInputs idx)) := by
    intro idx
    fin_cases idx
    · decide
    · decide
  have hne : witnessCircuit.evalPlain (zeroPadNat witnessInputs') ≠
      witnessCircuit.evalPlain (zeroPadNat witnessInputs) := by
    rw [witness_plain_eval]
    intro h0
    have h1 := congrArg (fun p => p.coeffs 1) h0
    exact absurd h1 (by decide)
  refine succProbability_bgvLeveledDecodeErrorGame_noiseShift_eq_one (B_in := 3)
    witnessParams _ _ _ witnessInputs witnessInputs' δ_e hshift witnessCircuit _ hne
    (fun _ => by decide) witness_noise_guard witness_coin_support_zero (fun _ => ?_)
    (fun _ => witness_coin_support_zero)
  rw [PMF.toOuterMeasure_map_apply]
  simpa only [δ_e, Set.preimage_ofPred_eq, add_sub_cancel_left, Nat.cast_ofNat] using
    witness_coin_support_zero

end Cslib.Crypto.RLWE.BGV
