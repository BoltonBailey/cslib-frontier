/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear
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
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for CKKS BSGS Linear Transforms

Probabilistic approximate decoding-error bounds, independent sub-Gaussian specializations, and exact
`= 1` input-noise-shift sharpness for packed CKKS baby-step / giant-step (BSGS) linear transforms
(`RLWE.bsgsDiag`) on top of `CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b]):

1. **Decoding-error game** (`ckksBSGSDiagErrorGame`): samples an arbitrary RLWE secret `s` from
   `sLaw`, a uniform input mask `a_in`, an integer input error `e_in`, and independent uniform-mask
   rotation keys (via `RLWE.kskEncrypt` with `Nat.powMod`-reduced Galois exponents) for the
   `n₁ - 1` active baby steps `1 ≤ j < n₁` and `n₂ - 1` active giant steps `1 ≤ i < n₂`, filling
   the skipped `j = 0` and `i = 0` entries with caller-supplied `dummyBaby` and `dummyGiant`.
   Encrypts `msg` under `s` with `(a_in, e_in)`, evaluates `RLWE.bsgsDiag`, decrypts at scale `Δ`,
   and outputs `true` iff some slot `r : Fin (2 ^ m / 2)` exceeds `ε_out` from
   `(Δ : ℂ)⁻¹ * M_target.mulVec (embedInt msg) r`.
2. **Tail union bound and sub-Gaussian specialization**
   (`succProbability_ckksBSGSDiagErrorGame_le`,
   `succProbability_ckksBSGSDiagErrorGame_le_of_subgaussian`): feeds entrywise `ℓ_∞` tail bounds
   into `CKKS.bsgsDiag_approx_phase_and_error_le` and `CKKS.bsgsDiagApproxErrBound` (covering exact
   diagonals as `ε_diag = 0` with no duplicate exact/approximate theorem grid). Charges `δ_baby`
   only when `1 ≤ m ∧ q ≠ 1 ∧ 1 < n₁`, `δ_giant` only when `1 ≤ m ∧ q ≠ 1 ∧ 1 < n₂`, and charges
   `0` unconditionally at `m = 0` or `q = 1`. Specializes to independent sub-Gaussian coefficient
   laws (background: [Hoeffding1963], [Vershynin2018]) via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
   and `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`.
3. **Exact `= 1` noise-shift sharpness** (`succProbability_ckksBSGSDiagErrorGame_shift_eq_one`):
   shifting `inErrLaw` by any integer polynomial `shift` whose transformed slot value at `r₀`
   satisfies `ε_out + E_out / Δ < ‖(Δ : ℂ)⁻¹ * M_target.mulVec (embedInt shift) r₀‖` (while keeping
   `msg + shift` inside the no-wrap bound) forces exact failure probability `1`.

## Scope

* **Boundary regimes (`m = 0`, `q = 1`, `n₁ ≤ 1`, `n₂ ≤ 1`)**: at `m = 0`, `Fin (2 ^ 0 / 2)` is
  empty, so `ckksBSGSDiagErrorGame` returns `false` unconditionally and `succProbability = 0` with
  all error-law, modulus, scale, and budget hypotheses guarded by `1 ≤ m →`. At `q = 1`, `ZMod 1`
  is a `Subsingleton`, so every encrypted ciphertext and rotation key collapses identically to the
  zero-error tuple regardless of `e_in`, `e_baby`, and `e_giant`; accordingly all error-law,
  sub-Gaussian, and support hypotheses carry `q ≠ 1 →` guards (and `2 ≤ q ≤ 2 ^ (ℓ * b)` forces
  `ℓ ≠ 0 ∧ b ≠ 0` whenever `1 < n₁ ∨ 1 < n₂`). At `n₁ ≤ 1` no baby-step key-error tail is charged;
  at `n₂ ≤ 1` no giant-step key-error tail is charged. `dummyBaby` and `dummyGiant` at index `0`
  carry zero assumptions (ignored by `rotStep`'s `r = 0` branch), and `sLaw` ranges over arbitrary
  `Negacyclic (ZMod q) (2 ^ m)` with no norm bound.
* **Modulus and zero-proxy conventions**: `ckksBSGSDiagErrorGame` and the two upper-bound theorems
  take `[NeZero q]` because `PMF.uniformOfFintype` requires `Fintype (ZMod q)` even at `m = 0`
  (accordingly `hq` omits a redundant `0 < q`). `succProbability_ckksBSGSDiagErrorGame_shift_eq_one`
  omits both `[NeZero q]` and `1 ≤ m`, deriving `1 ≤ m` from `r₀ : Fin (2 ^ m / 2)` and `NeZero q`
  from `hnowrap`. Sub-Gaussian parameters `σ_* : ℝ≥0` take no positivity guard; at `σ = 0`, Lean's
  division yields `exp 0 = 1`, giving the trivial tail `2` per coordinate.
* **Relation to sibling modules**: probabilistic companion to
  `CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear`, reusing
  `ThresholdFHE.toOuterMeasure_bind_tail_le`, `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, and
  `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`. Variance-based propagation, computational RLWE
  security, circular security of rotation keys, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksBSGSDiagErrorGame`: probabilistic approximate decoding-error game for
  packed CKKS BSGS linear transforms with arbitrary shift-`0` dummy keys (reusing
  `Cslib.Crypto.RLWE.CKKS.bsgsDiagApproxErrBound` from `CKKS.BSGSLinear`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBSGSDiagErrorGame_le`: three-source tail union bound
  for `ckksBSGSDiagErrorGame`, charging `δ_baby` only for `1 < n₁` and `δ_giant` only for `1 < n₂`
  (and `0` at `m = 0` or `q = 1`).
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBSGSDiagErrorGame_le_of_subgaussian`: independent
  sub-Gaussian specialization across input error, active baby-step keys, and active giant-step keys.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBSGSDiagErrorGame_shift_eq_one`: exact `= 1` failure
  probability under an integer input-noise shift `shift` exceeding `ε_out + E_out / Δ` at slot `r₀`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.ThresholdFHE Cslib.Negacyclic
open Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for packed CKKS BSGS linear transforms: samples an
arbitrary secret `s` from `sLaw`, uniform input mask `a_in`, integer input error `e_in`, and
uniform-mask rotation keys (via `RLWE.kskEncrypt` with `Nat.powMod`-reduced Galois exponents) for
`1 ≤ j < n₁` and `1 ≤ i < n₂` (placing arbitrary `dummyBaby` and `dummyGiant` at index `0`);
encrypts `msg` with `(a_in, e_in)`, evaluates `RLWE.bsgsDiag`, decrypts at scale `Δ`, and outputs
`true` iff some slot `r` exceeds `ε_out` from `(Δ : ℂ)⁻¹ * M_target.mulVec (embedInt msg) r`. -/
@[expose] noncomputable def ckksBSGSDiagErrorGame {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ : ℕ) (Δ : ℝ)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : PMF (Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : PMF (Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ) : Game := do
  let s ← sLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e_in ← inErrLaw
  let a_baby ← PMF.uniformOfFintype (Fin (n₁ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
  let e_baby ← babyErrLaw
  let a_giant ← PMF.uniformOfFintype (Fin (n₂ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
  let e_giant ← giantErrLaw
  let babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ := fun j =>
    if h : j.val = 0 then dummyBaby
    else kskEncrypt b s
      (galoisAutomorph (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) s)
      (a_baby ⟨j.val - 1, by omega⟩) (e_baby ⟨j.val - 1, by omega⟩)
  let giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ := fun i =>
    if h : i.val = 0 then dummyGiant
    else kskEncrypt b s
      (galoisAutomorph (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
        (odd_powMod_five m (i.val * n₁)) s)
      (a_giant ⟨i.val - 1, by omega⟩) (e_giant ⟨i.val - 1, by omega⟩)
  let ct := CKKS.encrypt s a_in msg e_in
  let ct_out := bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag ct
  pure (decide (∃ r : Fin (2 ^ m / 2),
    ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct_out r -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖))

/-! ### 2. Shared Private Helpers -/

private theorem decrypt_bsgsDiag_approx_le {m q n₁ n₂ : ℕ} (hm : 1 ≤ m)
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_in B_ksk : ℕ) {Δ ε_diag B_msg B_out E_out : ℝ}
    (hΔ : 0 < Δ) (hq : (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s a_in : Negacyclic (ZMod q) (2 ^ m))
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (a_baby : Fin (n₁ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_baby : Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (a_giant : Fin (n₂ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_giant : Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he_baby : ∀ j k r, |(e_baby j k).coeffs r| ≤ (B_ksk : ℤ))
    (he_giant : ∀ i k r, |(e_giant i k).coeffs r| ≤ (B_ksk : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (msg err : Negacyclic ℤ (2 ^ m))
    (herr : ∀ r, |err.coeffs r| ≤ (B_in : ℤ))
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBout : ∀ r, ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤ B_out)
    (hEout : ∀ r, bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg
      (((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) r ≤ E_out)
    (hnowrap : B_out + E_out < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ := fun j =>
      if h : j.val = 0 then dummyBaby
      else kskEncrypt b s
        (galoisAutomorph (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) s)
        (a_baby ⟨j.val - 1, by omega⟩) (e_baby ⟨j.val - 1, by omega⟩)
    let giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ := fun i =>
      if h : i.val = 0 then dummyGiant
      else kskEncrypt b s
        (galoisAutomorph (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
          (odd_powMod_five m (i.val * n₁)) s)
        (a_giant ⟨i.val - 1, by omega⟩) (e_giant ⟨i.val - 1, by omega⟩)
    ‖decrypt (pow_ne_zero m two_ne_zero) Δ s
        (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag (CKKS.encrypt s a_in msg err)) r -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤ E_out / Δ := by
  let hd := pow_ne_zero m two_ne_zero
  intro babyKeys giantKeys
  let eB : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m) :=
    fun j => if h : j.val = 0 then 0 else e_baby ⟨j.val - 1, by omega⟩
  let eG : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m) :=
    fun i => if h : i.val = 0 then 0 else e_giant ⟨i.val - 1, by omega⟩
  obtain ⟨v_out, hph, herr_bd⟩ := bsgsDiag_approx_phase_and_error_le hn b ℓ B_ksk (fun _ => hq) s
    babyKeys giantKeys eB eG
    (fun _ j hj => by
      simp only [babyKeys, Nat.ne_of_gt hj, ↓reduceDIte, galoisAutomorph_powMod_five, eB]
      exact isKSK_kskEncrypt _ _ _ _ _)
    (fun _ i hi => by
      simp only [giantKeys, Nat.ne_of_gt hi, ↓reduceDIte, galoisAutomorph_powMod_five, eG]
      exact isKSK_kskEncrypt _ _ _ _ _)
    (fun _ j hj k idx => by
      simp only [Nat.ne_of_gt hj, ↓reduceDIte, eB]
      exact he_baby _ k idx)
    (fun _ i hi k idx => by
      simp only [Nat.ne_of_gt hi, ↓reduceDIte, eG]
      exact he_giant _ k idx)
    preDiag M_target happrox (CKKS.encrypt s a_in msg err) msg err
    (fun _ => CKKS.phase_encrypt s a_in msg err) hmsg
    (fun idx => norm_embedInt_le hd err (B := (B_in : ℝ)) (fun k => by exact_mod_cast herr k) idx)
  have herr_le (idx : Fin (2 ^ m / 2)) :
      ‖embedInt hd v_out idx - M_target.mulVec (embedInt hd msg) idx‖ ≤ E_out :=
    (herr_bd idx).trans (hEout idx)
  have hnw (k : Fin (2 ^ m)) : |(v_out.coeffs k : ℝ)| < (q : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx hm (Δ := 1) zero_le_one v_out _ hBout
      (fun idx => by simpa only [Complex.ofReal_one, one_mul] using herr_le idx) k).trans_lt
      (by linarith)
  exact decrypt_approx_error_le hd hΔ s _ v_out
    (fun idx => (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt hd msg) idx) hph hnw
    (fun idx => by
      have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      simpa only [← mul_assoc, mul_inv_cancel₀ hΔC, one_mul] using herr_le idx) r

private theorem toOuterMeasure_mat_tail_le {m k ℓ B : ℕ} {β : Type*}
    (μ : PMF (Fin (k - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (cont : (Fin (k - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)) → PMF β)
    (ev : Set β) {δ err : ℝ≥0}
    (hμ : 1 < k → μ.toOuterMeasure {e | ¬ ∀ j t r, |(e j t).coeffs r| ≤ (B : ℤ)} ≤ δ)
    (hc : ∀ e, (∀ j t r, |(e j t).coeffs r| ≤ (B : ℤ)) → (cont e).toOuterMeasure ev ≤ err) :
    (μ.bind cont).toOuterMeasure ev ≤ (((if 1 < k then δ else 0) + err : ℝ≥0) : ℝ≥0∞) := by
  by_cases hact : 1 < k
  · rw [ite_eq_left hact]
    exact toOuterMeasure_bind_tail_le μ cont _ ev (hμ hact) hc
  · rw [ite_eq_right hact, zero_add]
    exact PMF.toOuterMeasure_bind_le μ cont _ fun e =>
      hc e fun j => absurd j.isLt (by omega)

private theorem toOuterMeasure_ckksBSGSGame_le {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ B_in B_ksk : ℕ)
    (Δ : ℝ) (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : PMF (Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : PMF (Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg shift : Negacyclic ℤ (2 ^ m)) (ε_out : ℝ)
    (δ_in δ_baby δ_giant : ℝ≥0) (ev : Set Bool)
    (hin : q ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ ∀ r, |(e - shift).coeffs r| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbaby : q ≠ 1 → 1 < n₁ →
      babyErrLaw.toOuterMeasure {e | ¬ ∀ j k r, |(e j k).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hgiant : q ≠ 1 → 1 < n₂ →
      giantErrLaw.toOuterMeasure {e | ¬ ∀ i k r, |(e i k).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant)
    (hgood : ∀ (s a_in : Negacyclic (ZMod q) (2 ^ m)) (e_in : Negacyclic ℤ (2 ^ m))
        (a_baby : Fin (n₁ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
        (e_baby : Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m))
        (a_giant : Fin (n₂ - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
        (e_giant : Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)),
      (∀ r, |(e_in - shift).coeffs r| ≤ (B_in : ℤ)) →
      (∀ j k r, |(e_baby j k).coeffs r| ≤ (B_ksk : ℤ)) →
      (∀ i k r, |(e_giant i k).coeffs r| ≤ (B_ksk : ℤ)) →
      let babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ := fun j =>
        if h : j.val = 0 then dummyBaby
        else kskEncrypt b s
          (galoisAutomorph (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) s)
          (a_baby ⟨j.val - 1, by omega⟩) (e_baby ⟨j.val - 1, by omega⟩)
      let giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ := fun i =>
        if h : i.val = 0 then dummyGiant
        else kskEncrypt b s
          (galoisAutomorph (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
            (odd_powMod_five m (i.val * n₁)) s)
          (a_giant ⟨i.val - 1, by omega⟩) (e_giant ⟨i.val - 1, by omega⟩)
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s
          (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag (CKKS.encrypt s a_in msg e_in)) r -
          (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖) ∉ ev) :
    (ckksBSGSDiagErrorGame b ℓ n₁ n₂ Δ sLaw inErrLaw babyErrLaw giantErrLaw dummyBaby dummyGiant
      preDiag M_target msg ε_out).toOuterMeasure ev ≤
      ((if q ≠ 1 then
          δ_in + (if 1 < n₁ then δ_baby else 0) + (if 1 < n₂ then δ_giant else 0)
        else 0 : ℝ≥0) : ℝ≥0∞) := by
  simp only [ckksBSGSDiagErrorGame]
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [ite_eq_right (not_not.mpr rfl)]
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      PMF.toOuterMeasure_bind_le inErrLaw _ _ fun e_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_baby =>
      PMF.toOuterMeasure_bind_le babyErrLaw _ _ fun e_baby =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_giant =>
      PMF.toOuterMeasure_bind_le giantErrLaw _ _ fun e_giant => ?_
    change (PMF.pure _).toOuterMeasure ev ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    have hct1 : ∀ x y : Ciphertext (2 ^ m) 1, x = y := fun ⟨_, _⟩ ⟨_, _⟩ => by
      congr 1 <;> exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
    exact (congrArg (fun c : Ciphertext (2 ^ m) 1 =>
      decide (∃ r : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s c r -
          (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖) ∉ ev)
      (hct1 _ _)).mpr (hgood s a_in shift a_baby 0 a_giant 0 (by simp) (by simp) (by simp))
  · rw [ite_eq_left hq1]
    simp only [add_assoc]
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      toOuterMeasure_bind_tail_le inErrLaw _ _ ev (hin hq1) fun e_in he_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_baby =>
      toOuterMeasure_mat_tail_le babyErrLaw _ ev (hbaby hq1) fun e_baby he_b =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_giant =>
      (toOuterMeasure_mat_tail_le (err := 0) giantErrLaw _ ev (hgiant hq1) fun e_giant he_g => by
        change (PMF.pure _).toOuterMeasure ev ≤ 0
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
        exact hgood s a_in e_in a_baby e_baby a_giant e_giant he_in he_b he_g)
        |>.trans_eq (by rw [add_zero])

/-! ### 3. Union Bound, Sub-Gaussian Specialization, and Shift Sharpness -/

/-- Three-source tail union bound for `ckksBSGSDiagErrorGame` via
`CKKS.bsgsDiag_approx_phase_and_error_le` (covering exact diagonals at `ε_diag = 0`). At `m = 0`
or `q = 1` the failure probability is `0` with error-law hypotheses guarded by `1 ≤ m → q ≠ 1 →`;
baby-step and giant-step tails are charged only when `1 < n₁` and `1 < n₂` respectively;
`dummyBaby`, `dummyGiant`, and `sLaw` take no assumptions. -/
theorem succProbability_ckksBSGSDiagErrorGame_le {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ B_in B_ksk : ℕ)
    (hn : n₂ * n₁ = 2 ^ m / 2) (Δ : ℝ)
    (hq : 1 ≤ m → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (hΔ : 1 ≤ m → 0 < Δ)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : PMF (Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : PMF (Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg : Negacyclic ℤ (2 ^ m)) {ε_diag B_msg B_out E_out ε_out : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBout : ∀ r, ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤ B_out)
    (hEout : ∀ r, bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg
      (((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) r ≤ E_out)
    (hnowrap : 1 ≤ m → B_out + E_out < (q : ℝ) / 2)
    (hε : 1 ≤ m → E_out / Δ ≤ ε_out)
    (δ_in δ_baby δ_giant : ℝ≥0)
    (hin : 1 ≤ m → q ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbaby : 1 ≤ m → q ≠ 1 → 1 < n₁ →
      babyErrLaw.toOuterMeasure {e | ¬ ∀ j k r, |(e j k).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hgiant : 1 ≤ m → q ≠ 1 → 1 < n₂ →
      giantErrLaw.toOuterMeasure {e | ¬ ∀ i k r, |(e i k).coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant) :
    (ckksBSGSDiagErrorGame b ℓ n₁ n₂ Δ sLaw inErrLaw babyErrLaw giantErrLaw dummyBaby dummyGiant
      preDiag M_target msg ε_out).succProbability ≤
      if 1 ≤ m ∧ q ≠ 1 then
        δ_in + (if 1 < n₁ then δ_baby else 0) + (if 1 < n₂ then δ_giant else 0)
      else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_right (fun h => absurd h.1 (by decide))]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [ckksBSGSDiagErrorGame]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => ?_
    change (PMF.pure _).toOuterMeasure {true} ≤ 0
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists]
    exact fun r => r.elim0
  · simp only [Nat.succ_le_of_lt hm, true_and]
    refine Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_ckksBSGSGame_le b ℓ n₁ n₂ B_in B_ksk Δ sLaw inErrLaw babyErrLaw giantErrLaw
        dummyBaby dummyGiant preDiag M_target msg 0 ε_out δ_in δ_baby δ_giant {true}
        (fun hq1 => by simpa only [sub_zero] using hin hm hq1) (hbaby hm) (hgiant hm)
        fun s a_in e_in a_b e_b a_g e_g he_in he_b he_g => ?_
    dsimp only
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
    intro r
    exact (decrypt_bsgsDiag_approx_le hm hn b ℓ B_in B_ksk (hΔ hm)
      (fun h1 => ⟨NeZero.pos q, hq hm h1⟩) s a_in dummyBaby dummyGiant a_b e_b a_g e_g he_b he_g
      preDiag M_target happrox msg e_in (by simpa only [sub_zero] using he_in) hmsg hBout hEout
      (hnowrap hm) r).trans (hε hm)

/-- Independent sub-Gaussian tail specialization of `succProbability_ckksBSGSDiagErrorGame_le` via
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` (input error) and
`RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` (active baby-step and giant-step rotation keys). -/
theorem succProbability_ckksBSGSDiagErrorGame_le_of_subgaussian
    {m q : ℕ} [NeZero q] (b ℓ n₁ n₂ B_in B_ksk : ℕ)
    {Ω_in Ω_b Ω_g : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_g] [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    (hn : n₂ * n₁ = 2 ^ m / 2) (Δ : ℝ)
    (hq : 1 ≤ m → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (hΔ : 1 ≤ m → 0 < Δ)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_b : (Fin (n₁ - 1) × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : (Fin (n₂ - 1) × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg : Negacyclic ℤ (2 ^ m)) {ε_diag B_msg B_out E_out ε_out : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBout : ∀ r, ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤ B_out)
    (hEout : ∀ r, bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg
      (((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) r ≤ E_out)
    (hnowrap : 1 ≤ m → B_out + E_out < (q : ℝ) / 2)
    (hε : 1 ≤ m → E_out / Δ ≤ ε_out)
    (hsub_in : 1 ≤ m → q ≠ 1 →
      ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (hsub_b : 1 ≤ m → q ≠ 1 → 1 < n₁ →
      ∀ p, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b p).toMeasure)
    (hsub_g : 1 ≤ m → q ≠ 1 → 1 < n₂ →
      ∀ p, HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g p).toMeasure) :
    (ckksBSGSDiagErrorGame b ℓ n₁ n₂ Δ sLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      ((Probability.PMF.pi μ_b).map fun ω j k =>
        Negacyclic.ofCoeffs fun r => val_b (ω ((j, k), r)))
      ((Probability.PMF.pi μ_g).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => val_g (ω ((i, k), r)))
      dummyBaby dummyGiant preDiag M_target msg ε_out).succProbability ≤
      if 1 ≤ m ∧ q ≠ 1 then
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (if 1 < n₁ then
          Real.toNNReal ((((n₁ - 1) * ℓ * 2 ^ m : ℕ) : ℝ) *
            (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))
        else 0) +
        (if 1 < n₂ then
          Real.toNNReal ((((n₂ - 1) * ℓ * 2 ^ m : ℕ) : ℝ) *
            (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))
        else 0)
      else 0 :=
  succProbability_ckksBSGSDiagErrorGame_le b ℓ n₁ n₂ B_in B_ksk hn Δ hq hΔ sLaw _ _ _ dummyBaby
    dummyGiant preDiag M_target msg happrox hmsg hBout hEout hnowrap hε _ _ _
    (fun hm hq1 => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hm hq1))
    (fun hm hq1 h1 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_b val_b σ_b B_ksk (hsub_b hm hq1 h1))
    (fun hm hq1 h2 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyMatrixOfCoeffLaw_le μ_g val_g σ_g B_ksk (hsub_g hm hq1 h2))

/-- Exact `= 1` noise-shift sharpness for `ckksBSGSDiagErrorGame`: shifting `inErrLaw` by any
integer polynomial `shift` whose transformed slot at `r₀` satisfies
`ε_out + E_out / Δ < ‖(Δ : ℂ)⁻¹ * M_target.mulVec (embedInt shift) r₀‖` (with `msg + shift`
remaining inside `hnowrap`) forces every supported execution to exceed `ε_out` at `r₀`. Derives
`1 ≤ m` from `r₀` and `NeZero q` from `hnowrap`. -/
theorem succProbability_ckksBSGSDiagErrorGame_shift_eq_one {m q : ℕ} (b ℓ n₁ n₂ B_in B_ksk : ℕ)
    (hn : n₂ * n₁ = 2 ^ m / 2) (Δ : ℝ)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (hΔ : 0 < Δ)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : PMF (Fin (n₁ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : PMF (Fin (n₂ - 1) → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (dummyBaby dummyGiant : KeySwitchKey (2 ^ m) q ℓ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {ε_diag B_msg B_out E_out ε_out : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + shift) r‖ ≤ B_msg)
    (hBout : ∀ r,
      ‖M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) (msg + shift)) r‖ ≤ B_out)
    (hEout : ∀ r, bsgsDiagApproxErrBound hn b ℓ B_ksk M_target ε_diag B_msg
      (((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) r ≤ E_out)
    (hnowrap : B_out + E_out < (q : ℝ) / 2)
    (hshift : ε_out + E_out / Δ <
      ‖(Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) shift) r₀‖)
    (hin_supp : q ≠ 1 → ∀ e ∈ inErrLaw.support, ∀ r, |e.coeffs r| ≤ (B_in : ℤ))
    (hbaby_supp : q ≠ 1 → 1 < n₁ →
      ∀ e ∈ babyErrLaw.support, ∀ j k r, |(e j k).coeffs r| ≤ (B_ksk : ℤ))
    (hgiant_supp : q ≠ 1 → 1 < n₂ →
      ∀ e ∈ giantErrLaw.support, ∀ i k r, |(e i k).coeffs r| ≤ (B_ksk : ℤ)) :
    let _ : NeZero q := ⟨fun hq0 => by
      have hpos : 0 < n₂ * n₁ := hn ▸ Nat.zero_lt_of_lt r₀.isLt
      have hε0 : 0 ≤ ε_diag := (norm_nonneg _).trans
        (happrox ⟨0, Nat.pos_of_mul_pos_right hpos⟩ ⟨0, Nat.pos_of_mul_pos_left hpos⟩ r₀)
      have hE0 : 0 ≤ E_out := (bsgsDiagApproxErrBound_nonneg hn b ℓ B_ksk M_target hε0
        (fun _ => (norm_nonneg _).trans (hmsg r₀))
        (fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans (hEout r₀)
      have hB0 : 0 ≤ B_out := (norm_nonneg _).trans (hBout r₀)
      rw [hq0, Nat.cast_zero, zero_div] at hnowrap
      exact not_lt_of_ge (add_nonneg hB0 hE0) hnowrap⟩
    (ckksBSGSDiagErrorGame b ℓ n₁ n₂ Δ sLaw (inErrLaw.map fun e => e + shift) babyErrLaw
      giantErrLaw dummyBaby dummyGiant preDiag M_target msg ε_out).succProbability = 1 := by
  intro _
  have hm : 1 ≤ m := by
    have hr := r₀.isLt
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_ckksBSGSGame_le b ℓ n₁ n₂ B_in B_ksk Δ sLaw _ babyErrLaw giantErrLaw
      dummyBaby dummyGiant preDiag M_target msg shift ε_out 0 0 0 {false}
      (fun hq1 => by
        rw [PMF.toOuterMeasure_map_apply, ENNReal.coe_zero]
        simpa only [Set.preimage_ofPred_eq, add_sub_cancel_right] using
          (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support inErrLaw
            fun _ hx => not_not.mpr (hin_supp hq1 _ hx)).le)
      (fun hq1 h1 => (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support babyErrLaw
        fun _ hx => not_not.mpr (hbaby_supp hq1 h1 _ hx)).le)
      (fun hq1 h2 => (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support giantErrLaw
        fun _ hx => not_not.mpr (hgiant_supp hq1 h2 _ hx)).le)
      fun s a_in e_in a_b e_b a_g e_g he_in he_b he_g => ?_).trans (by simp)
  intro babyKeys giantKeys
  have hdec := decrypt_bsgsDiag_approx_le hm hn b ℓ B_in B_ksk hΔ (fun h1 => ⟨NeZero.pos q, hq h1⟩)
    s a_in dummyBaby dummyGiant a_b e_b a_g e_g he_b he_g preDiag M_target happrox
    (msg + shift) (e_in - shift) he_in hmsg hBout hEout hnowrap r₀
  have hct_eq :
      CKKS.encrypt s a_in msg e_in = CKKS.encrypt s a_in (msg + shift) (e_in - shift) := by
    rw [CKKS.encrypt_eq, CKKS.encrypt_eq]
    congr 1
    simp only [map_add, map_sub]
    ring
  let ct_out := bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys preDiag (CKKS.encrypt s a_in msg e_in)
  have hdec' : ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct_out r₀ -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) (msg + shift)) r₀‖ ≤
      E_out / Δ := by simpa only [ct_out, hct_eq] using hdec
  have hsplit : (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) (msg + shift)) r₀
      - (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r₀ =
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) shift) r₀ := by
    rw [map_add, Matrix.mulVec_add, Pi.add_apply, mul_add, add_sub_cancel_left]
  have hgt : ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) Δ s ct_out r₀ -
      (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r₀‖ := by
    have htri := norm_sub_le
      (decrypt (pow_ne_zero m two_ne_zero) Δ s ct_out r₀ -
        (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) msg) r₀)
      (decrypt (pow_ne_zero m two_ne_zero) Δ s ct_out r₀ -
        (Δ : ℂ)⁻¹ * M_target.mulVec (embedInt (pow_ne_zero m two_ne_zero) (msg + shift)) r₀)
    rw [sub_sub_sub_cancel_left, hsplit] at htri
    linarith
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨r₀, hgt⟩

/-! ### 4. Non-Circulant and Shift-Sharpness Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem exp_neg_18_le :
    Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
  rw [show -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -18 by norm_num, Real.exp_neg, one_div]
  have hpow : (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 18
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  exact inv_anti₀ (by norm_num) (by linarith)

private def witPreDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
  ![![(10 : ℤ) • 1, (3 : ℤ) • 1],
    ![Negacyclic.ofCoeffs ![0, 2, 0, 0, 0, 0, 0, 0], (1 : ℤ) • 1]]

private noncomputable def witM : Matrix (Fin 4) (Fin 4) ℂ :=
  let hd := pow_ne_zero 3 two_ne_zero
  Matrix.of fun r c =>
    let k := c - r
    embedInt hd (witPreDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)
      (r + ⟨k.val / 2 * 2, by omega⟩) + (1 / 100 : ℂ)

private def witMsg : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![100000, 10000, 0, 0, 0, 0, 0, 0]

private def witDummyBaby : KeySwitchKey 8 16777216 12 :=
  ⟨fun _ => ⟨Negacyclic.ofCoeffs ![999, 777, 555, 333, 111, 222, 444, 666],
    Negacyclic.ofCoeffs ![123, 456, 789, 321, 654, 987, 147, 258]⟩⟩

private def witDummyGiant : KeySwitchKey 8 16777216 12 :=
  ⟨fun _ => ⟨Negacyclic.ofCoeffs ![888, 666, 444, 222, 999, 111, 333, 555],
    Negacyclic.ofCoeffs ![987, 654, 321, 852, 741, 963, 159, 357]⟩⟩

private theorem wit_approx (i j : Fin 2) (r : Fin 4) :
    ‖embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag i j) r -
      witM (r - ⟨i.val * 2, by omega⟩) (r + ⟨j.val, by omega⟩)‖ ≤ (1 / 100 : ℝ) := by
  have hcr : (r + ⟨j.val, by omega⟩ : Fin 4) - (r - ⟨i.val * 2, by omega⟩) =
      ⟨i.val * 2 + j.val, by omega⟩ := by fin_cases i <;> fin_cases j <;> fin_cases r <;> decide
  simp [witM, hcr, show (i.val * 2 + j.val) / 2 = i.val by omega,
    show (i.val * 2 + j.val) % 2 = j.val by omega]

private theorem witM_entry_le (r c : Fin 4) :
    ‖witM r c‖ ≤ (![10, 3, 2, 1] : Fin 4 → ℝ) (c - r) + 1 / 100 := by
  have hpre (k : Fin 4) : ∑ t : Fin 8, ‖(mapPoly (Int.castRingHom ℂ)
      (witPreDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)).coeffs t‖ ≤
      (![10, 3, 2, 1] : Fin 4 → ℝ) k := by
    fin_cases k <;> norm_num [Fin.sum_univ_eight, witPreDiag, coeffs_mapPoly]
  exact (norm_add_le _ _).trans (add_le_add ((embedInt_apply (pow_ne_zero 3 two_ne_zero) _ _ ▸
    norm_canonicalEmbed_le_sum 8 _ _ _).trans (hpre (c - r))) (by norm_num))

private theorem witM_row_le (r : Fin 4) : ∑ c : Fin 4, ‖witM r c‖ ≤ 17 :=
  (Finset.sum_le_sum fun c _ => witM_entry_le r c).trans
    (by fin_cases r <;> norm_num [Fin.sum_univ_four])

private theorem witM_mulVec_le {v : Fin 4 → ℂ} {B : ℝ} (hv : ∀ c, ‖v c‖ ≤ B) (r : Fin 4) :
    ‖witM.mulVec v r‖ ≤ 17 * B :=
  (norm_sum_le Finset.univ fun c => witM r c * v c).trans
    (((Finset.sum_le_sum fun c _ => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hv c) (norm_nonneg _))).trans_eq
      (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (witM_row_le r) ((norm_nonneg _).trans (hv 0))))

private theorem wit_msg_le (r : Fin 4) :
    ‖embedInt (pow_ne_zero 3 two_ne_zero) witMsg r‖ ≤ (110000 : ℝ) :=
  (embedInt_apply (pow_ne_zero 3 two_ne_zero) witMsg r ▸ norm_canonicalEmbed_le_sum 8 _ _ r).trans
    (by norm_num [Fin.sum_univ_eight, witMsg, coeffs_mapPoly])

private theorem wit_noncirculant : witM 0 1 ≠ 0 ∧ witM 0 2 ≠ witM 2 0 := by
  refine ⟨by norm_num [witM, witPreDiag, embedInt_apply], fun heq => ?_⟩
  have hev (x : Fin 4) :
      embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) x = 2 * root 8 x := by
    rw [embedInt_apply (d := 8), canonicalEmbed_apply]
    simp [Fin.sum_univ_eight, witPreDiag, coeffs_mapPoly]
  rw [show witM 0 2 = embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) (2 : Fin 4) + 1 / 100
      from rfl,
    show witM 2 0 = embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) (0 : Fin 4) + 1 / 100
      from rfl, hev, hev] at heq
  exact absurd (root_injective (m := 3) (by decide)
    (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (add_right_cancel heq))) (by decide)

-- Witness 1 (Sub-Gaussian `< 1`, non-circulant `m = 3`, `N = 4` slots, `n₁ = n₂ = 2`): nonzero
-- garbage keys `witDummyBaby`/`witDummyGiant` at index `0`, uniform secret, fair `±1` coin errors
-- (`σ = 1, B_in = B_ksk = 5`), `q = 2 ^ 24`, `b = 2, ℓ = 12`, `Δ = 10⁵`, `ε_out = 7 / 10`.
private example :
    let inLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let keyLaw :=
      (Probability.PMF.pi fun _ : (Fin 1 × Fin 12) × Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω j k => Negacyclic.ofCoeffs fun r => witCoin (ω ((j, k), r))
    witM 0 1 ≠ 0 ∧ witM 0 2 ≠ witM 2 0 ∧
      (ckksBSGSDiagErrorGame (m := 3) (q := 16777216) 2 12 2 2 100000
        (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 8)) inLaw keyLaw keyLaw
        witDummyBaby witDummyGiant witPreDiag witM witMsg (7 / 10)).succProbability < 1 := by
  refine ⟨wit_noncirculant.1, wit_noncirculant.2,
    lt_of_le_of_lt (succProbability_ckksBSGSDiagErrorGame_le_of_subgaussian
      (m := 3) (q := 16777216) 2 12 2 2 5 5 rfl 100000 (fun _ _ => by decide) (fun _ => by norm_num)
      _ _ witCoin 1 _ witCoin 1 _ witCoin 1 witDummyBaby witDummyGiant witPreDiag witM witMsg
      (ε_diag := 1 / 100) (B_msg := 110000) (B_out := 1870000) (E_out := 70000)
      wit_approx wit_msg_le (fun r => by linarith [witM_mulVec_le wit_msg_le r]) (fun r => by
        have h01 := add_le_add (witM_entry_le r (r + 1)) (witM_entry_le r (r + 3))
        norm_num [bsgsDiagApproxErrBound, add_sub_cancel_left, finProdFinEquiv] at h01 ⊢
        linarith [show ∑ c : Fin (2 ^ 3 / 2), ‖witM r c‖ ≤ 17 from witM_row_le r])
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)) ?_⟩
  have he := exp_neg_18_le
  rw [ite_eq_left (by decide), ite_eq_left (by decide), ← NNReal.coe_lt_coe]
  push_cast at he ⊢
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at he ⊢
  rw [max_eq_left (by positivity)]
  linarith

-- Witness 2 (Exact `= 1` noise-shift sharpness, same `m = 3` non-circulant matrix & dummy keys):
-- fair `±1` coin errors (`B_in = B_ksk = 1`), shifting `inErrLaw` by `shift = (20000 : ℤ) • 1`
-- forces exact decoding failure probability `1` at `r₀ = 0` (`ε_out = 7 / 10`).
private example :
    let inLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witCoin (ω r)
    let keyLaw :=
      (Probability.PMF.pi fun _ : (Fin 1 × Fin 12) × Fin 8 => PMF.uniformOfFintype Bool).map
        fun ω j k => Negacyclic.ofCoeffs fun r => witCoin (ω ((j, k), r))
    (ckksBSGSDiagErrorGame (m := 3) (q := 16777216) 2 12 2 2 100000
      (PMF.uniformOfFintype (Negacyclic (ZMod 16777216) 8))
      (inLaw.map fun e => e + (20000 : ℤ) • 1) keyLaw keyLaw
      witDummyBaby witDummyGiant witPreDiag witM witMsg (7 / 10)).succProbability = 1 := by
  have hc (x : Bool) : |witCoin x| ≤ ((1 : ℕ) : ℤ) := by cases x <;> decide
  have hsh (r : Fin 4) :
      embedInt (pow_ne_zero 3 two_ne_zero) ((20000 : ℤ) • 1) r = (20000 : ℂ) := by
    rw [map_zsmul, map_one]
    simp
  have hms (r : Fin 4) :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (witMsg + (20000 : ℤ) • 1) r‖ ≤ (130000 : ℝ) := by
    rw [map_add, Pi.add_apply, hsh]
    linarith [norm_add_le (embedInt (pow_ne_zero 3 two_ne_zero) witMsg r) 20000, wit_msg_le r,
      show ‖(20000 : ℂ)‖ = 20000 by norm_num]
  have hmv0 : (14.04 - 2 : ℝ) * 20000 ≤
      ‖witM.mulVec (embedInt (pow_ne_zero 3 two_ne_zero) ((20000 : ℤ) • 1)) 0‖ := by
    have h2 : ‖embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) (2 : Fin 4)‖ ≤ 2 := by
      rw [embedInt_apply (d := 8)]
      exact (norm_canonicalEmbed_le_sum 8 _ _ (2 : Fin 4)).trans
        (by norm_num [Fin.sum_univ_eight, witPreDiag, coeffs_mapPoly])
    have heq : witM.mulVec (embedInt (pow_ne_zero 3 two_ne_zero) ((20000 : ℤ) • 1)) 0 =
        20000 * ((1404 / 100 : ℂ) +
          embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) (2 : Fin 4)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hsh, witM, Matrix.of_apply,
        witPreDiag]
      norm_num [embedInt_apply]
      rw [show (⟨2, by decide⟩ : Fin (2 ^ 3 / 2)) = (2 : Fin 4) from rfl]
      ring
    rw [heq, norm_mul, show ‖(20000 : ℂ)‖ = 20000 by norm_num]
    have htri := norm_sub_norm_le (1404 / 100 : ℂ)
      (-embedInt (pow_ne_zero 3 two_ne_zero) (witPreDiag 1 0) (2 : Fin 4))
    rw [sub_neg_eq_add, norm_neg, show ‖(1404 / 100 : ℂ)‖ = 1404 / 100 by norm_num] at htri
    linarith
  exact succProbability_ckksBSGSDiagErrorGame_shift_eq_one (m := 3) (q := 16777216) 2 12 2 2 1 1
    rfl 100000 (fun _ => by decide) (by norm_num) _ _ _ _ witDummyBaby witDummyGiant witPreDiag
    witM witMsg ((20000 : ℤ) • 1) (0 : Fin 4) (ε_diag := 1 / 100)
    (B_msg := 130000) (B_out := 2210000)
    (E_out := 20000) wit_approx hms (fun r => by linarith [witM_mulVec_le hms r]) (fun r => by
      have h01 := add_le_add (witM_entry_le r (r + 1)) (witM_entry_le r (r + 3))
      norm_num [bsgsDiagApproxErrBound, add_sub_cancel_left, finProdFinEquiv] at h01 ⊢
      linarith [show ∑ c : Fin (2 ^ 3 / 2), ‖witM r c‖ ≤ 17 from witM_row_le r])
    (by norm_num) (by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith)
    (fun _ _ he r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact hc (ω r))
    (fun _ _ _ he j k r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact hc (ω ((j, k), r)))
    (fun _ _ _ he i k r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact hc (ω ((i, k), r)))

end Cslib.Crypto.RLWE.CKKS
