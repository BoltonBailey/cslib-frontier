/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic BFV Decoding-Error Games for Oblivious RLWE Coefficient Expansion

Probabilistic decryption-failure games and exact noise-amplification sharpness for `m`-level
oblivious RLWE coefficient expansion (`CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion`)
over `Negacyclic (ZMod Q) (2 ^ m')` (background: [AngelChenLaineSetty2018], [FanVercauteren2012],
[Hoeffding1963], [LyubashevskyPeikertRegev2010], [Vershynin2018]):

1. **Decoding-error game (`expandDecodeErrorGame`):** samples an RLWE secret `z`, `m` Galois
   expansion keys via `expandKSKLaw`, a uniform mask `a`, and integer input noise `e_0` to form the
   compressed BFV ciphertext `⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) +
   castPoly e_0⟩` (matching `withKeyLaw`), runs `expand`, decrypts all `2 ^ m` outputs with
   `BFV.decrypt q z`, and checks whether any output deviates from `expected`.
2. **General and sub-Gaussian tail union bounds (`succProbability_expandDecodeErrorGame_le`,
   `succProbability_expandDecodeErrorGame_le_of_subgaussian`):** peels all `m` expansion keys in
   one step via `RLWE.toOuterMeasure_pi_kskLaw_bind_le` and combines with the input-noise tail to
   bound the expansion decoding-error probability by `m * ℓ * δ_ksk + δ_0`, then specializes to
   independent per-coefficient sub-Gaussian laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `2 ^ m`-amplified noise-shift failure sharpness
   (`succProbability_expandDecodeErrorGame_noiseShift_eq_one`):** characterizes when an integer
   input-noise shift `δ_poly` satisfying
   `castPoly δ_poly = queryScale q Q m • (castPoly (BFV.plainLift s_plain') - castPoly
   (BFV.plainLift s_plain))` forces `BFV.decrypt q z (expand hm b ksks ct_s j₀)` to recover the
   shifted constant plaintext `s_plain'.coeffs j₀ ≠ expected j₀` on every supported trace,
   yielding exact `succProbability = 1` (capturing both genuine `2 ^ m`-amplified noise overflow at
   the true target and `δ_poly = 0` target mismatch).

## Scope

* Because `expand_bfv_decrypt_eq` is independent of the secret norm, all three theorems accept an
  arbitrary `secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m'))` with no support or norm hypothesis.
* `expandDecodeErrorGame` requires `[NeZero Q]` (for `expandKSKLaw` and `PMF.uniformOfFintype`)
  and omits `[NeZero q]` (unneeded by `BFV.decrypt`). The three theorems derive `NeZero Q`
  internally from `hQodd : Odd Q` and retain only the essential `[NeZero q]`, `hQodd`, `hQ`,
  support, and decryption-margin hypotheses.
* At `m = 0`, `expandKSKLaw` samples zero keys, `(0 * ℓ : ℝ≥0) * δ_ksk = 0`, the `m ≠ 0 →` guard
  discharges the key-noise hypotheses vacuously, and `expand` returns the single unexpanded
  ciphertext, reducing the bound to `δ_0` (`hQodd` and `hQ` are inherited from
  `expand_bfv_decrypt_eq`). No positivity assumption is imposed on `σ_ksk, σ_0 : ℝ≥0`; at `σ = 0`,
  Lean's division-by-zero convention yields a valid trivial upper bound.
* Single-query computational indistinguishability from circular security and rank-1 Module-LWE
  lives in `CslibFrontier/Crypto/Computational/RLWE/CoeffExpansion.lean`; RNS/multi-key variants
  and asymptotic parameter families are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CoeffExpansion.expandDecodeErrorGame`: probabilistic BFV decoding-error game
  sampling `(z, ksks, a, e_0)`, running `m`-level `expand`, and checking whether any of the `2 ^ m`
  expanded ciphertexts fails to decrypt to `expected`.

## Main results

* `Cslib.Crypto.RLWE.CoeffExpansion.succProbability_expandDecodeErrorGame_le`: general tail union
  bound `(m * ℓ) * δ_ksk + δ_0` on `expandDecodeErrorGame.succProbability` at the true expanded
  constant plaintexts.
* `Cslib.Crypto.RLWE.CoeffExpansion.succProbability_expandDecodeErrorGame_le_of_subgaussian`:
  independent per-coefficient sub-Gaussian specialization across `kskErrLaw` and `inErrLaw`.
* `Cslib.Crypto.RLWE.CoeffExpansion.succProbability_expandDecodeErrorGame_noiseShift_eq_one`:
  exact probability-`1` failure under an input-noise shift `δ_poly` redirecting coefficient `j₀`
  away from `expected j₀`.

## References

Background references only.

* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], 2018 IEEE Symposium on Security and Privacy (SP),
  pp. 962--979, IEEE, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13--30.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology -- EUROCRYPT 2010, LNCS vol. 6110,
  pp. 1--23, Springer, 2010.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CoeffExpansion

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game and Outer-Measure Union Bound -/

/-- Probabilistic BFV decoding-error game for `m`-level oblivious RLWE coefficient expansion:
samples secret `z`, `m` expansion keys via `expandKSKLaw`, uniform mask `a`, and input noise `e_0`,
forms `ct_s = ⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0⟩`,
runs `expand`, and outputs `true` iff some `j : Fin (2 ^ m)` fails to decrypt to `expected j`. -/
@[expose] noncomputable def expandDecodeErrorGame {m m' q Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ)
    [NeZero Q] (secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (kskErrLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m')))
    (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (expected : Fin (2 ^ m) → Negacyclic (ZMod q) (2 ^ m')) : Game := do
  let z ← secretLaw
  let ksks ← expandKSKLaw hm ℓ b (kskErrLaw.map (castPoly (q := Q))) z
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m'))
  let e_0 ← inErrLaw
  let ct_s : Ciphertext (2 ^ m') Q :=
    ⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0⟩
  return decide (∃ j : Fin (2 ^ m), BFV.decrypt q z (expand hm b ksks ct_s j) ≠ expected j)

private theorem toOuterMeasure_expandGame_le {m m' q Q ℓ B_ksk : ℕ} (hm : m ≤ m') [NeZero Q]
    (b : ℕ) (secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (kskErrLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m')))
    (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (expected : Fin (2 ^ m) → Negacyclic (ZMod q) (2 ^ m'))
    (badIn : Set (Negacyclic ℤ (2 ^ m'))) {δ_ksk δ_0 : ℝ≥0}
    (hksk : m ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_0)
    (ev : Set Bool)
    (hgood : ∀ (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
      (a : Negacyclic (ZMod Q) (2 ^ m')) (e_0 : Negacyclic ℤ (2 ^ m')),
      IsExpandKey hm b z ksks B_ksk → e_0 ∉ badIn →
      decide (∃ j : Fin (2 ^ m), BFV.decrypt q z (expand hm b ksks
        ⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0⟩ j) ≠
          expected j) ∉ ev) :
    (expandDecodeErrorGame hm ℓ b secretLaw kskErrLaw inErrLaw s_plain expected).toOuterMeasure
        ev ≤
      (((m * ℓ : ℝ≥0) * δ_ksk + δ_0 : ℝ≥0) : ℝ≥0∞) := by
  simp only [expandDecodeErrorGame, pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun z => ?_
  simp only [expandKSKLaw, PMF.bind_map]
  have hsum : (∑ _r : Fin m, (ℓ : ℝ≥0) * δ_ksk) = (m * ℓ : ℝ≥0) * δ_ksk := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [← hsum]
  refine RLWE.toOuterMeasure_pi_kskLaw_bind_le (ι := Fin m) b B_ksk
    (fun _ => kskErrLaw) (fun _ => z) (fun r => stepAutomorph hm r z) (fun _ => δ_ksk)
    (fun r => hksk (Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt))) ev _ (errRest := δ_0)
    fun ks hks => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev 0 fun e_0 _ he_0 => ?_).trans
      (by simpa only [add_zero] using hin)
  have hnot : decide (∃ j : Fin (2 ^ m), BFV.decrypt q z (expand hm b (ExpandKey.mk ks)
      ⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0⟩ j) ≠
        expected j) ∉ ev := hgood z (ExpandKey.mk ks) a e_0 hks he_0
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 2. General, Sub-Gaussian, and Amplified Noise-Shift Theorems -/

/-- General decoding-error tail union bound for `expandDecodeErrorGame`: for `m ≤ m'`, odd
modulus `Q ≤ 2 ^ (ℓ * b)`, packed plaintext `s_plain` supported on indices `< 2 ^ m`, and
arbitrary `secretLaw`, if the expanded worst-case noise fits inside the BFV decryption margin,
then the probability that any of the `2 ^ m` expanded ciphertexts fails to decrypt to
`algebraMap (s_plain.coeffs j)` is at most `(m * ℓ) * δ_ksk + δ_0`. -/
theorem succProbability_expandDecodeErrorGame_le {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (kskErrLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m')))
    (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain.coeffs i = 0)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)) +
      (Q % q) * (q - 1)) < Q)
    {δ_ksk δ_0 : ℝ≥0}
    (hksk : m ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_0 : ℤ)} ≤ δ_0) :
    let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
    (expandDecodeErrorGame hm ℓ b secretLaw kskErrLaw inErrLaw s_plain
      (fun j => algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
        (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two hm) j)))).succProbability
      ≤ (m * ℓ : ℝ≥0) * δ_ksk + δ_0 := by
  let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_expandGame_le hm b secretLaw kskErrLaw inErrLaw s_plain _
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_0 : ℤ)} hksk hin {true}
      fun z ksks a e_0 hks he_0 => ?_)
  have hph : (⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) +
      castPoly e_0⟩ : Ciphertext (2 ^ m') Q).phase z =
      queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0 := by
    simp only [Ciphertext.phase]
    ring
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
  intro j
  obtain ⟨_, _, _, hdec_j⟩ := expand_bfv_decrypt_eq hm hQodd b hQ z ksks hks _ s_plain e_0
    hs_supp hph (not_not.mp he_0) hdec j
  exact hdec_j

/-- Independent per-coefficient sub-Gaussian specialization of
`succProbability_expandDecodeErrorGame_le`: when each coefficient of the expansion-key noise and
input noise is sub-Gaussian with variance proxies `σ_ksk ^ 2` and `σ_0 ^ 2`, the decoding-error
probability is at most
`(m * ℓ) * (2 ^ m' * 2 * exp (-(B_ksk + 1)² / (2 * σ_ksk²))) +
  2 ^ m' * 2 * exp (-(B_0 + 1)² / (2 * σ_0²))`. -/
theorem succProbability_expandDecodeErrorGame_le_of_subgaussian
    {m m' q Q ℓ B_ksk B_0 : ℕ} {Ω_ksk Ω_0 : Type*}
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    [Finite Ω_0] [MeasurableSpace Ω_0] [MeasurableSingletonClass Ω_0]
    (hm : m ≤ m') [NeZero q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (μ_ksk : Fin (2 ^ m') → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : m ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk r).toMeasure)
    (μ_0 : Fin (2 ^ m') → PMF Ω_0) (val_0 : Ω_0 → ℤ) (σ_0 : ℝ≥0)
    (hsub_0 : ∀ r,
      HasSubgaussianMGF (fun x => (val_0 x : ℝ)) (σ_0 ^ 2) (μ_0 r).toMeasure)
    (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain.coeffs i = 0)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)) +
      (Q % q) * (q - 1)) < Q) :
    let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
    (expandDecodeErrorGame hm ℓ b secretLaw
      ((Probability.PMF.pi μ_ksk).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_ksk (ω r))
      ((Probability.PMF.pi μ_0).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_0 (ω r))
      s_plain (fun j => algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
        (s_plain.coeffs
          (Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two hm) j)))).succProbability ≤
      (m * ℓ : ℝ≥0) * Real.toNNReal (((2 ^ m' : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) +
      Real.toNNReal (((2 ^ m' : ℕ) : ℝ) *
        (2 * Real.exp (-((B_0 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_0 : ℝ) ^ 2)))) :=
  let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
  succProbability_expandDecodeErrorGame_le hm hQodd b hQ secretLaw _ _ s_plain hs_supp hdec
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hm0))
    (toOuterMeasure_polyOfCoeffLaw_le μ_0 val_0 σ_0 B_0 hsub_0)

/-- Exact probability-`1` failure sharpness under an input-noise shift `δ_poly`: when `castPoly
δ_poly` equals `queryScale q Q m • (castPoly (BFV.plainLift s_plain') - castPoly (BFV.plainLift
s_plain))` for some `s_plain'` supported on `< 2 ^ m` that disagrees with `expected` at index `j₀`,
and `kskErrLaw` / `inErrLaw` are supported within `B_ksk` and `B_0` (around `δ_poly`) inside the
BFV decryption margin, every supported trace decrypts output `j₀` to `s_plain'.coeffs j₀ ≠
expected j₀`, forcing `succProbability = 1`. -/
theorem succProbability_expandDecodeErrorGame_noiseShift_eq_one {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (kskErrLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m')))
    (s_plain s_plain' : Negacyclic (ZMod q) (2 ^ m'))
    (expected : Fin (2 ^ m) → Negacyclic (ZMod q) (2 ^ m'))
    (δ_poly : Negacyclic ℤ (2 ^ m'))
    (hs'_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain'.coeffs i = 0)
    (hshift : castPoly (q := Q) δ_poly =
      queryScale q Q m • (castPoly (BFV.plainLift s_plain') - castPoly (BFV.plainLift s_plain)))
    (j₀ : Fin (2 ^ m))
    (hne : algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
      (s_plain'.coeffs (Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two hm) j₀)) ≠ expected j₀)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)) +
      (Q % q) * (q - 1)) < Q)
    (hksk : m ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |(e - δ_poly).coeffs i| ≤ (B_0 : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
    (expandDecodeErrorGame hm ℓ b secretLaw kskErrLaw inErrLaw s_plain expected).succProbability =
      1 := by
  let _ : NeZero Q := ⟨hQodd.pos.ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_expandGame_le hm b secretLaw kskErrLaw inErrLaw s_plain expected
    {e | ¬ ∀ i, |(e - δ_poly).coeffs i| ≤ (B_0 : ℤ)}
    (δ_ksk := 0) (δ_0 := 0) hksk hin {false} fun z ksks a e_0 hks he_0 => ?_).trans_eq
      (by simp only [mul_zero, add_zero, ENNReal.coe_zero])
  have hph : (⟨a, a * z + queryScale q Q m • castPoly (BFV.plainLift s_plain) +
      castPoly e_0⟩ : Ciphertext (2 ^ m') Q).phase z =
      queryScale q Q m • castPoly (BFV.plainLift s_plain') + castPoly (e_0 - δ_poly) := by
    have hdecomp : castPoly (q := Q) e_0 =
        castPoly (q := Q) δ_poly + castPoly (q := Q) (e_0 - δ_poly) := by
      rw [← map_add, add_sub_cancel]
    simp only [Ciphertext.phase, hdecomp, hshift, smul_sub]
    ring
  obtain ⟨_, _, _, hdec_j0⟩ := expand_bfv_decrypt_eq hm hQodd b hQ z ksks hks _ s_plain'
    (e_0 - δ_poly) hs'_supp hph (not_not.mp he_0) hdec j₀
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨j₀, hdec_j0.symm ▸ hne⟩

/-! ### 3. Concrete Non-Degenerate Witnesses (`m = m' = 2`, `q = 2`, `Q = 2 ^ 24 + 1`) -/

private def witSign (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 4) :=
  (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witSign (ω r)

private noncomputable def witSecretLaw : PMF (Negacyclic (ZMod 16777217) 4) :=
  witCoinPolyLaw.map (castPoly (q := 16777217))

private def witPlain : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![0, 1, 0, 1]

private def witExpected (j : Fin 4) : Negacyclic (ZMod 2) 4 :=
  algebraMap (ZMod 2) (Negacyclic (ZMod 2) 4)
    (witPlain.coeffs (Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two (le_refl 2)) j))

-- Witness 1 (`< 1` sub-Gaussian): `m = m' = 2` (`4` expanded ciphertexts), `q = 2`,
-- odd `Q = 2 ^ 24 + 1 = 16777217`, `b = 10, ℓ = 3`, nonzero `witPlain`, randomized `±1` secret,
-- and independent fair `±1` coin laws (`σ = 1`, `B = 7`) giving failure prob `≤ 56 / exp 32`.
private example :
    witPlain ≠ 0 ∧
    (expandDecodeErrorGame (m := 2) (m' := 2) (q := 2) (Q := 16777217) le_rfl 3 10
      witSecretLaw witCoinPolyLaw witCoinPolyLaw witPlain witExpected).succProbability < 1 := by
  have hne : witPlain ≠ 0 := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod 2) 4 => p.coeffs 1) h
    exact absurd h1 (by decide)
  have hle := succProbability_expandDecodeErrorGame_le_of_subgaussian
    (m := 2) (m' := 2) (q := 2) (Q := 16777217) (ℓ := 3) (B_ksk := 7) (B_0 := 7)
    le_rfl ⟨8388608, by decide⟩ 10 (by norm_num) witSecretLaw
    (fun _ => PMF.uniformOfFintype Bool) witSign 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.uniformOfFintype Bool) witSign 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witPlain (fun i hi => absurd hi (not_le.mpr i.isLt)) (by norm_num)
  refine ⟨hne, hle.trans_lt ?_⟩
  have h16 : (17 : ℝ) < Real.exp 16 := by linarith [Real.add_one_lt_exp (x := 16) (by norm_num)]
  have h32 : (56 : ℝ) < Real.exp 32 := by
    rw [show (32 : ℝ) = 16 + 16 by norm_num, Real.exp_add]
    nlinarith
  have harg : -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -32 := by norm_num
  rw [harg, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal _ (by positivity),
    Real.exp_neg]
  have hsum :
      (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) * ((((2 ^ 2 : ℕ) : ℝ) * (2 * (Real.exp 32)⁻¹))) +
        (((2 ^ 2 : ℕ) : ℝ) * (2 * (Real.exp 32)⁻¹))) = 56 / Real.exp 32 := by
    push_cast
    ring
  rw [hsum, div_lt_one (Real.exp_pos 32)]
  exact h32

-- Witness 2 (genuine `4`-fold amplified noise-overflow failure at the true expanded plaintexts):
-- same `m = m' = 2, q = 2, Q = 16777217, b = 10, ℓ = 3` parameters; adding `δ_poly = (2 ^ 21) • 1`
-- (magnitude `(Q - 1) / 8 < Q / 4`, strictly below single-ciphertext BFV failure) plus randomized
-- `±1` residual error and `±1` KSK noise flips expanded output `0` from `0` to `1` with prob `1`.
private example :
    let δ_poly : Negacyclic ℤ 4 := (2 ^ 21 : ℤ) • 1
    (∀ r : Fin 4, |δ_poly.coeffs r| < (16777217 / 4 : ℕ)) ∧
    (expandDecodeErrorGame (m := 2) (m' := 2) (q := 2) (Q := 16777217) le_rfl 3 10
      witSecretLaw witCoinPolyLaw (witCoinPolyLaw.map (· + δ_poly))
      witPlain witExpected).succProbability = 1 := by
  intro δ_poly
  have hsmall : ∀ r : Fin 4, |δ_poly.coeffs r| < (16777217 / 4 : ℕ) := fun r => by
    fin_cases r <;> decide
  refine ⟨hsmall, ?_⟩
  let s_plain' : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
  have hcop : Nat.Coprime (2 ^ 2) 16777217 := by decide
  have hinv : (2 ^ 2 : ZMod 16777217)⁻¹ * (2 ^ 2 : ZMod 16777217) = 1 := by
    rw [mul_comm]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one (2 ^ 2) hcop
  have hqs : queryScale 2 16777217 2 = (2 ^ 21 : ZMod 16777217) := by
    rw [queryScale, show (BFV.delta 16777217 2 : ZMod 16777217) =
      (2 ^ 2 : ZMod 16777217) * (2 ^ 21 : ZMod 16777217) by
      rw [show BFV.delta 16777217 2 = 2 ^ 2 * 2 ^ 21 by decide]
      push_cast
      rfl, ← mul_assoc, hinv, one_mul]
  have hdiff : castPoly (q := 16777217) (BFV.plainLift s_plain') -
      castPoly (q := 16777217) (BFV.plainLift witPlain) = 1 := by
    ext r
    fin_cases r <;> decide
  have hshift : castPoly (q := 16777217) δ_poly =
      queryScale 2 16777217 2 • (castPoly (BFV.plainLift s_plain') -
        castPoly (BFV.plainLift witPlain)) := by
    rw [hdiff, hqs]
    ext r
    fin_cases r <;> decide
  have hcoin : ∀ e ∈ witCoinPolyLaw.support, ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℤ) := fun e he r => by
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    change |witSign (ω r)| ≤ 1
    cases ω r <;> decide
  have hksk : witCoinPolyLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun e he => not_not.mpr (hcoin e he)).le
  have hin : (witCoinPolyLaw.map (· + δ_poly)).toOuterMeasure
      {e | ¬ ∀ i, |(e - δ_poly).coeffs i| ≤ (1 : ℤ)} ≤ 0 :=
    (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using not_not.mpr (hcoin e₀ he₀)).le
  have hne : algebraMap (ZMod 2) (Negacyclic (ZMod 2) 4)
      (s_plain'.coeffs (Fin.castLE (Nat.pow_le_pow_right Nat.zero_lt_two (le_refl 2)) 0)) ≠
      witExpected 0 := fun h => by
    have h0 := congrArg (fun p : Negacyclic (ZMod 2) 4 => p.coeffs 0) h
    exact absurd h0 (by decide)
  exact succProbability_expandDecodeErrorGame_noiseShift_eq_one
    (m := 2) (m' := 2) (q := 2) (Q := 16777217) (ℓ := 3) (B_ksk := 1) (B_0 := 1)
    le_rfl ⟨8388608, by decide⟩ 10 (by norm_num) witSecretLaw witCoinPolyLaw _
    witPlain s_plain' witExpected δ_poly (fun i hi => absurd hi (not_le.mpr i.isLt))
    hshift 0 hne (by norm_num) (fun _ => hksk) hin

end Cslib.Crypto.RLWE.CoeffExpansion
