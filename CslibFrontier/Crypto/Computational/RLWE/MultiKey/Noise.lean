/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Scheme-Agnostic Multi-Key RLWE Relinearization-Key Law and Outer-Measure Bind Bounds

Shared low-fan-out probabilistic helpers for `n`-party CRS-based multi-key RLWE decoding-error
games over `Negacyclic (ZMod q) d`, independent of the plaintext encoding (BFV, CKKS, etc.)
(background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]):

1. **Relinearization-key sampling law and certification** (`mkRelinKeysLaw`,
   `isMKRelinKey_of_kskEncrypt`): samples `n`-party CRS relinearization keys at arbitrary noise
   scale `η` via `kskEncrypt` from caller-supplied error laws `(ebLaw, edLaw, efLaw)` (scaling
   each error polynomial by `(η : ℤ) • _`) and certifies `IsMKRelinKey η`.
2. **Scheme-agnostic outer-measure bind bounds** (`toOuterMeasure_mkAdd_bind_le`,
   `toOuterMeasure_mkMul_bind_le`): peels the uniform masks, uniform CRS vectors, `PMF.iid`
   smudging polynomials from `ThresholdFHE.polyUniformPMF d B_sm`, and two or seven error/secret
   tail events for multi-key addition and relinearized-multiplication games.

## Scope

* All definitions and theorems live over
  `CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic` and `CslibFrontier.Probability.IID`,
  with no direct scheme imports; in particular neither `MultiKey.BFV` nor `MultiKey.BFVNoise` is
  imported.
* Sub-Gaussian tail specialization is provided separately in
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkRelinKeysLaw`: sampling law for `n`-party multi-key RLWE
  relinearization keys at noise scale `η` over shared CRS vectors `(a, a')`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.isMKRelinKey_of_kskEncrypt`: certifies `IsMKRelinKey η` for
  a party's relinearization key constructed via `kskEncrypt` with `(η : ℤ)`-scaled errors.
* `Cslib.Crypto.RLWE.MultiKey.mem_support_iid_polyUniform`: extracts entrywise `ℓ_∞` bounds
  `≤ B_sm` for every tuple in the support of `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n`.
* `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_mkAdd_bind_le`: two-tail outer-measure bind bound
  for multi-key addition games with uniform masks and `PMF.iid` smudging polynomials.
* `Cslib.Crypto.RLWE.MultiKey.toOuterMeasure_mkMul_bind_le`: seven-tail outer-measure bind bound
  for multi-key multiplication games with secret, randomness, relinearization-key error, and input
  error laws, uniform CRS/mask vectors, and `PMF.iid` smudging polynomials.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology -- EUROCRYPT 2012,
  Lecture Notes in Computer Science 7237, pp. 483--501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology -- CRYPTO
  2018, Lecture Notes in Computer Science 10991, pp. 565--596, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Probability
open scoped ENNReal NNReal

/-- Sampling law for `n`-party multi-key RLWE relinearization keys at noise scale `η` over shared
CRS vectors `(a, a')`: draws error tuples `eb ← ebLaw`, `ed ← edLaw`, `ef ← efLaw`, scales each
error polynomial by `(η : ℤ)`, and forms each party's `MKRelinKey` via `kskEncrypt`. -/
@[expose] noncomputable def mkRelinKeysLaw {n d q ℓ : ℕ} (η b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Fin n → Negacyclic ℤ d)
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d)) :
    PMF (Fin n → MKRelinKey d q ℓ) :=
  ebLaw.bind fun eb =>
    edLaw.bind fun ed =>
      efLaw.bind fun ef =>
        _root_.PMF.pure fun i =>
          { bVec := fun k =>
              ((kskEncrypt b (castPoly (s i)) 0 a fun j => (η : ℤ) • eb i j).entries k).body
            dVec := fun k =>
              ((kskEncrypt b (castPoly (r i)) (castPoly (s i)) a
                fun j => (η : ℤ) • ed i j).entries k).body
            fVec := fun k =>
              ((kskEncrypt b (castPoly (s i)) (castPoly (r i)) a'
                fun j => (η : ℤ) • ef i j).entries k).body }

/-- Certifies `IsMKRelinKey η` for a party's relinearization key constructed from `kskEncrypt` over
shared CRS vectors `(a, a')` with `(η : ℤ)`-scaled error polynomials. -/
theorem isMKRelinKey_of_kskEncrypt {d q ℓ : ℕ} (η b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Negacyclic (ZMod q) d)
    (eb ed ef : Fin ℓ → Negacyclic ℤ d) :
    IsMKRelinKey η b a a' s r
      { bVec := fun k => ((kskEncrypt b s 0 a fun j => (η : ℤ) • eb j).entries k).body
        dVec := fun k => ((kskEncrypt b r s a fun j => (η : ℤ) • ed j).entries k).body
        fVec := fun k => ((kskEncrypt b s r a' fun j => (η : ℤ) • ef j).entries k).body }
      eb ed ef :=
  ⟨isKSK_kskEncrypt b s 0 a _, isKSK_kskEncrypt b r s a _, isKSK_kskEncrypt b s r a' _⟩

/-- Every tuple in the support of `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n` has all
coefficients bounded in absolute value by `B_sm`. -/
theorem mem_support_iid_polyUniform {n d B_sm : ℕ} {e_sm : Fin n → Negacyclic ℤ d}
    (h : e_sm ∈ (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).support) :
    ∀ i : Fin n, ∀ l : Fin d, |(e_sm i).coeffs l| ≤ (B_sm : ℤ) := fun i l =>
  (ThresholdFHE.mem_support_polyUniformPMF d B_sm (e_sm i)).mp
    ((Probability.PMF.mem_support_iid_iff _ e_sm).mp h i) l

/-- Two-tail outer-measure bind bound for multi-key addition games with uniform masks, two error
laws `errLaw₁, errLaw₂`, and independent `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n` smudging
polynomials. -/
theorem toOuterMeasure_mkAdd_bind_le {n d q B₁ B₂ B_sm : ℕ} {β : Type*} [NeZero q]
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d)) (ev : Set β) (δ₁ δ₂ : ℝ≥0)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (f : (Fin n → Negacyclic (ZMod q) d) → Negacyclic (ZMod q) d → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → β)
    (hgood : ∀ s a₁ a₂ e₁ e₂ e_sm, (∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) →
      (∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s a₁ a₂ e₁ e₂ e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
        (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
          errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (f s a₁ a₂ e₁ e₂ e_sm)).toOuterMeasure ev ≤ (δ₁ + δ₂ : ℝ≥0) := by
  rw [ENNReal.coe_add]
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₁ _
    {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ev (δ₂ : ℝ≥0∞) fun e₁ _ he₁ => ?_).trans (by gcongr)
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₂ _
    {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ev 0 fun e₂ _ he₂ => ?_).trans
      (by simpa only [add_zero] using hδ₂)
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hb
  obtain ⟨e_sm, hsm, hbe⟩ := hb
  rw [_root_.PMF.mem_support_pure_iff] at hbe
  exact hbe ▸ hgood s a₁ a₂ e₁ e₂ e_sm (not_not.mp he₁) (not_not.mp he₂)
    (mem_support_iid_polyUniform hsm)

/-- Seven-tail outer-measure bind bound for multi-key multiplication games with secret,
randomness, three relinearization-key error, and two input error laws, uniform CRS/mask vectors,
and independent `PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n` smudging polynomials. -/
theorem toOuterMeasure_mkMul_bind_le {n d q ℓ B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ}
    {β : Type*} [NeZero q] (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ d))
    (errLaw₁ errLaw₂ : PMF (Negacyclic ℤ d))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ d))
    (ev : Set β) (δ_s δ_r δ₁ δ₂ δ_b δ_d δ_f : ℝ≥0)
    (hδs : secretLaw.toOuterMeasure {s | ¬ ∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)} ≤ δ_s)
    (hδr : randLaw.toOuterMeasure {r | ¬ ∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)} ≤ δ_r)
    (hδ₁ : errLaw₁.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hδ₂ : errLaw₂.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hδb : ebLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_b : ℤ)} ≤ δ_b)
    (hδd : edLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_d : ℤ)} ≤ δ_d)
    (hδf : efLaw.toOuterMeasure {e | ¬ ∀ i k l, |(e i k).coeffs l| ≤ (B_f : ℤ)} ≤ δ_f)
    (f : (Fin n → Negacyclic ℤ d) → (Fin n → Negacyclic ℤ d) →
      (Fin ℓ → Negacyclic (ZMod q) d) → (Fin ℓ → Negacyclic (ZMod q) d) →
      (Fin n → Fin ℓ → Negacyclic ℤ d) → (Fin n → Fin ℓ → Negacyclic ℤ d) →
      (Fin n → Fin ℓ → Negacyclic ℤ d) → Negacyclic (ZMod q) d → Negacyclic (ZMod q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → β)
    (hgood : ∀ s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm,
      (∀ i l, |(s i).coeffs l| ≤ (B_s : ℤ)) → (∀ i l, |(r i).coeffs l| ≤ (B_r : ℤ)) →
      (∀ i k l, |(eb i k).coeffs l| ≤ (B_b : ℤ)) → (∀ i k l, |(ed i k).coeffs l| ≤ (B_d : ℤ)) →
      (∀ i k l, |(ef i k).coeffs l| ≤ (B_f : ℤ)) → (∀ l, |e₁.coeffs l| ≤ (B₁ : ℤ)) →
      (∀ l, |e₂.coeffs l| ≤ (B₂ : ℤ)) → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      f s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm ∉ ev) :
    (secretLaw.bind fun s => randLaw.bind fun r =>
      (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a =>
        (Probability.PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a' =>
          ebLaw.bind fun eb => edLaw.bind fun ed => efLaw.bind fun ef =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
              (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
                errLaw₁.bind fun e₁ => errLaw₂.bind fun e₂ =>
                  (Probability.PMF.iid (ThresholdFHE.polyUniformPMF d B_sm) n).bind fun e_sm =>
                    _root_.PMF.pure (f s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm)).toOuterMeasure ev ≤
      (δ_s + δ_r + δ₁ + δ₂ + δ_b + δ_d + δ_f : ℝ≥0) := by
  simp only [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    ((δ_r : ℝ≥0∞) + δ_b + δ_d + δ_f + δ₁ + δ₂) fun s _ hs => ?_).trans
      ((add_le_add hδs le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add randLaw _ _ ev
    ((δ_b : ℝ≥0∞) + δ_d + δ_f + δ₁ + δ₂) fun r _ hr => ?_).trans
      ((add_le_add hδr le_rfl).trans_eq (by ac_rfl))
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a' => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add ebLaw _ _ ev
    ((δ_d : ℝ≥0∞) + δ_f + δ₁ + δ₂) fun eb _ heb => ?_).trans
      ((add_le_add hδb le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add edLaw _ _ ev
    ((δ_f : ℝ≥0∞) + δ₁ + δ₂) fun ed _ hed => ?_).trans
      ((add_le_add hδd le_rfl).trans_eq (by ac_rfl))
  refine (Probability.PMF.toOuterMeasure_bind_le_add efLaw _ _ ev
    ((δ₁ : ℝ≥0∞) + δ₂) fun ef _ hef => ?_).trans
      ((add_le_add hδf le_rfl).trans_eq (by ac_rfl))
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a₂ => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₁ _ _ ev (δ₂ : ℝ≥0∞)
    fun e₁ _ he₁ => ?_).trans (add_le_add hδ₁ le_rfl)
  refine (Probability.PMF.toOuterMeasure_bind_le_add errLaw₂ _ _ ev 0
    fun e₂ _ he₂ => ?_).trans (by simpa only [add_zero] using hδ₂)
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hb
  obtain ⟨e_sm, hsm, hbe⟩ := hb
  rw [_root_.PMF.mem_support_pure_iff] at hbe
  exact hbe ▸ hgood s r a a' eb ed ef a₁ a₂ e₁ e₂ e_sm (not_not.mp hs) (not_not.mp hr)
    (not_not.mp heb) (not_not.mp hed) (not_not.mp hef) (not_not.mp he₁) (not_not.mp he₂)
    (mem_support_iid_polyUniform hsm)

end Cslib.Crypto.RLWE.MultiKey
