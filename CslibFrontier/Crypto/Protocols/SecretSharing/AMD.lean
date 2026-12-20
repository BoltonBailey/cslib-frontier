/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.AMDCode
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Cslib.Crypto.Protocols.SecretSharing.Shamir

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Cheater-Detecting and Honest-Majority Robust Secret Sharing via AMD Codes

Generic compiler upgrading any additive linear secret sharing scheme — including Shamir threshold
secret sharing, arbitrary `MonotoneSpanProgram` linear secret sharing schemes, and
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`s with additive reconstruction — with a strong
AMD code (`Cslib.Crypto.Primitives.AMDCode`) into a cheater-detecting secret sharing scheme against
randomized static-corruption, share-dependent (non-rushing) adversaries
([CramerDodisFehrPadroWichs2008], Section 3, Definition 4 & Theorem 3, pp. 478–479), together with
an original order-independent honest-majority (`2t < n`, and `|I| + t < n` for exact bounds) robust
Shamir reconstruction motivated by the prose remark in Section 3 (p. 479).

In the adversary model here, a fixed coalition `I` is chosen before sharing (static corruption),
observes only `I`'s shares, and outputs replacement shares for `I` as a randomized function of them
(share-dependent), without seeing any honest party's share first (non-rushing); honest parties'
shares are left unchanged. All randomized distributions are modeled semantically via `PMF`, and
`robustShamirReconstructUnique` extracts the unique candidate secret via `Function.extend` over
`Set.singleton`; no executable algorithm or running-time bound is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.AMD.tamperShares`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shareOffset`: replacement of coalition `I`'s shares
  and the induced additive share offset.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirVecShare`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirVecReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMDShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMDReconstruct`: coordinatewise Shamir + AMD
  secret sharing.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.mspVecShare`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspVecReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMDShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMDReconstruct`: coordinatewise
  `MonotoneSpanProgram` + AMD secret sharing.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.candidateSecrets`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamirReconstructUnique`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.tamperedShamirAMDDist`: order-independent
  honest-majority (`2t < n`) robust Shamir reconstruction and tampered share distribution.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.AMD.linearAMD_view_indist_core`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.linearAMD_tamperedJointDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.linearAMD_cheaterDetecting_core`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.linearAMD_cheaterDetecting_nonBot_core`: abstract
  LSSS + AMD perfect privacy, joint shift/decoding factorization, cheater detection, and strict
  non-`⊥` refinement.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMD_correct`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMD_view_indist`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirAMD_cheaterDetecting`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.shamirCdfpwAMD_cheaterDetecting`: Shamir + AMD
  correctness, privacy, cheater detection, and `cdfpwVecAMD` specialization.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.linearView_pi_eq_of_not_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMD_correct`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMD_view_indist`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.mspAMD_cheaterDetecting`: general
  `MonotoneSpanProgram` + AMD correctness, privacy, and cheater detection.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.accessSchemeAMD_view_indist`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.accessSchemeAMD_cheaterDetecting`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.accessSchemeAMD_cheaterDetecting_nonBot`: bridge to
  source-class `AccessScheme`s.
* `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamirReconstructUnique_eq_some_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamirReconstructUnique_honest`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamirReconstructUnique_honest_on_support`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamir_wrong_secret_immune`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamir_security_exact`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamir_security_sharp`,
  `Cslib.Crypto.Protocols.SecretSharing.AMD.robustShamirCdfpw_security_sharp`: honest correctness,
  deterministic wrong-secret immunity, and sharp honest-majority union bounds
  `(n.choose (t + 1) - (n - |I|).choose (t + 1)) * δ ≤
  (n.choose (t + 1) - (n - t).choose (t + 1)) * δ`.

## References

* [R. Cramer, Y. Dodis, S. Fehr, C. Padró, and D. Wichs, *Detection of Algebraic Manipulation with
  Applications to Robust Secret Sharing and Fuzzy Extractors*][CramerDodisFehrPadroWichs2008].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.AMD

open scoped BigOperators ENNReal
open Cslib.Probability
open Cslib.Probability.PMF
open Cslib.Crypto.Primitives
open Cslib.Crypto.Primitives.AMDCode
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Circuits

/-! ### 1. Generic LSSS + AMD Cheater-Detecting Core -/

/-- Replace coalition `I`'s shares in a full share profile `σ` with forged shares `v'`. -/
@[expose] def tamperShares {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    (I : Finset Party) (σ : (i : Party) → Share i)
    (v' : (i : I) → Share i.val) (i : Party) : Share i :=
  if hi : i ∈ I then v' ⟨i, hi⟩ else σ i

/-- Additive share offset induced by replacing `v` on `I` with `v'`, extended by `0` outside `I`. -/
@[expose] def shareOffset {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    [∀ i, AddCommGroup (Share i)]
    (I : Finset Party) (v v' : (i : I) → Share i.val) (i : Party) : Share i :=
  if hi : i ∈ I then v' ⟨i, hi⟩ - v ⟨i, hi⟩ else 0

/-- Tampering `σ` on `I` equals adding `shareOffset I (σ|_I) v'` pointwise. -/
theorem tamperShares_eq_add_shareOffset {Party : Type*} [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (I : Finset Party) (σ : (i : Party) → Share i) (v' : (i : I) → Share i.val) :
    tamperShares I σ v' = fun i => σ i + shareOffset I (fun j : I => σ j.val) v' i := by
  ext i
  by_cases hi : i ∈ I <;> simp [tamperShares, shareOffset, hi]

/-- Tampering on `I` leaves every party outside `I` unmodified. -/
@[simp]
theorem tamperShares_eq_of_notMem {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    (I : Finset Party) (σ : (i : Party) → Share i) (v' : (i : I) → Share i.val)
    {i : Party} (hi : i ∉ I) :
    tamperShares I σ v' i = σ i := by
  simp [tamperShares, hi]

/-- **Generic LSSS + AMD Perfect Privacy:** if unauthorized coalition `I`'s share view is
independent of the codeword `c`, then the compiled LSSS + AMD view is independent of `s`. -/
theorem linearAMD_view_indist_core
    {S G Rand Party : Type*} [AddCommGroup G] {Share : Party → Type*}
    (C : AMDCode S G) (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (I : Finset Party)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.val) =
        randDist.map (fun r (i : I) => share r 0 i.val))
    (s₀ s₁ : S) :
    ((C.encode s₀).bind fun c => randDist.map fun r => share r c).map (fun σ (i : I) => σ i.val) =
      ((C.encode s₁).bind fun c => randDist.map fun r => share r c).map
        (fun σ (i : I) => σ i.val) := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hpriv, PMF.bind_const]

/-- **Joint-distribution factorization of LSSS + AMD tampering:** for an additive reconstruction
`reconstruct A`, a coalition `I` whose view is codeword-independent, and a static-corruption,
share-dependent (non-rushing) adversary `adv` on `I`, the joint law of the induced codeword shift
`Δ` and the tampered decoding factors as: sample `I`'s view `v` of a sharing of `0`, sample
`v' ← adv v`, then independently sample `c ← C.encode s` and output
`(Δ v v', C.decode (c + Δ v v'))`. -/
theorem linearAMD_tamperedJointDist_eq
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.val) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.val) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.val) =
        randDist.map (fun r (i : I) => share r 0 i.val))
    (s : S)
    (adv : ((i : I) → Share i.val) → PMF ((i : I) → Share i.val)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.val)).map fun v' =>
        (reconstruct A (fun i : A => shareOffset I (fun j : I => share r c j.val) v' i.val),
          C.decode (reconstruct A (fun i : A =>
            tamperShares I (share r c) v' i.val)))) =
      (randDist.map (fun r (j : I) => share r 0 j.val)).bind fun v =>
        (adv v).bind fun v' =>
          (C.encode s).map fun c =>
            (reconstruct A (fun i : A => shareOffset I v v' i.val),
              C.decode (c + reconstruct A (fun i : A => shareOffset I v v' i.val))) := by
  have hshift (c : G) (r : Rand) (v' : (i : I) → Share i.val) :
      reconstruct A (fun i : A => tamperShares I (share r c) v' i.val) =
        c + reconstruct A (fun i : A => shareOffset I (fun j : I => share r c j.val) v' i.val) := by
    simpa only [tamperShares_eq_add_shareOffset, hrec, Pi.add_def] using
      hadd (fun i : A => share r c i.val)
        (fun i : A => shareOffset I (fun j : I => share r c j.val) v' i.val)
  simp_rw [hshift]
  trans ((C.encode s).bind fun c => (randDist.map (fun r (j : I) => share r 0 j.val)).bind fun v =>
      (adv v).map fun v' => (reconstruct A (fun i : A => shareOffset I v v' i.val),
        C.decode (c + reconstruct A (fun i : A => shareOffset I v v' i.val))))
  · refine congrArg _ (funext fun c => ?_)
    rw [← hpriv c, PMF.bind_map]
    rfl
  · simp only [PMF.map, Function.comp_def]
    pmf_swap

/-- **Generic LSSS + Strong AMD Cheater Detection** ([CramerDodisFehrPadroWichs2008], Section 3,
Theorem 3 & Definition 4, pp. 478–479): for any additive reconstruction `reconstruct A`,
unauthorized coalition `I` with codeword-independent view distribution (not necessarily uniform,
and not requiring `I ⊆ A`), strong `δ`-AMD code `C`, secret `s`, and randomized static-corruption,
share-dependent (non-rushing) adversary `adv` observing only `I`'s shares, the tampered
reconstruction outputs a forged secret with probability at most `δ`. (The paper calls this
property "`δ`-robust secret sharing" allowing absent honest shares `⊥` in `S̃`; here we fix a
qualified reconstructing coalition `A`, matching §3 p. 478, and say "cheater-detecting" to
distinguish it from non-`⊥` recovery in §5.) -/
theorem linearAMD_cheaterDetecting_core
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) {δ : ℝ≥0∞} (hC : C.IsStrongAMD δ)
    (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.val) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.val) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.val) =
        randDist.map (fun r (i : I) => share r 0 i.val))
    (s : S)
    (adv : ((i : I) → Share i.val) → PMF ((i : I) → Share i.val)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.val)).map fun v' =>
        C.decode (reconstruct A (fun i : A =>
          tamperShares I (share r c) v' i.val))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  have h := congrArg (PMF.map Prod.snd)
    (linearAMD_tamperedJointDist_eq C randDist share reconstruct A I hadd hrec hpriv s adv)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  rw [h]
  exact toOuterMeasure_bind_le _ _ _ fun _ => toOuterMeasure_bind_le _ _ _ fun _ =>
    (PMF.toOuterMeasure_map_apply ..).symm ▸ hC s _

/-- **Non-`⊥` Refinement of Generic Cheater Detection:** when `C` is strong non-`⊥` `δ`-AMD, the
joint probability that the induced codeword shift `Δ` is nonzero and decoding fails to reject is
at most `δ`. -/
theorem linearAMD_cheaterDetecting_nonBot_core
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) {δ : ℝ≥0∞} (hC : C.IsStrongAMDNonBot δ)
    (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.val) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.val) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.val) =
        randDist.map (fun r (i : I) => share r 0 i.val))
    (s : S)
    (adv : ((i : I) → Share i.val) → PMF ((i : I) → Share i.val)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.val)).map fun v' =>
        (reconstruct A (fun i : A => shareOffset I (fun j : I => share r c j.val) v' i.val),
          C.decode (reconstruct A (fun i : A =>
            tamperShares I (share r c) v' i.val)))).toOuterMeasure
      {p | p.1 ≠ 0 ∧ p.2 ≠ none} ≤ δ := by
  rw [linearAMD_tamperedJointDist_eq C randDist share reconstruct A I hadd hrec hpriv s adv]
  refine toOuterMeasure_bind_le _ _ _ fun v => toOuterMeasure_bind_le _ _ _ fun v' => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hΔ : reconstruct A (fun i : A => shareOffset I v v' i.val) = 0
  · simp [Set.preimage, hΔ]
  · refine (MeasureTheory.measure_mono ?_).trans (hC s _ hΔ)
    exact fun _ hc => hc.2

/-! ### 2. Shamir + AMD Cheater-Detecting Secret Sharing -/

/-- Coordinatewise Shamir sharing of a codeword `c : κ → F`. -/
@[expose] noncomputable def shamirVecShare {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (r : κ → Shamir.Randomness params)
    (c : κ → F) (i : Party) (k : κ) : F :=
  Shamir.share params (r k) (c k) i

/-- Coordinatewise Shamir reconstruction from coalition `A`. -/
@[expose] noncomputable def shamirVecReconstruct {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (A : Finset Party)
    (v : A → κ → F) (k : κ) : F :=
  Shamir.reconstruct params A (fun i : A => v i k)

/-- Additivity of coordinatewise Shamir reconstruction. -/
theorem shamirVecReconstruct_add {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (A : Finset Party) (v₁ v₂ : A → κ → F) :
    shamirVecReconstruct params A (v₁ + v₂) =
      shamirVecReconstruct params A v₁ + shamirVecReconstruct params A v₂ :=
  funext fun k => Shamir.reconstruct_add params A (fun i : A => v₁ i k) (fun i : A => v₂ i k)

/-- Correctness of coordinatewise Shamir reconstruction on authorized coalitions. -/
theorem shamirVecReconstruct_share {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) {A : Finset Party} (hA : Shamir.authorized params A)
    (r : κ → Shamir.Randomness params) (c : κ → F) :
    shamirVecReconstruct params A (fun i : A => shamirVecShare params r c i.val) = c :=
  funext fun k => Shamir.reconstruct_share_eq_secret params (r k) (c k) hA

private theorem shamirVecShare_view_eq_zero {F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) {I : Finset Party} (hI : I.card ≤ params.threshold)
    (c : κ → F) :
    (uniformOfFintype (κ → Shamir.Randomness params)).map
        (fun r (i : I) => shamirVecShare params r c i.val) =
      (uniformOfFintype (κ → Shamir.Randomness params)).map
        (fun r (i : I) => shamirVecShare params r 0 i.val) := by
  classical
  exact (Shamir.uniformOfFintype_map_restrict_share_pi params I hI c).trans
    (Shamir.uniformOfFintype_map_restrict_share_pi params I hI 0).symm

/-- Shamir + AMD share distribution for secret `s : S`. -/
@[expose] noncomputable def shamirAMDShareDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) (s : S) :
    PMF (Party → κ → F) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → Shamir.Randomness params)).map fun r =>
      shamirVecShare params r c

/-- Shamir + AMD deterministic reconstruction on coalition `A`. -/
@[expose] noncomputable def shamirAMDReconstruct {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (A : Finset Party) (v : A → κ → F) : Option S :=
  C.decode (shamirVecReconstruct params A v)

/-- **Correctness** of Shamir + AMD on any authorized coalition `A`. -/
theorem shamirAMD_correct {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {A : Finset Party} (hA : Shamir.authorized params A)
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → Shamir.Randomness params) :
    shamirAMDReconstruct params C A (fun i : A => shamirVecShare params r c i.val) = some s :=
  (congrArg C.decode (shamirVecReconstruct_share params hA r c)).trans (C.correct s c hc)

/-- **Perfect Privacy** of Shamir + AMD for every unauthorized coalition `I` (`|I| ≤ t`). -/
theorem shamirAMD_view_indist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s₀ s₁ : S) :
    (shamirAMDShareDist params C s₀).map (fun σ (i : I) => σ i.val) =
      (shamirAMDShareDist params C s₁).map (fun σ (i : I) => σ i.val) :=
  linearAMD_view_indist_core C (uniformOfFintype (κ → Shamir.Randomness params))
    (shamirVecShare params) I (shamirVecShare_view_eq_zero params hI) s₀ s₁

/-- **Shamir + AMD Cheater Detection** (instantiating [CramerDodisFehrPadroWichs2008], Theorem 3,
pp. 478–479): for any `δ`-strong AMD code `C`, fixed qualified coalition `A`, unauthorized `I`
(`|I| ≤ t`), and randomized static-corruption, share-dependent (non-rushing) adversary `adv`,
tampered reconstruction outputs a forged secret with probability at most `δ` ("`δ`-robust" in
Definition 4, p. 478, specialized to a fixed qualified subset `A` rather than absent `⊥` slots). -/
theorem shamirAMD_cheaterDetecting {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : Shamir.authorized params A)
    (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
        (adv (fun j : I => shamirVecShare params r c j.val)).map fun v' =>
          shamirAMDReconstruct params C A (fun i : A =>
            tamperShares I (shamirVecShare params r c) v' i.val)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ :=
  linearAMD_cheaterDetecting_core C hC (uniformOfFintype (κ → Shamir.Randomness params))
    (shamirVecShare params) (shamirVecReconstruct params) A I
    (shamirVecReconstruct_add params A) (shamirVecReconstruct_share params hA)
    (shamirVecShare_view_eq_zero params hI) s adv

/-- Concrete specialization: Shamir + `cdfpwVecAMD` achieves cheater-detection error at most
`(d + 1) / |F|` whenever `((d + 2 : ℕ) : F) ≠ 0`. -/
theorem shamirCdfpwAMD_cheaterDetecting {F Party : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    {A I : Finset Party} (hA : Shamir.authorized params A)
    (hI : I.card ≤ params.threshold) (s : Fin d → F)
    (adv : (I → (Fin d ⊕ Unit ⊕ Unit) → F) → PMF (I → (Fin d ⊕ Unit ⊕ Unit) → F)) :
    ((cdfpwVecAMD F d |>.encode s).bind fun c =>
      (uniformOfFintype ((Fin d ⊕ Unit ⊕ Unit) → Shamir.Randomness params)).bind fun r =>
        (adv (fun j : I => shamirVecShare params r c j.val)).map fun v' =>
          shamirAMDReconstruct params (cdfpwVecAMD F d) A (fun i : A =>
            tamperShares I (shamirVecShare params r c) v' i.val)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  shamirAMD_cheaterDetecting params (cdfpwVecAMD F d)
    (cdfpwVecAMD_isStrongAMDNonBot d hchar).isStrongAMD hA hI s adv

/-! ### 3. General LSSS (`MonotoneSpanProgram`) + AMD Cheater-Detecting Secret Sharing -/

/-- Vector-valued unauthorized view privacy for `MonotoneSpanProgram` over `κ → F`, lifted from
`linearView_eq_of_not_accepts` via `PMF.pi`. -/
theorem linearView_pi_eq_of_not_accepts {F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) {I : Finset Party} (hI : ¬ P.Accepts I)
    (c₀ c₁ : κ → F) :
    (uniformOfFintype (κ → LinearKey P)).map
        (fun r (i : I) (k : κ) => linearShare P (r k) (c₀ k) i.val) =
      (uniformOfFintype (κ → LinearKey P)).map
        (fun r (i : I) (k : κ) => linearShare P (r k) (c₁ k) i.val) := by
  simpa only [AccessStructure.viewDistOf, pi_map, pi_uniformOfFintype, PMF.map_comp,
    Function.comp_def] using
    congrArg (PMF.map (fun f (i : I) k => f k i) ∘ PMF.pi) (funext fun k =>
      linearView_eq_of_not_accepts P
        (SourceClass.uniformOfFintype_mem_translationInvariant (LinearKey P)) hI (c₀ k) (c₁ k))

/-- Coordinatewise MSP sharing of a codeword `c : κ → F`. -/
@[expose] def mspVecShare {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (r : κ → LinearKey P)
    (c : κ → F) (i : Party) (k : κ) : LinearShare P i :=
  linearShare P (r k) (c k) i

/-- Coordinatewise MSP reconstruction on coalition `A`. -/
@[expose] noncomputable def mspVecReconstruct {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (A : Finset Party)
    (v : (i : A) → κ → LinearShare P i.val) (k : κ) : F :=
  linearReconstruct P A (fun i : A => v i k)

/-- Additivity of coordinatewise MSP reconstruction. -/
theorem mspVecReconstruct_add {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (A : Finset Party)
    (v₁ v₂ : (i : A) → κ → LinearShare P i.val) :
    mspVecReconstruct P A (v₁ + v₂) =
      mspVecReconstruct P A v₁ + mspVecReconstruct P A v₂ :=
  funext fun k => linearReconstruct_add P A (fun i : A => v₁ i k) (fun i : A => v₂ i k)

/-- Correctness of coordinatewise MSP reconstruction on accepted coalitions. -/
theorem mspVecReconstruct_share {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) {A : Finset Party} (hA : P.Accepts A)
    (r : κ → LinearKey P) (c : κ → F) :
    mspVecReconstruct P A (fun i : A => mspVecShare P r c i.val) = c :=
  funext fun k => linearReconstruct_linearShare P (r k) (c k) hA

/-- MSP + AMD share distribution for secret `s : S`. -/
@[expose] noncomputable def mspAMDShareDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F)) (s : S) :
    PMF ((i : Party) → κ → LinearShare P i) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → LinearKey P)).map fun r => mspVecShare P r c

/-- MSP + AMD deterministic reconstruction on coalition `A`. -/
@[expose] noncomputable def mspAMDReconstruct {S F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    (A : Finset Party) (v : (i : A) → κ → LinearShare P i.val) : Option S :=
  C.decode (mspVecReconstruct P A v)

/-- **Correctness** of MSP + AMD on any accepted coalition `A`. -/
theorem mspAMD_correct {S F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    {A : Finset Party} (hA : P.Accepts A)
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → LinearKey P) :
    mspAMDReconstruct P C A (fun i : A => mspVecShare P r c i.val) = some s :=
  (congrArg C.decode (mspVecReconstruct_share P hA r c)).trans (C.correct s c hc)

/-- **Perfect Privacy** of MSP + AMD for every unauthorized coalition `I` (`¬ P.Accepts I`). -/
theorem mspAMD_view_indist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hI : ¬ P.Accepts I) (s₀ s₁ : S) :
    (mspAMDShareDist P C s₀).map (fun σ (i : I) => σ i.val) =
      (mspAMDShareDist P C s₁).map (fun σ (i : I) => σ i.val) :=
  linearAMD_view_indist_core C (uniformOfFintype (κ → LinearKey P)) (mspVecShare P) I
    (fun c => linearView_pi_eq_of_not_accepts P hI c 0) s₀ s₁

/-- **General LSSS (`MonotoneSpanProgram`) + AMD Cheater Detection** (instantiating
[CramerDodisFehrPadroWichs2008], Theorem 3, pp. 478–479): for any monotone span program `P`,
`δ`-strong AMD code `C`, fixed accepted coalition `A`, unauthorized `I`, and randomized
static-corruption, share-dependent (non-rushing) adversary `adv`, tampered reconstruction outputs a
forged secret with probability at most `δ` ("`δ`-robust" in Definition 4, p. 478, for a fixed
qualified subset `A`). -/
theorem mspAMD_cheaterDetecting {S F Party κ : Type*}
    [Field F] [Fintype F] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : P.Accepts A) (hI : ¬ P.Accepts I) (s : S)
    (adv : ((i : I) → κ → LinearShare P i.val) → PMF ((i : I) → κ → LinearShare P i.val)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → LinearKey P)).bind fun r =>
        (adv (fun j : I => mspVecShare P r c j.val)).map fun v' =>
          mspAMDReconstruct P C A (fun i : A =>
            tamperShares I (mspVecShare P r c) v' i.val)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ :=
  linearAMD_cheaterDetecting_core C hC (uniformOfFintype (κ → LinearKey P))
    (mspVecShare P) (mspVecReconstruct P) A I
    (mspVecReconstruct_add P A) (mspVecReconstruct_share P hA)
    (fun c => linearView_pi_eq_of_not_accepts P hI c 0) s adv

/-! ### 4. Bridge to `AccessScheme` (Source-Class Secret Sharing) -/

/-- **`AccessScheme` + AMD Perfect Privacy:** composing any `AccessScheme` over the codeword group
`G` with an AMD code `C` yields secret-independent views for every unauthorized coalition `I`,
under every allowed key source `P ∈ scheme.sources`. -/
theorem accessSchemeAMD_view_indist
    {S G Key Party : Type*} [AddCommGroup G] {Share : Party → Type*}
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {I : Finset Party} (hI : ¬ scheme.access.authorized I) (s₀ s₁ : S) :
    ((C.encode s₀).bind fun c => scheme.shareDist P c).map (fun σ (i : I) => σ i.val) =
      ((C.encode s₁).bind fun c => scheme.shareDist P c).map (fun σ (i : I) => σ i.val) :=
  linearAMD_view_indist_core C P scheme.share I
    (fun c => scheme.view_indist P hP I hI c 0) s₀ s₁

/-- **`AccessScheme` + Strong AMD Cheater Detection** (instantiating
[CramerDodisFehrPadroWichs2008], Theorem 3, pp. 478–479): for any `AccessScheme` over `G` whose
reconstruction on the fixed authorized coalition `A` is additive, any allowed key source `P`,
unauthorized coalition `I`, strong `δ`-AMD code `C`, and randomized static-corruption,
share-dependent (non-rushing) adversary `adv` on `I`, tampered reconstruction outputs a forged
secret with probability at most `δ` ("`δ`-robust" in Definition 4, p. 478, for a fixed qualified
subset `A`). -/
theorem accessSchemeAMD_cheaterDetecting
    {S G Key Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {A I : Finset Party} (hA : scheme.access.authorized A)
    (hI : ¬ scheme.access.authorized I)
    (hadd : ∀ v₁ v₂, scheme.reconstruct A (v₁ + v₂) =
      scheme.reconstruct A v₁ + scheme.reconstruct A v₂)
    (s : S) (adv : ((i : I) → Share i.val) → PMF ((i : I) → Share i.val)) :
    ((C.encode s).bind fun c => P.bind fun k =>
      (adv (scheme.view I k c)).map fun v' =>
        C.decode (scheme.reconstruct A (fun i : A =>
          tamperShares I (scheme.share k c) v' i.val))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ :=
  linearAMD_cheaterDetecting_core C hC P scheme.share scheme.reconstruct A I hadd
    (fun k c => scheme.correct k c A hA) (fun c => scheme.view_indist P hP I hI c 0) s adv

/-- **`AccessScheme` + Strong Non-`⊥` AMD:** the joint probability that the induced codeword shift
is nonzero and the tampered reconstruction fails to reject is at most `δ`. -/
theorem accessSchemeAMD_cheaterDetecting_nonBot
    {S G Key Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMDNonBot δ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {A I : Finset Party} (hA : scheme.access.authorized A)
    (hI : ¬ scheme.access.authorized I)
    (hadd : ∀ v₁ v₂, scheme.reconstruct A (v₁ + v₂) =
      scheme.reconstruct A v₁ + scheme.reconstruct A v₂)
    (s : S) (adv : ((i : I) → Share i.val) → PMF ((i : I) → Share i.val)) :
    ((C.encode s).bind fun c => P.bind fun k =>
      (adv (scheme.view I k c)).map fun v' =>
        (scheme.reconstruct A (fun i : A =>
            shareOffset I (scheme.view I k c) v' i.val),
          C.decode (scheme.reconstruct A (fun i : A =>
            tamperShares I (scheme.share k c) v' i.val)))).toOuterMeasure
      {p | p.1 ≠ 0 ∧ p.2 ≠ none} ≤ δ :=
  linearAMD_cheaterDetecting_nonBot_core C hC P scheme.share scheme.reconstruct A I hadd
    (fun k c => scheme.correct k c A hA) (fun c => scheme.view_indist P hP I hI c 0) s adv

/-! ### 5. Honest-Majority (`2t < n`) Robust Shamir Secret Sharing -/

private noncomputable def uniqueElement {α : Type*} (A : Set α) : Option α :=
  Function.extend (fun a : α => ({a} : Set α)) some (fun _ => none) A

private theorem uniqueElement_eq_some_iff {α : Type*} (A : Set α) (a : α) :
    uniqueElement A = some a ↔ A = {a} := by
  by_cases hex : ∃ b : α, ({b} : Set α) = A
  · rcases hex with ⟨b, rfl⟩
    simp [uniqueElement, Set.singleton_injective.extend_apply, eq_comm]
  · simp only [uniqueElement, Function.extend_apply' _ _ _ hex, reduceCtorEq, false_iff]
    rintro rfl
    exact hex ⟨a, rfl⟩

/-- The set of all non-`⊥` secrets decoded by `(t + 1)`-subsets of `Party`. -/
@[expose] def candidateSecrets {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (σ : Party → κ → F) : Set S :=
  {s' | ∃ B ∈ Finset.powersetCard (params.threshold + 1) Finset.univ,
    shamirAMDReconstruct params C B (fun i : B => σ i.val) = some s'}

/-- **Canonical Order-Independent Honest-Majority Robust Shamir Reconstruction:** returns `some s'`
iff every non-`⊥` `(t + 1)`-subset agrees on the unique secret `s'`, and `none` otherwise. -/
noncomputable def robustShamirReconstructUnique {S F Party κ : Type*}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (σ : Party → κ → F) : Option S :=
  uniqueElement (candidateSecrets params C σ)

/-- Characterization of `robustShamirReconstructUnique`: it outputs `some s'` iff `s'` is the
unique candidate secret across all `(t + 1)`-subsets. -/
theorem robustShamirReconstructUnique_eq_some_iff {S F Party κ : Type*}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (σ : Party → κ → F) (s' : S) :
    robustShamirReconstructUnique params C σ = some s' ↔
      candidateSecrets params C σ = {s'} :=
  uniqueElement_eq_some_iff _ _

/-- **Honest correctness of robust Shamir reconstruction:** on an untampered sharing of an AMD
codeword `c` of `s`, every `(t + 1)`-subset decodes to `some s` (and at least one such subset
exists since `t < n`), so `robustShamirReconstructUnique` outputs `some s`. -/
theorem robustShamirReconstructUnique_honest {S F Party κ : Type*}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → Shamir.Randomness params) :
    robustShamirReconstructUnique params C (shamirVecShare params r c) = some s := by
  classical
  rw [robustShamirReconstructUnique_eq_some_iff]
  refine Set.ext fun s' => ⟨fun ⟨B, hB, hdec⟩ => ?_, fun hs' => ?_⟩
  · have h := shamirAMD_correct params C (Finset.mem_powersetCard.mp hB).2.ge s hc r
    exact Set.mem_singleton_iff.mpr (Option.some.inj (hdec.symm.trans h))
  · rcases Finset.exists_subset_card_eq ((Finset.card_univ (α := Party)).symm ▸
      params.threshold_lt_card) with ⟨B, hBsub, hBcard⟩
    exact ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩,
      Set.mem_singleton_iff.mp hs' ▸ shamirAMD_correct params C hBcard.ge s hc r⟩

/-- Distributional form of `robustShamirReconstructUnique_honest`: every honestly generated
Shamir + AMD share profile reconstructs to `some s`. -/
theorem robustShamirReconstructUnique_honest_on_support {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (s : S) {σ : Party → κ → F} (hσ : σ ∈ (shamirAMDShareDist params C s).support) :
    robustShamirReconstructUnique params C σ = some s := by
  supp_cases hσ [shamirAMDShareDist] with ⟨c, hc, r, _, rfl⟩
  exact robustShamirReconstructUnique_honest params C s hc r

/-- Full tampered share distribution under a randomized static-corruption, share-dependent
(non-rushing) adversary `adv` on `I`. -/
@[expose] noncomputable def tamperedShamirAMDDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (I : Finset Party) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) : PMF (Party → κ → F) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
      (adv (fun j : I => shamirVecShare params r c j.val)).map fun v' =>
        tamperShares I (shamirVecShare params r c) v'

private theorem shamirAMDReconstruct_honest_subset_on_support {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {I B : Finset Party} (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F))
    {σ : Party → κ → F} (hσ : σ ∈ (tamperedShamirAMDDist params C I s adv).support)
    (hB : B ∈ Finset.powersetCard (params.threshold + 1) (Finset.univ \ I)) :
    shamirAMDReconstruct params C B (fun i : B => σ i.val) = some s := by
  supp_cases hσ [tamperedShamirAMDDist] with ⟨c, hc, r, v', _, rfl⟩
  rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
  rw [show (fun i : B => tamperShares I (shamirVecShare params r c) v' i.val) =
      fun i : B => shamirVecShare params r c i.val from
    funext fun i => tamperShares_eq_of_notMem I _ _ (Finset.mem_sdiff.mp (hBsub i.property)).2]
  exact shamirAMD_correct params C hBcard.ge s hc r

/-- On the support of `tamperedShamirAMDDist` under `|I| + t < n`, there exists a purely honest
`(t + 1)`-subset decoding to `some s`, hence `s ∈ candidateSecrets`. -/
theorem robustShamir_mem_candidateSecrets_on_support {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hHon : I.card + params.threshold < Fintype.card Party) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F))
    {σ : Party → κ → F} (hσ : σ ∈ (tamperedShamirAMDDist params C I s adv).support) :
    s ∈ candidateSecrets params C σ := by
  rcases Finset.exists_subset_card_eq (s := Finset.univ \ I)
    (by simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ] using
      Nat.le_sub_of_add_le' (by omega : I.card + (params.threshold + 1) ≤ Fintype.card Party))
    with ⟨B, hBsub, hBcard⟩
  exact ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBcard⟩,
    shamirAMDReconstruct_honest_subset_on_support params C s adv hσ
      (Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩)⟩

/-- **Deterministic Wrong-Secret Immunity:** on the support of `tamperedShamirAMDDist` under
`|I| + t < n`, `robustShamirReconstructUnique` never outputs a wrong secret `s' ≠ s`. -/
theorem robustShamir_wrong_secret_immune {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hHon : I.card + params.threshold < Fintype.card Party) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F))
    {σ : Party → κ → F} (hσ : σ ∈ (tamperedShamirAMDDist params C I s adv).support) :
    robustShamirReconstructUnique params C σ = none ∨
      robustShamirReconstructUnique params C σ = some s := by
  cases hrec : robustShamirReconstructUnique params C σ with
  | none => exact Or.inl rfl
  | some s' =>
    have hs := (robustShamirReconstructUnique_eq_some_iff ..).mp hrec ▸
      robustShamir_mem_candidateSecrets_on_support params C hHon s adv hσ
    exact Or.inr (congrArg some (Set.mem_singleton_iff.mp hs).symm)

/-- **Exact Coalition-Size Robust Shamir Bound** (original order-independent sharpening motivated
by the prose remark in [CramerDodisFehrPadroWichs2008], Section 3, p. 479, which notes a coarse
`2 ^ n * δ` bound for trying every qualified subset): under `|I| ≤ t` and `|I| + t < n`,
`robustShamirReconstructUnique` fails to recover `some s` with probability at most
`(n.choose (t + 1) - (n - |I|).choose (t + 1)) * δ`. -/
theorem robustShamir_security_exact {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (hHon : I.card + params.threshold < Fintype.card Party) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    (tamperedShamirAMDDist params C I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - I.card).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) * δ := by
  let μ := tamperedShamirAMDDist params C I s adv
  let corSub := Finset.powersetCard (params.threshold + 1) Finset.univ \
    Finset.powersetCard (params.threshold + 1) (Finset.univ \ I)
  let bad (B : Finset Party) : Set (Party → κ → F) :=
    {σ | shamirAMDReconstruct params C B (fun i : B => σ i.val) ≠ none ∧
      shamirAMDReconstruct params C B (fun i : B => σ i.val) ≠ some s}
  have hsub : {σ | robustShamirReconstructUnique params C σ ≠ some s} ∩ μ.support ⊆
      ⋃ B ∈ corSub, bad B := by
    rintro σ ⟨hne, hσ⟩
    have hs_mem := robustShamir_mem_candidateSecrets_on_support params C hHon s adv hσ
    obtain ⟨s', ⟨B, hBall, hBdec⟩, hs'ne⟩ : ∃ s' ∈ candidateSecrets params C σ, s' ≠ s := by
      by_contra hall
      push Not at hall
      exact hne ((robustShamirReconstructUnique_eq_some_iff ..).mpr
        (Set.ext fun s' =>
          ⟨fun h => hall s' h, fun h => (Set.mem_singleton_iff.mp h).symm ▸ hs_mem⟩))
    refine Set.mem_iUnion₂.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBall, fun hBhon => hs'ne <|
      Option.some.inj (hBdec.symm.trans
        (shamirAMDReconstruct_honest_subset_on_support params C s adv hσ hBhon))⟩, ?_⟩
    simp [bad, hBdec, hs'ne]
  have hterm (B : Finset Party) (hB : B ∈ corSub) : μ.toOuterMeasure (bad B) ≤ δ := by
    change μ.toOuterMeasure ((fun σ => shamirAMDReconstruct params C B fun i : B => σ i.val) ⁻¹'
      {o | o ≠ none ∧ o ≠ some s}) ≤ δ
    rw [← PMF.toOuterMeasure_map_apply]
    simp only [μ, tamperedShamirAMDDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact shamirAMD_cheaterDetecting params C hC
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hB).1).2.ge hI s adv
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine ((MeasureTheory.measure_mono hsub).trans
    (MeasureTheory.measure_biUnion_finset_le corSub _)).trans ?_
  simpa only [corSub, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.powersetCard_mono (Finset.subset_univ _)),
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ] using Finset.sum_le_card_nsmul corSub _ δ hterm

/-- **Uniform `t`-Threshold Sharp Honest-Majority Robustness** (original order-independent
sharpening motivated by [CramerDodisFehrPadroWichs2008], Section 3, p. 479): under `2t < n`,
failure probability is at most `(n.choose (t + 1) - (n - t).choose (t + 1)) * δ` uniformly over
every coalition `I` of size at most `t`. -/
theorem robustShamir_security_sharp {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    (tamperedShamirAMDDist params C I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - params.threshold).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) * δ := by
  refine (robustShamir_security_exact params C hC hI (by omega) s adv).trans ?_
  gcongr

/-- End-to-end specialization: robust Shamir + `cdfpwVecAMD` under `2t < n` has failure probability
at most `(n.choose (t + 1) - (n - t).choose (t + 1)) * ((d + 1) / |F|)`. -/
theorem robustShamirCdfpw_security_sharp {F Party : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : Fin d → F)
    (adv : (I → (Fin d ⊕ Unit ⊕ Unit) → F) → PMF (I → (Fin d ⊕ Unit ⊕ Unit) → F)) :
    (tamperedShamirAMDDist params (cdfpwVecAMD F d) I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params (cdfpwVecAMD F d) σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - params.threshold).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) *
        (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  robustShamir_security_sharp params (cdfpwVecAMD F d)
    (cdfpwVecAMD_isStrongAMDNonBot d hchar).isStrongAMD h2t hI s adv

end Cslib.Crypto.Protocols.SecretSharing.AMD
