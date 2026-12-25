/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Bounds for RNS-CRT Hybrid Key-Switching

Probabilistic decoding-error games, tail union bounds, independent sub-Gaussian coefficient tail
specializations, and exact `= 1` noise-overflow sharpness for the three RNS-CRT special-modulus
(`B.Q * P`) hybrid key-switching primitives in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSHybrid.lean` (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [GentryHaleviSmart2012b], [HaleviPolyakovShoup2019], [Hoeffding1963],
[Vershynin2018]):

1. **RNS-CRT hybrid key constructor (`rnsHybridKSKEncrypt`,
   `isRNSHybridKSK_rnsHybridKSKEncrypt`)**: constructs a `t`-scaled RNS-CRT hybrid key-switching
   key over `ZMod (B.Q * P)` from uniform masks and integer errors, satisfying `IsRNSHybridKSK`.
2. **BGV `t`-scaled RNS-CRT hybrid key-switching (`rnsHybridKsBgvDecodeErrorGame`,
   `succProbability_rnsHybridKsBgvDecodeErrorGame_le`,
   `succProbability_rnsHybridKsBgvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_rnsHybridKsBgvDecodeErrorGame_shift_eq_one`)**: samples secrets `s₁, s₂`,
   uniform masks over `ZMod B.Q` and `ZMod (B.Q * P)`, fresh BGV noise `e`, and `k` RNS key errors
   `e_ksk`, runs `rnsHybridKeySwitch`, and checks `BGV.decrypt t (castPoly s₂)`. Proves the
   tail union bound, independent sub-Gaussian specialization, and exact `= 1` modular wrap-around
   overflow sharpness under `e ↦ e + (B.Q / t) • 1` when `¬ t ∣ B.Q` via
   `BGV.phase_encrypt_add_shift` and `BGV.sub_natSmul_ne_self_of_not_dvd`.
3. **BFV multiplication with unscaled (`t = 1`) RNS-CRT hybrid relinearization
   (`rnsHybridRelinBfvDecodeErrorGame`, `succProbability_rnsHybridRelinBfvDecodeErrorGame_le`,
   `succProbability_rnsHybridRelinBfvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_rnsHybridRelinBfvDecodeErrorGame_shift_eq_one`)**: samples secret `s`, uniform
   masks, fresh BFV noises `v₁, v₂`, and `k` unscaled RNS relinearization-key errors `e_rlk`,
   evaluates `rnsHybridRelin B 1 P rlk (BFV.tensorMul t ct₁ ct₂)`, and checks
   `BFV.decrypt t (castPoly s)` against `m₁ * m₂` (requiring no coprimality between `t` and `P`
   since `t_ks = 1`). Proves the four-tail union bound, sub-Gaussian specialization, and exact
   `= 1` MSB-shift sharpness under `v₁ ↦ v₁ + BFV.delta B.Q t • BFV.plainLift 1` whenever `m₂ ≠ 0`
   via `BFV.phase_encrypt_add_shift`.
4. **BGV `t`-scaled RNS-CRT hybrid Galois substitution/rotation key-switching
   (`rnsHybridAutBgvDecodeErrorGame`, `succProbability_rnsHybridAutBgvDecodeErrorGame_le`,
   `succProbability_rnsHybridAutBgvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_rnsHybridAutBgvDecodeErrorGame_shift_eq_one`)**: applies
   `rnsHybridAutomorphKeySwitch` (`τ_g(s) → s`) to a fresh BGV ciphertext and checks
   `BGV.decrypt t (castPoly s)` against `galoisAutomorph g hg m`, proving the tail union bound,
   sub-Gaussian specialization, and exact `= 1` modular wrap-around sharpness.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSHybrid.lean` (deterministic
  RNS-CRT hybrid key-switching, relinearization, and Galois substitution),
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/SignedNoise.lean` (radix-`2^b` signed
  key-switching noise games), and
  `CslibFrontier/Crypto/Computational/RLWE/BGV/RNSNoise.lean` /
  `CslibFrontier/Crypto/Computational/RLWE/BFV/RNSNoise.lean` (unscaled pure-RNS games without a
  special modulus `P`).
* **Boundary guards and minimal typeclasses.** Every definition and theorem derives `NeZero B.Q`
  and `NeZero (B.Q * P)` internally from `B.Q_ne_zero` and `[NeZero P]`. Both BGV `_shift_eq_one`
  theorems also derive `NeZero t` internally from `hbudget` (`B.Q % 0 = B.Q` contradicts
  `2 * (... + B.Q) < B.Q`), and the BFV relinearization `_shift_eq_one` theorem needs no
  `[NeZero d]` because `m₂ ≠ 0` already excludes `d = 0`. Across all three games, the key-error
  tail (`hksk`/`hrlk`/`hautk` and their sub-Gaussian/support counterparts) is guarded by `k ≠ 0 →`
  with `if k = 0 then 0 else ...` on the bound, since `∑ j : Fin 0, B.q j / 2 = 0` eliminates
  `B_ksk` at `k = 0`. In the two BGV games, `rnsHybridKSNoiseBound B d 1 B_ksk sNorm` is
  independent of `sNorm` at `P = 1`, so `hs`, `hsub_s`, and `hs_supp` are guarded by `P ≠ 1 →`
  with `if P = 1 then 0 else ...` on the bound (whereas BFV multiplication uses `‖s‖_∞ ≤ B_s`
  inside `BFV.tensorNoiseBound` for every `P`). In `rnsHybridKsBgvDecodeErrorGame`, `sInLaw` is
  completely unconstrained.
* **Substitution endomorphism vs. rotation.** The game `rnsHybridAutBgvDecodeErrorGame` requires
  only `Odd g` (defining the ring substitution endomorphism `X ↦ X ^ g`), whereas the three
  decoding-error theorems require `Nat.Coprime g d` (automatic for power-of-two `d`, ensuring
  `galoisAutomorph g hg` is an automorphism / slot rotation preserving `ℓ_∞` noise bounds; at
  e.g. `d = g = 3`, `X ↦ -1` does not preserve `ℓ_∞` bounds).
* **Zero-proxy convention.** None of the three `_le_of_subgaussian` theorems requires positivity of
  `σ : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* Multi-digit RNS gadget partitioning (`dnum`), pure-RNS `ModUp` base extension onto an auxiliary
  RNS basis, circular/RLWE security reductions, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsHybridKSKEncrypt`: computable constructor for a `t`-scaled RNS-CRT hybrid
  key-switching key over `ZMod (B.Q * P)`.
* `Cslib.Crypto.RLWE.rnsHybridKsBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsHybridKeySwitch`.
* `Cslib.Crypto.RLWE.rnsHybridRelinBfvDecodeErrorGame`: BFV multiplication decoding-error game
  for unscaled (`t = 1`) `rnsHybridRelin` on `BFV.tensorMul`.
* `Cslib.Crypto.RLWE.rnsHybridAutBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsHybridAutomorphKeySwitch`.

## Main results

* `Cslib.Crypto.RLWE.isRNSHybridKSK_rnsHybridKSKEncrypt`: `rnsHybridKSKEncrypt` satisfies
  `IsRNSHybridKSK`.
* `Cslib.Crypto.RLWE.succProbability_rnsHybridKsBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridKsBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridKsBgvDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` wrap-around sharpness for BGV RNS-CRT hybrid
  key-switching.
* `Cslib.Crypto.RLWE.succProbability_rnsHybridRelinBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridRelinBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridRelinBfvDecodeErrorGame_shift_eq_one`: four-tail
  union bound, sub-Gaussian specialization, and exact `= 1` MSB-shift sharpness for BFV
  multiplication with unscaled RNS-CRT hybrid relinearization.
* `Cslib.Crypto.RLWE.succProbability_rnsHybridAutBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridAutBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsHybridAutBgvDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` wrap-around sharpness for BGV RNS-CRT hybrid
  Galois rotation key-switching.

## References

Background references only.

* [Jean-Claude Bajard, Julien Eynard, M. Anwar Hasan, and Vincent Zucca, *A Full RNS Variant of
  FV Like Somewhat Homomorphic Encryption Schemes*, Selected Areas in Cryptography -- SAC 2016,
  Lecture Notes in Computer Science, pp. 423--442, Springer, 2017][BajardEynardHasanZucca2017].
* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014 (conference version in ITCS 2012, pp. 309--325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science,
  vol. 7237, pp. 465--482, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2011/566)][GentryHaleviSmart2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Shai Halevi, Yuriy Polyakov, and Victor Shoup, *An Improved RNS Variant of the BFV Homomorphic
  Encryption Scheme*, Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer Science,
  pp. 83--105, Springer, 2019][HaleviPolyakovShoup2019].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. RNS-CRT Hybrid Key Constructor and Shared Private Tail Helpers -/

/-- Constructs a `t`-scaled RNS-CRT hybrid key-switching key over `ZMod (B.Q * P)` from `s₁` to
`s₂` given masks `a_ksk` and integer errors `e_ksk`: entry `j` has mask `a_ksk j` and body
`a_ksk j * castPoly s₂ + (P * B.cofactorNat j) • castPoly s₁ + t • castPoly (e_ksk j)`. -/
@[expose] def rnsHybridKSKEncrypt {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (s₁ s₂ : Negacyclic ℤ d) (a_ksk : Fin k → Negacyclic (ZMod (B.Q * P)) d)
    (e_ksk : Fin k → Negacyclic ℤ d) : KeySwitchKey d (B.Q * P) k where
  entries j :=
    ⟨a_ksk j,
      a_ksk j * castPoly s₂ +
        ((P * B.cofactorNat j : ℕ) : ZMod (B.Q * P)) • castPoly s₁ +
        (t : ZMod (B.Q * P)) • castPoly (e_ksk j)⟩

/-- `rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk` satisfies `IsRNSHybridKSK B t P s₁ s₂`. -/
@[simp] theorem isRNSHybridKSK_rnsHybridKSKEncrypt {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (s₁ s₂ : Negacyclic ℤ d) (a_ksk : Fin k → Negacyclic (ZMod (B.Q * P)) d)
    (e_ksk : Fin k → Negacyclic ℤ d) :
    IsRNSHybridKSK B t P s₁ s₂ (rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk) e_ksk :=
  fun j => by
    simp only [rnsHybridKSKEncrypt, Ciphertext.phase]
    ring

private theorem rnsHybridKSNoiseBound_sum_le {k d : ℕ} (B : RNSBasis k) {P B_ksk B_s : ℕ}
    (s : Negacyclic ℤ d) (hs : P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) :
    rnsHybridKSNoiseBound B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) ≤
      rnsHybridKSNoiseBound B d P B_ksk (d * B_s) := by
  rcases eq_or_ne P 1 with rfl | hP1
  · simp only [rnsHybridKSNoiseBound_one, le_rfl]
  · have hsum : ∑ l : Fin d, (s.coeffs l).natAbs ≤ d * B_s :=
      (Finset.sum_le_sum fun l _ =>
        Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hs hP1 l)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    exact Nat.div_le_div_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum 1)) _)

private theorem toOuterMeasure_guard_bind_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (skip : Prop) [Decidable skip] (good : α → Prop) (δ err : ℝ≥0) (ev : Set β)
    (hp : ¬ skip → p.toOuterMeasure {x | ¬ good x} ≤ δ)
    (hf : ∀ x, (¬ skip → good x) → (f x).toOuterMeasure ev ≤ err) :
    (p.bind f).toOuterMeasure ev ≤ (((if skip then 0 else δ) + err : ℝ≥0) : ℝ≥0∞) := by
  by_cases hs : skip
  · simpa only [hs, ↓reduceIte, zero_add] using
      PMF.toOuterMeasure_bind_le p f ev fun x => hf x fun h => absurd hs h
  · simpa only [hs, ↓reduceIte] using
      ThresholdFHE.toOuterMeasure_bind_tail_le p f good ev (hp hs) fun x hx => hf x fun _ => hx

private theorem toOuterMeasure_guard_map_le {α β : Type*} (p : PMF α) (g : α → β)
    (skip : Prop) [Decidable skip] (good : α → Prop) (δ : ℝ≥0) (ev : Set β)
    (hp : ¬ skip → p.toOuterMeasure {x | ¬ good x} ≤ δ)
    (hg : ∀ x, (¬ skip → good x) → g x ∉ ev) :
    (p.map g).toOuterMeasure ev ≤ ((if skip then 0 else δ : ℝ≥0) : ℝ≥0∞) := by
  rw [← PMF.bind_pure_comp]
  simpa only [add_zero] using toOuterMeasure_guard_bind_le p (PMF.pure ∘ g) skip good δ 0 ev hp
    fun x hx => by simp [PMF.toOuterMeasure_pure_apply, hg x hx]

private theorem toOuterMeasure_bad_le_zero_of_supp {α : Type*} {p : PMF α} {good : α → Prop}
    (hsupp : ∀ x ∈ p.support, good x) :
    p.toOuterMeasure {x | ¬ good x} ≤ (0 : ℝ≥0) :=
  (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
    fun x hx => not_not.mpr (hsupp x hx)).le

private theorem neZero_of_bgv_shift_budget {k d t P B_e B_ksk B_s : ℕ} (B : RNSBasis k)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s)) +
      B.Q % t) < B.Q) : NeZero t :=
  ⟨fun ht => by
    subst ht
    have hQ := Nat.pos_of_ne_zero B.Q_ne_zero
    simp only [Nat.mod_zero] at hbudget
    omega⟩

private theorem bgv_decrypt_rnsHybrid_of_phase {k d : ℕ} (B : RNSBasis k) (t P B_s B_in B_ksk : ℕ)
    (s : Negacyclic ℤ d) (ct_out : Ciphertext d B.Q) (v_in : Negacyclic ℤ d)
    (m' : Negacyclic (ZMod t) d) (q_err : Negacyclic ℤ d)
    (hs : P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hph : ct_out.phase (castPoly s) = castPoly v_in - (t : ZMod B.Q) • castPoly q_err)
    (hmod : castPoly (q := t) v_in = m')
    (hv : ∀ i, |v_in.coeffs i| ≤ (B_in : ℤ))
    (hq : ∀ i, |q_err.coeffs i| ≤
      (rnsHybridKSNoiseBound B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ))
    (hbudget : 2 * (B_in + t * rnsHybridKSNoiseBound B d P B_ksk (d * B_s)) < B.Q) :
    BGV.decrypt t (castPoly s) ct_out = m' := by
  refine BGV.decrypt_of_phase (castPoly s) ct_out (v_in - (t : ℤ) • q_err) m'
    (by rw [hph, map_sub, BGV.castPoly_smul_nat])
    (by rw [map_sub, hmod, castPoly_smul_self, sub_zero]) fun i => ?_
  have hks : ∀ j, |q_err.coeffs j| ≤ (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℕ) :=
    fun j => (hq j).trans (Int.ofNat_le.mpr (rnsHybridKSNoiseBound_sum_le B s hs))
  have hq' := BGV.abs_natSmul_coeffs_le (t := t) hks i
  have hab := abs_sub (v_in.coeffs i) (((t : ℤ) • q_err).coeffs i)
  have hv_i := hv i
  simp only [Negacyclic.coeffs_sub, Pi.sub_apply] at hab ⊢
  omega

private theorem toOuterMeasure_rnsHybridBgvInner_le {k d : ℕ} (B : RNSBasis k) (P : ℕ)
    [NeZero P] (B_s B_e B_ksk : ℕ)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (δ_s δ_e δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : k ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (pred : Negacyclic ℤ d → Negacyclic (ZMod B.Q) d → Negacyclic ℤ d →
      (Fin k → Negacyclic (ZMod (B.Q * P)) d) → (Fin k → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a_in e a_ksk e_ksk,
      (P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |e.coeffs i| ≤ (B_e : ℤ)) →
      (k ≠ 0 → ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) →
      pred s a_in e a_ksk e_ksk ∉ ev) :
    letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
    letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
    (sLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
        eLaw.bind fun e =>
          (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk => pred s a_in e a_ksk e_ksk).toOuterMeasure ev ≤
      (((if P = 1 then 0 else δ_s) + δ_e + (if k = 0 then 0 else δ_ksk) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  rw [add_assoc]
  exact toOuterMeasure_guard_bind_le sLaw _ (P = 1) _ δ_s _ ev hs fun s hs' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    ThresholdFHE.toOuterMeasure_bind_tail_le eLaw _ _ ev he fun e he' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
    toOuterMeasure_guard_map_le kskErrLaw _ (k = 0) _ δ_ksk ev hksk fun e_ksk hksk' =>
    hgood s a_in e a_ksk e_ksk hs' he' hksk'

/-! ### 2. BGV `t`-Scaled RNS-CRT Hybrid Key-Switching (`rnsHybridKeySwitch`) -/

/-- BGV decoding-error game for `t`-scaled RNS-CRT hybrid key-switching (`rnsHybridKeySwitch`):
samples `s₁ ← sInLaw`, `s₂ ← sOutLaw`, uniform masks `a_in` over `ZMod B.Q` and `a_ksk` over
`ZMod (B.Q * P)`, fresh noise `e ← eLaw`, and RNS key errors `e_ksk ← kskErrLaw`, encrypts `m`
under `castPoly s₁`, switches to `castPoly s₂` via `rnsHybridKeySwitch`, and outputs whether
`BGV.decrypt t (castPoly s₂)` disagrees with `m`. -/
@[expose] noncomputable def rnsHybridKsBgvDecodeErrorGame {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    [NeZero P] (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sInLaw.bind fun s₁ =>
    sOutLaw.bind fun s₂ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
        eLaw.bind fun e =>
          (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk =>
              let ct := BGV.encrypt t (castPoly s₁) a_in e m
              let ksk := rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk
              decide (BGV.decrypt t (castPoly s₂) (rnsHybridKeySwitch B t P ksk ct) ≠ m)

/-- Tail union bound for `rnsHybridKsBgvDecodeErrorGame`: guards `hs` with `P ≠ 1 →` and `hksk`
with `k ≠ 0 →`, leaving `sInLaw` unconstrained. -/
theorem succProbability_rnsHybridKsBgvDecodeErrorGame_le {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    [NeZero t] [NeZero P] (B_s B_e B_ksk : ℕ) (hcop : Nat.Coprime t P)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_ksk : ℝ≥0)
    (hs : P ≠ 1 → sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : k ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (rnsHybridKsBgvDecodeErrorGame B t P sInLaw sOutLaw eLaw kskErrLaw m).succProbability ≤
      (if P = 1 then 0 else δ_s) + δ_e + (if k = 0 then 0 else δ_ksk) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ =>
    toOuterMeasure_rnsHybridBgvInner_le B P B_s B_e B_ksk sOutLaw eLaw kskErrLaw
      δ_s δ_e δ_ksk {true} hs he hksk _ fun s₂ a_in e a_ksk e_ksk hs' he' hksk' => ?_
  obtain ⟨q_err, hph, hq⟩ := phase_rnsHybridKeySwitch_noise_le B t P (NeZero.pos P) hcop
    (rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk) (BGV.encrypt t (castPoly s₁) a_in e m)
    s₁ s₂ e_ksk (isRNSHybridKSK_rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk)
    fun j i => hksk' (Nat.ne_of_gt (Fin.pos j)) j i
  rw [BGV.phase_encrypt] at hph
  have hdec := bgv_decrypt_rnsHybrid_of_phase B t P B_s (t / 2 + t * B_e) B_ksk s₂ _ _ m q_err
    hs' hph (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (BGV.abs_encrypt_phase_le m he') hq (by rwa [add_assoc, ← mul_add])
  simp [hdec]

/-- Independent sub-Gaussian tail specialization for `rnsHybridKsBgvDecodeErrorGame` with distinct
finite coordinate carriers and unguarded variance proxies `σ_s, σ_e, σ_ksk : ℝ≥0`. -/
theorem succProbability_rnsHybridKsBgvDecodeErrorGame_le_of_subgaussian {k d : ℕ} (B : RNSBasis k)
    (t P : ℕ) [NeZero t] [NeZero P] {Ω_s Ω_e Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (B_s B_e B_ksk : ℕ) (hcop : Nat.Coprime t P) (sInLaw : PMF (Negacyclic ℤ d))
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin k × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_ksk : k ≠ 0 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s))) < B.Q) :
    (rnsHybridKsBgvDecodeErrorGame B t P sInLaw
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      (if k = 0 then 0 else Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))) :=
  succProbability_rnsHybridKsBgvDecodeErrorGame_le B t P B_s B_e B_ksk hcop sInLaw _ _ _ m
    hbudget _ _ _
    (fun hP1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hP1))
    (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (fun hk0 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hk0))

/-- Exact `= 1` modular wrap-around sharpness for `rnsHybridKsBgvDecodeErrorGame`: shifting `eLaw`
by `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q` forces decryption to `m - (B.Q : ZMod t) • 1 ≠ m`
on every supported draw (`NeZero t` is derived internally from `hbudget`). -/
theorem succProbability_rnsHybridKsBgvDecodeErrorGame_shift_eq_one {k d : ℕ} [NeZero d]
    (B : RNSBasis k) (t P : ℕ) [NeZero P] (B_s B_e B_ksk : ℕ)
    (hcop : Nat.Coprime t P) (hdvd : ¬ t ∣ B.Q)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s)) +
      B.Q % t) < B.Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sOutLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hksk_supp : k ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsHybridKsBgvDecodeErrorGame B t P sInLaw sOutLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).succProbability = 1 := by
  have : NeZero t := neZero_of_bgv_shift_budget B hbudget
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (rnsHybridKsBgvDecodeErrorGame B t P sInLaw sOutLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).toOuterMeasure {false} ≤
      (((if P = 1 then 0 else (0 : ℝ≥0)) + 0 + if k = 0 then 0 else (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsHybridKsBgvDecodeErrorGame, PMF.bind_map]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ =>
      toOuterMeasure_rnsHybridBgvInner_le B P B_s B_e B_ksk sOutLaw eLaw kskErrLaw 0 0 0 {false}
        (fun hP1 => toOuterMeasure_bad_le_zero_of_supp (hs_supp hP1))
        (toOuterMeasure_bad_le_zero_of_supp he_supp)
        (fun hk0 => toOuterMeasure_bad_le_zero_of_supp (hksk_supp hk0))
        _ fun s₂ a_in e a_ksk e_ksk hs' he' hksk' => ?_
    obtain ⟨hph_in, hm', hv_in⟩ := BGV.phase_encrypt_add_shift (castPoly (q := B.Q) s₁) a_in e 1
      he' (fun i => by
        rw [Negacyclic.coeffs_one]
        split_ifs <;> simp) m
    rw [map_one] at hm'
    obtain ⟨q_err, hph, hq⟩ := phase_rnsHybridKeySwitch_noise_le B t P (NeZero.pos P) hcop
      (rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk)
      (BGV.encrypt t (castPoly s₁) a_in (e + ((B.Q / t : ℕ) : ℤ) • 1) m) s₁ s₂ e_ksk
      (isRNSHybridKSK_rnsHybridKSKEncrypt B t P s₁ s₂ a_ksk e_ksk)
      fun j i => hksk' (Nat.ne_of_gt (Fin.pos j)) j i
    rw [hph_in] at hph
    have hdec := bgv_decrypt_rnsHybrid_of_phase B t P B_s (t / 2 + t * B_e + B.Q % t) B_ksk s₂ _
      _ _ q_err hs' hph hm' hv_in hq (by linarith)
    have hne := BGV.sub_natSmul_ne_self_of_not_dvd m 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 3. BFV Multiplication with Unscaled (`t = 1`) RNS-CRT Hybrid Relinearization -/

/-- BFV decoding-error game for homomorphic multiplication followed by unscaled (`t = 1`) RNS-CRT
hybrid relinearization (`rnsHybridRelin`): samples secret `s ← sLaw`, uniform masks `a₁, a₂` over
`ZMod B.Q`, fresh BFV noises `v₁ ← vLaw₁` and `v₂ ← vLaw₂`, uniform relinearization-key masks
`a_rlk` over `ZMod (B.Q * P)`, and RNS key errors `e_rlk ← rlkErrLaw`; encrypts `m₁, m₂` under
`castPoly s`, forms `BFV.tensorMul t ct₁ ct₂`, relinearizes via `rnsHybridRelin B 1 P rlk`, and
outputs whether `BFV.decrypt t (castPoly s)` disagrees with `m₁ * m₂`. -/
@[expose] noncomputable def rnsHybridRelinBfvDecodeErrorGame {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    [NeZero P] (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₂ =>
        vLaw₁.bind fun v₁ =>
          vLaw₂.bind fun v₂ =>
            (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_rlk =>
              rlkErrLaw.map fun e_rlk =>
                let ct₁ := BFV.encrypt t (castPoly s) a₁ v₁ m₁
                let ct₂ := BFV.encrypt t (castPoly s) a₂ v₂ m₂
                let rlk := rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk
                decide (BFV.decrypt t (castPoly s)
                  (rnsHybridRelin B 1 P rlk (BFV.tensorMul t ct₁ ct₂)) ≠ m₁ * m₂)

private theorem bfv_decrypt_rnsHybridRelin_of_phase {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    [NeZero t] [NeZero P] (B_s B₁ B₂ B_ksk : ℕ)
    (s : Negacyclic ℤ d) (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (ct₁ ct₂ : Ciphertext d B.Q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ i, |v₁.coeffs i| ≤ (B₁ : ℤ)) (hv₂ : ∀ i, |v₂.coeffs i| ≤ (B₂ : ℤ))
    (a_rlk : Fin k → Negacyclic (ZMod (B.Q * P)) d) (e_rlk : Fin k → Negacyclic ℤ d)
    (hrlk : k ≠ 0 → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ))
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
      (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) :
    BFV.decrypt t (castPoly s)
      (rnsHybridRelin B 1 P (rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk)
        (BFV.tensorMul t ct₁ ct₂)) = m₁ * m₂ := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact Fin.elim0 i
  have hadd := BFV.add_le_tensorNoiseBound (q := B.Q) (Nat.pos_of_ne_zero hd) (NeZero.pos t)
    B_s B₁ B₂
  have hsum_lt : (2 : ℚ) * ((B₁ : ℚ) + (B₂ : ℚ)) < (B.Q : ℚ) := by
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr (NeZero.pos t)
    have hnonneg : (0 : ℚ) ≤ (t : ℚ) * (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ) +
        ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) := by positivity
    nlinarith
  obtain ⟨v_t, _, _, hq_ph, hv_t⟩ := BFV.tensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂
    hph₁ hph₂ hv₁ hv₂ (by exact_mod_cast show (2 : ℚ) * (B₁ : ℚ) < (B.Q : ℚ) by linarith)
    (by exact_mod_cast show (2 : ℚ) * (B₂ : ℚ) < (B.Q : ℚ) by linarith)
  obtain ⟨q_err, hrel_ph, hq_err⟩ := phase_rnsHybridRelin_noise_le B 1 P (NeZero.pos P)
    (Nat.coprime_one_left P) (rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk)
    (BFV.tensorMul t ct₁ ct₂) s e_rlk
    (isRNSHybridKSK_rnsHybridKSKEncrypt B 1 P (s ^ 2) s a_rlk e_rlk)
    fun j i => hrlk (Nat.ne_of_gt (Fin.pos j)) j i
  refine BFV.decrypt_correct_of_rat_bound (castPoly s) _ (m₁ * m₂) (v_t - q_err) ?_ (fun i => ?_)
    hbudget
  · rw [hrel_ph, hq_ph, Nat.cast_one, one_smul, ← map_sub]
    exact congrArg castPoly (by abel)
  · have hks : |(q_err.coeffs i : ℚ)| ≤ (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ) := by
      exact_mod_cast (hq_err i).trans
        (Int.ofNat_le.mpr (rnsHybridKSNoiseBound_sum_le B s fun _ => hs))
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hv_t i) hks)

private theorem toOuterMeasure_rnsHybridBfv_le {k d : ℕ} (B : RNSBasis k) (P : ℕ) [NeZero P]
    (B_s B₁ B₂ B_ksk : ℕ) (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (δ_s δ₁ δ₂ δ_rlk : ℝ≥0) (ev : Set Bool)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : vLaw₁.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : vLaw₂.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : k ≠ 0 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (pred : Negacyclic ℤ d → Negacyclic (ZMod B.Q) d → Negacyclic (ZMod B.Q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin k → Negacyclic (ZMod (B.Q * P)) d) →
      (Fin k → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a₁ a₂ v₁ v₂ a_rlk e_rlk,
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |v₁.coeffs i| ≤ (B₁ : ℤ)) →
      (∀ i, |v₂.coeffs i| ≤ (B₂ : ℤ)) →
      (k ≠ 0 → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      pred s a₁ a₂ v₁ v₂ a_rlk e_rlk ∉ ev) :
    letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
    letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
    (sLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₁ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₂ =>
          vLaw₁.bind fun v₁ =>
            vLaw₂.bind fun v₂ =>
              (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_rlk =>
                rlkErrLaw.map fun e_rlk => pred s a₁ a₂ v₁ v₂ a_rlk e_rlk).toOuterMeasure ev ≤
      ((δ_s + δ₁ + δ₂ + (if k = 0 then 0 else δ_rlk) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  rw [add_assoc, add_assoc]
  exact ThresholdFHE.toOuterMeasure_bind_tail_le sLaw _ _ ev hs fun s hs' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
    ThresholdFHE.toOuterMeasure_bind_tail_le vLaw₁ _ _ ev hv₁ fun v₁ hv₁' =>
    ThresholdFHE.toOuterMeasure_bind_tail_le vLaw₂ _ _ ev hv₂ fun v₂ hv₂' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk =>
    toOuterMeasure_guard_map_le rlkErrLaw _ (k = 0) _ δ_rlk ev hrlk fun e_rlk hrlk' =>
    hgood s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk'

/-- Four-tail union bound for `rnsHybridRelinBfvDecodeErrorGame` (no coprimality between `t` and
`P` is required since relinearization uses `t_ks = 1`; `hrlk` is guarded by `k ≠ 0 →`). -/
theorem succProbability_rnsHybridRelinBfvDecodeErrorGame_le {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    [NeZero t] [NeZero P] (B_s B₁ B₂ B_ksk : ℕ)
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
      (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (δ_s δ₁ δ₂ δ_rlk : ℝ≥0)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : vLaw₁.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : vLaw₂.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : k ≠ 0 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk) :
    (rnsHybridRelinBfvDecodeErrorGame B t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂).succProbability ≤
      δ_s + δ₁ + δ₂ + (if k = 0 then 0 else δ_rlk) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_rnsHybridBfv_le B P B_s B₁ B₂ B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw
    δ_s δ₁ δ₂ δ_rlk {true} hs hv₁ hv₂ hrlk _ fun s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk' => ?_
  have hdec := bfv_decrypt_rnsHybridRelin_of_phase B t P B_s B₁ B₂ B_ksk s hs'
    (BFV.encrypt t (castPoly s) a₁ v₁ m₁) (BFV.encrypt t (castPoly s) a₂ v₂ m₂) m₁ m₂ v₁ v₂
    (BFV.phase_encrypt t (castPoly s) a₁ v₁ m₁) (BFV.phase_encrypt t (castPoly s) a₂ v₂ m₂)
    hv₁' hv₂' a_rlk e_rlk hrlk' hbudget
  simp [hdec]

/-- Independent sub-Gaussian tail specialization for `rnsHybridRelinBfvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies `σ_s, σ₁, σ₂, σ_rlk : ℝ≥0`. -/
theorem succProbability_rnsHybridRelinBfvDecodeErrorGame_le_of_subgaussian {k d : ℕ}
    (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P] {Ω_s Ω₁ Ω₂ Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_s B₁ B₂ B_ksk : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin k × Fin d → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub₁ : ∀ i, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ i).toMeasure)
    (hsub₂ : ∀ i, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ i).toMeasure)
    (hsub_rlk : k ≠ 0 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk ji).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
      (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) :
    (rnsHybridRelinBfvDecodeErrorGame B t P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun i => val₁ (ω i))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun i => val₂ (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω j => Negacyclic.ofCoeffs fun i => val_rlk (ω (j, i)))
      m₁ m₂).succProbability ≤
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
      (if k = 0 then 0 else Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))))) :=
  succProbability_rnsHybridRelinBfvDecodeErrorGame_le B t P B_s B₁ B₂ B_ksk _ _ _ _ m₁ m₂
    hbudget _ _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    (toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ hsub₁)
    (toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ hsub₂)
    (fun hk0 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_rlk val_rlk σ_rlk B_ksk (hsub_rlk hk0))

/-- Exact `= 1` MSB-shift overflow sharpness for `rnsHybridRelinBfvDecodeErrorGame`: shifting
`vLaw₁` by `(BFV.delta B.Q t : ℤ) • BFV.plainLift 1` when `m₂ ≠ 0` forces multiplication and
relinearization to decrypt to `(m₁ + 1) * m₂ = m₁ * m₂ + m₂ ≠ m₁ * m₂` on every supported draw. -/
theorem succProbability_rnsHybridRelinBfvDecodeErrorGame_shift_eq_one {k d : ℕ} (B : RNSBasis k)
    (t P : ℕ) [NeZero t] [NeZero P] (B_s B₁ B₂ B_ksk : ℕ)
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : m₂ ≠ 0)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s (B₁ + B.Q % t) B₂ +
      (rnsHybridKSNoiseBound B d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (hs_supp : ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hv₁_supp : ∀ v ∈ vLaw₁.support, ∀ i, |v.coeffs i| ≤ (B₁ : ℤ))
    (hv₂_supp : ∀ v ∈ vLaw₂.support, ∀ i, |v.coeffs i| ≤ (B₂ : ℤ))
    (hrlk_supp : k ≠ 0 → ∀ e ∈ rlkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsHybridRelinBfvDecodeErrorGame B t P sLaw
      (vLaw₁.map fun v => v + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1)
      vLaw₂ rlkErrLaw m₁ m₂).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hne : (m₁ + 1) * m₂ ≠ m₁ * m₂ := fun h => by
    rw [add_mul, one_mul] at h
    exact hm₂ (add_eq_left.mp h)
  have hzero : (rnsHybridRelinBfvDecodeErrorGame B t P sLaw
      (vLaw₁.map fun v => v + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1)
      vLaw₂ rlkErrLaw m₁ m₂).toOuterMeasure {false} ≤
      ((0 + 0 + 0 + if k = 0 then 0 else (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsHybridRelinBfvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_rnsHybridBfv_le B P B_s B₁ B₂ B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw
      0 0 0 0 {false}
      (toOuterMeasure_bad_le_zero_of_supp hs_supp)
      (toOuterMeasure_bad_le_zero_of_supp hv₁_supp)
      (toOuterMeasure_bad_le_zero_of_supp hv₂_supp)
      (fun hk0 => toOuterMeasure_bad_le_zero_of_supp (hrlk_supp hk0))
      _ fun s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk' => ?_
    obtain ⟨hph₁, hv₁_sh⟩ := BFV.phase_encrypt_add_shift (castPoly (q := B.Q) s) a₁ v₁ hv₁' m₁ 1
    have hdec := bfv_decrypt_rnsHybridRelin_of_phase B t P B_s (B₁ + B.Q % t) B₂ B_ksk s hs'
      (BFV.encrypt t (castPoly s) a₁ (v₁ + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1) m₁)
      (BFV.encrypt t (castPoly s) a₂ v₂ m₂) (m₁ + 1) m₂ _ v₂ hph₁
      (BFV.phase_encrypt t (castPoly s) a₂ v₂ m₂) hv₁_sh hv₂' a_rlk e_rlk hrlk' hbudget
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 4. BGV `t`-Scaled RNS-CRT Hybrid Galois Substitution/Rotation Key-Switching -/

/-- BGV decoding-error game for RNS-CRT hybrid Galois substitution key-switching
(`rnsHybridAutomorphKeySwitch`): samples integer secret `s ← sLaw`, uniform ciphertext mask `a_in`
over `ZMod B.Q`, fresh noise `e ← eLaw`, uniform automorphism-key masks `a_autk` over
`ZMod (B.Q * P)`, and RNS key errors `e_autk ← autkErrLaw`; encrypts `m` under `castPoly s`,
applies `rnsHybridAutomorphKeySwitch B t P g hg autk ct` (switching `τ_g(s) → s`), and outputs
whether `BGV.decrypt t (castPoly s)` disagrees with `galoisAutomorph g hg m`. -/
@[expose] noncomputable def rnsHybridAutBgvDecodeErrorGame {k d : ℕ} (B : RNSBasis k) (t P g : ℕ)
    [NeZero P] (hg : Odd g) (sLaw eLaw : PMF (Negacyclic ℤ d))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
      eLaw.bind fun e =>
        (PMF.uniformOfFintype (Fin k → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_autk =>
          autkErrLaw.map fun e_autk =>
            let ct := BGV.encrypt t (castPoly s) a_in e m
            let autk := rnsHybridKSKEncrypt B t P (galoisAutomorph g hg s) s a_autk e_autk
            decide (BGV.decrypt t (castPoly s)
              (rnsHybridAutomorphKeySwitch B t P g hg autk ct) ≠ galoisAutomorph g hg m)

/-- Tail union bound for `rnsHybridAutBgvDecodeErrorGame` when `Nat.Coprime g d` (so `τ_g` is an
automorphism preserving `ℓ_∞` bounds): guards `hs` with `P ≠ 1 →` and `hautk` with `k ≠ 0 →`. -/
theorem succProbability_rnsHybridAutBgvDecodeErrorGame_le {k d : ℕ} (B : RNSBasis k) (t P g : ℕ)
    [NeZero t] [NeZero P] (B_s B_e B_ksk : ℕ) (hcop : Nat.Coprime t P) (hg : Odd g)
    (hcop_g : Nat.Coprime g d) (sLaw eLaw : PMF (Negacyclic ℤ d))
    (autkErrLaw : PMF (Fin k → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_autk : ℝ≥0)
    (hs : P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hautk : k ≠ 0 →
      autkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_autk) :
    (rnsHybridAutBgvDecodeErrorGame B t P g hg sLaw eLaw autkErrLaw m).succProbability ≤
      (if P = 1 then 0 else δ_s) + δ_e + (if k = 0 then 0 else δ_autk) := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine toOuterMeasure_rnsHybridBgvInner_le B P B_s B_e B_ksk sLaw eLaw autkErrLaw
    δ_s δ_e δ_autk {true} hs he hautk _ fun s a_in e a_autk e_autk hs' he' hautk' => ?_
  obtain ⟨q_err, hph, hq⟩ := phase_rnsHybridAutomorphKeySwitch_noise_le B t P g (NeZero.pos P)
    hcop hg (rnsHybridKSKEncrypt B t P (galoisAutomorph g hg s) s a_autk e_autk)
    (BGV.encrypt t (castPoly s) a_in e m) s e_autk
    (isRNSHybridKSK_rnsHybridKSKEncrypt B t P (galoisAutomorph g hg s) s a_autk e_autk)
    fun j i => hautk' (Nat.ne_of_gt (Fin.pos j)) j i
  rw [BGV.phase_encrypt, castPoly, ← mapPoly_galoisAutomorph, ← castPoly] at hph
  have hmod : castPoly (q := t) (galoisAutomorph g hg (centerLiftPoly m + (t : ℤ) • e)) =
      galoisAutomorph g hg m := by
    rw [castPoly, mapPoly_galoisAutomorph, ← castPoly, map_add, castPoly_centerLiftPoly,
      castPoly_smul_self, add_zero]
  have hdec := bgv_decrypt_rnsHybrid_of_phase B t P B_s (t / 2 + t * B_e) B_ksk s _ _ _ q_err
    hs' hph hmod (abs_galoisAutomorph_le hg hcop_g (BGV.abs_encrypt_phase_le m he')) hq
    (by rwa [add_assoc, ← mul_add])
  simp [hdec]

/-- Independent sub-Gaussian tail specialization for `rnsHybridAutBgvDecodeErrorGame` with distinct
finite coordinate carriers and unguarded variance proxies `σ_s, σ_e, σ_autk : ℝ≥0`. -/
theorem succProbability_rnsHybridAutBgvDecodeErrorGame_le_of_subgaussian {k d : ℕ} (B : RNSBasis k)
    (t P g : ℕ) [NeZero t] [NeZero P] {Ω_s Ω_e Ω_autk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_autk] [MeasurableSpace Ω_autk] [MeasurableSingletonClass Ω_autk]
    (B_s B_e B_ksk : ℕ) (hcop : Nat.Coprime t P) (hg : Odd g) (hcop_g : Nat.Coprime g d)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_autk : Ω_autk → ℤ) (μ_autk : Fin k × Fin d → PMF Ω_autk) (σ_autk : ℝ≥0)
    (hsub_s : P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_autk : k ≠ 0 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_autk x : ℝ)) (σ_autk ^ 2) (μ_autk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s))) < B.Q) :
    (rnsHybridAutBgvDecodeErrorGame B t P g hg
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_autk).map fun ω j =>
        Negacyclic.ofCoeffs fun i => val_autk (ω (j, i)))
      m).succProbability ≤
      (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
      (if k = 0 then 0 else Real.toNNReal (((k * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_autk : ℝ) ^ 2))))) :=
  succProbability_rnsHybridAutBgvDecodeErrorGame_le B t P g B_s B_e B_ksk hcop hg hcop_g _ _ _ m
    hbudget _ _ _
    (fun hP1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hP1))
    (toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e hsub_e)
    (fun hk0 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_autk val_autk σ_autk B_ksk (hsub_autk hk0))

/-- Exact `= 1` modular wrap-around sharpness for `rnsHybridAutBgvDecodeErrorGame`: shifting `eLaw`
by `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q` forces decryption to
`galoisAutomorph g hg m - (B.Q : ZMod t) • 1 ≠ galoisAutomorph g hg m` on every supported draw
(`NeZero t` is derived internally from `hbudget`). -/
theorem succProbability_rnsHybridAutBgvDecodeErrorGame_shift_eq_one {k d : ℕ} [NeZero d]
    (B : RNSBasis k) (t P g : ℕ) [NeZero P] (B_s B_e B_ksk : ℕ)
    (hcop : Nat.Coprime t P) (hg : Odd g) (hcop_g : Nat.Coprime g d) (hdvd : ¬ t ∣ B.Q)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound B d P B_ksk (d * B_s)) +
      B.Q % t) < B.Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hautk_supp : k ≠ 0 → ∀ e ∈ autkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsHybridAutBgvDecodeErrorGame B t P g hg sLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) autkErrLaw
      m).succProbability = 1 := by
  have : NeZero t := neZero_of_bgv_shift_budget B hbudget
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (rnsHybridAutBgvDecodeErrorGame B t P g hg sLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) autkErrLaw
      m).toOuterMeasure {false} ≤
      (((if P = 1 then 0 else (0 : ℝ≥0)) + 0 + if k = 0 then 0 else (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsHybridAutBgvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_rnsHybridBgvInner_le B P B_s B_e B_ksk sLaw eLaw autkErrLaw 0 0 0
      {false} (fun hP1 => toOuterMeasure_bad_le_zero_of_supp (hs_supp hP1))
      (toOuterMeasure_bad_le_zero_of_supp he_supp)
      (fun hk0 => toOuterMeasure_bad_le_zero_of_supp (hautk_supp hk0))
      _ fun s a_in e a_autk e_autk hs' he' hautk' => ?_
    obtain ⟨hph_in, hm', hv_in⟩ := BGV.phase_encrypt_add_shift (castPoly (q := B.Q) s) a_in e 1
      he' (fun i => by
        rw [Negacyclic.coeffs_one]
        split_ifs <;> simp) m
    rw [map_one] at hm'
    obtain ⟨q_err, hph, hq⟩ := phase_rnsHybridAutomorphKeySwitch_noise_le B t P g (NeZero.pos P)
      hcop hg (rnsHybridKSKEncrypt B t P (galoisAutomorph g hg s) s a_autk e_autk)
      (BGV.encrypt t (castPoly s) a_in (e + ((B.Q / t : ℕ) : ℤ) • 1) m) s e_autk
      (isRNSHybridKSK_rnsHybridKSKEncrypt B t P (galoisAutomorph g hg s) s a_autk e_autk)
      fun j i => hautk' (Nat.ne_of_gt (Fin.pos j)) j i
    rw [hph_in, castPoly, ← mapPoly_galoisAutomorph, ← castPoly] at hph
    have hmod : castPoly (q := t) (galoisAutomorph g hg
        (centerLiftPoly m + (t : ℤ) • e - ((B.Q % t : ℕ) : ℤ) • 1)) =
        galoisAutomorph g hg m - (B.Q : ZMod t) • 1 := by
      rw [castPoly, mapPoly_galoisAutomorph, ← castPoly, hm', map_sub, galoisAutomorph_smul,
        map_one]
    have hdec := bgv_decrypt_rnsHybrid_of_phase B t P B_s (t / 2 + t * B_e + B.Q % t) B_ksk s _
      _ _ q_err hs' hph hmod (abs_galoisAutomorph_le hg hcop_g hv_in) hq (by linarith)
    have hne := BGV.sub_natSmul_ne_self_of_not_dvd (galoisAutomorph g hg m) 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 5. Non-Degenerate Witnesses (`B = [47, 53]`, `Q = 2491`, `P = 11`, `d = 2`, `t = 3`) -/

private def witBasis : RNSBasis 2 where
  q := ![47, 53]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem wit_exp_neg8_le : Real.exp (-(8 : ℝ)) ≤ 1 / 25 := by
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h25 : (25 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h25

private theorem wit_tail3_lt_one :
    Real.toNNReal (((2 : ℕ) : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 : ℕ) : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((2 * 2 : ℕ) : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h8 := wit_exp_neg8_le
  norm_num at h8 ⊢
  linarith

private theorem wit_supp_poly {p : Negacyclic ℤ 2}
    (hp : p ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).support) (i : Fin 2) :
    |p.coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witCoin]

private theorem wit_supp_ksk {e : Fin 2 → Negacyclic ℤ 2}
    (he : e ∈ ((Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))).support)
    (j i : Fin 2) : |(e j).coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at he
  obtain ⟨ω, -, rfl⟩ := he
  cases h : ω (j, i) <;> simp [h, witCoin]

private theorem wit_Q_eq : witBasis.Q = 2491 := by decide

private theorem wit_ks_P11 : rnsHybridKSNoiseBound witBasis 2 11 3 6 = 29 := by
  have hsum : (∑ j : Fin 2, witBasis.q j / 2) = 49 := by decide
  simp only [rnsHybridKSNoiseBound, hsum]

private theorem wit_ks_P1 : rnsHybridKSNoiseBound witBasis 2 1 3 6 = 294 := by
  have hsum : (∑ j : Fin 2, witBasis.q j / 2) = 49 := by decide
  simp only [rnsHybridKSNoiseBound_one, hsum]

-- Witness 1: BGV RNS-CRT hybrid key-switching (`< 1` sub-Gaussian bound and `= 1` wrap-around
-- overflow sharpness) at `k = 2` distinct coprime primes `B = [47, 53]` (`Q = 2491`, `¬ 3 ∣ Q`),
-- auxiliary modulus `P = 11` strictly suppressing noise (`29 < 294` vs `P = 1`), `d = 2`, `t = 3`,
-- uniform masks, random `±1` coin secrets and errors, and non-constant plaintext `m = ![1, 2]`.
private example :
    let polyLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    Nat.Prime 47 ∧ Nat.Prime 53 ∧
      rnsHybridKSNoiseBound witBasis 2 11 3 6 < rnsHybridKSNoiseBound witBasis 2 1 3 6 ∧
      (rnsHybridKsBgvDecodeErrorGame witBasis 3 11 polyLaw polyLaw polyLaw kskLaw
        m).succProbability < 1 ∧
      (rnsHybridKsBgvDecodeErrorGame witBasis 3 11 polyLaw polyLaw
        (polyLaw.map fun e => e + ((witBasis.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        kskLaw m).succProbability = 1 := by
  intro polyLaw kskLaw m
  have hlt : rnsHybridKSNoiseBound witBasis 2 11 3 6 < rnsHybridKSNoiseBound witBasis 2 1 3 6 :=
    (rnsHybridKSNoiseBound_lt_one_iff witBasis 2 11 3 6 (by decide)).mpr (by
      rw [show (∑ j : Fin 2, witBasis.q j / 2) = 49 by decide]
      omega)
  have hle := succProbability_rnsHybridKsBgvDecodeErrorGame_le_of_subgaussian
    witBasis 3 11 3 3 3 (by decide) polyLaw witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by
      rw [wit_Q_eq, wit_ks_P11]
      omega)
  have hndvd : ¬ 3 ∣ witBasis.Q := by
    rw [wit_Q_eq]
    decide
  refine ⟨by decide, by decide, hlt,
    hle.trans_lt (by
      simpa only [show (11 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] using
        wit_tail3_lt_one),
    succProbability_rnsHybridKsBgvDecodeErrorGame_shift_eq_one witBasis 3 11 3 3 3 (by decide)
      hndvd polyLaw polyLaw polyLaw kskLaw m (by
        rw [wit_Q_eq, wit_ks_P11]
        omega) (fun _ _ hp => wit_supp_poly hp) (fun _ hp => wit_supp_poly hp)
      (fun _ _ he => wit_supp_ksk he)⟩

-- Witness 2: BFV multiplication with unscaled (`t = 1`) RNS-CRT hybrid relinearization (`< 1`
-- sub-Gaussian bound, `= 1` MSB-shift sharpness, and strict budget separation over unscaled
-- `P = 1`: `1555.1 < 2491 < 3145.1`) at `B = [47, 53]`, `P = 11`, `d = 2`, `t = 3`,
-- `m₁ = ![1, 2]`, `m₂ = ![2, 1]`.
private example :
    let polyLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (witBasis.Q : ℚ) < 2 * ((3 : ℚ) * (BFV.tensorNoiseBound 2 3 witBasis.Q 3 3 3 +
        (rnsHybridKSNoiseBound witBasis 2 1 3 6 : ℚ)) +
        ((witBasis.Q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) ∧
      (rnsHybridRelinBfvDecodeErrorGame witBasis 3 11 polyLaw polyLaw polyLaw kskLaw
        m₁ m₂).succProbability < 1 ∧
      (rnsHybridRelinBfvDecodeErrorGame witBasis 3 11 polyLaw
        (polyLaw.map fun v => v + (BFV.delta witBasis.Q 3 : ℤ) • BFV.plainLift (t := 3) 1)
        polyLaw kskLaw m₁ m₂).succProbability = 1 := by
  intro polyLaw kskLaw m₁ m₂
  have hsep : (witBasis.Q : ℚ) < 2 * ((3 : ℚ) * (BFV.tensorNoiseBound 2 3 witBasis.Q 3 3 3 +
      (rnsHybridKSNoiseBound witBasis 2 1 3 6 : ℚ)) +
      ((witBasis.Q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) := by
    rw [wit_Q_eq, wit_ks_P1]
    norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  have hle := succProbability_rnsHybridRelinBfvDecodeErrorGame_le_of_subgaussian
    witBasis 3 11 3 3 3 3 witCoin _ 1 witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂ (by
      rw [wit_Q_eq, wit_ks_P11]
      norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound])
  refine ⟨hsep, hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_rnsHybridRelinBfvDecodeErrorGame_shift_eq_one witBasis 3 11 3 3 3 3
      polyLaw polyLaw polyLaw kskLaw m₁ m₂ (by decide) (by
        rw [wit_Q_eq, wit_ks_P11]
        norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound])
      (fun _ hp => wit_supp_poly hp) (fun _ hp => wit_supp_poly hp) (fun _ hp => wit_supp_poly hp)
      (fun _ _ he => wit_supp_ksk he)⟩
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, NNReal.coe_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h8 := wit_exp_neg8_le
  norm_num at h8 ⊢
  linarith

-- Witness 3: BGV RNS-CRT hybrid Galois rotation (`g = 3`, `d = 2`, nontrivial `τ_3(m) ≠ m`,
-- `< 1` sub-Gaussian bound and `= 1` wrap-around sharpness) at `B = [47, 53]`, `P = 11`, `t = 3`.
private example :
    let polyLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))
    let hg : Odd 3 := by decide
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    galoisAutomorph 3 hg m ≠ m ∧
      (rnsHybridAutBgvDecodeErrorGame witBasis 3 11 3 hg polyLaw polyLaw kskLaw
        m).succProbability < 1 ∧
      (rnsHybridAutBgvDecodeErrorGame witBasis 3 11 3 hg polyLaw
        (polyLaw.map fun e => e + ((witBasis.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        kskLaw m).succProbability = 1 := by
  intro polyLaw kskLaw hg m
  have hrot : galoisAutomorph 3 hg m ≠ m := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 1) h
    have hv : (galoisAutomorph 3 hg m).coeffs 1 = 1 := by decide
    have hm1 : m.coeffs 1 = 2 := by decide
    rw [hv, hm1] at h1
    exact absurd h1 (by decide)
  have hle := succProbability_rnsHybridAutBgvDecodeErrorGame_le_of_subgaussian
    witBasis 3 11 3 3 3 3 (by decide) hg (by decide) witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by
      rw [wit_Q_eq, wit_ks_P11]
      omega)
  have hndvd : ¬ 3 ∣ witBasis.Q := by
    rw [wit_Q_eq]
    decide
  refine ⟨hrot,
    hle.trans_lt (by
      simpa only [show (11 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] using
        wit_tail3_lt_one),
    succProbability_rnsHybridAutBgvDecodeErrorGame_shift_eq_one witBasis 3 11 3 3 3 3
      (by decide) hg (by decide) hndvd polyLaw polyLaw kskLaw m (by
        rw [wit_Q_eq, wit_ks_P11]
        omega) (fun _ _ hp => wit_supp_poly hp) (fun _ hp => wit_supp_poly hp)
      (fun _ _ he => wit_supp_ksk he)⟩

end Cslib.Crypto.RLWE
