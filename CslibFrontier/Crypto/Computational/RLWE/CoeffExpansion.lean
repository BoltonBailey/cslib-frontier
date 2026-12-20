/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue

/-!
# Oblivious RLWE Coefficient Expansion over `Negacyclic (ZMod Q) (2 ^ m')`

Formalizes the Angel–Chen–Laine–Setty (SealPIR) oblivious coefficient expansion algorithm and its
single-query indistinguishability over the negacyclic ring `R_Q = ℤ_Q[X] / (X^{2^{m'}} + 1)`,
stacked on `CslibFrontier.Crypto.Computational.RLWE.Automorphism`, `KeySwitch`, `BFV.Basic`, and
`RankOne`:

1. **Expansion keys and shifted half-trace identities** (`stepAutomorph`, `ExpandKey`,
   `IsExpandKey`, `queryScale`, `halfTrace_sub_cancel_of_support`,
   `coeffs_negacyclicMonomial_two_mul_sub_mul`, `coeffs_negacyclicMonomial_mul_halfTrace_sub`):
   bundles the `m` unscaled BFV Galois key-switching keys for `τ_{2^{m'} / 2^r + 1}` (`r : Fin m`)
   and proves that subtracting `τ_{2^{m'} / 2^r + 1}(p)` and multiplying by `X^{2 * 2^{m'} - 2^r}`
   shifts surviving odd-parity multiples of `2^r` down by `2^r` without sign flip.
2. **Single-level butterfly step and `m`-level binary expansion tree** (`StepOut`, `expandStep`,
   `expandStep_phase_and_noise_le`, `ExpandTree`, `expandBuild`, `expandWithCount`, `expand`,
   `expandBuild_phase_and_noise_le`, `expand_phase_and_noise_le`, `expand_bfv_decrypt_eq`,
   `expand_keySwitch_count_eq`): unpacks a compressed query ciphertext with phase
   `((2^m : ZMod Q)⁻¹ * Δ_q) • s + castPoly e_0` (`s` supported on indices `< 2^m`) into `2^m`
   constant-slot BFV ciphertexts with sharp `ℓ_∞` noise bound
   `2^m * B_0 + (2^m - 1) * (ℓ * 2^{m'} * (2^b - 1) * B_ksk)`, BFV decryption correctness, and
   exact `2^m - 1` `automorphKeySwitch` call count.
3. **Key/ciphertext laws, approximate uniform samplers, and asymptotic indistinguishability**
   (`RawExpandKey`, `ExpandKey.ofRaw`, `uniformExpandKey`, `expandKSKLaw`, `withKeyLaw`,
   `withUniformKeyLaw`, `uniformLaw`, `keys_advantage_le`, `keys_oneTime_advantage_le`,
   `exists_isPPTOn_approxUniformCiphertext`, `exists_isPPTOn_approxUniformExpandKey`,
   `CircularSecure`, `indistinguishable_withUniformKeyEnsemble_of_circularSecure`,
   `withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith`,
   `indistinguishable_of_circularSecure_moduleLWEWith`,
   `indistinguishable_of_circularSecure_moduleLWE`): decomposes the distinguishing advantage of a
   compressed query ciphertext paired with its `m` Galois expansion keys from uniform (or between
   two fixed plaintexts) into the novel Galois circular-security decoupling gap `CircularSecure`
   plus rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

Expansion correctness results are deterministic algebraic phase identities, exact key-switch
counts, and worst-case `ℓ_∞` noise bounds over `Negacyclic (ZMod Q) (2 ^ m')`. Security statements
prove **single-query, fixed-plaintext indistinguishability** of the joint `(ct_s, ksks)` pair
against uniform strict-PPT word distinguishers, with no encryption oracle or adversary message
choice. Arbitrary secret/error laws are parameterized by the caller (matching
`DecisionModuleLWEWith`), while correctness requires short secrets/errors whose bounds are separate
from the uniform-secret specialization `indistinguishable_of_circularSecure_moduleLWE`. Primary
paper PDFs were not locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.CoeffExpansion.ExpandKey`, `Cslib.Crypto.RLWE.CoeffExpansion.IsExpandKey`:
  bundle of `m` Galois key-switching keys for `τ_{2^{m'} / 2^r + 1}` and its unscaled BFV validity
  predicate.
* `Cslib.Crypto.RLWE.CoeffExpansion.queryScale`: pre-scaling factor `(2^m : ZMod Q)⁻¹ * Δ_q`.
* `Cslib.Crypto.RLWE.CoeffExpansion.StepOut`, `Cslib.Crypto.RLWE.CoeffExpansion.expandStep`:
  single-level butterfly step output and operation.
* `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree`,
  `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree.eval`,
  `Cslib.Crypto.RLWE.CoeffExpansion.ExpandTree.internalNodes`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandWithCount`, `Cslib.Crypto.RLWE.CoeffExpansion.expand`:
  `m`-level binary expansion tree, instrumented key-switch counter, and full expansion algorithm.
* `Cslib.Crypto.RLWE.CoeffExpansion.RawExpandKey`,
  `Cslib.Crypto.RLWE.CoeffExpansion.ExpandKey.ofRaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformExpandKey`: raw finite representation and uniform law on
  `ExpandKey m m' Q ℓ`.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandKSKLaw`, `Cslib.Crypto.RLWE.CoeffExpansion.withKeyLaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyLaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformLaw`: real, decoupled-key hybrid, and uniform joint laws
  for `(ct_s, ksks)`.
* `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandKey`,
  `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandAndSample`,
  `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandPair`: canonical word encodings.
* `Cslib.Crypto.RLWE.CoeffExpansion.circularRealEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.circularIdealEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.CircularSecure`,
  `Cslib.Crypto.RLWE.CoeffExpansion.realEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformEnsemble`: word ensembles and novel Galois expansion
  circular-security assumption.

## Main results

* `Cslib.Crypto.RLWE.CoeffExpansion.halfTrace_sub_cancel_of_support`,
  `Cslib.Crypto.RLWE.CoeffExpansion.coeffs_negacyclicMonomial_two_mul_sub_mul`,
  `Cslib.Crypto.RLWE.CoeffExpansion.coeffs_negacyclicMonomial_mul_halfTrace_sub`: shifted
  half-trace difference identities.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandStep_phase_and_noise_le`: single-level phase, support,
  and sharp `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandWithCount_fst_eq`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild_internalNodes`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_keySwitch_count_eq`: exact `2^m - 1`
  `automorphKeySwitch` call count.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandBuild_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.expand_bfv_decrypt_eq`: full `m`-level expansion phase, sharp
  `ℓ_∞` noise bound, and BFV constant-slot decryption correctness.
* `Cslib.Crypto.RLWE.CoeffExpansion.keys_advantage_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.keys_oneTime_advantage_le`: concrete single-query and
  two-message hybrid distinguishing advantage bounds.
* `Cslib.Crypto.RLWE.CoeffExpansion.exists_isPPTOn_approxUniformCiphertext`,
  `Cslib.Crypto.RLWE.CoeffExpansion.exists_isPPTOn_approxUniformExpandKey`: uniform PPT approximate
  samplers for encoded uniform ciphertexts and expansion keys.
* `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_withUniformKeyEnsemble_of_circularSecure`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_of_circularSecure_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_of_circularSecure_moduleLWE`: decoupled-key
  and Module-LWE hybrid hops and combined asymptotic indistinguishability steps.

## References

Background references for oblivious RLWE coefficient expansion, BFV encryption, and Module-LWE
(primary PDFs were not locally inspected for internal theorem/section locators):

* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE S&P 2018, pp. 962–979.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.CoeffExpansion

/-! ## Expansion Keys, Butterfly Steps, and Binary Expansion Tree -/

section

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### Expansion Keys, Pre-Scaling, and Shifted Half-Trace Identities -/

/-- `m` RLWE Galois automorphism key-switching keys for coefficient expansion from `2^m` packed
coefficients inside ring degree `2^{m'}`. -/
@[ext]
structure ExpandKey (m m' Q ℓ : ℕ) where
  /-- Automorphism key-switching key for `τ_{2^{m'} / 2^r + 1}` at level `r : Fin m`. -/
  keys : Fin m → KeySwitchKey (2 ^ m') Q ℓ

/-- The level-`r` Galois automorphism `τ_{2^{m'} / 2^r + 1}` on `Negacyclic R (2 ^ m')`. -/
@[expose] def stepAutomorph {R : Type*} [CommRing R] {m m' : ℕ} (hm : m ≤ m') (r : Fin m) :
    Negacyclic R (2 ^ m') →+* Negacyclic R (2 ^ m') :=
  galoisAutomorph (2 ^ m' / 2 ^ r.val + 1) (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm))

/-- Validity predicate for an expansion key `ksks` under secret `z`: for each level `r : Fin m`,
`ksks.keys r` is an unscaled BFV key-switching key for `τ_{2^{m'} / 2^r + 1}(z) → z` with integer
noise bounded by `B_ksk` in `ℓ_∞` norm. -/
@[expose] def IsExpandKey {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ) (B_ksk : ℕ) : Prop :=
  ∀ r : Fin m, ∃ e_int : Fin ℓ → Negacyclic ℤ (2 ^ m'),
    IsKSK b z (stepAutomorph hm r z) (ksks.keys r) e_int ∧
    ∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(e_int j).coeffs i| ≤ B_ksk

/-- Pre-scaling factor `(2^m : ZMod Q)⁻¹ * Δ_q` compensating the `2^m` blowup of `m`-level
coefficient expansion. -/
@[expose] def queryScale (q Q m : ℕ) : ZMod Q :=
  (2 ^ m : ZMod Q)⁻¹ * (BFV.delta Q q : ZMod Q)

/-- In `ZMod Q` with `Odd Q`, `(2 ^ m : ZMod Q) * (2 ^ m : ZMod Q)⁻¹ = 1`. -/
private theorem two_pow_mul_inv_eq_one_of_odd {Q : ℕ} (hQ : Odd Q) (m : ℕ) :
    (2 ^ m : ZMod Q) * (2 ^ m : ZMod Q)⁻¹ = 1 := by
  have hcop : Nat.Coprime (2 ^ m) Q := ((Nat.coprime_two_right.mpr hQ).pow_right m).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one (2 ^ m) hcop

/-- Half-trace difference cancellation when `p` is supported on multiples of `2^r`:
`p - τ_{2^m / 2^r + 1}(p)` doubles coefficients with `2^r ∣ i` and `2^{r+1} ∤ i`, and annihilates
all others. -/
theorem halfTrace_sub_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0) (i : Fin (2 ^ m)) :
    (p - galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ r ∣ i.val ∧ ¬ 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  have hadd := halfTrace_cancel_of_support hr p hsupp i
  have hsub : (p - galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      2 * p.coeffs i -
        (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i := by
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub, hadd]
  by_cases hr1 : 2 ^ r ∣ i.val
  · by_cases hr2 : 2 ^ (r + 1) ∣ i.val <;> simp [hr1, hr2]
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hr1 (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    simp [hr1, hnot, hsupp i hr1]

/-- Coefficient formula for shifting a negacyclic polynomial down by `X^{2d - s}` (`s ≤ d`):
moves coefficient `i + s` to index `i` without sign change when `i + s < d`, and negates the
wrapped tail coefficient `i + s - d` otherwise. -/
theorem coeffs_negacyclicMonomial_two_mul_sub_mul {R : Type*} [CommRing R] {d s : ℕ}
    (hsd : s ≤ d) (q : Negacyclic R d) (i : Fin d) :
    (negacyclicMonomial (2 * d - s) * q).coeffs i =
      if h : i.val + s < d then
        q.coeffs ⟨i.val + s, h⟩
      else
        -q.coeffs ⟨i.val + s - d, by omega⟩ := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases hs0 : s = 0
  · subst hs0
    have h2d : negacyclicMonomial (R := R) (d := d) (2 * d - 0) = 1 := by
      ext j
      simp only [Nat.sub_zero, coeffs_negacyclicMonomial, Nat.mul_mod_left,
        Nat.mul_div_left 2 hd, neg_sq, one_pow, Negacyclic.coeffs_one]
      by_cases hj : j.val = 0 <;> simp [hj, eq_comm]
    rw [h2d, one_mul, dite_eq_left (by omega : i.val + 0 < d)]
    rfl
  · by_cases hsd' : s = d
    · have h2dd : 2 * d - s = d := by omega
      have hds : negacyclicMonomial (R := R) (d := d) (2 * d - s) = -1 := by
        ext j
        simp only [h2dd, coeffs_negacyclicMonomial, Nat.mod_self,
          Nat.div_self hd, pow_one, Negacyclic.coeffs_neg]
        by_cases hj : j.val = 0 <;> simp [hj, eq_comm]
      rw [hds, neg_one_mul, dite_eq_right (by omega : ¬ (i.val + s < d)), Negacyclic.coeffs_neg,
        Pi.neg_apply]
      exact congrArg (fun x => -q.coeffs x) (Fin.ext (by dsimp only; omega))
    · have hs0_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hsd_lt : s < d := lt_of_le_of_ne hsd hsd'
      have hmod : (2 * d - s) % d = d - s := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (2 * d - s) / d = 1 := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_div_left _ (by omega),
          Nat.div_eq_of_lt (by omega)]
      let j₀ : Fin d := ⟨d - s, by omega⟩
      rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j₀]
      · simp only [coeffs_negacyclicMonomial, hmod, hdiv, j₀, ↓reduceIte, pow_one, rotMatrix,
          Matrix.of_apply]
        by_cases hlt : i.val + s < d
        · have hnot : ¬ (d - s ≤ i.val) := by omega
          rw [dite_eq_right hnot, dite_eq_left hlt, neg_mul_neg, mul_one]
          exact congrArg q.coeffs (Fin.ext (by dsimp only; omega))
        · have hle : d - s ≤ i.val := by omega
          rw [dite_eq_left hle, dite_eq_right hlt, mul_neg_one]
          exact congrArg (fun x => -q.coeffs x) (Fin.ext (by dsimp only; omega))
      · intro j _ hj
        have hne : d - s ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [coeffs_negacyclicMonomial, hmod, hne]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj

/-- Shifted half-trace difference: multiplying `p - τ_{2^{m'} / 2^r + 1}(p)` by
`X^{2 * 2^{m'} - 2^r}` moves surviving coefficients from `i + 2^r` down to `i` (with
`2^{r + 1} ∣ i`) without sign flip. -/
theorem coeffs_negacyclicMonomial_mul_halfTrace_sub {R : Type*} [CommRing R] {m' r : ℕ}
    (hr : r < m') (p : Negacyclic R (2 ^ m'))
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0) (i : Fin (2 ^ m')) :
    (negacyclicMonomial (2 * 2 ^ m' - 2 ^ r) *
        (p - galoisAutomorph (2 ^ m' / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p)).coeffs i =
      if h : 2 ^ (r + 1) ∣ i.val ∧ i.val + 2 ^ r < 2 ^ m' then
        2 * p.coeffs ⟨i.val + 2 ^ r, h.2⟩
      else 0 := by
  have h2r_lt : 2 ^ r < 2 ^ m' := Nat.pow_lt_pow_right (by decide) hr
  rw [coeffs_negacyclicMonomial_two_mul_sub_mul h2r_lt.le]
  by_cases hlt : i.val + 2 ^ r < 2 ^ m'
  · rw [dite_eq_left hlt, halfTrace_sub_cancel_of_support hr p hsupp]
    have hiff : (2 ^ r ∣ i.val + 2 ^ r ∧ ¬ 2 ^ (r + 1) ∣ i.val + 2 ^ r) ↔ 2 ^ (r + 1) ∣ i.val := by
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨t, ht⟩ := (Nat.dvd_add_self_right.mp h1)
        have ht_even : 2 ∣ t := by
          by_contra hodd
          apply h2
          have ht1 : t + 1 = 2 * ((t + 1) / 2) := by omega
          refine ⟨(t + 1) / 2, ?_⟩
          rw [ht, pow_succ, mul_assoc, ← ht1]
          ring
        obtain ⟨u, rfl⟩ := ht_even
        exact ⟨u, by rw [ht, pow_succ]; ring⟩
      · intro h2
        refine ⟨dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h2) dvd_rfl, fun h3 => ?_⟩
        have hdvd : 2 ^ (r + 1) ∣ 2 ^ r := by
          have := Nat.dvd_sub h3 h2
          rwa [Nat.add_sub_cancel_left] at this
        have hle := Nat.le_of_dvd (Nat.two_pow_pos r) hdvd
        rw [pow_succ] at hle
        omega
    by_cases h2 : 2 ^ (r + 1) ∣ i.val
    · rw [ite_eq_left (hiff.mpr h2), dite_eq_left ⟨h2, hlt⟩]
    · rw [ite_eq_right (mt hiff.mp h2), dite_eq_right (fun h => h2 h.1)]
  · rw [dite_eq_right hlt, dite_eq_right (fun h => hlt h.2),
      halfTrace_sub_cancel_of_support hr p hsupp]
    have hnot : ¬ (2 ^ r ∣ i.val + 2 ^ r - 2 ^ m' ∧ ¬ 2 ^ (r + 1) ∣ i.val + 2 ^ r - 2 ^ m') := by
      rintro ⟨h1, h2⟩
      have hsmall : i.val + 2 ^ r - 2 ^ m' < 2 ^ r := by omega
      have hzero : i.val + 2 ^ r - 2 ^ m' = 0 := Nat.eq_zero_of_dvd_of_lt h1 hsmall
      exact h2 (hzero ▸ dvd_zero _)
    rw [ite_eq_right hnot, neg_zero]

/-! ### Single-Level Butterfly Step `expandStep` -/

/-- Output pair `(even, odd)` of a single coefficient-expansion butterfly step. -/
@[ext]
structure StepOut (d Q : ℕ) where
  /-- Even-branch ciphertext `ct + τ_{k_r}(ct)`. -/
  even : Ciphertext d Q
  /-- Odd-branch ciphertext `X^{2d - 2^r} * (ct - τ_{k_r}(ct))`. -/
  odd : Ciphertext d Q

/-- Single oblivious coefficient-expansion step at level `r : Fin m`: performs one automorphism
key switch `ct_rot := τ_{2^{m'} / 2^r + 1}(ct)` and returns `even := ct + ct_rot` and
`odd := X^{2 * 2^{m'} - 2^r} * (ct - ct_rot)`. -/
@[expose] def expandStep {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m') Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    StepOut (2 ^ m') Q :=
  let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
  let ct_rot := automorphKeySwitch b ℓ (2 ^ m' / 2 ^ r.val + 1) hk ksk_r ct
  { even := ct + ct_rot
    odd := (ct - ct_rot).mulConst (negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val)) }

/-- Phase, support, and sharp `ℓ_∞` noise bound for `expandStep`: if `ct` has phase
`p + castPoly e_in` with `‖e_in‖_∞ ≤ B_in` and `p` supported on multiples of `2^r`, then both
output branches have phases supported on multiples of `2^{r + 1}` with surviving coefficients
doubled and output noise bounded by `2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk`. -/
theorem expandStep_phase_and_noise_le {m m' Q ℓ B_ksk B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksk_r : KeySwitchKey (2 ^ m') Q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (hksk : IsKSK b z (stepAutomorph hm r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m') Q) (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m'))
    (hph : ct.phase z = p + castPoly e_in)
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j.val → p.coeffs j = 0)
    (he_in : ∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) :
    let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
    let k_r := 2 ^ m' / 2 ^ r.val + 1
    let step := expandStep hm b r ksk_r ct
    let p_even := p + galoisAutomorph k_r hk p
    let p_odd := negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val) * (p - galoisAutomorph k_r hk p)
    ∃ e_even e_odd : Negacyclic ℤ (2 ^ m'),
      step.even.phase z = p_even + castPoly e_even ∧
      step.odd.phase z = p_odd + castPoly e_odd ∧
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (r.val + 1) ∣ i.val →
        p_even.coeffs i = 0 ∧ p_odd.coeffs i = 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_even.coeffs i = if 2 ^ (r.val + 1) ∣ i.val then 2 * p.coeffs i else 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_odd.coeffs i =
          if h : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + 2 ^ r.val < 2 ^ m' then
            2 * p.coeffs ⟨i.val + 2 ^ r.val, h.2⟩
          else 0) ∧
      (∀ i : Fin (2 ^ m'),
        |e_even.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) ∧
      (∀ i : Fin (2 ^ m'),
        |e_odd.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) := by
  dsimp only
  have hrm' : r.val < m' := Nat.lt_of_lt_of_le r.isLt hm
  let k_r := 2 ^ m' / 2 ^ r.val + 1
  have hk : Odd k_r := odd_two_pow_div_add_one hrm'
  have hcop : Nat.Coprime k_r (2 ^ m') := (Nat.coprime_two_right.mpr hk).pow_right m'
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hQ k_r hk z ksk_r e_ksk
    hksk he_ksk ct
  let e_ks := polyDecomp b ℓ (galoisAutomorph k_r hk ct.mask) ⬝ᵥ e_ksk
  let e_even := e_in + galoisAutomorph k_r hk e_in - e_ks
  let e_odd := negacyclicMonomial (2 * 2 ^ m' - 2 ^ r.val) *
    (e_in - galoisAutomorph k_r hk e_in + e_ks)
  have htri_bd (x y w : ℤ) (hx : |x| ≤ B_in) (hy : |y| ≤ B_in)
      (hw : |w| ≤ (ℓ : ℤ) * ((2 ^ m' : ℕ) : ℤ) * ((2 ^ b - 1 : ℕ) : ℤ) * (B_ksk : ℤ)) :
      |x + y + w| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ) :=
    ((abs_add_le (x + y) w).trans (add_le_add (abs_add_le x y) le_rfl)).trans
      ((add_le_add (add_le_add hx hy) hw).trans_eq (by
        push_cast
        ring))
  refine ⟨e_even, e_odd, ?_, ?_, ?_, fun i => halfTrace_cancel_of_support hrm' p hsupp i,
    fun i => coeffs_negacyclicMonomial_mul_halfTrace_sub hrm' p hsupp i, ?_, ?_⟩
  · rw [expandStep, Ciphertext.phase_add, hks_ph, hph, map_add,
      ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod Q))]
    simp only [e_even, map_add, map_neg, sub_eq_add_neg, add_assoc]
    rw [add_left_comm (castPoly e_in)]
  · rw [expandStep, Ciphertext.phase_mulConst, Ciphertext.phase_sub, hks_ph, hph, map_add,
      ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod Q))]
    have hmon : negacyclicMonomial (R := ZMod Q) (d := 2 ^ m') (2 * 2 ^ m' - 2 ^ r.val) =
        castPoly (negacyclicMonomial (R := ℤ) (d := 2 ^ m') (2 * 2 ^ m' - 2 ^ r.val)) :=
      (mapPoly_negacyclicMonomial (Int.castRingHom (ZMod Q)) _).symm
    simp only [e_odd, map_mul, map_add, map_sub]
    rw [← hmon, ← mul_add]
    congr 1
    simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    rw [add_left_comm (castPoly e_in)]
  · intro i hi
    exact ⟨by rw [halfTrace_cancel_of_support hrm' p hsupp i, ite_eq_right hi],
      by rw [coeffs_negacyclicMonomial_mul_halfTrace_sub hrm' p hsupp i,
        dite_eq_right (fun h => hi h.1)]⟩
  · intro i
    simp only [e_even, sub_eq_add_neg, Negacyclic.coeffs_add, Negacyclic.coeffs_neg,
      Pi.add_apply, Pi.neg_apply]
    exact htri_bd _ _ _ (he_in i) (abs_galoisAutomorph_le hk hcop he_in i)
      ((abs_neg _).trans_le (hks_bd i))
  · intro i
    refine abs_negacyclicMonomial_mul_le (2 * 2 ^ m' - 2 ^ r.val) (fun j => ?_) i
    simp only [sub_eq_add_neg, Negacyclic.coeffs_add, Negacyclic.coeffs_neg,
      Pi.add_apply, Pi.neg_apply]
    exact htri_bd _ _ _ (he_in j)
      ((abs_neg _).trans_le (abs_galoisAutomorph_le hk hcop he_in j)) (hks_bd j)

/-! ### Full `m`-Level Binary Expansion Tree and Exact Noise & Count Theorems -/

/-- Binary tree of depth `k` storing the `2^k` ciphertexts produced by `k` levels of `expandStep`,
sharing each internal `automorphKeySwitch` call across both child subtrees. -/
inductive ExpandTree (d' Q : ℕ) : ℕ → Type where
  /-- Leaf storing a single output ciphertext at depth `0`. -/
  | leaf (ct : Ciphertext d' Q) : ExpandTree d' Q 0
  /-- Internal node splitting into even (`left`) and odd (`right`) child subtrees. -/
  | node {k : ℕ} (left right : ExpandTree d' Q k) : ExpandTree d' Q (k + 1)

/-- Evaluate a leaf ciphertext at index `j : Fin (2 ^ k)` by traversing `k` LSB-first bits. -/
@[expose] def ExpandTree.eval {d' Q : ℕ} :
    {k : ℕ} → ExpandTree d' Q k → Fin (2 ^ k) → Ciphertext d' Q
  | 0, .leaf ct, _ => ct
  | k + 1, .node left right, j =>
    let j' : Fin (2 ^ k) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩
    if j.val % 2 = 0 then left.eval j' else right.eval j'

/-- Number of internal nodes (hence `automorphKeySwitch` calls) in an `ExpandTree`. -/
@[expose] def ExpandTree.internalNodes {d' Q : ℕ} :
    {k : ℕ} → ExpandTree d' Q k → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node left right => 1 + left.internalNodes + right.internalNodes

/-- Build the `k`-level coefficient expansion tree from ciphertext `ct`, performing levels
`r = m - k` down to `m - 1`. -/
@[expose] def expandBuild {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → Ciphertext (2 ^ m') Q → ExpandTree (2 ^ m') Q k
  | 0, _, ct => .leaf ct
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := expandStep hm b r (ksks.keys r) ct
    .node
      (expandBuild hm b ksks k (by omega) step.even)
      (expandBuild hm b ksks k (by omega) step.odd)

/-- Instrumented coefficient expansion returning both the `k`-level expansion tree and the exact
number of `automorphKeySwitch` calls executed during construction. -/
@[expose] def expandWithCount {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → Ciphertext (2 ^ m') Q → ExpandTree (2 ^ m') Q k × ℕ
  | 0, _, ct => (.leaf ct, 0)
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := expandStep hm b r (ksks.keys r) ct
    let resL := expandWithCount hm b ksks k (by omega) step.even
    let resR := expandWithCount hm b ksks k (by omega) step.odd
    (.node resL.1 resR.1, 1 + resL.2 + resR.2)

/-- Full `m`-level oblivious coefficient expansion: unpacks a single packed ciphertext
`ct : Ciphertext (2 ^ m') Q` into `2 ^ m` constant-slot ciphertexts
`Fin (2 ^ m) → Ciphertext (2 ^ m') Q` using `2 ^ m - 1` automorphism key switches. -/
@[expose] def expand {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    Fin (2 ^ m) → Ciphertext (2 ^ m') Q :=
  (expandBuild hm b ksks m le_rfl ct).eval

/-- The tree returned by `expandWithCount` coincides identically with `expandBuild`. -/
theorem expandWithCount_fst_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : Ciphertext (2 ^ m') Q) :
    (expandWithCount hm b ksks k hk ct).1 = expandBuild hm b ksks k hk ct := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [expandWithCount, expandBuild]
    congr 1 <;> exact ih _ _

/-- Every `k`-level `expandBuild` tree has exactly `2 ^ k - 1` internal nodes. -/
theorem expandBuild_internalNodes {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : Ciphertext (2 ^ m') Q) :
    (expandBuild hm b ksks k hk ct).internalNodes = 2 ^ k - 1 := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [expandBuild, ExpandTree.internalNodes]
    rw [ih (by omega), ih (by omega)]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Exact key-switch count: `expand` performs `2 ^ m - 1` `automorphKeySwitch` calls across the
full `m`-level binary expansion tree. -/
theorem expand_keySwitch_count_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (ct : Ciphertext (2 ^ m') Q) :
    (expandWithCount hm b ksks m le_rfl ct).2 = 2 ^ m - 1 ∧
      (expandBuild hm b ksks m le_rfl ct).internalNodes = 2 ^ m - 1 := by
  have heq : ∀ (k : ℕ) (hk : k ≤ m) (ct' : Ciphertext (2 ^ m') Q),
      (expandWithCount hm b ksks k hk ct').2 = (expandBuild hm b ksks k hk ct').internalNodes := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk ct'
      simp only [expandWithCount, expandBuild, ExpandTree.internalNodes]
      rw [ih (by omega), ih (by omega)]
  exact ⟨(heq m le_rfl ct).trans (expandBuild_internalNodes hm b ksks m le_rfl ct),
    expandBuild_internalNodes hm b ksks m le_rfl ct⟩

private theorem expandStep_branch_phase_and_noise_le {m m' Q ℓ B_ksk B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (r : Fin m)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksk_r : KeySwitchKey (2 ^ m') Q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (hksk : IsKSK b z (stepAutomorph hm r z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m') Q) (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m'))
    (hph : ct.phase z = p + castPoly e_in)
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j.val → p.coeffs j = 0)
    (hhi : ∀ j : Fin (2 ^ m'), 2 ^ m ≤ j.val → p.coeffs j = 0)
    (he_in : ∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) (odd : Bool) :
    let step := expandStep hm b r ksk_r ct
    ∃ (p' : Negacyclic (ZMod Q) (2 ^ m')) (e' : Negacyclic ℤ (2 ^ m')),
      (if odd then step.odd else step.even).phase z = p' + castPoly e' ∧
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (r.val + 1) ∣ i.val → p'.coeffs i = 0) ∧
      (∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p'.coeffs i = 0) ∧
      (∀ (i : Fin (2 ^ m')) (h : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + odd.toNat * 2 ^ r.val < 2 ^ m'),
        p'.coeffs i = 2 * p.coeffs ⟨i.val + odd.toNat * 2 ^ r.val, h.2⟩) ∧
      (∀ i : Fin (2 ^ m'),
        |e'.coeffs i| ≤ (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk : ℕ)) := by
  dsimp only
  obtain ⟨e_e, e_o, hph_e, hph_o, hsupp_out, hce, hco, hbd_e, hbd_o⟩ :=
    expandStep_phase_and_noise_le hm b hQ r z ksk_r e_ksk hksk he_ksk ct p e_in hph hsupp he_in
  cases odd
  · refine ⟨_, e_e, hph_e, fun i hi => (hsupp_out i hi).1, fun i him => ?_, fun i h => ?_, hbd_e⟩
    · rw [hce i]
      split_ifs <;> simp [hhi i him]
    · rw [hce i, ite_eq_left h.1]
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext (by simp))
  · refine ⟨_, e_o, hph_o, fun i hi => (hsupp_out i hi).2, fun i him => ?_, fun i h => ?_, hbd_o⟩
    · rw [hco i]
      split_ifs with hc
      · rw [hhi ⟨i.val + 2 ^ r.val, hc.2⟩ (by dsimp only; omega), mul_zero]
      · rfl
    · have h' : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + 2 ^ r.val < 2 ^ m' := by
        simpa using h
      rw [hco i, dite_eq_left h']
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext (by simp))

/-- Level-`k` inductive phase and sharp `ℓ_∞` noise bound for `expandBuild`: if `ct` has phase
`p + castPoly e_in` with `p` supported on multiples of `2 ^ (m - k)` below `2 ^ m` and
`‖e_in‖_∞ ≤ B_in`, then leaf `j : Fin (2 ^ k)` has constant-slot phase
`(2 ^ k) • algebraMap (p.coeffs (j * 2 ^ (m - k))) + castPoly ϵ` with
`‖ϵ‖_∞ ≤ 2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)`. -/
theorem expandBuild_phase_and_noise_le {m m' Q ℓ B_ksk : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk) :
    ∀ (k : ℕ) (hk : k ≤ m) (B_in : ℕ) (ct : Ciphertext (2 ^ m') Q)
      (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m')),
      ct.phase z = p + castPoly e_in →
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - k) ∣ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) →
      ∀ j : Fin (2 ^ k),
        ∃ ϵ : Negacyclic ℤ (2 ^ m'),
          ((expandBuild hm b ksks k hk ct).eval j).phase z =
            (2 ^ k : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
              (p.coeffs ⟨j.val * 2 ^ (m - k), by
                have hmul : j.val * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
                  Nat.mul_lt_mul_of_pos_right j.isLt (Nat.two_pow_pos _)
                rw [← pow_add, show k + (m - k) = m by omega] at hmul
                exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hm)⟩) +
              castPoly ϵ ∧
          ∀ i : Fin (2 ^ m'),
            |ϵ.coeffs i| ≤
              (2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    have hj0 : j.val = 0 := by omega
    have hp_const : p = algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        (p.coeffs ⟨0, Nat.two_pow_pos m'⟩) := by
      ext i
      simp only [Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Negacyclic.coeffs_one]
      by_cases hi0 : i.val = 0
      · simp [(Fin.ext hi0 : i = ⟨0, Nat.two_pow_pos m'⟩)]
      · rw [ite_eq_right hi0, mul_zero]
        exact if him : 2 ^ m ≤ i.val then hhi i him else hsupp i fun hdvd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (by simpa using hdvd)) (by omega)
    refine ⟨e_in, ?_, fun i => by simpa using he_in i⟩
    simp only [expandBuild, ExpandTree.eval, pow_zero, one_smul, hj0, zero_mul, hph]
    exact congrArg (· + castPoly e_in) hp_const
  | succ k ih =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    obtain ⟨e_ksk, he_ksk_valid, he_ksk_bd⟩ := hksk r
    have hrmk : r.val + 1 = m - k := by dsimp only [r]; omega
    let odd : Bool := decide (j.val % 2 ≠ 0)
    obtain ⟨p', e', hph', hsupp', hhi', hcoeff', hbd'⟩ := expandStep_branch_phase_and_noise_le
      hm b hQ r z (ksks.keys r) e_ksk he_ksk_valid he_ksk_bd ct p e_in hph hsupp hhi he_in odd
    let j' : Fin (2 ^ k) :=
      ⟨j.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' 2 k))⟩
    let ct' := if odd then (expandStep hm b r (ksks.keys r) ct).odd
      else (expandStep hm b r (ksks.keys r) ct).even
    obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := ih (by omega)
      (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) ct' p' e' hph'
      (fun i hi => hsupp' i (hrmk.symm ▸ hi)) hhi' hbd' j'
    have hrec : 2 ^ k * (2 * B_in + ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) +
        (2 ^ k - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) =
        2 ^ (k + 1) * B_in + (2 ^ (k + 1) - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) := by
      zify [Nat.one_le_two_pow (n := k), Nat.one_le_two_pow (n := k + 1)]
      rw [pow_succ' (2 : ℤ) k]
      ring
    have hj_eq : j'.val * 2 ^ (m - k) + odd.toNat * 2 ^ r.val = j.val * 2 ^ (m - (k + 1)) := by
      rw [← hrmk, pow_succ', show j.val = 2 * (j.val / 2) + odd.toNat by
        by_cases h : j.val % 2 = 0 <;> simp [odd, h] <;> omega]
      dsimp only [j', r]
      ring
    have hlt_j : j.val * 2 ^ (m - (k + 1)) < 2 ^ m' :=
      lt_of_lt_of_le (by
        simpa [← pow_add, show k + 1 + (m - (k + 1)) = m by omega] using
          Nat.mul_lt_mul_of_pos_right j.isLt (Nat.two_pow_pos (m - (k + 1))))
        (Nat.pow_le_pow_right (by decide) hm)
    have hcoeff_j : p'.coeffs ⟨j'.val * 2 ^ (m - k), by omega⟩ =
        2 * p.coeffs ⟨j.val * 2 ^ (m - (k + 1)), hlt_j⟩ := by
      rw [hcoeff' _ ⟨(Nat.pow_dvd_pow 2 hrmk.le).trans (dvd_mul_left _ _), hj_eq.symm ▸ hlt_j⟩]
      exact congrArg (fun x => 2 * p.coeffs x) (Fin.ext hj_eq)
    have heval : (expandBuild hm b ksks (k + 1) hk ct).eval j =
        (expandBuild hm b ksks k (by omega) ct').eval j' := by
      simp only [expandBuild, ExpandTree.eval, ct', odd, r, j']
      by_cases hmod : j.val % 2 = 0 <;> simp only [hmod, ne_eq, decide_false, decide_true,
        Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    refine ⟨ϵ, ?_, fun i => (hϵ_bd i).trans_eq (congrArg Nat.cast hrec)⟩
    rw [heval, hϵ_ph, hcoeff_j, map_mul, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
      ← map_mul, ← pow_succ]

/-- Full `m`-level coefficient expansion phase and sharp `ℓ_∞` noise theorem: for `m ≤ m'`, odd
modulus `Q ≤ 2 ^ (ℓ * b)`, and packed plaintext `s` supported on indices `< 2 ^ m`, if `ct_s` has
phase `queryScale q Q m • s + castPoly e_0` with `‖e_0‖_∞ ≤ B_0`, then every output ciphertext
`expand hm b ksks ct_s j` (`j : Fin (2 ^ m)`) has exact BFV constant-slot phase
`Δ_q • algebraMap (s.coeffs j) + castPoly ϵ_j` with
`‖ϵ_j‖_∞ ≤ 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)`. -/
theorem expand_phase_and_noise_le {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero Q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (s : Negacyclic (ZMod Q) (2 ^ m')) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s.coeffs i = 0)
    (hph : ct_s.phase z = queryScale q Q m • s + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0) (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      (expand hm b ksks ct_s j).phase z =
        (BFV.delta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
          (s.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) +
          castPoly ϵ ∧
      ∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ) := by
  let p := queryScale q Q m • s
  have hp_supp : ∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - m) ∣ i.val → p.coeffs i = 0 := by
    intro i hi; simp only [Nat.sub_self, pow_zero, one_dvd, not_true_eq_false] at hi
  have hp_hi : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0 := fun i hi => by
    simp only [p, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, hs_supp i hi, mul_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := expandBuild_phase_and_noise_le hm b hQ z ksks hksk m le_rfl B_0
    ct_s p e_0 hph hp_supp hp_hi he_0 j
  refine ⟨ϵ, ?_, hϵ_bd⟩
  rw [expand, hϵ_ph]
  congr 1
  simp only [p, Nat.sub_self, pow_zero, mul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  rw [← mul_assoc, queryScale, ← mul_assoc, two_pow_mul_inv_eq_one_of_odd hQodd m, one_mul]
  rfl

/-- BFV decryption correctness for `expand`: when `s_plain : Negacyclic (ZMod q) (2 ^ m')` is
supported on indices `< 2^m`, `ct_s` has phase
`queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0`, and the expanded noise
satisfies the BFV decryption threshold, every output ciphertext `expand hm b ksks ct_s j` decrypts
under `BFV.decrypt q z` to the constant plaintext `algebraMap (s_plain.coeffs j)`. -/
theorem expand_bfv_decrypt_eq {m m' q Q ℓ B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero q] [NeZero Q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b))
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain.coeffs i = 0)
    (hph : ct_s.phase z =
      queryScale q Q m • castPoly (BFV.plainLift s_plain) + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk)) +
      (Q % q) * (q - 1)) < Q)
    (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      (expand hm b ksks ct_s j).phase z =
        castPoly ((BFV.delta Q q : ℤ) • BFV.plainLift
          (algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
            (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))) + ϵ) ∧
      (∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b - 1) * B_ksk) : ℕ)) ∧
      BFV.decrypt q z (expand hm b ksks ct_s j) =
        algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
          (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) := by
  have hs_cast_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
      (castPoly (q := Q) (BFV.plainLift s_plain)).coeffs i = 0 := fun i hi => by
    simp only [coeffs_mapPoly, Int.coe_castRingHom, BFV.coeffs_plainLift, hs_supp i hi,
      ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := expand_phase_and_noise_le hm hQodd b hQ z ksks hksk
    ct_s (castPoly (BFV.plainLift s_plain)) e_0 hs_cast_supp hph he_0 j
  let mj : Negacyclic (ZMod q) (2 ^ m') :=
    algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
      (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))
  have hcast_mj :
      (BFV.delta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        ((castPoly (q := Q) (BFV.plainLift s_plain)).coeffs
          (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) =
        castPoly (q := Q) ((BFV.delta Q q : ℤ) • BFV.plainLift mj) := by
    ext i
    simp only [mj, Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Negacyclic.coeffs_one, coeffs_mapPoly, Int.coe_castRingHom,
      BFV.coeffs_plainLift]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, mul_one, Int.cast_mul, Int.cast_natCast]
    · simp only [hi0, ↓reduceIte, mul_zero, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  have hph_mj : (expand hm b ksks ct_s j).phase z =
      castPoly ((BFV.delta Q q : ℤ) • BFV.plainLift mj + ϵ) := by
    rw [hϵ_ph, map_add, hcast_mj]
  exact ⟨ϵ, hph_mj, hϵ_bd, BFV.decrypt_correct_of_nat_bound z _ mj ϵ hph_mj hϵ_bd hdec⟩

end

/-! ## Query and Key Indistinguishability from Module-LWE and Circular Security -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Key & Ciphertext Laws and Concrete Hybrid Advantage Bounds -/

/-- Raw coefficient-pair representation of an `ExpandKey m m' Q ℓ` carrying a canonical `Fintype`
instance for uniform sampling. -/
abbrev RawExpandKey (m m' Q ℓ : ℕ) : Type :=
  Fin m → Fin ℓ → Negacyclic (ZMod Q) (2 ^ m') × Negacyclic (ZMod Q) (2 ^ m')

/-- Package raw `(mask, body)` polynomial pairs into an `ExpandKey`. -/
@[expose] def ExpandKey.ofRaw {m m' Q ℓ : ℕ} (raw : RawExpandKey m m' Q ℓ) :
    ExpandKey m m' Q ℓ where
  keys r := ⟨fun j => ⟨(raw r j).1, (raw r j).2⟩⟩

/-- Uniform distribution over `ExpandKey m m' Q ℓ`. -/
@[expose] noncomputable def uniformExpandKey (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (ExpandKey m m' Q ℓ) :=
  (PMF.uniformOfFintype (RawExpandKey m m' Q ℓ)).map ExpandKey.ofRaw

/-- Probability law of an expansion key `ksks : ExpandKey m m' Q ℓ`: independent unscaled BFV
key-switching keys for `τ_{2^{m'} / 2^r + 1}(z) → z` across `r : Fin m`. -/
@[expose] noncomputable def expandKSKLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (z : Negacyclic (ZMod Q) (2 ^ m')) : PMF (ExpandKey m m' Q ℓ) :=
  letI : Finite (KeySwitchKey (2 ^ m') Q ℓ) :=
    Finite.of_injective
      (fun k : KeySwitchKey (2 ^ m') Q ℓ => fun j => ((k.entries j).mask, (k.entries j).body))
      fun ⟨_⟩ ⟨_⟩ h => by
        congr; funext j
        exact Ciphertext.ext (congrArg (fun f => (f j).1) h) (congrArg (fun f => (f j).2) h)
  (PMF.pi fun r : Fin m => kskLaw ℓ b errorLaw z (stepAutomorph hm r z)).map ExpandKey.mk

/-- Joint law `(ct_s, ksks)` of a compressed query ciphertext `(a, a * z + e + m_scaled)` paired
with the `m` Galois expansion keys under the same secret `z`. -/
@[expose] noncomputable def withKeyLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let z ← secretLaw
  let ksks ← expandKSKLaw hm ℓ b errorLaw z
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m'))
  let e ← errorLaw
  return (⟨a, a * z + e + m_scaled⟩, ksks)

/-- Hybrid joint law `(ct_s, ksks_unif)` with a real ciphertext and an independent uniform
`ExpandKey`. -/
@[expose] noncomputable def withUniformKeyLaw (m m' Q ℓ : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let ksks ← uniformExpandKey m m' Q ℓ
  let ct ← shiftCtLaw secretLaw errorLaw m_scaled
  return (ct, ksks)

/-- Ideal uniform joint law `(ct_unif, ksks_unif)` on `Ciphertext (2 ^ m') Q × ExpandKey`. -/
@[expose] noncomputable def uniformLaw (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let ct ← uniformCiphertext (2 ^ m') Q
  let ksks ← uniformExpandKey m m' Q ℓ
  return (ct, ksks)

private theorem withUniformKeyLaw_eq_moduleLWE_bind {m m' Q ℓ : ℕ} [NeZero Q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m_scaled =
      (uniformExpandKey m m' Q ℓ).bind fun ksks =>
        (ModuleLWE.sampleLaw secretLaw errorLaw).map fun p =>
          (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q p), ksks) := by
  simp only [withUniformKeyLaw, shiftCtLaw_eq_moduleLWE_map, pmf_norm]
  rfl

/-- Concrete hybrid advantage bound for `(ct_s, ksks)` vs uniform: decomposes the distinguishing
advantage into the circular-security gap of the `m` Galois keys `{2^{m'} / 2^r + 1}` and a single
rank-1 `ModuleLWE.advantage`. -/
theorem keys_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m'))
    (D : Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG := evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)
    let unifKeyG := evalD (withUniformKeyLaw m m' Q ℓ
      (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)
    let unifG := evalD (uniformLaw m m' Q ℓ)
    let D_lwe A b_vec := do
      let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
      D (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
    Game.advantage realG unifG ≤
      Game.advantage realG unifKeyG + ModuleLWE.advantage secretLaw errorLaw D_lwe := by
  dsimp only
  let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_lwe : Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) →
      (Fin 1 → Fin (2 ^ m') → ZMod Q) → ProbComp Bool := fun A b_vec => do
    let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
    D (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
  have hmid : evalD (withUniformKeyLaw m m' Q ℓ
        (polyLaw secretLaw) (polyLaw errorLaw) m_scaled) =
      ModuleLWE.realGame secretLaw errorLaw D_lwe := by
    simp only [evalD, withUniformKeyLaw_eq_moduleLWE_bind, uniformExpandKey, ModuleLWE.realGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, D_lwe, ProbComp.eval_uniform, pmf_norm]
    rw [PMF.bind_comm]
    refine congrArg secretLaw.bind (funext fun s => ?_)
    conv_lhs =>
      arg 2
      ext raw
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    exact congrArg errorLaw.bind (funext fun _ => PMF.bind_comm _ _ _)
  have hrand : evalD (uniformLaw m m' Q ℓ) = ModuleLWE.randomGame D_lwe := by
    rw [ModuleLWE.randomGame_eq]
    simp only [evalD, uniformLaw, uniformExpandKey, ← uniform_map_shiftCt m_scaled, D_lwe,
      ProbComp.eval_uniform, pmf_norm]
  have hadv : Game.advantage
      (evalD (withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m_scaled))
      (evalD (uniformLaw m m' Q ℓ)) = ModuleLWE.advantage secretLaw errorLaw D_lwe := by
    rw [hmid, hrand]
    rfl
  exact (Game.advantage_triangle _
    (evalD (withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)) _).trans
    (add_le_add le_rfl hadv.le)

/-- Concrete two-message advantage bound for `(ct_s, ksks)`: distinguishes two fixed compressed
plaintexts `m₀, m₁` with advantage bounded by the circular-security gaps plus two rank-1
`ModuleLWE` advantages. -/
theorem keys_oneTime_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m₀ m₁ : Negacyclic (ZMod Q) (2 ^ m'))
    (D : Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG ms := evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) ms)
    let unifKeyG ms := evalD (withUniformKeyLaw m m' Q ℓ
      (polyLaw secretLaw) (polyLaw errorLaw) ms)
    let D_lwe ms A b_vec := do
      let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
      D (shiftCt ms (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifKeyG m₀) + Game.advantage (realG m₁) (unifKeyG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  refine ((Game.advantage_triangle _
    ((uniformLaw m m' Q ℓ).bind fun x => ProbComp.eval (D x)) _).trans
    (add_le_add (keys_advantage_le hm b secretLaw errorLaw m₀ D)
      ((Game.advantage_comm _ _).trans_le
        (keys_advantage_le hm b secretLaw errorLaw m₁ D)))).trans_eq (by ac_rfl)

/-! ### Asymptotic Indistinguishability, Approximate Sampling, and Circular Security -/

/-- Canonical word encoding of an `ExpandKey m m' Q ℓ`. -/
@[expose] def encodeExpandKey {m m' Q ℓ : ℕ} (ksks : ExpandKey m m' Q ℓ) : List Bool :=
  encList encBits (List.ofFn fun r : Fin m => encodeKSK (ksks.keys r))

/-- Canonical word encoding pairing a Module-LWE sample word with an encoded `ExpandKey`. -/
@[expose] def encodeExpandAndSample {m m' Q ℓ : ℕ} (ksks : ExpandKey m m' Q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd encBits encBits (sampleWord, encodeExpandKey ksks)

/-- Canonical word encoding of `(ct, ksks)`. -/
@[expose] def encodeExpandPair {m m' Q ℓ : ℕ} (ct : Ciphertext (2 ^ m') Q)
    (ksks : ExpandKey m m' Q ℓ) : List Bool :=
  encodeExpandAndSample ksks (encodeCiphertext ct)

/-- Real circular-security ensemble for coefficient expansion: a fresh rank-1 Module-LWE sample
`(A, A · z + e)` paired with the `m` Galois keys `{2^{m'} / 2^r + 1}` under `z`. -/
@[expose] noncomputable def circularRealEnsemble (m m' Q b ℓ : ℕ → ℕ)
    (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let z ← secret κ
  let ksks ← expandKSKLaw (hm κ) (ℓ κ) (b κ) (polyLaw (error κ)) (Negacyclic.ofCoeffs (z 0))
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- Decoupled circular-security hybrid ensemble: the same rank-1 Module-LWE sample `(A, A · z + e)`
paired with an independent uniform `ExpandKey`. -/
@[expose] noncomputable def circularIdealEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let ksks ← uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)
  let z ← secret κ
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- Explicit circular-security assumption for oblivious RLWE coefficient expansion, stating
`ComputationallyIndistinguishable` between `circularRealEnsemble` and `circularIdealEnsemble`.
This assumption is novel to this library: it states that the `m` unscaled Galois automorphism
key-switching keys `{2^{m'} / 2^r + 1}` under secret `z`, jointly with a rank-1 Module-LWE sample
`(A, A · z + e)`, are indistinguishable from independent uniform expansion keys paired with the
same Module-LWE sample against uniform strict-PPT word distinguishers. Because the Module-LWE
sample remains real in both worlds, this assumption neither implies nor is proved from rank-1
`DecisionModuleLWEWith`, and unlike `Encryption.CircularSecure` (one-key bitwise self-encryption)
it captures Galois automorphism key-switching keys needed for coefficient expansion; it is
plausible for standard nondegenerate RLWE parameter families. -/
@[expose] def CircularSecure (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ))) : Prop :=
  ComputationallyIndistinguishable
    (circularRealEnsemble m m' Q b ℓ hm secret error)
    (circularIdealEnsemble m m' Q ℓ secret error)

/-- Encoded real distribution of `(ct_s, ksks)` encrypting `m_scaled κ`. -/
@[expose] noncomputable def realEnsemble (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ)
    [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ)) (κ : ℕ) : PMF (List Bool) :=
  (withKeyLaw (hm κ) (ℓ κ) (b κ) (polyLaw (secret κ)) (polyLaw (error κ))
    (m_scaled κ)).map fun x => encodeExpandPair x.1 x.2

/-- Encoded hybrid distribution `(ct_s, ksks_unif)` with a real query ciphertext and an independent
uniform `ExpandKey`. -/
@[expose] noncomputable def withUniformKeyEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ)) (κ : ℕ) : PMF (List Bool) :=
  (withUniformKeyLaw (m κ) (m' κ) (Q κ) (ℓ κ) (polyLaw (secret κ)) (polyLaw (error κ))
    (m_scaled κ)).map fun x => encodeExpandPair x.1 x.2

/-- Encoded uniform comparison ensemble `(ct_unif, ksks_unif)`. -/
@[expose] noncomputable def uniformEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (uniformLaw (m κ) (m' κ) (Q κ) (ℓ κ)).map fun x => encodeExpandPair x.1 x.2

private theorem uniformCiphertext_map_encodeCiphertext (d Q : ℕ) [NeZero Q] :
    ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map
        ModuleSIS.encodeMatrix).bind (fun aWord =>
        ((PMF.uniformOfFintype (Fin d → ZMod Q)).map
          (fun v => List.ofFn fun i : Fin d => (v i).val)).map fun bCoeffs =>
          encProd encBits (encList encNat) (aWord, bCoeffs)) =
      (uniformCiphertext d Q).map encodeCiphertext := by
  let ePair : (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) × (Fin d → ZMod Q)) ≃
      (Negacyclic (ZMod Q) d × Negacyclic (ZMod Q) d) :=
    (matPolyEquiv d Q).prodCongr Negacyclic.coeffsEquiv.symm
  rw [uniformCiphertext, ← PMF.uniformOfFintype_map_equiv ePair, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure ?_))
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · exact congrArg ModuleSIS.encodeMatrix ((matPolyEquiv d Q).symm_apply_apply A).symm
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < d := by simpa using hc
    have hidx : (⟨c, by simpa using hc'⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨c, hc'⟩) := by
      ext
      simp [finProdFinEquiv]
    simp only [List.getElem_ofFn, hidx, flattenPolyVec_apply]
    rfl

/-- Uniform PPT approximate sampler for the canonical word encoding of a uniform RLWE ciphertext
over `Negacyclic (ZMod Q) d`: draws the encoded `1 × 1` mask matrix via
`exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision` and `d` independent modular body residues,
achieving statistical distance at most `2 * d / 2 ^ prec` for any `0 < Q`. -/
theorem exists_isPPTOn_approxUniformCiphertext :
    ∃ sample : (ℕ × ℕ) × ℕ → ProbComp (List Bool),
      IsPPTOn (encProd (encProd encUnary encUnary) encNat) encBits sample ∧
      ∀ (d prec Q : ℕ) (hQ : 0 < Q),
        letI : NeZero Q := ⟨hQ.ne'⟩
        CloseTo
          ((uniformCiphertext d Q).map encodeCiphertext)
          (ProbComp.eval (sample ((d, prec), Q)))
          ((2 : ℝ≥0∞) * d / 2 ^ prec) := by
  obtain ⟨sampleMat, hmat_ppt, hmat_law⟩ := exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision
  let bComp (a : (ℕ × ℕ) × ℕ) : ProbComp (List ℕ) :=
    OracleComp.replicate a.1.1 (ProbComp.sampleModNat (a.2.size + a.1.2) a.2)
  let sample : (ℕ × ℕ) × ℕ → ProbComp (List Bool) := fun a =>
    sampleMat (((1, 1), a.1.1), a.1.2, a.2) >>= fun aWord =>
      (fun bCoeffs => encProd encBits (encList encNat) (aWord, bCoeffs)) <$> bComp a
  let E := encProd (encProd encUnary encUnary) encNat
  have hsample : IsPPTOn E encBits sample := by
    open ComputableInPolyTime in
    have hfst := fst (encProd encUnary encUnary) encNat
    have hd := (fst encUnary encUnary).comp hfst
    have hprec := (snd encUnary encUnary).comp hfst
    have hQ := snd (encProd encUnary encUnary) encNat
    have hmat' := hmat_ppt.preprocess (((const (1, 1)).prod hd).prod (hprec.prod hQ))
    have hb' : IsPPTOn E (encList encNat) bComp :=
      (isPPTOn_sampleModNat (unary_add' (binary_size.comp hQ) hprec) hQ).replicate hd
    have hpair := (((snd E encBits).comp (fst (encProd E encBits) (encList encNat))).prod
      (snd (encProd E encBits) (encList encNat))).encoding_comp
    exact hmat'.bind_with <| (hb'.preprocess (fst E encBits)).map_with
      (hpair.of_enc_eq fun _ => congrArg (encProd encBits (encList encNat)) rfl)
  refine ⟨sample, hsample, fun d prec Q hQ => ?_⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  have ha_close : CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map ModuleSIS.encodeMatrix)
      (ProbComp.eval (sampleMat (((1, 1), d), prec, Q))) ((d : ℝ≥0∞) / 2 ^ prec) := by
    simpa only [Nat.cast_one, one_mul] using (hmat_law 1 1 d prec Q hQ).2
  have hb_eval : ProbComp.eval (bComp ((d, prec), Q)) =
      (PMF.pi fun _ : Fin d =>
        (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)).map
        (fun v => List.ofFn fun i : Fin d => (v i).val) := by
    simpa only [bComp, ProbComp.eval_replicateFin, ProbComp.eval_map] using
      ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (Q.size + prec) Q) d
  have hb_close : CloseTo
      ((PMF.uniformOfFintype (Fin d → ZMod Q)).map fun v => List.ofFn fun i : Fin d => (v i).val)
      (ProbComp.eval (bComp ((d, prec), Q)))
      ((d : ℝ≥0∞) / 2 ^ prec) := by
    have hprec := (closeTo_uniform_pi_sampleModNat_precision 1 1 d prec Q).map
      (fun M : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) =>
        List.ofFn fun i : Fin d => (M 0 0 i).val)
    let g : (Fin d → ZMod Q) → List ℕ := fun v => List.ofFn fun i => (v i).val
    let eVec : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) ≃ (Fin d → ZMod Q) :=
      (matPolyEquiv d Q).trans Negacyclic.coeffsEquiv
    have hL : (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map
        (fun M => List.ofFn fun i : Fin d => (M 0 0 i).val) =
        (PMF.uniformOfFintype (Fin d → ZMod Q)).map g := by
      rw [← PMF.uniformOfFintype_map_equiv eVec, PMF.map_comp]
      rfl
    have hR : ((PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin d =>
          (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map
            (Nat.cast : ℕ → ZMod Q))).map
        (fun M : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) =>
          List.ofFn fun i : Fin d => (M 0 0 i).val) =
        ProbComp.eval (bComp ((d, prec), Q)) := by
      change (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => _).map
        ((g ∘ fun r : Fin 1 → Fin d → ZMod Q => r 0) ∘
          fun M : Fin 1 → Fin 1 → Fin d → ZMod Q => M 0) = _
      rw [← PMF.map_comp, PMF.pi_map_eval, ← PMF.map_comp, PMF.pi_map_eval, hb_eval]
    simpa only [hL, hR, Nat.cast_one, one_mul] using hprec
  have hprod := ha_close.bind fun aWord _ => hb_close.map fun bCoeffs =>
    encProd encBits (encList encNat) (aWord, bCoeffs)
  have hR_ct : ProbComp.eval (sample ((d, prec), Q)) =
      (ProbComp.eval (sampleMat (((1, 1), d), prec, Q))).bind fun aWord =>
        (ProbComp.eval (bComp ((d, prec), Q))).map fun bCoeffs =>
          encProd encBits (encList encNat) (aWord, bCoeffs) := by
    simp only [sample, ProbComp.eval_bind, ProbComp.eval_map]
  rw [uniformCiphertext_map_encodeCiphertext d Q, ← hR_ct] at hprod
  refine hprod.mono ?_
  rw [show (2 : ℝ≥0∞) * d / 2 ^ prec = (d : ℝ≥0∞) / 2 ^ prec + (d : ℝ≥0∞) / 2 ^ prec by
    rw [← ENNReal.add_div, ← two_mul]]

/-- Uniform PPT approximate sampler for the canonical encoding of a uniform `ExpandKey` at
precision `(1 / 2) ^ κ`: replicates `exists_isPPTOn_approxUniformCiphertext` across the `m κ`
Galois levels and `ℓ κ` gadget digits. -/
theorem exists_isPPTOn_approxUniformExpandKey (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat) :
    ∃ sample : ℕ → ProbComp (List Bool),
      IsPPTOn encUnary encBits sample ∧
      ∀ κ : ℕ, CloseTo
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey)
        (ProbComp.eval (sample κ))
        ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
  obtain ⟨sampleCt, hct_ppt, hct_close⟩ := exists_isPPTOn_approxUniformCiphertext
  let prec (κ : ℕ) : ℕ := κ + 1 + m κ + ℓ κ + 2 ^ m' κ
  let sample (κ : ℕ) : ProbComp (List Bool) :=
    (fun raw => encList encBits (raw.map (encList encBits))) <$>
      OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ)
        (sampleCt ((2 ^ m' κ, prec κ), Q κ)))
  have hsample_ppt : IsPPTOn encUnary encBits sample := by
    open ComputableInPolyTime in
    have hprec_pt : ComputableInPolyTime prec encUnary encUnary :=
      unary_add' (unary_add' (unary_add' (unary_add' (id' (encIn := encUnary)) (const 1)) hm_pt)
        hℓ_pt) hd'_pt
    have hct_step := hct_ppt.preprocess ((hd'_pt.prod hprec_pt).prod hQ_pt)
    exact ((hct_step.replicate hℓ_pt).replicate hm_pt).map
      ((map (id' (encIn := encList encBits)).encoding_comp).encoding_comp)
  refine ⟨sample, hsample_ppt, fun κ => ?_⟩
  have hclose_iid := ((hct_close (2 ^ m' κ) (prec κ) (Q κ) (NeZero.pos _)).iid (ℓ κ)).iid (m κ)
  have hclose_enc := hclose_iid.map
    (fun f : Fin (m κ) → Fin (ℓ κ) → List Bool =>
      encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j)))
  have hL : (PMF.iid (PMF.iid ((uniformCiphertext (2 ^ m' κ) (Q κ)).map encodeCiphertext)
        (ℓ κ)) (m κ)).map
        (fun f => encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j))) =
      (uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey := by
    simp only [uniformCiphertext, uniformExpandKey, PMF.map_comp, PMF.iid_map,
      PMF.iid_uniformOfFintype]
    rfl
  have hR : (PMF.iid (PMF.iid (ProbComp.eval (sampleCt ((2 ^ m' κ, prec κ), Q κ))) (ℓ κ))
        (m κ)).map
        (fun f => encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j))) =
      ProbComp.eval (sample κ) := by
    dsimp only [sample]
    rw [ProbComp.eval_map, ProbComp.eval_replicate_iid, ProbComp.eval_replicate_iid, PMF.iid_map,
      PMF.map_comp, PMF.map_comp]
    congr 1 with f : 1
    simp only [Function.comp_def, List.map_ofFn]
  rw [hL, hR] at hclose_enc
  refine hclose_enc.mono ?_
  have hnat : m κ * (ℓ κ * (2 * 2 ^ m' κ)) ≤ 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by
    have hm_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := m κ)).le
    have hℓ_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := ℓ κ)).le
    have hd_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := 2 ^ m' κ)).le
    calc m κ * (ℓ κ * (2 * 2 ^ m' κ)) = 2 ^ 1 * m κ * ℓ κ * 2 ^ m' κ := by ring
      _ ≤ 2 ^ 1 * 2 ^ m κ * 2 ^ ℓ κ * 2 ^ (2 ^ m' κ) := by gcongr
      _ = 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by rw [← pow_add, ← pow_add, ← pow_add]
  have hnum : (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞))) ≤
      2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by exact_mod_cast hnat
  calc (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞) / 2 ^ prec κ))
      = (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞))) / 2 ^ prec κ := by
        simp only [mul_div_assoc]
    _ ≤ 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) / (2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ κ) :=
        ENNReal.div_le_div hnum (le_of_eq (by dsimp only [prec]; rw [← pow_add]; ring_nf))
    _ = ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
        conv_lhs => arg 1; rw [← mul_one ((2 : ℝ≥0∞) ^ (1 + m κ + ℓ κ + 2 ^ m' κ))]
        rw [ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]
        simp [one_div, ENNReal.inv_pow]

/-- Step decoupling the expansion keys in `realEnsemble` to uniform under `CircularSecure`:
shifting the Module-LWE sample word by `coeffResidues (m_scaled κ)` in polynomial time maps
`circularRealEnsemble` to `realEnsemble` and `circularIdealEnsemble` to
`withUniformKeyEnsemble`. -/
theorem indistinguishable_withUniformKeyEnsemble_of_circularSecure
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hcirc : CircularSecure m m' Q b ℓ hm secret error) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm secret error m_scaled)
      (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled) := by
  let sw (p : ℕ × List Bool) : List Bool :=
    shiftWord (Q p.1) (coeffResidues (m_scaled p.1)) p.2
  have hsw : ComputableInPolyTime sw (encProd encUnary encBits) encBits :=
    @computableInPolyTime_shiftWord Q (fun κ => coeffResidues (m_scaled κ)) hQ_pt hms_pt
  let postShift (κ : ℕ) (word : List Bool) : List Bool :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    encProd encBits encBits (sw (κ, pair.1), pair.2)
  have hpostShift : ComputableInPolyTime (fun p : ℕ × List Bool => postShift p.1 p.2)
      (encProd encUnary encBits) encBits := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)
    have h := ((hsw.comp ((ComputableInPolyTime.fst encUnary encBits).prod hdec.fst')).prod
      hdec.snd').encoding_comp
    exact h.of_enc_eq fun _ => congrArg (encProd encBits encBits) rfl
  have hmap := hcirc.map (f := postShift) hpostShift
  have hL : (fun κ => (circularRealEnsemble m m' Q b ℓ hm secret error κ).map (postShift κ)) =
      realEnsemble m m' Q b ℓ hm secret error m_scaled := funext fun κ => by
    unfold circularRealEnsemble realEnsemble withKeyLaw
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun ksks => ?_))
    rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun A =>
      congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
    simp only [postShift, sw, encodeExpandAndSample, encodeExpandPair, Decoder.decode_enc,
      shiftWord_encodeSample]
    refine congrArg (encProd encBits encBits) (Prod.ext (congrArg ModuleLWE.encodeSample
      (congrArg (pairToCtEquiv _ _).symm ?_)) rfl)
    simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
  have hR : (fun κ => (circularIdealEnsemble m m' Q ℓ secret error κ).map (postShift κ)) =
      withUniformKeyEnsemble m m' Q ℓ secret error m_scaled := funext fun κ => by
    unfold circularIdealEnsemble withUniformKeyEnsemble
    rw [withUniformKeyLaw_eq_moduleLWE_bind, ModuleLWE.sampleLaw]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ksks => congrArg (PMF.bind _) (funext fun z =>
      congrArg (PMF.bind _) (funext fun A => congrArg (PMF.bind _) (funext fun e =>
        congrArg PMF.pure ?_))))
    simp only [postShift, sw, encodeExpandPair, encodeExpandAndSample, Decoder.decode_enc,
      shiftWord_encodeSample]
    rfl
  rwa [hL, hR] at hmap

/-- Asymptotic indistinguishability of the decoupled-key hybrid `withUniformKeyEnsemble` from
`uniformEnsemble` under rank-1 `DecisionModuleLWEWith` alone (requiring no circular-security
assumption). -/
theorem withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith
    (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error) :
    ComputationallyIndistinguishable
      (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled)
      (uniformEnsemble m m' Q ℓ) := by
  have hsw := @computableInPolyTime_shiftWord Q (fun κ => coeffResidues (m_scaled κ))
    hQ_pt hms_pt
  obtain ⟨sampleKey, hsampleKey_ppt, hsampleKey_close⟩ :=
    exists_isPPTOn_approxUniformExpandKey m m' Q ℓ hm_pt hd'_pt hℓ_pt hQ_pt
  let procPair (κ : ℕ) (word : List Bool) : ProbComp (List Bool) :=
    (fun kskWord => encProd encBits encBits
      (shiftWord (Q κ) (coeffResidues (m_scaled κ)) word, kskWord)) <$> sampleKey κ
  have hprocPair_ppt : IsPPT encBits procPair := by
    have hpair := ((hsw.comp (ComputableInPolyTime.fst (encProd encUnary encBits) encBits)).prod
      (ComputableInPolyTime.snd (encProd encUnary encBits) encBits)).encoding_comp
    exact (hsampleKey_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).map_with
      (hpair.of_enc_eq fun _ => congrArg (encProd encBits encBits) rfl)
  have hproc_bind (κ : ℕ) (E : PMF (List Bool)) :
      (E.bind fun w => ProbComp.eval (procPair κ w)) =
        (ProbComp.eval (sampleKey κ)).bind fun kskWord =>
          E.map fun w => encProd encBits encBits
            (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
    simp only [procPair, ProbComp.eval_map, PMF.map]
    exact PMF.bind_comm _ _ _
  have hclose_mid (κ : ℕ) : CloseTo (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled κ)
      ((ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error κ).bind
        fun w => ProbComp.eval (procPair κ w)) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
    rw [hproc_bind]
    have hL : withUniformKeyEnsemble m m' Q ℓ secret error m_scaled κ =
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey).bind fun kskWord =>
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q
            secret error κ).map fun w => encProd encBits encBits
              (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
      unfold withUniformKeyEnsemble ModuleLWE.realEnsemble
      rw [withUniformKeyLaw_eq_moduleLWE_bind, PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ksks => ?_)
      simp only [Function.comp_def, PMF.map_comp, encodeExpandPair, encodeExpandAndSample,
        shiftWord_encodeSample]
      rfl
    rw [hL]
    exact (hsampleKey_close κ).bind_left _
  have hclose_unif (κ : ℕ) : CloseTo
      ((ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).bind
        fun w => ProbComp.eval (procPair κ w))
      (uniformEnsemble m m' Q ℓ κ) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
    rw [hproc_bind]
    have hR : uniformEnsemble m m' Q ℓ κ =
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey).bind fun kskWord =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).map
            fun w => encProd encBits encBits
              (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
      unfold uniformEnsemble uniformLaw ModuleLWE.uniformEnsemble
      rw [← uniform_map_shiftCt (m_scaled κ)]
      simp only [pmf_norm, encodeExpandPair, encodeExpandAndSample, shiftWord_encodeSample]
      exact PMF.bind_comm _ _ _
    rw [hR]
    exact (hsampleKey_close κ).symm.bind_left _
  exact (StatisticallyIndistinguishable.computationallyIndistinguishable
      ⟨fun κ => (1 / 2 : ℝ≥0) ^ κ, negligible_geometric (by norm_num), hclose_mid⟩).trans
    (((DecisionModuleLWEWith.encoded hlwe).bind hprocPair_ppt).trans
      (StatisticallyIndistinguishable.computationallyIndistinguishable
        ⟨fun κ => (1 / 2 : ℝ≥0) ^ κ, negligible_geometric (by norm_num), hclose_unif⟩))

/-- Step deriving asymptotic indistinguishability of `(ct_s, ksks)` from uniform under rank-1
`DecisionModuleLWEWith` and `CircularSecure` (for the `m` Galois keys `{2^{m'} / 2^r + 1}`). -/
theorem indistinguishable_of_circularSecure_moduleLWEWith
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error)
    (hcirc : CircularSecure m m' Q b ℓ hm secret error) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm secret error m_scaled)
      (uniformEnsemble m m' Q ℓ) :=
  (indistinguishable_withUniformKeyEnsemble_of_circularSecure m m' Q b ℓ hm secret error m_scaled
    hQ_pt hms_pt hcirc).trans
    (withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith m m' Q ℓ secret error m_scaled
      hm_pt hd'_pt hℓ_pt hQ_pt hms_pt hlwe)

/-- Step deriving asymptotic indistinguishability of `(ct_s, ksks)` from uniform under rank-1
`DecisionModuleLWE` (uniform secret and independent polynomial errors) and `CircularSecure`. -/
theorem indistinguishable_of_circularSecure_moduleLWE
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (noise : (κ : ℕ) → PMF (Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q noise)
    (hcirc : CircularSecure m m' Q b ℓ hm
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
      (fun κ => PMF.pi fun _ : Fin 1 => noise κ)) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin 1 => noise κ) m_scaled)
      (uniformEnsemble m m' Q ℓ) :=
  indistinguishable_of_circularSecure_moduleLWEWith m m' Q b ℓ hm _ _ m_scaled
    hm_pt hd'_pt hℓ_pt hQ_pt hms_pt
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe) hcirc

end

end Cslib.Crypto.RLWE.CoeffExpansion
