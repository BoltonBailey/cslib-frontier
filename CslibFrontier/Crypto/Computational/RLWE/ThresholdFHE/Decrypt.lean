/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated

/-!
# 1-Round Threshold BFV and BGV Decryption

Formalizes deterministic 1-round partial decryption and combination for Ring-LWE BFV and BGV
ciphertexts over `Negacyclic (ZMod q) d`, supporting both:

1. **Additive `n`-of-`n` secret sharing** (`partialScaled`, `bfvPartial`, `bgvPartial`, `combine`,
   `bfvDecrypt`, `bgvDecrypt`, `abs_sum_poly_le`, `bfv_decrypt_correct_of_sum`,
   `bfv_decrypt_correct`, `bgv_decrypt_correct_of_sum`, `bgv_decrypt_correct`): exact recovery
   whenever `2 * (t * (B_e + |S| * B_sm) + (q % t) * (t - 1)) < q` (BFV, unscaled error
   `‖e‖_∞ ≤ B_e`) or `2 * (B_v + |S| * t * B_sm) < q` (BGV, full lifted phase `‖v‖_∞ ≤ B_v`,
   distinct from the unscaled error bound `B_e` used in simulation).
2. **General monotone access structures via CNF / replicated secret sharing**
   (`replicatedOwner`, `replicatedEffectiveShare`, `sum_replicatedEffectiveShare`,
   `bfv_replicated_decrypt_correct`, `bgv_replicated_decrypt_correct`): local conversion of
   `replicatedAccessScheme` shares into effective additive shares for any authorized coalition `S`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.abs_sum_poly_le`: coefficientwise `ℓ_∞` bound on a finite sum
  of bounded integer polynomials.

## References

Background references for 1-round threshold FHE decryption and monotone access structures
(primary article PDFs not locally inspected for internal section or theorem locators):

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993], Journal of Cryptology 1993.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing

/-- Unified scaled partial decryption share `ct.mask * s_i + castPoly (scale • e_sm)`:
specializes to BFV at `scale = 1` and BGV at `scale = t`. -/
@[expose] def partialScaled (scale : ℤ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.mask * s_i + castPoly (scale • e_sm)

/-- 1-round threshold BFV partial decryption share `ct.mask * s_i + castPoly e_sm`. -/
@[expose] def bfvPartial {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.mask * s_i + castPoly e_sm

/-- 1-round threshold BGV partial decryption share `ct.mask * s_i + castPoly (t • e_sm)`. -/
@[expose] def bgvPartial (t : ℕ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.mask * s_i + castPoly ((t : ℤ) • e_sm)

/-- Combine partial decryption shares over a participating coalition `S`:
`ct.body - ∑ i ∈ S, partials i`. -/
@[expose] def combine {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : Ciphertext d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  ct.body - ∑ i ∈ S, partials i

/-- Final threshold BFV decryption from combined partial decryptions (reusing `BFV.decrypt`). -/
@[expose] def bfvDecrypt (t : ℕ) {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : Ciphertext d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  BFV.decrypt t 0 ⟨0, combine S ct partials⟩

/-- Final threshold BGV decryption from combined partial decryptions (reusing `BGV.decrypt`). -/
@[expose] def bgvDecrypt (t : ℕ) {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : Ciphertext d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  BGV.decrypt t 0 ⟨0, combine S ct partials⟩

/-- Exact combined phase identity for `partialScaled` whenever `∑ i ∈ S, s_share i = s`. -/
theorem combine_scaled_eq {d q : ℕ} {ι : Type*} (S : Finset ι) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (ct : Ciphertext d q) (e_sm : ι → Negacyclic ℤ d) :
    combine S ct (fun i => partialScaled scale ct (s_share i) (e_sm i)) =
      ct.phase s - castPoly (scale • ∑ i ∈ S, e_sm i) := by
  simp only [combine, partialScaled, Ciphertext.phase, Finset.sum_add_distrib,
    ← Finset.mul_sum, hs, ← map_sum, ← Finset.smul_sum]
  abel

private theorem phase_zero_combine_scaled {d q : ℕ} {ι : Type*} (S : Finset ι) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (ct : Ciphertext d q) (e_sm : ι → Negacyclic ℤ d) :
    Ciphertext.phase 0 ⟨0, combine S ct fun i => partialScaled scale ct (s_share i) (e_sm i)⟩ =
      ct.phase s - castPoly (scale • ∑ i ∈ S, e_sm i) := by
  rw [Ciphertext.phase, mul_zero, sub_zero, combine_scaled_eq S scale s s_share hs ct e_sm]

/-- Coefficientwise `ℓ_∞` bound on a finite sum of bounded integer polynomials over `S`. -/
theorem abs_sum_poly_le {d B : ℕ} {ι : Type*} (S : Finset ι)
    (e_sm : ι → Negacyclic ℤ d) (he : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B : ℤ))
    (k : Fin d) : |(∑ i ∈ S, e_sm i).coeffs k| ≤ (S.card : ℤ) * (B : ℤ) := by
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i hi => he i hi k).trans_eq (by simp))

/-- General coalition threshold BFV decryption correctness: any coalition `S` holding additive
shares `∑ i ∈ S, s_share i = s` recovers `m` whenever
`2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem bfv_decrypt_correct_of_sum {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (e_sm : ι → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q) :
    bfvDecrypt t S ct (fun i => bfvPartial ct (s_share i) (e_sm i)) = m :=
  BFV.decrypt_correct_of_nat_bound (B := B_e + S.card * B_sm) 0 _ m (e - ∑ i ∈ S, e_sm i)
    (by simpa only [bfvPartial, partialScaled, one_smul, hphase, ← map_sub, add_sub_assoc] using
      phase_zero_combine_scaled S 1 s s_share hs ct e_sm)
    (fun k => by
      simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul] using
        (abs_sub _ _).trans (add_le_add (he k) (abs_sum_poly_le S e_sm hsm k))) hq

/-- Additive `n`-of-`n` threshold BFV decryption correctness: for `s = ∑ i : Fin n, s_share i`,
recovers `m` whenever `2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem bfv_decrypt_correct {d t q n B_e B_sm : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q) :
    bfvDecrypt t Finset.univ ct (fun i => bfvPartial ct (s_share i) (e_sm i)) = m :=
  bfv_decrypt_correct_of_sum Finset.univ s s_share hs ct m e e_sm hphase he
    (fun i _ => hsm i) (by simpa using hq)

/-- General coalition threshold BGV decryption correctness: any coalition `S` holding additive
shares `∑ i ∈ S, s_share i = s` recovers `m` when the full lifted phase `v` (with
`ct.phase s = castPoly v` and `castPoly v = m`) satisfies `‖v‖_∞ ≤ B_v` (distinct from the
unscaled error bound `B_e` in simulation) and `2 * (B_v + S.card * t * B_sm) < q`. -/
theorem bgv_decrypt_correct_of_sum {d t q B_v B_sm : ℕ}
    {ι : Type*} (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : ι → Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_v + S.card * t * B_sm) < q) :
    bgvDecrypt t S ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) = m := by
  refine BGV.decrypt_of_phase 0 _ (v - (t : ℤ) • ∑ i ∈ S, e_sm i) m
    (by simpa only [bgvPartial, partialScaled, hphase, ← map_sub] using
      phase_zero_combine_scaled S t s s_share hs ct e_sm)
    (by rw [map_sub, hmod, castPoly_smul_self, sub_zero]) fun k => ?_
  have htri := abs_sub (v.coeffs k) ((t : ℤ) * (∑ i ∈ S, e_sm i).coeffs k)
  rw [abs_mul, Int.abs_natCast] at htri
  have hq' : (2 : ℤ) * (B_v + S.card * t * B_sm) < q := by exact_mod_cast hq
  rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hv k, mul_le_mul_of_nonneg_left (abs_sum_poly_le S e_sm hsm k) (Int.natCast_nonneg t)]

/-- Additive `n`-of-`n` threshold BGV decryption correctness: for `s = ∑ i : Fin n, s_share i` and
full lifted phase `v` with `‖v‖_∞ ≤ B_v`, recovers `m` whenever
`2 * (B_v + n * t * B_sm) < q`. -/
theorem bgv_decrypt_correct {d t q n B_v B_sm : ℕ}
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_v + n * t * B_sm) < q) :
    bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) = m :=
  bgv_decrypt_correct_of_sum Finset.univ s s_share hs ct v m e_sm hphase hmod hv
    (fun i _ => hsm i) (by simpa using hq)

/-! ### General Monotone Access Structure Threshold Decryption via `replicatedAccessScheme` -/

section ReplicatedThreshold

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Canonical owner in an authorized coalition `S` for each maximal unqualified set
`T ∈ maxUnqual A`: a chosen party `i ∈ S` with `i ∉ T`, guaranteed to exist by
`exists_not_mem_of_authorized`. -/
@[expose] noncomputable def replicatedOwner (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) : Party :=
  Classical.choose (exists_not_mem_of_authorized A hS T.val T.property)

theorem replicatedOwner_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) :
    replicatedOwner A S hS T ∈ S :=
  (Classical.choose_spec (exists_not_mem_of_authorized A hS T.val T.property)).1

theorem replicatedOwner_not_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) :
    replicatedOwner A S hS T ∉ T.val :=
  (Classical.choose_spec (exists_not_mem_of_authorized A hS T.val T.property)).2

/-- Local conversion of party `i`'s replicated share into an additive share for authorized
coalition `S`: party `i` sums the replicated components `T` for which it is the canonical owner. -/
@[expose] noncomputable def replicatedEffectiveShare (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (S : Finset Party) (hS : A.authorized S) (i : Party) (sh : ReplicatedShare A G i) : G :=
  ∑ T : maxUnqual A,
    if h : replicatedOwner A S hS T = i then
      sh ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr
        ⟨T.property, h ▸ replicatedOwner_not_mem A S hS T⟩⟩
    else 0

/-- Summing values `f x` routed to owners `replicatedOwner A S hS (u x) ∈ S` over `i ∈ S`
recovers `∑ x, f x`. -/
theorem sum_replicatedOwner_ite {α G : Type*} [Fintype α] [AddCommMonoid G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (u : α → maxUnqual A) (f : α → G) :
    ∑ i ∈ S, (∑ x : α, if replicatedOwner A S hS (u x) = i then f x else 0) = ∑ x : α, f x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp [replicatedOwner_mem A S hS (u x)]

/-- Summing `replicatedEffectiveShare` over an authorized coalition `S` for `replicatedAccessScheme`
recovers the shared secret `s` exactly. -/
theorem sum_replicatedEffectiveShare (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (r : ReplicatedKey A G) (s : G) :
    ∑ i ∈ S, replicatedEffectiveShare A S hS i
        ((replicatedAccessScheme A G hempty).share r s i) = s := by
  simp only [replicatedAccessScheme, replicatedShare_eq_ofAdditive,
    replicatedEffectiveShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta]
  rw [sum_replicatedOwner_ite A S hS (fun x => x) (replicatedAllShares A r s),
    sum_replicatedAllShares A hempty r s]

/-- General monotone access structure threshold BFV decryption correctness: any authorized
coalition `S` under `replicatedAccessScheme` recovers `m` in 1 round whenever
`2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem bfv_replicated_decrypt_correct {d t q B_e B_sm : ℕ} [NeZero t]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (e_sm : Party → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q) :
    bfvDecrypt t S ct
        (fun i => bfvPartial ct
          (replicatedEffectiveShare A S hS i
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))
          (e_sm i)) = m :=
  bfv_decrypt_correct_of_sum S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct m e e_sm hphase he hsm hq

/-- General monotone access structure threshold BGV decryption correctness: any authorized
coalition `S` under `replicatedAccessScheme` recovers `m` in 1 round when the full lifted phase
`v` satisfies `‖v‖_∞ ≤ B_v` (distinct from the unscaled error bound `B_e` in simulation) and
`2 * (B_v + S.card * t * B_sm) < q`. -/
theorem bgv_replicated_decrypt_correct {d t q B_v B_sm : ℕ}
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Party → Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_v + S.card * t * B_sm) < q) :
    bgvDecrypt t S ct
        (fun i => bgvPartial t ct
          (replicatedEffectiveShare A S hS i
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))
          (e_sm i)) = m :=
  bgv_decrypt_correct_of_sum S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct v m e_sm hphase hmod hv hsm hq

end ReplicatedThreshold

end Cslib.Crypto.RLWE.ThresholdFHE
